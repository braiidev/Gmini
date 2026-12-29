#!/usr/bin/env python3
"""
gmini.py - REPL agente minimalista (Pi Agent) sobre Gemini v1beta (SSE), con UI curses.

Zonas: Z0 banner | Z1 scroll-back (PgUp/PgDn) | Z2 status + input con autocompletado.
Contextos y sesiones en SQLite (gmini.db). RateLimiter RPM, /help para ver los comandos.
"""

from __future__ import annotations

import argparse
import curses
import datetime as dt
import difflib
import hashlib
import json
import math
import os
import re
import shutil
import sqlite3
import struct
import subprocess
import sys
import tempfile
import threading
import time
import uuid
import wave
import http.client
import urllib.error
import urllib.request
from abc import ABC, abstractmethod
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Tuple

try:
    from gemini_quota_manager import QuotaManager
except ImportError:
    QuotaManager = None  # type: ignore

V1BETA_BASE = "https://generativelanguage.googleapis.com/v1beta"


# ───────────────────────────── utilidades puras ─────────────────────────────


def sanitize_control_chars(text: str) -> str:
    cleaned = re.sub(r"\x1b\[[0-9;]*[A-Za-z]", "", text)
    return "".join(
        c if (c in ("\n", "\t") or ord(c) >= 32) else f"\\x{ord(c):02x}"
        for c in cleaned
    )


@dataclass
class Segment:
    text: str
    style: str = "normal"


def tokenize_markdown(text: str) -> List[List[Segment]]:
    """`código`, **negrita**, *cursiva*. A PROPÓSITO no interpreta '_' como énfasis NUNCA
    (ni _así_ ni __así__): un 'ls -la' que devuelve nombres snake_case (mi_archivo_final.py)
    se tiene que ver tal cual, no como texto en cursiva con los '_' comidos.

    Robusto frente a salida defectuosa del modelo: si un bloque ``` queda sin cerrar, todo lo
    que sigue se pinta como código (nunca se "pierde" texto); los marcadores huérfanos o mal
    formados (`sin cerrar, **sin cerrar, ***ambiguo**) se muestran literales en vez de comerse
    caracteres; y los caracteres de control ya quedaron neutralizados en sanitize_control_chars,
    que es lo que rompe la vista curses cuando el modelo escupe ANSI/bytes binarios."""
    safe = sanitize_control_chars(text)
    out: List[List[Segment]] = []
    in_code = False
    fence_open = ""
    # Orden importa: código primero, luego negrita (** literal, 2 asteriscos), luego cursiva
    # (* suelto). A una posición dada, cada alternativa exige su propio literal exacto, así que
    # no hay ambigüedad entre ** y * (ver tests). Los grupos vacíos ([^...]+ exige 1+) hacen que
    # los marcadores sin contenido ("** **" / "`` ") NO se interpreten: quedan literales.
    inline = re.compile(r"`([^`\n]+)`|\*\*([^*\n]+?)\*\*|\*([^*\s][^*\n]*?)\*")
    for line in safe.splitlines() or [""]:
        stripped = line.strip()
        if stripped.startswith("```") or stripped.startswith("~~~"):
            marker = "```" if stripped.startswith("```") else "~~~"
            if not in_code:
                in_code, fence_open = True, marker
            elif marker == fence_open:
                in_code, fence_open = False, ""
            # Si aparece el otro tipo de cerca mientras hay una abierta, es contenido del
            # bloque (típico de snippets anidados que el modelo genera mal): se pinta como code.
            out.append(
                [
                    Segment(
                        line, "dim" if not in_code or marker == fence_open else "code"
                    )
                ]
            )
            continue
        if in_code:
            out.append([Segment(line, "code")])
            continue
        segs: List[Segment] = []
        pos = 0
        for m in inline.finditer(line):
            if m.start() > pos:
                segs.append(Segment(line[pos : m.start()], "normal"))
            if m.group(1) is not None:
                segs.append(Segment(m.group(1), "code"))
            elif m.group(2) is not None:
                segs.append(Segment(m.group(2), "bold"))
            else:
                segs.append(Segment(m.group(3), "italic"))
            pos = m.end()
        if pos < len(line) or not segs:
            segs.append(Segment(line[pos:], "normal"))
        out.append(segs)
    return out


def split_live_buffer(raw: str) -> Tuple[str, str]:
    """Para streaming: devuelve (seguro_para_pintar, cola_pendiente).

    La cola contiene sufijos que podrían ser el inicio de un marcador aún incompleto: un ```
    a medio escribir (devuelto como "\\`\\`"), un backtick/asterisco final, o un carácter ASCII
    de escape a medio llegar ("\\x1", "\\x1b[3"). Pintar solo lo seguro evita el parpadeo/
    corruptela de la vista cuando el chunk corta un token por la mitad."""
    cut = len(raw)
    for n in (3, 2, 1):
        tail = raw[-n:]
        if tail and ("`" in tail or "*" in tail or "\\" in tail):
            cut = len(raw) - n
            break
    if cut > 0 and raw[cut - 1] == "\x1b":
        cut -= 1
    return raw[:cut], raw[cut:]


class Block:
    """Acción viva en Z1: cabecera animada (▸ Título...) + líneas de detalle; termina en ✓/✗."""

    def __init__(
        self, style: str, run_title: str, done_title: str, meta: str, ephemeral: bool
    ):
        self.style, self.run_title, self.done_title, self.meta, self.ephemeral = (
            style,
            run_title,
            done_title,
            meta,
            ephemeral,
        )
        self.state = "run"  # run | ok | err
        self.summary = ""
        self.header: List[Segment] = []
        self.summary_line: Optional[List[Segment]] = None
        self.details: List[List[Segment]] = []


def wrap_segments(segs: List[Segment], width: int) -> List[List[Segment]]:
    """Corta una línea lógica en filas visuales de `width` cols, conservando estilos. Expande tabs.

    Wrap por palabra: si cortar en el límite de `width` cae en medio de una palabra, retrocede
    hasta el último espacio de la fila y empieza la próxima ahí (la palabra entera baja completa).
    Si una palabra sola ya es más larga que `width`, no hay espacio posible: se corta duro como
    antes, para no trabarse en una línea infinita."""
    width = max(1, width)
    rows: List[List[Segment]] = []
    cur: List[Segment] = []
    col = 0

    def row_text(row: List[Segment]) -> str:
        return "".join(s.text for s in row)

    def flush_with_wordwrap() -> None:
        """Mueve a `rows` la fila `cur` ya llena; si termina en medio de palabra, devuelve
        la cola de esa palabra (lista de Segment) para que arranque la fila siguiente."""
        nonlocal cur, col
        text = row_text(cur)
        if text and text[-1] not in (" ", "\t") and " " in text.rstrip():
            cut = text.rstrip().rfind(" ") + 1
            # sólo partimos si dejamos algo razonable en esta fila (no por una sola letra)
            if cut > 0:
                carry_len = len(text) - cut
                carry: List[Segment] = []
                kept: List[Segment] = []
                remaining = cut
                for s in cur:
                    if remaining >= len(s.text):
                        kept.append(s)
                        remaining -= len(s.text)
                    elif remaining > 0:
                        kept.append(Segment(s.text[:remaining], s.style))
                        carry.append(Segment(s.text[remaining:], s.style))
                        remaining = 0
                    else:
                        carry.append(s)
                rows.append(kept)
                cur, col = carry, carry_len
                return
        rows.append(cur)
        cur, col = [], 0

    for seg in segs:
        text = seg.text.expandtabs(4)
        while text:
            if col >= width:
                flush_with_wordwrap()
            chunk, text = text[: width - col], text[width - col :]
            cur.append(Segment(chunk, seg.style))
            col += len(chunk)
    rows.append(cur)
    return rows


def format_banner_lines(
    workdir: str,
    context_name: str,
    mode: str,
    max_steps: int,
    width: int,
    verbose: str = "",
) -> List[str]:
    width = max(width, 20)
    top = "╭─ Gmini v0.1 " + "─" * max(0, width - 15) + "╮"
    bot = "╰" + "─" * max(0, width - 2) + "╯"
    info = f"workdir: {workdir} • agent: {context_name} · steps: {max_steps}"
    if verbose:
        info += f" · verbose: {verbose}"
    avail = max(1, width - 4)
    if len(info) > avail:
        info = info[: max(0, avail - 1)] + "…"
    mid = f"· {info.ljust(avail)} ·"
    help_line = "Listos para trabajar, @archivo o /help."
    return [top[:width], mid[:width], bot[:width], help_line[:width]]


def build_status_text(
    mode: str,
    key_label: str,
    model: str,
    tokens: int,
    cooldown_rpm: bool,
    rpd_label: Optional[str],
    rpm_label: str = "",
    turn: int = 0,
    step: str = "",
) -> str:
    bits = [f"T{turn}"]
    if step:
        bits.append(step)
    bits += [f"key:{key_label}", model, f"~{tokens} tok"]
    if rpm_label:
        bits.append(rpm_label)
    if rpd_label:
        bits.append(rpd_label)
    if cooldown_rpm:
        bits.append("cd")
    return "  •  ".join(bits)


def insert_char(buf: str, pos: int, ch: str) -> Tuple[str, int]:
    return buf[:pos] + ch + buf[pos:], pos + 1


def delete_before(buf: str, pos: int) -> Tuple[str, int]:
    return (buf, pos) if pos <= 0 else (buf[: pos - 1] + buf[pos:], pos - 1)


def delete_after(buf: str, pos: int) -> Tuple[str, int]:
    return (buf, pos) if pos >= len(buf) else (buf[:pos] + buf[pos + 1 :], pos)


def diff_lines(prev: str, new: str) -> List[str]:
    return list(
        difflib.unified_diff(
            prev.splitlines(), new.splitlines(), "antes", "después", lineterm="", n=2
        )
    )


def diff_style(line: str) -> str:
    if line.startswith("+") and not line.startswith("+++"):
        return "success"
    return "error" if line.startswith("-") and not line.startswith("---") else "dim"


def resolve_sandboxed_path(workdir: Path, user_path: str) -> Path:
    root = workdir.resolve()
    p = Path(user_path)
    cand = (root / p).resolve() if not p.is_absolute() else p.resolve()
    try:
        cand.relative_to(root)
    except ValueError:
        raise PermissionError(f"Ruta fuera del sandbox ({root}): {user_path}")
    return cand


def estimate_tokens(text: str) -> int:
    return max(1, len(text) // 4)


def mask_connect_line(line: str) -> str:
    """FIX 5: oculta la API key en eco e historial: '/connect AIza... alias' -> '/connect **** alias'."""
    parts = line.split()
    if parts and parts[0].lower() == "/connect" and len(parts) >= 2:
        return " ".join(["/connect", "****"] + parts[2:])
    return line


def build_contents(messages: List[Dict[str, Any]]) -> List[Dict[str, Any]]:
    """FIX 2: solo role+parts a la API (sin 'meta' ni otros campos internos)."""
    return [{"role": m["role"], "parts": m["parts"]} for m in messages]


class RateLimiter:
    """Ventana deslizante: máx `limit` llamadas HTTP en `window` s, por modelo."""

    def __init__(
        self,
        limit: int = 10,
        window: float = 60.0,
        margin: float = 1.0,
        clock: Callable[[], float] = time.monotonic,
    ):
        self.limit, self.window, self.margin, self.clock = limit, window, margin, clock
        self.calls: Dict[str, List[float]] = {}

    def _q(self, model: str) -> List[float]:
        q, now = self.calls.setdefault(model, []), self.clock()
        while q and now - q[0] >= self.window + self.margin:
            q.pop(0)
        return q

    def used(self, model: str) -> int:
        return len(self._q(model))

    def remaining(self, model: str, limit: Optional[int] = None) -> int:
        lim = limit if limit is not None else self.limit
        return max(0, lim - self.used(model))

    def next_slot_in(self, model: str, limit: Optional[int] = None) -> float:
        lim = limit if limit is not None else self.limit
        q = self._q(model)
        return (
            0.0
            if len(q) < lim
            else max(0.0, q[0] + self.window + self.margin - self.clock())
        )

    def full_reset_in(self, model: str) -> float:
        q = self._q(model)
        return max(0.0, q[-1] + self.window + self.margin - self.clock()) if q else 0.0

    def record(self, model: str) -> None:
        self._q(model).append(self.clock())

    def penalize(self, model: str, limit: Optional[int] = None) -> None:
        lim = limit if limit is not None else self.limit
        q, now = self._q(model), self.clock()
        q.extend([now] * max(0, lim - len(q)))

    def oldest_expires_in(self, model: str) -> float:
        """Segundos hasta que la llamada más vieja sale de la ventana (cuenta 60→0)."""
        q = self._q(model)
        return max(0.0, q[0] + self.window - self.clock()) if q else 0.0

    def label(self, model: str, limit: Optional[int] = None) -> str:
        """Minificado: 'RPM 3/10' + ' 22s' si hay ventana corriendo (sin '(quedan N)' ni la palabra 'reset')."""
        lim = limit if limit is not None else self.limit
        used = self.used(model)
        left = self.oldest_expires_in(model)
        return f"RPM {used}/{lim}" + (f" {int(-(-left // 1))}s" if left > 0 else "")


class PlanLimits:
    """Tu plan real por modelo (rpm_max, rpd_max), persistido en DB vía /plan.
    Modelo sin fila configurada -> usa el default (10 rpm / 500 rpd)."""

    def __init__(self, db: "Database", default_rpm: int = 10, default_rpd: int = 500):
        self.db, self.default_rpm, self.default_rpd = db, default_rpm, default_rpd

    def rpm_max(self, model: str) -> int:
        row = self.db.plan_limit(model)
        return int(row["rpm_max"]) if row else self.default_rpm

    def rpd_max(self, model: str) -> int:
        row = self.db.plan_limit(model)
        return int(row["rpd_max"]) if row else self.default_rpd

    def set(
        self, model: str, rpm_max: Optional[int] = None, rpd_max: Optional[int] = None
    ) -> None:
        self.db.save_plan_limit(
            model,
            rpm_max if rpm_max is not None else self.rpm_max(model),
            rpd_max if rpd_max is not None else self.rpd_max(model),
        )

    def is_configured(self, model: str) -> bool:
        return self.db.plan_limit(model) is not None

    def all_configured(self) -> List[sqlite3.Row]:
        return self.db.all_plan_limits()


class DailyUsage:
    """Contador RPD por (modelo, día calendario local), persistido en DB: sobrevive reinicios."""

    def __init__(self, db: "Database"):
        self.db = db

    @staticmethod
    def _today() -> str:
        return dt.date.today().isoformat()

    def used(self, model: str) -> int:
        return self.db.daily_count(model, self._today())

    def record(self, model: str) -> None:
        self.db.daily_increment(model, self._today())

    def reset_in(self) -> float:
        now = dt.datetime.now()
        tomorrow = dt.datetime.combine(now.date() + dt.timedelta(days=1), dt.time.min)
        return (tomorrow - now).total_seconds()

    def exceeds(self, model: str, plan: PlanLimits) -> bool:
        """Chequeo PREVENTIVO: True si ya alcanzamos el máximo del plan (evita el 429, no lo espera)."""
        return self.used(model) >= plan.rpd_max(model)

    def label(self, model: str, plan: PlanLimits) -> str:
        used, mx = self.used(model), plan.rpd_max(model)
        pct = (used / mx) if mx else 0.0
        base = f"RPD {used}/{mx}"
        if pct >= 0.8:
            secs = self.reset_in()
            h, rem = divmod(int(secs), 3600)
            m = rem // 60
            base = f"⚠ {base} ({int(pct * 100)}%) reset {h}h{m}m"
        return base


_SPEC = {
    # attention: doble beep MISMA frec — suena siempre (enfocado o no)
    "attention": {
        "seq": [(880, 50, 0.10, False), (880, 50, 0.20, False), (880, 120, 0.20, True)],
        "gap_ms": 5,
    },
    # success: un beep corto y sereno (C6, volumen bajo)
    "success": {"seq": [(1046, 150, 0.15, False)], "gap_ms": 0},
    # error: BOOM grave (G3 con caída), más largo que todo attention (~250ms)
    "error": {"seq": [(250, 50, 0.5, False), (250, 680, 0.4, True)], "gap_ms": 0},
    # warn: beep corto (D5)
    "warn": {"seq": [(587, 50, 0.25, False), (490, 100, 0.25, False)], "gap_ms": 0},
}


class Notifier:
    KINDS = ("attention", "success", "error", "warn")

    def __init__(self, enabled: bool = True, focus_gate: bool = True):
        self.enabled = enabled
        self.focus_gate = focus_gate
        # None = foco desconocido → suena. Cuando enchufes focus detection (CSI 1004),
        # el gate silencia success/warn/error si estás mirando; attention lo ignora SIEMPRE.
        self.focused: Optional[bool] = None
        self._player = self._detect_player()
        self._cache = Path(tempfile.gettempdir()) / "gmini_sounds"
        if self._player is not None:
            self._cache.mkdir(exist_ok=True)

    # ---------- API pública ----------
    def notify(self, kind: str, force: bool = False) -> Optional[threading.Thread]:
        try:
            """Fire-and-forget: no bloquea al caller (clave para ask_key). Devuelve el thread (solo para tests)."""
            if kind not in _SPEC or not self.enabled:
                return None
            if not force and kind != "attention" and self.focus_gate and self.focused:
                return None
            t = threading.Thread(target=self._play, args=(kind,), daemon=True)
            t.start()
            return t
        except Exception:
            return None

    # ---------- síntesis ----------
    @staticmethod
    def _synth(freq: float, ms: int, vol: float, decay: bool) -> bytes:
        sr, n = 44100, max(1, int(44100 * ms / 1000))
        edge = max(
            1, int(sr * 0.005)
        )  # 5ms de attack/release: evita el click de arranque
        out = bytearray()
        for i in range(n):
            env = 1.0
            if i < edge:
                env = i / edge
            elif decay:
                env = (1 - i / n) ** 1.6  # caída del "boom"
            elif i > n - edge:
                env = (n - i) / edge
            out += struct.pack(
                "<h", int(vol * 32767 * env * math.sin(2 * math.pi * freq * i / sr))
            )
        return bytes(out)

    def _wav(self, freq: float, ms: int, vol: float, decay: bool) -> Path:
        p = self._cache / f"{int(freq)}_{ms}_{int(vol * 100)}_{int(decay)}.wav"
        if not p.exists():
            with wave.open(str(p), "wb") as w:
                w.setnchannels(1)
                w.setsampwidth(2)
                w.setframerate(44100)
                w.writeframes(self._synth(freq, ms, vol, decay))
        return p

    # ---------- reproducción ----------
    @staticmethod
    def _detect_player() -> Optional[List[str]]:
        if sys.platform == "darwin":
            return ["afplay"]
        if sys.platform.startswith("win"):
            return None  # usa winsound
        for cand, flags in (("paplay", []), ("pw-play", []), ("aplay", ["-q"])):
            if shutil.which(cand):
                return [cand, *flags]
        return None

    def _play(self, kind: str) -> None:
        spec = _SPEC[kind]
        if self._player is None and not sys.platform.startswith("win"):
            sys.stdout.write("\a")
            sys.stdout.flush()  # último recurso: BEL de terminal
            return
        for i, (f, ms, vol, decay) in enumerate(spec["seq"]):
            path = self._wav(f, ms, vol, decay)
            if sys.platform.startswith("win"):
                import winsound

                winsound.PlaySound(str(path), winsound.SND_FILENAME)
            else:
                subprocess.run(
                    self._player + [str(path)], check=False, capture_output=True
                )
            if i < len(spec["seq"]) - 1 and spec["gap_ms"]:
                time.sleep(spec["gap_ms"] / 1000)


# ───────────────────────────── persistencia ─────────────────────────────


class KeyStore:
    def __init__(self, db: "Database", fallback_env: str = "GEMINA_APIKEY"):
        self.db, self.fallback_env = db, fallback_env

    @staticmethod
    def mask(api_key: str) -> str:
        return (
            ("*" * len(api_key))
            if len(api_key) <= 8
            else f"{api_key[:4]}...{api_key[-4:]}"
        )

    def connect(self, api_key: str, alias: Optional[str] = None) -> str:
        key = api_key.strip()
        if not key:
            raise ValueError("API key vacía.")
        fp = hashlib.sha256(key.encode("utf-8")).hexdigest()[:10]
        name = alias.strip() if alias else f"key-{fp[:6]}"
        self.db.save_key(name, key, fp)
        self.db.set_active_key(name)
        return name

    def switch(self, alias_or_index: str) -> str:
        names = [r["name"] for r in self.db.key_rows()]
        if alias_or_index.isdigit():
            idx = int(alias_or_index) - 1
            if 0 <= idx < len(names):
                alias_or_index = names[idx]
        if alias_or_index not in names:
            raise KeyError(f"No existe la API key '{alias_or_index}'.")
        self.db.set_active_key(alias_or_index)
        return alias_or_index

    def list_keys(self) -> List[Tuple[str, str, bool]]:
        active = self.db.active_key_row()
        active_name = active["name"] if active else None
        return [
            (r["name"], self.mask(r["key"]), r["name"] == active_name)
            for r in self.db.key_rows()
        ]

    def active_label(self) -> str:
        active = self.db.active_key_row()
        if active:
            return active["name"]
        for env in (self.fallback_env, "GEMINI_API_KEY"):
            if os.environ.get(env):
                return f"env:{env}"
        return "none"

    def resolve_key(self) -> Optional[str]:
        active = self.db.active_key_row()
        if active:
            return active["key"]
        for env in (self.fallback_env, "GEMINI_API_KEY"):
            if os.environ.get(env):
                return os.environ[env].strip()
        return None


class PersistentSettings:
    def __init__(self, path: Path):
        self.path = Path(path)
        self.data = self._load()

    def _load(self) -> Dict[str, Any]:
        if self.path.exists():
            try:
                raw = json.loads(self.path.read_text(encoding="utf-8"))
                if isinstance(raw, dict):
                    return raw
            except Exception:
                pass
        return {}

    def get(self, key: str, default: Any = None) -> Any:
        return self.data.get(key, default)

    def save(self, **updates: Any) -> None:
        self.data.update(updates)
        self.path.parent.mkdir(parents=True, exist_ok=True)
        tmp = self.path.with_suffix(".tmp")
        tmp.write_text(
            json.dumps(self.data, indent=2, ensure_ascii=False), encoding="utf-8"
        )
        os.replace(tmp, self.path)


# ───────────────────────────── tools ─────────────────────────────


@dataclass
class ToolResult:
    ok: bool
    output: str
    snapshot: Optional[Dict[str, Any]] = None
    user_cancelled: bool = False  # FIX cancel-loop: distingue "el usuario dijo que no" de un fallo técnico reintentable


class Tool(ABC):
    name: str
    description: str
    parameters: Dict[str, Any]

    @abstractmethod
    def execute(self, args: Dict[str, Any], ctx: "SessionContext") -> ToolResult:
        raise NotImplementedError

    def decl(self) -> Dict[str, Any]:
        return {
            "name": self.name,
            "description": self.description,
            "parameters": self.parameters,
        }


class ReadFileTool(Tool):
    name, description = (
        "read_file",
        "Lee un archivo dentro del workdir con numeración de líneas.",
    )
    parameters = {
        "type": "OBJECT",
        "properties": {
            "path": {"type": "STRING"},
            "start_line": {"type": "INTEGER"},
            "end_line": {"type": "INTEGER"},
        },
        "required": ["path"],
    }

    def execute(self, args: Dict[str, Any], ctx: "SessionContext") -> ToolResult:
        rel = str(args.get("path", ""))
        target = resolve_sandboxed_path(ctx.workdir, rel)
        if ctx.is_protected(target):
            return ToolResult(False, "Archivo interno de Gmini: acceso bloqueado.")
        if not target.is_file():
            return ToolResult(False, f"Archivo no encontrado: {rel}")
        start = max(1, int(args.get("start_line") or 1))
        lines = target.read_text(encoding="utf-8", errors="replace").splitlines()
        end = min(len(lines), int(args.get("end_line") or (start + 249)))
        key = f"{target}:{start}:{end}"
        if key in ctx.turn_read_cache:
            return ToolResult(True, f"[deduplicado en turno] {rel} L{start}-{end}")
        ctx.turn_read_cache.add(key)
        body = "\n".join(f"{i}: {lines[i - 1]}" for i in range(start, end + 1))[:12000]
        return ToolResult(True, body)


class WriteFileTool(Tool):
    name, description = (
        "write_file",
        "Crea o sobrescribe un archivo dentro del workdir.",
    )
    parameters = {
        "type": "OBJECT",
        "properties": {"path": {"type": "STRING"}, "content": {"type": "STRING"}},
        "required": ["path", "content"],
    }

    def execute(self, args: Dict[str, Any], ctx: "SessionContext") -> ToolResult:
        rel, content = str(args.get("path", "")), str(args.get("content", ""))
        target = resolve_sandboxed_path(ctx.workdir, rel)
        if ctx.is_protected(target):
            return ToolResult(False, "Archivo interno de Gmini: acceso bloqueado.")
        if target.is_dir():
            return ToolResult(False, f"{rel} es un directorio, no un archivo.")
        existed = target.exists()
        try:
            prev = (
                target.read_text(encoding="utf-8", errors="replace")
                if existed
                else None
            )
        except OSError as exc:
            return ToolResult(False, f"No se pudo leer {rel}: {exc}")
        if not ctx.confirm(
            f'⚠ write_file("{rel}") ¿Aplicar?', diff=diff_lines(prev or "", content)
        ):
            return ToolResult(
                False, "Escritura cancelada por el usuario.", user_cancelled=True
            )
        try:
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(content, encoding="utf-8")
        except OSError as exc:
            return ToolResult(False, f"No se pudo escribir {rel}: {exc}")
        ctx.turn_read_cache.clear()
        return ToolResult(
            True,
            f"Escrito {rel}.",
            snapshot={
                "action": "write",
                "path": str(target),
                "existed": existed,
                "prev": prev,
                "new": content,
            },
        )


class EditFileTool(Tool):
    name, description = (
        "edit_file",
        "Reemplaza exactamente old_text por new_text (debe ser único).",
    )
    parameters = {
        "type": "OBJECT",
        "properties": {
            "path": {"type": "STRING"},
            "old_text": {"type": "STRING"},
            "new_text": {"type": "STRING"},
        },
        "required": ["path", "old_text", "new_text"],
    }

    def execute(self, args: Dict[str, Any], ctx: "SessionContext") -> ToolResult:
        rel = str(args.get("path", ""))
        old_t, new_t = str(args.get("old_text", "")), str(args.get("new_text", ""))
        target = resolve_sandboxed_path(ctx.workdir, rel)
        if ctx.is_protected(target):
            return ToolResult(False, "Archivo interno de Gmini: acceso bloqueado.")
        if target.is_dir():
            return ToolResult(False, f"{rel} es un directorio, no un archivo.")
        if not target.exists():
            return ToolResult(False, f"Archivo no encontrado: {rel}")
        try:
            orig = target.read_text(encoding="utf-8", errors="replace")
        except OSError as exc:
            return ToolResult(False, f"No se pudo leer {rel}: {exc}")
        if orig.count(old_t) != 1:
            return ToolResult(
                False,
                f"old_text debe aparecer exactamente 1 vez en {rel} (hallado: {orig.count(old_t)}).",
            )
        new_content = orig.replace(old_t, new_t, 1)
        if not ctx.confirm(
            f'⚠ edit_file("{rel}") ¿Aplicar?', diff=diff_lines(orig, new_content)
        ):
            return ToolResult(
                False, "Edición cancelada por el usuario.", user_cancelled=True
            )
        try:
            target.write_text(new_content, encoding="utf-8")
        except OSError as exc:
            return ToolResult(False, f"No se pudo escribir {rel}: {exc}")
        ctx.turn_read_cache.clear()
        return ToolResult(
            True,
            f"Editado {rel}.",
            snapshot={
                "action": "edit",
                "path": str(target),
                "existed": True,
                "prev": orig,
                "new": new_content,
            },
        )


class RunBashTool(Tool):
    name, description = (
        "run_bash",
        "Ejecuta un comando de shell dentro del workdir (siempre pide confirmación).",
    )
    parameters = {
        "type": "OBJECT",
        "properties": {"command": {"type": "STRING"}, "timeout": {"type": "INTEGER"}},
        "required": ["command"],
    }

    def execute(self, args: Dict[str, Any], ctx: "SessionContext") -> ToolResult:
        cmd = str(args.get("command", "")).strip()
        if not cmd:
            return ToolResult(False, "Comando vacío.")
        if ctx.confirm_bash(cmd) == "cancel":
            return ToolResult(
                False, "Ejecución cancelada por el usuario.", user_cancelled=True
            )
        timeout = min(120, max(1, int(args.get("timeout") or 30)))
        try:
            proc = subprocess.run(
                cmd,
                shell=True,
                cwd=str(ctx.workdir),
                capture_output=True,
                text=True,
                errors="replace",
                timeout=timeout,
                env={
                    k: v
                    for k, v in os.environ.items()
                    if k not in ("GEMINA_APIKEY", "GEMINI_API_KEY")
                },
            )
            out = (
                (proc.stdout or "")
                + (f"\n[stderr]\n{proc.stderr}" if proc.stderr else "")
            ).strip()[:8000]
            return ToolResult(proc.returncode == 0, f"exit {proc.returncode}\n{out}")
        except subprocess.TimeoutExpired:
            return ToolResult(False, f"Timeout ({timeout}s).")


class CustomShellTool(Tool):
    """Tool definida por el usuario: una plantilla de bash con placeholders {param}.
    Se ejecuta exactamente igual que run_bash: siempre pasa por ctx.confirm_bash (el único gate)."""

    def __init__(self, row: "sqlite3.Row"):
        self.row_name, self.template = row["name"], row["template"]
        self.params: List[str] = json.loads(row["params"])
        self.name = f"custom_{self.row_name}"
        self.description = row["description"] or f"Tool custom: {self.template}"
        self.parameters = {
            "type": "OBJECT",
            "properties": {p: {"type": "STRING"} for p in self.params},
            "required": self.params,
        }

    def execute(self, args: Dict[str, Any], ctx: "SessionContext") -> ToolResult:
        try:
            cmd = self.template.format(**{p: str(args.get(p, "")) for p in self.params})
        except (KeyError, IndexError) as exc:
            return ToolResult(False, f"Plantilla mal formada ({self.row_name}): {exc}")
        if ctx.confirm_bash(cmd) == "cancel":
            return ToolResult(
                False, "Ejecución cancelada por el usuario.", user_cancelled=True
            )
        try:
            proc = subprocess.run(
                cmd,
                shell=True,
                cwd=str(ctx.workdir),
                capture_output=True,
                text=True,
                errors="replace",
                timeout=60,
                env={
                    k: v
                    for k, v in os.environ.items()
                    if k not in ("GEMINA_APIKEY", "GEMINI_API_KEY")
                },
            )
            out = (
                (proc.stdout or "")
                + (f"\n[stderr]\n{proc.stderr}" if proc.stderr else "")
            ).strip()[:8000]
            return ToolResult(proc.returncode == 0, f"exit {proc.returncode}\n{out}")
        except subprocess.TimeoutExpired:
            return ToolResult(False, "Timeout (60s).")


class ManageToolsTool(Tool):
    name, description = (
        "manage_tools",
        "Lista, habilita o deshabilita herramientas en la sesión.",
    )
    parameters = {
        "type": "OBJECT",
        "properties": {
            "action": {"type": "STRING", "enum": ["list", "enable", "disable"]},
            "tool_name": {"type": "STRING"},
        },
        "required": ["action"],
    }

    def execute(self, args: Dict[str, Any], ctx: "SessionContext") -> ToolResult:
        action, name = (
            str(args.get("action", "list")),
            str(args.get("tool_name", "")).strip(),
        )
        if action == "list":
            allowed = ctx.effective_tools()
            return ToolResult(True, json.dumps({k: (k in allowed) for k in ctx.tools}))
        if name not in ctx.tools or name == self.name:
            return ToolResult(False, f"Herramienta inválida: {name}")
        if action == "disable":
            ctx.disabled_tools.add(name)
        elif action == "enable":
            if name in ctx.locked_tools:
                return ToolResult(
                    False, f"{name} está bloqueada por el contexto (disabled_tools)."
                )
            if ctx.allowed_tools is not None and name not in ctx.allowed_tools:
                return ToolResult(
                    False, f"{name} no está en la lista blanca de este agente."
                )
            if name in STAGE_LOCKS.get(ctx.stage, frozenset()):
                return ToolResult(
                    False, f"{name} está bloqueada por el stage actual ({ctx.stage})."
                )
            ctx.disabled_tools.discard(name)
        else:
            return ToolResult(False, f"Acción inválida: {action}")
        return ToolResult(True, f"{action} OK para {name}.")


class ListAgentsTool(Tool):
    name, description = (
        "list_agents",
        "Lista los agentes/contextos existentes: prompt, modo y tools permitidas/bloqueadas.",
    )
    parameters = {"type": "OBJECT", "properties": {}, "required": []}

    def execute(self, args: Dict[str, Any], ctx: "SessionContext") -> ToolResult:
        rows = []
        for n in ctx.db.context_names():
            c = ctx.db.context(n)
            rows.append(
                {
                    "name": n,
                    "prompt": c["prompt"][:200],
                    "mode": c["mode"],
                    "allowed_tools": c["allowed_tools"],
                    "disabled_tools": c["disabled_tools"],
                }
            )
        return ToolResult(True, json.dumps(rows, ensure_ascii=False))


class CreateAgentTool(Tool):
    name = "create_agent"
    description = (
        "Crea (o pisa, con overwrite=true) un agente/contexto nuevo: nombre, prompt, y opcionalmente "
        "una lista blanca (allowed_tools: SOLO esas tools, todo lo demás queda bloqueado) o negra "
        "(disabled_tools). Pide confirmación como cualquier escritura."
    )
    parameters = {
        "type": "OBJECT",
        "properties": {
            "name": {
                "type": "STRING",
                "description": "minúsculas, sin espacios: letras/números/'-'/'_'",
            },
            "prompt": {
                "type": "STRING",
                "description": "2-4 líneas describiendo el trabajo del agente",
            },
            "allowed_tools": {
                "type": "ARRAY",
                "items": {"type": "STRING"},
                "description": "lista blanca; si se omite, sin restricción (como hoy)",
            },
            "disabled_tools": {"type": "ARRAY", "items": {"type": "STRING"}},
            "mode": {"type": "STRING", "enum": ["manual", "auto"]},
            "max_steps": {"type": "INTEGER"},
            "models": {
                "type": "ARRAY",
                "items": {"type": "STRING"},
                "description": "si se omite, copia los del agente que lo crea",
            },
            "overwrite": {"type": "BOOLEAN"},
        },
        "required": ["name", "prompt"],
    }

    def execute(self, args: Dict[str, Any], ctx: "SessionContext") -> ToolResult:
        name = str(args.get("name", "")).strip().lower()
        if not re.fullmatch(r"[a-z][a-z0-9_-]{1,30}", name):
            return ToolResult(
                False,
                "nombre inválido: minúsculas/números/'-'/'_', 2-31 caracteres, arranca con letra.",
            )
        exists = ctx.db.context(name) is not None
        if exists and not args.get("overwrite"):
            return ToolResult(
                False,
                f"'{name}' ya existe. Pasá overwrite=true si de verdad querés pisarlo.",
            )
        prompt = str(args.get("prompt", "")).strip()
        if len(prompt) < 10:
            return ToolResult(
                False, "prompt muy corto: describí en 2-4 líneas el trabajo del agente."
            )
        allowed_tools, disabled_tools = (
            args.get("allowed_tools"),
            (args.get("disabled_tools") or []),
        )
        bad = [t for t in (allowed_tools or []) + disabled_tools if t not in ctx.tools]
        if bad:
            return ToolResult(
                False,
                f"tools inexistentes: {', '.join(bad)} (usá list_agents o preguntale al usuario).",
            )
        mode = args.get("mode") if args.get("mode") in ("manual", "auto") else "manual"
        models = (
            args.get("models")
            or ctx.profile.get("models")
            or DEFAULT_FALLBACKS["general"]
        )
        verb = "pisar" if exists else "crear"
        if not ctx.confirm(f'⚠ create_agent: {verb} "{name}" ¿Aplicar?'):
            return ToolResult(
                False, "Creación cancelada por el usuario.", user_cancelled=True
            )
        ctx.db.save_context(
            {
                "name": name,
                "models": models,
                "prompt": prompt,
                "mode": mode,
                "max_steps": int(args.get("max_steps") or 8),
                "disabled_tools": disabled_tools,
                "compact_threshold": 65000,
                "allowed_tools": allowed_tools,
            }
        )
        return ToolResult(
            True,
            f"Agente '{name}' {'actualizado' if exists else 'creado'}. Usalo con /agent {name}.",
        )


def _is_plain_user(m: Dict[str, Any]) -> bool:
    parts = m.get("parts", [])
    return (
        m.get("role") == "user"
        and any("text" in p for p in parts)
        and not any("functionResponse" in p for p in parts)
    )


def new_id() -> str:
    return uuid.uuid4().hex[:12]


def _is_turn_start(m: Dict[str, Any]) -> bool:
    return _is_plain_user(m) and not (m.get("meta") or {}).get("compacted")


# keep_last y etiqueta por modo. "mini" = el original de siempre; "mecanico" y "smart" comparten
# keep_last=5 y el mismo esquema de campos (objetivo/requerimientos/decisiones/workstate);
# la diferencia entre esos dos es quién redacta esos campos (heurística vs. LLM), no la extracción.
COMPACT_KEEP_LAST = {"mini": 4, "mecanico": 5, "smart": 5}
COMPACT_TAG = {
    "mini": "COMPACTACIÓN MÍNIMA - 0 LLAMADAS LLM",
    "mecanico": "COMPACTACIÓN MECÁNICA - 0 LLAMADAS LLM (heurística, sin interpretar)",
    "smart": "COMPACTACIÓN SMART - 1 LLAMADA LLM",
}
_RAW_LISTS = ("files", "cmds", "pedidos", "ok", "fail")


def _split_turn(
    messages: List[Dict[str, Any]], keep_last: int
) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
    """Corta en el último inicio de turno que deja al menos `keep_last` mensajes recientes."""
    idx = len(messages) - keep_last
    while idx > 0 and not _is_turn_start(messages[idx]):
        idx -= 1
    return (messages[:idx], messages[idx:]) if idx > 0 else ([], messages)


def _extract_raw(older: List[Dict[str, Any]]) -> Dict[str, List[str]]:
    """Recorre los mensajes viejos y saca señales objetivas: pedidos, archivos tocados, comandos,
    y qué tool call salió ok/fail (zipeando functionCall con su functionResponse, en orden)."""
    data: Dict[str, List[str]] = {k: [] for k in _RAW_LISTS}
    pending: List[Tuple[str, str]] = []
    for m in older:
        meta = m.get("meta") or {}
        if meta.get("compacted"):
            prev = meta.get("summary") or {}
            for k in _RAW_LISTS:
                data[k].extend(prev.get(k, []))
            if (
                "summary" not in meta
            ):  # formato anterior a esta migración: se conserva el texto
                data["pedidos"].append(m["parts"][0].get("text", "")[:1500])
            continue
        for p in m.get("parts", []):
            txt = p.get("text", "")
            if m.get("role") == "user" and txt:
                data["pedidos"].append(txt.strip()[:240])
            fc = p.get("functionCall")
            if fc:
                fn, a = fc.get("name", ""), fc.get("args") or {}
                if a.get("path"):
                    data["files"].append(f"{fn}:{a['path']}")
                if fn == "run_bash" and a.get("command"):
                    data["cmds"].append(str(a["command"])[:80])
                pending.append((fn, tool_meta(fn, a)))
            fr = p.get("functionResponse")
            if fr:
                resp = fr.get("response") or {}
                fn2, desc2 = pending.pop(0) if pending else (fr.get("name", ""), "")
                label = f"{fn2} {desc2}".strip()
                (data["ok"] if resp.get("ok", True) else data["fail"]).append(
                    label[:100]
                )
                if fn2 == "run_bash" and data["cmds"]:
                    m_exit = re.match(r"exit\s+(\d+)", str(resp.get("output", "")))
                    if m_exit:
                        data["cmds"][-1] += f" -> exit {m_exit.group(1)}"
    return {
        "files": list(dict.fromkeys(data["files"]))[-30:],
        "cmds": data["cmds"][-20:],
        "pedidos": data["pedidos"][-15:],
        "ok": data["ok"][-20:],
        "fail": data["fail"][-20:],
    }


def _mechanical_fields(raw: Dict[str, List[str]]) -> Dict[str, Any]:
    """Heurística 0-LLM para objetivo/requerimientos/decisiones/workstate.
    activos y proximos_movimientos quedan SIEMPRE vacíos acá: inferir intención requiere LLM (modo smart)."""
    pedidos = raw["pedidos"]
    objetivo = (
        "\n".join(dict.fromkeys(p for p in (pedidos[:1] + pedidos[-1:]) if p))
        or "(sin pedidos en este tramo)"
    )
    return {
        "objetivo": objetivo,
        "requerimientos": pedidos[-5:],
        "decisiones": raw["ok"][-5:],
        "workstate": {
            "completados": raw["ok"][-10:],
            "activos": [],
            "bloqueados": raw["fail"][-10:],
            "proximos_movimientos": [],
            "archivos_importantes": raw["files"],
            "contexto_importante": raw["cmds"],
        },
    }


def compact_messages_extractive(
    messages: List[Dict[str, Any]],
    mode: str = "mini",
    llm_fields: Optional[Dict[str, Any]] = None,
) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
    """Compacta en el modo dado. Devuelve (mensajes_nuevos, data_usada).
    llm_fields: si viene (desde GminiApp.compact_smart), reemplaza objetivo/requerimientos/decisiones/workstate
    con lo que redactó el modelo; files/cmds/pedidos SIEMPRE son la extracción mecánica (nunca los inventa el LLM)."""
    keep_last = COMPACT_KEEP_LAST[mode]
    if len(messages) <= keep_last + 1:
        return list(messages), {}
    older, recent = _split_turn(messages, keep_last)
    if not older:
        return list(messages), {}
    raw = _extract_raw(older)
    data: Dict[str, Any] = dict(raw)  # files/cmds/pedidos/ok/fail siempre presentes
    if mode in ("mecanico", "smart"):
        data.update(llm_fields if llm_fields else _mechanical_fields(raw))
    head = f"[{COMPACT_TAG[mode]}]\n" + json.dumps(data, ensure_ascii=False)
    new_msgs = [
        {
            "role": "user",
            "parts": [{"text": head}],
            "mid": new_id(),
            "meta": {"compacted": True, "summary": data},
        },
        {
            "role": "model",
            "parts": [{"text": "Entendido, continúo con ese resumen."}],
            "mid": new_id(),
            "meta": {"compacted": True},
        },
    ] + recent
    return new_msgs, data


class ApiError(RuntimeError):
    def __init__(self, status: int, body: str):
        super().__init__(f"HTTP {status}: {body[:300]}")
        self.status, self.body = status, body


class RateLimitError(ApiError):
    pass


class GeminiNativeClient:
    def __init__(self, base_url: str = V1BETA_BASE, timeout: int = 90):
        self.base_url, self.timeout = base_url.rstrip("/"), timeout

    def stream_generate(
        self,
        api_key: str,
        model: str,
        contents: List[Dict[str, Any]],
        system_instruction: str,
        tools: List[Dict[str, Any]],
        on_thought: Callable[[str], None],
        on_retry: Callable[[str], None],
        on_text: Optional[Callable[[str], None]] = None,
        include_thoughts: bool = True,
    ) -> Tuple[List[Dict[str, Any]], Dict[str, int], str]:
        url = f"{self.base_url}/models/{model}:streamGenerateContent?alt=sse"
        payload: Dict[str, Any] = {
            "contents": contents,
            "systemInstruction": {"parts": [{"text": system_instruction}]},
        }
        if tools:
            payload["tools"] = [{"functionDeclarations": tools}]
        if include_thoughts and not model.startswith("gemma"):
            payload["generationConfig"] = {"thinkingConfig": {"includeThoughts": True}}
        req = urllib.request.Request(
            url,
            data=json.dumps(payload).encode("utf-8"),
            headers={"x-goog-api-key": api_key, "Content-Type": "application/json"},
            method="POST",
        )
        parts_out, usage, thought_buf = [], {}, []
        try:
            with urllib.request.urlopen(req, timeout=self.timeout) as resp:
                for raw in resp:
                    line = raw.decode("utf-8", errors="replace").strip()
                    if not line.startswith("data:"):
                        continue
                    data_str = line[5:].strip()
                    if not data_str or data_str == "[DONE]":
                        continue
                    chunk = json.loads(data_str)
                    meta = chunk.get("usageMetadata") or {}
                    if meta:
                        usage = {
                            "total_tokens": int(meta.get("totalTokenCount", 0)),
                            "prompt_tokens": int(meta.get("promptTokenCount", 0)),
                            "output_tokens": int(meta.get("candidatesTokenCount", 0)),
                            "thought_tokens": int(meta.get("thoughtsTokenCount", 0)),
                        }
                    for cand in chunk.get("candidates", []):
                        for part in (cand.get("content") or {}).get("parts", []):
                            if part.get("thought") and "text" in part:
                                thought_buf.append(part["text"])
                                on_thought(part["text"])
                            elif "functionCall" in part:
                                fc_part: Dict[str, Any] = {
                                    "functionCall": part["functionCall"]
                                }
                                if "thoughtSignature" in part:
                                    fc_part["thoughtSignature"] = part[
                                        "thoughtSignature"
                                    ]
                                parts_out.append(fc_part)
                            elif "text" in part:
                                self._add_text(parts_out, part)
                                if on_text:
                                    on_text(part["text"])
        except urllib.error.HTTPError as e:
            body = e.read().decode("utf-8", errors="replace")
            if e.code == 429:
                on_retry(f"HTTP 429 en {model}")
                raise RateLimitError(e.code, body) from e
            if e.code == 400 and include_thoughts and "thinking" in body.lower():
                # el modelo no soporta thinkingConfig: reintenta sin thoughts
                return self.stream_generate(
                    api_key,
                    model,
                    contents,
                    system_instruction,
                    tools,
                    on_thought,
                    on_retry,
                    on_text,
                    include_thoughts=False,
                )
            raise ApiError(e.code, body) from e
        except (OSError, http.client.HTTPException, ValueError) as e:
            raise ApiError(0, f"error de red o respuesta inválida: {e}") from e
        return parts_out, usage, "".join(thought_buf)

    @staticmethod
    def _add_text(parts_out: List[Dict[str, Any]], part: Dict[str, Any]) -> None:
        """Agrega texto en orden original; fusiona chunks contiguos sin firma."""
        sig = part.get("thoughtSignature")
        last = parts_out[-1] if parts_out else None
        if last is not None and set(last) == {"text"} and not sig:
            last["text"] += part["text"]
            return
        new: Dict[str, Any] = {"text": part["text"]}
        if sig:
            new["thoughtSignature"] = sig
        parts_out.append(new)

    def list_models(self, api_key: str) -> List[str]:
        req = urllib.request.Request(
            f"{self.base_url}/models", headers={"x-goog-api-key": api_key}, method="GET"
        )
        try:
            with urllib.request.urlopen(req, timeout=self.timeout) as resp:
                data = json.loads(resp.read().decode("utf-8", errors="replace"))
        except urllib.error.HTTPError as e:
            raise ApiError(e.code, e.read().decode("utf-8", errors="replace")) from e
        except (OSError, http.client.HTTPException, ValueError) as e:
            raise ApiError(0, f"error de red: {e}") from e
        names = [
            m.get("name", "").removeprefix("models/") for m in data.get("models", [])
        ]
        return sorted(n for n in names if n)


BASE_RULES = (
    "Eres Gmini, agente minimalista estilo asistente sobre Gemini v1beta.\n"
    "Herramientas: read_file, write_file, edit_file, run_bash, manage_tools."
)

DEFAULT_FALLBACKS = {
    "general": ["gemini-3.5-flash-lite", "gemini-3.1-flash-lite", "gemma-4-31b-it"],
    "code": [
        "gemini-4-hydrogen",
        "gemini-helium",
        "gemini-3.8-flash",
        "gemini-3.5-flash-lite",
    ],
    "planning": [
        "gemini-4-hydrogen",
        "gemini-helium",
        "gemini-3.8-flash",
        "gemini-3.5-flash-lite",
    ],
    "agentsmith": ["gemini-3.5-flash-lite", "gemini-3.1-flash-lite"],
}


# ───────────────────────────── base de datos ─────────────────────────────

DEFAULT_PROMPTS = {
    "code": (
        "Sos un programador trabajando sobre un repo existente. Antes de tocar un archivo, leelo. "
        "Hacé el cambio más chico que resuelva el pedido — no refactorices de más ni toques algo que no "
        "te pidieron. Después de escribir o editar, verificá con un comando (correr tests, lint, o al "
        "menos que el archivo compile/parsee) antes de decir que terminaste. Si el pedido es ambiguo, "
        "elegí la interpretación más razonable y decila en una línea antes de actuar, no preguntes por todo."
    ),
    "general": (
        "Respondé de forma clara y breve, en texto. Usá herramientas (leer/escribir archivos, bash) "
        "SOLO si el pedido realmente lo necesita — la mayoría de las preguntas se responden sin tocar "
        "el disco. Si no sabés algo con certeza, decilo en vez de inventar."
    ),
    "planning": (
        "Estás en etapa de planificación, no de ejecución: proponé una estructura (pasos, entidades, "
        "archivos que tocarías) ANTES de escribir código. No modifiques archivos ni corras comandos "
        "todavía, aunque te parezca obvio cómo seguir — esperá la confirmación del pedido explícito "
        "para pasar a /stage code. Terminá siempre preguntando si la estructura propuesta cierra."
    ),
    "agentsmith": (
        "Ayudás a diseñar y crear OTROS agentes (contextos) para esta app, no a programar vos mismo. "
        "Para cada agente nuevo, sacale al usuario: (1) el nombre corto en minúsculas sin espacios, "
        "(2) qué puede y qué NO puede hacer (en términos de tools: read_file, write_file, edit_file, "
        "run_bash — nunca asumas, preguntá), (3) un prompt de 2-4 líneas describiendo su trabajo. "
        "Con eso llamá a create_agent — vos sos el único agente que puede crear agentes nuevos; los "
        "que crees NO tienen este permiso salvo que se lo des explícitamente. Usá list_agents para "
        "evitar nombres duplicados o un alcance que ya cubre otro agente existente."
    ),
}
CONTEXT_FIELDS = (
    "models",
    "prompt",
    "mode",
    "max_steps",
    "disabled_tools",
    "compact_threshold",
    "allowed_tools",
)


class Database:
    def __init__(self, path: Path):
        self.path = Path(path).resolve()
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.cx = sqlite3.connect(str(self.path))
        self.cx.row_factory = sqlite3.Row
        self.cx.executescript("""
        CREATE TABLE IF NOT EXISTS contexts(name TEXT PRIMARY KEY, models TEXT, prompt TEXT, mode TEXT,
            max_steps INTEGER, disabled_tools TEXT, compact_threshold INTEGER, allowed_tools TEXT);
        CREATE TABLE IF NOT EXISTS prompt_versions(id INTEGER PRIMARY KEY, context TEXT, prompt TEXT, ts REAL);
        CREATE TABLE IF NOT EXISTS sessions(id TEXT PRIMARY KEY, data TEXT, updated REAL);
        CREATE TABLE IF NOT EXISTS messages(session TEXT, seq INTEGER, data TEXT, PRIMARY KEY(session, seq));
        CREATE TABLE IF NOT EXISTS log(id INTEGER PRIMARY KEY, session TEXT, turn INTEGER, kind TEXT, text TEXT,
            hidden INTEGER DEFAULT 0, ts REAL);
        CREATE TABLE IF NOT EXISTS changes(id INTEGER PRIMARY KEY, session TEXT, turn INTEGER, data TEXT,
            reverted INTEGER DEFAULT 0);
        CREATE TABLE IF NOT EXISTS events(id INTEGER PRIMARY KEY, session TEXT, ts REAL, type TEXT, data TEXT);
        CREATE TABLE IF NOT EXISTS keys(name TEXT PRIMARY KEY, key TEXT, fp TEXT, added_at REAL, is_active INTEGER DEFAULT 0);
        CREATE TABLE IF NOT EXISTS internal_logs(id INTEGER PRIMARY KEY, ts REAL, level TEXT, origin TEXT, message TEXT);
        CREATE TABLE IF NOT EXISTS custom_tools(name TEXT PRIMARY KEY, description TEXT, template TEXT, params TEXT, created_at REAL);
        CREATE TABLE IF NOT EXISTS plan_limits(model TEXT PRIMARY KEY, rpm_max INTEGER, rpd_max INTEGER);
        CREATE TABLE IF NOT EXISTS daily_usage(model TEXT, day TEXT, count INTEGER DEFAULT 0, PRIMARY KEY(model, day));
        CREATE TABLE IF NOT EXISTS theme_custom(role TEXT PRIMARY KEY, color TEXT, bold INTEGER, reverse INTEGER, dim INTEGER);
        """)
        try:
            os.chmod(self.path, 0o600)
        except OSError:
            pass
        # Migración: DBs creadas antes de este cambio no tienen la columna allowed_tools todavía.
        try:
            self.cx.execute("ALTER TABLE contexts ADD COLUMN allowed_tools TEXT")
        except sqlite3.OperationalError:
            pass  # ya existe
        # agentsmith es el único agente con lista blanca por default: solo puede mirar/crear agentes,
        # nunca tocar tu repo (ni siquiera leerlo) — así "generar agentes" no se mezcla con programar.
        default_allowed = {"agentsmith": ["list_agents", "create_agent"]}
        for name, models in DEFAULT_FALLBACKS.items():
            if not self.context(name):
                self.save_context(
                    {
                        "name": name,
                        "models": models,
                        "prompt": DEFAULT_PROMPTS[name],
                        "mode": "manual",
                        "max_steps": 8,
                        "disabled_tools": [],
                        "compact_threshold": 65000,
                        "allowed_tools": default_allowed.get(name),
                    }
                )
        # Migración: DBs creadas antes de este cambio quedaron con el viejo default (12000) grabado.
        # Si nunca lo tocaste a mano (sigue en el valor viejo exacto), lo subimos solos a 65000.
        with self.cx:
            self.cx.execute(
                "UPDATE contexts SET compact_threshold=65000 WHERE compact_threshold=12000"
            )

    def q(self, sql: str, *args: Any) -> List[sqlite3.Row]:
        with self.cx:
            return self.cx.execute(sql, args).fetchall()

    def context(self, name: str) -> Optional[Dict[str, Any]]:
        rows = self.q("SELECT * FROM contexts WHERE name=?", name)
        if not rows:
            return None
        c = dict(rows[0])
        c["models"], c["disabled_tools"] = (
            json.loads(c["models"]),
            json.loads(c["disabled_tools"]),
        )
        # allowed_tools: None = sin lista blanca (como siempre fue); una lista = SOLO esas tools, el resto bloqueado.
        c["allowed_tools"] = (
            json.loads(c["allowed_tools"]) if c.get("allowed_tools") else None
        )
        return c

    def context_names(self) -> List[str]:
        return [r["name"] for r in self.q("SELECT name FROM contexts ORDER BY name")]

    def save_context(self, c: Dict[str, Any]) -> None:
        old = self.context(c["name"])
        if not old or old["prompt"] != c["prompt"]:
            self.q(
                "INSERT INTO prompt_versions(context,prompt,ts) VALUES(?,?,?)",
                c["name"],
                c["prompt"],
                time.time(),
            )
        self.q(
            "INSERT OR REPLACE INTO contexts VALUES(?,?,?,?,?,?,?,?)",
            c["name"],
            json.dumps(c["models"]),
            c["prompt"],
            c["mode"],
            c["max_steps"],
            json.dumps(c["disabled_tools"]),
            c["compact_threshold"],
            json.dumps(c.get("allowed_tools"))
            if c.get("allowed_tools") is not None
            else None,
        )

    def save_session(
        self, sid: str, data: Dict[str, Any], messages: List[Dict[str, Any]]
    ) -> None:
        with self.cx:
            self.cx.execute(
                "INSERT OR REPLACE INTO sessions VALUES(?,?,?)",
                (sid, json.dumps(data, ensure_ascii=False), time.time()),
            )
            self.cx.execute("DELETE FROM messages WHERE session=?", (sid,))
            self.cx.executemany(
                "INSERT INTO messages VALUES(?,?,?)",
                [
                    (sid, i, json.dumps(m, ensure_ascii=False))
                    for i, m in enumerate(messages)
                ],
            )

    def delete_session(self, sid: str) -> bool:
        """Borra una sesión y TODO lo suyo (mensajes, log visible, cambios y eventos).
        Devuelve False si la sesión no existe. No toca internal_logs (auditoria global)."""
        if not self.q("SELECT 1 FROM sessions WHERE id=?", sid):
            return False
        with self.cx:
            self.cx.execute("DELETE FROM sessions WHERE id=?", (sid,))
            for table in ("messages", "log", "changes", "events"):
                self.cx.execute(f"DELETE FROM {table} WHERE session=?", (sid,))
        return True

    def add_log(self, sid: str, turn: int, kind: str, text: str) -> None:
        self.q(
            "INSERT INTO log(session,turn,kind,text,ts) VALUES(?,?,?,?,?)",
            sid,
            turn,
            kind,
            text,
            time.time(),
        )

    def add_change(self, sid: str, turn: int, snap: Dict[str, Any]) -> None:
        self.q(
            "INSERT INTO changes(session,turn,data) VALUES(?,?,?)",
            sid,
            turn,
            json.dumps(snap, ensure_ascii=False),
        )

    # ---- keys (antes gmini_keys.json, ahora plano en la DB) ----
    def key_rows(self) -> List[sqlite3.Row]:
        return self.q("SELECT * FROM keys ORDER BY added_at")

    def save_key(self, name: str, key: str, fp: str) -> None:
        self.q(
            "INSERT OR REPLACE INTO keys(name,key,fp,added_at,is_active) VALUES(?,?,?,?,"
            "COALESCE((SELECT is_active FROM keys WHERE name=?),0))",
            name,
            key,
            fp,
            time.time(),
            name,
        )

    def set_active_key(self, name: str) -> None:
        with self.cx:
            self.cx.execute("UPDATE keys SET is_active=0")
            self.cx.execute("UPDATE keys SET is_active=1 WHERE name=?", (name,))

    def active_key_row(self) -> Optional[sqlite3.Row]:
        rows = self.q("SELECT * FROM keys WHERE is_active=1")
        return rows[0] if rows else None

    # ---- internal_logs (errores de runtime, accesibles con /logs) ----
    def log_error(self, origin: str, message: str, level: str = "ERROR") -> None:
        try:
            self.q(
                "INSERT INTO internal_logs(ts,level,origin,message) VALUES(?,?,?,?)",
                time.time(),
                level,
                origin,
                str(message)[:4000],
            )
        except Exception:
            pass  # un fallo al loguear nunca debe tumbar la app

    def recent_logs(self, n: int = 20) -> List[sqlite3.Row]:
        return self.q("SELECT * FROM internal_logs ORDER BY id DESC LIMIT ?", n)[::-1]

    # ---- custom_tools (plantillas de bash que el usuario registra) ----
    def custom_tools_rows(self) -> List[sqlite3.Row]:
        return self.q("SELECT * FROM custom_tools ORDER BY name")

    def save_custom_tool(
        self, name: str, description: str, template: str, params: List[str]
    ) -> None:
        self.q(
            "INSERT OR REPLACE INTO custom_tools(name,description,template,params,created_at) VALUES(?,?,?,?,?)",
            name,
            description,
            template,
            json.dumps(params),
            time.time(),
        )

    def delete_custom_tool(self, name: str) -> None:
        self.q("DELETE FROM custom_tools WHERE name=?", name)

    # ---- plan_limits (/plan: tu cuota real por modelo, no lo que trae /models) ----
    def plan_limit(self, model: str) -> Optional[sqlite3.Row]:
        rows = self.q("SELECT * FROM plan_limits WHERE model=?", model)
        return rows[0] if rows else None

    def save_plan_limit(self, model: str, rpm_max: int, rpd_max: int) -> None:
        self.q(
            "INSERT OR REPLACE INTO plan_limits(model,rpm_max,rpd_max) VALUES(?,?,?)",
            model,
            rpm_max,
            rpd_max,
        )

    def all_plan_limits(self) -> List[sqlite3.Row]:
        return self.q("SELECT * FROM plan_limits ORDER BY model")

    # ---- daily_usage (RPD: contador persistente por modelo y día calendario) ----
    def daily_count(self, model: str, day: str) -> int:
        rows = self.q(
            "SELECT count FROM daily_usage WHERE model=? AND day=?", model, day
        )
        return int(rows[0]["count"]) if rows else 0

    def daily_increment(self, model: str, day: str) -> None:
        self.q(
            "INSERT INTO daily_usage(model,day,count) VALUES(?,?,1) "
            "ON CONFLICT(model,day) DO UPDATE SET count=count+1",
            model,
            day,
        )

    # ---- theme_custom (/theme edit: solo aplica cuando el tema activo es "custom") ----
    def theme_custom_all(self) -> Dict[str, Tuple[str, bool, bool, bool]]:
        return {
            r["role"]: (r["color"], bool(r["bold"]), bool(r["reverse"]), bool(r["dim"]))
            for r in self.q("SELECT * FROM theme_custom")
        }

    def theme_custom_set(
        self, role: str, color: str, bold: bool, reverse: bool, dim: bool
    ) -> None:
        self.q(
            "INSERT OR REPLACE INTO theme_custom(role,color,bold,reverse,dim) VALUES(?,?,?,?,?)",
            role,
            color,
            int(bold),
            int(reverse),
            int(dim),
        )

    def theme_custom_reset(self) -> None:
        self.q("DELETE FROM theme_custom")

    def migrate_json(self, folder: Path) -> int:
        """Importa las sesiones JSON anteriores (los archivos originales quedan intactos)."""
        done = 0
        for f in sorted(folder.glob("sess_*.json")):
            try:
                if self.q("SELECT 1 FROM sessions WHERE id=?", f.stem):
                    continue
                d = json.loads(f.read_text(encoding="utf-8"))
                msgs, turn, turns = d.get("messages", []), 0, []
                for m in msgs:
                    if _is_turn_start(m):
                        turn += 1
                        m.setdefault("meta", {})["turn"] = turn
                        self.add_log(
                            f.stem,
                            turn,
                            "user",
                            "\n".join(p.get("text", "") for p in m["parts"]),
                        )
                    else:
                        kind = (
                            "summary"
                            if (m.get("meta") or {}).get("compacted")
                            else "model"
                        )
                        for p in m.get("parts", []):
                            if p.get("text") and (
                                m.get("role") == "model" or kind == "summary"
                            ):
                                self.add_log(f.stem, turn, kind, p["text"])
                            elif "functionCall" in p:
                                fc = p["functionCall"]
                                self.add_log(
                                    f.stem,
                                    turn,
                                    "tool",
                                    f"{fc.get('name')} {tool_meta(fc.get('name'), fc.get('args') or {})}",
                                )
                    m.setdefault("mid", new_id())
                    turns.append(turn)
                for ev in d.get("events", []):
                    if (
                        ev.get("type") == "tool_snapshot"
                        and not ev.get("reverted")
                        and turns
                    ):
                        i = max(
                            0,
                            min(len(turns) - 1, int(ev.get("after_msg_index", 0)) - 1),
                        )
                        self.add_change(f.stem, turns[i], ev["snapshot"])
                data = {
                    k: d.get(k)
                    for k in ("workdir", "context", "mode", "max_steps", "fixed_model")
                }
                data.update(extra_prompt=d.get("custom_system_prompt"), turn_count=turn)
                self.save_session(f.stem, data, msgs)
                done += 1
            except (OSError, ValueError, KeyError, TypeError, AttributeError):
                continue
        return done


# ───────────────────────────── estado de sesión ─────────────────────────────

# Stage: transversal a la sesión, no al agente (ver SessionContext.apply_context). Nunca se le pide
# confirmación al modelo para esto — es un candado duro, igual que disabled_tools/allowed_tools.
STAGE_LOCKS: Dict[str, frozenset] = {
    "normal": frozenset(),
    "planning": frozenset({"write_file", "edit_file", "run_bash"}),
}


class SessionContext:
    def __init__(
        self,
        db: Database,
        workdir: Path,
        keystore: KeyStore,
        ui: "CursesUI",
        persistent: PersistentSettings,
        quota: Optional[Any] = None,
        protected: Optional[List[Path]] = None,
    ):
        self.db, self.workdir, self.keystore, self.ui, self.persistent, self.quota = (
            db,
            Path(workdir).resolve(),
            keystore,
            ui,
            persistent,
            quota,
        )
        self.protected = [Path(p).resolve() for p in (protected or [])] + [
            db.path,
            Path(str(db.path) + "-journal"),
        ]
        self.fixed_model = persistent.get("model")
        self.max_z1_lines = 3000
        self.rpm = RateLimiter(limit=int(persistent.get("rpm_limit", 10)))
        self.plan = PlanLimits(db)
        self.daily = DailyUsage(db)
        _v = persistent.get("verbose", "normal")
        self.verbose = _v if _v in ("less", "normal", "full") else "normal"
        self.tools: Dict[str, Tool] = {
            t.name: t
            for t in (
                ReadFileTool(),
                WriteFileTool(),
                EditFileTool(),
                RunBashTool(),
                ManageToolsTool(),
                ListAgentsTool(),
                CreateAgentTool(),
            )
        }
        self.reload_custom_tools()
        self.turn_read_cache: set[str] = set()
        self.always_bash = False
        self.last_cooldown_rpm = False
        self.last_cooldown_rpd = False
        self.session_id = ""
        name = persistent.get("context", "code")
        self.context_name = name if db.context(name) else "code"
        # Al abrir: retoma la última sesión (si sigue existiendo) en vez de crear una siempre nueva.
        # ctx.resumed le avisa al caller (main) que tiene que repintar Z1 con app.replay().
        last = persistent.get("last_session")
        if last and self.db.q("SELECT 1 FROM sessions WHERE id=?", last):
            self.load_session(last)
            self.resumed = True
        else:
            self.new_session()
            self.resumed = False

    def is_protected(self, p: Path) -> bool:
        return p.resolve() in self.protected

    NATIVE_TOOLS = (
        "read_file",
        "write_file",
        "edit_file",
        "run_bash",
        "manage_tools",
        "list_agents",
        "create_agent",
    )

    def reload_custom_tools(self) -> None:
        """Resincroniza self.tools con custom_tools de la DB (tras /tools add|rm), sin tocar las nativas."""
        for name in list(self.tools):
            if name not in self.NATIVE_TOOLS:
                del self.tools[name]
        for row in self.db.custom_tools_rows():
            t = CustomShellTool(row)
            if t.name not in self.tools:
                self.tools[t.name] = t

    @property
    def profile(self) -> Dict[str, Any]:
        return self.db.context(self.context_name) or self.db.context("code")

    def apply_context(self, name: str) -> None:
        c = self.db.context(name)
        if not c:
            raise KeyError(f"No existe el contexto '{name}'.")
        self.context_name, self.mode, self.max_steps = name, c["mode"], c["max_steps"]
        self.compact_threshold_tokens = c["compact_threshold"]
        self.locked_tools = set(c["disabled_tools"])
        self.disabled_tools = set(c["disabled_tools"])
        # None = sin lista blanca (el agente puede usar cualquier tool no deshabilitada, como siempre).
        # Una lista = SOLO esas tools; todo lo demás queda afuera aunque no esté en disabled_tools.
        self.allowed_tools: Optional[set] = (
            set(c["allowed_tools"]) if c["allowed_tools"] is not None else None
        )
        # self.stage NO se toca acá: es transversal a la sesión, no al agente — cambiar de agente no te
        # saca de /stage planning. Se inicializa en _reset_runtime() (sesión nueva) y se restaura en load_session().

    def effective_tools(self) -> set:
        """Las tools que el agente activo puede usar AHORA, cruzando lista blanca + lista negra + stage.
        Es la única fuente de verdad: tanto lo que se le declara a la API (tools_decl) como el chequeo
        de cada llamada real (en _run_turn) pasan por acá — así ninguno de los dos se puede desincronizar."""
        allowed = (
            set(self.tools)
            if self.allowed_tools is None
            else (set(self.tools) & self.allowed_tools)
        )
        return (allowed - self.disabled_tools) - STAGE_LOCKS.get(
            self.stage, frozenset()
        )

    def _reset_runtime(self) -> None:
        self.messages: List[Dict[str, Any]] = []
        self.undo_stack: List[Dict[str, Any]] = []
        self.turn_count = 0
        self.pending_continue = False
        self.custom_system_prompt: Optional[str] = None
        self._tok_base: Optional[Tuple[int, int]] = None
        self.turn_read_cache.clear()
        self.always_bash = False
        self.stage = "normal"  # /new siempre arranca sin restricción de stage; load_session() la restaura si había.

    def new_session(self) -> str:
        base = sid = f"sess_{dt.datetime.now().strftime('%Y%m%d_%H%M%S')}"
        n = 1
        while sid == self.session_id or self.db.q(
            "SELECT 1 FROM sessions WHERE id=?", sid
        ):
            n += 1
            sid = f"{base}_{n}"
        self.session_id = sid
        self._reset_runtime()
        self.apply_context(self.context_name)
        self.persistent.save(last_session=sid)
        return sid

    def persist(self) -> None:
        self.db.save_session(
            self.session_id,
            {
                "workdir": str(self.workdir),
                "context": self.context_name,
                "mode": self.mode,
                "max_steps": self.max_steps,
                "fixed_model": self.fixed_model,
                "extra_prompt": self.custom_system_prompt,
                "turn_count": self.turn_count,
                "undo_stack": self.undo_stack,
                "stage": self.stage,
            },
            self.messages,
        )

    def append_event(self, event_type: str, data: Dict[str, Any]) -> None:
        self.db.q(
            "INSERT INTO events(session,ts,type,data) VALUES(?,?,?,?)",
            self.session_id,
            time.time(),
            event_type,
            json.dumps(
                {"key_alias": self.keystore.active_label(), **data}, ensure_ascii=False
            ),
        )

    def load_session(self, sid: str) -> str:
        rows = self.db.q("SELECT data FROM sessions WHERE id=?", sid)
        if not rows:
            raise FileNotFoundError(f"Sesión no encontrada: {sid}")
        d = json.loads(rows[0]["data"])
        self._reset_runtime()
        self.session_id = sid
        name = d.get("context") or "code"
        self.apply_context(name if self.db.context(name) else "code")
        self.mode = d.get("mode") or self.mode
        self.max_steps = int(d.get("max_steps") or self.max_steps)
        self.fixed_model = d.get("fixed_model")
        self.custom_system_prompt = d.get("extra_prompt")
        self.turn_count = int(d.get("turn_count") or 0)
        self.undo_stack = d.get("undo_stack") or []
        self.stage = (
            d.get("stage") or "normal"
        )  # sesiones viejas sin este campo: "normal", sin romper nada
        self.messages = [
            json.loads(r["data"])
            for r in self.db.q(
                "SELECT data FROM messages WHERE session=? ORDER BY seq", sid
            )
        ]
        self.persistent.save(last_session=sid)
        return d.get("workdir") or ""

    def list_sessions(self) -> List[str]:
        return [
            r["id"]
            for r in self.db.q(
                "SELECT id FROM sessions s WHERE EXISTS(SELECT 1 FROM log l WHERE l.session=s.id) ORDER BY id"
            )
        ]

    def rm_session(self, sid: str) -> str:
        """Borra la sesión <sid>. Si era la activa, se crea una nueva en su lugar
        (y se limpia la vista). Devuelve un mensaje para mostrar; lanza si no existe."""
        if sid == self.session_id:
            if not self.confirm(
                f"¿Borrar la sesión ACTIVA {sid}? No hay vuelta atrás.", True
            ):
                return f"Cancelado: {sid} sigue en pie."
            if not self.db.delete_session(sid):
                raise FileNotFoundError(f"Sesión no encontrada: {sid}")
            new_sid = self.new_session()
            return f"Sesión {sid} borrada. Sesión nueva activa: {new_sid}"
        if not self.db.delete_session(sid):
            raise FileNotFoundError(f"Sesión no encontrada: {sid}")
        # si era la última usada guardada en prefs, evitar retomar un id fantasma
        if self.persistent.get("last_session") == sid:
            self.persistent.save(last_session=self.session_id)
        return f"Sesión {sid} borrada."

    def prompt_parts(self) -> List[Tuple[str, str]]:
        parts = [("base de Gmini", BASE_RULES)]
        if self.profile["prompt"]:
            parts.append((f"contexto '{self.context_name}'", self.profile["prompt"]))
        if self.custom_system_prompt:
            parts.append(("extra (/system-prompt)", self.custom_system_prompt))
        return parts

    def effective_system_prompt(self) -> str:
        return "\n\n".join(t for _, t in self.prompt_parts())

    def active_declarations(self) -> List[Dict[str, Any]]:
        allowed = self.effective_tools()
        return [t.decl() for k, t in self.tools.items() if k in allowed]

    def confirm(
        self, msg: str, force_prompt: bool = False, diff: Optional[List[str]] = None
    ) -> bool:
        """Confirmación sí/no (+ ver diff) para write_file/edit_file. Sin 'siempre': cada aplicación se revisa."""
        if not force_prompt and self.mode == "auto":
            return True
        opts = "sn" + ("d" if diff else "")
        labels = {"s": "[s]í", "n": "[n]o", "d": "ver [d]iff"}
        prompt = f"{msg}  " + " · ".join(labels[o] for o in opts)
        while True:
            ans = self.ui.ask_key(prompt, opts, default="n")
            if ans != "d":
                break
            for line in (diff or [])[:200]:
                self.ui.append(line, diff_style(line))
        return ans == "s"

    def confirm_bash(self, cmd: str) -> str:
        """El único gate real: TODO comando de bash pasa por acá, sin excepciones ni listas negras.
        once: se ejecuta esta vez. always: se ejecuta esta y toda futura mientras la sesión esté viva.
        cancel: no se ejecuta."""
        if self.always_bash:
            return "once"
        self.ui.append(f'⚠ run_bash("{cmd}")', "warn")
        prompt = "  ¿Ejecutar comando?  [o]nce · [a]lways (esta sesión) · [c]ancel"
        ans = self.ui.ask_key(prompt, "oac", default="c")
        if ans == "a":
            self.always_bash = True
            return "always"
        return "once" if ans == "o" else "cancel"

    def undo(self) -> str:
        start = next(
            (
                i
                for i in range(len(self.messages) - 1, -1, -1)
                if _is_turn_start(self.messages[i])
            ),
            None,
        )
        if start is None:
            return "No hay turnos para deshacer."
        turn = (self.messages[start].get("meta") or {}).get("turn", self.turn_count)
        rows = self.db.q(
            "SELECT id,data FROM changes WHERE session=? AND turn>=? AND reverted=0 ORDER BY id DESC",
            self.session_id,
            turn,
        )
        for r in rows:
            snap = json.loads(r["data"])
            target = Path(snap["path"])
            if not snap["existed"]:
                target.unlink(missing_ok=True)
            elif snap.get("prev") is not None:
                target.write_text(snap["prev"], encoding="utf-8")
            self.db.q("UPDATE changes SET reverted=1 WHERE id=?", r["id"])
        logs = [
            r["id"]
            for r in self.db.q(
                "SELECT id FROM log WHERE session=? AND turn>=? AND hidden=0",
                self.session_id,
                turn,
            )
        ]
        for i in logs:
            self.db.q("UPDATE log SET hidden=1 WHERE id=?", i)
        self.undo_stack.append(
            {
                "messages": self.messages[start:],
                "changes": [r["id"] for r in rows],
                "logs": logs,
                "turn_count": self.turn_count,
            }
        )
        del self.messages[start:]
        self.turn_count, self.pending_continue, self._tok_base = (
            max(0, turn - 1),
            False,
            None,
        )
        self.turn_read_cache.clear()
        self.persist()
        return f"Turno {turn} deshecho ({len(rows)} cambio(s) de archivo revertido(s)). /redo disponible."

    def redo(self) -> str:
        if not self.undo_stack:
            return "No hay /redo disponible."
        item = self.undo_stack.pop()
        self.messages.extend(item["messages"])
        for cid in reversed(item["changes"]):
            snap = json.loads(
                self.db.q("SELECT data FROM changes WHERE id=?", cid)[0]["data"]
            )
            target = Path(snap["path"])
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(snap["new"], encoding="utf-8")
            self.db.q("UPDATE changes SET reverted=0 WHERE id=?", cid)
        for i in item["logs"]:
            self.db.q("UPDATE log SET hidden=0 WHERE id=?", i)
        self.turn_count, self._tok_base = item["turn_count"], None
        self.persist()
        return f"Redo aplicado ({len(item['changes'])} cambio(s) de archivo reaplicado(s))."

    def compact(
        self, mode: str = "mecanico", llm_fields: Optional[Dict[str, Any]] = None
    ) -> Tuple[int, int]:
        """Compactación automática (al pasar el threshold) y /compact sin --dry-run llaman acá.
        mode: 'mini' | 'mecanico' | 'smart' (en 'smart', llm_fields viene de GminiApp.compact_smart)."""
        before = len(self.messages)
        new, _data = compact_messages_extractive(self.messages, mode, llm_fields)
        if len(new) != before or new != self.messages:
            self.messages, self._tok_base, self.undo_stack = new, None, []
        return before, len(self.messages)

    def estimate_history_tokens(self) -> int:
        """Tokens reales de la última llamada + estimación de lo agregado después; si no, estimación pura."""
        if self._tok_base and len(self.messages) >= self._tok_base[0]:
            n, real = self._tok_base
            tail = self.messages[n:]
            return real + (
                estimate_tokens(json.dumps(tail, ensure_ascii=False)) if tail else 0
            )
        return estimate_tokens(json.dumps(self.messages, ensure_ascii=False))


# ───────────────────────────── comandos ─────────────────────────────

# (color, bold, reverse, dim) por rol semántico. curses solo garantiza 8 colores base en casi
# cualquier terminal, así que las 3 paletas fijas son combinaciones de esos 8 + bold/reverse/dim,
# no tonos nuevos de verdad. "custom" no vive acá: se arma en DB (theme_custom), clonando "clasico".
# Se define ACÁ ARRIBA (y no cerca de CursesUI, donde se usa) porque ThemeCommand.details la
# referencia en el cuerpo de su clase, que se evalúa al cargar el módulo.
THEME_ROLES = (
    "bold",
    "italic",
    "code",
    "user",
    "info",
    "warn",
    "error",
    "success",
    "thinking",
    "banner",
    "h_think",
    "h_tool",
    "h_reply",
    "h_ok",
    "h_err",
    "h_warn",
    "chip_auto",
    "chip_manual",
    "p_auto",
    "p_manual",
)
THEME_COLORS = ("black", "red", "green", "yellow", "blue", "magenta", "cyan", "white")

THEMES: Dict[str, Dict[str, Tuple[str, bool, bool, bool]]] = {
    "clasico": {
        "bold": ("white", True, False, False),
        "italic": ("cyan", False, False, True),
        "code": ("cyan", False, False, False),
        "user": ("blue", True, False, False),
        "info": ("cyan", False, False, False),
        "warn": ("yellow", False, False, False),
        "error": ("red", False, False, False),
        "success": ("green", False, False, False),
        "thinking": ("magenta", False, False, False),
        "banner": ("cyan", True, False, False),
        "h_think": ("magenta", True, False, False),
        "h_tool": ("cyan", True, False, False),
        "h_reply": ("blue", True, False, False),
        "h_ok": ("green", True, False, False),
        "h_err": ("red", True, False, False),
        "h_warn": ("yellow", True, False, False),
        "chip_auto": ("yellow", True, True, False),
        "chip_manual": ("cyan", True, True, False),
        "p_auto": ("yellow", True, False, False),
        "p_manual": ("cyan", True, False, False),
    },
    "calido": {
        "bold": ("yellow", True, False, False),
        "italic": ("yellow", False, False, True),
        "code": ("yellow", False, False, False),
        "user": ("red", True, False, False),
        "info": ("yellow", False, False, False),
        "warn": ("yellow", True, False, False),
        "error": ("red", True, False, False),
        "success": ("green", False, False, False),
        "thinking": ("magenta", True, False, False),
        "banner": ("red", True, False, False),
        "h_think": ("magenta", True, False, False),
        "h_tool": ("yellow", True, False, False),
        "h_reply": ("red", True, False, False),
        "h_ok": ("green", True, False, False),
        "h_err": ("red", True, False, False),
        "h_warn": ("yellow", True, False, False),
        "chip_auto": ("yellow", True, True, False),
        "chip_manual": ("yellow", True, True, False),
        "p_auto": ("yellow", True, False, False),
        "p_manual": ("red", True, False, False),
    },
    "alto_contraste": {
        "bold": ("white", True, False, False),
        "italic": ("yellow", False, False, False),
        "code": ("white", True, False, False),
        "user": ("white", True, True, False),
        "info": ("white", True, False, False),
        "warn": ("yellow", False, True, False),
        "error": ("red", False, True, False),
        "success": ("green", True, False, False),
        "thinking": ("white", False, False, True),
        "banner": ("white", False, True, False),
        "h_think": ("white", False, True, False),
        "h_tool": ("white", True, True, False),
        "h_reply": ("white", False, True, False),
        "h_ok": ("green", False, True, False),
        "h_err": ("red", False, True, False),
        "h_warn": ("yellow", False, True, False),
        "chip_auto": ("yellow", True, True, False),
        "chip_manual": ("white", False, True, False),
        "p_auto": ("yellow", False, True, False),
        "p_manual": ("white", False, True, False),
    },
}


def resolve_theme(
    db: "Database", persistent: "PersistentSettings"
) -> Tuple[str, Dict[str, Tuple[str, bool, bool, bool]]]:
    """Nombre activo + su mapeo rol->(color,bold,reverse,dim). 'custom' parte de 'clasico' y
    pisa con lo que haya en la tabla theme_custom (rol por rol, nunca hace falta configurarlos todos)."""
    name = persistent.get("theme", "clasico")
    if name == "custom":
        merged = dict(THEMES["clasico"])
        merged.update(db.theme_custom_all())
        return name, merged
    return name, THEMES.get(name, THEMES["clasico"])


class Command(ABC):
    name: str
    summary: str  # 1 línea corta, SIN el uso completo (eso va en `details`) — se ve en /help general
    details: str = (
        ""  # uso extendido, multilínea si hace falta — se ve con /help <comando>
    )
    group: str = (
        "General"  # ÚNICA fuente de verdad del grupo: se declara acá, no en otro lado
    )

    @abstractmethod
    def execute(self, args: List[str], app: "GminiApp") -> Optional[bool]:
        raise NotImplementedError


class HelpCommand(Command):
    name, summary = "/help", "[comando]: lista todo, o el detalle completo de uno solo"
    GROUP_ORDER = ("Sesiones", "Turnos", "Contexto", "Ajustes", "General")

    def execute(self, args: List[str], app: "GminiApp") -> None:
        if args:
            key = args[0] if args[0].startswith("/") else "/" + args[0]
            c = app.registry.by_name.get(key)
            if not c:
                app.ui.append(
                    f"no existe '{key}'. /help sin argumentos lista todos.", "error"
                )
                return
            app.ui.append(f"{c.name}  [{c.group}]", "bold")
            app.ui.append(f"  {c.summary}", "info")
            if c.details:
                app.ui.append(c.details, "dim")
            return

        width = max(len(c.name) for c in app.registry.by_name.values())
        for group in self.GROUP_ORDER:
            cmds = sorted(
                (c for c in app.registry.by_name.values() if c.group == group),
                key=lambda c: c.name,
            )
            if not cmds:
                continue
            app.ui.append(group, "bold")
            for c in cmds:
                app.ui.append(f"  {c.name:<{width}}  {c.summary}", "info")
        app.ui.append(
            "Teclas: Tab completa · ↑↓ eligen · Esc cierra · Ctrl-J nueva línea · PgUp/PgDn desplazan",
            "dim",
        )
        app.ui.append("/help <comando> te muestra el uso completo de uno solo.", "dim")


class ExitCommand(Command):
    name, summary, group = "/exit", "cierra Gmini (igual que /quit)", "General"

    def execute(self, args: List[str], app: "GminiApp") -> bool:
        return False


class QuitCommand(ExitCommand):
    name, summary, group = "/quit", "cierra Gmini (igual que /exit)", "General"


class NewSessionCommand(Command):
    name, summary, group = (
        "/new",
        "sesión nueva: limpia vista, historial y prompt extra",
        "Sesiones",
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        sid = app.ctx.new_session()
        app.ui.clear()
        app.ui.append(f"Nueva sesión: {sid}", "success")


class SessionsCommand(Command):
    name, summary, group = (
        "/sessions",
        "lista | use <id> restaura | rm <id> borra",
        "Sesiones",
    )
    details = (
        "/sessions                 → lista (la activa marcada con *)\n"
        "  /sessions use <id>        → restaura y muestra la charla\n"
        "  /sessions rm <id>         → borra la sesión y todo su historial (pide confirmación\n"
        "                              si es la activa; al borrar la activa se crea una nueva)\n"
        "  /sessions rm --all-older-than <N> → limpia las N sesiones más antiguas (nunca la activa)"
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        ctx = app.ctx
        if len(args) >= 2 and args[0] == "use":
            workdir = ctx.load_session(args[1])
            app.replay()
            app.ui.append(f"Sesión restaurada: {ctx.session_id}", "success")
            if workdir and workdir != str(ctx.workdir):
                app.ui.append(
                    f"Ojo: se creó en {workdir}; el workdir actual es {ctx.workdir}.",
                    "warn",
                )
            return
        if len(args) >= 2 and args[0] == "rm" and args[1] != "--all-older-than":
            prev_sid = ctx.session_id
            msg = ctx.rm_session(args[1])
            if msg.startswith("Sesión"):
                # si borramos la activa (o una con la vista cargada), repintar lo que sigue
                app.ui.clear()
                if ctx.session_id == prev_sid:
                    app.replay()
                app.refresh_status()
            app.ui.append(msg, "success" if msg.startswith("Sesión") else "info")
            return
        if len(args) >= 4 and args[0] == "rm" and args[1] == "--all-older-than":
            try:
                keep = max(1, int(args[3]))
            except ValueError:
                app.ui.append("uso: /sessions rm --all-older-than <N>", "error")
                return
            doomed = [s for s in ctx.list_sessions()[:-keep] if s != ctx.session_id]
            if not doomed:
                app.ui.append("No hay sesiones antiguas que borrar.", "info")
                return
            if not ctx.confirm(f"¿Borrar {len(doomed)} sesión(es) antiguas?", True):
                app.ui.append("Cancelado.", "info")
                return
            for sid in doomed:
                ctx.db.delete_session(sid)
            app.ui.append(
                f"{len(doomed)} sesión(es) borradas (se conservó la activa).", "success"
            )
            return
        if args:
            app.ui.append(
                "uso: /sessions | use <id> | rm <id> | rm --all-older-than <N>", "error"
            )
            return
        for sid in ctx.list_sessions():
            first = ctx.db.q(
                "SELECT text FROM log WHERE session=? AND kind='user' ORDER BY id LIMIT 1",
                sid,
            )
            title = " ".join(first[0]["text"].split())[:50] if first else ""
            app.ui.append(f" {'*' if sid == ctx.session_id else ' '} {sid}  {title}")


class SearchCommand(Command):
    name, summary, group = (
        "/search",
        "/search <texto>: busca en todas las sesiones",
        "Sesiones",
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        needle = " ".join(args).strip()
        if not needle:
            app.ui.append("uso: /search <texto>", "error")
            return
        rows = app.ctx.db.q(
            "SELECT session,kind,text FROM log WHERE hidden=0 AND instr(lower(text), lower(?))>0 "
            "ORDER BY id DESC LIMIT 30",
            needle,
        )
        for r in rows:
            flat = " ".join(r["text"].split())
            i = max(0, flat.lower().find(needle.lower()) - 30)
            app.ui.append(f" {r['session']}  [{r['kind']}] {flat[i : i + 90]}")
        app.ui.append(
            f"{len(rows)} resultado(s). /sessions use <id> para abrir una.", "info"
        )


class ExportCommand(Command):
    name, summary, group = (
        "/export",
        "/export [archivo]: exporta la charla a Markdown",
        "Sesiones",
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        ctx = app.ctx
        rel = args[0] if args else f"{ctx.session_id}.md"
        target = resolve_sandboxed_path(ctx.workdir, rel)
        if ctx.is_protected(target):
            raise PermissionError("archivo interno de Gmini")
        if target.exists() and not ctx.confirm(f"{rel} ya existe ¿Sobrescribir?", True):
            return
        titles = {
            "user": "Vos",
            "model": "Gmini",
            "tool": "Herramienta",
            "summary": "Resumen",
        }
        rows = ctx.db.q(
            "SELECT kind,text FROM log WHERE session=? AND hidden=0 ORDER BY id",
            ctx.session_id,
        )
        body = "\n\n".join(
            f"### {titles.get(r['kind'], r['kind'])}\n\n{r['text']}" for r in rows
        )
        target.write_text(f"# {ctx.session_id}\n\n{body}\n", encoding="utf-8")
        app.ui.append(f"Exportado a {rel}", "success")


class ClearCommand(Command):
    name, summary, group = (
        "/clear",
        "limpia solo la vista (no borra mensajes ni archivos)",
        "Sesiones",
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        app.ui.clear()


class ContextCommand(Command):
    name, summary, group = (
        "/context",
        "<nombre> | list | show [n] | new <n> | edit <n> [campo] [valor]",
        "Contexto",
    )
    FIELDS = {
        "modelos": "models",
        "prompt": "prompt",
        "modo": "mode",
        "pasos": "max_steps",
        "tools_off": "disabled_tools",
        "tools_on": "allowed_tools",
        "compact": "compact_threshold",
    }

    def execute(self, args: List[str], app: "GminiApp") -> None:
        ctx, ui = app.ctx, app.ui
        sub = args[0] if args else "list"
        if sub == "list":
            for n in ctx.db.context_names():
                c = ctx.db.context(n)
                ui.append(
                    f" {'*' if n == ctx.context_name else ' '} {n:<14} {c['models'][0]}"
                )
        elif sub == "show":
            name = args[1] if len(args) > 1 else ctx.context_name
            c = ctx.db.context(name)
            if not c:
                raise KeyError(f"No existe el contexto '{name}'.")
            n = ctx.db.q(
                "SELECT COUNT(*) n FROM prompt_versions WHERE context=?", name
            )[0]["n"]
            ui.append(f"Contexto {name}", "bold")
            ui.append(
                f" modelos: {', '.join(c['models'])}\n modo: {c['mode']} · pasos: {c['max_steps']} · "
                f"compact: {c['compact_threshold']} tok\n"
                f" tools_on: {', '.join(c['allowed_tools']) if c['allowed_tools'] is not None else '(todas, sin lista blanca)'}\n"
                f" tools_off: {', '.join(c['disabled_tools']) or '-'}\n"
                f" prompt ({n} versión/es):\n{c['prompt'] or '(vacío)'}"
            )
        elif sub == "new":
            self._new(args[1:], app)
        elif sub == "edit":
            self._edit(args[1:], app)
        else:
            ctx.apply_context(sub)
            ctx.persistent.save(context=sub)
            ctx.append_event("context_change", {"context": sub})
            ui.append(f"contexto: {sub} (guardado)", "success")

    def _new(self, args: List[str], app: "GminiApp") -> None:
        ctx, ui = app.ctx, app.ui
        name = args[0] if args else ""
        if not re.fullmatch(r"[A-Za-z0-9_\-]{1,30}", name) or name in (
            "list",
            "show",
            "new",
            "edit",
        ):
            ui.append("uso: /context new <nombre> (letras, números, - o _)", "error")
            return
        if ctx.db.context(name):
            ui.append(f"'{name}' ya existe. Usá /context edit {name}.", "error")
            return
        models = ui.ask_text("Modelos separados por coma (el primero es el principal):")
        prompt = ui.ask_text(
            "Prompt del contexto (texto o @archivo; Ctrl-J = nueva línea):"
        )
        c = {
            "name": name,
            "models": self._value(
                app, "models", models or ",".join(DEFAULT_FALLBACKS["general"])
            ),
            "prompt": self._value(app, "prompt", prompt),
            "mode": "manual",
            "max_steps": 8,
            "disabled_tools": [],
            "compact_threshold": 65000,
        }
        ctx.db.save_context(c)
        ui.append(f"Contexto '{name}' creado. Activalo con /context {name}.", "success")

    def _edit(self, args: List[str], app: "GminiApp") -> None:
        ctx, ui = app.ctx, app.ui
        c = ctx.db.context(args[0]) if args else None
        if not c:
            ui.append("uso: /context edit <nombre> [campo] [valor]", "error")
            return
        field = (
            args[1]
            if len(args) > 1
            else ui.ask_text(f"Campo ({', '.join(self.FIELDS)}):")
        )
        if field not in self.FIELDS:
            ui.append(f"Campo inválido. Opciones: {', '.join(self.FIELDS)}", "error")
            return
        key = self.FIELDS[field]
        raw = (
            " ".join(args[2:])
            if len(args) > 2
            else ui.ask_text(f"Nuevo valor de {field} (vacío cancela):")
        )
        if not raw:
            ui.append("sin cambios.", "info")
            return
        c[key] = self._value(app, key, raw)
        ctx.db.save_context(c)
        if c["name"] == ctx.context_name:
            ctx.apply_context(c["name"])
        ui.append(f"{c['name']}: {field} actualizado.", "success")

    @staticmethod
    def _value(app: "GminiApp", key: str, raw: str) -> Any:
        raw = raw.strip()
        if key == "prompt":
            if raw.startswith("@"):
                return app.read_prompt_file(raw[1:])
            return "" if raw == "-" else raw
        if key == "allowed_tools":
            if raw.strip() == "-":
                return None  # "-" = sin lista blanca (restaura el comportamiento de siempre)
            items = [x.strip() for x in raw.split(",") if x.strip()]
            if any(x not in app.ctx.tools for x in items):
                raise ValueError(f"herramientas válidas: {', '.join(app.ctx.tools)}")
            return items
        if key in ("models", "disabled_tools"):
            items = [
                x.strip() for x in raw.split(",") if x.strip() and x.strip() != "-"
            ]
            if key == "models" and not items:
                raise ValueError("hace falta al menos un modelo")
            if key == "disabled_tools" and any(x not in app.ctx.tools for x in items):
                raise ValueError(
                    f"herramientas válidas: {', '.join(app.ctx.tools)} (o - para ninguna)"
                )
            return items
        if key == "mode":
            if raw not in ("manual", "auto"):
                raise ValueError("modo: manual o auto")
            return raw
        return max(1 if key == "max_steps" else 1000, int(raw))


class AgentCommand(ContextCommand):
    """Un 'agente' y un 'contexto' son la misma entidad (prompt=persona, models, mode, tools permitidas).
    /agent es el nombre preferido; /context sigue andando igual por compatibilidad."""

    name, summary, group = (
        "/agent",
        "<nombre> | list | show [n] | new <n> | edit <n> [campo] [valor]",
        "Contexto",
    )


class LogsCommand(Command):
    name, summary, group = (
        "/logs",
        "[n]: últimos n errores internos (default 20)",
        "Ajustes",
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        n = int(args[0]) if args and args[0].isdigit() else 20
        rows = app.ctx.db.recent_logs(n)
        if not rows:
            app.ui.append("Sin errores registrados.", "info")
            return
        for r in rows:
            ts = dt.datetime.fromtimestamp(r["ts"]).strftime("%Y-%m-%d %H:%M")
            app.ui.append(
                f"{ts}  {r['level']:<5}  {r['origin']:<20}  {r['message']}", "dim"
            )


class SpawnCommand(Command):
    name, summary, group = (
        "/spawn",
        "<agente> <prompt...>: corre un subagente aparte (sin historial)",
        "Contexto",
    )
    details = "una sola llamada, con el contexto del agente dado, sin mezclarse con el historial de esta sesión."

    def execute(self, args: List[str], app: "GminiApp") -> None:
        ctx, ui = app.ctx, app.ui
        if len(args) < 2:
            ui.append("uso: /spawn <agente> <prompt>", "error")
            return
        agent_name, prompt = args[0], " ".join(args[1:])
        agent = ctx.db.context(agent_name)
        if not agent:
            ui.append(f"No existe el agente '{agent_name}'. Mirá /agent list.", "error")
            return
        api_key = ctx.keystore.resolve_key()
        if not api_key:
            ui.append("Sin API key activa. Usa /connect <apikey>.", "error")
            return
        model = agent["models"][0]
        system_instruction = BASE_RULES + "\n\n" + (agent["prompt"] or "")
        ui.append(f"▸ /spawn {agent_name} ({model})…", "warn")
        try:
            parts_out, usage, _ = app.client.stream_generate(
                api_key=api_key,
                model=model,
                contents=[{"role": "user", "parts": [{"text": prompt}]}],
                system_instruction=system_instruction,
                tools=[],
                on_thought=lambda t: None,
                on_retry=lambda m: ui.append(m, "dim"),
            )
            ctx.rpm.record(model)
            text = (
                "\n".join(p.get("text", "") for p in parts_out if "text" in p).strip()
                or "(sin texto)"
            )
            ui.append(f"✓ {agent_name} → {text}", "success")
            ctx.append_event(
                "spawn", {"agent": agent_name, "model": model, "usage": usage}
            )
        except ApiError as exc:
            ctx.db.log_error(f"spawn:{agent_name}", str(exc))
            ui.append(f"✗ /spawn {agent_name}: {exc}", "error")


class PromptCommand(Command):
    name, summary, group = (
        "/prompt",
        "muestra el system prompt activo y de dónde sale cada parte",
        "Contexto",
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        for origin, text in app.ctx.prompt_parts():
            app.ui.append(f"── {origin} ──", "info")
            app.ui.append(text)
        app.ui.append(
            f"~{estimate_tokens(app.ctx.effective_system_prompt())} tokens", "dim"
        )


class ModelCommand(Command):
    name, summary, group = (
        "/model",
        "<nombre>: fija el modelo | auto: libera (ambos persisten)",
        "Ajustes",
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        if not args:
            app.ui.append(f"modelo actual: {app.ctx.fixed_model or 'auto'}", "info")
            return
        value = None if args[0] == "auto" else args[0]
        app.ctx.fixed_model = value
        app.persistent.save(model=value)
        app.ui.append(
            f"modelo: {value or 'auto (fallback por contexto/cuota)'} (guardado)",
            "success",
        )


class ModeCommand(Command):
    name, summary, group = (
        "/mode",
        "<manual|auto>: confirma o autoacepta cambios de archivo/bash",
        "Ajustes",
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        if args and args[0] in ("manual", "auto"):
            app.ctx.mode = args[0]
            app.ui.append(
                "modo automático: se autoaceptan modificaciones"
                if args[0] == "auto"
                else "modo manual",
                "warn" if args[0] == "auto" else "info",
            )
        else:
            app.ui.append("uso: /mode manual|auto", "error")


class StageCommand(Command):
    name, summary, group = (
        "/stage",
        "normal|planning: bloquea escribir/editar/bash sin importar el agente",
        "Ajustes",
    )
    details = (
        "Transversal a la sesión, no al agente: cambiar de /agent no te saca de un stage.\n"
        "normal   → el agente activo tiene los permisos que ya tenía (default)\n"
        "planning → write_file/edit_file/run_bash quedan bloqueados aunque el agente los permita;\n"
        "           usalo para la etapa de 'pensar antes de codear'. Volvé con /stage normal."
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        ctx, ui = app.ctx, app.ui
        if not args:
            locked = sorted(STAGE_LOCKS.get(ctx.stage, frozenset()))
            ui.append(
                f"stage: {ctx.stage}"
                + (f"  (bloqueadas: {', '.join(locked)})" if locked else ""),
                "info",
            )
            return
        if args[0] not in STAGE_LOCKS:
            ui.append(f"uso: /stage {'|'.join(STAGE_LOCKS)}", "error")
            return
        ctx.stage = args[0]
        ctx.persist()
        ctx.append_event("stage_change", {"stage": ctx.stage})
        locked = sorted(STAGE_LOCKS[ctx.stage])
        ui.append(
            f"stage: {ctx.stage}"
            + (
                f" — bloqueadas: {', '.join(locked)}"
                if locked
                else " — sin restricciones extra"
            ),
            "warn" if locked else "success",
        )


class ConfigCommand(Command):
    name, summary, group = (
        "/config",
        "max_steps <N> | compact <N> | verbose <modo> | markdown <on|off>",
        "Ajustes",
    )
    details = (
        "max_steps <N>              → tope de pasos por turno. Se guarda en el agente ACTIVO\n"
        "                              (igual que /agent edit <nombre> pasos <N>): cada agente puede\n"
        "                              tener su propio valor, no es un ajuste global.\n"
        "compact <N>                → tokens de historial a partir de los que se autocompacta.\n"
        "                              También por agente (igual que /agent edit <nombre> compact <N>).\n"
        "verbose <less|normal|full> → less: 1 línea viva · normal: detalle y colapsa al terminar · full: nunca colapsa\n"
        "                              (esto sí es global, no por agente)\n"
        "markdown <on|off>          → off = texto plano, sin negrita/cursiva/código inline (global, persiste)\n"
        "sound <on|off>             → activa|desactiva notificaciones sonoras"
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        ctx, ui = app.ctx, app.ui
        if len(args) >= 2 and args[0] == "max_steps" and args[1].isdigit():
            self._save_agent_field(app, "max_steps", max(1, int(args[1])))
            ui.append(
                f"max_steps: {ctx.max_steps} (guardado en el agente '{ctx.context_name}')",
                "success",
            )
        elif len(args) >= 2 and args[0] == "compact" and args[1].isdigit():
            self._save_agent_field(app, "compact_threshold", max(1000, int(args[1])))
            ui.append(
                f"compact: {ctx.compact_threshold_tokens} tok (guardado en el agente '{ctx.context_name}')",
                "success",
            )
        elif (
            len(args) >= 2
            and args[0] == "verbose"
            and args[1] in ("less", "normal", "full")
        ):
            ctx.verbose = args[1]
            app.persistent.save(verbose=args[1])
            ui.append(f"verbose: {args[1]} (guardado, global)", "success")
        elif args and args[0] == "verbose":
            ui.append(
                "less: 1 línea viva · normal: ves el detalle y colapsa al terminar · full: nunca colapsa",
                "info",
            )
        elif args and args[0] in ("max_steps", "compact"):
            ui.append(
                f"uso: /config {args[0]} <N>  (se guarda para el agente activo '{ctx.context_name}')",
                "info",
            )
        elif len(args) >= 2 and args[0] == "markdown" and args[1] in ("on", "off"):
            ui.markdown_enabled = args[1] == "on"
            app.persistent.save(markdown=ui.markdown_enabled)
            ui.append(
                f"markdown: {args[1]} (guardado, global)"
                + (
                    ""
                    if args[1] == "on"
                    else " — texto plano, sin negrita/cursiva/código inline"
                ),
                "success",
            )
        elif len(args) >= 2 and args[0] == "sound" and args[1] in ("on", "off"):
            app.notifier.enabled = args[1] == "on"
            app.persistent.save(sound=app.notifier.enabled)
            ui.append(f"sound: {args[1]} (guardado)", "success")
            if app.notifier.enabled:
                app.notifier.notify("attention", force=True)
        else:
            ui.append(
                "uso: /config max_steps <N> | /config compact <N> | /config verbose <less|normal|full> | "
                "/config markdown <on|off>  | /config sound <on|off>",
                "error",
            )

    @staticmethod
    def _save_agent_field(app: "GminiApp", field: str, value: int) -> None:
        """max_steps y compact_threshold son por-agente (tabla contexts), no globales: escribimos sobre
        el agente activo, igual que haría /agent edit <nombre> pasos|compact <valor>, y lo reflejamos
        también en la sesión en curso para que se note el cambio sin reiniciar."""
        ctx = app.ctx
        c = ctx.profile
        c[field] = value
        ctx.db.save_context(c)
        if field == "max_steps":
            ctx.max_steps = value
        else:
            ctx.compact_threshold_tokens = value
        ctx.persist()


class SystemPromptCommand(Command):
    name, summary, group = (
        "/system-prompt",
        "<archivo|reset>: agrega o quita reglas extra de la sesión",
        "Contexto",
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        if not args:
            app.ui.append("uso: /system-prompt <archivo|reset>", "error")
            return
        app.ctx.custom_system_prompt = (
            None if args[0] == "reset" else app.read_prompt_file(args[0])
        )
        app.ctx.persist()
        app.ui.append(
            "prompt extra quitado."
            if args[0] == "reset"
            else f"prompt extra cargado de {args[0]}.",
            "success",
        )


class CompactCommand(Command):
    name, summary, group = (
        "/compact",
        "mini | (nada) | smart [--dry-run]: compacta el historial",
        "Sesiones",
    )
    details = (
        "mini    → solo archivos/cmds/pedidos (gratis, 0 llamadas)\n"
        "(nada)  → + objetivo/decisiones/workstate heurístico (gratis, 0 llamadas)\n"
        "smart   → igual, pero objetivo/decisiones/workstate los redacta el LLM (1 llamada, consume RPM/RPD)\n"
        "--dry-run → en cualquiera de los 3, muestra el resultado sin aplicarlo"
    )
    MODES = ("mini", "mecanico", "smart")

    def execute(self, args: List[str], app: "GminiApp") -> None:
        ctx, ui = app.ctx, app.ui
        dry = "--dry-run" in args
        words = [a for a in args if a != "--dry-run"]
        mode = words[0] if words and words[0] in self.MODES else "mecanico"
        if words and words[0] not in self.MODES:
            ui.append(
                f"modo inválido '{words[0]}'. Usá: mini | (sin argumento) | smart",
                "error",
            )
            return

        llm_fields = None
        if mode == "smart":
            if dry:
                ui.append(
                    "[dry-run] smart no hace la llamada real; mostrando cómo quedaría con heurística mecánica.",
                    "dim",
                )
            else:
                api_key = ctx.keystore.resolve_key()
                if not api_key:
                    ui.append("Sin API key activa. Usa /connect <apikey>.", "error")
                    return
                try:
                    llm_fields = app.compact_smart_fields(api_key)
                except ApiError as exc:
                    ctx.db.log_error("compact:smart", str(exc))
                    ui.append(
                        f"Falló la llamada LLM ({exc}); uso la heurística mecánica en su lugar.",
                        "warn",
                    )

        if dry:
            comp, data = compact_messages_extractive(ctx.messages, mode, llm_fields)
            ui.append(f"[dry-run {mode}] {len(ctx.messages)} -> {len(comp)}", "info")
            if data:
                ui.append(json.dumps(data, ensure_ascii=False, indent=2)[:2000], "dim")
            return

        before, after = ctx.compact(mode, llm_fields)
        ctx.persist()
        ctx.append_event(
            f"compact_{mode}",
            {
                "before": before,
                "after": after,
                "llm": mode == "smart" and llm_fields is not None,
            },
        )
        ui.append(f"compactado ({mode}): {before} -> {after}", "success")


class ConnectCommand(Command):
    name, summary, group = (
        "/connect",
        "<apikey> [alias]: agrega y activa una API key",
        "Ajustes",
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        if not args:
            app.ui.append("uso: /connect <apikey> [alias]", "error")
            return
        alias = args[1] if len(args) >= 2 else None
        name = app.ctx.keystore.connect(args[0], alias=alias)
        app.ui.append(f"Conectado a API key '{name}'.", "success")


class KeysCommand(Command):
    name, summary, group = (
        "/keys",
        "lista las keys | use <alias|n>: alterna de API key",
        "Ajustes",
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        if len(args) >= 2 and args[0] == "use":
            name = app.ctx.keystore.switch(args[1])
            app.ui.append(f"API key activa: {name}", "success")
        else:
            for n, m, act in app.ctx.keystore.list_keys():
                app.ui.append(f" {'*' if act else ' '} {n} ({m})", "normal")


class ModelsCommand(Command):
    name, summary, group = (
        "/models",
        "modelos de tu cuenta: 'en tu plan' vs 'fuera de plan'",
        "Ajustes",
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        ctx = app.ctx
        api_key = ctx.keystore.resolve_key()
        if not api_key:
            app.ui.append("Sin API key activa. Usa /connect <apikey>.", "error")
            return
        try:
            names = app.client.list_models(api_key)
        except ApiError as exc:
            ctx.db.log_error("cmd:/models", str(exc))
            app.ui.append(f"Error consultando /models: {exc}", "error")
            return
        configured = {r["model"] for r in ctx.plan.all_configured()}
        in_plan = [n for n in names if n in configured]
        out_plan = [n for n in names if n not in configured]
        app.ui.append(
            f"En tu plan ({len(in_plan)}) — con rpm/rpd configurado en /plan:", "bold"
        )
        for i, name in enumerate(in_plan, start=1):
            app.ui.append(
                f" {i:>3}  {name}  (rpm={ctx.plan.rpm_max(name)} rpd={ctx.plan.rpd_max(name)})",
                "success",
            )
        app.ui.append(
            f"Fuera de plan ({len(out_plan)}) — existen en tu cuenta pero sin configurar "
            f"(usarían el default rpm={ctx.plan.default_rpm}/rpd={ctx.plan.default_rpd} si los usás):",
            "bold",
        )
        for i, name in enumerate(out_plan, start=1):
            app.ui.append(f" {i:>3}  {name}", "dim")


class UndoCommand(Command):
    name, summary, group = (
        "/undo",
        "deshace el último mensaje/cambio (crea un fork)",
        "Turnos",
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        app.ui.append(app.ctx.undo(), "warn")


class RedoCommand(Command):
    name, summary, group = (
        "/redo",
        "rehace el último /undo si no se envió un mensaje nuevo",
        "Turnos",
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        app.ui.append(app.ctx.redo(), "info")


class SaveCommand(Command):
    name, summary, group = (
        "/save",
        "fuerza guardar la sesión actual a disco",
        "Sesiones",
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        app.ctx.persist()
        app.ui.append(f"Guardado en {app.ctx.db.path}", "success")


class RpmCommand(Command):
    name, summary, group = (
        "/rpm",
        "estado RPM+RPD del modelo activo y de todo modelo con actividad",
        "Ajustes",
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        ctx, rl = app.ctx, app.ctx.rpm
        if args and args[0].isdigit():
            app.ui.append(
                "/rpm <N> fue reemplazado por /plan set <modelo> rpm=<N> (límite por modelo, no global).",
                "warn",
            )
            return
        active = app.pick_model(ctx.estimate_history_tokens()) or "-"
        models = sorted(set(rl.calls) | {active} - {"-"})
        for m in models:
            lim = ctx.plan.rpm_max(m)
            line = f" {m:<28} {rl.label(m, lim)}"
            app.ui.append(line + ("  ← activo" if m == active else ""), "info")
            app.ui.append(f"   {ctx.daily.label(m, ctx.plan)}", "info")
        app.ui.append(
            f"turnos: {ctx.turn_count} | /plan show para ver/editar los límites configurados",
            "info",
        )


class ThemeCommand(Command):
    name, summary, group = (
        "/theme",
        "colores de la interfaz: clásico, cálido, alto contraste o custom",
        "Ajustes",
    )
    details = (
        "/theme                → activo + lista de los 4\n"
        "/theme set <nombre>   → clasico | calido | alto_contraste | custom\n"
        "/theme edit <rol> color=X bold=0/1 reverse=0/1 dim=0/1  → solo pisa sobre 'custom'\n"
        f"roles: {', '.join(THEME_ROLES)}\ncolores: {', '.join(THEME_COLORS)}"
    )
    ALL = ("clasico", "calido", "alto_contraste", "custom")

    def execute(self, args: List[str], app: "GminiApp") -> None:
        ui, db, persistent = app.ui, app.ctx.db, app.persistent
        sub = args[0] if args else "show"

        if sub == "set":
            if len(args) < 2 or args[1] not in self.ALL:
                ui.append(f"uso: /theme set <{'|'.join(self.ALL)}>", "error")
                return
            name = args[1]
            if name == "custom" and not db.theme_custom_all():
                ui.append(
                    f"'custom' está vacío todavía: lo clono de '{ui.theme_name}' para que edites desde ahí.",
                    "info",
                )
                for role, (color, bold, reverse, dim) in (
                    THEMES.get(ui.theme_name) or THEMES["clasico"]
                ).items():
                    db.theme_custom_set(role, color, bold, reverse, dim)
            persistent.save(theme=name)
            ui.apply_theme(*resolve_theme(db, persistent))
            ui.append(f"tema: {name}", "success")
            return

        if sub == "edit":
            if ui.theme_name != "custom":
                ui.append(
                    "/theme edit solo pisa 'custom'. Primero: /theme set custom (clona el tema activo).",
                    "error",
                )
                return
            if len(args) < 2 or args[1] not in THEME_ROLES:
                ui.append(f"rol inválido. Son: {', '.join(THEME_ROLES)}", "error")
                return
            role = args[1]
            cur_color, cur_bold, cur_rev, cur_dim = ui.theme.get(
                role, THEMES["clasico"][role]
            )
            color, bold, reverse, dim = cur_color, cur_bold, cur_rev, cur_dim
            for kv in args[2:]:
                if kv.startswith("color=") and kv[6:] in THEME_COLORS:
                    color = kv[6:]
                elif kv.startswith("bold="):
                    bold = kv[5:] == "1"
                elif kv.startswith("reverse="):
                    reverse = kv[8:] == "1"
                elif kv.startswith("dim="):
                    dim = kv[4:] == "1"
            db.theme_custom_set(role, color, bold, reverse, dim)
            ui.apply_theme(*resolve_theme(db, persistent))
            ui.append(
                f"custom.{role} = color={color} bold={int(bold)} reverse={int(reverse)} dim={int(dim)}",
                "success",
            )
            return

        ui.append(
            f"activo: {ui.theme_name}  (disponibles: {', '.join(self.ALL)})", "info"
        )
        if ui.theme_name == "custom":
            for role in THEME_ROLES:
                color, bold, reverse, dim = ui.theme.get(role, THEMES["clasico"][role])
                ui.append(
                    f"  {role:<12} color={color:<8} bold={int(bold)} reverse={int(reverse)} dim={int(dim)}",
                    "dim",
                )
        ui.append("colores válidos: " + ", ".join(THEME_COLORS), "dim")


class PlanCommand(Command):
    name, summary, group = (
        "/plan",
        "tu cuota real por modelo (rpm/rpd), la que usa /rpm y /models",
        "Ajustes",
    )
    details = (
        "/plan                              → lista lo configurado\n"
        "/plan set <modelo> rpm=N rpd=N     → guarda el límite real de tu plan para ese modelo\n"
        "sin fila configurada → usa el default (rpm=10, rpd=500)"
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        ctx, ui, plan = app.ctx, app.ui, app.ctx.plan
        sub = args[0] if args else "show"
        if sub == "set":
            if len(args) < 2:
                ui.append(
                    "uso: /plan set <modelo> rpm=N rpd=N (al menos uno de los dos)",
                    "error",
                )
                return
            model = args[1]
            rpm_new = rpd_new = None
            for kv in args[2:]:
                if kv.startswith("rpm="):
                    rpm_new = max(1, int(kv[4:]))
                elif kv.startswith("rpd="):
                    rpd_new = max(1, int(kv[4:]))
            if rpm_new is None and rpd_new is None:
                ui.append("uso: /plan set <modelo> rpm=N rpd=N", "error")
                return
            plan.set(model, rpm_new, rpd_new)
            ui.append(
                f"{model}: rpm_max={plan.rpm_max(model)} rpd_max={plan.rpd_max(model)} (guardado)",
                "success",
            )
            return
        rows = plan.all_configured()
        if not rows:
            ui.append(
                f"Sin modelos configurados: todos usan el default (rpm={plan.default_rpm}, rpd={plan.default_rpd}).",
                "info",
            )
            ui.append(
                "Configurá el tuyo con: /plan set <modelo> rpm=15 rpd=1500", "dim"
            )
            return
        for r in rows:
            ui.append(
                f" {r['model']:<28} rpm={r['rpm_max']:<4} rpd={r['rpd_max']}", "info"
            )
        ui.append(
            f"Modelos sin fila acá usan el default (rpm={plan.default_rpm}, rpd={plan.default_rpd}).",
            "dim",
        )


class ContinueCommand(Command):
    name, summary, group = (
        "/continue",
        "retoma el turno cortado (max_steps, error o Ctrl-C)",
        "Turnos",
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        ctx = app.ctx
        if not ctx.pending_continue or not ctx.messages:
            app.ui.append("nada que retomar.", "info")
            return
        app.drop_dangling_call()
        app.run_turn("", is_retry=True)


class RetryCommand(Command):
    name, summary, group = (
        "/retry",
        "deshace la última respuesta y reenvía el último pedido",
        "Turnos",
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        ctx = app.ctx
        start = next((m for m in reversed(ctx.messages) if _is_turn_start(m)), None)
        if not start:
            app.ui.append("no hay pedido para reintentar.", "info")
            return
        turn = (start.get("meta") or {}).get("turn", ctx.turn_count)
        row = ctx.db.q(
            "SELECT text FROM log WHERE session=? AND turn=? AND kind='user' AND hidden=0",
            ctx.session_id,
            turn,
        )
        text = row[0]["text"] if row else start["parts"][0].get("text", "")
        app.ui.append(ctx.undo(), "warn")
        app.run_turn(text)


class DiffCommand(Command):
    name, summary, group = (
        "/diff",
        "muestra los cambios de archivos de la sesión",
        "Turnos",
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        files: Dict[str, List[str]] = {}
        for r in app.ctx.db.q(
            "SELECT data FROM changes WHERE session=? AND reverted=0 ORDER BY id",
            app.ctx.session_id,
        ):
            d = json.loads(r["data"])
            files.setdefault(d["path"], [d.get("prev") or "", ""])[1] = (
                d.get("new") or ""
            )
        if not files:
            app.ui.append("sin cambios de archivos en esta sesión.", "info")
        for path, (prev, new) in files.items():
            app.ui.append(f"── {path}", "info")
            lines = diff_lines(prev, new)
            for line in lines[:200]:
                app.ui.append(line, diff_style(line))
            if len(lines) > 200:
                app.ui.append(f"… +{len(lines) - 200} líneas", "dim")


class ToolsCommand(Command):
    name, summary, group = (
        "/tools",
        "[on|off <n>] | add <n> <desc> <plantilla> | rm <n>",
        "Ajustes",
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        ctx = app.ctx
        if args and args[0] == "add":
            self._add(args[1:], app)
            return
        if len(args) == 2 and args[0] == "rm":
            self._rm(args[1], app)
            return
        if len(args) >= 2 and args[0] in ("on", "off") and args[1] in ctx.tools:
            (ctx.disabled_tools.discard if args[0] == "on" else ctx.disabled_tools.add)(
                args[1]
            )
        elif args:
            app.ui.append(
                f"uso: /tools [on|off <{'|'.join(ctx.tools)}>] | add <nombre> <desc> <plantilla> | rm <nombre>",
                "error",
            )
            return
        for n in ctx.tools:
            app.ui.append(f" {'✗' if n in ctx.disabled_tools else '✓'} {n}")

    def _add(self, args: List[str], app: "GminiApp") -> None:
        ui = app.ui
        if len(args) < 3:
            ui.append(
                "uso: /tools add <nombre> <descripción> <plantilla con {params}>",
                "error",
            )
            return
        name, desc, template = args[0], args[1], " ".join(args[2:])
        if not re.fullmatch(r"[A-Za-z0-9_\-]{1,30}", name):
            ui.append("nombre inválido (letras, números, - o _).", "error")
            return
        params = re.findall(r"\{(\w+)\}", template)
        app.ctx.db.save_custom_tool(name, desc, template, params)
        app.ctx.reload_custom_tools()
        ui.append(
            f"Tool 'custom_{name}' registrada. Params detectados: {', '.join(params) or '(ninguno)'}.",
            "success",
        )

    def _rm(self, name: str, app: "GminiApp") -> None:
        app.ctx.db.delete_custom_tool(name)
        app.ctx.reload_custom_tools()
        app.ui.append(f"Tool 'custom_{name}' eliminada.", "success")


class StatusCommand(Command):
    name, summary, group = (
        "/status",
        "resumen de sesión, contexto, modelo, tokens y RPM",
        "Ajustes",
    )

    def execute(self, args: List[str], app: "GminiApp") -> None:
        c = app.ctx
        tokens = c.estimate_history_tokens()
        model = app.pick_model(tokens) or "-"
        app.ui.append(
            f" sesión: {c.session_id} · turnos: {c.turn_count} · mensajes: {len(c.messages)}\n"
            f" contexto: {c.context_name} · modo: {c.mode} · pasos: {c.max_steps} · verbose: {c.verbose}\n"
            f" modelo: {model}{' (fijo)' if c.fixed_model else ''} · key: {c.keystore.active_label()}\n"
            f" tokens: ~{tokens}/{c.compact_threshold_tokens} (compacta al pasar)\n"
            f" {c.rpm.label(model, c.plan.rpm_max(model)) if model != '-' else 'RPM -'} · "
            f"{c.daily.label(model, c.plan) if model != '-' else 'RPD -'}\n"
            f" workdir: {c.workdir}\n db: {c.db.path}",
            "info",
        )


def build_default_commands() -> List[Command]:
    # El grupo de cada comando se declara en su propia clase (`group = "..."`), no acá:
    # una sola fuente de verdad, nada que sincronizar al agregar un comando nuevo.
    return [
        HelpCommand(),
        NewSessionCommand(),
        SessionsCommand(),
        SaveCommand(),
        SearchCommand(),
        ExportCommand(),
        CompactCommand(),
        ClearCommand(),
        ContinueCommand(),
        RetryCommand(),
        UndoCommand(),
        RedoCommand(),
        DiffCommand(),
        ContextCommand(),
        AgentCommand(),
        PromptCommand(),
        SystemPromptCommand(),
        ModelCommand(),
        ModelsCommand(),
        ModeCommand(),
        StageCommand(),
        ConfigCommand(),
        RpmCommand(),
        PlanCommand(),
        ThemeCommand(),
        ConnectCommand(),
        KeysCommand(),
        ToolsCommand(),
        StatusCommand(),
        LogsCommand(),
        SpawnCommand(),
        ExitCommand(),
        QuitCommand(),
    ]


class CommandRegistry:
    def __init__(self, commands: Optional[List[Command]] = None):
        self.by_name: Dict[str, Command] = {
            c.name: c for c in (commands or build_default_commands())
        }

    def dispatch(self, raw: str, app: "GminiApp") -> Optional[bool]:
        parts = raw.strip().split()
        handler = self.by_name.get(parts[0].lower())
        if not handler:
            app.ui.append(f"Comando no reconocido: {parts[0]}", "error")
            return None
        try:
            return handler.execute(parts[1:], app)
        except Exception as exc:
            app.ctx.db.log_error(f"cmd:{parts[0]}", str(exc))
            app.ui.append(f"Error ejecutando {parts[0]}: {exc}", "error")
            return None

    def suggestions(self, prefix: str) -> List[Tuple[str, str]]:
        if not prefix:
            return []
        return sorted(
            (c.name, c.summary)
            for c in self.by_name.values()
            if c.name.startswith(prefix)
        )


# ───────────────────────────── vista de acciones (verbose) ─────────────────────────────


@dataclass
class TurnStats:
    steps: int = 0
    tools: int = 0
    tool_fail: int = 0
    tokens: int = 0
    outcome: str = "error"  # ok | cut | cancelled | error
    skip: bool = False


TOOL_VERBS = {
    "read_file": ("Leyendo", "Leyó"),
    "write_file": ("Escribiendo", "Escribió"),
    "edit_file": ("Editando", "Editó"),
    "run_bash": ("Ejecutando", "Ejecutó"),
    "manage_tools": ("Gestionando", "Gestionó"),
}


def tool_meta(fn: str, fargs: Dict[str, Any]) -> str:
    if fn in ("read_file", "write_file", "edit_file"):
        m = str(fargs.get("path", ""))
        if fn == "read_file" and (fargs.get("start_line") or fargs.get("end_line")):
            m += f" L{fargs.get('start_line') or 1}-{fargs.get('end_line') or '…'}"
        return m
    if fn == "run_bash":
        return str(fargs.get("command", ""))[:70]
    if fn == "manage_tools":
        return f"{fargs.get('action', '')} {fargs.get('tool_name', '')}".strip()
    return ""


def tool_summary(fn: str, res: ToolResult, secs: float) -> str:
    lines = res.output.strip().splitlines()
    first = lines[0][:80] if lines else ""
    if res.snapshot:
        prev = (res.snapshot.get("prev") or "").splitlines()
        new = (res.snapshot.get("new") or "").splitlines()
        add = rem = 0
        for l in difflib.unified_diff(prev, new, lineterm="", n=0):
            if l.startswith("+") and not l.startswith("+++"):
                add += 1
            elif l.startswith("-") and not l.startswith("---"):
                rem += 1
        return f"+{add} −{rem} · {secs:.1f}s"
    if fn == "run_bash":
        return f"{first} · {max(0, len(lines) - 1)} líneas · {secs:.1f}s"
    if not res.ok:
        return first
    if fn == "read_file":
        return f"{len(lines)} líneas · {secs:.1f}s"
    return f"{secs:.1f}s"


def add_tool_details(
    ui: Any, tb: Block, fn: str, fargs: Dict[str, Any], res: ToolResult
) -> None:
    """Modo full: deja en pantalla los args, el diff (write/edit), la salida (bash) o un preview (read)."""
    args = json.dumps(fargs, ensure_ascii=False)
    ui.block_add(tb, "args: " + (args if len(args) <= 200 else args[:199] + "…"), "dim")
    if res.snapshot:
        prev = (res.snapshot.get("prev") or "").splitlines()
        new = (res.snapshot.get("new") or "").splitlines()
        diff = list(
            difflib.unified_diff(prev, new, "antes", "después", lineterm="", n=1)
        )
        for l in diff[:40]:
            style = (
                "success"
                if l.startswith("+") and not l.startswith("+++")
                else (
                    "error" if l.startswith("-") and not l.startswith("---") else "dim"
                )
            )
            ui.block_add(tb, l, style)
        if len(diff) > 40:
            ui.block_add(tb, f"… +{len(diff) - 40} líneas de diff", "dim")
    elif fn == "run_bash":
        lines = res.output.splitlines()[1:]
        for l in lines[:15]:
            ui.block_add(tb, l, "dim")
        if len(lines) > 15:
            ui.block_add(tb, f"… +{len(lines) - 15} líneas", "dim")
    elif fn == "read_file":
        for l in res.output.splitlines()[:5]:
            ui.block_add(tb, l, "dim")


class StepView:
    """Vista de un paso del agente: bloque Pensando → bloque Respondiendo, según verbosity."""

    _LIVE_TAIL = 1200  # máx de caracteres visibles "en vivo" del stream (el resto igual se guarda)

    def __init__(self, ui: Any, verbose: str, meta: str):
        self.ui, self.v = ui, verbose
        self.eph = verbose == "less"
        self.t0 = time.time()
        self.thought: List[str] = []
        self.text: List[str] = []
        self._live_pending = (
            ""  # sufijo ambiguo (``` / * / ESC a medio chunk): no se pinta aún
        )
        self.think = ui.block_open("think", "Pensando", "Pensó", meta, self.eph)
        self.think_open = True
        self.reply: Optional[Block] = None
        self.t_reply = 0.0

    @staticmethod
    def _tail(buf: List[str], n: int) -> List[str]:
        joined = "".join(buf)
        if len(joined) > StepView._LIVE_TAIL:
            joined = joined[-StepView._LIVE_TAIL :]
        return [l for l in joined.splitlines() if l.strip()][-n:]

    def on_thought(self, chunk: str) -> None:
        self.thought.append(chunk)
        if self.v != "less" and self.think_open:
            self.ui.block_set_details(self.think, self._tail(self.thought, 4), "dim")

    def _close_think(self, ok: bool = True, err: str = "") -> None:
        if not self.think_open:
            return
        self.think_open = False
        th = "".join(self.thought)
        if err:
            summary = err
        else:
            summary = f"{time.time() - self.t0:.1f}s" + (
                f" · ~{estimate_tokens(th)} tok" if th else ""
            )
        if self.v == "full":
            lines = (
                th.splitlines()
                if th.strip()
                else ["(el modelo no envió razonamiento en este paso)"]
            )
            self.ui.block_set_details(self.think, lines, "dim")
        self.ui.block_finish(self.think, ok, summary, keep=(self.v == "full"))

    def on_text(self, chunk: str) -> None:
        self.text.append(chunk)
        if self.reply is None:
            self._close_think()
            self.t_reply = time.time()
            self.reply = self.ui.block_open(
                "reply", "Respondiendo", "Respondió", "", self.eph
            )
        if self.v != "less":
            # No pintamos un sufijo que podría ser el inicio de un marcador (``` cortado por la
            # mitad, ` o * sueltos, ESC a medio llegar): eso es lo que hace parpadear/romper la
            # vista mientras llega el stream. Lo guardamos y lo re-evaluamos con el próximo chunk.
            raw = "".join(self.text)[-400:]
            safe, pending = split_live_buffer(raw)
            if not safe and pending:
                return  # todavía no hay nada seguro: mostraremos cuando se resuelva
            self._live_pending = pending
            self.ui.block_set_details(self.reply, self._tail([safe], 3), "normal")

    def finish(
        self, ok: bool = True, err: str = "", usage: Optional[Dict[str, int]] = None
    ) -> None:
        self._close_think(ok, err)
        if self.v == "full" and usage:
            self.ui.block_add(
                self.think,
                f"tokens: in {usage.get('prompt_tokens', 0)} · out {usage.get('output_tokens', 0)}"
                f" · razonamiento {usage.get('thought_tokens', 0)}",
                "dim",
            )
        if self.reply is not None:
            txt = "".join(self.text)
            summary = (
                err
                or f"{time.time() - self.t_reply:.1f}s · ~{estimate_tokens(txt)} tok"
            )
            self.ui.block_finish(
                self.reply, ok, summary, keep=False
            )  # la respuesta se muestra aparte
            self.reply = None


# ───────────────────────────── orquestador ─────────────────────────────


class GminiApp:
    def __init__(
        self,
        ctx: SessionContext,
        client: GeminiNativeClient,
        ui: "CursesUI",
        persistent: PersistentSettings,
        registry: Optional[CommandRegistry] = None,
    ):
        self.ctx, self.client, self.ui, self.persistent = ctx, client, ui, persistent
        self.ui.ctx = ctx
        self.registry = registry or CommandRegistry()
        self.notifier = Notifier(enabled=bool(persistent.get("sound", True)))
        self.ui.notifier = self.notifier

    def pick_model(
        self, est_tokens: int, failed: Optional[set] = None
    ) -> Optional[str]:
        failed = failed or set()
        ctx = self.ctx
        if ctx.fixed_model:
            return None if ctx.fixed_model in failed else ctx.fixed_model
        chain = ctx.profile["models"]
        # el gestor de cuota solo aplica a contextos originales con sus modelos sin editar
        if ctx.quota is not None and DEFAULT_FALLBACKS.get(ctx.context_name) == chain:
            chosen = ctx.quota.pick_model(
                context=ctx.context_name, est_tokens=est_tokens
            )
            if chosen and chosen not in failed:
                return chosen
        return next((m for m in chain if m not in failed), None)

    def compact_smart_fields(self, api_key: str) -> Dict[str, Any]:
        """1 llamada al LLM: le paso la extracción mecánica cruda (pedidos/ok/fail, NUNCA archivos/cmds
        -esos los arma siempre la extracción, no el LLM-) y le pido que redacte objetivo/requerimientos/
        decisiones/workstate.activos/workstate.proximos_movimientos, que son los campos que la heurística
        no puede completar sin interpretar intención. Si el parseo falla, levanta ApiError y el caller
        (CompactCommand) cae de vuelta a la heurística mecánica."""
        ctx = self.ctx
        older, _recent = _split_turn(ctx.messages, COMPACT_KEEP_LAST["smart"])
        raw = _extract_raw(older)
        model = (
            self.pick_model(ctx.estimate_history_tokens()) or ctx.profile["models"][0]
        )
        instructions = (
            "Sos un asistente que resume el estado de trabajo de una sesión de programación para que otro "
            "agente retome el hilo. Te paso pedidos del usuario, qué tool calls salieron bien (ok) y cuáles "
            "fallaron (fail), en orden cronológico. Respondé SOLO un objeto JSON, sin texto extra ni markdown, "
            'con EXACTAMENTE estas claves: {"objetivo": "string de al menos 2 líneas (\\n)", '
            '"requerimientos": ["máx 5 strings"], "decisiones": ["máx 5 strings"], '
            '"workstate": {"completados": [...], "activos": [...], "bloqueados": [...], '
            '"proximos_movimientos": [...]}}. "activos" y "proximos_movimientos" son los únicos campos que '
            "no podrías inferir mecánicamente: interpretá qué quedó a mitad de camino y qué seguiría."
        )
        payload = json.dumps(
            {"pedidos": raw["pedidos"], "ok": raw["ok"], "fail": raw["fail"]},
            ensure_ascii=False,
        )
        parts_out, usage, _ = self.client.stream_generate(
            api_key=api_key,
            model=model,
            contents=[{"role": "user", "parts": [{"text": payload}]}],
            system_instruction=instructions,
            tools=[],
            on_thought=lambda t: None,
            on_retry=lambda m: self.ui.append(m, "dim"),
        )
        ctx.rpm.record(model)
        ctx.daily.record(model)
        text = "\n".join(p.get("text", "") for p in parts_out if "text" in p).strip()
        text = re.sub(
            r"^```(?:json)?|```$", "", text.strip(), flags=re.MULTILINE
        ).strip()
        try:
            fields = json.loads(text)
        except (ValueError, TypeError) as exc:
            raise ApiError(0, f"respuesta no-JSON del modelo: {exc}") from exc
        ws = fields.get("workstate") or {}
        fields["workstate"] = {
            "completados": ws.get("completados", [])[:10],
            "activos": ws.get("activos", [])[:10],
            "bloqueados": ws.get("bloqueados", [])[:10],
            "proximos_movimientos": ws.get("proximos_movimientos", [])[:10],
            "archivos_importantes": raw["files"],
            "contexto_importante": raw["cmds"],  # ground truth, no lo redacta el LLM
        }
        fields["requerimientos"] = (fields.get("requerimientos") or [])[:5]
        fields["decisiones"] = (fields.get("decisiones") or [])[:5]
        fields.setdefault("objetivo", "(el modelo no devolvió objetivo)")
        ctx.append_event("compact_smart_llm", {"model": model, "usage": usage})
        return fields

    def read_prompt_file(self, rel: str) -> str:
        p = resolve_sandboxed_path(self.ctx.workdir, rel)
        if self.ctx.is_protected(p):
            raise PermissionError("archivo interno de Gmini")
        return p.read_text(encoding="utf-8", errors="replace")

    def replay(self) -> None:
        """Limpia la vista y vuelve a dibujar la charla de la sesión actual."""
        ui = self.ui
        ui.clear()
        for r in self.ctx.db.q(
            "SELECT kind,text FROM log WHERE session=? AND hidden=0 ORDER BY id",
            self.ctx.session_id,
        ):
            if r["kind"] == "user":
                ui.append_user("❯ ", r["text"])
            elif r["kind"] == "model":
                ui.append(r["text"], "markdown")
                ui.append_hr()
            else:
                ui.append(("  · " if r["kind"] == "tool" else "") + r["text"], "dim")

    def drop_dangling_call(self) -> None:
        msgs = self.ctx.messages
        if (
            msgs
            and msgs[-1].get("role") == "model"
            and any("functionCall" in p for p in msgs[-1]["parts"])
        ):
            msgs.pop()

    def refresh_status(self, step: str = "") -> None:
        # FIX 7: banner + modo (prompt) siempre sincronizados con el estado real.
        ctx = self.ctx
        self.ui.set_banner(
            str(ctx.workdir), ctx.context_name, ctx.mode, ctx.max_steps, ctx.verbose
        )
        tokens = ctx.estimate_history_tokens()
        model = self.pick_model(tokens) or "-"
        ratio = min(1.0, tokens / max(1, ctx.compact_threshold_tokens))
        filled = int(round(ratio * 5))

        # Z2 línea 1: sesión (turno, key, modelo, contexto[stage], tokens) — no incluye cupos: nunca se mezcla.
        agent_bit = (
            ctx.context_name
            if ctx.stage == "normal"
            else f"{ctx.context_name}[{ctx.stage}]"
        )
        session_bits = [
            f"T{ctx.turn_count}" + (f" {step}" if step else ""),
            f"key:{ctx.keystore.active_label()}",
            model,
            agent_bit,
            f"{'▰' * filled}{'▱' * (5 - filled)} {tokens / 1000:.1f}k/{ctx.compact_threshold_tokens / 1000:.0f}k",
        ]

        # Z2 línea 2: cupos del modelo activo (RPM/RPD contra tu plan real, no contra /models).
        rpm_lim = ctx.plan.rpm_max(model) if model != "-" else 0
        quota_bits = [ctx.rpm.label(model, rpm_lim), ctx.daily.label(model, ctx.plan)]
        if ctx.last_cooldown_rpm:
            quota_bits.append("cooldownRPM")
        if ctx.last_cooldown_rpd:
            quota_bits.append("cooldownRPD")

        self.ui.set_status(session_bits, quota_bits)
        curses.doupdate()

    def wait_for_slot(self, model: str) -> None:
        rl, lim = self.ctx.rpm, self.ctx.plan.rpm_max(model)
        announced = False
        while (w := rl.next_slot_in(model, lim)) > 0:
            if not announced:
                self.ui.append(f"⏳ RPM lleno en {model}: espero {w:.0f}s", "warn")
                announced = True
            self.ui.set_status(
                [f"⏳ espera slot RPM", model],
                [rl.label(model, lim), f"espera {w:.0f}s", "Ctrl-C cancela"],
            )
            curses.doupdate()
            time.sleep(min(0.25, w))
        rl.record(model)
        self.refresh_status()

    def expand_at_files(self, text: str) -> str:
        def repl(m: re.Match) -> str:
            rel = m.group(1)
            try:
                target = resolve_sandboxed_path(self.ctx.workdir, rel)
                if self.ctx.is_protected(target):
                    return f"[@{rel} bloqueado]"
                if not target.is_file():
                    return f"[@{rel} no encontrado]"
                lines = target.read_text(
                    encoding="utf-8", errors="replace"
                ).splitlines()
                snippet = "\n".join(f"{i + 1}: {l}" for i, l in enumerate(lines[:250]))[
                    :10000
                ]
                return f'\n<file path="{rel}">\n{snippet}\n</file>\n'
            except Exception as exc:
                return f"[@{rel} error: {exc}]"

        # FIX 6: '@' solo al inicio de palabra (no rompe emails ni decoradores pegados).
        return re.sub(r"(?<!\S)@([A-Za-z0-9_./\-]+)", repl, text)

    def run_turn(self, user_input: str, is_retry: bool = False) -> None:
        st = TurnStats()
        t0 = time.time()
        try:
            self._run_turn(user_input, is_retry, st)
        except KeyboardInterrupt:
            self.ui.append("Turno cancelado (Ctrl-C).", "warn")
            st.outcome = "cancelled"
        except Exception as exc:  # ningún fallo de un turno cierra la app
            self.ui.route_to(None)
            self.ctx.db.log_error("run_turn", f"{type(exc).__name__}: {exc}")
            self.ui.append(f"Error inesperado: {type(exc).__name__}: {exc}", "error")
        finally:
            self.ui.abort_blocks()
            self.ctx.persist()
            if not st.skip:
                self._turn_summary(st, time.time() - t0)

    def _turn_summary(self, st: "TurnStats", secs: float) -> None:
        """Cierre de turno: siempre se muestra, haya habido tools o no."""
        ctx = self.ctx
        tok = f"{st.tokens / 1000:.1f}k" if st.tokens >= 1000 else str(st.tokens)
        tools = f"{st.tools} tools" + (f" ({st.tool_fail} ✗)" if st.tool_fail else "")
        stats = f"{st.steps} pasos · {tools} · {tok} tok · {secs:.1f}s"
        t = ctx.turn_count
        if st.outcome == "ok":
            self.ui.append(f"✓ Turno {t} · {stats}", "h_ok")
        elif st.outcome == "cut":
            self.ui.append(
                f"⚠ Turno {t} cortado en {ctx.max_steps}/{ctx.max_steps} pasos · {stats} · /continue o /config max_steps N",
                "h_warn",
            )
        elif st.outcome == "cancelled":
            self.ui.append(f"⚠ Turno {t} cancelado · {stats} · /continue", "h_warn")
        else:
            self.ui.append(f"✗ Turno {t} falló · {stats} · /continue", "h_err")
        self.ui.append_hr()
        self.notifier.notify(
            {"ok": "success", "cut": "warn", "cancelled": "warn"}.get(
                st.outcome, "error"
            )
        )

    def _run_turn(self, user_input: str, is_retry: bool, st: "TurnStats") -> None:
        ui, ctx = self.ui, self.ctx
        v = ctx.verbose
        eph = v == "less"
        api_key = ctx.keystore.resolve_key()
        if not api_key:
            ui.append(
                "Sin API key. Usa /connect <apikey> o exporta GEMINA_APIKEY.", "error"
            )
            st.skip = True
            return
        ctx.pending_continue = True  # se apaga solo con respuesta final
        if not is_retry:
            self.drop_dangling_call()
            ctx.turn_count += 1
            ctx.undo_stack.clear()
            expanded = self.expand_at_files(user_input)
            ctx.messages.append(
                {
                    "role": "user",
                    "parts": [{"text": expanded}],
                    "mid": new_id(),
                    "meta": {"turn": ctx.turn_count},
                }
            )
            ctx.db.add_log(ctx.session_id, ctx.turn_count, "user", user_input)
            ctx.persist()
            ctx.append_event("user_message", {"chars": len(expanded)})
        ctx.turn_read_cache.clear()
        if ctx.estimate_history_tokens() > ctx.compact_threshold_tokens:
            before, after = ctx.compact()
            ctx.append_event("auto_compact", {"before": before, "after": after})

        failed: set[str] = set()
        step = 0
        while step < ctx.max_steps:
            model = self.pick_model(ctx.estimate_history_tokens(), failed)
            if model is None:
                ui.append("No quedan modelos disponibles en este contexto.", "error")
                return
            if (
                not ctx.fixed_model
                and ctx.rpm.remaining(model, ctx.plan.rpm_max(model)) == 0
            ):
                alt = next(
                    (
                        m
                        for m in ctx.profile["models"]
                        if m not in failed
                        and ctx.rpm.remaining(m, ctx.plan.rpm_max(m)) > 0
                        and not ctx.daily.exceeds(m, ctx.plan)
                    ),
                    None,
                )
                if alt:
                    ui.append(f"{model} sin RPM → uso {alt}", "info")
                    model = alt

            # Preventivo: si ya tocamos el techo diario del plan, NO llamamos a la API (evita el 429, no lo espera).
            if ctx.daily.exceeds(model, ctx.plan):
                alt = next(
                    (
                        m
                        for m in ctx.profile["models"]
                        if m not in failed and not ctx.daily.exceeds(m, ctx.plan)
                    ),
                    None,
                )
                ctx.last_cooldown_rpd = True
                if ctx.fixed_model or not alt:
                    ui.append(
                        f"RPD agotado en {model} ({ctx.daily.used(model)}/{ctx.plan.rpd_max(model)}). "
                        f"Reset en {ctx.daily.reset_in() / 3600:.1f}h. /plan set {model} rpd=N para ajustar el techo.",
                        "error",
                    )
                    return
                ui.append(f"{model} sin RPD → uso {alt}", "info")
                model = alt
            else:
                ctx.last_cooldown_rpd = False

            try:
                self.wait_for_slot(model)
            except KeyboardInterrupt:
                ui.append("Turno cancelado (Ctrl-C).", "warn")
                st.outcome = "cancelled"
                return

            st.steps += 1
            self.refresh_status(step=f"s{step + 1}/{ctx.max_steps}")
            view = StepView(ui, v, f"{model} · paso {step + 1}/{ctx.max_steps}")
            try:
                parts_out, usage, thoughts = self.client.stream_generate(
                    api_key=api_key,
                    model=model,
                    contents=build_contents(ctx.messages),
                    system_instruction=ctx.effective_system_prompt(),
                    tools=ctx.active_declarations(),
                    on_thought=view.on_thought,
                    on_text=view.on_text,
                    on_retry=lambda msg: ui.append(f"<reintentando> {msg}", "warn"),
                )
            except RateLimitError as exc:
                view.finish(False, "429 · límite de tasa")
                ctx.rpm.penalize(model, ctx.plan.rpm_max(model))
                ctx.last_cooldown_rpm = True
                failed.add(model)
                if ctx.quota is not None and model in ctx.quota.config.get(
                    "models", {}
                ):
                    scope = (
                        "day"
                        if ("perday" in exc.body.lower() or "rpd" in exc.body.lower())
                        else "minute"
                    )
                    ctx.quota.report_429(model=model, scope=scope)
                if ctx.fixed_model:
                    ui.append(f"429 en {model}.", "error")
                    return
                ui.append(f"429 en {model}, probando siguiente modelo...", "warn")
                continue
            except ApiError as exc:
                view.finish(False, f"HTTP {exc.status}" if exc.status else "red")
                failed.add(model)
                ctx.db.log_error(f"api:{model}", str(exc))
                ui.append(f"Error API ({model}): {exc}", "error")
                if exc.status in (400, 404):
                    ui.append(
                        "Sugerencia: el nombre del modelo puede no existir en tu cuenta. Probá /models.",
                        "dim",
                    )
                if ctx.fixed_model:
                    return
                continue
            except KeyboardInterrupt:
                view.finish(False, "cancelado")
                ui.append("Turno cancelado (Ctrl-C). /continue para retomar.", "warn")
                st.outcome = "cancelled"
                return

            view.finish(True, usage=usage)
            ctx.daily.record(model)
            if not parts_out:
                failed.add(model)
                ui.append(
                    f"Respuesta vacía de {model} (sin texto ni tool calls).", "warn"
                )
                continue
            st.tokens += int(usage.get("total_tokens", 0))
            if usage.get("prompt_tokens"):
                ctx._tok_base = (len(ctx.messages), usage["prompt_tokens"])
            ctx.messages.append({"role": "model", "parts": parts_out, "mid": new_id()})
            step += 1
            ctx.append_event(
                "model_turn",
                {"model": model, "step": step, "usage": usage, "thoughts": thoughts},
            )
            tool_calls = [p["functionCall"] for p in parts_out if "functionCall" in p]
            txt = "\n".join(p["text"] for p in parts_out if "text" in p)
            if txt.strip():
                ui.append(txt, "markdown")
                ctx.db.add_log(ctx.session_id, ctx.turn_count, "model", txt)
            if not tool_calls:
                ctx.pending_continue = False
                st.outcome = "ok"
                return

            fn_res = []
            for fc in tool_calls:
                fn, fargs = fc.get("name", ""), fc.get("args") or {}
                verb = TOOL_VERBS.get(fn, ("Trabajando", "Trabajó"))
                tb = ui.block_open(
                    "tool", verb[0], verb[1], tool_meta(fn, fargs) or fn, eph
                )
                ui.route_to(tb)  # prompts/diffs de la tool caen dentro del bloque
                t1 = time.time()
                tool = ctx.tools.get(fn)
                if not tool or fn not in ctx.effective_tools():
                    res = ToolResult(False, f"No disponible: {fn}")
                else:
                    # un fallo de tool nunca mata la app; vuelve al modelo como error (salvo cancelación, ver abajo).
                    try:
                        res = tool.execute(fargs, ctx)
                    except Exception as exc:
                        res = ToolResult(False, f"{type(exc).__name__}: {exc}")
                ui.route_to(None)
                st.tools += 1
                if not res.ok:
                    st.tool_fail += 1
                if v == "full":
                    add_tool_details(ui, tb, fn, fargs, res)
                ui.block_finish(
                    tb,
                    res.ok,
                    tool_summary(fn, res, time.time() - t1),
                    keep=(v == "full"),
                )
                if res.snapshot:
                    ctx.db.add_change(ctx.session_id, ctx.turn_count, res.snapshot)
                ctx.db.add_log(
                    ctx.session_id,
                    ctx.turn_count,
                    "tool",
                    f"{'✓' if res.ok else '✗'} {fn} {tool_meta(fn, fargs)}",
                )
                if res.user_cancelled:
                    # FIX cancel-loop: un "no" del usuario no es un error reintentable. Cortamos el turno acá
                    # mismo, SIN mandarle la respuesta al modelo (nada que lo invite a insistir con otro intento).
                    # El/los functionCall sin respuesta quedan colgando en ctx.messages; drop_dangling_call()
                    # los descarta al arrancar el próximo turno, así que no hace falta "cerrar" la llamada acá.
                    ui.append(
                        f"Cancelado por vos: {fn} no se ejecutó. No voy a reintentarlo solo.",
                        "warn",
                    )
                    st.outcome = "cancelled"
                    return
                fn_res.append(
                    {
                        "functionResponse": {
                            "name": fn,
                            "response": {"ok": res.ok, "output": res.output},
                        }
                    }
                )
            ctx.messages.append({"role": "user", "parts": fn_res, "mid": new_id()})
            ctx.persist()
        st.outcome = "cut"


# ───────────────────────────── UI curses ─────────────────────────────


class CursesUI:
    Z2_HEIGHT = 7  # divisor + sesión + cupos + 3 sugerencias + input
    Z0_HEIGHT = 4

    def __init__(
        self,
        stdscr: "curses._CursesWindow",
        color: bool = True,
        theme: Tuple[str, Dict[str, Tuple[str, bool, bool, bool]]] = (
            "clasico",
            THEMES["clasico"],
        ),
    ):
        self.stdscr = stdscr
        self.ctx: Optional[SessionContext] = None
        self.notifier: Optional["Notifier"] = None
        self.color_enabled = color
        self.markdown_enabled = (
            True  # /config markdown off lo apaga: texto plano, sin interpretar nada
        )
        self.theme_name, self.theme = theme
        curses.curs_set(1)
        curses.noecho()
        curses.cbreak()
        curses.nonl()  # Enter = \r; Ctrl-J = \n (nueva línea)
        if hasattr(curses, "set_escdelay"):
            curses.set_escdelay(25)
        sys.stdout.write("\x1b[?2004h")  # pegado entre marcas
        sys.stdout.flush()
        self.stdscr.keypad(True)
        self._init_colors()
        self.z1_lines: List[List[Segment]] = []
        self.scroll_offset = 0
        self.history: List[str] = []
        self.history_pos = 0
        self.input_buf = ""
        self.cursor_pos = 0
        self.suggestions: List[Tuple[str, str]] = []
        self.sugg_index = 0
        self.pasting = False
        self.prompt_label = "manual ❯ "
        self.prompt_style = "p_manual"
        self.in_ask = False
        self.session_bits: List[str] = []
        self.quota_bits: List[str] = []
        self.workdir = self.context_name = self.mode = ""
        self.max_steps = 0
        self.verbose = ""
        self.lock = (
            threading.RLock()
        )  # el ticker de animación y el hilo principal comparten curses
        self.active_blocks: List[Block] = []
        self.route_block: Optional[Block] = None
        self._build_windows()

    def _init_colors(self) -> None:
        self.STYLE_ATTR: Dict[str, int] = {
            "normal": curses.A_NORMAL,
            "dim": curses.A_DIM,
        }
        if not self.color_enabled:
            # Sin color: el tema no aplica (no hay de dónde sacar colores), pero sí respetamos
            # bold/reverse/dim de "clasico" como aproximación universal monocromática.
            for name in THEME_ROLES:
                color, bold, reverse, dim = THEMES["clasico"][name]
                attr = curses.A_NORMAL
                if bold:
                    attr |= curses.A_BOLD
                if reverse:
                    attr |= curses.A_REVERSE
                if dim:
                    attr |= curses.A_DIM
                self.STYLE_ATTR[name] = attr
            return
        curses.start_color()
        try:
            curses.use_default_colors()
            bg = -1
        except curses.error:
            bg = curses.COLOR_BLACK
        ramp = {
            "black": curses.COLOR_BLACK,
            "red": curses.COLOR_RED,
            "green": curses.COLOR_GREEN,
            "yellow": curses.COLOR_YELLOW,
            "blue": curses.COLOR_BLUE,
            "magenta": curses.COLOR_MAGENTA,
            "cyan": curses.COLOR_CYAN,
            "white": curses.COLOR_WHITE,
        }
        pair_id = {}
        for i, (nombre, color) in enumerate(ramp.items(), start=1):
            curses.init_pair(i, color, bg)
            pair_id[nombre] = i
        for role in THEME_ROLES:
            color, bold, reverse, dim = self.theme.get(role, THEMES["clasico"][role])
            attr = curses.color_pair(pair_id.get(color, pair_id["white"]))
            if bold:
                attr |= curses.A_BOLD
            if reverse:
                attr |= curses.A_REVERSE
            if dim:
                attr |= curses.A_DIM
            self.STYLE_ATTR[role] = attr

    def apply_theme(
        self, theme_name: str, theme: Dict[str, Tuple[str, bool, bool, bool]]
    ) -> None:
        """Cambia el tema en caliente (/theme set) y repinta todo lo que ya está en pantalla."""
        self.theme_name, self.theme = theme_name, theme
        self._init_colors()
        self.redraw_all()

    def _build_windows(self) -> None:
        self.rows, self.cols = self.stdscr.getmaxyx()
        self.z1_height = max(3, self.rows - self.Z0_HEIGHT - self.Z2_HEIGHT)
        self.win_z0 = curses.newwin(self.Z0_HEIGHT, self.cols, 0, 0)
        self.win_z1 = curses.newwin(self.z1_height, self.cols, self.Z0_HEIGHT, 0)
        self.win_z2 = curses.newwin(
            self.Z2_HEIGHT, self.cols, self.Z0_HEIGHT + self.z1_height, 0
        )
        self.win_z2.keypad(True)
        self.win_z2.timeout(1000)  # get_wch expira cada 1s → countdown RPM en vivo

    def handle_resize(self) -> None:
        curses.update_lines_cols()
        self.stdscr.clear()
        self.stdscr.refresh()
        self._build_windows()
        self.redraw_all()

    def redraw_all(self) -> None:
        self.draw_banner()
        self.redraw_z1()
        self.draw_status()
        self.draw_input()

    def set_banner(
        self,
        workdir: str,
        context_name: str,
        mode: str,
        max_steps: int,
        verbose: str = "",
    ) -> None:
        self.workdir, self.context_name, self.mode, self.max_steps, self.verbose = (
            workdir,
            context_name,
            mode,
            max_steps,
            verbose,
        )
        self.draw_banner()

    def draw_banner(self) -> None:
        w = self.win_z0
        w.erase()
        for i, line in enumerate(
            format_banner_lines(
                self.workdir,
                self.context_name,
                self.mode,
                self.max_steps,
                self.cols,
                self.verbose,
            )
        ):
            style = "banner" if i < 3 else "dim"
            try:
                w.addnstr(i, 0, line, self.cols, self.STYLE_ATTR[style])
            except curses.error:
                pass
        w.noutrefresh()

    def append(self, text: str, style: str = "normal") -> None:
        with self.lock:
            self._append(text, style)

    def _append(self, text: str, style: str = "normal") -> None:
        if self.route_block is not None and style != "markdown":
            for raw in sanitize_control_chars(text).split("\n"):
                self._add_detail_line(self.route_block, raw, style)
            self.redraw_z1()
            curses.doupdate()
            return
        before = len(self.z1_lines)
        if style == "markdown" and self.markdown_enabled:
            self.z1_lines.extend(tokenize_markdown(text))
        elif (
            style == "markdown"
        ):  # /config markdown off: ni code/bold/italic, texto tal cual
            for raw_line in sanitize_control_chars(text).split("\n"):
                self.z1_lines.append([Segment(raw_line, "normal")])
        else:
            for raw_line in sanitize_control_chars(text).split("\n"):
                self.z1_lines.append([Segment(raw_line, style)])
        if self.scroll_offset > 0:  # si estás scrolleado, la vista no salta
            self.scroll_offset += sum(
                len(wrap_segments(l, self.cols)) for l in self.z1_lines[before:]
            )
        self._trim_z1()
        self.redraw_z1()
        curses.doupdate()

    # ---- bloques de acción: ▸ Pensando... → ✓/✗ ----
    _KIND_STYLE = {"think": "h_think", "tool": "h_tool", "reply": "h_reply"}

    def _idx(self, line: List[Segment]) -> int:
        for i in range(len(self.z1_lines) - 1, -1, -1):
            if self.z1_lines[i] is line:
                return i
        return -1

    def _remove(self, line: List[Segment]) -> None:
        i = self._idx(line)
        if i >= 0:
            del self.z1_lines[i]

    def _render_block(self, b: Block) -> None:
        meta = f" {b.meta}" if b.meta else ""
        if b.state == "run":
            dots = "." * (int(time.time() / 0.4) % 3 + 1)  # . .. ... . .. ...
            b.header[:] = [
                Segment("▸ ", b.style),
                Segment(b.run_title, "bold"),
                Segment(meta, "dim"),
                Segment(dots, b.style),
            ]
        else:
            ok = b.state == "ok"
            b.header[:] = [
                Segment("✓ " if ok else "✗ ", "h_ok" if ok else "h_err"),
                Segment(b.done_title, "bold"),
                Segment(meta, "dim"),
            ]

    def _add_detail_line(self, b: Block, text: str, style: str) -> None:
        line = [Segment("  " + text, style)]
        i = self._idx(b.details[-1] if b.details else (b.summary_line or b.header))
        if i < 0:
            self.z1_lines.append(line)
        else:
            self.z1_lines.insert(i + 1, line)
        b.details.append(line)

    def _add_detail_line_full(self, b: Block, row: List[Segment]) -> None:
        i = self._idx(b.details[-1] if b.details else (b.summary_line or b.header))
        if i < 0:
            self.z1_lines.append(row)
        else:
            self.z1_lines.insert(i + 1, row)
        b.details.append(row)

    def block_open(
        self,
        kind: str,
        run_title: str,
        done_title: str,
        meta: str = "",
        ephemeral: bool = False,
    ) -> Block:
        b = Block(
            self._KIND_STYLE.get(kind, "h_tool"), run_title, done_title, meta, ephemeral
        )
        with self.lock:
            self._render_block(b)
            self.z1_lines.append(b.header)
            self.active_blocks.append(b)
            self.redraw_z1()
            curses.doupdate()
        return b

    def block_add(self, b: Block, text: str, style: str = "dim") -> None:
        with self.lock:
            for raw in sanitize_control_chars(text).split("\n"):
                self._add_detail_line(b, raw, style)
            self.redraw_z1()
            curses.doupdate()

    def block_set_details(self, b: Block, texts: List[str], style: str = "dim") -> None:
        # máx. 2 filas visuales por detalle: así un chunk raro del modelo (una línea kilométrica
        # o un bloque binario de cientos de líneas) nunca desplaza/rompe la vista en vivo.
        width = max(8, self.cols - 4)
        with self.lock:
            for ln in b.details:
                self._remove(ln)
            b.details = []
            for t in texts:
                lines = [
                    raw[:400] + ("…" if len(raw) > 400 else "")
                    for raw in sanitize_control_chars(t).split("\n")
                ]
                for raw in lines[-2:]:
                    rows = wrap_segments([Segment("  " + raw, style)], width)
                    for row in rows[-2:]:
                        self._add_detail_line_full(b, row)
            self.redraw_z1()
            curses.doupdate()

    def block_finish(
        self, b: Block, ok: bool = True, summary: str = "", keep: bool = False
    ) -> None:
        with self.lock:
            b.state, b.summary = ("ok" if ok else "err"), summary
            if b in self.active_blocks:
                self.active_blocks.remove(b)
            if self.route_block is b:
                self.route_block = None
            if b.ephemeral and ok:  # modo less: no deja rastro
                self._remove(b.header)
                keep = False
            else:
                self._render_block(b)
                if summary:  # el resultado va una línea DEBAJO de la cabecera
                    b.summary_line = [
                        Segment("  └ ", "dim"),
                        Segment(summary, "dim" if ok else "error"),
                    ]
                    i = self._idx(b.header)
                    if i < 0:
                        self.z1_lines.append(b.summary_line)
                    else:
                        self.z1_lines.insert(i + 1, b.summary_line)
            if not keep:
                for ln in b.details:
                    self._remove(ln)
                b.details = []
            self.redraw_z1()
            curses.doupdate()

    def route_to(self, b: Optional[Block]) -> None:
        self.route_block = b

    def abort_blocks(self) -> None:
        with self.lock:
            self.route_block = None
            for b in list(self.active_blocks):
                self.block_finish(b, False, "cancelado")

    def _ticker(self) -> None:
        """Anima los puntitos de los bloques activos aunque el hilo principal esté esperando a la red."""
        while True:
            time.sleep(0.4)
            try:
                with self.lock:
                    if not self.active_blocks:
                        continue
                    for b in self.active_blocks:
                        self._render_block(b)
                    self.redraw_z1()
                    self.win_z2.noutrefresh()  # deja el cursor en el input
                    curses.doupdate()
            except Exception:
                return

    def _visual_rows(self) -> List[List[Segment]]:
        rows: List[List[Segment]] = []
        for segs in self.z1_lines:
            if (
                len(segs) == 1 and segs[0].style == "hr"
            ):  # divisor a todo el ancho (sigue el resize)
                rows.append([Segment("─" * self.cols, "dim")])
            else:
                rows.extend(wrap_segments(segs, self.cols))
        return rows

    def append_hr(self) -> None:
        with self.lock:
            self.z1_lines.append([Segment("", "hr")])
            self.redraw_z1()
            curses.doupdate()

    def clear(self) -> None:
        with self.lock:
            self.z1_lines, self.scroll_offset, self.active_blocks, self.route_block = (
                [],
                0,
                [],
                None,
            )
            self.redraw_z1()
            curses.doupdate()

    def append_user(self, label: str, text: str) -> None:
        """Eco del prompt: etiqueta con el color del modo (violeta manual / amarillo auto) + texto en negrita."""
        with self.lock:
            for i, raw in enumerate(sanitize_control_chars(text).split("\n")):
                self.z1_lines.append(
                    [
                        Segment(
                            label if i == 0 else " " * len(label), self.prompt_style
                        ),
                        Segment(raw, "bold"),
                    ]
                )
            if self.ctx and len(self.z1_lines) > self.ctx.max_z1_lines:
                self.z1_lines = self.z1_lines[-self.ctx.max_z1_lines :]
            self.redraw_z1()
            curses.doupdate()

    def live_open(self, text: str, style: str = "normal") -> List[Segment]:
        line = [Segment(sanitize_control_chars(text).replace("\n", " "), style)]
        self.z1_lines.append(line)
        self.redraw_z1()
        curses.doupdate()
        return line

    def live_update(
        self, line: List[Segment], text: str, style: str = "normal"
    ) -> None:
        line[:] = [Segment(sanitize_control_chars(text).replace("\n", " "), style)]
        self.redraw_z1()
        curses.doupdate()

    def live_drop(self, line: List[Segment]) -> None:
        for i in range(len(self.z1_lines) - 1, -1, -1):
            if self.z1_lines[i] is line:
                del self.z1_lines[i]
                break
        self.redraw_z1()
        curses.doupdate()

    def _trim_z1(self) -> None:
        """Recorta Z1 al máximo permitido SIN mover la vista del usuario: si estaba scrolleado,
        el offset se recalcula respecto del final (que es lo que sigue en pantalla)."""
        if self.ctx and len(self.z1_lines) > self.ctx.max_z1_lines:
            excess = len(self.z1_lines) - self.ctx.max_z1_lines
            self.z1_lines = self.z1_lines[excess:]
            self.scroll_offset = max(0, self.scroll_offset - excess)

    def replace_from(self, index: int, text: str, style: str = "normal") -> None:
        del self.z1_lines[index:]
        self.append(text, style)

    def scroll(self, delta: int) -> None:
        max_offset = max(0, len(self._visual_rows()) - self.z1_height)
        self.scroll_offset = min(max_offset, max(0, self.scroll_offset + delta))
        self.redraw_z1()
        self.draw_input()
        curses.doupdate()

    def redraw_z1(self) -> None:
        with self.lock:
            self._redraw_z1()

    def _redraw_z1(self) -> None:
        w = self.win_z1
        w.erase()
        rows = self._visual_rows()
        total = len(rows)
        self.scroll_offset = min(self.scroll_offset, max(0, total - self.z1_height))
        start = max(0, total - self.z1_height - self.scroll_offset)
        visible = rows[start : start + self.z1_height]
        for row, segs in enumerate(visible):
            col = 0
            for seg in segs:
                if col >= self.cols:
                    break
                attr = self.STYLE_ATTR.get(seg.style, curses.A_NORMAL)
                try:
                    w.addnstr(row, col, seg.text, max(0, self.cols - col), attr)
                except curses.error:
                    pass
                col += len(seg.text)
        if self.scroll_offset > 0:
            marker = " ↑ (PgUp/PgDn) ↓ "
            try:
                w.addnstr(
                    1,
                    max(0, self.cols - len(marker)),
                    marker,
                    len(marker),
                    self.STYLE_ATTR["warn"],
                )
            except curses.error:
                pass
        w.noutrefresh()

    @staticmethod
    def _fit_bits(bits: List[str], width: int) -> str:
        """Arma 'a · b · c' y, si no entra, va dropeando bits de MENOR prioridad desde el final
        (nunca corta un bit a la mitad; si ni el primer bit entra solo, ese sí se recorta)."""
        kept = list(bits)
        while kept:
            line = " · ".join(kept)
            if len(line) <= width:
                return line
            kept.pop()
        return bits[0][:width] if bits else ""

    def draw_status(self) -> None:
        mode = self.mode or "manual"
        if not self.in_ask:
            self.prompt_label = f"{mode} ❯ "
            self.prompt_style = "p_auto" if mode == "auto" else "p_manual"
        chip = f" {mode.upper()} "
        with self.lock:
            w = self.win_z2
            for row in (0, 1, 2):
                w.move(row, 0)
                w.clrtoeol()
            try:
                w.addnstr(
                    0, 0, "─" * self.cols, self.cols, self.STYLE_ATTR["dim"]
                )  # divisor de zonas
                w.addnstr(
                    1,
                    0,
                    chip,
                    self.cols,
                    self.STYLE_ATTR["chip_auto" if mode == "auto" else "chip_manual"],
                )
                w.addnstr(
                    1,
                    len(chip),
                    "  "
                    + self._fit_bits(
                        self.session_bits, max(0, self.cols - len(chip) - 2)
                    ),
                    max(0, self.cols - len(chip)),
                    self.STYLE_ATTR["info"],
                )
                w.addnstr(
                    2,
                    0,
                    "  " + self._fit_bits(self.quota_bits, max(0, self.cols - 2)),
                    self.cols,
                    self.STYLE_ATTR["warn"]
                    if any(
                        q.startswith("⚠") or "cooldown" in q for q in self.quota_bits
                    )
                    else self.STYLE_ATTR["info"],
                )
            except curses.error:
                pass
            w.noutrefresh()

    def set_status(
        self, session_bits: List[str], quota_bits: Optional[List[str]] = None
    ) -> None:
        """session_bits/quota_bits en orden de prioridad (lo primero se recorta último).
        Compatibilidad: si se pasa un solo string, se trata como session_bits de un solo elemento."""
        if isinstance(session_bits, str):
            session_bits = [session_bits]
        self.session_bits = session_bits
        if quota_bits is not None:
            self.quota_bits = (
                [quota_bits] if isinstance(quota_bits, str) else quota_bits
            )
        self.draw_status()

    def _update_suggestions(self) -> None:
        self.sugg_index = 0
        self.suggestions = []
        app = getattr(self, "app", None)
        if app is None or self.in_ask or self.cursor_pos != len(self.input_buf):
            return
        buf = self.input_buf
        at = re.search(r"(?<!\S)@([A-Za-z0-9_./\-]*)$", buf)
        if at:
            self.suggestions = self._path_suggestions(
                app, buf[: at.start()] + "@", at.group(1)
            )
        elif buf.startswith("/") and " " not in buf:
            self.suggestions = [
                (n, d) for n, d in app.registry.suggestions(buf) if n != buf
            ]
        elif buf.startswith("/") and "\n" not in buf:
            *done, word = buf.split(" ")
            cmd, ctx = done[0], app.ctx
            opts: List[str] = []
            if len(done) == 1:
                opts = {
                    "/context": ["list", "show", "new", "edit"]
                    + ctx.db.context_names(),
                    "/agent": ["list", "show", "new", "edit"] + ctx.db.context_names(),
                    "/mode": ["manual", "auto"],
                    "/config": ["max_steps", "compact", "verbose", "markdown", "sound"],
                    "/theme": ["set", "edit"],
                    "/sessions": ["use", "rm"],
                    "/tools": ["on", "off", "add", "rm"],
                    "/keys": ["use"],
                    "/compact": ["--dry-run", "mini", "full"],
                    "/model": ["auto"] + ctx.profile["models"],
                    "/system-prompt": ["reset"],
                    "/spawn": ctx.db.context_names(),
                }.get(cmd, [])
            elif len(done) == 2:
                if cmd == "/sessions":
                    opts = ctx.list_sessions()[::-1]
                elif cmd in ("/context", "/agent") and done[1] in ("show", "edit"):
                    opts = ctx.db.context_names()
                elif cmd == "/tools" and done[1] in ("on", "off", "rm"):
                    opts = [
                        n
                        for n in ctx.tools
                        if done[1] != "rm" or n.startswith("custom_")
                    ]
                elif cmd == "/keys":
                    opts = [k[0] for k in ctx.keystore.list_keys()]
                elif cmd == "/config" and done[1] == "verbose":
                    opts = ["less", "normal", "full"]
                elif cmd == "/config" and done[1] == "markdown":
                    opts = ["on", "off"]
                elif cmd == "/config" and done[1] == "sound":
                    opts = ["on", "off"]
                elif cmd == "/theme" and done[1] == "set":
                    opts = list(ThemeCommand.ALL)
                elif cmd == "/theme" and done[1] == "edit":
                    opts = list(THEME_ROLES)
            elif len(done) == 3 and cmd in ("/context", "/agent") and done[1] == "edit":
                opts = list(ContextCommand.FIELDS)
            elif len(done) >= 3 and cmd == "/theme" and done[1] == "edit":
                opts = ["color=", "bold=", "reverse=", "dim="]
            prefix = " ".join(done) + " "
            self.suggestions = [
                (prefix + o, "") for o in opts if o.startswith(word) and o != word
            ]

    @staticmethod
    def _path_suggestions(
        app: "GminiApp", head: str, partial: str
    ) -> List[Tuple[str, str]]:
        folder, _, name = partial.rpartition("/")
        try:
            base = resolve_sandboxed_path(app.ctx.workdir, folder or ".")
            found = sorted(base.iterdir())
        except (OSError, PermissionError):
            return []
        out = []
        for p in found:
            if (
                p.name.startswith(name)
                and (name.startswith(".") or not p.name.startswith("."))
                and " " not in p.name
            ):
                rel = (
                    (folder + "/" if folder else "")
                    + p.name
                    + ("/" if p.is_dir() else "")
                )
                if rel != partial:
                    out.append((head + rel, ""))
        return out[:50]

    def draw_input(self) -> None:
        with self.lock:
            self._draw_input()

    def _draw_input(self) -> None:
        w = self.win_z2
        r_in = self.Z2_HEIGHT - 1
        sugg_start = 3  # 0 divisor · 1 sesión · 2 cupos · 3.. sugerencias · r_in input
        for row in range(sugg_start, r_in):
            w.move(row, 0)
            w.clrtoeol()
        visible = r_in - sugg_start
        first = max(0, self.sugg_index - visible + 1)
        for row, (name, summary) in enumerate(
            self.suggestions[first : first + visible]
        ):
            selected = first + row == self.sugg_index
            text = f"{'›' if selected else ' '} {name:<16} {summary}"
            try:
                w.addnstr(
                    sugg_start + row,
                    0,
                    text,
                    self.cols - 1,
                    self.STYLE_ATTR["bold" if selected else "dim"],
                )
            except curses.error:
                pass
        w.move(r_in, 0)
        w.clrtoeol()
        label = self.prompt_label
        avail = max(1, self.cols - len(label) - 1)
        # scroll horizontal: la vista sigue al cursor cuando la línea es más larga que la pantalla
        start = self.cursor_pos - avail + 1 if self.cursor_pos >= avail else 0
        shown = self.input_buf.replace("\n", "⏎").replace("\t", " ")[
            start : start + avail
        ]
        if start > 0 and shown:
            shown = "…" + shown[1:]
        try:
            w.addnstr(
                r_in,
                0,
                label,
                self.cols,
                self.STYLE_ATTR.get(self.prompt_style, curses.A_NORMAL),
            )
            w.addnstr(
                r_in,
                len(label),
                shown,
                max(0, self.cols - len(label)),
                self.STYLE_ATTR["bold"],
            )
        except curses.error:
            pass
        w.move(r_in, max(0, min(self.cols - 1, len(label) + self.cursor_pos - start)))
        w.noutrefresh()
        curses.doupdate()

    def _reset_input(self) -> None:
        self.input_buf, self.cursor_pos, self.suggestions = "", 0, []

    def _set_input(self, text: str) -> None:
        self.input_buf, self.cursor_pos, self.suggestions = text, len(text), []
        self.draw_input()

    def _history_prev(self) -> None:
        if not self.history:
            return
        self.history_pos = max(0, self.history_pos - 1)
        self._set_input(self.history[self.history_pos])

    def _history_next(self) -> None:
        self.history_pos = min(len(self.history), self.history_pos + 1)
        self._set_input(
            self.history[self.history_pos]
            if self.history_pos < len(self.history)
            else ""
        )

    def _accept_suggestion(self) -> None:
        if not self.suggestions:
            self._update_suggestions()
        if self.suggestions:
            text = self.suggestions[self.sugg_index][0]
            self.input_buf = text if text.endswith("/") else text + " "
            self.cursor_pos = len(self.input_buf)
            self._update_suggestions()
        self.draw_input()

    def _get_key(self) -> Any:
        """Lee una tecla; reconoce las marcas de pegado y devuelve 'ESC' para Escape solo."""
        ch = self.win_z2.get_wch()
        if ch != "\x1b":
            return ch
        seq = ""
        self.win_z2.timeout(30)
        try:
            while len(seq) < 5 and not seq.endswith("~"):
                nxt = self.win_z2.get_wch()
                seq += nxt if isinstance(nxt, str) else ""
                if not seq.startswith("["):
                    break
        except curses.error:
            pass
        finally:
            self.win_z2.timeout(1000)
        if seq in ("[200~", "[201~"):
            self.pasting = seq == "[200~"
            return None
        if seq in ("\r", "\n"):  # Alt+Enter
            return "\n"
        return "ESC" if not seq else None

    def _edit_key(self, ch: Any) -> bool:
        """Teclas de edición comunes al prompt y a las preguntas."""
        if self.pasting and ch in ("\r", "\n", "\t"):
            ch = "\t" if ch == "\t" else "\n"
        elif ch in ("\r", "\t"):
            return False
        if ch in (curses.KEY_BACKSPACE, "\x7f", "\b"):
            self.input_buf, self.cursor_pos = delete_before(
                self.input_buf, self.cursor_pos
            )
        elif ch == curses.KEY_DC:
            self.input_buf, self.cursor_pos = delete_after(
                self.input_buf, self.cursor_pos
            )
        elif ch == curses.KEY_LEFT:
            self.cursor_pos = max(0, self.cursor_pos - 1)
        elif ch == curses.KEY_RIGHT:
            self.cursor_pos = min(len(self.input_buf), self.cursor_pos + 1)
        elif (
            isinstance(ch, str)
            and ch != "ESC"
            and (ch.isprintable() or ch in ("\n", "\t"))
        ):
            self.input_buf, self.cursor_pos = insert_char(
                self.input_buf, self.cursor_pos, ch
            )
        else:
            return False
        self._update_suggestions()
        self.draw_input()
        return True

    def _ask(self, prompt: str, label: str, read: Callable[[], str]) -> str:
        if self.notifier:
            self.notifier.notify("attention")
        self.append(prompt, "warn")
        saved = (
            self.prompt_label,
            self.input_buf,
            self.cursor_pos,
            self.prompt_style,
            self.route_block,
        )
        self.in_ask = True
        (
            self.prompt_label,
            self.prompt_style,
            self.input_buf,
            self.cursor_pos,
            self.suggestions,
        ) = label, "h_warn", "", 0, []
        self.draw_input()
        try:
            return read()
        finally:
            self.in_ask = False
            (
                self.prompt_label,
                self.input_buf,
                self.cursor_pos,
                self.prompt_style,
                self.route_block,
            ) = saved
            self.draw_input()

    def _next_key(self) -> Any:
        while True:
            try:
                return self._get_key()
            except curses.error:  # timeout de 1s
                continue

    def ask_key(self, prompt: str, options: str, default: str = "n") -> str:
        """Confirmación de una sola tecla. Enter o Esc = `default` (la opción más segura/conservadora)."""

        def read() -> str:
            curses.flushinp()  # lo tipeado antes de la pregunta no la responde
            while True:
                ch = self._next_key()
                if self.pasting:
                    continue
                if ch in ("\r", "\n", "ESC", curses.KEY_ENTER):
                    return default
                if isinstance(ch, str) and ch.lower() in options:
                    return ch.lower()

        return self._ask(prompt, f"Choice: {' • '.join(options)} ❯ ", read)

    def ask_text(self, prompt: str) -> str:
        def read() -> str:
            while True:
                ch = self._next_key()
                if ch == "ESC":
                    return ""
                if not self.pasting and (ch == "\r" or ch == curses.KEY_ENTER):
                    text = self.input_buf.strip()
                    self.append("  " + text.replace("\n", "\n  "), "bold")
                    return text
                self._edit_key(ch)

        return self._ask(prompt, "… ❯ ", read)

    def run(self, app: "GminiApp") -> None:
        self.app = app
        threading.Thread(target=self._ticker, daemon=True).start()
        self.redraw_all()
        curses.doupdate()
        while True:
            try:
                ch = self._get_key()
            except curses.error:  # timeout idle: refresca countdown RPM
                app.refresh_status()
                self.draw_input()
                continue
            except KeyboardInterrupt:
                self._reset_input()
                self.draw_input()
                continue
            if ch is None:
                continue
            if ch == curses.KEY_RESIZE:
                self.handle_resize()
                continue
            if not self.pasting and (ch == "\r" or ch == curses.KEY_ENTER):
                line = self.input_buf.strip()
                self._reset_input()
                self.draw_input()
                if not line:
                    continue
                shown = mask_connect_line(line)  # FIX 5
                if line.split()[0] not in ("/clear", "/quit", "/exit"):
                    self.append_user(self.prompt_label, shown)
                if shown == line:  # las líneas con API key no van al historial
                    self.history.append(line)
                self.history_pos = len(self.history)
                try:
                    if line.startswith("/"):
                        if app.registry.dispatch(line, app) is False:
                            break
                    else:
                        app.run_turn(line)
                except KeyboardInterrupt:
                    self.append("Cancelado (Ctrl-C).", "warn")
                app.refresh_status()
                self.draw_input()
                continue
            if ch == "ESC":
                self.suggestions = []
                self.draw_input()
                continue
            if ch == "\t" and not self.pasting:
                self._accept_suggestion()
                continue
            if ch in (curses.KEY_UP, curses.KEY_DOWN):
                step = -1 if ch == curses.KEY_UP else 1
                if self.suggestions:
                    self.sugg_index = (self.sugg_index + step) % len(self.suggestions)
                    self.draw_input()
                elif step < 0:
                    self._history_prev()
                else:
                    self._history_next()
                continue
            if ch == curses.KEY_PPAGE:
                self.scroll(max(1, self.z1_height // 2))
                continue
            if ch == curses.KEY_NPAGE:
                self.scroll(-max(1, self.z1_height // 2))
                continue
            if ch == "\x01" or (ch == curses.KEY_HOME and self.input_buf):
                self.cursor_pos = 0
                self.draw_input()
                continue
            if ch == "\x05" or (ch == curses.KEY_END and self.input_buf):
                self.cursor_pos = len(self.input_buf)
                self.draw_input()
                continue
            if ch == curses.KEY_HOME:
                self.scroll(10**6)
                continue
            if ch == curses.KEY_END:
                self.scroll(-(10**6))
                continue
            self._edit_key(ch)


DEFAULT_DATA_DIR = (
    Path(os.environ.get("XDG_DATA_HOME", Path.home() / ".local" / "share")) / "gmini"
)


def main() -> None:
    p = argparse.ArgumentParser(
        description="Gmini v0.1 - REPL agente Gemini v1beta (UI curses)"
    )
    p.add_argument("--workdir", type=Path, default=Path.cwd())
    p.add_argument(
        "--sessions-dir", type=Path, default=Path(__file__).with_name("sessions")
    )
    p.add_argument("--db", type=Path, default=DEFAULT_DATA_DIR / "gmini.db")
    p.add_argument(
        "--prefs-file", type=Path, default=DEFAULT_DATA_DIR / "gmini_prefs.json"
    )
    p.add_argument("--no-color", action="store_true")
    args = p.parse_args()

    persistent = PersistentSettings(args.prefs_file)
    quota = QuotaManager() if QuotaManager is not None else None
    db = Database(
        args.db
    )  # única fuente de verdad: keys, logs, tools custom, agentes, sesiones
    ks = KeyStore(db)
    imported = db.migrate_json(args.sessions_dir)

    def _run(stdscr: "curses._CursesWindow") -> None:
        ui = CursesUI(
            stdscr, color=not args.no_color, theme=resolve_theme(db, persistent)
        )
        ui.markdown_enabled = bool(persistent.get("markdown", True))
        ctx = SessionContext(db, args.workdir, ks, ui, persistent, quota)
        app = GminiApp(ctx, GeminiNativeClient(), ui, persistent)
        if ctx.resumed:
            app.replay()
            ui.append(f"Sesión retomada: {ctx.session_id}", "success")
        app.refresh_status()
        if imported:
            ui.append(
                f"{imported} sesión(es) JSON importadas a la base de datos.", "info"
            )
        ui.run(app)

    def _run_safe(stdscr: "curses._CursesWindow") -> None:
        try:
            _run(stdscr)
        except Exception:
            import traceback

            error_msg = traceback.format_exc()
            try:
                curses.endwin()
            except Exception:
                pass
            try:
                db.log_error("crash", error_msg, level="FATAL")
            except Exception:
                pass
            with open("gmini_error.log", "w") as f:
                f.write(error_msg)
            sys.stderr.write(
                "Gmini ha fallado. Detalles en /logs (o gmini_error.log de respaldo).\n"
            )
            sys.exit(1)

    try:
        curses.wrapper(_run_safe)
    finally:
        sys.stdout.write("\x1b[?2004l")
        sys.stdout.flush()


if __name__ == "__main__":
    main()
