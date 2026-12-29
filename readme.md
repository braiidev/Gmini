# Gmini v0.1

REPL agente minimalista sobre Gemini v1beta (streaming SSE) con interfaz curses.
Un asistente de programación que vive en tu terminal: lee, escribe y edita archivos
de tu proyecto, ejecuta comandos, y **siempre pide confirmación antes de tocar nada**.

## Qué es

Un agente de código autocontenido en un solo archivo Python, sin frameworks:

- **UI curses en 3 zonas**: banner (Z0), historial scrolleable (Z1), status + input
  con autocompletado (Z2).
- **Multi-agente**: contextos/agentes con prompt, modelos, modo y tools propias
  (`code`, `general`, `planning`, `agentsmith` por defecto; creás los tuyos).
- **Memoria persistente**: sesiones, historial, cambios de archivos, keys, temas,
  tools custom y cuota — todo en SQLite.
- **Gestión de cuota real**: límites RPM/RPD por modelo configurables (`/plan`),
  fallback automático entre modelos, prevención de 429.
- **Control humano**: confirmación con diff para cada escritura/edición, gate de
  bash (`once/always/cancel`), `/undo` que revierte archivos, stages que bloquean
  escritura (`/stage planning`).

## Requisitos

- Python 3.10+ (solo stdlib: `curses`, `sqlite3`, `urllib`, `threading`).
- Una API key de Gemini (`/connect` o env `GEMINA_APIKEY` / `GEMINI_API_KEY`).
- Opcional: módulo `gemini_quota_manager` en el mismo directorio (gestor externo
  de cuota; si no está, gmini funciona igual con su gestor interno).

## Ejecución

    python3 gmini.py [--workdir RUTA] [--db RUTA] [--prefs-file RUTA] [--no-color]

| Flag | Default |
|---|---|
| `--workdir` | directorio actual (sandbox del agente) |
| `--db` | `~/.local/share/gmini/gmini.db` |
| `--prefs-file` | `~/.local/share/gmini/gmini_prefs.json` |

## Primeros pasos

1. `/connect TU_APIKEY [alias]` — guarda y activa la key.
2. `/plan set gemini-... rpm=N rpd=N` — declará tu cuota real por modelo.
3. Escribí tu pedido (o `/help` para ver todo). `@archivo` inyecta el contenido
   de un archivo en el mensaje.

## Agentes por defecto

| Agente | Para qué |
|---|---|
| `code` | programar sobre un repo: lee antes de tocar, verifica después |
| `general` | preguntas en texto, sin tocar disco salvo necesidad |
| `planning` | propone estructura antes de ejecutar; no escribe nada |
| `agentsmith` | diseña y crea otros agentes (no puede tocar tu repo) |

Crear uno nuevo: `/agent new <nombre>` o pedile a `agentsmith` que lo diseñe.

## Tools del agente

`read_file`, `write_file`, `edit_file`, `run_bash`, `manage_tools`,
`list_agents`, `create_agent`, más las custom que agregues con
`/tools add <nombre> <desc> <plantilla con {params}>`.

## Comandos

### Sesiones
| Comando | Acción |
|---|---|
| `/new` | sesión nueva |
| `/sessions [use <id> \| rm <id> \| rm --all-older-than <N>]` | listar/restaurar/borrar |
| `/save` | fuerza persistencia a disco |
| `/search <texto>` | busca en todas las sesiones |
| `/export [archivo]` | exporta la charla a Markdown |
| `/compact [mini\|smart] [--dry-run]` | compacta el historial |
| `/clear` | limpia solo la vista |

### Turnos
| Comando | Acción |
|---|---|
| `/continue` | retoma turno cortado (max_steps/error/Ctrl-C) |
| `/retry` | deshace la última respuesta y reenvía el pedido |
| `/undo` / `/redo` | deshace/rehace turno completo (revierte archivos) |
| `/diff` | cambios de archivos de la sesión |

### Contexto
| Comando | Acción |
|---|---|
| `/agent` (`/context` alias) | `list \| show \| new \| edit` |
| `/prompt` | system prompt activo y origen de cada parte |
| `/system-prompt <archivo\|reset>` | reglas extra de sesión |
| `/spawn <agente> <prompt>` | subagente de una sola llamada |

### Ajustes
| Comando | Acción |
|---|---|
| `/model <nombre\|auto>` | fija/libera modelo |
| `/models` | modelos de tu cuenta vs tu plan |
| `/mode manual\|auto` | autoacepta cambios o los confirma |
| `/stage normal\|planning` | bloquea escritura transversalmente |
| `/config ...` | max_steps, compact, verbose, markdown, sound |
| `/plan [set <modelo> rpm=N rpd=N]` | tu cuota real por modelo |
| `/rpm` | estado de cuota en vivo |
| `/theme [set\|edit]` | paletas de color |
| `/connect` / `/keys` | gestiona API keys |
| `/tools` | habilita/deshabilita/crea tools |
| `/status` | resumen de sesión |
| `/logs` | errores internos |

### General
`/help [comando]`, `/exit` (`/quit`).

## Teclas

| Tecla | Acción |
|---|---|
| `Tab` | acepta sugerencia · `↑↓` navegan · `Esc` cierra |
| `Ctrl-J` | nueva línea en el input |
| `PgUp/PgDn` | scroll del historial · `Home/End` al tope/final |
| `Ctrl-A/Ctrl-E` | inicio/fin de línea |
| `Ctrl-C` | cancela el turno en curso |

## Notificaciones sonoras

Beeps sintetizados (sin assets): atención cuando el agente espera una tecla,
éxito/error/warn al cerrar turno. `/config sound on|off` (persiste).

## Datos

- **SQLite** (`gmini.db`): sesiones, mensajes, log, cambios de archivo, eventos,
  keys, temas, tools custom, plan de cuota, uso diario, versiones de prompts.
- **JSON** (`gmini_prefs.json`): preferencias globales (tema, modelo fijo,
  verbose, markdown, sound, última sesión).

## Arquitectura

Monolito de un archivo, secciones: utilidades puras → persistencia → tools →
base de datos → estado de sesión → comandos → vista de acciones → orquestador
(`GminiApp`) → UI curses (`CursesUI`). Streaming SSE parseado a mano sobre
`urllib`; sin SDK de Google.
