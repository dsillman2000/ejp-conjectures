#!/usr/bin/env bash
# Build, serve or report the URL of one paper-specific Verso Blueprint site.
# Usage: scripts/blueprint.sh {build|serve|url} [PAPER]   (PAPER defaults to $PAPER or the only available paper)
set -euo pipefail

MODE="${1:-build}"
[[ $# -gt 0 ]] && shift || true
PAPER="${1:-${PAPER:-}}"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BP_ROOT="$ROOT/blueprints"

if [[ -z "$PAPER" ]]; then
  papers=()
  for d in "$BP_ROOT"/*/; do
    [[ -f "$d/lakefile.lean" ]] && papers+=("$(basename "$d")")
  done
  if [[ ${#papers[@]} -eq 1 ]]; then
    PAPER="${papers[0]}"
  else
    echo "Specify a paper, e.g. make blueprint \"${papers[0]:-PAPER}\". Available: ${papers[*]:-none}" >&2
    exit 2
  fi
fi

PAPER_DIR="$BP_ROOT/$PAPER"
if [[ ! -f "$PAPER_DIR/lakefile.lean" ]]; then
  echo "No blueprint for paper '$PAPER' under $BP_ROOT" >&2
  exit 2
fi
SITE="$PAPER_DIR/_out/site/html-multi"
PORT="${PORT:-8765}"

build_site() {
  (cd "$PAPER_DIR" && lake exe vbp build)
  # VersoBlueprint hardcodes a white DOT background and absolute source paths.
  # Normalize links in both HTML and JSON, and apply the site's dark palette.
  find "$SITE" -type f \( -name '*.html' -o -name '*.json' \) -exec sed -i '' -E \
    -e 's#(/blob/main/)[^"\\ ]*/ejp-conjectures/#\1#g' \
    -e 's#-L"#"#g' \
    -e 's/bgcolor=\\"white\\"/bgcolor=\\"#0c0c0e\\"/g' \
    -e 's/color=\\"#6b7280\\"/color=\\"#9ca3af\\"/g' \
    -e 's/color=\\"#cbd5e1\\"/color=\\"#4b5563\\"/g' {} +
  # VersoBlueprint injects a floating "Style" selector on every page. Drop the
  # calls that install it; the saved theme is still applied to the document.
  find "$SITE" -type f -name '*.html' -exec sed -i '' -E \
    '/^[[:space:]]*installSwitcher\(\);[[:space:]]*$/d' {} +
  # Bundle the site fonts locally and replace the generator's Times New Roman /
  # Consolas / Menlo stacks with Source Serif 4 and Roboto Mono.
  python3 - "$SITE" "$PAPER_DIR" <<'PY'
import pathlib, shutil, sys
site, paper = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
fontdir = site / 'fonts'
fontdir.mkdir(parents=True, exist_ok=True)
for name in ('serif-normal.woff2', 'serif-italic.woff2', 'mono-normal.woff2'):
    shutil.copyfile(paper / 'fonts' / name, fontdir / name)
style = """<style id="bp-site-fonts">
@font-face{font-family:'Source Serif 4';font-style:normal;font-weight:400 700;font-display:swap;src:url('/fonts/serif-normal.woff2') format('woff2')}
@font-face{font-family:'Source Serif 4';font-style:italic;font-weight:400 700;font-display:swap;src:url('/fonts/serif-italic.woff2') format('woff2')}
@font-face{font-family:'Roboto Mono';font-style:normal;font-weight:400 700;font-display:swap;src:url('/fonts/mono-normal.woff2') format('woff2')}
:root{--verso-text-font-family:'Source Serif 4',Georgia,serif;--verso-structure-font-family:'Source Serif 4',Georgia,serif;--verso-code-font-family:'Roboto Mono',ui-monospace,monospace;--bp-font-mono:'Roboto Mono',ui-monospace,monospace}
body{font-family:var(--verso-text-font-family)}
</style>
"""
mono_old = 'ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, "Liberation Mono", monospace'
mono_new = "'Roboto Mono', ui-monospace, monospace"
mono_fallback_old = 'var(--bp-font-mono, ui-monospace, SFMono-Regular, Menlo, Consolas, monospace)'
mono_fallback_new = "var(--bp-font-mono, 'Roboto Mono', ui-monospace, monospace)"
for page in site.rglob('*.html'):
    s = page.read_text()
    s = s.replace(', \'Times New Roman\'', '')
    s = s.replace(mono_old, mono_new).replace(mono_fallback_old, mono_fallback_new)
    if 'id="bp-site-fonts"' not in s:
        s = s.replace('</head>', style + '</head>', 1)
    page.write_text(s)
katex = site / '-verso-data' / 'katex' / 'katex.css'
if katex.exists():
    s = katex.read_text().replace('KaTeX_Main,Times New Roman,serif', "KaTeX_Main,'Source Serif 4',serif")
    katex.write_text(s)
PY
}

case "$MODE" in
  build)
    build_site
    echo "Built blueprint '$PAPER' at $SITE"
    ;;
  serve)
    [[ -d "$SITE" ]] || build_site
    echo "LAN:  http://$(ipconfig getifaddr en0 2>/dev/null || echo 127.0.0.1):$PORT/"
    echo "Local: http://127.0.0.1:$PORT/"
    cd "$SITE" && exec python3 -m http.server "$PORT" --bind 0.0.0.0
    ;;
  url)
    echo "Paper: $PAPER"
    echo "LAN:  http://$(ipconfig getifaddr en0 2>/dev/null || echo 127.0.0.1):$PORT/"
    echo "Local: http://127.0.0.1:$PORT/"
    ;;
  *)
    echo "Unknown mode: $MODE (expected build|serve|url)" >&2
    exit 2
    ;;
esac
