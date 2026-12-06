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
