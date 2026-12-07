#!/usr/bin/env bash
# Export the <body> contents of an already-generated Verso Blueprint site.
#
# Usage:
#   PAPER=<paper> EXPORT_FORMAT=dir|merged bash scripts/blueprint-export.sh
#   bash scripts/blueprint-export.sh [PAPER] [dir|merged]
#
# PAPER defaults to the only paper under blueprints/. EXPORT_FORMAT defaults to
# `dir`, which mirrors every page under blueprints/<Paper>/_out/export/ as a
# body-only HTML file. `merged` writes a single minimal HTML file,
# blueprints/<Paper>/_out/export-merged.html, with one <section data-page="...">
# per page. No CSS or JavaScript is copied.
set -euo pipefail

PAPER="${1:-${PAPER:-}}"
FORMAT="${2:-${EXPORT_FORMAT:-dir}}"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BP_ROOT="$ROOT/blueprints"

if [[ "$FORMAT" != "dir" && "$FORMAT" != "merged" ]]; then
  echo "Unknown export format: $FORMAT (expected dir|merged)" >&2
  exit 2
fi

if [[ -z "$PAPER" ]]; then
  papers=()
  for d in "$BP_ROOT"/*/; do
    [[ -f "$d/lakefile.lean" ]] && papers+=("$(basename "$d")")
  done
  if [[ ${#papers[@]} -eq 1 ]]; then
    PAPER="${papers[0]}"
  else
    echo "Specify a paper, e.g. make blueprint-export \"${papers[0]:-PAPER}\". Available: ${papers[*]:-none}" >&2
    exit 2
  fi
fi

PAPER_DIR="$BP_ROOT/$PAPER"
SITE="$PAPER_DIR/_out/site/html-multi"
OUT_DIR="$PAPER_DIR/_out/export"
OUT_MERGED="$PAPER_DIR/_out/export-merged.html"

if [[ ! -d "$SITE" ]]; then
  echo "No generated blueprint at $SITE; run 'make blueprint \"$PAPER\"' first." >&2
  exit 2
fi

# Print the body contents of one page, minus script/style nodes.
extract_body() {
  local file="$1"
  if command -v htmlq >/dev/null 2>&1; then
    htmlq -r script -r style 'body > *' < "$file"
  else
    python3 - "$file" <<'PY'
import sys
from html.parser import HTMLParser

class Body(HTMLParser):
    skip = 0
    in_body = False
    out: list[str] = []

    def handle_starttag(self, tag, attrs):
        if tag == 'body':
            self.in_body = True
            return
        if not self.in_body:
            return
        if tag in ('script', 'style'):
            self.skip += 1
            return
        if self.skip:
            return
        self.out.append(self.get_starttag_text())

    def handle_startendtag(self, tag, attrs):
        if self.in_body and not self.skip and tag not in ('script', 'style'):
            self.out.append(self.get_starttag_text())

    def handle_endtag(self, tag):
        if tag == 'body':
            self.in_body = False
            return
        if not self.in_body:
            return
        if tag in ('script', 'style'):
            self.skip = max(0, self.skip - 1)
            return
        if self.skip:
            return
        self.out.append(f'</{tag}>')

    def handle_data(self, data):
        if self.in_body and not self.skip:
            self.out.append(data)

parser = Body()
parser.feed(open(sys.argv[1], encoding='utf-8').read())
sys.stdout.write(''.join(parser.out))
PY
  fi
}

# Pages in a stable order, with the root index first.
pages=()
[[ -f "$SITE/index.html" ]] && pages+=("$SITE/index.html")
while IFS= read -r f; do
  [[ "$f" == "$SITE/index.html" ]] && continue
  pages+=("$f")
done < <(find "$SITE" -type f -name '*.html' | sort)

if [[ ${#pages[@]} -eq 0 ]]; then
  echo "No HTML pages found under $SITE" >&2
  exit 2
fi

if [[ "$FORMAT" == "dir" ]]; then
  rm -rf "$OUT_DIR"
  for f in "${pages[@]}"; do
    rel="${f#"$SITE"/}"
    dest="$OUT_DIR/$rel"
    mkdir -p "$(dirname "$dest")"
    {
      printf '<!-- source: %s -->\n' "$rel"
      extract_body "$f"
    } > "$dest"
  done
  count=$(find "$OUT_DIR" -type f -name '*.html' | wc -l | tr -d ' ')
  size=$(du -sh "$OUT_DIR" | cut -f1)
  echo "Exported $count pages ($size) to $OUT_DIR"
else
  {
    printf '<!DOCTYPE html>\n<html>\n<body>\n'
    for f in "${pages[@]}"; do
      rel="${f#"$SITE"/}"
      printf '<section data-page="%s">\n' "$rel"
      extract_body "$f"
      printf '</section>\n'
    done
    printf '</body>\n</html>\n'
  } > "$OUT_MERGED"
  size=$(du -h "$OUT_MERGED" | cut -f1)
  echo "Exported ${#pages[@]} pages ($size) to $OUT_MERGED"
fi
