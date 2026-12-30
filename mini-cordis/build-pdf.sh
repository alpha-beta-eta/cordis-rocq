#!/usr/bin/env nix-shell
#!nix-shell -i bash -p pandoc texliveFull

# Usage: ./build-pdf.sh [输出文件]

set -euo pipefail
cd "$(dirname "$0")"

out=${1:-mini-cordis.pdf}

shopt -s nullglob
articles=(articles/[0-9][0-9]-*.md articles/appendix-mapping.md)

# 拼成一份 markdown 再交给 pandoc。代码块属性里的 #名字（如 #fiber/teardown）
# 是给 tangler 用的标识；pandoc 不接受标识里的 /，PDF 也不需要这些标签，先去掉。
body=$(mktemp)
trap 'rm -f "$body"' EXIT
: > "$body"
for article in "${articles[@]}"; do
  perl -pe 's/^( {0,3}`{3,}[^`]*\{[^}]*?) #[^ }]+/$1/' "$article" >> "$body"
  printf '\n' >> "$body"
done

pandoc -f markdown "$body" \
  --pdf-engine=xelatex \
  --toc --toc-depth=2 \
  --metadata title="mini-cordis" \
  --metadata lang=zh-CN \
  -V documentclass=report \
  -V geometry:margin=2.2cm \
  -V fontsize=10pt \
  -V CJKmainfont=FandolSong-Regular.otf \
  -V CJKmonofont=FandolFang-Regular.otf \
  -V monofont=DejaVuSansMono.ttf \
  -o "$out"

echo "wrote $out"
