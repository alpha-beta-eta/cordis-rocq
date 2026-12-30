#!/usr/bin/env nix-shell
#!nix-shell -i bash -p pandoc texliveFull

# 把 articles/ 下的章节按顺序拼成一份 PDF。用法：./build-pdf.sh [输出文件]
# 第一次运行会下载完整的 TeX Live，之后走缓存。

set -euo pipefail
cd "$(dirname "$0")"

out=${1:-mini-cordis.pdf}

shopt -s nullglob
articles=(articles/[0-9][0-9]-*.md articles/appendix-mapping.md)

# 代码块的 #名字 是给 tangler 用的，PDF 里不需要标签；同一个片段被多次改写时
# 这些名字会重复，去掉以免 LaTeX 报 multiply-defined labels。
filter=$(mktemp)
trap 'rm -f "$filter"' EXIT
cat > "$filter" <<'LUA'
function CodeBlock(el)
  el.identifier = ''
  return el
end
LUA

pandoc "${articles[@]}" \
  --pdf-engine=xelatex \
  --lua-filter="$filter" \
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
