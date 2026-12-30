#!/usr/bin/env nix-shell
#!nix-shell -i bash -p pandoc texliveFull nodejs_22

# Usage: ./build-pdf.sh [输出文件]

set -euo pipefail
cd "$(dirname "$0")"

out=${1:-mini-cordis.pdf}

# 根块是给 tangler 生成文件用的；先确保生成文件是最新的，PDF 里再把根块
# 展开成生成后的文件内容，读者只看到拼好的代码。
node tools/tangle.ts

shopt -s nullglob
articles=(articles/[0-9][0-9]-*.md articles/appendix-mapping.md)

# 拼成一份 markdown 再交给 pandoc：
# - 代码块属性里的 #名字（如 #fiber/teardown）是 tangler 的标识，pandoc 不接受
#   名字里的 /，PDF 也不需要这些标签，去掉；
# - 带 file= 的根块展开成 tangler 生成的文件内容；
# - 其余含 <<名字>> 的中间组装块是 tangler 内部用的，PDF 里整块去掉。
filter=$(mktemp)
body=$(mktemp)
trap 'rm -f "$filter" "$body"' EXIT
cat > "$filter" <<'PERL'
use strict;
use warnings;

my @in = <>;
my @out;
my $i = 0;
while ($i < @in) {
  if ($in[$i] =~ /^( {0,3})(`{3,}|~{3,})(.*)$/) {
    my ($open, $attr) = ($2, $3);
    my @body;
    my $j = $i + 1;
    while ($j < @in) {
      if ($in[$j] =~ /^ {0,3}(`{3,}|~{3,})[ \t]*\r?\n?$/) {
        my $close = $1;
        last if substr($close, 0, 1) eq substr($open, 0, 1) && length($close) >= length($open);
      }
      push @body, $in[$j];
      $j++;
    }
    my $placeholder = grep { /^\s*<<.*>>\s*\r?\n?$/ } @body;
    my $header = $in[$i];
    $header =~ s/^( {0,3}`{3,}[^`]*\{[^}]*?) #[^ }\r\n]+/$1/;
    if ($attr =~ /\bfile=([^\s}]+)/ && $placeholder) {
      my $path = $1;
      open my $fh, '<', $path or die "build-pdf: 无法读取 $path: $!\n";
      my @content = <$fh>;
      close $fh;
      push @out, $header, @content;
      push @out, $in[$j] if $j < @in;
    } elsif ($placeholder) {
      for (my $k = $#out; $k >= 0; $k--) {
        next if $out[$k] =~ /^\s*$/;
        $out[$k] =~ s/：(\r?\n?)$/。$1/;
        last;
      }
    } else {
      push @out, $header, @body;
      push @out, $in[$j] if $j < @in;
    }
    $i = $j + 1;
    next;
  }
  push @out, $in[$i];
  $i++;
}
print @out;
PERL

: > "$body"
for article in "${articles[@]}"; do
  perl "$filter" "$article" >> "$body"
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
