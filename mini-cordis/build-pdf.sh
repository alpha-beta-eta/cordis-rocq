#!/usr/bin/env nix-shell
#!nix-shell -i bash -p pandoc texliveFull nodejs_22

# Usage: ./build-pdf.sh [输出文件]

set -euo pipefail
cd "$(dirname "$0")"

out=${1:-mini-cordis.pdf}

# 先让 tangler 生成最新的文件；正文里的根块和组装块只是构建用的，PDF 里不展示，
# 完整源码和测试统一放进附录。
node tools/tangle.ts

shopt -s nullglob
chapters=(articles/[0-9][0-9]-*.md articles/appendix-mapping.md)

filter=$(mktemp)
body=$(mktemp)
trap 'rm -f "$filter" "$body"' EXIT
cat > "$filter" <<'PERL'
use strict;
use warnings;

my $mode = shift @ARGV;    # drop | expand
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
    my $header = $in[$i];
    $header =~ s/^( {0,3}`{3,}[^`]*\{[^}]*?) #[^ }\r\n]+/$1/;
    my $placeholder = grep { /^\s*<<.*>>\s*\r?\n?$/ } @body;
    if ($attr =~ /\bfile=([^\s}]+)/ && $mode eq 'expand') {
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
for article in "${chapters[@]}"; do
  perl "$filter" drop "$article" >> "$body"
  printf '\n' >> "$body"
done

# 附录：完整源码与测试
{
  printf '# 附录：完整源码\n\n'
  for file in src/*.ts scenarios/*.ts; do
    [ -e "$file" ] || continue
    printf '## `%s`\n\n```ts\n' "$file"
    cat "$file"
    printf '```\n\n'
  done
} >> "$body"
if [ -f articles/appendix-tests.md ]; then
  perl "$filter" expand articles/appendix-tests.md >> "$body"
  printf '\n' >> "$body"
fi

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
