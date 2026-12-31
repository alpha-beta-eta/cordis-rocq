#!/usr/bin/env nix-shell
#!nix-shell -i bash -p pandoc texliveFull nodejs_22

# Usage: ./build-pdf.sh [output.pdf]

set -euo pipefail
cd "$(dirname "$0")"

out=${1:-mini-cordis.pdf}

# Regenerate sources first. Root and assembly blocks in the articles are build
# scaffolding and are hidden in the PDF; complete sources and tests live in the
# appendices.
node tools/tangle.ts

shopt -s nullglob
chapters=(articles/[0-9][0-9]-*.md articles/appendix-mapping.md articles/appendix-source.md)

filter=$(mktemp)
luafilter=$(mktemp)
body=$(mktemp)
trap 'rm -f "$filter" "$luafilter" "$body"' EXIT
cat > "$luafilter" <<'LUA'
function CodeBlock(el)
  if el.classes:includes('text') then
    return {
      pandoc.RawBlock('latex', '\\begin{minipage}{\\linewidth}'),
      el,
      pandoc.RawBlock('latex', '\\end{minipage}')
    }
  end
end
LUA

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
      open my $fh, '<', $path or die "build-pdf: cannot read $path: $!\n";
      my @content = <$fh>;
      close $fh;
      push @out, $header, @content;
      push @out, $in[$j] if $j < @in;
    } elsif ($placeholder) {
      # Drop tangler blocks; if the previous paragraph ended with a fullwidth
      # colon, replace it with a fullwidth period.
      for (my $k = $#out; $k >= 0; $k--) {
        next if $out[$k] =~ /^\s*$/;
        $out[$k] =~ s/\x{ff1a}(\r?\n?)$/\x{3002}$1/;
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

# Appendix: complete sources.
for file in src/*.ts scenarios/*.ts; do
  [ -e "$file" ] || continue
  printf '## `%s`\n\n```ts\n' "$file" >> "$body"
  cat "$file" >> "$body"
  printf '```\n\n' >> "$body"
done
if [ -f articles/appendix-tests.md ]; then
  perl "$filter" expand articles/appendix-tests.md >> "$body"
  printf '\n' >> "$body"
fi

pandoc -f markdown "$body" \
  --pdf-engine=xelatex \
  --lua-filter="$luafilter" \
  --toc --toc-depth=2 \
  --metadata title="mini-cordis" \
  --metadata lang=zh-CN \
  -V documentclass=report \
  -V geometry:margin=2.2cm \
  -V fontsize=10pt \
  -V mainfont=InriaSerif-Regular.otf \
  -V mainfontoptions=BoldFont=InriaSerif-Bold.otf,ItalicFont=InriaSerif-Italic.otf,BoldItalicFont=InriaSerif-BoldItalic.otf \
  -V CJKmainfont=FandolSong-Regular.otf \
  -V CJKmonofont=FandolHei-Regular.otf \
  -V monofont=DejaVuSansMono.ttf \
  -o "$out"

echo "wrote $out"
