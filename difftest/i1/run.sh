#!/bin/sh
# I1 检查的对拍 (在 WSL 中运行): sh i1/run.sh [随机程序个数, 默认 3000] [种子, 默认 1]
# 形式一侧是 theories/Edsl/ProvLinear.v 的 i1_errors (ExtractI1.v 抽取到 i1.ml, 证明见 i1_sound),
# 分析器一侧是 edsl/racket/sym.rkt 的 analyze. 比较每个插件的 I1 结论 (哪些键有路径漏了、哪些提供了两次):
# 1. edsl/out/racket 与 edsl/out/ocaml 的全部 AST (两个前端渲染的同一批插件, 先由 check.sh 生成);
# 2. edsl/racket/bad/ 里分析不过的插件 (含 I1 的反例 partial、loop-provide);
# 3. 随机程序. 结果写到 .out/i1.txt, 有分歧时退出码非零.
# I1_MUTANT=loop-once|try-body|par-first|if-then 跑故意读错一种结构的检查 (对拍的自检, 应当有分歧).
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
N=${1:-3000}
SEED=${2:-1}
BUILD=${BUILD:-$HOME/.cache/cordis-difftest-i1}
eval "$(opam env 2>/dev/null)" || true
mkdir -p "$BUILD" "$HERE/../.out"
cp "$HERE"/i1.ml "$HERE"/i1.mli "$HERE"/cmp.ml "$BUILD"/
( cd "$BUILD" && ocamlopt -w -a -c i1.mli i1.ml && ocamlopt -w -a i1.cmx cmp.ml -o cmp )
E="$HERE/../../edsl"
BAD="partial early opt-put cycle local-root ksub mount-local platform-absent loop-provide par-try par-await live-self"
{
  racket "$HERE/ana.rkt" ast "$E"/out/racket/*.ast "$E"/out/ocaml/*.ast
  racket "$HERE/ana.rkt" rkt $(for f in $BAD; do echo "$E/racket/bad/$f.rkt"; done)
  racket "$HERE/ana.rkt" random "$N" "$SEED"
} > "$BUILD/cases.txt"
OUT="$HERE/../.out/i1.txt"
RC=0; "$BUILD/cmp" < "$BUILD/cases.txt" > "$OUT" || RC=$?
tail -1 "$OUT"
echo "I1 verdicts: $(grep -c '^ok .* ()$' "$OUT" || true) pass, $(grep -c '^ok .*(("' "$OUT" || true) rejected (agreeing)"
grep '^diverge' "$OUT" | head -5 || true
exit $RC
