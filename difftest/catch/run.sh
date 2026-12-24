#!/bin/sh
# 局部 catch: rt.js 与 Ext/Catch.v 的可执行 CStep 逐步对拍 (在 WSL 中运行): sh catch/run.sh [最大脚本长度, 默认 3] [种子, 默认 o,1,2,3]
# 1. 编译 replay (catch/calculus.ml 由 ExtractCatch.v 抽取, 见 README.md);
# 2. 在 rt.js 上跑 run.mjs 的用例, 轨迹交给 replay 重放;
# 3. 按分歧种类计数, 每类给出最短见证. 结果写到 .out/catch.txt.
# RT_MUTANT=no-undo|wrong-depth|catch-provider 跑故意改坏的 catch (对拍的自检).
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
LEN=${1:-3}
SEEDS=${2:-o,1,2,3}
BUILD=${BUILD:-$HOME/.cache/cordis-difftest-catch}
eval "$(opam env 2>/dev/null)" || true
mkdir -p "$BUILD" "$HERE/../.out"
cp "$HERE"/calculus.ml "$HERE"/calculus.mli "$HERE"/replay.ml "$BUILD"/
( cd "$BUILD" && ocamlopt -w -a -c calculus.mli calculus.ml &&
  ocamlopt -w +a-4-9-26-27-32..42-44-45-48-70 calculus.cmx replay.ml -o replay )
node "$HERE/run.mjs" "$LEN" "$SEEDS" > "$BUILD/trace.txt"
"$BUILD/replay" "$BUILD/trace.txt" > "$HERE/../.out/catch.txt"
OUT="$HERE/../.out/catch.txt"
echo "cases: $(wc -l < "$OUT"), ok: $(grep -c ' ok$' "$OUT" || true)"
# 每种分歧: 个数与最短的见证 (事件序号最小的)
grep ' diverge ' "$OUT" | awk '{k=$4; n[k]++; if (!(k in best) || $3+0 < bn[k]) {best[k]=$0; bn[k]=$3+0}} END {for (k in n) print n[k], k, "e.g.", best[k]}' | sort -rn
# 规则覆盖: 轨迹里 catch 与失败的次数
grep -o "^ev \(catch\|step [0-9]* fail\) " "$BUILD/trace.txt" | sed "s/ [0-9]* / /" | sort | uniq -c
rm -f "$BUILD/trace.txt"
