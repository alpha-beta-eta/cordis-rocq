#!/bin/sh
# rt.js 的键卫生组合与 keys/theories/KeysOptional.v、KeysIntersect.v 逐步对拍 (在 WSL 中运行):
#   KEYSEXT_LIB=optional|intersect sh keysext/run.sh [最大脚本长度, 默认 3] [种子, 默认 o,1,2,3]
# keysext/keysextcalc.ml 由 ExtractKeysExt.v 抽取. 结果写到 .out/keysext-<库>.txt, 汇总 (../rt/summarize.mjs) 写到 .out/summary-keysext-<库>.md.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
LEN=${1:-3}
SEEDS=${2:-o,1,2,3}
LIB=${KEYSEXT_LIB:-optional}
BUILD=${BUILD:-$HOME/.cache/cordis-difftest-keysext}
eval "$(opam env 2>/dev/null)" || true
mkdir -p "$BUILD" "$HERE/../.out"
cp "$HERE"/keysextcalc.ml "$HERE"/keysextcalc.mli "$HERE"/replay.ml "$BUILD"/
( cd "$BUILD" && ocamlopt -w -a -c keysextcalc.mli keysextcalc.ml &&
  ocamlopt -w +a-4-9-26-27-32..42-44-45-48-70 keysextcalc.cmx replay.ml -o replay )
KEYSEXT_LIB=$LIB node "$HERE/run.mjs" "$LEN" "$SEEDS" > "$BUILD/trace.txt"
"$BUILD/replay" "$BUILD/trace.txt" > "$HERE/../.out/keysext-$LIB.txt"
RT_LIB=keysext KEYSEXT_LIB=$LIB node "$HERE/../rt/summarize.mjs" "$HERE/../.out/keysext-$LIB.txt" "$BUILD/trace.txt" "$LEN" > "$HERE/../.out/summary-keysext-$LIB.md"
rm -f "$BUILD/trace.txt"
cat "$HERE/../.out/summary-keysext-$LIB.md"
