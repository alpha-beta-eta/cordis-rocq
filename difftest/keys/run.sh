#!/bin/sh
# rt.js 的键卫生模式与 keys/theories/Scoped.v 的 kstep 逐步对拍 (在 WSL 中运行): sh keys/run.sh [最大脚本长度, 默认 3] [种子, 默认 o,1,2,3]
# 1. 编译 replay (keys/keyscalc.ml 由 ExtractKeys.v 抽取, 见 README.md);
# 2. 在 rt.js 上跑 keys/gen.mjs 的用例, 轨迹交给 replay 重放;
# 3. 按分歧种类汇总 (../rt/summarize.mjs, RT_LIB=keys). 结果写到 .out/keys.txt 与 .out/summary-keys.md.
# KEYS_LIB=ext: 换用 gen-ext.mjs (键卫生 × 外部读取, keys/theories/KeysAsync.v), 结果写到 .out/keys-ext.txt 与 .out/summary-keys-ext.md.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
LEN=${1:-3}
SEEDS=${2:-o,1,2,3}
BUILD=${BUILD:-$HOME/.cache/cordis-difftest-keys}
eval "$(opam env 2>/dev/null)" || true
mkdir -p "$BUILD" "$HERE/../.out"
cp "$HERE"/keyscalc.ml "$HERE"/keyscalc.mli "$HERE"/replay.ml "$BUILD"/
( cd "$BUILD" && ocamlopt -w -a -c keyscalc.mli keyscalc.ml &&
  ocamlopt -w +a-4-9-26-27-32..42-44-45-48-70 keyscalc.cmx replay.ml -o replay )
node "$HERE/run.mjs" "$LEN" "$SEEDS" > "$BUILD/trace.txt"
OUT=keys${KEYS_LIB:+-$KEYS_LIB}
"$BUILD/replay" "$BUILD/trace.txt" > "$HERE/../.out/$OUT.txt"
RT_LIB=$OUT node "$HERE/../rt/summarize.mjs" "$HERE/../.out/$OUT.txt" "$BUILD/trace.txt" "$LEN" > "$HERE/../.out/summary-$OUT.md"
rm -f "$BUILD/trace.txt"
cat "$HERE/../.out/summary-$OUT.md"
