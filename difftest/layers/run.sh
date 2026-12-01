#!/bin/sh
# 分层的对拍 (在 WSL 中运行): sh layers/run.sh [运行次数, 默认 2000] [种子, 默认 1]
# rt.js 的所有者 (edsl/runtime/layers.js) 在随机调度下的每一步, 对 ExtractLayer.v 抽取的 eff_val、lparties、eff_wrap
# (layers/layercalc.ml); 另报告同一调度下覆盖式写法的错误终态个数.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
BUILD=${BUILD:-$HOME/.cache/cordis-difftest-layers}
eval "$(opam env 2>/dev/null)" || true
mkdir -p "$BUILD"
cp "$HERE"/layercalc.ml "$HERE"/layercalc.mli "$HERE"/replay.ml "$BUILD"/
( cd "$BUILD" && ocamlopt -w -a -c layercalc.mli layercalc.ml &&
  ocamlopt -w +a-4-9-26-27-32..42-44-45-48-70 layercalc.cmx replay.ml -o replay )
node "$HERE/run.mjs" "${1:-2000}" "${2:-1}" > "$BUILD/answers.txt" 2> "$BUILD/overwrite.txt" || { grep -m1 -E "^[A-Za-z]*Error" "$BUILD/overwrite.txt"; exit 1; }
"$BUILD/replay" "$BUILD/answers.txt"
cat "$BUILD/overwrite.txt"
rm -f "$BUILD/answers.txt" "$BUILD/overwrite.txt"
