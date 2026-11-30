#!/bin/sh
# 贡献键推导的对拍 (在 WSL 中运行): sh contrib/run.sh [用例数, 默认 20000] [种子, 默认 1]
# rt.js 的 resolveContrib、chainContrib 对 ExtractContrib.v 抽取的 resolve、parties、chain (contrib/contribcalc.ml).
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
BUILD=${BUILD:-$HOME/.cache/cordis-difftest-contrib}
eval "$(opam env 2>/dev/null)" || true
mkdir -p "$BUILD"
cp "$HERE"/contribcalc.ml "$HERE"/contribcalc.mli "$HERE"/replay.ml "$BUILD"/
( cd "$BUILD" && ocamlopt -w -a -c contribcalc.mli contribcalc.ml &&
  ocamlopt -w +a-4-9-26-27-32..42-44-45-48-70 contribcalc.cmx replay.ml -o replay )
node "$HERE/run.mjs" "${1:-20000}" "${2:-1}" > "$BUILD/answers.txt"
"$BUILD/replay" "$BUILD/answers.txt"
rm -f "$BUILD/answers.txt"
