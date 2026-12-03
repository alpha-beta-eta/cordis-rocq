#!/bin/sh
# Small languages inside their compositions (in WSL):  sh compose/run.sh [orchestration budget, default 3]
# compose/composecalc.ml is extracted by ExtractCompose.v. The report goes to .out/compose.md.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
BUDGET=${1:-3}
BUILD=${BUILD:-$HOME/.cache/cordis-difftest-compose}
eval "$(opam env 2>/dev/null)" || true
mkdir -p "$BUILD" "$HERE/../.out"
cp "$HERE"/composecalc.ml "$HERE"/composecalc.mli "$HERE"/check.ml "$BUILD"/
( cd "$BUILD" && ocamlopt -w -a composecalc.mli composecalc.ml check.ml -o check )
STATUS=0; "$BUILD/check" "$BUDGET" > "$HERE/../.out/compose${COMPOSE_MUTANT:+-$COMPOSE_MUTANT}.md" || STATUS=$?
cat "$HERE/../.out/compose${COMPOSE_MUTANT:+-$COMPOSE_MUTANT}.md"; exit $STATUS
