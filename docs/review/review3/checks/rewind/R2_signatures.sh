#!/bin/sh
# Compare the types of control_confluence / state_confluence before (09e32da~6)
# and after the refactoring that added the _st forms. Run from the repo root.
# Prints SAME when the printed types agree up to the module prefix.
# Compiling the old StateConf.v against the new Cordis.Confluence also shows
# that the old call of control_confluence still type-checks.
set -e
T=$(mktemp -d)
mkdir -p "$T/Old"
git show 09e32da~6:theories/Confluence.v > "$T/Old/Confluence.v"
git show 09e32da~6:theories/StateConf.v  > "$T/Old/StateConf.v"
R=$(pwd)
( cd "$T" && coqc -Q "$R/theories" Cordis -R . Old Old/Confluence.v && coqc -Q "$R/theories" Cordis -R . Old Old/StateConf.v )
for M in Cordis Old; do
  printf 'From %s Require Confluence StateConf.\nSet Printing Width 2000.\nCheck @%s.Confluence.control_confluence.\nCheck @%s.StateConf.state_confluence.\n' $M $M $M > "$T/c_$M.v"
  ( cd "$T" && coqc -Q "$R/theories" Cordis -R . Old c_$M.v ) \
    | sed "s/Cordis\.Confluence\.//g; s/Cordis\.StateConf\.//g; s/Old\.Confluence\.//g; s/Old\.StateConf\.//g; s/Confluence\.//g; s/StateConf\.//g; s/@//g" > "$T/n_$M.txt"
done
diff "$T/n_Cordis.txt" "$T/n_Old.txt" && echo SAME
rm -rf "$T"
