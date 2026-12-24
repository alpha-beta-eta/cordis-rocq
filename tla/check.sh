#!/bin/sh
# TLC 检查 (docs/research/verification.md T4; tla/README.md). 在 WSL 中运行:
#   JAVA=<java> TLA2TOOLS=<tla2tools.jar> sh check.sh
# 期望: MCCalc 与 ImplRecheck 通过; ImplNoRecheck 违反 IViewBound, 也不精化演算; ImplAnyOrder 违反 IRecovery.
cd "$(dirname "$0")"
JAVA=${JAVA:-java}; JAR=${TLA2TOOLS:-$HOME/tla/tla2tools.jar}
tlc() { "$JAVA" -XX:+UseParallelGC -cp "$JAR" tlc2.TLC -workers auto -deadlock -cleanup -noGenerateSpecTE -config "$2" "$1" 2>&1; }
status=0
expect() { # 模块 配置 期望 (pass 或要违反的性质名)
  out=$(tlc "$1" "$2"); echo "$out" > "/tmp/tlc-$2.out"
  states=$(echo "$out" | grep -E "distinct states found" | tail -1)
  if echo "$out" | grep -q "Model checking completed. No error has been found"; then got=pass
  else got=$(echo "$out" | grep -oE "(Invariant|Temporal property|Action property) [A-Za-z!]+ is violated|property [A-Za-z!]+ is violated|Error: [^.]*" | head -1); fi
  echo "$2: expected $3; got $got; $states"
  case "$3" in pass) [ "$got" = pass ] || status=1 ;; *) echo "$got" | grep -q "$3" || status=1 ;; esac
}
expect MCCalc MCCalc.cfg pass
expect MCRewind Rewind.cfg pass
expect MCRewind RewindVacuity.cfg NeverKeeps
expect MCImpl ImplRecheck.cfg pass
expect MCImpl ImplNoRecheck.cfg IViewBound
expect MCImpl ImplNoRecheckRefines.cfg "Action property"
expect MCImpl ImplAnyOrder.cfg IRecovery
exit $status
