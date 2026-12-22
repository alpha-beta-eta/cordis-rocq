#!/bin/sh
# SES 试验 (docs/research/isolation.md 课题 2, edsl/EDSL.md 10.24).
# 在 WSL 中运行: SES_DIR=<装了 ses 的目录> sh test/ses/trial.sh
# 对 check.sh 里的每条运行时测试跑三遍: 原样, lockdown 之后 (第 1 步, 只记兼容性, 不改代码),
# 再加上闭包载荷在 Compartment 里加载 (EDSL_SES=1, 第 2 步). 最后跑反例 test/ses/compartment.js (第 4 步).
cd "$(dirname "$0")/../.."
PRE="$PWD/test/ses/lockdown.cjs"
export EDSL_GATE=1
run() { # $1: 目录 (. 是 edsl, .. 是仓库根), 其余: node 参数
  d=$1; shift
  ( cd "$d" && timeout 300 node "$@" >/tmp/ses-base.out 2>&1 ); b=$?
  ( cd "$d" && timeout 300 node -r "$PRE" "$@" >/tmp/ses-lock.out 2>&1 ); l=$?
  ( cd "$d" && EDSL_SES=1 timeout 300 node -r "$PRE" "$@" >/tmp/ses-comp.out 2>&1 ); c=$?
  why=""
  [ $l -ne 0 ] && why="lockdown: $(grep -m1 -E "Error|Cannot|not defined" /tmp/ses-lock.out | cut -c1-140)"
  [ $c -ne 0 ] && why="$why compartment: $(grep -m1 -E "Error|Cannot|not defined" /tmp/ses-comp.out | cut -c1-140)"
  printf '%s\t%s\t%s\t%s\t%s\n' "$b" "$l" "$c" "$*" "$why"
}
printf 'base\tlockdown\tcompartment\ttest\tfirst error\n'
run . test/gate.js
run .. --no-warnings --import ./checker/register.mjs edsl/test/gate.mjs edsl/out/racket/examples.js
for t in run keys contrib ext prim proc calls net watch worker; do run . test/$t.js out/racket/examples.js; done
run . test/scope.js
run . test/each.js
run . test/config.js
run . test/layers.js out/racket/layers.js
for t in cordis keys contrib ext prim proc calls net watch worker; do
  run .. --no-warnings --import ./checker/register.mjs edsl/test/$t.mjs edsl/out/racket/examples.js
done
run .. --no-warnings --import ./checker/register.mjs edsl/test/scope.mjs
run .. --no-warnings --import ./checker/register.mjs edsl/test/layers.mjs edsl/out/racket/layers.js
for t in whale wmcp pet; do
  if [ -d "${PLUGINS_ROOT:-/mnt/d/dsh-plugins}" ]; then run .. --no-warnings --import ./checker/register.mjs edsl/test/$t.mjs; fi
done
EDSL_SES=1 node -r "$PRE" test/ses/compartment.js || { echo "test/ses/compartment.js failed"; exit 1; }
# npm 包经策略 (第 5 步); dsh-remote 的 node_modules 不在时跳过
EDSL_SES=1 EDSL_SES_POLICY=test/ses/npm/policy.json node -r "$PRE" test/ses/npm.js || { echo "test/ses/npm.js failed"; exit 1; }
