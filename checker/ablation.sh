#!/bin/sh
# 基线与消融: 同一批插件 (基准时的版本), 同一份 dsh 源码, 同样的快照与判据, 只改用哪些模板.
# 用法 (WSL): sh ablation.sh <输出目录> [配置...]
#   需要环境变量 PLUGINS_ROOT (每个插件目录下只有基准版本) 与 DSH_ROOT (dsh 在基准提交的源码).
# 每个配置先跑 check --all, 含 pair 模板的配置再跑 pair ds-harness-remote dsh-remote; 最后由 ablation-solo.sh
# 把受负载影响的插件 (fiber 停在 LOADING 或有不稳定候选) 单独再跑一次. 汇总: node ablation-report.mjs <输出目录>.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
OUT=$(realpath -m "$1"); shift
[ -n "$PLUGINS_ROOT" ] && [ -n "$DSH_ROOT" ] || { echo "need PLUGINS_ROOT and DSH_ROOT"; exit 2; }
CONFIGS=${*:-"plain full no-fault no-restart no-late no-fault-restart"}
export CHECK_JOBS=${CHECK_JOBS:-16}
for c in $CONFIGS; do
  case $c in
    plain)            t=plain;                      pair=0 ;;
    plain-fault)      t=plain,fault;                pair=0 ;;   # 常规测试加故障注入, 不在默认的六个配置里
    full)             t=plain,fault,late,restart;   pair=1 ;;
    no-fault)         t=plain,late,restart;         pair=1 ;;
    no-restart)       t=plain,fault,late;           pair=1 ;;
    no-late)          t=plain,fault,restart;        pair=1 ;;
    no-fault-restart) t=plain,late;                 pair=1 ;;
    *) echo "unknown config $c"; exit 2 ;;
  esac
  rm -rf "$OUT/$c"; mkdir -p "$OUT/$c"
  echo "== $c ($t, pair=$pair)"
  CHECK_TEMPLATES=$t CHECK_OUT="$OUT/$c/all" sh "$HERE/check.sh" check --all > "$OUT/$c/all.log" 2>&1 || true
  [ $pair = 1 ] && { CHECK_TEMPLATES=$t CHECK_OUT="$OUT/$c/pair" sh "$HERE/check.sh" pair ds-harness-remote dsh-remote > "$OUT/$c/pair.log" 2>&1 || true; }
  tail -1 "$OUT/$c/all.log"
done
sh "$HERE/ablation-solo.sh" "$OUT" $CONFIGS
