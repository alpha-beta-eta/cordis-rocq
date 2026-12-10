#!/bin/sh
# ablation.sh 之后的补跑: 对每个配置, 把并行运行里受负载影响的插件单独再跑一次, 规则对所有配置相同:
#   装上后有 fiber 停在 LOADING (报告里有"停在 LOADING"的注意), 或有不稳定的候选.
# 结果写到 <输出目录>/<配置>/solo-<插件>/, ablation-report.mjs 用它们替换并行运行里这些插件的结果.
# 用法 (WSL): sh ablation-solo.sh <输出目录> [配置...]; 环境变量同 ablation.sh.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
OUT=$(realpath -m "$1"); shift
[ -n "$PLUGINS_ROOT" ] && [ -n "$DSH_ROOT" ] || { echo "need PLUGINS_ROOT and DSH_ROOT"; exit 2; }
CONFIGS=${*:-"plain full no-fault no-restart no-late no-fault-restart"}
export CHECK_JOBS=${CHECK_JOBS:-16}
for c in $CONFIGS; do
  t=$(node -e "console.log(require('$OUT/$c/all/summary-check.json').templates.join(','))")
  list=$(node -e "
    const fs = require('fs'), path = require('path')
    const dir = '$OUT/$c/all/reports'
    const names = fs.readdirSync('$PLUGINS_ROOT').sort()
    const s = require('$OUT/$c/all/summary-check.json')
    // 已单独跑过的 (ablation.sh 早先的版本固定单独重跑 dsh-mobile-plugin) 不再跑.
    const done = fs.existsSync('$OUT/$c/mobile/summary-check.json') ? require('$OUT/$c/mobile/summary-check.json').args : []
    const pick = names.filter(n => !done.includes(n)).filter(n => {
      const slug = n.replace(/[^A-Za-z0-9_.-]+/g, '_')
      const f = path.join(dir, slug + '.md')
      const loading = fs.existsSync(f) && fs.readFileSync(f, 'utf8').includes('停在 LOADING')
      return loading || s.unstable.some(w => w.startsWith(slug + '-'))
    })
    console.log(pick.join(' '))")
  echo "== $c ($t): $list"
  for p in $list; do
    rm -rf "$OUT/$c/solo-$p"
    CHECK_TEMPLATES=$t CHECK_OUT="$OUT/$c/solo-$p" sh "$HERE/check.sh" check "$p" > "$OUT/$c/solo-$p.log" 2>&1 || true
    tail -1 "$OUT/$c/solo-$p.log"
  done
done
