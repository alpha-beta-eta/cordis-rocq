#!/bin/sh
# 4.2 节: ds-harness-remote 与 dsh-remote 争 dshRemote, 两种安装次序各重复几次 (默认 5), 每次都应是 dsh-remote 得到服务.
# 用法 (WSL, 本目录下, 先跑过 setup.sh paper): sh pair-repeat.sh [次数]    JOBS=同时跑几个 (默认 5)
HERE=$(cd "$(dirname "$0")" && pwd); cd "$HERE"
N=${1:-5}; mkdir -p /tmp/cordis-real-logs; rm -rf /tmp/cordis-real-pairrep-*
for i in $(seq "$N"); do
  echo "ab$i ds-harness-remote@0.6.7 dsh-remote@1.3.1"
  echo "ba$i dsh-remote@1.3.1 ds-harness-remote@0.6.7"
done | xargs -P "${JOBS:-5}" -L 1 sh -c 'n=$0; sh run.sh pairrep-$n scenarios/remote-pair.json "$@" > /tmp/cordis-real-logs/pairrep-$n.log 2>&1; echo "ran $n (exit $?)"'
PATH=$HOME/.cache/cordis-check/node-v24.22.3-linux-x64/bin:$PATH exec node -e '
const fs = require("fs"), names = [...Array(+process.argv[1])].flatMap((_, i) => [`ab${i + 1}`, `ba${i + 1}`])
let ok = 0
for (const n of names) {
  let who
  try { who = JSON.parse(fs.readFileSync(`/tmp/cordis-real-pairrep-${n}/out.json`, "utf8")).find(e => e.op === "services" && e.label === "落定后").owners.join() } catch (e) { who = `INCONCLUSIVE (${e.code ?? e.message})` }
  if (who === "dsh-remote") ok++
  console.log(`${n}: ${who}`)
}
console.log(`${ok}/${names.length} won by dsh-remote`)
process.exitCode = ok === names.length ? 0 : 1' "$N"
