#!/bin/sh
# 附录 D: 22 个缺陷的场景换成 2026-12-29 的最新版插件和更新的宿主重跑, 与 latest-expected.json 比较.
# 用法 (WSL, 本目录下, 先跑过 setup.sh latest): sh latest.sh [run|check] [组合...]    JOBS=同时跑几个 (默认 6)
#   组合: latest-022 paper-030 latest-030 paper-040 latest-040 (插件版本-宿主版本), 默认全部
# "没复现"不等于修好: 逐条的解释在 ../REPRODUCE.md 第 9 步.
HERE=$(cd "$(dirname "$0")" && pwd); cd "$HERE"
MODE=${1:-run}; [ $# -gt 0 ] && shift
export PATH=$HOME/.cache/cordis-check/node-v24.22.3-linux-x64/bin:$PATH
set -- ${*:-latest-022 paper-030 latest-030 paper-040 latest-040}
for c in "$@"; do
  case $c in *-022) h=dsh-host ;; *-030) h=dsh-host-035 ;; *-040) h=dsh-host-040 ;; *) echo "unknown combination $c"; exit 2 ;; esac
  echo "== $c"
  VERSIONS=${c%-*} DSH_HOST=$h DEFECTS_JSON=/tmp/cordis-real-latest-$c.json sh defects.sh "$MODE"
done
exec node -e '
const fs = require("fs"), want = JSON.parse(fs.readFileSync("latest-expected.json", "utf8"))
let bad = 0
for (const c of process.argv.slice(1)) {
  const { results, slots } = JSON.parse(fs.readFileSync(`/tmp/cordis-real-latest-${c}.json`, "utf8"))
  const yes = Object.keys(results).filter(k => results[k] === "reproduced").sort()
  const diff = [...yes.filter(k => !want[c].includes(k)).map(k => "+" + k), ...want[c].filter(k => !yes.includes(k)).map(k => "-" + k)]
  if (diff.length) bad++
  console.log(`${c}: ${yes.length}/22 reproduced${diff.length ? `, DIFFERS from the record: ${diff.join(" ")}` : ", same as the record"}`)
  if (c === "latest-022") for (const [p, s] of Object.entries(slots)) console.log(`  ${p} still leaves on globalThis: ${(s ?? ["(no output)"]).join(", ") || "(none)"}`)
}
process.exitCode = bad ? 1 : 0' "$@"
