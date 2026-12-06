#!/bin/sh
# 提交 issue 前在最新发布版上重新复现 (在 WSL 中, 本目录下). 场景由 node make-recheck-misc.mjs 生成, 说明见那个文件开头.
# 用法: sh run-recheck-misc.sh [名字...]   不给名字就全跑: vision wallpaper market
# 都在基线宿主 0.2.2-rc.5 (npm latest) 上; 运行目录 /tmp/cordis-real-rl-misc-*.
set -e
cd "$(dirname "$0")"
TOOLS=$HOME/.cache/cordis-check
export PATH=$TOOLS/node-v24.22.3-linux-x64/bin:$PATH
node make-recheck-misc.mjs
# 驱动最后一次 disable 之后, .dsh-market/log.ndjson 新写的行 (持久日志未还原时, 停用后的事件仍落盘)
market_log() {
  R=/tmp/cordis-real-$1
  node -e '
    const fs = require("fs"), cp = require("child_process")
    const out = JSON.parse(fs.readFileSync(process.argv[1] + "/out.json", "utf8"))
    const off = out.filter(e => e.op === "disable" && e.id === "dsh-market").map(e => e.t).pop()
    const files = cp.execSync(`find ${process.argv[1]}/dsh -name log.ndjson -path "*.dsh-market*"`).toString().trim().split("\n").filter(Boolean)
    console.log("== last disable of dsh-market at", new Date(off).toISOString())
    for (const f of files) {
      const lines = fs.readFileSync(f, "utf8").split("\n").filter(Boolean)
      const after = lines.filter(l => { try { return Date.parse(JSON.parse(l).at) > off } catch { return false } })
      console.log(`== ${f}: ${lines.length} lines, ${after.length} written after that disable`)
      for (const l of after) console.log("  " + l.slice(0, 260))
    }' "$R"
}
for n in ${*:-vision wallpaper market}; do
  case $n in
    vision) node make-newround.mjs && sh run.sh rl-misc-vision scenarios/nr-vision.json dsh-vision-router@3.5.0 @anionex/dsh-vision-toolkit@0.1.54 ;;
    wallpaper)
      sh run.sh rl-misc-wallpaper scenarios/rl-misc-wallpaper.json dsh-plugin-wallpaper-engine@1.5.2
      echo "== host log: stale-route / diag lines"; grep -n 'skip stale route\|rl-probe' /tmp/cordis-real-rl-misc-wallpaper/host.log | cut -c1-240 || true
      # 插件的诊断落盘在 HOME/.dsh-wallpaper-engine/diag/http.jsonl: 被占位者收走的那几次不在里面
      echo "== probes persisted by the plugin"; grep -rl 'rl-probe' /tmp/cordis-real-rl-misc-wallpaper/home 2>/dev/null | while read f; do echo "$f"; grep -o 'rl-probe[a-z-]*' "$f" | sort | uniq -c; done ;;
    market)
      sh run.sh rl-misc-market scenarios/rl-misc-market.json dshmarket@1.86.1; market_log rl-misc-market
      sh run.sh rl-misc-market-ctl scenarios/rl-misc-market-ctl.json dshmarket@1.86.1; market_log rl-misc-market-ctl ;;
  esac
done
