#!/bin/sh
# A, A' 与 C 类见证在一个宿主上各跑一遍 (docs/research/vharness.md 第 4.4 节), 用 checker/real 的 run.sh 与驱动.
# 用法: sh run-ac.sh <后缀>; 宿主由 DSH_HOST / DSH_BIN 选, 0.3 宿主还要 ALLOW_RISK=1. 结果在 /tmp/cordis-real-<场景>-<后缀>.
#   基线: DSH_HOST=dsh-host-03 ALLOW_RISK=1 sh run-ac.sh 03
#   veriDSH: DSH_BIN=$HOME/veridsh-host/apps/cli/lib/vdsh.js DSH_HOST=dsh-host-03 ALLOW_RISK=1 sh run-ac.sh veri
SUF=$1
HERE=$(cd "$(dirname "$0")" && pwd); cd "$HERE/../../../checker/real"
run() { n=$1; shift; echo "######## $n-$SUF"; sh run.sh "$n-$SUF" "$@" > "/tmp/ac-$n-$SUF.txt" 2>&1; echo "exit=$?" >> "/tmp/ac-$n-$SUF.txt"; tail -1 "/tmp/ac-$n-$SUF.txt"; }
# A: 中途抛错以后装不回去
run whale scenarios/whale.json dsh-whale-widget@0.4.2
run dshmarket scenarios/dshmarket.json dshmarket@1.80.0
run free-search-reuse scenarios/free-search-reuse.json dsh-free-search@0.9.82
run connect-workbuddy scenarios/connect-workbuddy.json dsh-connect-workbuddy@5.31.0
run dsh-remote scenarios/dsh-remote.json dsh-remote@1.3.1
run p2-whale scenarios/p2-whale.json dsh-whale-widget@0.4.2
run p2-dshmarket scenarios/p2-dshmarket.json dshmarket@1.80.0
run p2-connect-workbuddy scenarios/p2-connect-workbuddy.json dsh-connect-workbuddy@5.31.0
run p2-dsh-remote scenarios/p2-dsh-remote.json dsh-remote@1.3.1
run p2-qqbot scenarios/p2-qqbot.json @tencent-connect/dsh-qqbot@0.5.5
# A': 正常卸载就残留
run wmcp scenarios/windows-mcp.json dsh-windows-mcp@0.2.11
run mobile-unload scenarios/mobile-unload.json dsh-mobile-plugin@0.5.97
# C: 服务晚到或重启以后功能静默消失
run remote-late-skills scenarios/remote-late-skills.json dsh-remote@1.3.1
run token-diet-late-webserver scenarios/token-diet-late-webserver.json dsh-token-diet@0.1.0
run webserver-restarts scenarios/webserver-restarts.json dsh-token-diet@0.1.0 dshmarket@1.80.0
run harness-ws scenarios/remote-harness-webserver.json ds-harness-remote@0.6.7
run mobile-restart scenarios/mobile-restart.json dsh-mobile-plugin@0.5.97
run restart-providers scenarios/restart-providers.json dshmarket@1.80.0 dsh-image-gen@0.11.4 dsh-free-search@0.9.82
# free-search 在 veriDSH 上启动后约 2 秒有一次延迟的整体换装, 在它之前停用会丢; 等 5 秒再做同一个见证
run free-search-reuse-late "$HERE/scenarios/free-search-reuse-late.json" dsh-free-search@0.9.82
