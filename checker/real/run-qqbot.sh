#!/bin/sh
# @tencent-connect/dsh-qqbot 0.5.5 与它宿主半侧的 EDSL 改写 (edsl/dsh/qqbot), 同一个场景 (只差条目 id, node make-qqbot.mjs 生成),
# 在真实宿主上对照 (在 WSL 中, 本目录下). 改写要原插件装着 (业务逻辑与浏览器半侧是它的发布包), 它的条目由改写的补丁停用.
# 宿主的网络只有回环: QQ 一侧是 qqgate/ 在 18765 端口起的假网关 (CHECK_QQ_GATEWAY, 排在 QQ 插件前面装), 两个插件的
# QQ Bot SDK 经 QQBOT_BASE_URL 连它; 凭据经环境变量给 (两边的条目都写 __FROM_ENV__).
set -e
cd "$(dirname "$0")"
E=$(cd ../../edsl/dsh && pwd)
G=$(pwd)/qqgate
export CHECK_QQ_GATEWAY=18765 QQBOT_APPID=A1 QQBOT_SECRET=S1
export QQBOT_BASE_URL=http://127.0.0.1:18765 QQBOT_TOKEN_BASE_URL=http://127.0.0.1:18765
sh run.sh qq-questions scenarios/qq-questions.json "link:$G" @tencent-connect/dsh-qqbot@0.5.5
sh run.sh edsl-qq-questions scenarios/edsl-qq-questions.json "link:$G" @tencent-connect/dsh-qqbot@0.5.5 "link:$E/qqbot"
