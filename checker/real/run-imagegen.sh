#!/bin/sh
# dsh-image-gen 0.11.4 与它宿主半侧的 EDSL 改写 (edsl/dsh/imagegen), 同一个场景 (只差条目 id, node make-imagegen.mjs 生成),
# 在真实宿主上对照 (在 WSL 中, 本目录下). 改写要原插件装着 (业务逻辑与浏览器半侧是它的发布包), 它的条目由改写的补丁停用.
# 订阅登录那一步在宿主进程里起原插件的 OAuth 回调服务器 (1455 端口, 网络只有回环), 从进程的 TCPServerWrap 句柄数看它在不在.
set -e
cd "$(dirname "$0")"
E=$(cd ../../edsl/dsh && pwd)
sh run.sh image-gen scenarios/image-gen.json dsh-image-gen@0.11.4
sh run.sh edsl-image-gen scenarios/edsl-image-gen.json dsh-image-gen@0.11.4 "link:$E/imagegen"
