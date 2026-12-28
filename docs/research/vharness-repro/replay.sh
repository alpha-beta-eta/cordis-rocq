#!/bin/sh
# 在固定环境里把 checker/witnesses 的 50 个见证在几份 Cordis 上各重放一遍 (同时跑):
#   default  checker 自己的 (论文用的 dsh fcc0ad46, Cordis 4.1.0)
#   veridsh  veriDSH 的 (带内核);  base  veriDSH 分叉点的 (不带内核)
#   veridsh-root, base-root  同上, 只补回新 Cordis 去掉的 ctx.root 别名 (见 prepare.sh)
# 用法: PLUGINS_ROOT=<插件> DSH_ROOT=<dsh 源码> sh replay.sh <prepare.sh 的工作目录> <输出目录>
# CHECKER=<checker 目录> (默认本仓库的; 它的 .vendor 必须是 fcc0ad46). 要 root (每份一个私有的 /tmp).
set -eu
W=$(cd "$1" && pwd); mkdir -p "$2"; OUT=$(cd "$2" && pwd)
HERE=$(cd "$(dirname "$0")" && pwd); CHECKER=${CHECKER:-$HERE/../../../checker}
: "${PLUGINS_ROOT:?}" "${DSH_ROOT:?}"
export PATH=$HOME/.cache/cordis-check/node-v24.22.3-linux-x64/bin:$PATH CHECK_JOBS=${CHECK_JOBS:-5}
[ "$(node --version)" = v24.22.3 ] || { echo "need Node 24.22.3" >&2; exit 1; }
grep -q fcc0ad462172522aaf5c93a7b2e01f6b9f0b0159 "$DSH_ROOT/SOURCE" || { echo "$DSH_ROOT is not dsh fcc0ad46" >&2; exit 1; }
diff -rq "$CHECKER/.vendor/cordis" "$DSH_ROOT/vendor/cordis/src" || { echo "checker/.vendor is not the Cordis of $DSH_ROOT" >&2; exit 1; }
cd "$CHECKER"
CFGS="default veridsh base veridsh-root base-root"
one() {
  cfg=$1; case $cfg in default) entry= ;; *) entry=$W/$cfg/vendor/cordis/src/index.ts ;; esac
  mkdir -p "$OUT/tmp-$cfg"
  unshare -m sh -c 'mount --bind "$1" /tmp; [ -z "$2" ] || export CORDIS_ENTRY="$2"
    NODE_OPTIONS="--import $3/count.mjs" sh check.sh replay witnesses/*.json > "$4.txt" 2>&1; echo "exit=$?" >> "$4.txt"
    cp /tmp/vhcount.log "$4.count"' sh "$OUT/tmp-$cfg" "$entry" "$HERE" "$OUT/$cfg"
}
for cfg in $CFGS; do one $cfg & done; wait
for cfg in $CFGS; do
  echo "$cfg: $(grep -c '^✗ 复现' "$OUT/$cfg.txt" || true)/$(ls witnesses/*.json | wc -l) reproduced, $(tail -1 "$OUT/$cfg.txt"); processes $(wc -l < "$OUT/$cfg.count"), with kernel $(grep -vc 'inst=0' "$OUT/$cfg.count" || true)"
  grep '^[^ ]* [^ ]*  witnesses/' "$OUT/$cfg.txt" | grep -v '^✗ 复现' || true
done
