#!/bin/sh
# 在一个完整宿主上跑论文附录 A 的 22 个缺陷 (checker/real/defects.sh, 同一套判定) 与 7 个补充场景.
# 用法: DSH_HOST=<~/.cache/cordis-check 下的宿主> [DSH_BIN=<veriDSH 的 vdsh.js>] sh host.sh <输出目录>
# CHECKER=<checker 目录> (默认本仓库的). JOBS=同时起几个宿主 (默认 6). 要 root: 用私有的 /tmp, 几份可以同时跑.
set -eu
: "${DSH_HOST:?}"
HERE=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; OUT=$(cd "$1" && pwd)
[ ! -e "$OUT/runs" ] || { echo "$OUT already used" >&2; exit 1; }
if [ -z "${HOST_INNER:-}" ]; then
  mkdir -p "$OUT/tmp.d"; export HOST_INNER=1
  exec unshare -m sh -c 'mount --bind "$1/tmp.d" /tmp; exec sh "$2" "$1"' sh "$OUT" "$HERE/host.sh"
fi
REAL=$(cd "${CHECKER:-$HERE/../../../checker}/real" && pwd); cd "$REAL"
export ALLOW_RISK=1 HERE JOBS="${JOBS:-6}" HOST_NODE_ARGS="--import $HERE/count.mjs ${EXTRA_IMPORT:+--import $EXTRA_IMPORT}"
sh defects.sh > "$OUT/defects.txt" 2>&1 || true
xargs -P "$JOBS" -L 1 sh -c 'n=$0; s=$1; shift; case $s in late) s=$HERE/scenarios/free-search-reuse-late.json ;; *) s=scenarios/$s.json ;; esac
  sh run.sh extra-$n "$s" "$@" > /tmp/cordis-real-logs/extra-$n.log 2>&1; echo "ran $n (exit $?)"' <<L > "$OUT/extra.txt"
p2-whale p2-whale dsh-whale-widget@0.4.2
p2-dshmarket p2-dshmarket dshmarket@1.80.0
p2-workbuddy p2-connect-workbuddy dsh-connect-workbuddy@5.31.0
p2-dsh-remote p2-dsh-remote dsh-remote@1.3.1
p2-qqbot p2-qqbot @tencent-connect/dsh-qqbot@0.5.5
webserver-restarts webserver-restarts dsh-token-diet@0.1.0 dshmarket@1.80.0
free-search-late late dsh-free-search@0.9.82
L
# 留下记录, 丢掉装好的宿主
mkdir "$OUT/runs"
for d in /tmp/cordis-real-defect-* /tmp/cordis-real-extra-*; do
  n=${d#/tmp/cordis-real-}; mkdir "$OUT/runs/$n"; cp "$d/out.json" "$d/host.log" "$OUT/runs/$n/" 2>/dev/null || true
done
cp -r /tmp/cordis-real-logs "$OUT/logs"; cp /tmp/vhcount.log "$OUT/count" 2>/dev/null || true
rm -rf /tmp/cordis-real-*
tail -1 "$OUT/defects.txt"
