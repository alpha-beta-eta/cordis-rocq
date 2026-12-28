#!/bin/sh
# 按 benchmark.json 重建 checker-report 的 26 个插件基准的输入 (WSL), 版本全部钉死:
#   <dir>/plugins/<插件>/<版本>/{pkg.tgz,package}   npm pack 下载, 按 dist.integrity 校验, 对不上就失败
#   <dir>/dsh/{vendor,packages}                    dsh 在 benchmark.json 的提交上的源码 (git archive, 不碰工作区)
#   <dir>/dsh-host                                 真实宿主 dsh 0.2.2-rc.5, 按 real/locks 的 lockfile 用 npm ci 装
# 用法: sh benchmark-setup.sh <dir> [dsh 仓库, 默认 /mnt/d/deepseek-harness]
# 之后: PLUGINS_ROOT=<dir>/plugins DSH_ROOT=<dir>/dsh, 先 sh setup.sh <dir>/dsh 把 .vendor 换成那份源码, 再 sh ablation.sh 等
# (见 README.md "基线与消融"); 真实宿主上确认用 DSH_HOST 指向 <dir>/dsh-host (real/README.md)。
# .vendor 换过以后, edsl 与 difftest 用的就是 fcc0ad46 的 Cordis (4.1.0), 不被 edsl/runtime/cordis-versions.js 认得;
# 做完基准要回到现在的基准时, 重跑 sh setup.sh (默认取 dsh 仓库的工作区, 现在是 9e7a095)。
set -e
OUT=${1:?usage: sh benchmark-setup.sh <dir> [dsh repo]}
DSH=${2:-/mnt/d/deepseek-harness}
HERE=$(cd "$(dirname "$0")" && pwd)
M="$HERE/benchmark.json"
mkdir -p "$OUT/plugins" "$OUT/dsh" "$OUT/dsh-host"
OUT=$(cd "$OUT" && pwd)

commit=$(node -p "require('$M').dsh.commit")
paths=$(node -p "require('$M').dsh.paths.join(' ')")
if [ ! -d "$OUT/dsh/vendor" ]; then
  git -C "$DSH" archive "$commit" $paths | tar -x -C "$OUT/dsh"
fi
git -C "$DSH" log -1 --format='deepseek-harness %H %cd' "$commit" > "$OUT/dsh/SOURCE"   # setup.sh 读它
echo "dsh: $commit ($paths)"

node -e '
const m = require(process.argv[1])
for (const p of m.plugins) console.log([p.name, p.version, p.dir, p.integrity].join(" "))
' "$M" | while read -r name version dir integrity; do
  d="$OUT/plugins/$dir/$version"
  if [ ! -f "$d/pkg.tgz" ]; then
    mkdir -p "$d"
    ( cd "$d" && f=$(npm pack --silent "$name@$version") && mv "$f" pkg.tgz )
  fi
  got="sha512-$(openssl dgst -sha512 -binary "$d/pkg.tgz" | base64 -w0)"
  [ "$got" = "$integrity" ] || { echo "$name@$version: integrity $got, benchmark.json has $integrity"; exit 1; }
  [ -d "$d/package" ] || tar -xzf "$d/pkg.tgz" -C "$d"
  echo "plugin: $name@$version ok"
done

if [ ! -x "$OUT/dsh-host/node_modules/.bin/dsh" ]; then
  lock=$(node -p "require('$M').host.lockfile")
  # package.json 照 lockfile 的根条目写 (npm ci 要求两者一致); 装出的版本由 lockfile 定
  node -e 'const l = require(process.argv[1]); process.stdout.write(JSON.stringify({ private: true, dependencies: l.packages[""].dependencies }) + "\n")' "$HERE/$lock" > "$OUT/dsh-host/package.json"
  cp "$HERE/$lock" "$OUT/dsh-host/package-lock.json"
  ( cd "$OUT/dsh-host" && npm ci --ignore-scripts --no-audit --no-fund )
fi
echo "host: $(node -p "require('$OUT/dsh-host/node_modules/@deepseek-ai/dsh/package.json').version"), cordis $(node -p "require('$OUT/dsh-host/node_modules/@deepseek-ai/cordis/package.json').version")"
