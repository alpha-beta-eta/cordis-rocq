#!/bin/sh
# 在 WSL 中运行: sh check.sh
# 两版 EDSL 分别生成代码, 比较输出逐字相同, 跑反例, 再在 runtime/rt.js 上跑生命周期测试.
set -e
# 管道里任一段失败都算失败: 不然 "node 测试 | tail -1" 的退出码是 tail 的, 测试失败了也往下走
set -o pipefail
cd "$(dirname "$0")"
export DUNE_BUILD_DIR=${DUNE_BUILD_DIR:-/tmp/edsl-ocaml-build}   # /mnt 上 dune 无法建 socket

echo "### Racket"
( cd racket && raco make examples.rkt dsh.rkt layers.rkt guards.rkt gen.rkt && racket gen.rkt examples.rkt >/dev/null && racket gen.rkt dsh.rkt >/dev/null && racket gen.rkt dsh.rkt win32 >/dev/null && racket gen.rkt layers.rkt >/dev/null && racket gen.rkt guards.rkt >/dev/null && raco make rewind.rkt && racket gen.rkt rewind.rkt >/dev/null && raco make catch.rkt && racket gen.rkt catch.rkt >/dev/null )
for f in key escape react port-read port-provide port-shape port-literal scope-outside entry-outside mount-outside scope-unknown scope-shape export-port dup-dep contrib-tag contrib-prio prim-unknown prim-arity prim-delay prim-process prim-args prim-calls prim-listen prim-connect prim-connect-timeout prim-watch prim-watch-recursive prim-worker prim-limits prim-crash prim-reconnect prim-tcp prim-dom-attr prim-dom-target prim-dom-watch layer-value layer-wrap layer-shape layer-optional layer-read layer-combine layer-combine-shape layer-sig layer-sig-value layer-obj-prio layer-obj-member layer-obj-shape layer-outside platform-name tmpl-recursive tmpl-later tmpl-loop tmpl-case tmpl-racket tmpl-arity tmpl-key tmpl-free tmpl-arg tmpl-plugin-body tmpl-stmt-top tmpl-plugin-later tmpl-name tmpl-dup-name tmpl-ellipsis tmpl-append data-undeclared data-write-startup data-field data-default data-type config-undeclared config-default config-type config-key freer-undeclared old-read part-port part-reaction part-loop part-dup part-header part-key late-branch late-field late-provide late-key late-dup late-twice late-reaction; do
  if (cd racket && raco make "bad/$f.rkt" 2>/tmp/err); then echo "bad/$f.rkt 不应通过"; exit 1; fi
  echo "rejected bad/$f.rkt: $(head -1 /tmp/err)"
done
for f in partial early opt-put cycle local-root ksub mount-local platform-absent platform-none loop-provide par-try par-await live-self part-ksub part-name; do
  if (cd racket && raco make "bad/$f.rkt" && racket gen.rkt "bad/$f.rkt" >/dev/null 2>/tmp/err); then
    echo "bad/$f.rkt 不应通过"; exit 1; fi
  rm -f "out/racket/$f.analysis" "out/racket/$f.ast" "out/racket/$f.report"
  # 分析出的错误要写成作者的话 (explain.rkt), 带插件的位置; platform-none 在解释运行时就失败 (没有图), 不经分析
  if [ "$f" != platform-none ] && ! grep -q "^bad/$f.rkt:[0-9]*: 错误: " /tmp/err; then
    echo "bad/$f.rkt 的错误没有写成作者的话:"; cat /tmp/err; exit 1; fi
  echo "rejected bad/$f.rkt by analysis: $(grep -m1 '错误: ' /tmp/err || head -1 /tmp/err)"
done

echo "### 教程 (TUTORIAL.md): 生成, 反例被拒 (展开期两个, 分析两个)"
( cd racket && raco make ../tutorial/tutorial.rkt && racket gen.rkt ../tutorial/tutorial.rkt >/dev/null )
for f in undeclared host-code; do
  if (cd racket && raco make "../tutorial/bad/$f.rkt" 2>/tmp/err); then echo "tutorial/bad/$f.rkt 不应通过"; exit 1; fi
  grep -q "tutorial/bad/$f.rkt:" /tmp/err || { echo "tutorial/bad/$f.rkt 的报错没有指向源码:"; cat /tmp/err; exit 1; }
  echo "rejected tutorial/bad/$f.rkt: $(head -1 /tmp/err | sed 's/^.*bad\///')"
done
for f in partial cycle; do
  if (cd racket && raco make "../tutorial/bad/$f.rkt" && racket gen.rkt "../tutorial/bad/$f.rkt" >/dev/null 2>/tmp/err); then
    echo "tutorial/bad/$f.rkt 不应通过"; exit 1; fi
  rm -f "out/racket/$f.analysis" "out/racket/$f.ast" "out/racket/$f.report"
  grep -q "bad/$f.rkt:[0-9]*: 错误: " /tmp/err || { echo "tutorial/bad/$f.rkt 的错误没有写成作者的话:"; cat /tmp/err; exit 1; }
  echo "rejected tutorial/bad/$f.rkt by analysis"
done

echo "### 测试看守 (racket/testwatch.rkt): 从零写的插件, 只有 Racket 版"
( cd racket && raco make testwatch.rkt && racket gen.rkt testwatch.rkt >/dev/null )

echo "### OCaml"
( cd ocaml && dune build ./gen.exe && mkdir -p ../out/ocaml && "$DUNE_BUILD_DIR/default/gen.exe" examples ../out/ocaml >/dev/null   && "$DUNE_BUILD_DIR/default/gen.exe" dsh ../out/ocaml >/dev/null && "$DUNE_BUILD_DIR/default/gen.exe" dsh ../out/ocaml win32 >/dev/null && "$DUNE_BUILD_DIR/default/gen.exe" layers ../out/ocaml >/dev/null && "$DUNE_BUILD_DIR/default/gen.exe" guards ../out/ocaml >/dev/null && "$DUNE_BUILD_DIR/default/gen.exe" rewind ../out/ocaml >/dev/null && "$DUNE_BUILD_DIR/default/gen.exe" catch ../out/ocaml >/dev/null )
sh ocaml/check-bad.sh >/tmp/edsl-ocaml-bad.out 2>&1 || { cat /tmp/edsl-ocaml-bad.out; exit 1; }
grep '^rejected' /tmp/edsl-ocaml-bad.out
for s in partial early opt-put cycle local-root ksub contrib-tag contrib-prio platform-absent loop-provide par-try par-await freer-undeclared live-self; do
  if "$DUNE_BUILD_DIR/default/gen.exe" "$s" /tmp >/dev/null 2>&1; then echo "ocaml $s 不应通过"; exit 1; fi
  echo "rejected ocaml $s by analysis"
done

echo "### 两版输出比较"
# Racket 版的 JS 末尾多一行 sourceMappingURL (source map 只由 Racket 前端生成, 它有源码位置), 比较时去掉
for set in examples dsh dsh.win32 layers guards rewind catch; do
  for ext in ast analysis; do
    cmp "out/racket/$set.$ext" "out/ocaml/$set.$ext" && echo "$set.$ext identical"
  done
  grep -v '^//# sourceMappingURL=' "out/racket/$set.js" > /tmp/edsl-racket.js
  cmp /tmp/edsl-racket.js "out/ocaml/$set.js" && echo "$set.js identical (apart from the source map line)"
done

echo "### I1 的对拍 (difftest/i1/): 分析器的 I1 结论与 theories/Edsl/ProvLinear.v 证过的检查 (抽取) 相同"
# 两版的 .ast、.analysis 上面已逐字相同; 这里在全部 AST、bad/ 的反例与随机程序上比 Racket 版的分析器与抽取的 i1_errors
sh ../difftest/i1/run.sh 1000 1 || { echo "I1 对拍有分歧, 见 difftest/.out/i1.txt"; exit 1; }

echo "### 作者的话 (explain.rkt): OCaml 版的分析报告给出同样的消息 (只少 Racket 版带的位置)"
for set in examples dsh dsh.win32 layers guards rewind catch; do
  racket racket/explain.rkt "out/ocaml/$set.analysis" > /tmp/edsl-ocaml.report
  sed 's/^[^ ]*\.rkt:[0-9]*: //' "out/racket/$set.report" | cmp - /tmp/edsl-ocaml.report && echo "$set.report identical"
done

echo "### 链接期检查 (checker/link/) 与契约证书 (cert.mjs, edsl/EDSL.md 15): .ast 两版相同, 只看 Racket 版"
node test/cert.mjs
for set in examples dsh dsh.win32 layers guards rewind catch; do
  node ../checker/link/cli.mjs check --conflicts warn "out/racket/$set.ast" >/tmp/edsl-link.out || { cat /tmp/edsl-link.out; exit 1; }
  node cert.mjs "out/racket/$set.ast" > "out/racket/$set.cert"
  if grep -q '^- [A-Z] ✗' "out/racket/$set.cert"; then grep -B12 '^- [A-Z] ✗' "out/racket/$set.cert"; exit 1; fi
  echo "$set: link OK; $(grep -c '^## ' "out/racket/$set.cert") certificates, $(grep -c '^## .*: 合流' "out/racket/$set.cert") at confluence, $(grep -c '^没有证过的组合' "out/racket/$set.cert") with an unproved combination of extensions"
done

for set in tutorial testwatch; do
  node ../checker/link/cli.mjs check --conflicts warn "out/racket/$set.ast" >/tmp/edsl-link.out || { cat /tmp/edsl-link.out; exit 1; }
  node cert.mjs "out/racket/$set.ast" > "out/racket/$set.cert"
  if grep -q '^- [A-Z] ✗' "out/racket/$set.cert"; then grep -B12 '^- [A-Z] ✗' "out/racket/$set.cert"; exit 1; fi
  echo "$set: link OK; $(grep -c '^## ' "out/racket/$set.cert") certificates"
done

echo "### 波及范围 (reach.mjs, edsl/EDSL.md 19): 静态的波及集、至多一次与步数界, 在 rt.js 的骨架上对照"
for set in examples dsh dsh.win32 layers guards rewind catch; do node reach.mjs "out/racket/$set.ast" > "out/racket/$set.reach"; done
node test/reach.mjs out/racket/examples.ast out/racket/dsh.ast out/racket/dsh.win32.ast out/racket/layers.ast out/racket/guards.ast out/racket/rewind.ast out/racket/catch.ast

echo "### 升级检查 (upgrade.mjs, edsl/EDSL.md 20, edsl/PERSIST.md 4): 小表上的各种判定, 与 dsh 的一次真实升级"
node test/upgrade.mjs
node upgrade.mjs test/fixtures/upgrade/dsh-7547a17.ast test/fixtures/upgrade/dsh-d9a52f3.ast | sed -n 3p
node upgrade.mjs test/fixtures/upgrade/dsh-d9a52f3.ast out/racket/dsh.ast | sed -n 3p

echo "### source map (Racket 前端): 生成行指回 EDSL 源码"
node --enable-source-maps test/sourcemap.js out/racket/examples.js out/racket/dsh.js out/racket/dsh.win32.js out/racket/layers.js out/racket/guards.js out/racket/rewind.js out/racket/catch.js

echo "### 经过否定的环 (edsl/PROTOTYPE.md 10.51) 与提到公开名的私有条件 (10.52): 分析器报成注意, 与运行时一致"
grep -q '注意: 往 tools 登记的 x、y 的条件经过 "没有" 互相依赖' out/racket/guards.report || { cat out/racket/guards.report; exit 1; }
grep '^unstratified ' out/racket/guards.analysis
node test/guards.js out/racket/guards.js out/racket/guards.analysis
grep -q "注意: peek 往 tools 登记的私有名 r 的条件提到了公开名 exa" out/racket/guards.report || { cat out/racket/guards.report; exit 1; }
grep "^guard-public " out/racket/guards.analysis

echo "### 生成时的抽象 (edsl/PROTOTYPE.md 10.50): 用模板写的程序与手写展开的输出逐字相同"
( cd racket && raco make tmpl/with.rkt tmpl/hand.rkt && racket gen.rkt tmpl/with.rkt >/dev/null && racket gen.rkt tmpl/hand.rkt >/dev/null )
for ext in ast analysis; do cmp out/racket/with.$ext out/racket/hand.$ext; echo "tmpl/with.$ext identical to tmpl/hand.$ext"; done
grep -v '^//# sourceMappingURL=' out/racket/with.js > /tmp/edsl-with.js
grep -v '^//# sourceMappingURL=' out/racket/hand.js | cmp /tmp/edsl-with.js -
echo "tmpl/with.js identical to tmpl/hand.js (apart from the source map line)"
node --enable-source-maps test/sourcemap.js out/racket/with.js
rm -f out/racket/with.* out/racket/hand.*
(cd racket && raco make bad/tmpl-key.rkt > /tmp/edsl-tmpl-key.err 2>&1) || true   # 本来就该编不过
if ! grep -q '(展开自 模板 tool, 第 6 行调用)' /tmp/edsl-tmpl-key.err; then
  echo "bad/tmpl-key.rkt 的报错没有附上展开栈"; exit 1; fi
echo "模板展开出的语句报错时附上展开栈"

echo "### 依赖块 part (edsl/PARTS.md 第 2 节, 只有 Racket 版): 与手写的展开逐字相同; agent-compare 的块版本与手写子插件的那一版相同"
( cd racket && raco make parts/with.rkt parts/hand.rkt parts/compare.rkt parts/same.rkt parts/late.rkt parts/late-hand.rkt parts/late-dsh.rkt && for f in with hand compare late late-hand late-dsh; do racket gen.rkt parts/$f.rkt >/dev/null; done )
for ext in ast analysis; do cmp out/racket/with.$ext out/racket/hand.$ext; echo "parts/with.$ext identical to parts/hand.$ext"; done
grep -v '^//# sourceMappingURL=' out/racket/with.js > /tmp/edsl-with.js
grep -v '^//# sourceMappingURL=' out/racket/hand.js | cmp /tmp/edsl-with.js -
echo "parts/with.js identical to parts/hand.js (apart from the source map line)"
( cd racket && raco make parts/roundtrip.rkt && racket parts/roundtrip.rkt examples.rkt dsh.rkt layers.rkt guards.rkt rewind.rkt catch.rkt testwatch.rkt ../tutorial/tutorial.rkt )
racket racket/parts/same.rkt out/racket/dsh.ast out/racket/compare.ast edsl-agent-compare compare engine e
# 调用期读取 #:late (第 3 节): 同样与手写的展开比较, 再在 rt.js 上跑
for ext in ast analysis; do cmp out/racket/late.$ext out/racket/late-hand.$ext; echo "parts/late.$ext identical to parts/late-hand.$ext"; done
grep -v '^//# sourceMappingURL=' out/racket/late.js > /tmp/edsl-late.js
grep -v '^//# sourceMappingURL=' out/racket/late-hand.js | cmp /tmp/edsl-late.js -
echo "parts/late.js identical to parts/late-hand.js (apart from the source map line)"
node --enable-source-maps test/sourcemap.js out/racket/with.js out/racket/compare.js out/racket/late.js out/racket/late-dsh.js
for set in compare late late-dsh; do
  node ../checker/link/cli.mjs check --conflicts warn out/racket/$set.ast >/tmp/edsl-link.out || { cat /tmp/edsl-link.out; exit 1; }
  node cert.mjs out/racket/$set.ast > out/racket/$set.cert
  if grep -q '^- [A-Z] ✗' out/racket/$set.cert; then grep -B12 '^- [A-Z] ✗' out/racket/$set.cert; exit 1; fi
  echo "$set: link OK; $(grep -c '^## ' out/racket/$set.cert) certificates"
done
node test/late.js out/racket/late.js
rm -f out/racket/with.* out/racket/hand.* out/racket/late-hand.*

echo "### 载荷 lint (解析用 checker/setup.sh 装的 TypeScript)"
[ -f ../checker/.tools/typescript/lib/typescript.js ] || sh ../checker/setup.sh
node test/lint.js out/racket/examples.js out/racket/dsh.js
node lint.js out/racket/examples.js out/racket/dsh.js out/racket/dsh.win32.js out/racket/layers.js out/racket/guards.js out/racket/tutorial.js out/racket/testwatch.js out/racket/rewind.js out/racket/catch.js out/racket/compare.js out/racket/late.js out/racket/late-dsh.js >/tmp/edsl-lint.out || { cat /tmp/edsl-lint.out; exit 1; }
tail -1 /tmp/edsl-lint.out

echo "### 运行时的模块闸门 (runtime/gate.js, 与 lint 同一张表)"
node test/gate.js
[ -d ../checker/.vendor ] || sh ../checker/setup.sh
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/gate.mjs edsl/out/racket/examples.js )
export EDSL_GATE=1   # 之后的运行时测试 (rt.js 与真实的 Cordis) 都在闸门下跑

echo "### 生命周期测试"
# 运行时测试只在 Racket 版的输出上跑: 两版的 .js 上面已逐字比对相同 (只差 source map 那一行), 再跑一遍不增加覆盖 (12-27 起)
node test/run.js out/racket/examples.js
node test/scope.js
node test/each.js
node test/config.js
node test/why.js
node test/rewind.js out/racket/rewind.js   # 局部回卷 (edsl/FREER.md 21): freer 程序从撤到的节点继续, 等待、放弃、更深的回卷
node test/catch.js out/racket/catch.js   # 局部 catch (edsl/FREER.md 22): 撤到选择点, 走 handler; 嵌套、重新加载回到主体
node test/dryrun.js out/racket/catch.js   # 试运行 (edsl/FREER.md 23): 预测等于单独加载的结果, 不改状态
node test/loop.js out/racket/catch.js   # 有界循环 (edsl/FREER.md 24)
node test/par.js 2000 out/racket/catch.js   # fiber 内的并发 (edsl/FREER.md 25): 与走出的交错的顺序程序对拍
node test/await.js 2000 out/racket/catch.js   # 加载中途等待 (edsl/FREER.md 26): 先等后到与先到结局相同
echo "### Cordis 的版本与代际 (edsl/FREER.md 28): 每份认得的 Cordis 上核对身份、指纹, 适配层支持的能用, 不支持的拒绝, 冒名与混用被拒"
( cd .. && EXPECT=@deepseek-ai/cordis@4.2.1 node --no-warnings --import ./edsl/register.mjs edsl/test/versions.mjs | tail -1 )
version_on() { # 期望的身份, 入口; 入口不在就跳过
  if [ -f "$2" ]; then ( cd .. && CORDIS_ENTRY="$2" EXPECT="$1" node --no-warnings --import ./edsl/register.mjs edsl/test/versions.mjs | tail -1 )
  else echo "(跳过 $1: 没有 $2)"; fi
}
# 上游的三个版本都取版本表 (runtime/cordis-versions.js) 登记的提交: rc.14 1d10b98, rc.15 2d9c081, rc.16 8dece7f。
# 从 fork 的仓库 (镜像分支 upstream-main 只快进, 含上游的全部历史) 导出到缓存里, 按提交号分目录, 不用会被拉动的检出。
# 不跟着 upstream-main 走: 上游可能不改版本号就改核心 (rc.16 之后的 78f7e37 就是), 那样测的就不是登记的那份了;
# 要换提交, 设 RC14_REF / RC15_REF / RC16_REF 并同时改版本表
FORK_DIR="${FORK:-/mnt/d/cordis-fork}"
export_to() { # 仓库, 提交, 路径, 目录: 先导出到旁边的临时目录再改名, 同时跑的几个 check.sh 不会写坏彼此的
  t="$4.$$"; mkdir -p "$t" && git -C "$1" archive "$2" "$3" | tar -x -C "$t" && { mv -T "$t" "$4" 2>/dev/null || rm -rf "$t"; }
}
upstream_at() { # 提交 -> 导出目录 (打印出来)
  c=$(git -C "$FORK_DIR" rev-parse --short "$1") || return 1
  d="$HOME/.cache/cordis-edsl/upstream-$c"
  [ -f "$d/packages/core/src/index.ts" ] || export_to "$FORK_DIR" "$1" packages/core "$d"
  echo "$d"
}
if [ -d "$FORK_DIR/.git" ]; then
  RC14_DIR=$(upstream_at "${RC14_REF:-1d10b98}"); RC15_DIR=$(upstream_at "${RC15_REF:-2d9c081}")
  version_on cordis@4.0.0-rc.14 "$RC14_DIR/packages/core/src/index.ts"
  version_on cordis@4.0.0-rc.15 "$RC15_DIR/packages/core/src/index.ts"
  RC16_REF=${RC16_REF:-8dece7f}
  RC16_COMMIT=$(git -C "$FORK_DIR" rev-parse --short "$RC16_REF")
  [ "$(git -C "$FORK_DIR" rev-parse --short upstream-main)" = "$RC16_COMMIT" ] || echo "(注意: upstream-main 已是 $(git -C "$FORK_DIR" rev-parse --short upstream-main), 这里仍用 $RC16_COMMIT)"
  RC16_DIR=$(upstream_at "$RC16_REF")
  version_on cordis@4.0.0-rc.16 "$RC16_DIR/packages/core/src/index.ts"
else
  echo "(跳过上游 rc.14、rc.15、rc.16: 没有 fork 的仓库 $FORK_DIR, 设 FORK)"
fi
version_on cordis@4.0.0-rc.16+fork.13 "$FORK_DIR/packages/core/src/index.ts"
# dsh 0.4 带的 4.3.0: 同样从 dsh 仓库按版本表登记的提交 (a27af8b, 标签 dsh-v0.4.0-rc.1) 导出, 不用工作区
DSH_DIR="${DSH_ROOT:-/mnt/d/deepseek-harness}"; DSH043_REF=${DSH043_REF:-a27af8b}; DSH043_ENTRY=
if c=$(git -C "$DSH_DIR" rev-parse --short=7 "$DSH043_REF^{commit}" 2>/dev/null); then
  d="$HOME/.cache/cordis-edsl/dsh-$c"
  [ -f "$d/vendor/cordis/src/index.ts" ] || export_to "$DSH_DIR" "$c" vendor/cordis "$d"
  DSH043_ENTRY="$d/vendor/cordis/src/index.ts"
fi
version_on @deepseek-ai/cordis@4.3.0 "$DSH043_ENTRY"

echo "### fork 的 @cordisjs/freer 与 rt.js 对拍 (真实的 Cordis: fork 的核心, edsl/FREER.md 27)"
# fork 里要先 corepack yarn build (要 packages/core/lib 与 packages/freer/lib), 见 fork 的 FORK.md
if [ -f "${FORK:-/mnt/d/cordis-fork}/packages/freer/lib/index.js" ]; then
  FORK="${FORK:-/mnt/d/cordis-fork}" node test/fork.mjs 500
  FORK="${FORK:-/mnt/d/cordis-fork}" node test/resume-point.mjs 300   # 包的续点是第一条被撤的指令自己的节点 (theories/Ext/RewindSaved.v)
else
  echo "(跳过: 没有找到构建好的 fork, 设 FORK 指向 cordis-fork 的检出)"
fi
node test/patient.js   # 耐心调度 (edsl/EDSL.md 16): ReachSpawn 的两个反例与随机组件表上的 L4、Fresh
node test/emit.js out/racket/examples.js   # 发出事件 (edsl/EDSL.md 18): 只投递给 Active, 离开 Active 即作废在途事件
node test/persist.js out/racket/examples.js   # 持久数据 (edsl/EDSL.md 20, edsl/PERSIST.md): 写即更新、校验、升级的自动迁移
node test/keys.js out/racket/examples.js
node test/contrib.js out/racket/examples.js
node test/publish.js 2000   # 贡献在 Active 时才可见 (docs/extensions/PUBLISH.md): 四个例子, 随机程序逐步核对, rewind 与完整重载公布的内容相同
node test/ext.js out/racket/examples.js
node test/prim.js out/racket/examples.js
node test/proc.js out/racket/examples.js
node test/calls.js out/racket/examples.js
node test/net.js out/racket/examples.js
node test/watch.js out/racket/examples.js
node test/worker.js out/racket/examples.js
node test/crash.js out/racket/examples.js   # 资源自己结束即外部失败、connect 的重连、worker 的 limits、tcp (edsl/PROTOTYPE.md 10.56)
node test/dom.js out/racket/examples.js   # 客户端原语: 节点、全局监听器、DOM 监视器, 假 DOM 上 (edsl/PROTOTYPE.md 10.60)
node test/mount.js   # 挂进作用域实例的上下文: 演算里同 spawn, 只查位置 (edsl/PROTOTYPE.md 10.59)
node test/world.js out/racket/examples.js   # 读文件与读设置 (runtime/world.js, edsl/PROTOTYPE.md 10.57), 持续的外部读取 observe (10.58)
node test/layers.js out/racket/layers.js
node tutorial/run.js out/racket/tutorial.js   # 教程 (TUTORIAL.md) 第 1-6 节; 第 8 节在真实的 Cordis 一段

echo "### 真实的 Cordis (经 runtime/cordis.js)"
[ -d ../checker/.vendor ] || sh ../checker/setup.sh
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/cordis.mjs edsl/out/racket/examples.js )
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/scope.mjs )
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/each.mjs )
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/config.mjs )
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/keys.mjs edsl/out/racket/examples.js )
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/contrib.mjs edsl/out/racket/examples.js )
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/ext.mjs edsl/out/racket/examples.js )
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/prim.mjs edsl/out/racket/examples.js )
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/proc.mjs edsl/out/racket/examples.js )
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/calls.mjs edsl/out/racket/examples.js )
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/late.mjs edsl/out/racket/late.js )   # 调用期读取
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/net.mjs edsl/out/racket/examples.js )
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/watch.mjs edsl/out/racket/examples.js )
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/worker.mjs edsl/out/racket/examples.js )
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/crash.mjs edsl/out/racket/examples.js )
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/settle.mjs )   # 获取回来以后、提交之前处置也释放 (edsl/FREER.md 35)
o=$(cd .. && OPS=1 node --no-warnings --import ./edsl/register.mjs edsl/test/explore.mjs 2>&1) || { echo "$o"; echo "explore 失败"; exit 1; }; echo "explore: $(echo "$o" | tail -1)"   # 确定性调度器: 一个宿主操作在窗口内每个微任务位置都试 (edsl/FREER.md 36)
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/mount.mjs )   # mount: 子插件的登记落在 agent 自己的 tools 上
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/dom.mjs )   # 客户端原语经适配层
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/world.mjs edsl/out/racket/examples.js )   # dsh 的世界: 读设置、工具表与 observe
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/layers.mjs edsl/out/racket/layers.js )
# 适配层的耐心闸门 (edsl/EDSL.md 16): ReachSpawn 的两个反例, 闸门关着与开着; EDSL_PATIENT=1 sh check.sh 让整套真实 Cordis 测试都在闸门下跑
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/patient.mjs )
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/emit.mjs )
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/persist.mjs )
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/testkit.mjs )   # 给作者的测试工具: 坏插件要一个个查出来
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/testwatch.mjs )   # 从零写的插件: 真的监视器与子进程, tools、webServer 是桩
node pack.mjs dsh/testwatch --out /tmp/edsl-testwatch-dist
( cd .. && TESTWATCH_DIST=/tmp/edsl-testwatch-dist node --no-warnings --import ./edsl/register.mjs edsl/test/testwatch.mjs | tail -1 )   # 同一组测试在打好的包上
# 打包 (REFERENCE.md 1.4): 起点项目在仓库外打包、测试, 该拒绝的都拒绝. 要一份 npm 装的 @deepseek-ai/cordis
if [ -d "${CORDIS_PKG:-$HOME/.cache/cordis-check/dsh-host-03/node_modules/@deepseek-ai/cordis}" ]; then node test/pack.mjs
else echo "(跳过 test/pack.mjs: 没有 npm 装的 @deepseek-ai/cordis, 设 CORDIS_PKG)"; fi
P043="${CORDIS_PKG_043:-$HOME/.cache/cordis-check/dsh-host-040/node_modules/@deepseek-ai/cordis}"
if [ -d "$P043" ]; then CORDIS_PKG="$P043" node test/pack.mjs | tail -1; else echo "(跳过 4.3.0 上的打包测试: 没有 $P043)"; fi   # 同一组打包测试, 装的是 dsh 0.4 带的 4.3.0
# freer 程序 (#:rewind、try、par、await) 只在 fork 线上 (edsl/FREER.md 34): dsh 是通用线, 这里只检查拒绝; fork 线上的场景与对拍在下面
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/freer.mjs )
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/freer-diff.mjs 300 1 )
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/tutorial/cordis.mjs edsl/out/racket/tutorial.js )   # 教程第 8 节

echo "### 同一组适配层测试在 rc.16 一代上 (edsl/FREER.md 29、33): 上游 rc.16 用 rc.16 的内核; fork 的 rc.16+fork.13 只用公开接口, 生成器插件与 freer 程序都交给 @cordisjs/freer (33 节)"
generic_on() { # 名字, 入口; 入口不在就跳过
  if [ ! -f "$2" ]; then echo "(跳过 $1: 没有 $2)"; return; fi
  echo "# $1"
  for t in cordis.mjs:examples gate.mjs:examples scope.mjs each.mjs config.mjs keys.mjs:examples contrib.mjs:examples ext.mjs:examples \
           prim.mjs:examples proc.mjs:examples calls.mjs:examples late.mjs:late net.mjs:examples watch.mjs:examples worker.mjs:examples \
           crash.mjs:examples settle.mjs mount.mjs dom.mjs world.mjs:examples layers.mjs:layers patient.mjs emit.mjs persist.mjs testkit.mjs testwatch.mjs freer.mjs; do
    f=${t%%:*}; m=${t#*:}; if [ "$m" = "$t" ]; then arg=; else arg=edsl/out/racket/$m.js; fi
    generic_one "$2" "$f" edsl/test/$f $arg
  done
  generic_one "$2" tutorial edsl/tutorial/cordis.mjs edsl/out/racket/tutorial.js
  ( export OPS=1; generic_one "$2" explore edsl/test/explore.mjs ) || exit 1   # 确定性调度器 (FREER.md 36)
  generic_one "$2" freer-diff edsl/test/freer-diff.mjs 300 1   # 上游 rc.16 是通用线, 只检查拒绝
  ( export KEYS=scoped; generic_one "$2" freer-diff-scoped edsl/test/freer-diff.mjs 300 2 ) || exit 1   # 键卫生 (scoped) 下再对拍一次, 另一个种子
}
generic_one() { # 入口, 标签, 脚本与参数; 失败时打出全部输出并让 check.sh 失败
  e=$1; label=$2; shift 2
  if o=$(cd .. && CORDIS_ENTRY="$e" node --no-warnings --import ./edsl/register.mjs "$@" 2>&1); then echo "$label: $(echo "$o" | tail -1)"
  else echo "$o"; echo "$label 失败 ($e)"; exit 1; fi
}
[ -n "${RC16_DIR:-}" ] && generic_on "上游 rc.16 ($RC16_COMMIT)" "$RC16_DIR/packages/core/src/index.ts"
generic_on "fork (rc.16+fork.13)" "$FORK_DIR/packages/core/src/index.ts"

echo "### 同一组适配层测试在 dsh 0.4 带的 4.3.0 上 (edsl/FREER.md 38): 与 4.2.1 同一个内核, 通用线"
generic_on "dsh 4.3.0" "$DSH043_ENTRY"

echo "### 兼容包 (dsh-on-fork, edsl/FREER.md 37): 试验台装的就是 compat.json 锚定的那份, 认得它, 同一组适配层测试再跑一遍"
# 试验台由 deepseek-harness 分支 fork-core 的 vendor/cordis/fork/testbed.sh 建 (~/.cache/cordis-check/dsh-host-fork)。先用同一个 build.mjs
# 在包的旁边重新构建一份 (同一目录, 路径注释相同), 去掉 source map 那一行 (里面带源码全文, 含注释) 以后与装着的逐字比较: 构建要求 FORK 检出的
# 就是 compat.json 的 coreCommit (见 build.mjs), 所以比得上就说明装着的是锚定的核心加上当前的兼容层; 比不上就是试验台旧了, 重跑 testbed.sh
DSH_FORK_REPO=${DSH_FORK_REPO:-/mnt/d/deepseek-harness-fork}
COMPAT_PKG=${COMPAT_PKG:-$HOME/.cache/cordis-check/dsh-host-fork/node_modules/@deepseek-ai/cordis}
if [ -f "$DSH_FORK_REPO/vendor/cordis/fork/build.mjs" ] && [ -f "$COMPAT_PKG/lib/index.js" ]; then
  ( cd "$DSH_FORK_REPO" && FORK_DIR="$FORK_DIR" node vendor/cordis/fork/build.mjs "$COMPAT_PKG/lib/.check.js" >/dev/null )
  grep -v '^//# sourceMappingURL=' "$COMPAT_PKG/lib/.check.js" > /tmp/edsl-compat.js; rm -f "$COMPAT_PKG/lib/.check.js"
  grep -v '^//# sourceMappingURL=' "$COMPAT_PKG/lib/index.js" | cmp -s - /tmp/edsl-compat.js || {
    echo "试验台的兼容包 ($COMPAT_PKG) 不是当前 compat.json 与兼容层构建出的那份: 在 $DSH_FORK_REPO 重跑 sh vendor/cordis/fork/testbed.sh"; exit 1; }
  COMPAT_V=$(node -p "require('$DSH_FORK_REPO/vendor/cordis/fork/compat.json').version")
  [ "$(node -p "require('$COMPAT_PKG/package.json').version")" = "$COMPAT_V" ] || { echo "试验台的兼容包版本号不是 compat.json 的 $COMPAT_V"; exit 1; }
  echo "试验台的兼容包是 $COMPAT_V, 与锚定的构建逐字相同 (source map 除外)"
  version_on "@deepseek-ai/cordis@$COMPAT_V" "$COMPAT_PKG/lib/index.js"
  generic_on "兼容包 ($COMPAT_V)" "$COMPAT_PKG/lib/index.js"
else
  echo "(跳过兼容包: 没有 $DSH_FORK_REPO 的 fork-core 检出或试验台 $COMPAT_PKG; 设 DSH_FORK_REPO、COMPAT_PKG)"
fi

echo "### difftest 在 rc.16 一代上 (difftest/README.md \"rc.16 一代上的对拍\"): 长度不超过 3, 与 dsh 对照"
# dt 标签 入口 写法 库 允许的分歧种类: 跑 difftest/run.sh, 出现允许之外的种类就失败; 打印汇总行, 分歧数记在 DT_N。入口为空即 dsh
dt() {
  label=$1; entry=$2; style=$3; lib=$4; allowed=$5
  if [ -n "$entry" ]; then o=$(cd ../difftest && CORDIS_ENTRY="$entry" DIFFTEST_STYLE=$style DIFFTEST_LIB=$lib NAME=check-$label sh run.sh 3 2>&1) || { echo "$o" | tail -20; echo "difftest $label 失败"; exit 1; }
  else o=$(cd ../difftest && env -u CORDIS_ENTRY DIFFTEST_STYLE=$style DIFFTEST_LIB=$lib NAME=check-$label sh run.sh 3 2>&1) || { echo "$o" | tail -20; echo "difftest $label 失败"; exit 1; }; fi
  sum=../difftest/.out/summary-check-$label.md
  DT_N=$(sed -n 3p "$sum" | sed 's/.* \([0-9]*\) 个有分歧.*/\1/')
  kinds=$(awk -F'|' '/^\| [a-z-]+ \|/ { gsub(/ /, "", $2); print $2 }' "$sum" | sort -u | tr '\n' ' ')
  echo "$label: $(sed -n 3p "$sum") 种类: ${kinds:-无}"
  for k in $kinds; do case " $allowed " in *" $k "*) ;; *) echo "difftest $label: 出现了没预料的分歧种类 $k (见 $sum)"; exit 1;; esac; done
}
RC16_ENTRY=${RC16_DIR:+$RC16_DIR/packages/core/src/index.ts}
FORK_ENTRY=$FORK_DIR/packages/core/src/index.ts
# EDSL 写法: 只有差异 c, 四份 Cordis 的分歧数相同 (适配层两代的内核给出同样的结果); intersect 全部一致
dt edsl-dsh "" edsl core "insert-refused"; EDSL_DSH=$DT_N
dt intersect-dsh "" edsl intersect ""
for g in rc16 fork dsh043; do
  case $g in rc16) e=$RC16_ENTRY ;; fork) e=$FORK_ENTRY ;; dsh043) e=$DSH043_ENTRY ;; esac
  if [ -z "$e" ] || [ ! -f "$e" ]; then echo "(跳过 $g: 没有入口)"; continue; fi
  dt edsl-$g "$e" edsl core "insert-refused"
  [ "$DT_N" = "$EDSL_DSH" ] || { echo "difftest edsl-$g: $DT_N 个分歧, dsh 是 $EDSL_DSH"; exit 1; }
  dt intersect-$g "$e" edsl intersect ""
  # fn、gen 写法: 差异 c 与 e (undo-order 或 retire-early); fork 另有 clear (它自带的视图变了就重试, 核心演算没有 VClear)
  allowed="insert-refused undo-order retire-early"; [ "$g" = fork ] && allowed="$allowed clear"
  dt fn-$g "$e" fn core "$allowed"
  dt gen-$g "$e" gen core "$allowed"
done

echo "### dsh-whale-widget 的 EDSL 改写 (真实的 Cordis, 宿主服务是桩)"
if [ -f "${WHALE_ORIG:-${PLUGINS_ROOT:-/mnt/d/dsh-plugins}/dsh-whale-widget/0.4.2/package/lib/index.js}" ]; then
  ( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/whale.mjs )
else
  echo "(跳过: 没有找到原插件 dsh-whale-widget@0.4.2, 设 PLUGINS_ROOT 或 WHALE_ORIG)"
fi

echo "### dsh-windows-mcp 的 EDSL 改写 (真实的 Cordis, 宿主服务是桩)"
if [ -f "${WMCP_ORIG:-${PLUGINS_ROOT:-/mnt/d/dsh-plugins}/dsh-windows-mcp/0.2.11/package/lib/index.js}" ]; then
  ( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/wmcp.mjs )
else
  echo "(跳过: 没有找到原插件 dsh-windows-mcp@0.2.11, 设 PLUGINS_ROOT 或 WMCP_ORIG)"
fi

echo "### dsh-pet 的 EDSL 改写 (真实的 Cordis, 宿主服务是桩)"
if [ -f "${PET_ROOT:-${PLUGINS_ROOT:-/mnt/d/dsh-plugins}/dsh-pet/0.4.9/package}/src/host/index.ts" ]; then
  ( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/pet.mjs )
else
  echo "(跳过: 没有找到原插件 dsh-pet@0.4.9 的源码, 设 PLUGINS_ROOT 或 PET_ROOT)"
fi

echo "### dsh-context 的 EDSL 改写 (真实的 Cordis, 宿主服务是桩)"
if [ -f "${CONTEXT_ORIG:-${PLUGINS_ROOT:-/mnt/d/dsh-plugins}/dsh-context/0.87.1/package/lib/index.js}" ]; then
  ( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/context.mjs )
else
  echo "(跳过: 没有找到原插件 dsh-context@0.87.1, 设 PLUGINS_ROOT 或 CONTEXT_ORIG)"
fi

echo "### dsh-ops 的 EDSL 改写 (真实的 Cordis, 宿主服务是桩; 原插件换成同形的 test/fixtures/ops-shape)"
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/ops.mjs )
echo "### dsh-ops 改写的 Windows 图 (嵌套部件; 原插件换成 ops-shape 的 Windows 形状)"
( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/ops-win.mjs )

echo "### dsh-token-diet 的 EDSL 改写 (真实的 Cordis, 宿主服务是桩)"
if [ -f "${DIET_ORIG:-${PLUGINS_ROOT:-/mnt/d/dsh-plugins}/dsh-token-diet/0.1.0/package/lib/index.js}" ]; then
  ( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/diet.mjs )
else
  echo "(跳过: 没有找到原插件 dsh-token-diet@0.1.0, 设 PLUGINS_ROOT 或 DIET_ORIG)"
fi

echo "### deep-view 的 EDSL 改写 (真实的 Cordis, 宿主服务是桩)"
if [ -f "${VIEW_ORIG:-${PLUGINS_ROOT:-/mnt/d/dsh-plugins}/deep-view/0.1.2/package/src/host/install.js}" ]; then
  ( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/view.mjs )
else
  echo "(跳过: 没有找到原插件 deep-view@0.1.2, 设 PLUGINS_ROOT 或 VIEW_ORIG)"
fi

echo "### dsh-agent-compare 的 EDSL 改写 (真实的 Cordis, 宿主服务是桩)"
if [ -f "${COMPARE_ORIG:-${PLUGINS_ROOT:-/mnt/d/dsh-plugins}/dsh-agent-compare/3.3.0/package/lib/host/index.js}" ]; then
  ( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/compare.mjs )
  # 同一个插件用依赖块写的那一版 (racket/parts/compare.rkt)
  ( cd .. && COMPARE_PARTS=1 node --no-warnings --import ./edsl/register.mjs edsl/test/compare.mjs )
  # 调用期的服务用 #:late 的那一版 (racket/parts/late-dsh.rkt)
  ( cd .. && COMPARE_PARTS=late node --no-warnings --import ./edsl/register.mjs edsl/test/compare.mjs )
else
  echo "(跳过: 没有找到原插件 dsh-agent-compare@3.3.0, 设 PLUGINS_ROOT 或 COMPARE_ORIG)"
fi

echo "### dsh-plugin-wallpaper-engine 主行的 EDSL 改写 (真实的 Cordis, 宿主服务是桩)"
# 原插件静态 import 八个子包, 要装好的依赖树: npm install dsh-plugin-wallpaper-engine@1.4.3, WE_ORIG 指向其中的 lib/index.js
# (默认装在 ~/.cache/cordis-edsl/we-1.4.3 下: mkdir -p 它, cd 进去, npm install --ignore-scripts dsh-plugin-wallpaper-engine@1.4.3)
WE_ORIG="${WE_ORIG:-$HOME/.cache/cordis-edsl/we-1.4.3/node_modules/dsh-plugin-wallpaper-engine/lib/index.js}"; export WE_ORIG
if [ -n "$WE_ORIG" ] && [ -f "$WE_ORIG" ]; then
  ( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/wallpaper.mjs )
else
  echo "(跳过: 设 WE_ORIG 指向装好的 dsh-plugin-wallpaper-engine@1.4.3 的 lib/index.js)"
fi

echo "### @michengai/dsh-skills-manager 的 EDSL 改写 (真实的 Cordis, 宿主服务是桩)"
if [ -f "${SM_ORIG:-${PLUGINS_ROOT:-/mnt/d/dsh-plugins}/michengai__dsh-skills-manager/1.5.0/package/lib/index.js}" ]; then
  ( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/skills.mjs )
  ( cd .. && SM_LATE=1 node --no-warnings --import ./edsl/register.mjs edsl/test/skills.mjs )   # #:late 的那一版
else
  echo "(跳过: 没有找到原插件 @michengai/dsh-skills-manager@1.5.0, 设 PLUGINS_ROOT 或 SM_ORIG)"
fi

echo "### dsh-onebot-qq 主条目的 EDSL 改写 (真实的 Cordis, 宿主服务是桩, NapCat 是本地的 WebSocket 服务)"
# 原插件要连同依赖装好: npm install --legacy-peer-deps dsh-onebot-qq@0.11.0 @deepseek-ai/schemastery, 再把宿主的
# @deepseek-ai/{cordis,dsh-agent,dsh-llm,dsh-session,dsh-tools,dsh-typert-protocol} 链进去; OB_ORIG 指向其中的 lib/index.js
# (WSL 上没有 npm 时: corepack pnpm@9 add --config.node-linker=hoisted dsh-onebot-qq@0.11.0 @deepseek-ai/schemastery, 装在
# ~/.cache/cordis-edsl/onebot-0.11.0 下, 宿主包同样链进去)
OB_ORIG="${OB_ORIG:-$HOME/.cache/cordis-edsl/onebot-0.11.0/node_modules/dsh-onebot-qq/lib/index.js}"; export OB_ORIG
if [ -n "$OB_ORIG" ] && [ -f "$OB_ORIG" ]; then
  ( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/onebot.mjs )
  ( cd .. && OB_LATE=1 node --no-warnings --import ./edsl/register.mjs edsl/test/onebot.mjs )   # #:late 的那一版
  # 用回卷与中途等待的写法 (edsl/FREER.md 31): freer 程序, dsh 是通用线, 只检查拒绝 (第 34 节)
  ( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/onebot-rw.mjs )
else
  echo "(跳过: 设 OB_ORIG 指向装好的 dsh-onebot-qq@0.11.0 的 lib/index.js)"
fi

echo "### dsh-genui 宿主半侧的 EDSL 改写 (真实的 Cordis, 宿主服务是桩; 原插件经 settings 写 volatile 字段, 改写的档位是持久数据)"
if [ -f "${GENUI_ORIG:-${PLUGINS_ROOT:-/mnt/d/dsh-plugins}/dsh-genui/0.3.4/package/lib/index.js}" ]; then
  ( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/genui.mjs )
else
  echo "(跳过: 没有找到原插件 dsh-genui@0.3.4, 设 PLUGINS_ROOT 或 GENUI_ORIG)"
fi

echo "### dsh-image-gen 宿主半侧的 EDSL 改写 (真实的 Cordis, 宿主服务是桩; 订阅登录一项在 1455 端口起原插件的 OAuth 回调服务器)"
if [ -f "${IMAGEGEN_ORIG:-${PLUGINS_ROOT:-/mnt/d/dsh-plugins}/dsh-image-gen/0.11.4/package/lib/index.js}" ]; then
  ( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/imagegen.mjs )
else
  echo "(跳过: 没有找到原插件 dsh-image-gen@0.11.4, 设 PLUGINS_ROOT 或 IMAGEGEN_ORIG)"
fi

echo "### @tencent-connect/dsh-qqbot 宿主半侧的 EDSL 改写 (真实的 Cordis, 宿主服务是桩, QQ 一侧是回环上的假网关)"
# 原插件要连同依赖装好 (发布包里没有 node_modules): npm install @tencent-connect/dsh-qqbot@0.5.5 到 ~/.cache/cordis-check/qqbot-orig
if [ -f "${QQBOT_ORIG:-$HOME/.cache/cordis-check/qqbot-orig/node_modules/@tencent-connect/dsh-qqbot/lib/index.js}" ]; then
  ( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/qqbot.mjs )
else
  echo "(跳过: 没有找到装好的原插件 @tencent-connect/dsh-qqbot@0.5.5, 见 edsl/test/qqbot.mjs 开头, 或设 QQBOT_ORIG)"
fi

echo "### dsh-prime-memory 宿主半侧的 EDSL 改写 (真实的 Cordis, 宿主服务是桩)"
# 原插件要连同依赖装好: npm install dsh-prime-memory@0.26.72 到 ~/.cache/cordis-check/pm-orig, 它的 peer 依赖 (@deepseek-ai/dsh-llm、
# dsh-tools、dsh-home-paths) 链到 dsh-host 里装好的那份 (见 edsl/test/memory.mjs 开头)
if [ -f "${PRIME_MEMORY_ORIG:-$HOME/.cache/cordis-check/pm-orig/node_modules/dsh-prime-memory/dist/index.js}" ]; then
  ( cd .. && node --no-warnings --import ./edsl/register.mjs edsl/test/memory.mjs )
else
  echo "(跳过: 没有找到装好的原插件 dsh-prime-memory@0.26.72, 见 edsl/test/memory.mjs 开头, 或设 PRIME_MEMORY_ORIG)"
fi

echo "### fork 线上的 dsh 宿主剖面 (edsl/FREER.md 33.8): 同一批宿主改写测试, Cordis 换成 fork 的核心, 宿主剖面是 runtime/dsh-fork.js"
# 原插件的位置同上面各段; 没有的跳过。loader 的配置提交 (volatile 字段就地) 由 runtime/dsh-fork.js 的 plugEntry 照 dsh 的 loader 做
P=${PLUGINS_ROOT:-/mnt/d/dsh-plugins}
orig_of() {
  case "$1" in
    whale) echo "${WHALE_ORIG:-$P/dsh-whale-widget/0.4.2/package/lib/index.js}" ;;
    wmcp) echo "${WMCP_ORIG:-$P/dsh-windows-mcp/0.2.11/package/lib/index.js}" ;;
    pet) echo "${PET_ROOT:-$P/dsh-pet/0.4.9/package}/src/host/index.ts" ;;
    context) echo "${CONTEXT_ORIG:-$P/dsh-context/0.87.1/package/lib/index.js}" ;;
    ops|ops-win) echo check.sh ;;
    diet) echo "${DIET_ORIG:-$P/dsh-token-diet/0.1.0/package/lib/index.js}" ;;
    view) echo "${VIEW_ORIG:-$P/deep-view/0.1.2/package/src/host/install.js}" ;;
    compare|compare-parts|compare-late) echo "${COMPARE_ORIG:-$P/dsh-agent-compare/3.3.0/package/lib/host/index.js}" ;;
    wallpaper) echo "$WE_ORIG" ;;
    skills|skills-late) echo "${SM_ORIG:-$P/michengai__dsh-skills-manager/1.5.0/package/lib/index.js}" ;;
    onebot|onebot-late|onebot-rw) echo "$OB_ORIG" ;;
    qqbot) echo "${QQBOT_ORIG:-$HOME/.cache/cordis-check/qqbot-orig/node_modules/@tencent-connect/dsh-qqbot/lib/index.js}" ;;
    genui) echo "${GENUI_ORIG:-$P/dsh-genui/0.3.4/package/lib/index.js}" ;;
    imagegen) echo "${IMAGEGEN_ORIG:-$P/dsh-image-gen/0.11.4/package/lib/index.js}" ;;
    memory) echo "${PRIME_MEMORY_ORIG:-$HOME/.cache/cordis-check/pm-orig/node_modules/dsh-prime-memory/dist/index.js}" ;;
  esac
}
rewrites_on() { # 入口, dsh 宿主包的根 (空即 register 的默认)
  for t in whale wmcp pet context ops ops-win diet view compare compare-parts compare-late wallpaper skills skills-late onebot onebot-late onebot-rw qqbot genui imagegen memory; do
    if [ -f "$(orig_of $t)" ]; then
      f=$t parts= late= sm=   # 用依赖块、用 #:late 写的那几版, 测试同一个
      case "$t" in compare-parts) f=compare parts=1 ;; compare-late) f=compare parts=late ;; onebot-late) f=onebot late=1 ;; skills-late) f=skills sm=1 ;; esac
      if o=$(cd .. && COMPARE_PARTS=$parts OB_LATE=$late SM_LATE=$sm CORDIS_ENTRY="$1" DSH_ROOT="${2:-$DSH_DIR}" node --no-warnings --import ./edsl/register.mjs edsl/test/$f.mjs 2>&1); then echo "$t: $(echo "$o" | tail -1)"
      else echo "$o"; echo "$t 失败 ($1)"; exit 1; fi
    else echo "$t: (跳过: 没有原插件)"; fi
  done
}
if [ -f "$FORK_DIR/packages/core/src/index.ts" ]; then rewrites_on "$FORK_DIR/packages/core/src/index.ts"
else echo "(跳过: 没有 fork 的核心)"; fi

echo "### dsh 0.4 上的宿主改写测试 (edsl/FREER.md 38): Cordis 是 4.3.0, 宿主包取 dsh 0.4 的源码"
DSH04_ROOT=${DSH04_ROOT:-/mnt/d/deepseek-harness-0.4}   # dsh 仓库在 a27af8b 上的 worktree
if [ -n "$DSH043_ENTRY" ] && [ -d "$DSH04_ROOT/packages" ]; then
  # 在 Windows 上建的 worktree, 它的 .git 里是盘符路径, WSL 的 git 不认, 所以 HEAD 经主仓库读
  g="$DSH_DIR/.git/worktrees/$(basename "$DSH04_ROOT")"; [ -d "$g" ] || g="$DSH04_ROOT/.git"
  [ "$(git --git-dir="$g" rev-parse HEAD 2>/dev/null)" = "$(git -C "$DSH_DIR" rev-parse "$DSH043_REF^{commit}")" ] || echo "(注意: $DSH04_ROOT 不在 $DSH043_REF 上)"
  rewrites_on "$DSH043_ENTRY" "$DSH04_ROOT"
else echo "(跳过: 没有 dsh 0.4 的源码, 设 DSH04_ROOT)"; fi
