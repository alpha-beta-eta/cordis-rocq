# cordis-check

在真实的 Cordis 上跑真实的 dsh 插件，枚举生命周期调用序列，以汇总定理 (`theories/Summary.v`) 的各层为判据，
找出违反性质的**最短调用序列** (见证)。与 [../docs/audit/PLUGIN-AUDIT.md](../docs/audit/PLUGIN-AUDIT.md) 的人工审计互补：
审计读源码给出判定，checker 给出能重放的反例。

> **已封存（2026-12-23）。** 插件审计改在单独的仓库里做：动态检查在 [cordis-check](https://github.com/alpha-beta-eta/cordis-check)，笔记与静态扫描在 [cordis-check0](https://github.com/alpha-beta-eta/cordis-check0)。本目录保持现状、仍可运行（`edsl/check.sh` 用到 `link/` 与 `setup.sh`），不再加新功能或新结论；查出的新问题记到那两个仓库。

它是具体执行加有界枚举，属于欠近似：报出的问题 (相对于宿主桩的语义) 一定真实存在，没报的不等于没有。

## 运行

在 WSL 中运行，需要 node 22。`setup.sh` 会从 npm 下载 typescript@5.9.3 到 `.tools/` 并校验 sha1，只用来转译 dsh 的 TS 源码，因为发行版的 Node 不带类型剥离：

```sh
sh check.sh check dsh-whale-widget                 # 单个插件: 卸载再装, 故障注入, 服务晚到, 提供者重启
sh check.sh check --all                            # 全部插件, 共用一个并行池 (16 路并行约 3.5 分钟)
sh check.sh pair ds-harness-remote dsh-remote      # 两个插件: 两种安装次序
sh check.sh sweep                                  # 全部插件各装上卸载一次 (覆盖面普查)
sh check.sh replay witnesses/*.json                # 重放见证 (全部复现时退出码为 1, 有无结论的为 2)
node --no-warnings --import ./register.mjs beyond.mjs [P2]   # 模板之外的序列 (读源码提出), 结果写到 reports/beyond.json
node scan.mjs                                      # 静态扫描: 未注入读取与撞名, 写到 reports/scan.md
node linear.mjs                                    # 逻辑原子性测试的对照组, 写到 reports/linear.md
node --no-warnings --import ./register.mjs linear.mjs --storage 300           # dsh 的 storage-domain 表
CHECK_REAL_DEPS=1 node --no-warnings --import ./register.mjs linear.mjs --credentials 200   # dsh 的 credentials-local
node predict.mjs --check [--without 服务,服务]          # 启动前预测哪些插件会停下及原因, 再装到 Cordis 上对照
```

基线与消融：`CHECK_TEMPLATES=plain,fault,late,restart` 只用其中几个模板产生见证 (默认全用)；`sh ablation.sh <输出目录> [配置...]` 依次跑六个配置 (只装上卸载再装、完整、去掉故障注入、去掉提供者重启、去掉服务晚到、去掉前两者)，跑完后由 `ablation-solo.sh` 把受负载影响的插件 (fiber 停在 LOADING 或有不稳定候选) 单独再跑一次，`node ablation-report.mjs <输出目录>` 按根因去重 (`ablation-defects.json`) 并汇总运行成本，写到 `reports/ablation.md`。要复现基准，`PLUGINS_ROOT` 下每个插件只放基准时的版本，`DSH_ROOT` 指向 dsh 在 `fcc0ad46` 的源码，并用它跑 `setup.sh` (那时 dsh 的 Cordis 的 Core 是上游 rc.11)。

复现论文的全部步骤、预期结果与判定见 [REPRODUCE.md](REPRODUCE.md)。

复现 checker-report 的基准 (2026-12-27 起钉死)：[benchmark.json](benchmark.json) 记下 26 个插件的版本与 npm 的 `dist.integrity` (都与 registry 核对过)、dsh 源码的提交 `fcc0ad462172522aaf5c93a7b2e01f6b9f0b0159`，以及真实宿主 dsh 0.2.2-rc.5 的 lockfile (`real/locks/`，2026-11-24 装的那份)。`sh benchmark-setup.sh <目录>` 按它重建 `<目录>/plugins` (校验不过就失败)、`<目录>/dsh` (git archive) 与 `<目录>/dsh-host` (npm ci)；重建出的插件与当时的基准目录逐字节相同，dsh 源码与 `fcc0ad46` 相同。之后 `sh setup.sh <目录>/dsh`，再 `PLUGINS_ROOT=<目录>/plugins DSH_ROOT=<目录>/dsh sh ablation.sh …`。`.vendor` 换成 `fcc0ad46` 以后 edsl 与 difftest 也跟着用它，做完要重跑 `sh setup.sh` 回到现在的基准 (`9e7a095`)。

落定：每步最多等 `CHECK_SETTLE_MS` (默认 10000) 毫秒让 fiber 走出 LOADING，并等宿主连续 `CHECK_QUIET_POLLS` (默认 3) 轮轮询没有新的调用、登记或 fiber。故障注入按正常运行里那次调用的参数 (路由路径、段名等) 定位，不按第 k 次计数，免得几个子 fiber 并发调用时故障落点随调度变。

并行度默认是 CPU 数的一半，可以用 `CHECK_JOBS` 改。`CHECK_CONTRIB=1` 打开贡献模式 ([../docs/CONTRIB.md](../docs/extensions/CONTRIB.md) 的 E6e)：所有登记都经调用者的 fiber，撞名不抛错而按多重集记下；`CHECK_H1=web|all`、`CHECK_H2=web|all` 把这两项分开打开 (`sh h1h2.sh <输出目录>` 依次跑各种组合)。`sh pairs.sh <输出目录>` 把能运行的插件两两组合，各测两种安装次序。`CHECK_OUT=<目录>` 把见证与报告写到别处，不碰 `witnesses/` 与 `reports/`。转译结果和 dsh 包索引缓存在 `.cache/` 下，删掉即可重建。

第一轮的报告见 [REPORT.md](REPORT.md)，逐插件的细节见 [FINDINGS.md](FINDINGS.md)。在真实的 dsh 宿主上复现见证的工具在 [real/](real/)。

首次运行时 `setup.sh` 把 dsh vendored 的 cordis、cosmokit、schemastery 源码复制到 `.vendor/`，并在
`.vendor/SOURCE` 中记下 dsh 的提交。所以这里说的真实的 Cordis 都是 dsh 的 Cordis (现为 dsh `9e7a095`，Core 是上游
`v4.0.0-rc.12` 加 dsh 的补丁)，不是上游 Cordis。插件从 `PLUGINS_ROOT` (默认 `/mnt/d/dsh-plugins/<名字>/<版本>/package`)
加载，其余 `@deepseek-ai/*` 包从 `DSH_ROOT/packages` (默认 `/mnt/d/deepseek-harness`) 只读加载。

输出：`reports/<插件>.md` 是报告，`witnesses/*.json` 是见证 (场景加期望的差异)。

## 结构

| 文件 | 内容 |
|---|---|
| `lib/exec.mjs` | 在一个新进程里执行一条调用序列，输出各个观察点的快照 |
| `lib/world.mjs` | 账本：宿主桩上的全部登记、调用计数、故障计划 |
| `lib/host.mjs` | dsh 宿主服务的桩：webServer、tools、systemPrompt、settings、credentials、connection、loader，其余服务用通用桩 |
| `lib/host-graph.json` | 真实宿主的服务依赖图 (由 `real/make-graph.mjs` 生成)；桩按它的传递闭包 inject，重启沿依赖级联 |
| `lib/probes.mjs` | 进程级探针 (原型、globalThis、dns、process 监听器、长命句柄、环境变量)；沙箱 (禁网络、子进程、kill、exit) |
| `lib/oracle.mjs` | 判据：恢复 (第 2 层) 与合流 (第 3 层) |
| `lib/scenarios.mjs` | 调用序列的生成，动作与演算规则的对应 |
| `lib/run.mjs` | 并行执行 |
| `hooks.mjs` | 模块解析钩子：dsh 包映射、找不到的包换成吸收型桩、TS 转译 |
| `require-hooks.mjs` | 对 CJS 的 `require` 做同样的事：补丁 `Module._resolveFilename`，桩是 `.cache/require-stubs/` 下的真实文件；dsh 包经一层薄壳给出 tsdown CJS 构建的形状 (只有 default 导出时是 default 本身) |
| `beyond.mjs` | 模板之外的序列：读插件源码提出的组合 (服务交接、故障后重启、连续重启、事件分发、非默认配置)，各带预测与对照，用同一套判据判三次 |
| `scan.mjs` | 静态扫描 (docs/research/effects-coeffects.md 课题 C)：用 TypeScript 解析插件源码，收集 inject、对宿主服务的读取、provide 与字面的登记名，报告未注入读取 (S1) 与跨插件撞名 (R3)，并与审计的 S1 判定逐个比较。结果在 `reports/scan.md`：26 个审计过的插件中 24 个与审计一致，dsh-genui、dsh-image-gen 是误报 (bundle 里 vendored 的 dsh 库代码，或 Vue 组件)；语料内没有撞名 (审计找到的撞名都涉及宿主或语料外的插件)；slots 是扩展点，同一个槽有多个登记是预期的，单列。只认字面的键，是 lint，不是证明 |
| `linear.mjs` | 服务操作的逻辑原子性测试 (DESIGN D6; docs/research/verification.md T3)。D6 把逻辑原子性归结为三条:修改集中在一个同步片段;操作中途不调用会重入并看到中间状态的回调;逆同样如此。测法:并发客户端对带 await 的 key-value 服务发随机的写 (set、unset、update、deleteMany) 与读;提交时同步调用的监听器与 update 的回调里重入读两个键、有时再写,这些操作记进同一段历史;介质随机延迟、随机写失败 (失败的写必须没有效果);用 Wing–Gong 回溯判定整段历史能否线性化。逆在这类服务上就是同一组操作,随第 1、2 条一起测。对照组 (`fixtures/linear/stores.mjs`):先读快照、await、再写回的存储违反第 1 条 (最短违例 5 个操作),批量删除做到一半就通知监听器的存储违反第 2 条 (监听器先读到已删的键、再读到未删的键),按 dsh 纪律排成一条链、先提交后通知的存储 300 段历史全部通过。dsh 真实的服务:`--storage` 测 storage-domain 的表 (`DomainFacility` 打开的 `KvTable`,介质是带延迟与 10% 写失败的内存实现),300 段历史全部可线性化,其中重入 2396 个、失败的写 414 个;`--credentials` 测 credentials-local (监听 `credentials/reference-updated`),200 段历史全部可线性化,重入 1354 个。credentials-local 要真的 `yaml` 与 `chokidar`:装到 `.tools/` (`cd .tools && npm install yaml@2 chokidar@5.0.0`),再设 `CHECK_REAL_DEPS=1`;不设时别的检查照旧用桩。两个服务都把写排成一条跨 await 的链 (D6 不建议的"跨 await 持有的锁"),但链上只等存储介质,监听器又不能等,所以 D6 担心的与生命周期等待的死锁在这里不会出现;这一点测试看不到,是读代码得出的。2026-12-22 加了两个:`--tools` 测 tools 服务 (真实的 `ToolsService` 装在 Cordis 上,根是 `NativeToolRegistry`,写是 add:名字已登记即失败;`tools/change` 的监听器里同步读工具表、有时再登记),300 段历史全部可线性化,重入 1286 个,即 register 与它的 disposer 都在表已一致之后才通知 (第 2 条);`--webserver` 测 webServer 的具名路由 (读经 `readResource`,资源里随机延迟;要真的 `ipaddr.js`、`compression`、`negotiator`,同样装到 `.tools/` 并设 `CHECK_REAL_DEPS=1`),300 段历史全部可线性化,它没有提交时的监听器,第 2 条是空的。读代码另见:具名路由与 upgrade 路由的 disposer 按路径删,不认是不是自己登记的那一条 (`tapIndex` 认),所以同一个 disposer 在别人重新登记同一路径之后再调一次会删掉别人的路由;经 `ctx.effect` 登记时 disposer 只跑一次,到不了这一步,直接调裸 disposer 两次才会。settings 与 config-editor 没测:它们的写经 loader 的 reconcile 与 profile 文件锁,离开真实的 loader 装不起来,拿桩替掉 loader 测的就是桩;读代码:config-editor 的 `edit` 在 `exclusive` (文件锁加 HMR 的 runExclusive) 里读当前值、算出新值、写回,读与写在同一段互斥里,settings 的 `write` 把读改写整个交给它 |
| `predict.mjs` | 启动之前预测哪些插件会停下,并给出原因链 (theories/Predict.v 的 `predict`、Structured.v 的 `blame_chain`)。依赖取插件对象声明的 inject (`lib/declared.mjs` 在子进程里 import 入口读出),提供取声明的 provide (确定) 与源码扫描推出的 provide/set/super (可能有误,如 bundle 里 vendored 的库代码);于是算两个解:只用声明的 (一定运行) 与加上推出的 (可能运行),介于两者之间的报为"取决于推出的提供",并指出靠的是谁。`--check` 再把插件装到真实 Cordis 上 (宿主服务是桩) 对照。结果在 `reports/predict.md`:真实宿主的服务图上,28 个插件中 25 个预测运行;可比的 25 个全部与实际一致,dsh-mnemon 在宿主桩上因配置失败 (不在预测之内),cc-safety-net 不是 Cordis 插件,dsh-archive-manager 加载不了;dsh-codex-ui 预测停下,因为宿主没有 `profileContext`,实际也停在 PENDING。去掉 webServer、llm、agents 的反事实对照同样全部一致 |
| `link/` | 链接期检查 (`OpenWorld.link_checked`)：秩、`Covers`、提供集合两两不相交，装插件时增量检查；读 EDSL 的 `.ast`、`reports/scan.json` 与宿主的服务图，见 [link/README.md](link/README.md) |
| `reach/` | L1 检测、L4 的两个反例与 Fresh 在真实 Cordis 上 (`theories/Reach.v`、`ReachSpawn.v`、`GlitchFresh.v`)，见 [reach/README.md](reach/README.md) |
| `fixtures/` | 自测用的小插件：leaky (故障注入下泄漏)、stale (提供者重启后丢登记) 应被抓到，tidy 应判干净 |

## 动作与观察

| 动作 | 演算规则 |
|---|---|
| `install(p)` | O-Insert |
| `dispose(p)` | O-Dispose |
| `provide(s)` / `withdraw(s)` | 提供者的 O-Insert / O-Dispose |
| `fault(site, k)` | 插件第 k 次调用 site 时抛错，即 apply 在第 k 个 L-Step 处 L-Fail |
| `emit(e)` | 一次分发 |

每个观察点 (`snap`) 记下：

- 宿主桩的登记表 (键、值、属于哪个安装)；
- Cordis 自己的状态 (谁提供了哪个服务、每个事件上监听器的次序、全部 fiber 的状态)；
- 进程级状态；
- 临时 HOME 下的文件。

令牌、fiber 编号不进快照，安装编号是场景里给定的固定名字，所以比较是"重命名意义下"的，对应 `Observe.v` 的 ≃。

## 判据

- **恢复 (第 2 层)**：`dispose` 之后与安装之前比较。分三类：
  - 登记表有残留，记 ✗ (R1/R2)；
  - 进程级改动未恢复，记 ✗ (越出模型的效应或未恢复的全局状态，S3/R4)；
  - credentials、settings 的写入与 HOME 下的文件，只报告 (R4 中有意持久的外部状态)。
- **再装**：卸载后再装一次，与第一次装上比较。
- **故障注入 (R1)**：对插件在 apply 期间调用的每个宿主方法、每个 k，让第 k 次调用抛错，然后卸载，再装一次。
  再装与正常装上不同，说明残留已经影响到下一次加载。
- **服务晚到 (C2)**：每个宿主服务分别在插件之后才出现，落定状态与服务先到时比较。
- **提供者重启 (C2)**：插件装上后，每个宿主服务分别撤走再提供，落定状态与重启前比较。桩的服务实例被卸载时清空它名下的登记表，与真实宿主里新实例从空表开始一致。桩按真实宿主的服务依赖图 (`lib/host-graph.json`) inject，所以撤走一个服务时，依赖它的宿主服务与插件由 Cordis 连带卸载，与真实宿主一致 (例如 `tools` 依赖 `systemPrompt`)。
- **安装次序 (合流)**：两个插件的两种安装次序，落定状态比较 (含服务归属与监听器次序)。

三条防止误报的规则：

- **稳定性**：每个候选见证写入前再判定两次，差异集合三次都相同才保留；不稳定的留在 `.out/unstable/` 备查。
- **落定**：每步之后先走几轮事件循环，再等插件的 fiber 走出 LOADING，每次最多等 10 秒 (`CHECK_SETTLE_MS`)；超时仍在 LOADING 的 fiber 记为卡住，之后不再等它。仍有 fiber 停在 LOADING 时，"再装"与"服务晚到"两类比较判无结论；
  pair 在这种情况下只比较服务归属，因为 `ctx.provide` 先到先得，不依赖异步加载走没走完。
- **新旧实例**：卸载后再装用安装编号 `p2`，比较前把旧实例改名为 `p(旧)`、把 `p2` 改名为 `p`，
  这样旧实例卸载后还占着的东西 (残留路由、仍在监听的事件) 能和新实例的登记分开。

## 宿主桩的保真度

桩只模拟登记语义，照 dsh 源码写，注释给出出处。最要紧的区分是：

- **owned**：宿主经调用者的 `ctx.effect` 登记，卸载调用者时自动撤销。例：`tools.register`、`systemPrompt.section`。
- **bare**：宿主只返回一个裸 disposer，插件不自己登记它的逆就会泄漏。例：`webServer.register`、`webServer.tapIndex`、`settings.configure`。

`connection.rpc.handle` 是 owned，在效应体内用 `owner.webServer.register` 把通道登成一条 webServer 路由。读 `owner.webServer` 要求调用者 inject 了 webServer，否则 Cordis 抛 `without inject`；inject 了的调用者会随 webServer 重启，通道随之重新登记。`connection.fetch.register`、`connection.rpc.intercept` 是普通的 owned。插件常按 `connection.fetch` 在不在选择分支，所以 connection 的桩必须带上 `rpc` 与 `fetch`；第一轮缺了它们，造成 dsh-im 的两个误报。

另外三点照真实 dsh 做：

- 插件装在一个提供 `loader` 的宿主 fiber 下面，因为祖先 fiber 提供的服务不经 inject 也能访问；
- 默认配置为 `{}`；
- 宿主自己的 schemastery 在基线之前就已加载。

没有桩的服务由通用桩顶替：方法调用记为"没有桩的调用"，返回吸收型值。吸收型值的任何取属性、调用、`new` 都返回另一个吸收型值，迭代为空。找不到的第三方包也换成吸收型模块。报告会列出两者。通用桩有一个已知的偏差：它"什么方法都有"，所以按方法是否存在做鸭子类型判断的插件会走到别的分支 (ds-harness-remote 的 settings 就是这样，因此给 settings 写了专门的桩)。

## 沙箱

插件的代码真的会执行，所以每条序列都在单独的进程里跑，且：

- HOME/DSH_HOME 指向临时目录；
- 网络 (fetch、http、https、net、tls) 一律拒绝；
- 子进程 (spawn、exec、execFile、fork 及其同步版本) 不执行，返回一个立即以 ENOENT 失败的伪 ChildProcess；
- `process.kill` 与 `process.exit` 被拦下。

被拦下的调用都记入轨迹。插件若起 worker 线程，线程内不受这些拦截。

## 已知的局限

- 结论相对于桩：凡是只在真实网关、真实账户、真实网络下才走到的路径 (例如 IM 插件在通道连上之后才登记的 `approval/request` 中间件)，checker 走不到。
- `require('x/package.json')` 找不到时照常抛错，不给桩：这几乎总是在探测包在不在。
- 落定的上限是 10 秒：比这更慢的异步加载仍判无结论。上限原为 2 秒，dsh-mobile-plugin 与 dsh-prime-memory 在满载的并行池里要单独重跑；改进落定判据后，共用并行池一遍即得全部 50 个见证。
- 有界：故障点按调用次数穷举 (默认上限 64)，服务晚到只试单个服务，安装次序只试两两。还没有自由搜索 (`explore`) 和最短化，现有的三种场景形状本身已经是最短的。
- 只看宿主端，不看浏览器客户端。
