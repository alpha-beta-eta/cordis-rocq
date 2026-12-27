# vHarness / veriDSH 对照(2026-12-25)

对象:Zhang, Du, Feng, Fu, Xia, Chen,*vHarness: Formally Verifying AI Agent Harnesses via a Microkernel
Architecture*,arXiv 2612.20556v1(2026-12-13),上海交大 IPADS 与华为;代码仓库 github.com/vharness/veriDSH
(本文看的是 `ddbd1481e`,2026-12-24)。机器之心 2026-12-24 的报道只是转述,本文以论文和仓库为准。

问题有两个:它关于 Cordis 的说法站不站得住;它与本仓库的定理、审计结果是什么关系。

## 0. 结论先行

1. **它没有替换 Cordis 的调度。** veriDSH 保留 dsh 带的 Cordis,只在 `Fiber` 旁边挂一张由内核管理的影子表
   (`FiberEffects`):登记清理函数,记录"谁依赖谁"的边,卸载时按内核的次序排空。谁在什么时候加载、
   依赖缺了怎么办,仍由 Cordis 的 TS 代码决定。
2. **"解除了 Cordis 演算的无环假设"指的不是同一件事。** 论文(§6.2、§8)说它的证明覆盖 Cordis 纸面演算的
   全部生命周期、依赖与效应处置规范,并解除了其中未验证的假设(无环、堆隔离)。可是它证的无环是 G3 里的
   **安全不变式**:*处于活动状态*的插件,连同活着的提供者,构成无环图。演算和本仓库用无环,是作为**活性**
   的前提:系统会停下来、停下来时说得出缺哪条依赖(`summary_live`、`Explain.no_silent_failure`)、能卸干净
   (`summary_clean0`)。依赖声明成环时会怎样,vHarness 没有回答。实测 veriDSH 仍和 Cordis 一样
   永远停在 PENDING,不报错,影子图里也没有它们的边(第 2.2 节,2026-12-26 实测)。
3. **G3 与本仓库重合的只有"卸载次序"一块。** "提供者等依赖者停完、清理按逆序排空"对应
   `Ordering.unload_waits`、`provider_outlives`;代号失效的描述符对应 `NoReuse.no_use_after_withdraw`。
   演算的其余承诺(卸掉如同没装过、波及范围 L1、至多重启一次 L4、合流与重启不留痕迹、失败如同没装、
   撞名、说得出原因)不在 G3 之内。论文说"覆盖全部规范",但证明没有公开,无法核对。
4. **它独有的是 harness 层。** G1(工具调用与结果配对)、G2(一次性、绑定轮次与参数的执行凭证)、崩溃日志,
   以及验证到可执行实现、编译成 Wasm 嵌进宿主:这些本仓库都不做,按路线取舍([ROUTES.md](../ROUTES.md))
   实现层的形式化暂时也不做。两边是互补的:它保证运行时不越权、不错配,我们刻画插件组合以后的语义。
5. **它没有触及本仓库审计出的几类问题。** A、A′ 类(先做效应后登记逆)和 C2 类(服务重启后功能静默消失)
   都是插件义务的问题,在内核边界之外;L4 的反例出在 Cordis 调度不耐心,而这部分调度 veriDSH 没有改。
6. **用 Cartwright–Felleisen 的框架读,形状相同,方向相反。** 内核是一个去函数化的程序,每步交出请求与续延的
   句柄,宿主是 Admin;但可信的是程序一侧,Admin 不可信,续延也不交给它。我们的演算走的是原来的方向
   (Admin 可信),而 veriDSH 里真正解释插件效应的 Admin(Cordis 调度)没有被验证(第 6 节)。
7. **我们的 EDSL 在 G3 一侧预先防住了几样 vHarness 防不住的。** 依赖成环在链接期拒绝,"先做效应后登记逆"
   写不出来;过期回调与迟到的获取由运行时处理。G1、G2 不在它的范围内(第 7 节)。用同一把尺子量,两边的缺口方向相反:
   vHarness 证了代码没连到程序,我们证了语义没连到运行时;同一个 JS 堆的问题两边都有(第 7.4 节)。
8. **Rust 内核是会话级的同步状态机**:任务与配额、消息 ID 的配对、一次性凭证、插件的影子表,外加大量只收
   几个比特的小决策函数;不做 I/O,不管插件调度。宿主垫片(1.7 万行 TS)比内核(1.4 万行 Rust)还大(第 8 节)。
9. **我们的 Cordis fork 用了不少同类手法,但方向相反**:fork 直接改 Admin,vHarness 在 Admin 旁边记账。
   epoch 作废旧加载是上游 Cordis 本来就有的;fork 在插入时按声明拒绝成环,补的正是 vHarness 没回答的那一半(第 9 节)。
10. **论文本身说过了头。** 它做的大半是 Cordis 之外的事,把垫片放进 `vendor/cordis/` 才显得像在做 Cordis;公开的只有
    内核二进制和压缩过的垫片,规范与证明都看不到;启动进程那一层靠测试;只证安全不证活性;"避免 52.0%"是论证不是
    复现,63 个场景全是已知故障,没有发现新 bug(第 10 节)。

## 1. 版本

| 对象 | 版本 | 依据 |
|---|---|---|
| 论文评测的 DSH | 0.2.2-rc.1,`66491b05e3`(2026-11-04) | 论文 §6、§7;仓库 `vendor/vharness-dist/THIRD_PARTY_NOTICES.md` |
| 其中的 Cordis | `@deepseek-ai/cordis@4.1.0` | 本地 `D:\deepseek-harness` 在 `66491b05e3` 上的 `vendor/cordis/package.json` |
| 仓库当前的 DSH | 已合并 v0.3.0-rc.3(`3a9a8fa33`,2026-12-18),发布 rc.4 | `git log -- vendor/cordis` |
| 仓库当前的 Cordis | `@deepseek-ai/cordis@4.2.1`,dsh-4.2 一代 | 同上;已在 `edsl/runtime/cordis-versions.js` 的版本表里 |
| 内核 | Rust 1.97.1,Verus 0.2026.08.23.fbbbbcf,wasm32,240 571 字节 | `vendor/vharness-dist/sdk/dsh/wasm-manifest.json` |

本仓库的审计跑在 dsh 0.2.2-rc.5 上,L4 反例跑在 dsh `fcc0ad4` 上。`fcc0ad4` 是 0.2.2-rc.1 合回 master 的合并
提交,与论文的基线同一天,Cordis 代码相同。上游 #305 一类的漏洞在 dsh 由 `c5b1a79`(2026-07-12)修复,
早于论文基线。

**仓库没有 Rust/Verus 源码。** 只有编译好的 `vh_dsh_wasm.wasm` 和压缩过的 JS 适配层
(`vendor/vharness-dist/adapters/*.min.js`);`vendor/cordis/src/verified/` 等生成文件在 `.gitignore` 里。
论文说源码"随论文发表时公开"。因此本文关于证明内容的一切说法,都只能依据论文的叙述。

## 2. 它关于 Cordis 的说法

### 2.1 论文原话

- §2.2:"even Cordis's formal calculus [50] suffered reentrant publication and reload races in its shared-heap
  TypeScript runtime." 出问题的是运行时,不是演算;这句措辞混了两者。
- §6.2:"our Verus proofs over vHarness and veriDSH cover all lifecycle, dependency, and effect-disposal
  specifications formalized in Cordis's pen-and-paper calculus [50], while discharging its unverified assumptions
  (e.g., assumed acyclicity and heap isolation)".
- §8:"Cordis's pen-and-paper plugin calculus [50] assumes acyclic graphs externally without shared-heap
  isolation. vHarness inverts this boundary by ... dynamically rejecting plugin cycles".

[50] 是 Shi, Zhang, Cui,*A programming paradigm for spatiotemporal composability*,2026。

### 2.2 仓库里实际怎么接

veriDSH 对 `vendor/cordis` 的改动是 8 个文件,+195/−32(对 `87df421be` 比较)。`fiber.ts` 的要点:

- `_disposables` 从 `DisposableList` 换成 `FiberEffects`,每个 fiber 在内核里有一个 owner;
- `_reload()` 进入时调用 `this._disposables.start(providers)`,`providers` 取自 `this.committed`,
  即这次加载绑定到的服务的 fiber;
- `_unload()` 先 `withdraw()`,再照旧等依赖者释放(`this._release`),然后经内核 `drain` 清理;
- 状态变为 ACTIVE 时调用 `active()`。

适配层里 `start(e)` 就是 `command(141, [owner, ...providers 的 owner])`,在内核里给这个 owner 加上
指向提供者的边。

据此推断:边只在 `_reload` 时加入,而 Cordis 只对依赖已经齐全的 fiber 调用 `_reload`,所以新加入的边
总是指向已经活动的提供者。影子图无环是按构造成立的,G3 的无环不变式也就不难证。声明成环的插件根本
走不到 `_reload`,影子图里没有它们的边,于是照旧停在 PENDING,不报错。README 说的"The kernel rejects
dependency cycles",拒绝的只是想加进影子图的环。Cordis 4 已经删掉了可选 inject,`ctx.get` 也不留下
committed 的边,所以要让影子图出现环,只能在 B 依赖 A 的服务时让 A 重新加载而 B 不卸,这条路走不通。

**实测(2026-12-26)。** 在 `ddbd1481e` 上用仓库自己的 `scripts/sedsh/prepare.mjs` 装好适配器与 wasm
(内核 SHA-256 `4103c792…`,与清单一致),只取 `vendor/cordis`、`vendor/cosmokit`、`vendor/vharness-dist`,
在 WSL 的 Node 22.22.1 下用 esbuild 转译 TS 运行。每个场景新建一个 `Context`,插件在 `apply` 里
`ctx.provide` 自己的服务,等 100 ms 后读 `fiber.state`;另外包住 `vh_dsh_execute` 数内核调用,包住
`FiberEffects.prototype.start`(即 `command(141, …)`,加边)数加边次数。

| 场景 | 结果 | 内核调用 | `start` 次数 | 报错 |
|---|---|---|---|---|
| 对照:A 提供 `a`;B inject `a`、提供 `b` | 都 ACTIVE | 133 | 3(根、A、B) | 无 |
| 互相 inject:A inject `b`、提供 `a`;B 反之 | 都 PENDING | 117 | 1(只有根) | 无 |
| 自环:A inject `a`、提供 `a` | PENDING | 114 | 1(只有根) | 无 |

卸载根 fiber 后三组都变为 DISPOSED,不报错。同一脚本跑在 veriDSH 分叉点 `87df421be` 的 Cordis 上
(不含内核接线,`package.json` 写 4.2.0-alpha.4,源码即 veriDSH 的 Cordis 去掉第 2.2 节那 7 个文件的改动),
三组状态完全相同,内核调用为 0。

结论:推断成立。内核参与了(成环时也有上百次调用,用于建 fiber 的账),但成环的插件从没加边,
内核既不拒绝也不报告;行为与不带内核的 Cordis 一样,永远 PENDING。

### 2.3 无环在两边的角色

| | 演算 / 本仓库 | vHarness G3 |
|---|---|---|
| 无环的对象 | 声明的依赖(`Above` 良基,或整张表有秩) | 活动插件与活着的提供者 |
| 角色 | 前提 | 结论(不变式) |
| 用来证什么 | 活性:会停下来(`summary_live`)、停下来时说得出原因(`no_silent_failure`)、能卸干净(`summary_clean0`) | 安全:卸载不打断还在用的依赖者 |
| 成环时 | 定理不适用;Cordis 永远 PENDING、不报错,已列为"Cordis 现在"的缺陷 | 环进不了影子图;论文没说成环的声明怎么处理,实测同样永远 PENDING、不报错(第 2.2 节) |

所以"解除了无环假设"并不成立:演算要无环,是因为没有它活性就是假的,任何实现都绕不过去;能做的只是
在装入时检查并报告。vHarness 证的是另一条性质。

## 3. 定理对照

左列是 G1–G3 与 §5.3 的端到端性质,右列是本仓库最接近的结论([PROMISES.md](../PROMISES.md))。

| vHarness | 本仓库 | 关系 |
|---|---|---|
| G3:处置等依赖者停完、清理按逆序完成 | `Ordering.unload_waits`、`provider_outlives` | 同一条性质;他们证在实现上,我们证在演算上 |
| G3:排空必然结束(每步减少依赖者或待清理项) | `summary_clean0` 的卸载部分 | 他们只证排空这一段会终止 |
| G3:3、4 步的重新激活迹存在,PENDING / Disposed 能回到 Active | `Explain.recover_visible`、`recover_auto` | 他们给的是存在性的例子,我们给的是"落定时运行当且仅当键都有人提供" |
| 代号检查的描述符,用过即作废 | `NoReuse.no_use_after_withdraw`;EDSL 的 `seal` | 同一思路 |
| G3:独占租约只有一个持有者,换代要先释放 | EDSL `resource` 原语;`errors/theories/Resource.v` | 近似;我们没有"独占"这一档 |
| 超时的处置函数把资源隔离起来(D1) | `errors/theories/Resource.v`:释放失败记为泄漏,不静默丢失 | 近似 |
| G1、G2、崩溃日志、CAS 文件编辑 | — | 不在演算范围内 |
| — | 卸掉如同没装过(`summary_recovery`) | G3 不涉及服务状态 |
| — | 波及范围 L1、至多重启一次 L4 | G3 不涉及谁跟着重启 |
| — | 合流、重启不留痕迹、装的顺序无关 | 不涉及 |
| — | 失败如同没装、撞名的处理、说得出原因 | 不涉及 |

方法上,他们按 committed / in-flight 拆分状态,用轮次号把过期回调变成无操作(Definition 2),再对调用序列
做归纳得到迹包含。这与我们的 `Unloading` 中间态和 episode 的划分([close-reading-a/](close-reading-a/README.md)
P2)是同一类问题的不同切法:他们只要过期的回调不起作用,我们还要中途的读者看到一致的快照(`glitch_free`)。

## 4. 与本仓库审计结果的关系

- **A、A′ 类**(插件先做效应、后登记逆,撞名时泄漏;正常卸载残留路由):内核只管登记过的清理函数按什么
  次序执行,不管插件有没有登记、登记得对不对,所以这两类不在它的保证之内。
- **C2 类**(服务重启后功能静默消失):这是服务语义与插件义务的问题,不在 G1–G3 之内。
- **实测(2026-12-26)。** 用 checker(`checker/`,已封存但可运行)把 `witnesses/` 的 50 个见证在三份 Cordis 上
  各重放一遍:checker 默认的 dsh `9e7a095`;veriDSH(`CORDIS_ENTRY` 指向第 2.2 节装好内核的 `vendor/cordis`);
  不带内核的分叉点 `87df421be`。宿主仍是 checker 的桩,插件取基准版本(`PLUGINS_ROOT` 每个插件只链接审计时的
  那一版)。用 `NODE_OPTIONS` 注入计数器确认 veriDSH 一轮的 91 个执行子进程都实例化了内核,每个调用
  1 184–3 086 次。

  | | dsh `9e7a095` | veriDSH | `87df421be` |
  |---|---|---|---|
  | 复现 | 46 | 46 | 46 |
  | 未复现 | 4 | 4 | 4 |

  三份逐个见证结论相同。按类看:A 类(whale-widget、dshmarket、dsh-remote、connect-workbuddy、free-search、
  qqbot、windows-mcp 的路由中途抛错,以及 mobile-plugin 的两个)、A′ 类(windows-mcp、mobile-plugin 的
  正常卸载残留)、C2 类(token-diet 的晚到与重启、dsh-remote 的 `skills` 晚到、free-search 与 dshmarket、
  mobile-plugin 的重启)在 veriDSH 上全部复现。未复现的 4 个(ds-harness-remote 的晚到与重启、它与
  dsh-remote 的 pair、dsh-ops 的提示段故障)在三份上都不复现,是 checker 环境自审计以来的漂移,与内核无关,
  原因没有查。

  所以上面两条读代码的判断成立:A、A′ 的漏登记发生在内核看不见的地方(插件丢弃了裸 disposer,或在登记逆之前
  抛错),C2 是插件只在 apply 时读一次服务。veriDSH 的内核对它们没有作用。注意这里只换了 Cordis:veriDSH
  自己的宿主服务(例如它是否改了 `webServer.register` 的语义)不在测试之内,checker 用的是自己的宿主桩。
- **L4 反例**(含 spawn 时有插件重启不止一次):出在 Cordis 调度不耐心。2026-12-26 把 `checker/reach/` 的
  两个脚本原样跑在 veriDSH 上(环境同第 2.2 节的实测,`'cordis'` 指向装好内核的 `vendor/cordis`),
  对照组是分叉点 `87df421be` 不带内核的 Cordis:

  | 脚本 | veriDSH | `87df421be` |
  |---|---|---|
  | `twice`(A spawn G、P 后失败;Y 依赖 G 的 `j`,等一会儿 spawn P;D 依赖 `k`) | D 开始 **1** 次 | 2 次 |
  | `twice_rank`(重启 X、插入 D;R 卸载要 50 ms) | D 开始 **2** 次 | 2 次 |

  `twice` 换了 6 组延迟(`DELAY_A` 0–100 ms,`DELAY_Y` 10–300 ms),两边结果都不变。

  `twice` 在 veriDSH 上只开始一次,原因不在调度:A 失败后 G 要撤下,Y 作为 G 的依赖者先进入卸载,`_unload`
  开头的 `withdraw()` 把 Y 在内核里标成已撤下;Y 的 apply 还在 `sleep`,醒来调用 `ctx.plugin(P)` 时,给 Y 登记
  子 fiber 被内核拒绝,同步抛出 `DSH Wasm operation 133 returned status 4`。这个异常落在正在卸载的 Y 的
  apply 里,没有人看见;P 不启动,D 也就不重新开始。不带内核的 Cordis 照样让 P 在将死的 Y 下面启动,D 开始
  第二次,随即和 P 一起被拆掉。也就是说,veriDSH 的"撤下以后不许再登记效应"恰好堵住了 `twice` 这条路,
  靠的是拒绝、而且是静默的拒绝,不是耐心调度。`twice_rank` 不经过已撤下的 fiber,问题出在调度本身,
  veriDSH 没有改调度,照旧复现。按 PROMISES.md 的 `reach_L4` 一行,含 spawn 的情形仍要求耐心调度,
  veriDSH 不满足。
- **#305 一类**(依赖者清理还在途,提供者就关了服务):在论文基线上已由 `c5b1a79` 修好。veriDSH 把这条
  次序交给内核来保证,是一个独立的第二道保障。

"846 个历史状态类 bug 中架构上避免 52.0%"的统计,口径是 Pi 与 DSH 核心文件的修复提交(§2.2),不是插件。
这与本仓库审计的对象(第三方插件守不守约)是两回事;评论区说它"没验证出新问题",就这个口径而言属实:
论文只复现已知故障(63 个场景),没有报告新发现的 bug。

## 5. 可以借用的

- **一次性凭证绑定参数字节。** 我们的服务操作没有"批准以后才执行"这一步;若以后要讲权威上界
  ([literature-properties.md](literature-properties.md) 列为"已由现有定理蕴含,只差写成推论"),
  ActionCap 的写法是现成的参照。
- **影子表的接法。** 不改 Cordis 调度、只在 `_reload` / `_unload` 处挂钩子,这和我们 EDSL 运行时的适配层
  是同一种做法。它的钩子位置(`start` 在 `_reload` 开头、`withdraw` 在 `_unload` 开头)可以和
  `edsl/FREER.md` 里的接入点逐个对一遍。
- **影子表与 Cordis 不一致时怎么办。** 他们的端到端定理以 13 条适配规则为前提,由静态分析和故障注入检查,
  并没有证明;Cordis 自己的状态与影子表的一致性就落在这些规则里。我们的 checker 对照真实 Cordis 的做法
  ([verification.md](verification.md))可以直接拿来测这一点。

## 6. 用 Cartwright–Felleisen 的框架来读

Cartwright 与 Felleisen《Extensible Denotational Language Specifications》的框架,本仓库已有对照笔记
([DIRECT-SEMANTICS.md](../calculus/DIRECT-SEMANTICS.md)):计算是值,或一条动作加上挂起的其余计算
(`C = Val v | FX k a`),所有动作上交到顶层的 Admin,由它维护资源并回答。Kiselyov 一系的 extensible effects
沿用这条线,把处理器称作回答请求的 authority。

### 6.1 形状相同

vHarness 的内核正是这个形状,论文自己的用词也是如此:

- 每次内核调用"跑到完成,返回下一步外部动作"(§4.1 的 request–action model)。返回的 `RunHook(s, h_i)`、
  `Issued(cap)` 就是 `FX k a` 里的 `a`。
- 挂起的工具调用放在"private continuation slots"里(§1、§4.1),对应 `k`。§5.3 说用整数下标的 arena 记录
  代替高阶回调闭包,以便 SMT 求解,这就是去函数化:`k` 不是闭包,而是内核表里的一行加一个句柄。
- 宿主执行 I/O,再调用 `settle_hook`、`settle_tool` 把结果送回,相当于 Admin 回答请求后恢复 `k`。
- 端到端定理对抽象的宿主模型成立(`Σsys = H ∥ AbsEndpoint ∥ W`,§5.3),相当于程序的指称不依赖 Admin 的
  具体实现,只依赖它守的规矩。

### 6.2 方向相反

有三处与原框架相反,vHarness 的技术难点恰好都在这三处。

1. **信任。** 原框架里 Admin 可信,资源(如 store)由它持有。vHarness 反过来:状态和权限都在程序一侧(内核),
   Admin(宿主)不可信。所以内核要提防 Admin 出错,13 条适配规则(§5.3)就是对 Admin 的假设,
   而且这些假设只经过静态分析和故障注入检查,没有证明。
2. **续延归谁。** 原框架把 `k` 交给 Admin,由它决定何时恢复、恢复几次。vHarness 只给带代号的句柄:
   ActionCap 是只能恢复一次、并且绑定了参数字节的续延;epoch 推进时,取消之前捕获的续延全部作废。
   用效应处理器的话说,这是内核持有、一次性、可撤销的续延。G1、G2 本质上都是在约束 Admin 怎么用续延:
   G1 要求每个续延最终恰好被回答一次(结果或取消标记),G2 要求只恢复仍然有效、参数未被改动的续延。
3. **可扩展性在哪里。** 原框架可扩展的是语言:加一种新效应,不必改已有的指称。vHarness 加一种新动作要改内核、
   补证明;能自由扩展的是宿主一侧的生态(UI、模型接入、插件),而那一侧不在证明之内。共享内核加
   veriPi / veriDSH 专用内核的拆分(§4.3)是在内核内部复用证明,不是原框架意义上的可扩展。

### 6.3 对 Cordis 的意义

按 [effects-coeffects.md](effects-coeffects.md),我们的 `Prog` 是操作签名上的自由单子,`Bridge.denote` 和 EDSL
的各个解释是处理器;按 DIRECT-SEMANTICS.md 第 2 节,`step` 就是 Admin。也就是说,插件是程序,Cordis 运行时是
Admin,演算是这个 Admin 的规范,走的是原框架的方向:Admin 可信,程序(第三方插件)不可信,插件要守的规矩写在
[CONTRACT.md](../CONTRACT.md) 里。

放到这张图上,第 2 节的结论更清楚了。在 veriDSH 里,插件与 Cordis 调度(真正解释插件效应的 Admin)都在不可信的
一侧,被验证的内核只是 Admin 旁边的一本账:它记下 Admin 做过的决定(哪个 fiber 依赖谁、登记了哪些清理),
并在卸载时按账本的次序执行。所以 G3 讲得到卸载次序和活动图无环,讲不到"卸掉如同没装过"、合流、波及范围
这些语义层面的性质:那些性质说的是 Admin 怎样回答请求,而 Admin 本身不在他们的证明之内。

两边可以叠起来:harness 层(会话、工具执行)用 vHarness 的方向,可信的程序加不可信的 Admin;插件层用原框架的
方向,可信的 Admin(演算规定的运行时)加不可信的插件。验证插件层的 Admin,正是 [verification.md](verification.md)
讲的"证明真实 Cordis 精化演算",按 [ROUTES.md](../ROUTES.md) 目前不做。

## 7. 我们的 EDSL 预先防住了什么

EDSL([EDSL.md](../../edsl/EDSL.md)、[FREER.md](../../edsl/FREER.md))防住的只在 G3 一块,即插件生命周期;
G1、G2 管的是会话与工具审批,它碰不到。防的方式也不同:vHarness 由内核在运行时拦截,不管插件怎么写;
EDSL 让插件按构造守约,好让演算的定理适用。按第 6 节的说法,前者约束 Admin,后者约束程序。

### 7.1 防住的

| 问题 | vHarness | EDSL | 出处 |
|---|---|---|---|
| 依赖声明成环 | 环进不了影子图;成环的声明实测永远 PENDING,不报错 | **链接期拒绝**:契约证书的 B/L2 对整张组件表查依赖与 spawn 有没有环,有环即 ✗;处理器发出事件绕成的环也查。正是 vHarness 没有回答的那一半(第 2.3 节) | EDSL.md 第 5、15.1、18.1 节 |
| 清理函数漏登记或登记晚了(审计的 A、A′ 类) | 内核只管已登记的清理按什么次序执行 | **按构造**:效应与它的逆一起入栈(R1、R2),`on`、`each` 编译成子 fiber,写不出"先做效应、后登记逆"的程序 | EDSL.md 第 5、15.1 节 |
| 用到已处置的提供者(论文图 3c) | 等依赖者停完再处置;描述符带代号 | put 与 provide 的值里的函数都包上 `seal`,撤销时作废,再调用即抛 `revoked`;资源句柄随资源释放作废,闭包总在资源之前作废 | EDSL.md 第 5.2 节 |
| 过期的回调仍在执行 | epoch 推进后旧回调成为无操作 | `voidOnLeave`(默认打开):反应者离开 Active 时,已投递、还没开始的事件作废。300 个随机次序里,不作废时 220 个在卸载期间开始了处理器,作废时一个也没有 | EDSL.md 第 18.1、18.3 节 |
| 被放弃的加载,异步获取迟到 | 同上 | 被放弃的加载先收尾:在途的获取落地,进这次加载的撤销栈,由卸载按后进先出释放,程序不再往下走(fork 核心 `4.0.0-rc.16+fork.8` 的 `Load.settling` 与 freer 的 `acquire`) | FREER.md 第 34.8、35 节 |
| 重启不止一次(L4) | 不改调度;`twice` 因"撤下后不许登记效应"被静默挡住,`twice_rank` 照旧复现(第 4 节) | rt.js 默认耐心调度;适配层有闸门,默认关着 | EDSL.md 第 16 节 |

### 7.2 要打折扣的地方

- **只覆盖 EDSL 写的插件。** 与手写 JS 插件混装时,环检查与耐心调度都只管 EDSL 的部分。
- **载荷靠纪律。** lint、模块闸门、可选的 SES,证书上记 △。闭包运行时做什么、卸载后它发起的异步工作停不停,
  演算不管(EDSL.md 第 5.2 节的表)。所以图 3c 那种"工具调用执行到一半,提供者被重载",EDSL 保证的是这次调用
  失败(`revoked`),调用期获取的资源由 `calls` 作用域释放;它不让提供者等这次调用结束,vHarness 会等。
- **后两行靠的是运行时,不是语言。** 34.8 的泄漏是对拍查出来的,修在适配层。freer 包原先也有一处:被放弃的
  加载要到下一个效应才停,两者之间程序照样往下走(FREER.md 第 33.7 节,已在 fork `23f5bff` 修掉,见第 9.3 节)。

### 7.3 管不到的

G1(工具调用与结果配对)、G2(批准后执行、一次性凭证、配额)。EDSL 里离它们最近的是 `seal`:插件卸载后,
它登记的工具闭包调不到。但撤销以插件为单位,不以轮次为单位,Ctrl-C 不会让任何东西作废。

### 7.4 用同一把尺子量两边(2026-12-28 补)

前三小节逐条对照 G3。这里换一个层次:第 10 节检验 vHarness 时问的其实是四个问题(证明对象、规约、假设、能否复核),
拿它们同样问 EDSL。结论是两边的缺口方向相反:vHarness 证的是代码,没有连到程序;我们证的是语义,没有连到运行时。

| | vHarness | EDSL |
|---|---|---|
| 证明对象 | 1.4 万行 Rust 内核,即实现本身 | Rocq 里的演算,即模型;插件按构造落在定理前提之内 |
| 约束谁 | Admin(宿主一侧):插件怎么写都在运行时拦截 | 程序一侧:违约的形状写不出来 |
| 量词 | 任意宿主请求序列下内核状态不变坏,宿主写坏了也成立 | 任意调度下结果相同(合流);任意满足前提的组合,总结定理成立 |
| 性质种类 | 只有安全 | 另有活性与组合性质:`summary_live`、`summary_recovery`、L1、L4 |
| 覆盖 | G1、G2、G3 | 只有 G3 |
| 撤销单位 | 轮次(epoch),Ctrl-C 作废授权 | 插件(`seal`),Ctrl-C 不作废任何东西 |
| 能否复核 | 源码与规范私有,只能核对二进制哈希(10.2) | 仓库公开,Rocq 证明可重跑,每条引理查过 `Print Assumptions`(`d6e7f84`) |

**可信基的形状对称。** vHarness:已证的 Rust 经 rustc→wasm 与 ABI 包装到二进制,再经 13 条只有测试的适配规则
到真实垫片。EDSL:已证的演算经"初始 AST 与 `Prog` 一一对应"(只在设计上成立,EDSL.md 13.1)到前端,
经分析器(保守近似,论证是文字的)到证书,经只与抽取的 `step` 对拍的 `rt.js` 到运行时,经 lint、闸门、SES(△)
到载荷。EDSL.md 第 15 节自己写着证书"是自动算出的,不是机械化验证的"。rt.js 加生成器,在我们这边的位置
相当于 vHarness 的垫片;区别是我们的缺口写在文档里、有对拍与反例测试,它的垫片只发了压缩版。

**同一个 JS 堆的问题两边都有。** veriDSH 的插件能直接 `import 'node:child_process'` 绕过四个关口;EDSL 的载荷
`(js "...")` 同样能 `require('node:fs')`。S3 在每份证书上都是 △,EDSL.md 13.2 明说闸门"不是安全边界"。
这一点上谁也不比谁强。

**失败与残余。**

| | vHarness | EDSL |
|---|---|---|
| 逆何时登记 | 内核只排已登记清理的次序 | 效应与逆一起入栈(R1、R2),"先做效应后登记逆"写不出来 |
| 清理失败 | D1:超时后隔离资源 | `errors/theories/Resource.v`:受管状态照常撤销,外部资源记为泄漏;核心定理在 S 上照样成立,没有静默泄漏(`rinv_reachable`、`all_unloaded`) |
| 中途打断 | 补 tombstone;写的是"已取消"还是"结果未知",论文没说 | 调用抛 `revoked`,调用期获取的资源由 `calls` 释放,不等调用结束 |
| 对外部世界的承诺 | 只对模型 W 成立 | 恢复精确延伸到外部,前提是 `release` 真是 `acquire` 的逆(载荷义务) |

两边撞的是同一堵墙:都能保证失败有记录、不静默,都保证不了清理成功。EDSL 多出的一点是"该清理什么"按构造已知。

**拿 EDSL 作参照时要带上的限定:** 证书未机械化;AST 到 `Prog` 没有机械化的桥;rt.js 只有对拍;载荷越界只靠纪律;
只覆盖 EDSL 写的插件。不带上这些,第 10 节对 vHarness 的要求就成了双重标准。

## 8. Rust 内核到底处理什么

一句话:每个会话一份、不做 I/O、不碰正文的同步状态机。宿主每完成一件外部的事调用它一次,它改自己私有的表,
回答下一步可以做什么、不许做什么。以下 8.1–8.3 依据论文 §3–§6,8.4 依据仓库 `ddbd1481e` 的适配层。

### 8.1 持有的状态

四块都放在 Wasm 私有内存里,对外只给带代号的整数描述符(8 位代号,用满 255 次就永久退役,不回绕):

- **AgentTask**(类比进程):一次运行或一个子代理。记阶段、epoch,以及五个维度的配额(轮数、token、费用、
  调用次数、子任务数)。DSH 的脚本 worker 建成子任务,共用父任务的配额树;父任务取消,子任务的凭证一并作废。
- **ContextSpace**(类比地址空间):只存消息 ID,不存正文。历史只追加,另有一份"当前提示视图",分支切换与
  压缩只改视图。调用与结果的配对、取消时补取消标记都在这里。
- **ActionCap**(类比文件描述符、能力):执行一次工具调用的凭证,绑定 epoch 与最终的参数字节,用一次即作废。
- **ExtensionDomain**(类比内核模块表):在 veriDSH 里就是第 2.2 节的影子表。依赖边、清理函数、独占租约;
  每条 hook 流水线开始时固定一份处理器快照;热重载先在影子表里准备,再切换;卸载时按逆序排空清理,
  超时的处置函数把资源隔离(D1)。

### 8.2 做的判断

- **准入工具调用**(`begin_admit`):检查模型的流是否正常结束,按预编译的平表校验 JSON schema、检查路径规则,
  挂起一个续延槽,返回 `RunHook`,让宿主去跑 hook。
- **推进 hook**(`settle_hook`):每个 hook 的 Allow、Rewrite、Deny 送回来推进一步;全部通过后预留配额,签发 ActionCap。
- **兑现凭证**(`claim_cap`):宿主在启动子进程之前兑现,epoch 与参数字节都对上才放行。
- **收结果与取消**(`settle_tool`、`cancel_task`):过期 epoch 的结果丢弃;取消时推进 epoch,补取消标记。
- **插话**(`queue_steer`):排队,等这一批工具都结束再并进上下文。
- **文件编辑**(`apply_edit`):宿主按启发式找候选字节区间,内核核对精确匹配,在私有缓冲区里拼接。落盘由宿主做:
  临时文件、`fdatasync`、按 (inode, SHA-256) 复查后原子 rename(D3)。
- **日志**:在不可逆的步骤之前写带长度与校验和的帧;崩溃后截掉坏尾、重放,并推进 epoch(D2)。

### 8.3 不做的

不做 I/O:不调用模型、不跑 hook 或插件代码、不启动子进程。不碰消息正文,不做模糊搜索。插件什么时候加载
也不归它管,那仍是 Cordis 的 TS 调度(第 2.2 节)。

### 8.4 仓库里看到的另一面

当前的适配层有 55 个模块、267 个导出函数。按 `.d.ts` 的参数类型数,约 95 个的参数全是布尔值或数字
(含 `bigint`,允许 `| undefined`),例如
`dshPackageSucceeded(exitCode, timedOut, cancelled)`、`planDshPermissionChange(identity, mode, policy)`:
把几个比特打包成一条内核命令(如 `command(223, …)`),内核回答一个决定。

也就是说,除了 8.1、8.2 那几块有实质内容的状态机,内核里还有大量很小的决策函数。它们的输入由未验证的 TS
算好交进来;证明能保证"给定这些比特,决定合乎规范",每个比特代表什么则由垫片决定。这与两个数字一致:
宿主垫片 17 315 行 TS,比被验证的 14 320 行 Rust 还多;"1.4 万行全部验证"里有相当一部分是这类薄判断,
不是 8.1 那几块有分量的不变式。以上是当前仓库版本的情况,内核源码没有公开,内部实现无法核对。

## 9. 与我们的 Cordis fork 的相似之处

对象:私有 fork `alpha-beta-eta/cordis` 的 `main`(`82c36b2`,核心 `4.0.0-rc.16+fork.7`,上游镜像到 `8dece7f`),
清单见 fork 的 `FORK.md` 与 [FREER.md](../../edsl/FREER.md) 第 33 节。

### 9.1 根本区别

两者想解决的是同一类问题:异步交错下,插件生命周期不出错。做法相反:

- **vHarness 不改 Admin,在旁边记账。** Cordis 的语义原样保留,内核在影子表里跟着记,在几个咽喉点拦截。
  保证来自 Verus 对内核的证明,加上对垫片的 13 条假设。
- **fork 直接改 Admin。** 演算要的语义写进 Cordis 核心和包里,仍在共享堆上的 JS 中运行,没有隔离。
  保证来自演算的定理,实现与演算之间靠对拍(difftest),没有精化证明。

按第 6 节的说法,fork 是把 Admin 改得合乎规范;vHarness 是在不可信的 Admin 旁边放一个可信的账本。

### 9.2 机制对照

| vHarness / veriDSH | fork | 出处 | 关系 |
|---|---|---|---|
| ExtensionDomain 拒绝成环 | 插入声明了 `provide` 的组件时,沿 `inject` 找环,成环即抛 `dependency cycle` | `feat/declared-provisions`(`aa8a92a`),`reflect.ts` 的 `_claim`、`_findCycle` | fork 查的是**声明**的依赖,在插入时报错;veriDSH 的影子图按构造无环,成环的声明仍停在 PENDING(第 2.2 节)。fork 这一侧正是演算要的那种无环。局限:只有声明了 `provide` 的组件进得了这张图,运行中动态 provide 的看不见 |
| AgentTask 的 epoch;过期的 `settle_tool` 成为无操作 | 上游 Cordis 本来就有 `_runner.epoch`,重新加载时递增,旧的加载按 epoch 判定作废;fork 把它公开成加载句柄的 `current`,`@cordisjs/freer` 的被放弃的加载在下一个 `await` 处停下 | 上游 `8dece7f` 的 `fiber.ts`;fork `3219692` 的 `Load` | **同一个手法,Cordis 早已在加载这一粒度上用着**。vHarness 把它搬到轮次、工具调用这一粒度 |
| Definition 2 第 (2) 条:来源过期的结果不改状态 | 依赖中途换掉以后,作废的加载出错不记失败 | `fix/superseded-load-binding`(`8c64241`);`errors/Superseded.sfail_current` | 同一条性质在失败上的版本 |
| 过期回调丢弃 | 不再 live 的 fiber 挂的监听器收不到事件 | `fix/skip-hooks-of-inactive-fibers`(`f99ab14`;线性 main 上是 `5f4539d`) | 对事件的过期判定 |
| 描述符带 8 位代号,换代即作废 | `fiber.version(name)`:依赖在这次执行里绑定的实现的不透明版本,换了实现就变 | `3219692` | 都是"不透明的版本号,变了就说明旧的引用过期"。fork 只用它判断是否要回卷,不用它拒绝调用;拒绝调用在 EDSL 一侧由 `seal` 做(第 7 节) |
| 重新启用要等上一代完全排空 | 与正在处置的旧实例撞名时排队等待,不失败;绑定在加载收尾前撤走就重新加载 | `feat/queue-retiring-provider`(`46ea981`,上游 #358);`errors/Queue.q358_obs` | 很接近。veriDSH 按"代"排空,fork 按服务名排队 |
| 热重载失败时干净回退 | `replace(..., { rollback: true })`:新版本没到 ACTIVE 就退回旧版本,hmr 用它 | `feat/upgrade-rollback`(`0e0ddc2`);`Ext/Reload.upgrade_rollback` | 同一个目标。veriDSH 先在影子表里准备再切换,fork 先试新版本、失败再退回 |
| 处置等依赖者停完,清理按逆序 | 卸载时 provide 的逆等子 fiber 处置完;`serial: true` 时逐个撤销,后登记的先撤;setup 期间登记的效应属于外层效应,随它撤销 | `fix/wait-children-reading-ancestor-provision`;`23f5bff`;`52f2a7e`;`Ordering.unload_waits` | 同一条性质。fork 还把嵌套效应的归属定了下来,veriDSH 没有这一层 |
| 超时的处置函数把资源隔离(D1) | `fiber.resource` 的 `leak` 事件;释放失败记为泄漏 | `feat/resources-and-external`;`errors/theories/Resource.v` | 近似:都承认释放可能失败,都不静默丢失 |
| 每个会话串行执行控制转移("大内核锁",§3.3) | `patient: true`:别的 fiber 都不在加载、卸载时才开始 | `feat/patient-scheduling`(`9a61c11`);`ReachPatient.reach_L4_patient` | 都靠串行化换性质,粒度不同:vHarness 串行化每次内核调用,fork 串行化加载的开始,换来 L4 |
| 外部资源自己结束 | `hold` / `resource` 的 `end(reason)`:加载中在下一个效应处失败,活着的经 `fiber.fail` 失败 | `ac9ba90` | vHarness 不涉及(它的资源是会话配额与租约) |
| G1、G2、崩溃日志 | — | — | fork 不涉及 |

### 9.3 能互相借的

- **freer 程序上,fork 已经做到了 vHarness 的"过期回调成为无操作"。** `@cordisjs/freer` 的运行循环在每一步
  `await` 回来之后、调用程序的 `next` 之前查 `alive()`(这次运行还是 fiber 当前的运行,且 `load.current`);
  不是就返回,续延不再调用(`packages/freer/src/index.ts` 的 `Run.main`,fork `23f5bff`)。JS 是单线程的,
  放弃只能发生在某个 `await` 期间,所以被放弃的加载最多跑完当时在途的那一步,结果丢弃,与 vHarness 丢弃过期的
  `settle_tool` 是同一个做法。在途的那一步若是异步获取,落地后登记进收尾的加载,由卸载按后进先出释放(FREER.md 第 35 节,
  fork 核心 `4.0.0-rc.16+fork.8`;原先是当场释放的补偿,见第 34.8 节)。修之前的情形是
  只在登记下一个效应时才查,两者之间程序照样往下走(FREER.md 第 33.7 节)。
- **手写组件没有这一层。** `apply` 是普通 async 函数,续延在 JS 运行时手里,被放弃以后会一直跑完。核心的
  `ctx.effect` 只查 fiber 是否 live,不查 epoch。fork 核心等旧的 `apply` 返回才处理放弃、开始下一次加载,
  这期间 fiber 仍是 LOADING,旧 `apply` 登记的效应进被放弃的那次加载,随它撤掉;`.8` 起这段收尾由
  `Load.settling` 露出来(FREER.md 第 35 节)。所以不会登记进新的加载,但旧 `apply` 照样一直跑完。
- **vHarness 可以借 fork 的:在插入时按声明检查成环。** 这正是它没回答的那一半(第 2.3 节)。fork 的
  `_findCycle` 只是沿声明的 `inject` 做一次图搜索;放进 ExtensionDomain 要证明多少,看他们的规范怎么写,这里不作判断。
- **两边都缺的:实现与规范之间的证明。** vHarness 证了内核,但 Cordis 调度在证明之外;fork 改了调度,
  但只有对拍。

## 10. 论文本身的问题

前几节只谈它和 Cordis、和本仓库的关系。这一节谈论文本身:哪些说法有依据,哪些说过了头。依据同前,
论文 v1 加仓库 `ddbd1481e`。

### 10.1 做的大半是 Cordis 之外的事

第 0 节第 4 条已经说了 G1、G2 是 harness 层。这里补两条佐证:

- **common vHarness 从构造上就与 Cordis 无关。** veriPi 和 veriDSH 分别复用 66.4% 和 50.7% 的已验证代码(§6),
  而 Pi 根本没有 Cordis。
- **适配层的模块名。** `vendor/vharness-dist/adapters/` 下有 55 个模块。只按文件名粗分(没有读内容),
  可能和插件生命周期、配置树有关的有十来个:`cordis`、`events`、`hmr-lane`、`verified-package-replacement`、
  `verified-reload-entries`、`manifest-refresh`、`profile-notice`、`profile-scope`、`verified-profile-*`(3 个)、
  `overlays`。其余大多是会话与工具:`approval-boundary`、`permission-admission`、`tools`、`tool-schema`、
  `filesystem`、`path-policy`、`verified-edit`、`diff-hunks`、`prompt-layout`、`compaction`、`stream`、
  `journal-admission`、`store-lanes`、`worker-lane`、`child-*`、`mcp-arguments`、`presets`。

看上去像在做 Cordis,原因有两个。一是**放的位置**:生成的垫片放在 `vendor/cordis/src/verified/` 下,
`vendor/cordis/src/index.ts` 从那里导出 `dshToolRoute`、`dshApprovalDispatch`、`dshSectionRows` 这些 DSH 专用的东西,
Cordis 包成了放 DSH 控制逻辑的地方。这是工程上的方便,并不说明这些逻辑属于 Cordis 的语义。第 2.2 节量过,
对 `vendor/cordis` 的改动只有 8 个文件(7 个源文件加 `package.json`),其中 `index.ts` 的 +68 行几乎全是这类导出。二是**叙事需要**:"补上 Cordis 纸面演算的缺口"是个卖点,
而两边真正的交集只有第 3 节表里的卸载次序那一块。更准确的说法是:vHarness 验证的是 harness 的控制面,
Cordis 只是 veriDSH 那个专用内核要对接的插件运行时之一。

### 10.2 公开的偏偏是不能验证的部分

- 内核只有一个二进制。`vh_dsh_wasm.wasm` 没有 name section,只导出 4 个函数:`vh_dsh_execute`、
  `vh_dsh_input_byte`、`vh_dsh_input_clear`、`vh_dsh_output_byte`。参数一次传一个字节,TCB 确实小。
  §7.3 说 veriPi 在 Bun 上多出的 169.3 ms 来自 50 KiB 编辑时的"scalar Wasm copies",大概就是这种 ABI 的代价;
  不过这是 veriPi 的数字(veriDSH 的工作流只在 Node.js 上跑,脚注 2),veriPi 的内核也不在这个仓库里。
- 垫片也只有压缩后的 JS(第 1 节)。端到端定理以 13 条适配规则为前提,而负责守这些规则的正是这部分代码。
- §1、§5.3 说适配规则由静态分析检查,§7.1 说它查 86 个垫片文件,用时 151 ms。仓库里没有找到这个分析器;
  `scripts/verify-*.ts` 都是 DSH 上游原有的 lint。

- 仓库自己承认这一点。`docs/sedsh/ARCHITECTURE.md` 写的是"The kernel and adapter sources are private. This
  checkout can verify the pinned artifacts but cannot rerun the proofs."`vdsh --vh-verify` 名字像是在验证,
  实际只比较嵌入的内核字节、`wasm-manifest.json` 与 `vh_dsh_wasm.wasm` 三者的 SHA-256(`apps/cli/src/kernel.ts`),
  只能发现同一检出里的不一致,说明不了这份二进制出自哪份证明过的源码。
- 规范连论文里也没有。G1–G3 只有 Definition 1 的文字描述,`AbsStep` 只给了名字,没有内容。§4.1 说接口细节
  "in the appendix",可 v1 在参考文献之后就结束了,没有附录;§1 只说"必要时"会考虑发扩展版。

对一篇讲验证的论文来说,规范写得对不对是关键,而规范恰恰没有公开。论文自己在 §6 说 LLM 写证明时常为了通过检查
削弱后置条件,这更说明规范需要公开出来让人看。

### 10.3 证明的边界比宣传的窄

- **启动进程的那一层是测出来的,不是证出来的。** 13 条适配规则只经过静态分析、故障注入和差分模糊测试。
  "claim 之后不许 await"、"挂起回来要重查取消"这类规则,正是论文批评的那种靠人遵守的纪律(§2.2 Finding 3),
  只是从整个仓库挪到了较小的一块地方。
- **以下几件事都落在垫片身上,不在任何定理里。** 交给 `claim_cap` 比较的字节,就是随后交给 OS 的字节;
  发给 LLM 的 prompt 正文,确实按内核投影出的消息 ID 顺序拼装(内核只见 ID,不见正文,§4.1);插件不绕过
  四个关口直接调用 fs 或 spawn。§1 说的"complete mediation"取决于最后这一条。恶意插件被明确划在范围之外(§3.1)。
- **组合这一层只做了 veriDSH。** §5.3 写明是"composes veriDSH with the host shim",没说 veriPi 有没有对应的
  组合证明。veriPi 那边能确定的只有内核的单步精化与迹归纳。
- **"薄"垫片并不薄。** 两个系统的垫片合计 17 315 行 TS,比全部已验证的 14 320 行 Rust 还多(§6;第 8.4 节)。
  论文只给了各自垫片的行数(veriPi 7.3K、veriDSH 11.4K),没给各自内核的行数,单个系统没法比。
- **只证安全,不证活性。** 挂起的续延、超时后隔离的处置函数都可能让一轮卡住,论文没有活性定理。
  §5.2 的 3 步、4 步重新激活迹是存在性的例子;论文引了 Anvil,自己没有做活性。
- **代号用满即退役,等于给每个会话的分配次数设了上限。** 8 位代号到 255 次就永久退役这个槽(§4.1),
  论文说这够每个会话分配上万次工具调用,又说换成 32 位、64 位代号"在同一证明下很容易"。若真容易,
  就不清楚为什么发布的是 8 位;按现状,这是为了好证而给长会话设了上限。

### 10.4 动机与评测的数字

- **"99% 的时间停在 await 上"不能说明竞态多。** LLM 一延迟 1.5 s,这个比例自然就是 99.9%。该数的是有多少个
  交错点读写了冲突的状态。§2.2 说核心模块有 229 和 150 个 await 点,"与中断处理函数共享几十个可变字段",
  离这个口径近一些,但没有给出哪些交错点真的读写冲突。
- **分类口径不明。** 22 346 个提交 → 1 093 个核心修复 → 88.8% 落在三类。怎么分的(人工还是模型)、有没有
  一致性检验,论文都没说,数据集也没有公开。
- **"避免 52.0%"是论证得出的,不是复现出来的。** 原文是"structurally prevent"。实际跑过的只有 63 个场景,
  由作者构造,怎么选的论文没有说;按 G1–G3 的分类组织,拿来测照着 G1–G3 设计的系统,"全部拦截"不出意料。
  验证也没有在上游发现任何新 bug(第 4 节)。
- **"17 719 个上游测试全部通过"针对的是论文的基线。** 那是 DSH 0.2.2-rc.1 和 Pi 1.4.0(§7.4)。当前发布的
  veriDSH rc.4,自己的 `docs/SECURITY_DIFFERENCES.md` 写明:上游测试命令保留原断言时,有 9 个用例会失败
  (对照上游 `22a53e17f6`;liveshare 5 个,session-reference 1 个,fs-exec-host 2 个,claude-code-mods 1 个),
  原因是有意收紧的行为(工作区外路径一律拒绝、发布前要能读原文件比摘要等)。这些改动本身说得通,但说明
  "不改断言、全部通过"只是某一个版本的结果,不是一直成立的。
- §3.3 说一轮的组合控制路径"takes 12.7 s (< 0.13%)",按上下文应当是 12.7 μs,大概是排版丢了单位符号。
- **"async safety 是新的正确性性质"主要是起了个名字。** 它是三条领域不变式的合取:G1 是 LLM API 本来就要求的
  调用与结果配对,G2 是能力加 TOCTOU 防护,G3 是插件生命周期。Definition 2 第 (2) 条就是分布式系统里的
  fencing token:带 epoch 的消息过期即拒收。工程上没有问题,但算不上 linearizability 那种层次的新概念。

### 10.5 版本

论文评测 DSH 0.2.2-rc.1(Cordis 4.1.0),仓库当前跟的是 v0.3.0-rc.3 以后(Cordis 4.2.1,第 1 节),
`docs/UPSTREAM_SYNC.md` 说的回归基线是 rc.4 之后 258 个提交。wasm 清单记了 Rust、Verus 的版本和二进制的
SHA-256,没有记内核源码的提交;仓库里这个内核与论文里的数字对应的是不是同一份,无从确认。
两边的检查数也确实对不上:论文 §7.1 是 8 个运行时 crate 加 1 个端到端证明 crate,共 1 989 个检查;
`docs/sedsh/ARCHITECTURE.md` 写的是"nine-crate check discharged 1,995 checks",Verus、Rust 版本与论文相同。
可见发布的内核在论文之后又改过,论文里的证明规模不能直接当作当前二进制的。

### 10.6 报道比论文说得更满

- 机器之心说 Cordis 的无环依赖模型"过去只停留在纸面推导……在 veriDSH 中首次通过机器证明真正落地到了实际
  Harness 中"。前半句不对:本仓库(公开)对演算的 Rocq 形式化就是机器检查的。后半句的"落地到实际 Harness"
  我们确实没做,但 vHarness 落地的是自己影子表的无环不变式,不是演算里作为活性前提的那条(第 2.3、6.3 节)。
- 报道说 Claude Code、Codex"未来同样可以采用类似的验证内核"。论文脚注 1 自己说闭源 harness 不在范围内,
  §8 的同一句话只以"架构相似"为由。

## 11. 待核对

源码公开以后:

1. G3 的确切陈述:"无环"是对影子图还是对声明。(实际行为已测:成环的声明不加边、不报错,第 2.2 节。)
2. "覆盖 Cordis 演算的全部规范"具体对应 [50] 的哪几条。
3. veriDSH 自己的宿主服务:A、C2 类在 veriDSH 的 Cordis 加 checker 宿主桩上全部复现(第 4 节),在 veriDSH
   完整宿主(它的 `webServer` 等)上是否一样,没有跑。(两个插件互相 inject 已跑,第 2.2 节;L4 的两个
   spawn 反例已跑,第 4 节。)
4. 内核操作 133 的状态码 4 具体指什么,拒绝登记效应的规则在 G3 里怎么陈述。
