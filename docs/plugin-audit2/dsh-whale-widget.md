# dsh-whale-widget 0.4.2

上一轮审计 0.4.2，本地没有更新的版本，发布包与上一轮相同。本轮按格重判，并重新核对了全部行号。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` 默认导出 `{ name: 'whale-balance-widget', apply }`（`:723` ✔），有意不写对象级 `inject`（`:725` ✔ 注释）；`apply` 先在 root 上监听 `webserver/index-inject`（`:735` ✔），再开一个静态 `root.inject(['webServer','credentials','connection'])`（`:749` ✔），内部登记约 30 个路由与一个 `tapIndex`。无 provide。客户端 `assets/whale-widget.js` 是不经 Cordis 的浏览器脚本，经 `tapIndex`（`:4903` ✔）或桌面端注入行加载，不在模型内。
- 一句话功能：DSH Web 右下角的 DeepSeek 余额/用量小鲸鱼挂件，带自定义角色、音效、泡泡和多厂商余额查询。

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 两处有意的可选读取：`sessionTitle`（`lib/index.js:1007` ✔）、`deepseekAccount`（`:1189` ✔）。可改为可选依赖。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | △ | 无 `internal/*`、无猴补丁、不挂别人的 ctx。但向宿主的 `webserver/index-inject` 表直接 `push` 一行（`:735-746` ✔）：表由宿主启动时一次性收集（注释 `:726-728` ✔），插件卸载后该行仍在表里。监听本身经 `rowDisposers` 在 root effect 中撤销（`:732-733` ✔），撤不掉的是已经推进表里的那一行。 |
| B | L1 | ✓ | `apply` 同步有界；启动期重试至多一次（`:1301`、`:1329` ✔）；5 分钟 `setInterval` 只在配置了 Codex 时挂上（`:2124` ✔），属 Active 期间的反应。 |
| B | L2 | ✓ | inject 的三个服务均由宿主提供；无 provide/spawn。 |
| E | R1 | ✗ | `registerRoute` 直接返回 `ctx.webServer.register(wrapped)` 的裸 disposer（`:876-885` ✔），26 处路由与 `tapIndex`、计时器的 disposer 先收集到局部数组 `disposers`（`:895` ✔），直到回调末尾才由一个 `ctx.effect` 登记（`:4919-4923` ✔）：中途抛错（例如某条路由撞 duplicate）会泄漏此前已登记的全部路由。index-inject 行无逆（见 S3）。 |
| E | R2 | △ | 路由处理器里的效应：`exec('npm view …')` 子进程（`:3911` ✔，有超时）、`credentials.set`（`:2946` ✔）、大量文件写入；Codex 预热计时器由处理器重挂（`:2027` ✔），统一由同一个 disposer 摘除（`:2134` ✔）。子进程不挂 fiber，只靠超时。 |
| K | R3 | ✓ | 路由都在 `/dsh-whale/` 前缀下；index-inject 只对自己旧版本的行去重（`:738-743` ✔），不依赖其他插件的条目。 |
| E | R4 | △ | 持久状态：`$DSH_HOME/.dshw-*` 配置、账本、用量归档、角色/音频/泡泡目录、`.dshw-codex.json`（`:1777` ✔）、宿主凭据（`:2946` ✔），保证不覆盖。进程级全局改动：模块加载时 `dns.setDefaultResultOrder('ipv4first')`（`:16` ✔），影响整个宿主进程，卸载不恢复。临时资源泄漏：R1 的中途抛错路径、index-inject 行。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | △ | 启动是否挂 Codex 定时器取决于配置文件（`codexRearmPrewarm(false)`，`:2133` ✔），对固定环境合流。登记的路由集合固定（32 处 `disposers.push` 都无条件）。 |
| V | C3 | △ | 路由、监听按名字登记，逆与状态无关；index-inject 行没有逆。运行期 `credentials.set` 与文件写入状态相关、不撤销（记为持久）。 |
| D | C4 | ✓ | 未直接 dispose 子 fiber。 |
| D | C5 | ✓ | 启动期不 emit、不读分发结果；`webserver/index-inject` 监听器只在宿主分发时追加一行。 |

**结论**：M △，B ✓，E ✗（R1），K ✓，T ✓，D △，V △。到达**活性**（生命周期、活性两点）；恢复被 E 挡住（R1 的延后登记，加上进程级 `dns` 改动）。把每条路由注册后立即交给 `ctx.effect` 并去掉模块级 `dns` 改动后，E 变 △，即可到合流（K、T 无 ✗，D、V 只有 △）。与旧审计相同：旧最高层 1（活性）。
