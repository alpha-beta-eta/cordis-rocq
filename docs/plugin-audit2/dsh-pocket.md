# dsh-pocket 2.13.2

上一轮审计的也是 2.13.2 ([plugin-audit/dsh-pocket.md](../plugin-audit/dsh-pocket.md))，本地没有更新的版本，代码无变化。下表按旧证据在同一个包里重新打开核对。R2 由旧审计的 ✗ 改为 △ (理由见该行)，其余判定不变，结论不受影响。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (手写 ESM)，`name = 'dsh-pocket'`、`inject = ['connection', 'webServer']` (`lib/index.js:26-27` ✔)，无子 fiber，无 provide。客户端 `client/client.js`，`inject = ["slots", "connection", "layout", "locale", "sessionLogDownload"]` (`client/client.js:2287` ✔)。另有独立代理 CLI `dsh-pocket`，不评。
- 一句话功能：手机扫码访问电脑上的 DSH：在 `0.0.0.0:3081` 起带 PIN 认证的反向代理 (HTTP + WebSocket 透传到本机 dsh web)，可选 cloudflared 公网隧道 (自动下载 cloudflared)，设置页里能一键自更新并重启宿主。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入读取 `desktopProfiles`、`desktopPnpm` (`lib/index.js:285-286` ✔)；另直接读 `$DSH_HOME/settings.yaml` 里 `dsh-plugin-desktop` 的配置 (`:294-299` ✔)。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✗ | 编排自己：(1) **自更新** `dsh plugin --profile <p> update dsh-pocket --latest -w` (`lib/index.js:233-256` ✔，入口 `lib/web-rpc.js:381-391` ✔)；(2) **自我重启宿主**：`restartHost` 起 detached 助手，500 ms 后对 `process.pid` 发 `SIGTERM` (`lib/restart.js:87-113` ✔，经 `pocketRestart`，`lib/index.js:224-231` ✔)；(3) 写 `process.env.DSH_POCKET_CLOUDFLARED` (`lib/index.js:271` ✔)，不恢复。无 `internal/*`、宿主侧无猴补丁。 |
| B | L1 | ✓ | `apply` 同步有界；代理异步启动，端口占用最多试 10 个。 |
| B | L2 | ✓ | 只 inject 宿主服务，无环。 |
| E | R1 | △ | 路由 disposer 推进 `disposers`，与代理/隧道一起由 apply 末尾一个 `ctx.effect` 撤销 (`lib/index.js:403,414-417` ✔)。但代理是 `void service.startProxy()` 异步起的 (`:406` ✔)，`service.dispose()` 只在 `proxy` 已赋值时关闭 (`lib/service.mjs:744-752` ✔)，无"已卸载"栅栏：`listen` 完成前卸载，`0.0.0.0` 上的代理泄漏，随后 `restoreTunnelIfNeeded()` 还可能拉起 cloudflared (`lib/index.js:409` ✔，`lib/service.mjs:690-702` ✔)。 |
| E | R2 | △ | cloudflared 子进程 (`lib/tunnel.mjs:538,653` ✔)、探活计时器 (`lib/service.mjs:346-356` ✔) 挂在 `service` 对象上，由 `ctx.effect` 里的 `service.dispose()` 统一收尾：可回收，只是不按子 fiber 逐个承载，记 △。**与旧审计不同**：旧审计记 ✗ 的另一半理由是自更新子进程与 `SIGTERM` 重启，这属于编排自己，已在 S3 计入，不在这里重复。 |
| K | R3 | ✓ | 路由 `/dsh-pocket` 带前缀；端口被占时顺延。 |
| E | R4 | ✗ | 进程级不可撤销的改动：`process.env.DSH_POCKET_CLOUDFLARED` (`lib/index.js:271` ✔)、`SIGTERM` 自己。持久 (保证不覆盖)：`$DSH_HOME/dsh-pocket/` 下的设置、PIN、隧道标记、下载的 cloudflared。对外暴露：代理监听 `0.0.0.0` (`lib/service.mjs:463` ✔)，公网隧道。从 GitHub、三个代理镜像与 TUNA 下载 cloudflared (`lib/tunnel.mjs:164-170` ✔)，只凭文件大小判断成功 (`:349-350` ✔)。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 启动分支取决于未注入服务当时是否存在：`desktopProfiles`/`desktopPnpm` 决定 `isDesktop`，进而决定是否注入 HTML 补丁、是否关掉更新与重启 (`lib/index.js:285-286` ✔，`lib/web-rpc.js:383` ✔)；启动时读磁盘上的隧道标记决定是否自动开公网隧道 (`lib/service.mjs:690-702` ✔)。 |
| V | C3 | ✓ | 启动期只用路由登记，逆与状态无关。 |
| D | C4 | ✓ | 无子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✓ | 只用 inject 中的服务。 |
| M | S3 | ✗ | **猴补丁服务实例**：`apply` 一开始把 `connection` 服务实例的 `isLoopback` 用 `Object.defineProperty` 改成 `true`，失败再直接赋值 (`client/client.js:2996-3006` ✔)，不恢复，影响所有读它的插件。 |
| E | R1 | △ | `document.body` 的 `data-dsh-pocket-layout` 属性与 `localStorage` 写入不在 effect 中 (`client/client.js:1684-1706` ✔)。 |
| K | R3 | △ | slot `id: "pocket"`、`dsh-mobile-nav` 不带完整包前缀；与其他改 `shell.overlay` 的插件相遇时取决于 order。 |

## 结论

- 各原子最差：M ✗、B ✓、E ✗、K ✓、T ✓、D ✗、V ✓。
- 极大点：**不在模型内**。宿主 S3 自更新与 `SIGTERM` 自我重启 (编排自己，旧审计未标"编排者"，这里照旧)；客户端 S3 猴补丁 `connection.isLoopback`。若去掉这三项 (含环境变量)，R4 降为 △，宿主可到活性 + 恢复，合流仍卡在 C2。
- 与旧审计：旧最高层"不在模型内"，本轮相同。
