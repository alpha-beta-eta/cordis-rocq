# dsh-plugin-wallpaper-engine 1.5.2

上一轮审计 1.4.3。之后的变化：新增 Steam 创意工坊搜索与下载（`lib/workshop.js`、`lib/download-manager.js`、`lib/depotdl.js`、`lib/routes/workshop.js`）和思考态动图路由（`lib/routes/thinking-gif.js`），都在 `/wallpaper-engine` 前缀下；下载任务管理器的 `dispose()` 杀掉在跑的 DepotDownloader 子进程并清临时目录，推进会话的 `disposers`（`lib/index.js:405-414` ✔，`lib/download-manager.js:1311-1316` ✔）。启动结构、子包自检、模块级内核、`tolerantWebServer` 未变。判定与旧审计一致。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js`（未打包，多文件），`inject = ['webServer']`（`lib/index.js:183` ✔），provide `wallpaperEngineHost`（`lib/index.js:208` → `lib/subpackage-boot.js:680` ✔）。`cordis.patch.yml` 插入主包 1 行加 8 行子包，子包不在本发布包内，本审计只覆盖主包。客户端 `lib/client.js`，`inject = ["slots"]`（`lib/client.js:42308` ✔）。
- 一句话功能：扫描本机 Wallpaper Engine 库，通过宿主 HTTP 路由下发媒体与清单，在 DSH Web GUI 背后渲染 Scene/Video/Web 壁纸，附带液态玻璃外观、字体、预设，以及创意工坊搜索与下载。

## 宿主（主包）

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入读取 `ctx.loader`：枚举 loader 条目判断 `dsh-better-sidebar` 是否启用（`lib/shim-seed.js:130-139` ✔），元层只读，可改为对侧栏服务的可选依赖。 |
| M | S2 | ✓ | `HOST_SERVICE_NAME = 'wallpaperEngineHost'` 字面量（`lib/subpackage-boot.js:629` ✔），名字专属；真宿主上总走 `ctx.provide`（`:680` ✔）。 |
| M | S3 | △ | 无 `internal/*`、不改 loader。但：(1) 宿主内核 `hostKernel` 是模块级单例（`lib/host-boot.js:40` ✔），多行共享，靠模块级 `WeakMap` 引用计数租约决定何时 dispose（`lib/kernel/host-kernel.js:140-162` ✔）；(2) `tolerantWebServer` 用 Proxy 包住 `webServer`，吞掉本命名空间内的重复路由错误（`lib/host-boot.js:231` 起 ✔），是本地包装不是猴补丁；(3) 子包经服务拿主包 per-apply 实例面 `applyView`（`lib/index.js:208` ✔）。不是编排者。 |
| B | L1 | ✓ | 启动同步；循环只遍历 patch 行与 `~/.dsh/profiles` 下的目录（`lib/subpackage-boot.js:497-530` ✔），有限。新加的工坊服务与下载管理器在 apply 里只建对象，DepotDownloader 探测推迟到首次请求（`lib/index.js:405-413` ✔）。 |
| B | L2 | ✓ | 只 inject `webServer`；`wallpaperEngineHost` 由兄弟行 inject，不是自己的后代，无环。 |
| E | R1 | ✓ | 路由的 `webServer.register` 裸 disposer 推进会话的 `disposers`（如 `lib/routes/diag.js:151`、`lib/routes/workshop.js:303` ✔），整体 teardown 在路由注册之前经 `handOffTeardown` 交给 `ctx.effect`（`lib/index.js:281` ✔），中途抛错时已注册部分也回滚。 |
| E | R2 | △ | 运行期资源（媒体源 HTTP 服务器、在途流、ffmpeg 子进程，可能 `detached: true`，`lib/media/transcode.js:357` ✔；新增的 DepotDownloader 任务）都可回收，但集中在会话或模块级内核对象里，不是子 fiber，不能单独撤销。路由 `install` 里 `installDepotDownloader` 下载并解压工具（`lib/depotdl.js:381-410` ✔），fetch 不带取消信号，卸载时进行中的下载会继续写盘。 |
| K | R3 | △ | 新路由都在 `/wallpaper-engine` 前缀下（`lib/host-boot.js:34` ✔），但根路径 `/diag` 仍在（`lib/routes/diag.js:151` ✔），子包另注册 `/api/local-assets`，可能与其他插件撞名；Proxy 对命名空间内重复路由"跳过并告警"。`isBetterSidebarLoaded` 依赖别的插件的 loader 条目。 |
| E | R4 | △ | 持久：`~/.dsh-wallpaper-engine/config.json`、字体集、玻璃预设、上传、各类缓存、诊断日志；新增工坊凭据文件 `workshop-credentials.json`（0600）与下载进壁纸库的工程目录（`lib/download-manager.js:52-53` ✔）。每次启动写 `build-stamp.json`（`lib/kernel/host-session.js:141` ✔）。模块级内核跨热重载存活（租约设计正是为此）。 |
| T | C1 | △ | 成功路径先 provide（`lib/index.js:208` ✔），之后启动仍可能抛错（见 C2）。 |
| D | C2 | ✗ | 启动按文件系统探测决定成败：解析每个 patch 子包行（`lib/index.js:222-228` ✔），并扫描 `~/.dsh/profiles` 下所有装了本包的 profile，任一解析不到就抛（`lib/subpackage-boot.js:588-616` ✔）；受 `DSH_WE_SKIP_HOST_CHECK`、`DSH_PROFILE_DIR` 控制（`:590,504` ✔）。启动结果受别的 profile 的安装状态影响。 |
| V | C3 | ✓ | 路由按路径登记；设置写入是持久状态，不作为逆。 |
| D | C4 | ✓ | 不 spawn 子 fiber。 |
| D | C5 | ✓ | 宿主不调用 emit/waterfall/bail。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | inject 只有 `slots`，另轮询 `ctx.get` 读 `locale`（`lib/client.js:2126` ✔）、`sidebarRightTabs`/`sidebarRight`（`:11770-11771` ✔）、`shortcuts`（`:11833` ✔）；注释说明是可选依赖。 |
| M | S3 | △ | 与子包客户端经模块级登记表交换函数；与其他皮肤插件通过 `data-dsh-skin` DOM 属性协调让位（`installSkinInterop`，`lib/client.js:38099,39439` ✔），模型外的相遇通道。 |
| E | R1/R2 | △ | DOM 层、监听器、React 根在 `ctx.effect` 里；启动链结果写模块级 store（同旧审计，未逐行重核）。 |

**结论**：M △，B ✓，E △，K △，T △，D ✗，V ✓。到达**活性 + 恢复**；合流卡在 C2（启动期跨 profile 的文件系统自检会抛错）。旧最高层 2（恢复）；按格写法同样的判定给出"活性 + 恢复"，实质未变。
