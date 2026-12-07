#lang s-exp "lang.rkt"
;;; 用 dsh 宿主端口写的插件 (#:host dsh, 端口表 ../hosts/dsh.json). 同一组插件在 ../ocaml/dsh_plugins.ml
;;; 中用 OCaml 版写了一遍, 两边生成的 AST 与 JS 应逐字相同. edsl/dsh/demo 与 edsl/dsh/whale 装的就是
;;; 这里生成的 JS (out/racket/dsh.js).

;; 演示插件: 两条路由 (bare 登记) 和一个工具 (owned 登记).
(define-plugin edsl-dsh-demo
  #:host dsh
  #:inject (webServer tools)
  (put webServer (record [path "/edsl-demo/a"] [handler (js "dsh/demo/payload.cjs" "route" "a")]))
  (put webServer (record [path "/edsl-demo/b"] [handler (js "dsh/demo/payload.cjs" "route" "b")]))
  (put tools (record [name "edsl_demo_echo"] [description "EDSL demo tool"]
                     [parameters (record [type "object"] [properties (record)])]
                     [output (record [schema (record [type "string"])] [render (js "dsh/demo/payload.cjs" "render")])]
                     [execute (js "dsh/demo/payload.cjs" "execute" "tool")])))

;; 交集生命期 (docs/EDSL.md 10.9): 每个 agent 都看不到演示插件的工具. 反应子 fiber 依赖这个 agent,
;; 限制登记在 agent 自己的作用域上, agent 结束或本插件卸载即撤销.
(define-plugin edsl-dsh-gate
  #:host dsh
  (on "agent/created" (ev) #:scope agent (field ev agent)
    (put restrict (record [deny (list "edsl_demo_echo")]))))

;; 同一个限制, 按实例集合 (docs/EDSL.md 10.34): 不等 agent/created, 装上时已有的 agent 也挂上.
(define-plugin edsl-dsh-each
  #:host dsh
  (each agent (a)
    (put restrict (record [deny (list "edsl_demo_echo")]))))

;; 按谓词挑实例 (docs/EDSL.md 10.49): 成员读所在 agent 的条目 { preset }, 只有 minimal 预设的 agent 看不到演示工具.
;; 会话换了预设, 条目变了, 成员按新条目重新加载: 换进 minimal 的挂上, 换出去的撤下.
(define-plugin edsl-dsh-each-preset
  #:host dsh
  (each agent (a)
    (e <- entry)
    (when (eq? (field e preset) "minimal")
      (put restrict (record [deny (list "edsl_demo_echo")])))))

;; dsh-whale-widget 0.4.2 的改写 (docs/EDSL.md 10.7). 业务逻辑原样取自发布包, 见 ../dsh/whale/engine.cjs.
;; 内层: 原插件 root.inject 回调的部分. 四个服务作为能力交给资源; 资源记下原插件的路由, 监听器与
;; tapIndex, 这里逐项登记. 记下的清单与这里的不同时获取失败.
(define-plugin edsl-whale-core
  #:host dsh
  #:inject (webServer credentials connection events)
  #:optional (deepseekAccount sessionTitle)
  (c <- read credentials)
  (n <- read connection)
  (a <- read? deepseekAccount)
  (t <- read? sessionTitle)
  (h <- resource "dsh/whale/core.cjs"
       (record [credentials c] [connection n] [deepseekAccount a] [sessionTitle t])
       (list "/dsh-whale/image.png"
             "/dsh-whale/rua.gif"
             "/dsh-whale/balance.json"
             "/dsh-whale/last-turn.json"
             "/dsh-whale/size.json"
             "/dsh-whale/wait.json"
             "/dsh-whale/about.json"
             "/dsh-whale/update-check.json"
             "/dsh-whale/usage-records.json"
             "/dsh-whale/balance-adjustments.json"
             "/dsh-whale/usage-settings.json"
             "/dsh-whale/api-models.json"
             "/dsh-whale/roles.json"
             "/dsh-whale/role-pin.json"
             "/dsh-whale/role-delete.json"
             "/dsh-whale/role-image.png"
             "/dsh-whale/audio.json"
             "/dsh-whale/audio-fragment"
             "/dsh-whale/audio-fragment.wav"
             "/dsh-whale/sound/press.mp3"
             "/dsh-whale/sound/release.mp3"
             "/dsh-whale/bubble.json"
             "/dsh-whale/bubble-imgs.json"
             "/dsh-whale/bubble-img-upload.json"
             "/dsh-whale/bubble-img.png"
             "/dsh-whale/widget.js")
       (list "subagent/start" "subagent/end" "session/event" "session/disposed"))
  (put events (record [event "subagent/start"] [handler (js "dsh/whale/payload.cjs" "listener" h "subagent/start")]))
  (put events (record [event "subagent/end"] [handler (js "dsh/whale/payload.cjs" "listener" h "subagent/end")]))
  (put events (record [event "session/event"] [handler (js "dsh/whale/payload.cjs" "listener" h "session/event")]))
  (put events (record [event "session/disposed"] [handler (js "dsh/whale/payload.cjs" "listener" h "session/disposed")]))
  (put webServer (record [path "/dsh-whale/image.png"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/image.png")]))
  (put webServer (record [path "/dsh-whale/rua.gif"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/rua.gif")]))
  (put webServer (record [path "/dsh-whale/balance.json"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/balance.json")]))
  (put webServer (record [path "/dsh-whale/last-turn.json"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/last-turn.json")]))
  (put webServer (record [path "/dsh-whale/size.json"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/size.json")]))
  (put webServer (record [path "/dsh-whale/wait.json"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/wait.json")]))
  (put webServer (record [path "/dsh-whale/about.json"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/about.json")]))
  (put webServer (record [path "/dsh-whale/update-check.json"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/update-check.json")]))
  (put webServer (record [path "/dsh-whale/usage-records.json"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/usage-records.json")]))
  (put webServer (record [path "/dsh-whale/balance-adjustments.json"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/balance-adjustments.json")]))
  (put webServer (record [path "/dsh-whale/usage-settings.json"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/usage-settings.json")]))
  (put webServer (record [path "/dsh-whale/api-models.json"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/api-models.json")]))
  (put webServer (record [path "/dsh-whale/roles.json"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/roles.json")]))
  (put webServer (record [path "/dsh-whale/role-pin.json"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/role-pin.json")]))
  (put webServer (record [path "/dsh-whale/role-delete.json"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/role-delete.json")]))
  (put webServer (record [path "/dsh-whale/role-image.png"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/role-image.png")]))
  (put webServer (record [path "/dsh-whale/audio.json"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/audio.json")]))
  (put webServer (record [path "/dsh-whale/audio-fragment"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/audio-fragment")]))
  (put webServer (record [path "/dsh-whale/audio-fragment.wav"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/audio-fragment.wav")]))
  (put webServer (record [path "/dsh-whale/sound/press.mp3"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/sound/press.mp3")]))
  (put webServer (record [path "/dsh-whale/sound/release.mp3"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/sound/release.mp3")]))
  (put webServer (record [path "/dsh-whale/bubble.json"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/bubble.json")]))
  (put webServer (record [path "/dsh-whale/bubble-imgs.json"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/bubble-imgs.json")]))
  (put webServer (record [path "/dsh-whale/bubble-img-upload.json"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/bubble-img-upload.json")]))
  (put webServer (record [path "/dsh-whale/bubble-img.png"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/bubble-img.png")]))
  (put webServer (record [path "/dsh-whale/widget.js"] [handler (js "dsh/whale/payload.cjs" "route" h "/dsh-whale/widget.js")]))
  (put webServer (record [tapIndex (js "dsh/whale/payload.cjs" "tap" h)])))

;; 外层: dns 解析序 (原插件在模块顶层设置, 从不恢复), 原插件 root 上的 index-inject 行 (不等服务),
;; 再 spawn 内层. dns 解析序是层目标 dnsOrder 上的一层 (docs/LAYERS.md): 不写回旧值, 所有者从存活的层推导.
(define-plugin edsl-whale
  #:host dsh
  #:inject (events dnsOrder)
  (put dnsOrder (record [set "ipv4first"]))
  (root <- resource "dsh/whale/root.cjs" (list "webserver/index-inject"))
  (put events (record [event "webserver/index-inject"]
                      [handler (js "dsh/whale/payload.cjs" "listener" root "webserver/index-inject")]))
  (spawn edsl-whale-core))

;; dsh-windows-mcp 0.2.11 的改写 (docs/EDSL.md 10.10). 业务逻辑原样取自发布包, 见 ../dsh/wmcp/engine.cjs.
;; 原插件的 apply 只能跑一次 (业务状态在模块顶层), 所以外层获取它 (root 资源), 经键 wmcp 把句柄交给两个子 fiber;
;; 子 fiber 各自调用对应的那组 inject 回调 (part 资源), 再逐项登记. 工具的描述与参数是静态数据, 照原插件重述
;; (test/wmcp.mjs 核对与原插件登记的一致).

;; 子 fiber: 原插件三次 ctx.inject(['tools']) 的部分 -- 诊断工具, 展开工具, 调度守卫.
(define-plugin edsl-wmcp-tools
  #:host dsh
  #:local (wmcp)
  #:inject (tools)
  (r <- read wmcp)
  (t <- read tools)
  (h <- resource "dsh/wmcp/part.cjs" (field r engine) (record [tools t]) "tools"
       (list "windows_mcp_doctor" "windows_desktop") (list))
  (put tools (record [name "windows_mcp_doctor"]
                     [description "Diagnose the Windows-MCP bridge bundled by dsh-windows-mcp: uv/uvx availability, the ~/.windows-mcp install, the effective bridge row, which mcp__windows__* tools are registered, and a live desktop probe (UI Automation windows and display scaling). Use this when the Windows desktop tools are missing, failing, or report success while doing nothing."]
                     [parameters (record
                       [type "object"]
                       [properties (record)]
                       [additionalProperties #f])]
                     [output (record [schema (record
                                       [type "object"]
                                       [properties (record
                                         [report (record
                                           [type "string"])])]
                                       [required (list "report")]
                                       [additionalProperties #f])]
                                     [render (js "dsh/wmcp/payload.cjs" "render" h "windows_mcp_doctor")])]
                     [execute (js "dsh/wmcp/payload.cjs" "execute" h "windows_mcp_doctor")]))
  (put tools (record [name "windows_desktop"]
                     [description "Reveal the Windows desktop capabilities (screenshots, clicking, typing, windows, clipboard, processes) for this session. Call it with no arguments to reveal all of them; the definitions come back in the result and the tools become callable on the next step."]
                     [parameters (record
                       [type "object"]
                       [additionalProperties #f]
                       [properties (record
                         [names (record
                           [type "array"]
                           [items (record
                             [type "string"])]
                           [description "Capability names to reveal, e.g. \"mcp__windows__Screenshot\". Omit to reveal every capability."])]
                         [query (record
                           [type "string"]
                           [description "Optional keyword filter (screenshot, click, type, window, clipboard, process) when the exact name is unknown."])])])]
                     [output (record [schema (record
                                       [type "object"]
                                       [additionalProperties #f]
                                       [properties (record
                                         [revealed (record
                                           [type "array"]
                                           [items (record
                                             [type "string"])])]
                                         [tools (record
                                           [type "array"]
                                           [items (record
                                             [type "object"])])]
                                         [note (record
                                           [type "string"])])]
                                       [required (list "revealed" "tools" "note")])]
                                     [render (js "dsh/wmcp/payload.cjs" "render" h "windows_desktop")])]
                     [execute (js "dsh/wmcp/payload.cjs" "execute" h "windows_desktop")]))
  (put tools (record [guard (js "dsh/wmcp/payload.cjs" "guard" h)])))

;; 子 fiber: 原插件 ctx.inject(['webServer']) 的部分 -- 6 条路由 (原插件丢弃了全部 6 个 disposer, checker A' 类).
(define-plugin edsl-wmcp-web
  #:host dsh
  #:local (wmcp)
  #:inject (webServer)
  #:optional (tools connection)
  (r <- read wmcp)
  (w <- read webServer)
  (t <- read? tools)
  (c <- read? connection)
  (h <- resource "dsh/wmcp/part.cjs" (field r engine) (record [webServer w] [tools t] [connection c]) "webServer"
       (list)
       (list "/dsh-windows-mcp/state"
             "/dsh-windows-mcp/prepare"
             "/dsh-windows-mcp/prepare/cancel"
             "/dsh-windows-mcp/bridge"
             "/dsh-windows-mcp/update"
             "/dsh-windows-mcp/settings"))
  (put webServer (record [path "/dsh-windows-mcp/state"] [handler (js "dsh/wmcp/payload.cjs" "route" h "/dsh-windows-mcp/state")]))
  (put webServer (record [path "/dsh-windows-mcp/prepare"] [handler (js "dsh/wmcp/payload.cjs" "route" h "/dsh-windows-mcp/prepare")]))
  (put webServer (record [path "/dsh-windows-mcp/prepare/cancel"] [handler (js "dsh/wmcp/payload.cjs" "route" h "/dsh-windows-mcp/prepare/cancel")]))
  (put webServer (record [path "/dsh-windows-mcp/bridge"] [handler (js "dsh/wmcp/payload.cjs" "route" h "/dsh-windows-mcp/bridge")]))
  (put webServer (record [path "/dsh-windows-mcp/update"] [handler (js "dsh/wmcp/payload.cjs" "route" h "/dsh-windows-mcp/update")]))
  (put webServer (record [path "/dsh-windows-mcp/settings"] [handler (js "dsh/wmcp/payload.cjs" "route" h "/dsh-windows-mcp/settings")])))

;; 外层: 原插件的 apply (root 资源), 把句柄提供给子 fiber; 原插件 root 上的两个监听器 (pre-step 是 waterfall,
;; 交回 next() 的结果); 每个 agent 一个门 (带作用域的反应里的 agent 资源: agent 结束或本插件卸载即撤掉限制).
(define-plugin edsl-wmcp
  #:host dsh
  #:inject (events)
  #:optional (sessions agents)
  #:provide (wmcp)
  (s <- read? sessions)
  (a <- read? agents)
  (e <- resource "dsh/wmcp/root.cjs" (record [sessions s] [agents a])
       (list "agent/created" "agent/disposed" "agent/pre-step" "tools/change"))
  (provide wmcp (record [engine e]))
  (put events (record [event "agent/pre-step"] [handler (js "dsh/wmcp/payload.cjs" "listener" e "agent/pre-step")]))
  (put events (record [event "tools/change"] [handler (js "dsh/wmcp/payload.cjs" "listener" e "tools/change")]))
  (on "agent/created" (ev) #:scope agent (field ev agent)
    (resource "dsh/wmcp/agent.cjs" e (field ev agent)))
  (spawn edsl-wmcp-tools)
  (spawn edsl-wmcp-web))

;; 分层在真实宿主上的对照 (docs/LAYERS.md stage L4): 另一个改 dns 解析序的插件.
;; edsl-dns6 用层, 优先级 1, 高于 whale 的那一层; 两个 -ow 是覆盖式写法 (资源: acquire 记下旧值再写, release 写回旧值,
;; 即 whale 改写原先的 dns 资源), 只用来对照.
(define-plugin edsl-dns6
  #:host dsh
  #:inject (dnsOrder)
  (put dnsOrder (record [set "ipv6first"] [prio 1])))

(define-plugin edsl-dns4-ow
  #:host dsh
  (resource "dsh/overwrite-dns.cjs" "ipv4first"))

(define-plugin edsl-dns6-ow
  #:host dsh
  (resource "dsh/overwrite-dns.cjs" "ipv6first"))

;; dsh-pet 0.4.9 的改写 (docs/EDSL.md 10.21). 业务逻辑原样取自发布包随附的 TypeScript 源码, 见 ../dsh/pet/engine.cjs.
;; 结构照 src/host/index.ts 的 apply: 宿主服务交给 core 资源 (装配各工厂, 在只记录的假 ctx 上跑各 register*),
;; 原插件的服务 petApi7340 由程序提供, 路由, 三个会话监听, 三个斜杠命令经端口逐项登记; 轮询是另一个资源;
;; 最后按外部读取的回答决定拉不拉起桌面 Helper (原插件在 startHelper 里自己查环境变量).
;; 原插件在调用期软读的三个服务这里是可选依赖.
(define-plugin edsl-pet
  #:host dsh
  #:inject (webServer agentDefaultModel credentials llm commands connection events)
  #:optional (deepseekAccount speechToText attachments)
  #:export (petApi7340)
  (w <- read webServer)
  (m <- read agentDefaultModel)
  (c <- read credentials)
  (l <- read llm)
  (n <- read connection)
  (a <- read? deepseekAccount)
  (s <- read? speechToText)
  (t <- read? attachments)
  (h <- resource "dsh/pet/core.cjs"
       (record [webServer w] [agentDefaultModel m] [credentials c] [llm l] [connection n]
               [deepseekAccount a] [speechToText s] [attachments t])
       (record [routes (list "prefix /dsh-pet-7340")]
               [commands (list "balance" "pet" "chat")]
               [events (list "session/event" "session/event" "agent/error")]
               [provides (list "petApi7340")]))
  (provide petApi7340
           (record [balance (record [register (js "dsh/pet/payload.cjs" "api" h "balance" "register")]
                                    [list (js "dsh/pet/payload.cjs" "api" h "balance" "list")])]
                   [voice (record [register (js "dsh/pet/payload.cjs" "api" h "voice" "register")]
                                  [list (js "dsh/pet/payload.cjs" "api" h "voice" "list")])]
                   [speech (record [register (js "dsh/pet/payload.cjs" "api" h "speech" "register")]
                                   [list (js "dsh/pet/payload.cjs" "api" h "speech" "list")])]
                   [memory (record [register (js "dsh/pet/payload.cjs" "api" h "memory" "register")]
                                   [list (js "dsh/pet/payload.cjs" "api" h "memory" "list")])]))
  (put webServer (record [kind "prefix"] [path "/dsh-pet-7340"] [handler (js "dsh/pet/payload.cjs" "route" h)]))
  (put events (record [event "session/event"] [handler (js "dsh/pet/payload.cjs" "listener" h "session/event" 0)]))
  (put events (record [event "session/event"] [handler (js "dsh/pet/payload.cjs" "listener" h "session/event" 1)]))
  (put events (record [event "agent/error"] [handler (js "dsh/pet/payload.cjs" "listener" h "agent/error" 0)]))
  (put commands (record [name "balance"]
                        [description "手动触发桌宠余额显示（立即弹出余额气泡）"]
                        [handler (js "dsh/pet/payload.cjs" "command" h "balance")]))
  (put commands (record [name "pet"]
                        [description "选择桌宠（/chat 对话的目标；支持选择框或手输 id/名字）"]
                        [input (record [hint "[宠物 id 或名字]（留空查看当前）"])]
                        [handler (js "dsh/pet/payload.cjs" "command" h "pet")]))
  (put commands (record [name "chat"]
                        [description "与桌宠对话：留空 = 碎碎念一句；输入消息 = 正常对话"]
                        [input (record [hint "[消息]（留空 = 碎碎念）"])]
                        [handler (js "dsh/pet/payload.cjs" "command" h "chat")]))
  (resource "dsh/pet/loops.cjs" h)
  (g <- ext (record [kind "display"]))
  (f <- ext (record [kind "env"] [name "DSH_PET_DESKTOP_FORCE"]))
  (if g
      ((resource "dsh/pet/helper.cjs" h))
      ((when (eq? f "1") (resource "dsh/pet/helper.cjs" h)))))

;; >>> 以下由 ../dsh/context/gen-program.rkt 生成; 改那里的数据再运行它, 不要手改
;; dsh-context 0.87.1 宿主半侧的改写 (docs/EDSL.md 10.26). 业务逻辑原样取自发布包, 见 ../dsh/context/engine.cjs.
;; 原插件的 apply 只能跑一次 (十几个回调共享它建的状态), 所以外层获取它 (root 资源), 经私有键 dshctx 把句柄交给
;; 子 fiber; 原插件的 18 次 ctx.inject 各对应一个子 fiber (依赖相同), 各自调用对应的那个回调 (part 资源) 再逐项登记.
;; 原插件每个回调一个 fiber, 撞名只坏那一条路由; 这里同样. 原插件在调用期 ctx.get 的服务 (审计 S1) 在这里是可选依赖,
;; 写在实际读它的那一层.

;; 子 fiber: 原插件第 0 个 inject 回调 -- 版本.
(define-plugin edsl-context-version
  #:host dsh
  #:local (dshctx)
  #:inject (connection)
  (r <- read dshctx)
  (s0 <- read connection)
  (h <- resource "dsh/context/part.cjs" (field r engine) (record [connection s0]) 0 "connection"
       (list "/api/dsh-context/version") (list))
  (put connection (record [path "/api/dsh-context/version"] [methods (list "POST")] [requestBody "buffered"]
                           [fetch (js "dsh/context/payload.cjs" "route" h "/api/dsh-context/version")])))

;; 子 fiber: 原插件第 1 个 inject 回调 -- 余额 (调用期从外层读账户与设置).
(define-plugin edsl-context-balance
  #:host dsh
  #:local (dshctx)
  #:inject (connection)
  (r <- read dshctx)
  (s0 <- read connection)
  (h <- resource "dsh/context/part.cjs" (field r engine) (record [connection s0]) 1 "connection"
       (list "/api/dsh-context/balance") (list))
  (put connection (record [path "/api/dsh-context/balance"] [methods (list "POST")] [requestBody "buffered"]
                           [fetch (js "dsh/context/payload.cjs" "route" h "/api/dsh-context/balance")])))

;; 子 fiber: 原插件第 2 个 inject 回调 -- 推荐.
(define-plugin edsl-context-recom
  #:host dsh
  #:local (dshctx)
  #:inject (connection)
  (r <- read dshctx)
  (s0 <- read connection)
  (h <- resource "dsh/context/part.cjs" (field r engine) (record [connection s0]) 2 "connection"
       (list "/api/dsh-context/recom") (list))
  (put connection (record [path "/api/dsh-context/recom"] [methods (list "POST")] [requestBody "buffered"]
                           [fetch (js "dsh/context/payload.cjs" "route" h "/api/dsh-context/recom")])))

;; 子 fiber: 原插件第 3 个 inject 回调 -- 技能目录.
(define-plugin edsl-context-skills
  #:host dsh
  #:local (dshctx)
  #:inject (connection)
  (r <- read dshctx)
  (s0 <- read connection)
  (h <- resource "dsh/context/part.cjs" (field r engine) (record [connection s0]) 3 "connection"
       (list "/api/dsh-context/skills") (list))
  (put connection (record [path "/api/dsh-context/skills"] [methods (list "POST")] [requestBody "buffered"]
                           [fetch (js "dsh/context/payload.cjs" "route" h "/api/dsh-context/skills")])))

;; 子 fiber: 原插件第 4 个 inject 回调 -- 子 agent 一览 (装上时就读会话与持久化).
(define-plugin edsl-context-fleet
  #:host dsh
  #:local (dshctx)
  #:inject (connection)
  #:optional (sessions sessionPersistence)
  (r <- read dshctx)
  (s0 <- read connection)
  (o0 <- read? sessions)
  (o1 <- read? sessionPersistence)
  (h <- resource "dsh/context/part.cjs" (field r engine) (record [connection s0] [sessions o0] [sessionPersistence o1]) 4 "connection"
       (list "/api/dsh-context/fleet") (list))
  (put connection (record [path "/api/dsh-context/fleet"] [methods (list "POST")] [requestBody "buffered"]
                           [fetch (js "dsh/context/payload.cjs" "route" h "/api/dsh-context/fleet")])))

;; 子 fiber: 原插件第 5 个 inject 回调 -- 附件预览.
(define-plugin edsl-context-attachment
  #:host dsh
  #:local (dshctx)
  #:inject (connection)
  (r <- read dshctx)
  (s0 <- read connection)
  (h <- resource "dsh/context/part.cjs" (field r engine) (record [connection s0]) 5 "connection"
       (list "/api/dsh-context/attachment") (list))
  (put connection (record [path "/api/dsh-context/attachment"] [methods (list "POST")] [requestBody "buffered"]
                           [fetch (js "dsh/context/payload.cjs" "route" h "/api/dsh-context/attachment")])))

;; 子 fiber: 原插件第 6 个 inject 回调 -- 上下文明细.
(define-plugin edsl-context-detail
  #:host dsh
  #:local (dshctx)
  #:inject (connection sessions)
  (r <- read dshctx)
  (s0 <- read connection)
  (s1 <- read sessions)
  (h <- resource "dsh/context/part.cjs" (field r engine) (record [connection s0] [sessions s1]) 6 "connection,sessions"
       (list "/api/dsh-context/detail") (list))
  (put connection (record [path "/api/dsh-context/detail"] [methods (list "POST")] [requestBody "buffered"]
                           [fetch (js "dsh/context/payload.cjs" "route" h "/api/dsh-context/detail")])))

;; 子 fiber: 原插件第 7 个 inject 回调 -- 明细增量.
(define-plugin edsl-context-delta
  #:host dsh
  #:local (dshctx)
  #:inject (connection sessions)
  (r <- read dshctx)
  (s0 <- read connection)
  (s1 <- read sessions)
  (h <- resource "dsh/context/part.cjs" (field r engine) (record [connection s0] [sessions s1]) 7 "connection,sessions"
       (list "/api/dsh-context/delta") (list))
  (put connection (record [path "/api/dsh-context/delta"] [methods (list "POST")] [requestBody "buffered"]
                           [fetch (js "dsh/context/payload.cjs" "route" h "/api/dsh-context/delta")])))

;; 子 fiber: 原插件第 8 个 inject 回调 -- 会话事实 (调用期读会话与投影).
(define-plugin edsl-context-facts
  #:host dsh
  #:local (dshctx)
  #:inject (connection)
  #:optional (sessions sessionProjections)
  (r <- read dshctx)
  (s0 <- read connection)
  (o0 <- read? sessions)
  (o1 <- read? sessionProjections)
  (h <- resource "dsh/context/part.cjs" (field r engine) (record [connection s0] [sessions o0] [sessionProjections o1]) 8 "connection"
       (list "/api/dsh-context/facts") (list))
  (put connection (record [path "/api/dsh-context/facts"] [methods (list "POST")] [requestBody "buffered"]
                           [fetch (js "dsh/context/payload.cjs" "route" h "/api/dsh-context/facts")])))

;; 子 fiber: 原插件第 9 个 inject 回调 -- 历史 (装上时就读会话与查询).
(define-plugin edsl-context-history
  #:host dsh
  #:local (dshctx)
  #:inject (connection)
  #:optional (sessions sessionQuery)
  (r <- read dshctx)
  (s0 <- read connection)
  (o0 <- read? sessions)
  (o1 <- read? sessionQuery)
  (h <- resource "dsh/context/part.cjs" (field r engine) (record [connection s0] [sessions o0] [sessionQuery o1]) 9 "connection"
       (list "/api/dsh-context/history") (list))
  (put connection (record [path "/api/dsh-context/history"] [methods (list "POST")] [requestBody "buffered"]
                           [fetch (js "dsh/context/payload.cjs" "route" h "/api/dsh-context/history")])))

;; 子 fiber: 原插件第 10 个 inject 回调 -- 命令页 (调用期读持久化).
(define-plugin edsl-context-commands
  #:host dsh
  #:local (dshctx)
  #:inject (connection sessionQuery)
  #:optional (sessionPersistence)
  (r <- read dshctx)
  (s0 <- read connection)
  (s1 <- read sessionQuery)
  (o0 <- read? sessionPersistence)
  (h <- resource "dsh/context/part.cjs" (field r engine) (record [connection s0] [sessionQuery s1] [sessionPersistence o0]) 10 "connection,sessionQuery"
       (list "/api/dsh-context/commands") (list))
  (put connection (record [path "/api/dsh-context/commands"] [methods (list "POST")] [requestBody "buffered"]
                           [fetch (js "dsh/context/payload.cjs" "route" h "/api/dsh-context/commands")])))

;; 子 fiber: 原插件第 11 个 inject 回调 -- 各会话的头部 (装上时就读持久化).
(define-plugin edsl-context-heads
  #:host dsh
  #:local (dshctx)
  #:inject (connection sessionQuery sessions sessionProjectionCache sessionProjections)
  #:optional (sessionPersistence)
  (r <- read dshctx)
  (s0 <- read connection)
  (s1 <- read sessionQuery)
  (s2 <- read sessions)
  (s3 <- read sessionProjectionCache)
  (s4 <- read sessionProjections)
  (o0 <- read? sessionPersistence)
  (h <- resource "dsh/context/part.cjs" (field r engine) (record [connection s0] [sessionQuery s1] [sessions s2] [sessionProjectionCache s3] [sessionProjections s4] [sessionPersistence o0]) 11 "connection,sessionQuery,sessions,sessionProjectionCache,sessionProjections"
       (list "/api/dsh-context/heads") (list))
  (put connection (record [path "/api/dsh-context/heads"] [methods (list "POST")] [requestBody "buffered"]
                           [fetch (js "dsh/context/payload.cjs" "route" h "/api/dsh-context/heads")])))

;; 子 fiber: 原插件第 12 个 inject 回调 -- 持久化的 contextTimeline 行压缩成只有头部的形状 (后台遍历, 原插件不能中止, 这里也不能).
(define-plugin edsl-context-sweep
  #:host dsh
  #:local (dshctx)
  #:inject (sessionProjectionCache storageDomain)
  (r <- read dshctx)
  (s0 <- read sessionProjectionCache)
  (s1 <- read storageDomain)
  (resource "dsh/context/part.cjs" (field r engine) (record [sessionProjectionCache s0] [storageDomain s1]) 12 "sessionProjectionCache,storageDomain" (list) (list)))

;; 子 fiber: 原插件第 13 个 inject 回调 -- 回填的状态与触发.
(define-plugin edsl-context-backfill
  #:host dsh
  #:local (dshctx)
  #:inject (connection)
  (r <- read dshctx)
  (s0 <- read connection)
  (h <- resource "dsh/context/part.cjs" (field r engine) (record [connection s0]) 13 "connection"
       (list "/api/dsh-context/backfill") (list))
  (put connection (record [path "/api/dsh-context/backfill"] [methods (list "POST")] [requestBody "buffered"]
                           [fetch (js "dsh/context/payload.cjs" "route" h "/api/dsh-context/backfill")])))

;; 子 fiber: 原插件第 14 个 inject 回调 -- 投影回填的执行者 (释放即 abort).
(define-plugin edsl-context-backfill-runner
  #:host dsh
  #:local (dshctx)
  #:inject (sessionQuery sessionProjectionCache sessionPersistence sessions)
  (r <- read dshctx)
  (s0 <- read sessionQuery)
  (s1 <- read sessionProjectionCache)
  (s2 <- read sessionPersistence)
  (s3 <- read sessions)
  (resource "dsh/context/part.cjs" (field r engine) (record [sessionQuery s0] [sessionProjectionCache s1] [sessionPersistence s2] [sessions s3]) 14 "sessionQuery,sessionProjectionCache,sessionPersistence,sessions" (list) (list)))

;; 子 fiber: 原插件第 15 个 inject 回调 -- 快照.
(define-plugin edsl-context-snapshot
  #:host dsh
  #:local (dshctx)
  #:inject (connection sessionQuery sessions sessionProjectionCache sessionProjections)
  (r <- read dshctx)
  (s0 <- read connection)
  (s1 <- read sessionQuery)
  (s2 <- read sessions)
  (s3 <- read sessionProjectionCache)
  (s4 <- read sessionProjections)
  (h <- resource "dsh/context/part.cjs" (field r engine) (record [connection s0] [sessionQuery s1] [sessions s2] [sessionProjectionCache s3] [sessionProjections s4]) 15 "connection,sessionQuery,sessions,sessionProjectionCache,sessionProjections"
       (list "/api/dsh-context/snapshot") (list))
  (put connection (record [path "/api/dsh-context/snapshot"] [methods (list "POST")] [requestBody "buffered"]
                           [fetch (js "dsh/context/payload.cjs" "route" h "/api/dsh-context/snapshot")])))

;; 子 fiber: 原插件第 16 个 inject 回调 -- 概览.
(define-plugin edsl-context-overview
  #:host dsh
  #:local (dshctx)
  #:inject (connection sessionQuery sessions sessionProjectionCache sessionProjections)
  (r <- read dshctx)
  (s0 <- read connection)
  (s1 <- read sessionQuery)
  (s2 <- read sessions)
  (s3 <- read sessionProjectionCache)
  (s4 <- read sessionProjections)
  (h <- resource "dsh/context/part.cjs" (field r engine) (record [connection s0] [sessionQuery s1] [sessions s2] [sessionProjectionCache s3] [sessionProjections s4]) 16 "connection,sessionQuery,sessions,sessionProjectionCache,sessionProjections"
       (list "/api/dsh-context/overview") (list))
  (put connection (record [path "/api/dsh-context/overview"] [methods (list "POST")] [requestBody "buffered"]
                           [fetch (js "dsh/context/payload.cjs" "route" h "/api/dsh-context/overview")])))

;; 子 fiber: 原插件第 17 个 inject 回调 -- 系统提示前后两段 (次序由宿主的 getSectionOrder 给出, 在载荷里算).
(define-plugin edsl-context-prompt
  #:host dsh
  #:local (dshctx)
  #:inject (systemPrompt)
  (r <- read dshctx)
  (s0 <- read systemPrompt)
  (h <- resource "dsh/context/part.cjs" (field r engine) (record [systemPrompt s0]) 17 "systemPrompt"
       (list) (list "dsh-context:prompt-prefix" "dsh-context:prompt-suffix"))
  (put systemPrompt (record [name "dsh-context:prompt-prefix"] [define (js "dsh/context/payload.cjs" "section" h "dsh-context:prompt-prefix")]))
  (put systemPrompt (record [name "dsh-context:prompt-suffix"] [define (js "dsh/context/payload.cjs" "section" h "dsh-context:prompt-suffix")])))

;; 外层: 原插件的 apply (root 资源), 句柄经私有键 dshctx 交给子 fiber; 三个投影 (定义与 stateVersion 由端口核对,
;; 宿主交回的句柄经 onHandle 兑现原插件 register 的 promise); 六个监听器 (agent/pre-step 是 waterfall, 排在最前,
;; 原插件用它给消息补 id); 工具归因 (替换 tools.register、监听 internal/get) 不运行, 见 engine.cjs 的文件头.
(define-plugin edsl-context
  #:host dsh
  #:inject (sessionProjections events)
  #:optional (appReady deepseekAccount credentials settings llm agents agentPresets skills workspaceRegistry attachments dshHomePath sessionQuery sessionPersistence)
  #:provide (dshctx)
  (j <- read sessionProjections)
  (a0 <- read? appReady)
  (a1 <- read? deepseekAccount)
  (a2 <- read? credentials)
  (a3 <- read? settings)
  (a4 <- read? llm)
  (a5 <- read? agents)
  (a6 <- read? agentPresets)
  (a7 <- read? skills)
  (a8 <- read? workspaceRegistry)
  (a9 <- read? attachments)
  (a10 <- read? dshHomePath)
  (a11 <- read? sessionQuery)
  (a12 <- read? sessionPersistence)
  (e <- resource "dsh/context/root.cjs"
       (record [sessionProjections j] [appReady a0] [deepseekAccount a1] [credentials a2] [settings a3] [llm a4] [agents a5] [agentPresets a6] [skills a7] [workspaceRegistry a8] [attachments a9] [dshHomePath a10] [sessionQuery a11] [sessionPersistence a12])
       (record [events (list "agent/pre-step prepend" "session/event" "session/disposed" "session/disposed" "session/created" "session/disposed")]
               [projections (list "contextTimeline" "contextHeaders" "contextActivity")]
               [injects (list
                              "connection"
                              "connection"
                              "connection"
                              "connection"
                              "connection"
                              "connection"
                              "connection,sessions"
                              "connection,sessions"
                              "connection"
                              "connection"
                              "connection,sessionQuery"
                              "connection,sessionQuery,sessions,sessionProjectionCache,sessionProjections"
                              "sessionProjectionCache,storageDomain"
                              "connection"
                              "sessionQuery,sessionProjectionCache,sessionPersistence,sessions"
                              "connection,sessionQuery,sessions,sessionProjectionCache,sessionProjections"
                              "connection,sessionQuery,sessions,sessionProjectionCache,sessionProjections"
                              "systemPrompt")]))
  (provide dshctx (record [engine e]))
  (put sessionProjections (record [key "contextTimeline"] [stateVersion 47]
                                  [define (js "dsh/context/payload.cjs" "projection" e "contextTimeline")]
                                  [onHandle (js "dsh/context/payload.cjs" "handle" e "contextTimeline")]))
  (put sessionProjections (record [key "contextHeaders"] [stateVersion 1]
                                  [define (js "dsh/context/payload.cjs" "projection" e "contextHeaders")]
                                  [onHandle (js "dsh/context/payload.cjs" "handle" e "contextHeaders")]))
  (put sessionProjections (record [key "contextActivity"] [stateVersion 7]
                                  [define (js "dsh/context/payload.cjs" "projection" e "contextActivity")]
                                  [onHandle (js "dsh/context/payload.cjs" "handle" e "contextActivity")]))
  (put events (record [event "agent/pre-step"] [handler (js "dsh/context/payload.cjs" "listener" e "agent/pre-step" 0)] [prepend #t]))
  (put events (record [event "session/event"] [handler (js "dsh/context/payload.cjs" "listener" e "session/event" 0)]))
  (put events (record [event "session/disposed"] [handler (js "dsh/context/payload.cjs" "listener" e "session/disposed" 0)]))
  (put events (record [event "session/disposed"] [handler (js "dsh/context/payload.cjs" "listener" e "session/disposed" 1)]))
  (put events (record [event "session/created"] [handler (js "dsh/context/payload.cjs" "listener" e "session/created" 0)]))
  (put events (record [event "session/disposed"] [handler (js "dsh/context/payload.cjs" "listener" e "session/disposed" 2)]))
  (spawn edsl-context-version)
  (spawn edsl-context-balance)
  (spawn edsl-context-recom)
  (spawn edsl-context-skills)
  (spawn edsl-context-fleet)
  (spawn edsl-context-attachment)
  (spawn edsl-context-detail)
  (spawn edsl-context-delta)
  (spawn edsl-context-facts)
  (spawn edsl-context-history)
  (spawn edsl-context-commands)
  (spawn edsl-context-heads)
  (spawn edsl-context-sweep)
  (spawn edsl-context-backfill)
  (spawn edsl-context-backfill-runner)
  (spawn edsl-context-snapshot)
  (spawn edsl-context-overview)
  (spawn edsl-context-prompt))
;; <<< 以上由 ../dsh/context/gen-program.rkt 生成

;; >>> 以下由 ../dsh/ops/gen-program.rkt 生成; 改那里的数据再运行它, 不要手改
;; dsh-ops 0.5.5 宿主半侧的改写 (docs/EDSL.md 10.27, 10.28). 业务逻辑原样取自发布包, 见 ../dsh/ops/engine.cjs.
;; 原插件的 apply 与它挂的六个子插件 (runtime-settings、五个 consumer) 的 apply 只跑一次 (共享模块状态与模式表),
;; 外层获取它们 (root 资源), 经私有键 opsctx 把句柄交给子 fiber; 原插件的每次 ctx.inject 对应一个部件 (依赖相同),
;; 各自调用对应的那个回调 (part 资源) 再逐项登记: 提示段、监听器、服务、typert、预设. 回调里再 inject 的
;; (Windows 上的会话 Bash) 是部件的子部件, 经私有键 opspart 拿到外层部件. 图按平台生成: Windows 上 consumer 多出
;; Bash 一组 (#:platform (win32) 的部件), root 记下的 inject 次序也不同 (platform-case).
;; 每个 agent 由哪个模式覆盖写在外层的 each agent 里 (docs/EDSL.md 10.49): 成员读 agent 的条目 { preset }, 按模式获取
;; cover, 原插件的门照这张覆盖表判断. 怎么挂工具 (agent.ctx.plugin 建的子 fiber) 仍是载荷, 由 part 的释放兜住.

;; 部件: root:agentPresets#0 -- ops-ptc 预设 (读宿主的补丁片段之后异步登记).
(define-plugin edsl-ops-preset
  #:host dsh
  #:local (opsctx)
  #:inject (agentPresets)
  #:optional (settings)
  (r <- read opsctx)
  (s0 <- read agentPresets)
  (o0 <- read? settings)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [agentPresets s0] [settings o0]) "root" "agentPresets" 0
       (record [events (list)]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)]))
  (put agentPresets (record [id "ops-ptc"] [define (js "dsh/ops/payload.cjs" "preset" h)])))

;; 部件: runtime-settings:typert,subprocess#0 -- 运行时设置的动作: 服务 opsSettings (浏览器半侧用) 与 typert 的描述.
(define-plugin edsl-ops-settings
  #:host dsh
  #:local (opsctx)
  #:inject (typert subprocess hostServices)
  (r <- read opsctx)
  (s0 <- read typert)
  (s1 <- read subprocess)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [typert s0] [subprocess s1]) "runtime-settings" "typert,subprocess" 0
       (record [events (list)]
               [sections (list)] [provides (list "opsSettings")] [typert (list "dsh-ops/host")] [dispatch 0]
               [injects (list)]))
  (put hostServices (record [name "opsSettings"] [define (js "dsh/ops/payload.cjs" "service" h "opsSettings")]))
  (put typert (record [package "dsh-ops"] [face "host"] [define (js "dsh/ops/payload.cjs" "typert" h 0)])))

;; 部件: consumer-minimal:tools,systemPrompt,sandboxPolicy,subprocess#0 -- minimal 模式的文件工具.
(define-plugin edsl-ops-minimal
  #:host dsh
  #:local (opsctx)
  #:inject (tools systemPrompt sandboxPolicy subprocess events)
  #:optional (agents)
  (r <- read opsctx)
  (s0 <- read tools)
  (s1 <- read systemPrompt)
  (s2 <- read sandboxPolicy)
  (s3 <- read subprocess)
  (o0 <- read? agents)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [tools s0] [systemPrompt s1] [sandboxPolicy s2] [subprocess s3] [agents o0]) "consumer-minimal" "tools,systemPrompt,sandboxPolicy,subprocess" 0
       (record [events (list "agent/created" "agent/disposed" "session/disposed" "session/event" "session/event" "system-prompt/assemble")]
               [sections (list "dsh-ops:discovery-tools")] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)]))
  (put systemPrompt (record [name "dsh-ops:discovery-tools"] [define (js "dsh/ops/payload.cjs" "section" h 0)]))
  (put events (record [event "agent/created"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/created" 0)]))
  (put events (record [event "agent/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/disposed" 0)]))
  (put events (record [event "session/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/disposed" 0)]))
  (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 0)]))
  (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 1)]))
  (put events (record [event "system-prompt/assemble"] [handler (js "dsh/ops/payload.cjs" "listener" h "system-prompt/assemble" 0)])))

;; 部件: consumer-standard:tools,systemPrompt,sandboxPolicy,subprocess#0 -- standard 模式的文件工具.
(define-plugin edsl-ops-standard
  #:host dsh
  #:local (opsctx)
  #:inject (tools systemPrompt sandboxPolicy subprocess events)
  #:optional (agents)
  (r <- read opsctx)
  (s0 <- read tools)
  (s1 <- read systemPrompt)
  (s2 <- read sandboxPolicy)
  (s3 <- read subprocess)
  (o0 <- read? agents)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [tools s0] [systemPrompt s1] [sandboxPolicy s2] [subprocess s3] [agents o0]) "consumer-standard" "tools,systemPrompt,sandboxPolicy,subprocess" 0
       (record [events (list "agent/created" "agent/disposed" "session/disposed" "session/event" "session/event" "system-prompt/assemble")]
               [sections (list "dsh-ops:repository-tooling:mode-standard")] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)]))
  (put systemPrompt (record [name "dsh-ops:repository-tooling:mode-standard"] [define (js "dsh/ops/payload.cjs" "section" h 0)]))
  (put events (record [event "agent/created"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/created" 0)]))
  (put events (record [event "agent/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/disposed" 0)]))
  (put events (record [event "session/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/disposed" 0)]))
  (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 0)]))
  (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 1)]))
  (put events (record [event "system-prompt/assemble"] [handler (js "dsh/ops/payload.cjs" "listener" h "system-prompt/assemble" 0)])))

;; 部件: consumer-standard:tools,systemPrompt,sandboxPolicy,subprocess#1 -- standard 模式的工具发现.
(define-plugin edsl-ops-standard-discovery
  #:host dsh
  #:local (opsctx)
  #:inject (tools systemPrompt sandboxPolicy subprocess events)
  #:optional (agents)
  (r <- read opsctx)
  (s0 <- read tools)
  (s1 <- read systemPrompt)
  (s2 <- read sandboxPolicy)
  (s3 <- read subprocess)
  (o0 <- read? agents)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [tools s0] [systemPrompt s1] [sandboxPolicy s2] [subprocess s3] [agents o0]) "consumer-standard" "tools,systemPrompt,sandboxPolicy,subprocess" 1
       (record [events (list "agent/created" "agent/disposed" "session/disposed" "session/event" "session/event" "system-prompt/assemble")]
               [sections (list "dsh-ops:discovery-tools")] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)]))
  (put systemPrompt (record [name "dsh-ops:discovery-tools"] [define (js "dsh/ops/payload.cjs" "section" h 0)]))
  (put events (record [event "agent/created"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/created" 0)]))
  (put events (record [event "agent/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/disposed" 0)]))
  (put events (record [event "session/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/disposed" 0)]))
  (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 0)]))
  (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 1)]))
  (put events (record [event "system-prompt/assemble"] [handler (js "dsh/ops/payload.cjs" "listener" h "system-prompt/assemble" 0)])))

;; 部件: consumer-standard:tools#linux:0/win32:1 -- standard 模式替换官方工具.
(define-plugin edsl-ops-standard-replace
  #:host dsh
  #:local (opsctx)
  #:inject (tools events)
  #:optional (agents)
  (r <- read opsctx)
  (s0 <- read tools)
  (o0 <- read? agents)
  (platform-case
   [(linux)
    (h <- resource "dsh/ops/part.cjs" (field r engine) (record [tools s0] [agents o0]) "consumer-standard" "tools" 0
         (record [events (list "agent/created" "agent/disposed" "session/event")]
                 [sections (list)] [provides (list)] [typert (list)] [dispatch 1]
                 [injects (list)]))
    (put events (record [event "agent/created"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/created" 0)]))
    (put events (record [event "agent/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/disposed" 0)]))
    (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 0)]))]
   [(win32)
    (h <- resource "dsh/ops/part.cjs" (field r engine) (record [tools s0] [agents o0]) "consumer-standard" "tools" 1
         (record [events (list "agent/created" "agent/disposed" "session/event")]
                 [sections (list)] [provides (list)] [typert (list)] [dispatch 1]
                 [injects (list)]))
    (put events (record [event "agent/created"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/created" 0)]))
    (put events (record [event "agent/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/disposed" 0)]))
    (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 0)]))]))

;; 部件: consumer-ptc:tools,systemPrompt,sandboxPolicy,subprocess#0 -- ptc 模式.
(define-plugin edsl-ops-ptc
  #:host dsh
  #:local (opsctx)
  #:inject (tools systemPrompt sandboxPolicy subprocess events)
  #:optional (agents ptcRuntime)
  (r <- read opsctx)
  (s0 <- read tools)
  (s1 <- read systemPrompt)
  (s2 <- read sandboxPolicy)
  (s3 <- read subprocess)
  (o0 <- read? agents)
  (o1 <- read? ptcRuntime)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [tools s0] [systemPrompt s1] [sandboxPolicy s2] [subprocess s3] [agents o0] [ptcRuntime o1]) "consumer-ptc" "tools,systemPrompt,sandboxPolicy,subprocess" 0
       (record [events (list "agent/created" "agent/disposed" "session/disposed" "session/event" "session/event" "system-prompt/assemble" "system-prompt/change")]
               [sections (list "dsh-ops:repository-tooling:mode-ptc")] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)]))
  (put systemPrompt (record [name "dsh-ops:repository-tooling:mode-ptc"] [define (js "dsh/ops/payload.cjs" "section" h 0)]))
  (put events (record [event "agent/created"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/created" 0)]))
  (put events (record [event "agent/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/disposed" 0)]))
  (put events (record [event "session/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/disposed" 0)]))
  (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 0)]))
  (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 1)]))
  (put events (record [event "system-prompt/assemble"] [handler (js "dsh/ops/payload.cjs" "listener" h "system-prompt/assemble" 0)]))
  (put events (record [event "system-prompt/change"] [handler (js "dsh/ops/payload.cjs" "listener" h "system-prompt/change" 0)])))

;; 部件: consumer-ops-ptc:tools,systemPrompt,sandboxPolicy,subprocess#0 -- ops-ptc 模式.
(define-plugin edsl-ops-ops-ptc
  #:host dsh
  #:local (opsctx)
  #:inject (tools systemPrompt sandboxPolicy subprocess events)
  #:optional (agents ptcRuntime)
  (r <- read opsctx)
  (s0 <- read tools)
  (s1 <- read systemPrompt)
  (s2 <- read sandboxPolicy)
  (s3 <- read subprocess)
  (o0 <- read? agents)
  (o1 <- read? ptcRuntime)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [tools s0] [systemPrompt s1] [sandboxPolicy s2] [subprocess s3] [agents o0] [ptcRuntime o1]) "consumer-ops-ptc" "tools,systemPrompt,sandboxPolicy,subprocess" 0
       (record [events (list "agent/created" "agent/disposed" "session/disposed" "session/event" "session/event" "system-prompt/assemble" "system-prompt/change")]
               [sections (list "dsh-ops:repository-tooling:mode-ptc")] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)]))
  (put systemPrompt (record [name "dsh-ops:repository-tooling:mode-ptc"] [define (js "dsh/ops/payload.cjs" "section" h 0)]))
  (put events (record [event "agent/created"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/created" 0)]))
  (put events (record [event "agent/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/disposed" 0)]))
  (put events (record [event "session/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/disposed" 0)]))
  (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 0)]))
  (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 1)]))
  (put events (record [event "system-prompt/assemble"] [handler (js "dsh/ops/payload.cjs" "listener" h "system-prompt/assemble" 0)]))
  (put events (record [event "system-prompt/change"] [handler (js "dsh/ops/payload.cjs" "listener" h "system-prompt/change" 0)])))

;; 部件: consumer-cordis:tools,systemPrompt,sandboxPolicy,subprocess#0 -- cordis 模式的文件工具.
(define-plugin edsl-ops-cordis
  #:host dsh
  #:local (opsctx)
  #:inject (tools systemPrompt sandboxPolicy subprocess events)
  #:optional (agents)
  (r <- read opsctx)
  (s0 <- read tools)
  (s1 <- read systemPrompt)
  (s2 <- read sandboxPolicy)
  (s3 <- read subprocess)
  (o0 <- read? agents)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [tools s0] [systemPrompt s1] [sandboxPolicy s2] [subprocess s3] [agents o0]) "consumer-cordis" "tools,systemPrompt,sandboxPolicy,subprocess" 0
       (record [events (list "agent/created" "agent/disposed" "session/disposed" "session/event" "session/event" "system-prompt/assemble")]
               [sections (list "dsh-ops:repository-tooling:mode-cordis")] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)]))
  (put systemPrompt (record [name "dsh-ops:repository-tooling:mode-cordis"] [define (js "dsh/ops/payload.cjs" "section" h 0)]))
  (put events (record [event "agent/created"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/created" 0)]))
  (put events (record [event "agent/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/disposed" 0)]))
  (put events (record [event "session/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/disposed" 0)]))
  (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 0)]))
  (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 1)]))
  (put events (record [event "system-prompt/assemble"] [handler (js "dsh/ops/payload.cjs" "listener" h "system-prompt/assemble" 0)])))

;; 部件: consumer-cordis:tools,systemPrompt,sandboxPolicy,subprocess#1 -- cordis 模式的工具发现.
(define-plugin edsl-ops-cordis-discovery
  #:host dsh
  #:local (opsctx)
  #:inject (tools systemPrompt sandboxPolicy subprocess events)
  #:optional (agents)
  (r <- read opsctx)
  (s0 <- read tools)
  (s1 <- read systemPrompt)
  (s2 <- read sandboxPolicy)
  (s3 <- read subprocess)
  (o0 <- read? agents)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [tools s0] [systemPrompt s1] [sandboxPolicy s2] [subprocess s3] [agents o0]) "consumer-cordis" "tools,systemPrompt,sandboxPolicy,subprocess" 1
       (record [events (list "agent/created" "agent/disposed" "session/disposed" "session/event" "session/event" "system-prompt/assemble")]
               [sections (list "dsh-ops:discovery-tools")] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)]))
  (put systemPrompt (record [name "dsh-ops:discovery-tools"] [define (js "dsh/ops/payload.cjs" "section" h 0)]))
  (put events (record [event "agent/created"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/created" 0)]))
  (put events (record [event "agent/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/disposed" 0)]))
  (put events (record [event "session/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/disposed" 0)]))
  (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 0)]))
  (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 1)]))
  (put events (record [event "system-prompt/assemble"] [handler (js "dsh/ops/payload.cjs" "listener" h "system-prompt/assemble" 0)])))

;; 部件: consumer-cordis:tools#linux:0/win32:1 -- cordis 模式替换官方工具.
(define-plugin edsl-ops-cordis-replace
  #:host dsh
  #:local (opsctx)
  #:inject (tools events)
  #:optional (agents)
  (r <- read opsctx)
  (s0 <- read tools)
  (o0 <- read? agents)
  (platform-case
   [(linux)
    (h <- resource "dsh/ops/part.cjs" (field r engine) (record [tools s0] [agents o0]) "consumer-cordis" "tools" 0
         (record [events (list "agent/created" "agent/disposed" "session/event")]
                 [sections (list)] [provides (list)] [typert (list)] [dispatch 1]
                 [injects (list)]))
    (put events (record [event "agent/created"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/created" 0)]))
    (put events (record [event "agent/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/disposed" 0)]))
    (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 0)]))]
   [(win32)
    (h <- resource "dsh/ops/part.cjs" (field r engine) (record [tools s0] [agents o0]) "consumer-cordis" "tools" 1
         (record [events (list "agent/created" "agent/disposed" "session/event")]
                 [sections (list)] [provides (list)] [typert (list)] [dispatch 1]
                 [injects (list)]))
    (put events (record [event "agent/created"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/created" 0)]))
    (put events (record [event "agent/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/disposed" 0)]))
    (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 0)]))]))

;; 部件: consumer-minimal:tools#1 -- minimal 模式隐藏官方的 Windows shell.
(define-plugin edsl-ops-minimal-replace
  #:host dsh
  #:platform (win32)
  #:local (opsctx)
  #:inject (tools events)
  #:optional (agents)
  (r <- read opsctx)
  (s0 <- read tools)
  (o0 <- read? agents)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [tools s0] [agents o0]) "consumer-minimal" "tools" 1
       (record [events (list "agent/created" "agent/disposed" "session/event")]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 1]
               [injects (list)]))
  (put events (record [event "agent/created"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/created" 0)]))
  (put events (record [event "agent/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/disposed" 0)]))
  (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 0)])))

;; 部件: consumer-ptc:tools#1 -- ptc 模式隐藏官方的 Windows shell.
(define-plugin edsl-ops-ptc-replace
  #:host dsh
  #:platform (win32)
  #:local (opsctx)
  #:inject (tools events)
  #:optional (agents)
  (r <- read opsctx)
  (s0 <- read tools)
  (o0 <- read? agents)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [tools s0] [agents o0]) "consumer-ptc" "tools" 1
       (record [events (list "agent/created" "agent/disposed" "session/event")]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 1]
               [injects (list)]))
  (put events (record [event "agent/created"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/created" 0)]))
  (put events (record [event "agent/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/disposed" 0)]))
  (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 0)])))

;; 部件: consumer-ops-ptc:tools#1 -- ops-ptc 模式隐藏官方的 Windows shell.
(define-plugin edsl-ops-ops-ptc-replace
  #:host dsh
  #:platform (win32)
  #:local (opsctx)
  #:inject (tools events)
  #:optional (agents)
  (r <- read opsctx)
  (s0 <- read tools)
  (o0 <- read? agents)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [tools s0] [agents o0]) "consumer-ops-ptc" "tools" 1
       (record [events (list "agent/created" "agent/disposed" "session/event")]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 1]
               [injects (list)]))
  (put events (record [event "agent/created"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/created" 0)]))
  (put events (record [event "agent/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/disposed" 0)]))
  (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 0)])))

;; 部件: consumer-minimal:sandboxPolicy,tools#0 -- minimal 模式执行 shell 类工具前准备工作区的 ACL (workspace-preparation.js).
(define-plugin edsl-ops-minimal-workspace
  #:host dsh
  #:platform (win32)
  #:local (opsctx)
  #:inject (sandboxPolicy tools events)
  (r <- read opsctx)
  (s0 <- read sandboxPolicy)
  (s1 <- read tools)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [sandboxPolicy s0] [tools s1]) "consumer-minimal" "sandboxPolicy,tools" 0
       (record [events (list "tools/execute")]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)]))
  (put events (record [event "tools/execute"] [handler (js "dsh/ops/payload.cjs" "listener" h "tools/execute" 0)])))

;; 部件: consumer-minimal:tools#0 -- minimal 模式的会话 Bash (session-shells.js 的 mountSessionBash).
(define-plugin edsl-ops-minimal-bash
  #:host dsh
  #:platform (win32)
  #:local (opsctx)
  #:inject (tools events)
  #:optional (agents sandboxPolicy sandbox subprocess)
  #:provide (opspart)
  (r <- read opsctx)
  (s0 <- read tools)
  (o0 <- read? agents)
  (o1 <- read? sandboxPolicy)
  (o2 <- read? sandbox)
  (o3 <- read? subprocess)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [tools s0] [agents o0] [sandboxPolicy o1] [sandbox o2] [subprocess o3]) "consumer-minimal" "tools" 0
       (record [events (list "agent/created" "agent/disposed" "session/event")]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list "sandbox" "jobs" "sandboxPolicy,subprocess")]))
  (provide opspart (record [part h]))
  (put events (record [event "agent/created"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/created" 0)]))
  (put events (record [event "agent/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/disposed" 0)]))
  (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 0)]))
  (spawn edsl-ops-minimal-bash-sandbox)
  (spawn edsl-ops-minimal-bash-jobs)
  (spawn edsl-ops-minimal-bash-authority))

;; 部件: consumer-minimal:tools#0 / sandbox#0 -- 沙箱在场时重新协调.
(define-plugin edsl-ops-minimal-bash-sandbox
  #:host dsh
  #:platform (win32)
  #:local (opspart)
  #:inject (sandbox)
  (r <- read opspart)
  (s0 <- read sandbox)
  (resource "dsh/ops/part.cjs" (field r part) (record [sandbox s0]) "" "sandbox" 0
       (record [events (list)]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)])))

;; 部件: consumer-minimal:tools#0 / jobs#0 -- 任务服务在场时记下它.
(define-plugin edsl-ops-minimal-bash-jobs
  #:host dsh
  #:platform (win32)
  #:local (opspart)
  #:inject (jobs)
  (r <- read opspart)
  (s0 <- read jobs)
  (resource "dsh/ops/part.cjs" (field r part) (record [jobs s0]) "" "jobs" 0
       (record [events (list)]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)])))

;; 部件: consumer-minimal:tools#0 / sandboxPolicy,subprocess#0 -- 权限与执行器在场时才发布 Bash.
(define-plugin edsl-ops-minimal-bash-authority
  #:host dsh
  #:platform (win32)
  #:local (opspart)
  #:inject (sandboxPolicy subprocess)
  (r <- read opspart)
  (s0 <- read sandboxPolicy)
  (s1 <- read subprocess)
  (resource "dsh/ops/part.cjs" (field r part) (record [sandboxPolicy s0] [subprocess s1]) "" "sandboxPolicy,subprocess" 0
       (record [events (list)]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)])))

;; 部件: consumer-minimal:tools,systemPrompt#0 -- minimal 模式的 Bash 提示段与任务等待的提示 (job-wait-guidance.js).
(define-plugin edsl-ops-minimal-guidance
  #:host dsh
  #:platform (win32)
  #:local (opsctx)
  #:inject (tools systemPrompt events)
  (r <- read opsctx)
  (s0 <- read tools)
  (s1 <- read systemPrompt)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [tools s0] [systemPrompt s1]) "consumer-minimal" "tools,systemPrompt" 0
       (record [events (list "tools/post-execute")]
               [sections (list "dsh-ops:tool-bash:minimal")] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)]))
  (put systemPrompt (record [name "dsh-ops:tool-bash:minimal"] [define (js "dsh/ops/payload.cjs" "section" h 0)]))
  (put events (record [event "tools/post-execute"] [handler (js "dsh/ops/payload.cjs" "listener" h "tools/post-execute" 0)])))

;; 部件: consumer-standard:sandboxPolicy,tools#0 -- standard 模式执行 shell 类工具前准备工作区的 ACL (workspace-preparation.js).
(define-plugin edsl-ops-standard-workspace
  #:host dsh
  #:platform (win32)
  #:local (opsctx)
  #:inject (sandboxPolicy tools events)
  (r <- read opsctx)
  (s0 <- read sandboxPolicy)
  (s1 <- read tools)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [sandboxPolicy s0] [tools s1]) "consumer-standard" "sandboxPolicy,tools" 0
       (record [events (list "tools/execute")]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)]))
  (put events (record [event "tools/execute"] [handler (js "dsh/ops/payload.cjs" "listener" h "tools/execute" 0)])))

;; 部件: consumer-standard:tools#0 -- standard 模式的会话 Bash (session-shells.js 的 mountSessionBash).
(define-plugin edsl-ops-standard-bash
  #:host dsh
  #:platform (win32)
  #:local (opsctx)
  #:inject (tools events)
  #:optional (agents sandboxPolicy sandbox subprocess)
  #:provide (opspart)
  (r <- read opsctx)
  (s0 <- read tools)
  (o0 <- read? agents)
  (o1 <- read? sandboxPolicy)
  (o2 <- read? sandbox)
  (o3 <- read? subprocess)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [tools s0] [agents o0] [sandboxPolicy o1] [sandbox o2] [subprocess o3]) "consumer-standard" "tools" 0
       (record [events (list "agent/created" "agent/disposed" "session/event")]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list "sandbox" "jobs" "sandboxPolicy,subprocess")]))
  (provide opspart (record [part h]))
  (put events (record [event "agent/created"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/created" 0)]))
  (put events (record [event "agent/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/disposed" 0)]))
  (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 0)]))
  (spawn edsl-ops-standard-bash-sandbox)
  (spawn edsl-ops-standard-bash-jobs)
  (spawn edsl-ops-standard-bash-authority))

;; 部件: consumer-standard:tools#0 / sandbox#0 -- 沙箱在场时重新协调.
(define-plugin edsl-ops-standard-bash-sandbox
  #:host dsh
  #:platform (win32)
  #:local (opspart)
  #:inject (sandbox)
  (r <- read opspart)
  (s0 <- read sandbox)
  (resource "dsh/ops/part.cjs" (field r part) (record [sandbox s0]) "" "sandbox" 0
       (record [events (list)]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)])))

;; 部件: consumer-standard:tools#0 / jobs#0 -- 任务服务在场时记下它.
(define-plugin edsl-ops-standard-bash-jobs
  #:host dsh
  #:platform (win32)
  #:local (opspart)
  #:inject (jobs)
  (r <- read opspart)
  (s0 <- read jobs)
  (resource "dsh/ops/part.cjs" (field r part) (record [jobs s0]) "" "jobs" 0
       (record [events (list)]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)])))

;; 部件: consumer-standard:tools#0 / sandboxPolicy,subprocess#0 -- 权限与执行器在场时才发布 Bash.
(define-plugin edsl-ops-standard-bash-authority
  #:host dsh
  #:platform (win32)
  #:local (opspart)
  #:inject (sandboxPolicy subprocess)
  (r <- read opspart)
  (s0 <- read sandboxPolicy)
  (s1 <- read subprocess)
  (resource "dsh/ops/part.cjs" (field r part) (record [sandboxPolicy s0] [subprocess s1]) "" "sandboxPolicy,subprocess" 0
       (record [events (list)]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)])))

;; 部件: consumer-standard:tools,systemPrompt#0 -- standard 模式的 Bash 提示段与任务等待的提示 (job-wait-guidance.js).
(define-plugin edsl-ops-standard-guidance
  #:host dsh
  #:platform (win32)
  #:local (opsctx)
  #:inject (tools systemPrompt events)
  (r <- read opsctx)
  (s0 <- read tools)
  (s1 <- read systemPrompt)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [tools s0] [systemPrompt s1]) "consumer-standard" "tools,systemPrompt" 0
       (record [events (list "tools/post-execute")]
               [sections (list "dsh-ops:tool-bash:standard")] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)]))
  (put systemPrompt (record [name "dsh-ops:tool-bash:standard"] [define (js "dsh/ops/payload.cjs" "section" h 0)]))
  (put events (record [event "tools/post-execute"] [handler (js "dsh/ops/payload.cjs" "listener" h "tools/post-execute" 0)])))

;; 部件: consumer-ptc:sandboxPolicy,tools#0 -- ptc 模式执行 shell 类工具前准备工作区的 ACL (workspace-preparation.js).
(define-plugin edsl-ops-ptc-workspace
  #:host dsh
  #:platform (win32)
  #:local (opsctx)
  #:inject (sandboxPolicy tools events)
  (r <- read opsctx)
  (s0 <- read sandboxPolicy)
  (s1 <- read tools)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [sandboxPolicy s0] [tools s1]) "consumer-ptc" "sandboxPolicy,tools" 0
       (record [events (list "tools/execute")]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)]))
  (put events (record [event "tools/execute"] [handler (js "dsh/ops/payload.cjs" "listener" h "tools/execute" 0)])))

;; 部件: consumer-ptc:tools#0 -- ptc 模式的会话 Bash (session-shells.js 的 mountSessionBash).
(define-plugin edsl-ops-ptc-bash
  #:host dsh
  #:platform (win32)
  #:local (opsctx)
  #:inject (tools events)
  #:optional (agents sandboxPolicy sandbox subprocess)
  #:provide (opspart)
  (r <- read opsctx)
  (s0 <- read tools)
  (o0 <- read? agents)
  (o1 <- read? sandboxPolicy)
  (o2 <- read? sandbox)
  (o3 <- read? subprocess)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [tools s0] [agents o0] [sandboxPolicy o1] [sandbox o2] [subprocess o3]) "consumer-ptc" "tools" 0
       (record [events (list "agent/created" "agent/disposed" "session/event")]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list "sandbox" "jobs" "sandboxPolicy,subprocess")]))
  (provide opspart (record [part h]))
  (put events (record [event "agent/created"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/created" 0)]))
  (put events (record [event "agent/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/disposed" 0)]))
  (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 0)]))
  (spawn edsl-ops-ptc-bash-sandbox)
  (spawn edsl-ops-ptc-bash-jobs)
  (spawn edsl-ops-ptc-bash-authority))

;; 部件: consumer-ptc:tools#0 / sandbox#0 -- 沙箱在场时重新协调.
(define-plugin edsl-ops-ptc-bash-sandbox
  #:host dsh
  #:platform (win32)
  #:local (opspart)
  #:inject (sandbox)
  (r <- read opspart)
  (s0 <- read sandbox)
  (resource "dsh/ops/part.cjs" (field r part) (record [sandbox s0]) "" "sandbox" 0
       (record [events (list)]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)])))

;; 部件: consumer-ptc:tools#0 / jobs#0 -- 任务服务在场时记下它.
(define-plugin edsl-ops-ptc-bash-jobs
  #:host dsh
  #:platform (win32)
  #:local (opspart)
  #:inject (jobs)
  (r <- read opspart)
  (s0 <- read jobs)
  (resource "dsh/ops/part.cjs" (field r part) (record [jobs s0]) "" "jobs" 0
       (record [events (list)]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)])))

;; 部件: consumer-ptc:tools#0 / sandboxPolicy,subprocess#0 -- 权限与执行器在场时才发布 Bash.
(define-plugin edsl-ops-ptc-bash-authority
  #:host dsh
  #:platform (win32)
  #:local (opspart)
  #:inject (sandboxPolicy subprocess)
  (r <- read opspart)
  (s0 <- read sandboxPolicy)
  (s1 <- read subprocess)
  (resource "dsh/ops/part.cjs" (field r part) (record [sandboxPolicy s0] [subprocess s1]) "" "sandboxPolicy,subprocess" 0
       (record [events (list)]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)])))

;; 部件: consumer-ptc:tools,systemPrompt#0 -- ptc 模式的 Bash 提示段与任务等待的提示 (job-wait-guidance.js).
(define-plugin edsl-ops-ptc-guidance
  #:host dsh
  #:platform (win32)
  #:local (opsctx)
  #:inject (tools systemPrompt events)
  (r <- read opsctx)
  (s0 <- read tools)
  (s1 <- read systemPrompt)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [tools s0] [systemPrompt s1]) "consumer-ptc" "tools,systemPrompt" 0
       (record [events (list "tools/post-execute")]
               [sections (list "dsh-ops:tool-bash:ptc")] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)]))
  (put systemPrompt (record [name "dsh-ops:tool-bash:ptc"] [define (js "dsh/ops/payload.cjs" "section" h 0)]))
  (put events (record [event "tools/post-execute"] [handler (js "dsh/ops/payload.cjs" "listener" h "tools/post-execute" 0)])))

;; 部件: consumer-ptc:sandboxPolicy,tools#1 -- ptc 模式的第二个工作区准备.
(define-plugin edsl-ops-ptc-workspace-2
  #:host dsh
  #:platform (win32)
  #:local (opsctx)
  #:inject (sandboxPolicy tools events)
  (r <- read opsctx)
  (s0 <- read sandboxPolicy)
  (s1 <- read tools)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [sandboxPolicy s0] [tools s1]) "consumer-ptc" "sandboxPolicy,tools" 1
       (record [events (list "tools/execute")]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)]))
  (put events (record [event "tools/execute"] [handler (js "dsh/ops/payload.cjs" "listener" h "tools/execute" 0)])))

;; 部件: consumer-ops-ptc:sandboxPolicy,tools#0 -- ops-ptc 模式执行 shell 类工具前准备工作区的 ACL (workspace-preparation.js).
(define-plugin edsl-ops-ops-ptc-workspace
  #:host dsh
  #:platform (win32)
  #:local (opsctx)
  #:inject (sandboxPolicy tools events)
  (r <- read opsctx)
  (s0 <- read sandboxPolicy)
  (s1 <- read tools)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [sandboxPolicy s0] [tools s1]) "consumer-ops-ptc" "sandboxPolicy,tools" 0
       (record [events (list "tools/execute")]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)]))
  (put events (record [event "tools/execute"] [handler (js "dsh/ops/payload.cjs" "listener" h "tools/execute" 0)])))

;; 部件: consumer-ops-ptc:tools#0 -- ops-ptc 模式的会话 Bash (session-shells.js 的 mountSessionBash).
(define-plugin edsl-ops-ops-ptc-bash
  #:host dsh
  #:platform (win32)
  #:local (opsctx)
  #:inject (tools events)
  #:optional (agents sandboxPolicy sandbox subprocess)
  #:provide (opspart)
  (r <- read opsctx)
  (s0 <- read tools)
  (o0 <- read? agents)
  (o1 <- read? sandboxPolicy)
  (o2 <- read? sandbox)
  (o3 <- read? subprocess)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [tools s0] [agents o0] [sandboxPolicy o1] [sandbox o2] [subprocess o3]) "consumer-ops-ptc" "tools" 0
       (record [events (list "agent/created" "agent/disposed" "session/event")]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list "sandbox" "jobs" "sandboxPolicy,subprocess")]))
  (provide opspart (record [part h]))
  (put events (record [event "agent/created"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/created" 0)]))
  (put events (record [event "agent/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/disposed" 0)]))
  (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 0)]))
  (spawn edsl-ops-ops-ptc-bash-sandbox)
  (spawn edsl-ops-ops-ptc-bash-jobs)
  (spawn edsl-ops-ops-ptc-bash-authority))

;; 部件: consumer-ops-ptc:tools#0 / sandbox#0 -- 沙箱在场时重新协调.
(define-plugin edsl-ops-ops-ptc-bash-sandbox
  #:host dsh
  #:platform (win32)
  #:local (opspart)
  #:inject (sandbox)
  (r <- read opspart)
  (s0 <- read sandbox)
  (resource "dsh/ops/part.cjs" (field r part) (record [sandbox s0]) "" "sandbox" 0
       (record [events (list)]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)])))

;; 部件: consumer-ops-ptc:tools#0 / jobs#0 -- 任务服务在场时记下它.
(define-plugin edsl-ops-ops-ptc-bash-jobs
  #:host dsh
  #:platform (win32)
  #:local (opspart)
  #:inject (jobs)
  (r <- read opspart)
  (s0 <- read jobs)
  (resource "dsh/ops/part.cjs" (field r part) (record [jobs s0]) "" "jobs" 0
       (record [events (list)]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)])))

;; 部件: consumer-ops-ptc:tools#0 / sandboxPolicy,subprocess#0 -- 权限与执行器在场时才发布 Bash.
(define-plugin edsl-ops-ops-ptc-bash-authority
  #:host dsh
  #:platform (win32)
  #:local (opspart)
  #:inject (sandboxPolicy subprocess)
  (r <- read opspart)
  (s0 <- read sandboxPolicy)
  (s1 <- read subprocess)
  (resource "dsh/ops/part.cjs" (field r part) (record [sandboxPolicy s0] [subprocess s1]) "" "sandboxPolicy,subprocess" 0
       (record [events (list)]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)])))

;; 部件: consumer-ops-ptc:tools,systemPrompt#0 -- ops-ptc 模式的 Bash 提示段与任务等待的提示 (job-wait-guidance.js).
(define-plugin edsl-ops-ops-ptc-guidance
  #:host dsh
  #:platform (win32)
  #:local (opsctx)
  #:inject (tools systemPrompt events)
  (r <- read opsctx)
  (s0 <- read tools)
  (s1 <- read systemPrompt)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [tools s0] [systemPrompt s1]) "consumer-ops-ptc" "tools,systemPrompt" 0
       (record [events (list "tools/post-execute")]
               [sections (list "dsh-ops:tool-bash:ops-ptc")] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)]))
  (put systemPrompt (record [name "dsh-ops:tool-bash:ops-ptc"] [define (js "dsh/ops/payload.cjs" "section" h 0)]))
  (put events (record [event "tools/post-execute"] [handler (js "dsh/ops/payload.cjs" "listener" h "tools/post-execute" 0)])))

;; 部件: consumer-ops-ptc:sandboxPolicy,tools#1 -- ops-ptc 模式的第二个工作区准备.
(define-plugin edsl-ops-ops-ptc-workspace-2
  #:host dsh
  #:platform (win32)
  #:local (opsctx)
  #:inject (sandboxPolicy tools events)
  (r <- read opsctx)
  (s0 <- read sandboxPolicy)
  (s1 <- read tools)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [sandboxPolicy s0] [tools s1]) "consumer-ops-ptc" "sandboxPolicy,tools" 1
       (record [events (list "tools/execute")]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)]))
  (put events (record [event "tools/execute"] [handler (js "dsh/ops/payload.cjs" "listener" h "tools/execute" 0)])))

;; 部件: consumer-cordis:sandboxPolicy,tools#0 -- cordis 模式执行 shell 类工具前准备工作区的 ACL (workspace-preparation.js).
(define-plugin edsl-ops-cordis-workspace
  #:host dsh
  #:platform (win32)
  #:local (opsctx)
  #:inject (sandboxPolicy tools events)
  (r <- read opsctx)
  (s0 <- read sandboxPolicy)
  (s1 <- read tools)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [sandboxPolicy s0] [tools s1]) "consumer-cordis" "sandboxPolicy,tools" 0
       (record [events (list "tools/execute")]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)]))
  (put events (record [event "tools/execute"] [handler (js "dsh/ops/payload.cjs" "listener" h "tools/execute" 0)])))

;; 部件: consumer-cordis:tools#0 -- cordis 模式的会话 Bash (session-shells.js 的 mountSessionBash).
(define-plugin edsl-ops-cordis-bash
  #:host dsh
  #:platform (win32)
  #:local (opsctx)
  #:inject (tools events)
  #:optional (agents sandboxPolicy sandbox subprocess)
  #:provide (opspart)
  (r <- read opsctx)
  (s0 <- read tools)
  (o0 <- read? agents)
  (o1 <- read? sandboxPolicy)
  (o2 <- read? sandbox)
  (o3 <- read? subprocess)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [tools s0] [agents o0] [sandboxPolicy o1] [sandbox o2] [subprocess o3]) "consumer-cordis" "tools" 0
       (record [events (list "agent/created" "agent/disposed" "session/event")]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list "sandbox" "jobs" "sandboxPolicy,subprocess")]))
  (provide opspart (record [part h]))
  (put events (record [event "agent/created"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/created" 0)]))
  (put events (record [event "agent/disposed"] [handler (js "dsh/ops/payload.cjs" "listener" h "agent/disposed" 0)]))
  (put events (record [event "session/event"] [handler (js "dsh/ops/payload.cjs" "listener" h "session/event" 0)]))
  (spawn edsl-ops-cordis-bash-sandbox)
  (spawn edsl-ops-cordis-bash-jobs)
  (spawn edsl-ops-cordis-bash-authority))

;; 部件: consumer-cordis:tools#0 / sandbox#0 -- 沙箱在场时重新协调.
(define-plugin edsl-ops-cordis-bash-sandbox
  #:host dsh
  #:platform (win32)
  #:local (opspart)
  #:inject (sandbox)
  (r <- read opspart)
  (s0 <- read sandbox)
  (resource "dsh/ops/part.cjs" (field r part) (record [sandbox s0]) "" "sandbox" 0
       (record [events (list)]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)])))

;; 部件: consumer-cordis:tools#0 / jobs#0 -- 任务服务在场时记下它.
(define-plugin edsl-ops-cordis-bash-jobs
  #:host dsh
  #:platform (win32)
  #:local (opspart)
  #:inject (jobs)
  (r <- read opspart)
  (s0 <- read jobs)
  (resource "dsh/ops/part.cjs" (field r part) (record [jobs s0]) "" "jobs" 0
       (record [events (list)]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)])))

;; 部件: consumer-cordis:tools#0 / sandboxPolicy,subprocess#0 -- 权限与执行器在场时才发布 Bash.
(define-plugin edsl-ops-cordis-bash-authority
  #:host dsh
  #:platform (win32)
  #:local (opspart)
  #:inject (sandboxPolicy subprocess)
  (r <- read opspart)
  (s0 <- read sandboxPolicy)
  (s1 <- read subprocess)
  (resource "dsh/ops/part.cjs" (field r part) (record [sandboxPolicy s0] [subprocess s1]) "" "sandboxPolicy,subprocess" 0
       (record [events (list)]
               [sections (list)] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)])))

;; 部件: consumer-cordis:tools,systemPrompt#0 -- cordis 模式的 Bash 提示段与任务等待的提示 (job-wait-guidance.js).
(define-plugin edsl-ops-cordis-guidance
  #:host dsh
  #:platform (win32)
  #:local (opsctx)
  #:inject (tools systemPrompt events)
  (r <- read opsctx)
  (s0 <- read tools)
  (s1 <- read systemPrompt)
  (h <- resource "dsh/ops/part.cjs" (field r engine) (record [tools s0] [systemPrompt s1]) "consumer-cordis" "tools,systemPrompt" 0
       (record [events (list "tools/post-execute")]
               [sections (list "dsh-ops:tool-bash:cordis")] [provides (list)] [typert (list)] [dispatch 0]
               [injects (list)]))
  (put systemPrompt (record [name "dsh-ops:tool-bash:cordis"] [define (js "dsh/ops/payload.cjs" "section" h 0)]))
  (put events (record [event "tools/post-execute"] [handler (js "dsh/ops/payload.cjs" "listener" h "tools/post-execute" 0)])))

;; 外层: 原插件的 apply (root 资源; tools 只用来取真实的 Cordis 根, 见 engine.cjs), 句柄经私有键 opsctx 交给子 fiber;
;; 元层的 internal/dispatch 换成这里一个公开的 tools/change 监听器 (prepend), 交给各部件记下的回调.
;; 每个 agent 一个成员, 预设是哪个模式的就获取那个模式的 cover; 没有预设登记处时, 没有预设的 agent 归 standard.
;; 会话换了预设, 条目变了, 成员按新预设重新加载: 旧模式的 cover 释放 (那个模式撤下工具), 新模式的获取.
(define-plugin edsl-ops
  #:host dsh
  #:inject (tools events)
  #:optional (agentPresets sessionProjections)
  #:provide (opsctx)
  (t <- read tools)
  (a <- read? agentPresets)
  (j <- read? sessionProjections)
  (platform-case
   [(linux)
    (e <- resource "dsh/ops/root.cjs" (record [tools t] [agentPresets a] [sessionProjections j])
         (record [children (list "runtime-settings" "consumer-minimal" "consumer-standard" "consumer-ptc" "consumer-ops-ptc" "consumer-cordis")]
                 [injects (list
                                "root:agentPresets"
                                "runtime-settings:typert,subprocess"
                                "consumer-minimal:tools,systemPrompt,sandboxPolicy,subprocess"
                                "consumer-standard:tools,systemPrompt,sandboxPolicy,subprocess"
                                "consumer-standard:tools,systemPrompt,sandboxPolicy,subprocess"
                                "consumer-standard:tools"
                                "consumer-ptc:tools,systemPrompt,sandboxPolicy,subprocess"
                                "consumer-ops-ptc:tools,systemPrompt,sandboxPolicy,subprocess"
                                "consumer-cordis:tools,systemPrompt,sandboxPolicy,subprocess"
                                "consumer-cordis:tools,systemPrompt,sandboxPolicy,subprocess"
                                "consumer-cordis:tools")]))
    (provide opsctx (record [engine e]))
    (put events (record [event "tools/change"] [handler (js "dsh/ops/payload.cjs" "toolChange" e)] [prepend #t]))
    (spawn edsl-ops-preset)
    (spawn edsl-ops-settings)
    (spawn edsl-ops-minimal)
    (spawn edsl-ops-standard)
    (spawn edsl-ops-standard-discovery)
    (spawn edsl-ops-standard-replace)
    (spawn edsl-ops-ptc)
    (spawn edsl-ops-ops-ptc)
    (spawn edsl-ops-cordis)
    (spawn edsl-ops-cordis-discovery)
    (spawn edsl-ops-cordis-replace)
    (each agent (g)
      (v <- entry)
      (when (eq? (field v preset) "minimal") (resource "dsh/ops/cover.cjs" e "minimal" g))
      (when (eq? (field v preset) "standard") (resource "dsh/ops/cover.cjs" e "standard" g))
      (when (eq? (field v preset) "ptc") (resource "dsh/ops/cover.cjs" e "ptc" g))
      (when (eq? (field v preset) "ops-ptc") (resource "dsh/ops/cover.cjs" e "ops-ptc" g))
      (when (eq? (field v preset) "cordis") (resource "dsh/ops/cover.cjs" e "cordis" g))
      (when (not (present? a)) (when (not (present? (field v preset))) (resource "dsh/ops/cover.cjs" e "standard" g))))]
   [(win32)
    (e <- resource "dsh/ops/root.cjs" (record [tools t] [agentPresets a] [sessionProjections j])
         (record [children (list "runtime-settings" "consumer-minimal" "consumer-standard" "consumer-ptc" "consumer-ops-ptc" "consumer-cordis")]
                 [injects (list
                                "root:agentPresets"
                                "runtime-settings:typert,subprocess"
                                "consumer-minimal:sandboxPolicy,tools"
                                "consumer-minimal:tools"
                                "consumer-minimal:tools,systemPrompt"
                                "consumer-minimal:tools,systemPrompt,sandboxPolicy,subprocess"
                                "consumer-minimal:tools"
                                "consumer-standard:sandboxPolicy,tools"
                                "consumer-standard:tools"
                                "consumer-standard:tools,systemPrompt"
                                "consumer-standard:tools,systemPrompt,sandboxPolicy,subprocess"
                                "consumer-standard:tools,systemPrompt,sandboxPolicy,subprocess"
                                "consumer-standard:tools"
                                "consumer-ptc:sandboxPolicy,tools"
                                "consumer-ptc:tools"
                                "consumer-ptc:tools,systemPrompt"
                                "consumer-ptc:sandboxPolicy,tools"
                                "consumer-ptc:tools,systemPrompt,sandboxPolicy,subprocess"
                                "consumer-ptc:tools"
                                "consumer-ops-ptc:sandboxPolicy,tools"
                                "consumer-ops-ptc:tools"
                                "consumer-ops-ptc:tools,systemPrompt"
                                "consumer-ops-ptc:sandboxPolicy,tools"
                                "consumer-ops-ptc:tools,systemPrompt,sandboxPolicy,subprocess"
                                "consumer-ops-ptc:tools"
                                "consumer-cordis:sandboxPolicy,tools"
                                "consumer-cordis:tools"
                                "consumer-cordis:tools,systemPrompt"
                                "consumer-cordis:tools,systemPrompt,sandboxPolicy,subprocess"
                                "consumer-cordis:tools,systemPrompt,sandboxPolicy,subprocess"
                                "consumer-cordis:tools")]))
    (provide opsctx (record [engine e]))
    (put events (record [event "tools/change"] [handler (js "dsh/ops/payload.cjs" "toolChange" e)] [prepend #t]))
    (spawn edsl-ops-preset)
    (spawn edsl-ops-settings)
    (spawn edsl-ops-minimal)
    (spawn edsl-ops-standard)
    (spawn edsl-ops-standard-discovery)
    (spawn edsl-ops-standard-replace)
    (spawn edsl-ops-ptc)
    (spawn edsl-ops-ops-ptc)
    (spawn edsl-ops-cordis)
    (spawn edsl-ops-cordis-discovery)
    (spawn edsl-ops-cordis-replace)
    (spawn edsl-ops-minimal-replace)
    (spawn edsl-ops-ptc-replace)
    (spawn edsl-ops-ops-ptc-replace)
    (spawn edsl-ops-minimal-workspace)
    (spawn edsl-ops-minimal-bash)
    (spawn edsl-ops-minimal-guidance)
    (spawn edsl-ops-standard-workspace)
    (spawn edsl-ops-standard-bash)
    (spawn edsl-ops-standard-guidance)
    (spawn edsl-ops-ptc-workspace)
    (spawn edsl-ops-ptc-bash)
    (spawn edsl-ops-ptc-guidance)
    (spawn edsl-ops-ptc-workspace-2)
    (spawn edsl-ops-ops-ptc-workspace)
    (spawn edsl-ops-ops-ptc-bash)
    (spawn edsl-ops-ops-ptc-guidance)
    (spawn edsl-ops-ops-ptc-workspace-2)
    (spawn edsl-ops-cordis-workspace)
    (spawn edsl-ops-cordis-bash)
    (spawn edsl-ops-cordis-guidance)
    (each agent (g)
      (v <- entry)
      (when (eq? (field v preset) "minimal") (resource "dsh/ops/cover.cjs" e "minimal" g))
      (when (eq? (field v preset) "standard") (resource "dsh/ops/cover.cjs" e "standard" g))
      (when (eq? (field v preset) "ptc") (resource "dsh/ops/cover.cjs" e "ptc" g))
      (when (eq? (field v preset) "ops-ptc") (resource "dsh/ops/cover.cjs" e "ops-ptc" g))
      (when (eq? (field v preset) "cordis") (resource "dsh/ops/cover.cjs" e "cordis" g))
      (when (not (present? a)) (when (not (present? (field v preset))) (resource "dsh/ops/cover.cjs" e "standard" g))))]))
;; <<< 以上由 ../dsh/ops/gen-program.rkt 生成

;; dsh-token-diet 0.1.0 宿主半侧的改写 (docs/EDSL.md 10.38). 业务逻辑原样取自发布包, 见 ../dsh/diet/engine.cjs.
;; 原插件的四个服务与预算守卫共享状态, apply 只跑一次: 外层获取它 (root 资源), 经私有键 diet 把句柄交给载体子 fiber.
;; 原插件在 apply 时 ctx.get 一次 sessionPersistence、agents (晚到即永远不扫描), 这里是外层的可选依赖, 出现或消失时外层重载.
;; 载体: 原插件有 connection 就用它的 RPC 通道, 否则退到 webServer 的 prefix 路由, connection 到来时重装. 这里是一个子 fiber,
;; connection 是可选依赖, 按它在不在选一种载体; connection 出现或消失时只有载体重载, 索引与守卫不动.
(define-plugin edsl-token-diet-carrier
  #:host dsh
  #:local (diet)
  #:inject (webServer)
  #:optional (connection)
  (r <- read diet)
  (w <- read webServer)
  (c <- read? connection)
  (if (present? c)
      ((h <- resource "dsh/diet/carrier.cjs" (field r engine) (record [webServer w] [connection c]) "rpc")
       (put connection (record [channel "/token-diet"] [handler (js "dsh/diet/payload.cjs" "rpc" h)])))
      ((h <- resource "dsh/diet/carrier.cjs" (field r engine) (record [webServer w] [connection c]) "route")
       (put webServer (record [kind "prefix"] [path "/token-diet"] [handler (js "dsh/diet/payload.cjs" "route" h)])))))

(define-plugin edsl-token-diet
  #:host dsh
  #:inject (events)
  #:optional (sessionPersistence agents)
  #:provide (diet)
  (p <- read? sessionPersistence)
  (a <- read? agents)
  (e <- resource "dsh/diet/root.cjs" (record [sessionPersistence p] [agents a])
       (record [events (list "session/event" "session/created" "agent/pre-step")] [injects (list "connection")]))
  (provide diet (record [engine e]))
  (put events (record [event "session/event"] [handler (js "dsh/diet/payload.cjs" "listener" e "session/event")]))
  (put events (record [event "session/created"] [handler (js "dsh/diet/payload.cjs" "listener" e "session/created")]))
  (put events (record [event "agent/pre-step"] [handler (js "dsh/diet/payload.cjs" "listener" e "agent/pre-step")]))
  (spawn edsl-token-diet-carrier))

;; deep-view 0.1.2 宿主半侧的改写 (docs/EDSL.md 10.39, 业务逻辑原样取自发布包, edsl/dsh/view). 原插件一个 fiber 里登记
;; 工具 show_view (撞名时吞掉错误只告警)、一个监听器、一条 connection 上的 Fetch 路由, 三者共享待答视图的存储;
;; 这里 install 只在外层跑一次, 句柄经私有键 deepview 交给两个子 fiber. 工具与路由各在一个子 fiber 里: 撞名只坏那一个,
;; 而且看得见 (FAILED). 闭包在调用期读的服务是子 fiber 的依赖: 工具读可选的 agents, 路由读 sessionController 与 sessions.
;; 工具定义逐字段取自原插件 (defineTool 的结果), test/view.mjs 核对两者相同.
(define-plugin edsl-deep-view-tool
  #:host dsh
  #:local (deepview)
  #:inject (tools)
  #:optional (agents)
  (r <- read deepview)
  (a <- read? agents)
  (h <- resource "dsh/view/part.cjs" (field r engine) (record [agents a]))
  (put tools (record [name "show_view"]
                     [description "Draw a view in the chat as part of your reply: a chart, key numbers, a table, a small calculator the user can try values in, or a choice, confirmation or short form. It appears under your reply for this turn. Use a view when it answers better than text: a chart to compare values or show a trend, inputs with formulas to let the user try numbers (worked out in the page, no new turn), options to let the user pick. Plain rows and columns read fine as a Markdown table, and one number needs no view. Give the answer first, then the view. Never invent data; mark sample numbers and assumptions as such. Do not repeat the same data as text, chart and table. Add only the controls the user needs. A view with options, confirm, form or submit ends your turn, and the answer arrives as the user's next message. Never collect a key, token or password. Keep the view under 8 KB."]
                     [parameters (record [type "object"]
                                         [properties (record [title (record [type "string"]
                                                                          [description "Optional short heading shown above the view"])]
                                                            [view (record [type "object"]
                                                                         [description "One component { type, ...props }. Layout: stack (children, top to bottom) and row (children, side by side, wraps when narrow), 1 to 16 children; the outermost may define let: { name: \"formula\" }. Display: text ({ text: Markdown, tone?: \"muted\" }), metric ({ label, value, tone?: good|warn|bad, caption? }), table ({ columns: [{ key, label }], rows: [[cells]] }), chart ({ kind?: bar|hbar|line|area|donut, categories: [labels], series: [{ name?, values: [numbers] }], unit?, caption? }; donut takes one series), progress ({ label?, percent 0-100, or value with max, valueLabel?, tone? }), callout ({ text, tone?: info|good|warn|bad }), sources ({ items: [{ label, url }] }), html ({ html, summary, height? }: only for what nothing else can draw; it runs sandboxed with no network, cannot submit, and should use the CSS variables --view-ink, --view-ink-2, --view-line, --view-card, --view-accent, --view-green, --view-star, --view-danger). Inputs, which keep their value in the page: slider ({ id, label, min, max, step?, value, unit? }), number ({ id, label, value, min?, max?, step?, unit? }), choice ({ id, label, options: [{ label, value }], value? }), toggle ({ id, label, value? }); an input id is a plain name such as price. A metric value, caption or tone, a text, a progress field, a callout, a table cell or a chart value may be a formula { \"=\": \"expression\" } over input ids and let names: numbers, 'text', + - * / %, < <= > >= == !=, && || !, a ? b : c, and min max abs floor ceil sqrt pow round clamp fixed(x, digits) format(x, digits) percent(x, digits). Answers, which end your turn: options ({ id, options: [{ label, description? }], multi? }), confirm ({ id, confirmLabel?, cancelLabel? }), form ({ id, fields: [{ id, label, placeholder?, value?, multiline?, readOnly? }], submitLabel?, cancelLabel? }), submit ({ id, label }: sends the inputs' values to you)."]
                                                                         [additionalProperties #t])]
                                                            [await_reply (record [type "boolean"]
                                                                                [description "Wait for the user to submit the view. A view with options, confirm, form or submit always waits; a view without them cannot."])])]
                                         [required (list "view")])]
                     [output (record [schema (record [type "string"])]
                                     [render (js "dsh/view/payload.cjs" "tool" h "show_view" "render")]
                                     [presentationMeta (js "dsh/view/payload.cjs" "tool" h "show_view" "presentationMeta")])]
                     [execute (js "dsh/view/payload.cjs" "tool" h "show_view" "execute")])))

(define-plugin edsl-deep-view-api
  #:host dsh
  #:local (deepview)
  #:inject (connection sessionController sessions)
  (r <- read deepview)
  (sc <- read sessionController)
  (ss <- read sessions)
  (h <- resource "dsh/view/part.cjs" (field r engine) (record [sessionController sc] [sessions ss]))
  (put connection (record [path "/api/deep-view"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/view/payload.cjs" "fetch" h "/api/deep-view")])))

(define-plugin edsl-deep-view
  #:host dsh
  #:inject (events)
  #:provide (deepview)
  (e <- resource "dsh/view/root.cjs"
       (record [tools (list "show_view")] [events (list "session/event")] [fetch (list "/api/deep-view")]))
  (provide deepview (record [engine e]))
  (put events (record [event "session/event"] [handler (js "dsh/view/payload.cjs" "listener" e "session/event")]))
  (spawn edsl-deep-view-tool)
  (spawn edsl-deep-view-api))

;; dsh-agent-compare 3.3.0 宿主半侧的改写 (docs/EDSL.md 10.40, 业务逻辑原样取自发布包, edsl/dsh/compare). 原插件的 apply
;; 是异步的, 一个 fiber 里建比较器 (候选会话与预览进程都归它管)、挂两个中间件式监听器、登记两个工具, 再用 ctx.inject 等
;; commands 出现时登记 /ab、等 webServer 与 connection 出现时登记 /agent-compare/api; 闭包在调用期 ctx.get 六个没有声明的服务.
;; 这里 apply 只在外层跑一次 (它当时读的 agents、subagents 是外层的依赖), 句柄经私有键 compare 交给子 fiber:
;; live 读那六个服务 (都可选) 放进假 ctx, 每个工具一个子 fiber, /ab 与路由各一个子 fiber, 在自己的视图里重放原插件的
;; inject 回调. 所以 tools、commands、webServer 或六个服务之一换了, 只重载对应的子 fiber, 比较器与正在跑的候选不动.
;; 工具与命令的定义逐字段取自原插件, test/compare.mjs 核对两者相同.
(define-plugin edsl-agent-compare-live
  #:host dsh
  #:local (compare)
  #:optional (sandbox commands sessionController profileContext workingDirectory llm)
  (r <- read compare)
  (sa0 <- read? sandbox)
  (co1 <- read? commands)
  (se2 <- read? sessionController)
  (pr3 <- read? profileContext)
  (wo4 <- read? workingDirectory)
  (ll5 <- read? llm)
  (resource "dsh/compare/part.cjs" (field r engine) (record [sandbox sa0] [commands co1] [sessionController se2] [profileContext pr3] [workingDirectory wo4] [llm ll5])))

(define-plugin edsl-agent-compare-start
  #:host dsh
  #:local (compare)
  #:inject (tools)
  (r <- read compare)
  (put tools (record [name "agent_compare_start"]
                     [description "Build two to four independent versions of one task (a UI, a page, files or an answer) in isolated copies, run and serve each, and run the same bound checks on each. Use it when the user asks to compare versions or styles, or wants to try several approaches before choosing; do not use it for bug fixes or refactors with a single right answer. Returns immediately after admission with a runId; generation, verification and previews continue in the conversation A|B card while the main conversation remains available. The saved number of versions, styles, blind or open comparison, models and time budget are reused unless explicitly overridden. The user then tries every version, picks one, and reviews adoption. Use agent_compare_status for progress; do not start another comparison to poll. In a blind comparison, never claim which style or model produced which version before the user has chosen."]
                     [parameters (record [type "object"]
                                         [properties (record [task (record [type "string"]
                                                                         [description "The complete task, as the user stated it, plus every requirement and constraint. Every version receives exactly this text."])]
                                                            [time_limit_minutes (record [type "number"]
                                                                                       [description "Optional per-version generation budget, 5 to 120 minutes; defaults to the saved conversation setting."])]
                                                            [mode (record [type "string"]
                                                                         [description "Optional override; defaults to the saved comparison mode. Same-model gives each version a saved style; cross-model uses the saved model for each version."]
                                                                         [enum (list "same-model" "cross-model")])]
                                                            [versions (record [type "number"]
                                                                             [description "Optional number of versions, 2 to 4; defaults to the saved setting. More versions use more model usage."])])]
                                         [required (list "task")])]
                     [output (record [schema (record)]
                                     [render (js "dsh/compare/payload.cjs" "tool" (field r engine) "agent_compare_start" "render")])]
                     [execute (js "dsh/compare/payload.cjs" "tool" (field r engine) "agent_compare_start" "execute")])))

(define-plugin edsl-agent-compare-status
  #:host dsh
  #:local (compare)
  #:inject (tools)
  (r <- read compare)
  (put tools (record [name "agent_compare_status"]
                     [description "Report the state of an AgentCompare run (or the latest one for this main conversation): candidate stages, checks, adoption eligibility, the user's choice and adoption result. Reconcile interruption and owned previews when a previous host has exited. In a blind comparison, style and model names appear only after the user chose; an open comparison shows them throughout."]
                     [parameters (record [type "object"]
                                         [properties (record [run_id (record [type "string"]
                                                                           [description "Run id; omit for the latest run of this conversation."])])])]
                     [output (record [schema (record)]
                                     [render (js "dsh/compare/payload.cjs" "tool" (field r engine) "agent_compare_status" "render")])]
                     [execute (js "dsh/compare/payload.cjs" "tool" (field r engine) "agent_compare_status" "execute")])))

(define-plugin edsl-agent-compare-ab
  #:host dsh
  #:local (compare)
  #:inject (commands)
  (r <- read compare)
  (h <- resource "dsh/compare/sub.cjs" (field r engine) "commands" (record [commands (list "ab")] [routes (list)]) (record))
  (put commands (record [name "ab"]
                        [description "A|B 对比：同一需求做 2–4 版，真跑、验收，盲选或公开对比，再采用到项目"]
                        [input (record [hint "写下需求；模型、时长和示例在输入框上方选择"])]
                        [handler (js "dsh/compare/payload.cjs" "command" h "ab")])))

(define-plugin edsl-agent-compare-api
  #:host dsh
  #:local (compare)
  #:inject (webServer connection)
  (r <- read compare)
  (c <- read connection)
  (h <- resource "dsh/compare/sub.cjs" (field r engine) "webServer+connection"
       (record [commands (list)] [routes (list "/agent-compare/api")]) (record [connection c]))
  (put webServer (record [kind "prefix"] [path "/agent-compare/api"] [handler (js "dsh/compare/payload.cjs" "route" h "/agent-compare/api")])))

(define-plugin edsl-agent-compare
  #:host dsh
  #:inject (agents events)
  #:optional (subagents)
  #:provide (compare)
  (a <- read agents)
  (s <- read? subagents)
  (e <- resource "dsh/compare/root.cjs"
       (record [tools (list "agent_compare_start" "agent_compare_status")]
               [events (list "system-prompt/assemble" "agent/pre-step")]
               [injects (list "commands" "webServer+connection")])
       (record [agents a] [subagents s]))
  (provide compare (record [engine e]))
  (put events (record [event "system-prompt/assemble"] [handler (js "dsh/compare/payload.cjs" "listener" e "system-prompt/assemble")]))
  (put events (record [event "agent/pre-step"] [handler (js "dsh/compare/payload.cjs" "listener" e "agent/pre-step")]))
  (spawn edsl-agent-compare-live)
  (spawn edsl-agent-compare-start)
  (spawn edsl-agent-compare-status)
  (spawn edsl-agent-compare-ab)
  (spawn edsl-agent-compare-api))

;; dsh-plugin-wallpaper-engine 1.4.3 主行的改写 (docs/EDSL.md 10.41, 业务逻辑原样取自发布包, edsl/dsh/wallpaper). 包在
;; profile 里是九行, 只改写主行; 八个子包行照旧是原插件, inject 主行提供的服务 wallpaperEngineHost. 原插件的 apply 在
;; 一个 fiber 里 (inject webServer) 提供服务、做子包自检、建宿主会话、登记五族 9 条路由. 这里 apply 只在外层跑一次,
;; 它不依赖 webServer (交给 apply 的是只记录的那个), 服务经 hostServices 提供; 五族路由各一个子 fiber, inject
;; webServer. 所以 webServer 换实例只重载路由, 会话与服务 (连同八个子包行) 不动; 一条路由被占只坏它那一族.
;; 设置路由在调用期读 ctx.loader (看 dsh-better-sidebar 在不在), 这里是那个子 fiber 的可选依赖.
(define-plugin edsl-wallpaper-engine-diag
  #:host dsh
  #:local (wallpaper)
  #:inject (webServer)
  (r <- read wallpaper)
  (put webServer (record [kind "exact"] [path "/wallpaper-engine/client-diag"]
                         [handler (js "dsh/wallpaper/payload.cjs" "route" (field r engine) "/wallpaper-engine/client-diag")]))
  (put webServer (record [kind "exact"] [path "/diag"]
                         [handler (js "dsh/wallpaper/payload.cjs" "route" (field r engine) "/diag")]))
  (put webServer (record [kind "exact"] [path "/wallpaper-engine/diag"]
                         [handler (js "dsh/wallpaper/payload.cjs" "route" (field r engine) "/wallpaper-engine/diag")]))
  (put webServer (record [kind "exact"] [path "/wallpaper-engine/diag-log"]
                         [handler (js "dsh/wallpaper/payload.cjs" "route" (field r engine) "/wallpaper-engine/diag-log")])))

(define-plugin edsl-wallpaper-engine-presets
  #:host dsh
  #:local (wallpaper)
  #:inject (webServer)
  (r <- read wallpaper)
  (put webServer (record [kind "prefix"] [path "/wallpaper-engine/glass-presets"]
                         [handler (js "dsh/wallpaper/payload.cjs" "route" (field r engine) "/wallpaper-engine/glass-presets")])))

(define-plugin edsl-wallpaper-engine-settings
  #:host dsh
  #:local (wallpaper)
  #:inject (webServer)
  #:optional (loader)
  (r <- read wallpaper)
  (l <- read? loader)
  (h <- resource "dsh/wallpaper/part.cjs" (field r engine) (record [loader l]))
  (put webServer (record [kind "prefix"] [path "/wallpaper-engine/settings"]
                         [handler (js "dsh/wallpaper/payload.cjs" "setting" h "/wallpaper-engine/settings")])))

(define-plugin edsl-wallpaper-engine-cachedir
  #:host dsh
  #:local (wallpaper)
  #:inject (webServer)
  (r <- read wallpaper)
  (put webServer (record [kind "exact"] [path "/wallpaper-engine/cache-dir"]
                         [handler (js "dsh/wallpaper/payload.cjs" "route" (field r engine) "/wallpaper-engine/cache-dir")]))
  (put webServer (record [kind "prefix"] [path "/wallpaper-engine/cache-dir/browse"]
                         [handler (js "dsh/wallpaper/payload.cjs" "route" (field r engine) "/wallpaper-engine/cache-dir/browse")])))

(define-plugin edsl-wallpaper-engine-rope
  #:host dsh
  #:local (wallpaper)
  #:inject (webServer)
  (r <- read wallpaper)
  (put webServer (record [kind "prefix"] [path "/wallpaper-engine/rope-art"]
                         [handler (js "dsh/wallpaper/payload.cjs" "route" (field r engine) "/wallpaper-engine/rope-art")])))

(define-plugin edsl-wallpaper-engine
  #:host dsh
  #:inject (hostServices)
  #:provide (wallpaper)
  (e <- resource "dsh/wallpaper/root.cjs"
       (record [routes (list "exact /wallpaper-engine/client-diag" "exact /diag" "exact /wallpaper-engine/diag"
                             "exact /wallpaper-engine/diag-log" "prefix /wallpaper-engine/glass-presets"
                             "prefix /wallpaper-engine/settings" "exact /wallpaper-engine/cache-dir"
                             "prefix /wallpaper-engine/cache-dir/browse" "prefix /wallpaper-engine/rope-art")]
               [services (list "wallpaperEngineHost")]))
  (provide wallpaper (record [engine e]))
  (put hostServices (record [name "wallpaperEngineHost"] [define (js "dsh/wallpaper/payload.cjs" "service" e "wallpaperEngineHost")]))
  (spawn edsl-wallpaper-engine-diag)
  (spawn edsl-wallpaper-engine-presets)
  (spawn edsl-wallpaper-engine-settings)
  (spawn edsl-wallpaper-engine-cachedir)
  (spawn edsl-wallpaper-engine-rope))

;; @michengai/dsh-skills-manager 1.5.0 宿主半侧的改写 (docs/EDSL.md 10.42, 业务逻辑原样取自发布包, edsl/dsh/skills). 原插件
;; 一个 fiber 里 (inject connection、skills、tools、sessions) 登记全局技能 provider、每个 agent 上的 provider (经监听器)、
;; 工具 create_skill 与它的确认守卫、48 条路由; 闭包在调用期读五个服务, 写技能后 ctx.emit 通知聊天侧刷新. 这里 apply
;; 只在外层跑一次 (它当时读的 agents 是外层的可选依赖), 句柄经私有键 skillman 交给子 fiber: live 读调用期的服务与 events
;; 的发射器, 工具连同守卫、全局 provider、路由各一个子 fiber. 每个 agent 上的 provider 仍由原插件登记到 agent 的作用域,
;; 随外层撤销. 工具定义逐字段取自原插件, test/skills.mjs 核对.
(define-plugin edsl-skills-manager-live
  #:host dsh
  #:local (skillman)
  #:inject (sessions events)
  #:optional (workspaceRegistry agentPresets sandboxPolicy sessionProjections)
  (r <- read skillman)
  (ss <- read sessions)
  (ev <- read events)
  (o0 <- read? workspaceRegistry)
  (o1 <- read? agentPresets)
  (o2 <- read? sandboxPolicy)
  (o3 <- read? sessionProjections)
  (resource "dsh/skills/part.cjs" (field r engine)
            (record [sessions ss] [workspaceRegistry o0] [agentPresets o1] [sandboxPolicy o2] [sessionProjections o3] [events ev])))

(define-plugin edsl-skills-manager-tool
  #:host dsh
  #:local (skillman)
  #:inject (tools events)
  (r <- read skillman)
  (put tools (record [name "create_skill"]
                     [description "Create a new local DSH skill in DSH_HOME/skills. Use only when the user explicitly asks to create or save a reusable skill."]
                     [parameters (record [type "object"]
                                         [properties (record [name (record [type "string"]
                                                                         [description "Skill name; it will be normalized to kebab-case."])]
                                                            [description (record [type "string"]
                                                                                [description "A concise routing description for when to use the skill."])]
                                                            [body (record [type "string"]
                                                                         [description "Markdown instructions that form the skill body."])])]
                                         [required (list "name" "description" "body")]
                                         [additionalProperties #f])]
                     [output (record [schema (record [type "object"])]
                                     [render (js "dsh/skills/payload.cjs" "tool" (field r engine) "create_skill" "render")])]
                     [execute (js "dsh/skills/payload.cjs" "tool" (field r engine) "create_skill" "execute")]
                     [presentCall (js "dsh/skills/payload.cjs" "tool" (field r engine) "create_skill" "presentCall")]))
  (put events (record [event "tools/pre-execute"] [handler (js "dsh/skills/payload.cjs" "listener" (field r engine) "tools/pre-execute")])))

(define-plugin edsl-skills-manager-provider
  #:host dsh
  #:local (skillman)
  #:inject (skills)
  (r <- read skillman)
  (put skills (record [provider (js "dsh/skills/payload.cjs" "provider" (field r engine) 0)])))

(define-plugin edsl-skills-manager-routes
  #:host dsh
  #:local (skillman)
  #:inject (connection)
  (r <- read skillman)
  (put connection (record [path "/api/michengai/dsh-skills-manager/state"] [methods (list "GET" "HEAD")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/state")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/sidebar-entry"] [methods (list "GET" "HEAD" "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/sidebar-entry")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/workspaces"] [methods (list "GET" "HEAD")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/workspaces")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/repositories"] [methods (list "GET" "HEAD")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/repositories")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/clawhub/list"] [methods (list "GET")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/clawhub/list")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/clawhub/search"] [methods (list "GET")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/clawhub/search")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/skills-sh/search"] [methods (list "GET")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/skills-sh/search")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/browse"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/browse")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/repositories/refresh"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/repositories/refresh")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/catalog/detail"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/catalog/detail")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/catalog/install"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/catalog/install")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/repositories/add"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/repositories/add")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/repositories/remove"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/repositories/remove")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/repositories/detail"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/repositories/detail")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/repositories/install"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/repositories/install")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/repositories/installMany"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/repositories/installMany")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/repositories/uninstall"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/repositories/uninstall")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/repositories/uninstallMany"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/repositories/uninstallMany")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/repositories/preview"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/repositories/preview")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/repositories/previewMany"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/repositories/previewMany")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/repositories/update"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/repositories/update")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/repositories/updateMany"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/repositories/updateMany")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/repositories/rollback"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/repositories/rollback")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/workspace-skills"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/workspace-skills")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/enable"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/enable")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/disable"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/disable")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/source-enable"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/source-enable")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/source-disable"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/source-disable")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/root-path"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/root-path")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/custom-source-add"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/custom-source-add")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/custom-source-update"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/custom-source-update")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/custom-source-remove"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/custom-source-remove")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/custom-source-scan"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/custom-source-scan")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/category-create"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/category-create")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/category-rename"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/category-rename")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/category-delete"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/category-delete")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/category-assign"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/category-assign")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/category-move"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/category-move")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/category-enable"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/category-enable")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/category-disable"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/category-disable")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/skill-note"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/skill-note")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/delete"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/delete")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/trash-restore"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/trash-restore")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/trash-delete"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/trash-delete")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/detail"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/detail")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/create"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/create")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/import"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/import")]))
  (put connection (record [path "/api/michengai/dsh-skills-manager/upload"] [methods (list "POST")] [requestBody "buffered"]
                          [fetch (js "dsh/skills/payload.cjs" "route" (field r engine) "/api/michengai/dsh-skills-manager/upload")])))

(define-plugin edsl-skills-manager
  #:host dsh
  #:inject (events)
  #:optional (agents)
  #:provide (skillman)
  (a <- read? agents)
  (e <- resource "dsh/skills/root.cjs"
       (record [tools (list "create_skill")]
               [events (list "agent-preset/selected" "agent/created" "agent/disposed" "tools/pre-execute")]
               [routes (list
                             "/api/michengai/dsh-skills-manager/state"
                             "/api/michengai/dsh-skills-manager/sidebar-entry"
                             "/api/michengai/dsh-skills-manager/workspaces"
                             "/api/michengai/dsh-skills-manager/repositories"
                             "/api/michengai/dsh-skills-manager/clawhub/list"
                             "/api/michengai/dsh-skills-manager/clawhub/search"
                             "/api/michengai/dsh-skills-manager/skills-sh/search"
                             "/api/michengai/dsh-skills-manager/browse"
                             "/api/michengai/dsh-skills-manager/repositories/refresh"
                             "/api/michengai/dsh-skills-manager/catalog/detail"
                             "/api/michengai/dsh-skills-manager/catalog/install"
                             "/api/michengai/dsh-skills-manager/repositories/add"
                             "/api/michengai/dsh-skills-manager/repositories/remove"
                             "/api/michengai/dsh-skills-manager/repositories/detail"
                             "/api/michengai/dsh-skills-manager/repositories/install"
                             "/api/michengai/dsh-skills-manager/repositories/installMany"
                             "/api/michengai/dsh-skills-manager/repositories/uninstall"
                             "/api/michengai/dsh-skills-manager/repositories/uninstallMany"
                             "/api/michengai/dsh-skills-manager/repositories/preview"
                             "/api/michengai/dsh-skills-manager/repositories/previewMany"
                             "/api/michengai/dsh-skills-manager/repositories/update"
                             "/api/michengai/dsh-skills-manager/repositories/updateMany"
                             "/api/michengai/dsh-skills-manager/repositories/rollback"
                             "/api/michengai/dsh-skills-manager/workspace-skills"
                             "/api/michengai/dsh-skills-manager/enable"
                             "/api/michengai/dsh-skills-manager/disable"
                             "/api/michengai/dsh-skills-manager/source-enable"
                             "/api/michengai/dsh-skills-manager/source-disable"
                             "/api/michengai/dsh-skills-manager/root-path"
                             "/api/michengai/dsh-skills-manager/custom-source-add"
                             "/api/michengai/dsh-skills-manager/custom-source-update"
                             "/api/michengai/dsh-skills-manager/custom-source-remove"
                             "/api/michengai/dsh-skills-manager/custom-source-scan"
                             "/api/michengai/dsh-skills-manager/category-create"
                             "/api/michengai/dsh-skills-manager/category-rename"
                             "/api/michengai/dsh-skills-manager/category-delete"
                             "/api/michengai/dsh-skills-manager/category-assign"
                             "/api/michengai/dsh-skills-manager/category-move"
                             "/api/michengai/dsh-skills-manager/category-enable"
                             "/api/michengai/dsh-skills-manager/category-disable"
                             "/api/michengai/dsh-skills-manager/skill-note"
                             "/api/michengai/dsh-skills-manager/delete"
                             "/api/michengai/dsh-skills-manager/trash-restore"
                             "/api/michengai/dsh-skills-manager/trash-delete"
                             "/api/michengai/dsh-skills-manager/detail"
                             "/api/michengai/dsh-skills-manager/create"
                             "/api/michengai/dsh-skills-manager/import"
                             "/api/michengai/dsh-skills-manager/upload")]
               [providers 1])
       (record [agents a]))
  (provide skillman (record [engine e]))
  (put events (record [event "agent-preset/selected"] [handler (js "dsh/skills/payload.cjs" "listener" e "agent-preset/selected")]))
  (put events (record [event "agent/created"] [handler (js "dsh/skills/payload.cjs" "listener" e "agent/created")]))
  (put events (record [event "agent/disposed"] [handler (js "dsh/skills/payload.cjs" "listener" e "agent/disposed")]))
  (spawn edsl-skills-manager-live)
  (spawn edsl-skills-manager-tool)
  (spawn edsl-skills-manager-provider)
  (spawn edsl-skills-manager-routes))

;; dsh-onebot-qq 0.11.0 主条目的改写 (docs/EDSL.md 10.43, 业务逻辑原样取自发布包, edsl/dsh/onebot). 原插件一个 fiber 里
;; (inject 十个服务) 建 OneBot 连接与聊天桥, 在一个 effect 里启动; 换掉十个服务中的任何一个, QQ 连接断开、各聊天的
;; agent 撤销再恢复. 这里 apply 只在外层跑一次: 桥存下的 agent 与会话映射属于 agents、sessions, 启动时的恢复还要用
;; agentPresets、sessionPersistence、workspaceRegistry 与 (可选的) loader, 这些是外层的依赖; 配置经 pluginConfig 读.
;; 桥只在调用期用的 commands、agentDefaultModel、llm 与 ctx.get 读的 userQuestions、sessionTitle 由 live 子 fiber 读,
;; 它们换实例只重载 live. 原插件 inject 的 tools、systemPrompt 在插件层没有用到, 不声明.
(define-plugin edsl-onebot-qq-live
  #:host dsh
  #:local (onebot)
  #:inject (commands agentDefaultModel llm)
  #:optional (userQuestions sessionTitle)
  (r <- read onebot)
  (c <- read commands)
  (m <- read agentDefaultModel)
  (l <- read llm)
  (q <- read? userQuestions)
  (t <- read? sessionTitle)
  (resource "dsh/onebot/part.cjs" (field r engine)
            (record [commands c] [agentDefaultModel m] [llm l] [userQuestions q] [sessionTitle t])))

(define-plugin edsl-onebot-qq
  #:host dsh
  #:inject (pluginConfig agents sessions agentPresets sessionPersistence workspaceRegistry events)
  #:optional (loader)
  #:provide (onebot)
  (cfg <- read pluginConfig)
  (a <- read agents)
  (s <- read sessions)
  (p <- read agentPresets)
  (sp <- read sessionPersistence)
  (w <- read workspaceRegistry)
  (ld <- read? loader)
  (e <- resource "dsh/onebot/root.cjs"
       (record [events (list "session/event" "session/flush")])
       (record [config cfg] [agents a] [sessions s] [agentPresets p] [sessionPersistence sp] [workspaceRegistry w]
               [loader ld]))
  (provide onebot (record [engine e]))
  (put events (record [event "session/event"] [handler (js "dsh/onebot/payload.cjs" "listener" e "session/event")]))
  (put events (record [event "session/flush"] [handler (js "dsh/onebot/payload.cjs" "listener" e "session/flush")]))
  (spawn edsl-onebot-qq-live))

;; dsh-genui 0.3.4 宿主半侧的改写 (docs/EDSL.md 10.45, 业务逻辑原样取自发布包, edsl/dsh/genui). 原插件一个 fiber 里
;; (inject systemPrompt webServer) 自己持有提示档位: effect 设成 standard、卸载设 off, settings 出现时按它设档位,
;; 档位端点的 POST 当场换段; 档位是插件的状态, 逆与状态有关 (审计 C3). 这里档位是条目配置的 volatile 字段 (外部世界),
;; 由外部读取 (ext pluginConfig) 读: 外层没有依赖, 只跑一次原插件的 apply 取出三档的文本与静态路由; edsl-genui-prompt
;; 按档位 put 那一段, POST 只经 settings 写配置, loader 发 loader/volatile-update 后适配层只重载读了档位的两个子 fiber.
;; 所以 systemPrompt、webServer、settings 换了只重载对应的子 fiber; 段名被占只坏提示那个子 fiber.
(define-plugin edsl-genui-prompt
  #:host dsh
  #:local (genui)
  #:inject (systemPrompt)
  (r <- read genui)
  (sec <- ext (record [kind "pluginConfig"] [name "sectionName"]))
  (mode <- ext (record [kind "pluginConfig"] [name "promptMode"]))
  (on <- ext (record [kind "pluginConfig"] [name "promptEnabled"]))
  (when (eq? mode "mini")
    (put systemPrompt (record [name sec] [define (js "dsh/genui/payload.cjs" "section" (field r engine) "mini")])))
  (when (eq? mode "standard")
    (put systemPrompt (record [name sec] [define (js "dsh/genui/payload.cjs" "section" (field r engine) "standard")])))
  (when (eq? mode "plus")
    (put systemPrompt (record [name sec] [define (js "dsh/genui/payload.cjs" "section" (field r engine) "plus")])))
  ;; 没有写 mode 时同原插件的 resolvePromptMode: promptEnabled 为 false 即 off, 否则 standard
  (when (not (present? mode))
    (when (not (eq? on #f))
      (put systemPrompt (record [name sec] [define (js "dsh/genui/payload.cjs" "section" (field r engine) "standard")])))))

(define-plugin edsl-genui-runtime
  #:host dsh
  #:local (genui)
  #:inject (webServer)
  (r <- read genui)
  (put webServer (record [kind "exact"] [path "/dsh-genui/runtime.js"]
                         [handler (js "dsh/genui/payload.cjs" "route" (field r engine) "/dsh-genui/runtime.js")]))
  (put webServer (record [kind "exact"] [path "/dsh-genui/runtime.js.map"]
                         [handler (js "dsh/genui/payload.cjs" "route" (field r engine) "/dsh-genui/runtime.js.map")])))

(define-plugin edsl-genui-api
  #:host dsh
  #:local (genui)
  #:inject (webServer)
  #:optional (settings)
  (r <- read genui)
  (mode <- ext (record [kind "pluginConfig"] [name "promptMode"]))
  (on <- ext (record [kind "pluginConfig"] [name "promptEnabled"]))
  (show <- ext (record [kind "pluginConfig"] [name "showPromptToggle"]))
  (s <- read? settings)
  (h <- resource "dsh/genui/part.cjs" (field r engine) (record [settings s]))
  (put webServer (record [kind "exact"] [path "/api/dsh-genui/prompt"]
                         [handler (js "dsh/genui/payload.cjs" "control" h mode on show)])))

(define-plugin edsl-genui
  #:host dsh
  #:provide (genui)
  (sec <- ext (record [kind "pluginConfig"] [name "sectionName"]))
  (ord <- ext (record [kind "pluginConfig"] [name "sectionOrder"]))
  (e <- resource "dsh/genui/root.cjs" (record [sectionName sec] [sectionOrder ord])
       (record [routes (list "/api/dsh-genui/prompt" "/dsh-genui/runtime.js" "/dsh-genui/runtime.js.map")]
               [injects (list "settings")]))
  (provide genui (record [engine e]))
  (spawn edsl-genui-prompt)
  (spawn edsl-genui-runtime)
  (spawn edsl-genui-api))

;; dsh-image-gen 0.11.4 宿主半侧的改写 (docs/EDSL.md 10.46, 业务逻辑原样取自发布包, edsl/dsh/imagegen). 原插件一个 fiber 里
;; (inject tools、attachments、credentials) 建订阅管理器与画布镜像、登记六个工具, 再用五个 ctx.inject 回调接 settings、
;; connection (准入检查)、webServer (19 条路由)、systemPrompt (两段动态上下文, 回调里又在根 ctx 上 inject credentials 挂两个
;; 监听器)、webServer (工作台与灵感库). 这里 apply 只在外层跑一次 (它当时读的 attachments、credentials 是外层的依赖, 配置经
;; liveConfig 在调用期读, 与原插件读 volatile 引用相同), 句柄经私有键 imagegen 交给子 fiber: 每个工具一个, 每个 inject 回调
;; 一个 (在自己的视图里重放, 回调里对根 ctx 的 inject 落在这个子 fiber 上). 订阅登录起的 OAuth 回调服务器记在外层的资源上,
;; 卸载时关掉. 工具经 { name, define } 登记, 定义由载荷原样取自原插件 (宿主核对名字), 程序里写出的是工具名.

(define-plugin edsl-image-gen-canvas-state
  #:host dsh
  #:local (imagegen)
  #:inject (tools)
  (r <- read imagegen)
  (put tools (record [name "canvas_state"] [define (js "dsh/imagegen/payload.cjs" "tool" (field r engine) "canvas_state")])))

(define-plugin edsl-image-gen-view-canvas
  #:host dsh
  #:local (imagegen)
  #:inject (tools)
  (r <- read imagegen)
  (put tools (record [name "view_canvas"] [define (js "dsh/imagegen/payload.cjs" "tool" (field r engine) "view_canvas")])))

(define-plugin edsl-image-gen-generate-image
  #:host dsh
  #:local (imagegen)
  #:inject (tools)
  (r <- read imagegen)
  (put tools (record [name "generate_image"] [define (js "dsh/imagegen/payload.cjs" "tool" (field r engine) "generate_image")])))

(define-plugin edsl-image-gen-generate-images
  #:host dsh
  #:local (imagegen)
  #:inject (tools)
  (r <- read imagegen)
  (put tools (record [name "generate_images"] [define (js "dsh/imagegen/payload.cjs" "tool" (field r engine) "generate_images")])))

(define-plugin edsl-image-gen-edit-image
  #:host dsh
  #:local (imagegen)
  #:inject (tools)
  (r <- read imagegen)
  (put tools (record [name "edit_image"] [define (js "dsh/imagegen/payload.cjs" "tool" (field r engine) "edit_image")])))

(define-plugin edsl-image-gen-find-inspiration
  #:host dsh
  #:local (imagegen)
  #:inject (tools)
  (r <- read imagegen)
  (put tools (record [name "find_inspiration"] [define (js "dsh/imagegen/payload.cjs" "tool" (field r engine) "find_inspiration")])))

(define-plugin edsl-image-gen-settings
  #:host dsh
  #:local (imagegen)
  #:inject (settings)
  (r <- read imagegen)
  (s <- read settings)
  (h <- resource "dsh/imagegen/sub.cjs" (field r engine) "settings" 0
       (record [routes (list)] [contexts (list)] [events (list)] [nested (list)])
       (record [settings s])))

(define-plugin edsl-image-gen-admission
  #:host dsh
  #:local (imagegen)
  #:inject (connection)
  (r <- read imagegen)
  (c <- read connection)
  (h <- resource "dsh/imagegen/sub.cjs" (field r engine) "connection" 0
       (record [routes (list)] [contexts (list)] [events (list)] [nested (list)])
       (record [connection c])))

(define-plugin edsl-image-gen-routes
  #:host dsh
  #:local (imagegen)
  #:inject (webServer)
  (r <- read imagegen)
  (h <- resource "dsh/imagegen/sub.cjs" (field r engine) "webServer" 0
       (record [routes (list "exact /plugins/dsh-image-gen/subscription-login" "exact /plugins/dsh-image-gen/subscription-status" "exact /plugins/dsh-image-gen/settings-health" "exact /plugins/dsh-image-gen/image" "exact /plugins/dsh-image-gen/thumb" "exact /plugins/dsh-image-gen/preview" "exact /plugins/dsh-image-gen/import" "exact /plugins/dsh-image-gen/zip" "exact /plugins/dsh-image-gen/zip/progress" "exact /plugins/dsh-image-gen/zip/cancel" "exact /plugins/dsh-image-gen/vault" "exact /plugins/dsh-image-gen/vault-refs" "exact /plugins/dsh-image-gen/vault-delete" "exact /plugins/dsh-image-gen/storage-stats" "exact /plugins/dsh-image-gen/delete" "exact /plugins/dsh-image-gen/save-workspace" "exact /plugins/dsh-image-gen/test" "exact /plugins/dsh-image-gen/canvas-state" "exact /plugins/dsh-image-gen/canvas-asset")] [contexts (list)] [events (list)] [nested (list)])
       (record))
  (put webServer (record [kind "exact"] [path "/plugins/dsh-image-gen/subscription-login"] [handler (js "dsh/imagegen/payload.cjs" "route" h "exact" "/plugins/dsh-image-gen/subscription-login")]))
  (put webServer (record [kind "exact"] [path "/plugins/dsh-image-gen/subscription-status"] [handler (js "dsh/imagegen/payload.cjs" "route" h "exact" "/plugins/dsh-image-gen/subscription-status")]))
  (put webServer (record [kind "exact"] [path "/plugins/dsh-image-gen/settings-health"] [handler (js "dsh/imagegen/payload.cjs" "route" h "exact" "/plugins/dsh-image-gen/settings-health")]))
  (put webServer (record [kind "exact"] [path "/plugins/dsh-image-gen/image"] [handler (js "dsh/imagegen/payload.cjs" "route" h "exact" "/plugins/dsh-image-gen/image")]))
  (put webServer (record [kind "exact"] [path "/plugins/dsh-image-gen/thumb"] [handler (js "dsh/imagegen/payload.cjs" "route" h "exact" "/plugins/dsh-image-gen/thumb")]))
  (put webServer (record [kind "exact"] [path "/plugins/dsh-image-gen/preview"] [handler (js "dsh/imagegen/payload.cjs" "route" h "exact" "/plugins/dsh-image-gen/preview")]))
  (put webServer (record [kind "exact"] [path "/plugins/dsh-image-gen/import"] [handler (js "dsh/imagegen/payload.cjs" "route" h "exact" "/plugins/dsh-image-gen/import")]))
  (put webServer (record [kind "exact"] [path "/plugins/dsh-image-gen/zip"] [handler (js "dsh/imagegen/payload.cjs" "route" h "exact" "/plugins/dsh-image-gen/zip")]))
  (put webServer (record [kind "exact"] [path "/plugins/dsh-image-gen/zip/progress"] [handler (js "dsh/imagegen/payload.cjs" "route" h "exact" "/plugins/dsh-image-gen/zip/progress")]))
  (put webServer (record [kind "exact"] [path "/plugins/dsh-image-gen/zip/cancel"] [handler (js "dsh/imagegen/payload.cjs" "route" h "exact" "/plugins/dsh-image-gen/zip/cancel")]))
  (put webServer (record [kind "exact"] [path "/plugins/dsh-image-gen/vault"] [handler (js "dsh/imagegen/payload.cjs" "route" h "exact" "/plugins/dsh-image-gen/vault")]))
  (put webServer (record [kind "exact"] [path "/plugins/dsh-image-gen/vault-refs"] [handler (js "dsh/imagegen/payload.cjs" "route" h "exact" "/plugins/dsh-image-gen/vault-refs")]))
  (put webServer (record [kind "exact"] [path "/plugins/dsh-image-gen/vault-delete"] [handler (js "dsh/imagegen/payload.cjs" "route" h "exact" "/plugins/dsh-image-gen/vault-delete")]))
  (put webServer (record [kind "exact"] [path "/plugins/dsh-image-gen/storage-stats"] [handler (js "dsh/imagegen/payload.cjs" "route" h "exact" "/plugins/dsh-image-gen/storage-stats")]))
  (put webServer (record [kind "exact"] [path "/plugins/dsh-image-gen/delete"] [handler (js "dsh/imagegen/payload.cjs" "route" h "exact" "/plugins/dsh-image-gen/delete")]))
  (put webServer (record [kind "exact"] [path "/plugins/dsh-image-gen/save-workspace"] [handler (js "dsh/imagegen/payload.cjs" "route" h "exact" "/plugins/dsh-image-gen/save-workspace")]))
  (put webServer (record [kind "exact"] [path "/plugins/dsh-image-gen/test"] [handler (js "dsh/imagegen/payload.cjs" "route" h "exact" "/plugins/dsh-image-gen/test")]))
  (put webServer (record [kind "exact"] [path "/plugins/dsh-image-gen/canvas-state"] [handler (js "dsh/imagegen/payload.cjs" "route" h "exact" "/plugins/dsh-image-gen/canvas-state")]))
  (put webServer (record [kind "exact"] [path "/plugins/dsh-image-gen/canvas-asset"] [handler (js "dsh/imagegen/payload.cjs" "route" h "exact" "/plugins/dsh-image-gen/canvas-asset")])))

(define-plugin edsl-image-gen-studio
  #:host dsh
  #:local (imagegen)
  #:inject (webServer)
  (r <- read imagegen)
  (h <- resource "dsh/imagegen/sub.cjs" (field r engine) "webServer" 1
       (record [routes (list "exact /plugins/dsh-image-gen/studio" "prefix /plugins/dsh-image-gen/inspiration")] [contexts (list)] [events (list)] [nested (list)])
       (record))
  (put webServer (record [kind "exact"] [path "/plugins/dsh-image-gen/studio"] [handler (js "dsh/imagegen/payload.cjs" "route" h "exact" "/plugins/dsh-image-gen/studio")]))
  (put webServer (record [kind "prefix"] [path "/plugins/dsh-image-gen/inspiration"] [handler (js "dsh/imagegen/payload.cjs" "route" h "prefix" "/plugins/dsh-image-gen/inspiration")])))

(define-plugin edsl-image-gen-prompt
  #:host dsh
  #:local (imagegen)
  #:inject (systemPrompt credentials events)
  (r <- read imagegen)
  (c <- read credentials)
  (h <- resource "dsh/imagegen/sub.cjs" (field r engine) "systemPrompt" 0
       (record [routes (list)] [contexts (list "dsh-image-gen:image-defaults" "dsh-image-gen:canvas")] [events (list "credentials/reference-updated" "credentials/record-updated")] [nested (list "credentials")])
       (record [credentials c]))
  (put systemPrompt (record [context "dsh-image-gen:image-defaults"] [define (js "dsh/imagegen/payload.cjs" "context" h "dsh-image-gen:image-defaults")]))
  (put systemPrompt (record [context "dsh-image-gen:canvas"] [define (js "dsh/imagegen/payload.cjs" "context" h "dsh-image-gen:canvas")]))
  (put events (record [event "credentials/reference-updated"] [handler (js "dsh/imagegen/payload.cjs" "listener" h "credentials/reference-updated")]))
  (put events (record [event "credentials/record-updated"] [handler (js "dsh/imagegen/payload.cjs" "listener" h "credentials/record-updated")])))

(define-plugin edsl-image-gen
  #:host dsh
  #:inject (attachments credentials liveConfig)
  #:provide (imagegen)
  (a <- read attachments)
  (c <- read credentials)
  (lc <- read liveConfig)
  (e <- resource "dsh/imagegen/root.cjs"
       (record [tools (list "canvas_state" "view_canvas" "generate_image" "generate_images" "edit_image" "find_inspiration")]
               [injects (list "settings" "connection" "webServer" "systemPrompt" "webServer")])
       (record [attachments a] [credentials c] [config lc]))
  (provide imagegen (record [engine e]))
  (spawn edsl-image-gen-canvas-state)
  (spawn edsl-image-gen-view-canvas)
  (spawn edsl-image-gen-generate-image)
  (spawn edsl-image-gen-generate-images)
  (spawn edsl-image-gen-edit-image)
  (spawn edsl-image-gen-find-inspiration)
  (spawn edsl-image-gen-settings)
  (spawn edsl-image-gen-admission)
  (spawn edsl-image-gen-routes)
  (spawn edsl-image-gen-studio)
  (spawn edsl-image-gen-prompt))

;; @tencent-connect/dsh-qqbot 0.5.5 宿主半侧的改写 (docs/EDSL.md 10.47, 业务逻辑原样取自发布包, edsl/dsh/qqbot). 原插件 im-qqbot
;; 一个 fiber 里 (只 inject agents) 接 webServer (绑定页路由)、建会话管理器与 QQ Bot SDK、在根 ctx 上挂四个监听器、两个 effect
;; (富媒体清理、bot 的启停), 经未声明的 ctx.get 登记两个工具, 并把 userQuestions 服务的 ask 换成自己的、从不还原 (审计 S3).
;; 这里 apply 只在外层跑一次 (凭据由外部读取取自配置与环境变量, 配置经 pluginConfig 读), 句柄经私有键 qqbot 交给子 fiber:
;; 绑定页路由、四个监听器、问答 (user-questions/request 的应答者, 不改服务)、每个工具一个、可选服务一个. 原插件 apply
;; 那一刻按服务在不在决定登记什么 (审计 C2), 这里按 inject 交给子 fiber: userQuestions、tools、llm、attachments 出现或消失
;; 只重载对应的子 fiber, bot 不重启. 没有凭据时外层获取失败 (改写不跑扫码绑定).

(define-plugin edsl-qqbot-routes
  #:host dsh
  #:local (qqbot)
  #:inject (webServer)
  (r <- read qqbot)
  (h <- resource "dsh/qqbot/sub.cjs" (field r engine) "webServer" 0
       (record [routes (list "exact /qqbot/im-qqbot/bind" "exact /qqbot/im-qqbot/bind/refresh" "exact /qqbot/im-qqbot/bind/manual" "exact /qqbot/im-qqbot/bind/unbind" "exact /qqbot/im-qqbot/config")]))
  (put webServer (record [kind "exact"] [path "/qqbot/im-qqbot/bind"] [handler (js "dsh/qqbot/payload.cjs" "route" h "exact" "/qqbot/im-qqbot/bind")]))
  (put webServer (record [kind "exact"] [path "/qqbot/im-qqbot/bind/refresh"] [handler (js "dsh/qqbot/payload.cjs" "route" h "exact" "/qqbot/im-qqbot/bind/refresh")]))
  (put webServer (record [kind "exact"] [path "/qqbot/im-qqbot/bind/manual"] [handler (js "dsh/qqbot/payload.cjs" "route" h "exact" "/qqbot/im-qqbot/bind/manual")]))
  (put webServer (record [kind "exact"] [path "/qqbot/im-qqbot/bind/unbind"] [handler (js "dsh/qqbot/payload.cjs" "route" h "exact" "/qqbot/im-qqbot/bind/unbind")]))
  (put webServer (record [kind "exact"] [path "/qqbot/im-qqbot/config"] [handler (js "dsh/qqbot/payload.cjs" "route" h "exact" "/qqbot/im-qqbot/config")])))

(define-plugin edsl-qqbot-events
  #:host dsh
  #:local (qqbot)
  #:inject (events)
  (r <- read qqbot)
  (put events (record [event "system-prompt/assemble"] [handler (js "dsh/qqbot/payload.cjs" "listener" (field r engine) "system-prompt/assemble")]))
  (put events (record [event "session/event"] [handler (js "dsh/qqbot/payload.cjs" "listener" (field r engine) "session/event")]))
  (put events (record [event "agent/assistant-stream"] [handler (js "dsh/qqbot/payload.cjs" "listener" (field r engine) "agent/assistant-stream")] [global #t]))
  (put events (record [event "approval/request"] [handler (js "dsh/qqbot/payload.cjs" "listener" (field r engine) "approval/request")] [prepend #t] [global #t])))

(define-plugin edsl-qqbot-questions
  #:host dsh
  #:local (qqbot)
  #:inject (userQuestions events)
  (r <- read qqbot)
  (put events (record [event "user-questions/request"] [handler (js "dsh/qqbot/payload.cjs" "ask" (field r engine))] [prepend #t] [global #t])))

(define-plugin edsl-qqbot-send-file
  #:host dsh
  #:local (qqbot)
  #:inject (tools)
  (r <- read qqbot)
  (put tools (record [name "qqbot_send_file"] [define (js "dsh/qqbot/payload.cjs" "tool" (field r engine) "qqbot_send_file")])))

(define-plugin edsl-qqbot-describe-image
  #:host dsh
  #:local (qqbot)
  #:inject (tools llm attachments)
  (r <- read qqbot)
  (l <- read llm)
  (a <- read attachments)
  (resource "dsh/qqbot/vision.cjs" (field r engine) (record [llm l] [attachments a]))
  (put tools (record [name "qqbot_describe_image"] [define (js "dsh/qqbot/payload.cjs" "tool" (field r engine) "qqbot_describe_image")])))

(define-plugin edsl-qqbot-services
  #:host dsh
  #:local (qqbot)
  #:optional (tools llm agentPresets sessionPersistence compaction)
  (r <- read qqbot)
  (t <- read? tools)
  (l <- read? llm)
  (p <- read? agentPresets)
  (s <- read? sessionPersistence)
  (c <- read? compaction)
  (resource "dsh/qqbot/services.cjs" (field r engine)
            (record [tools t] [llm l] [agentPresets p] [sessionPersistence s] [compaction c])))

;; vision 开着、provider 与 model 都写了才有 describe-image (同原插件 registerDescribeImageTool 的条件); 读的是条目的配置
(define-plugin edsl-qqbot
  #:host dsh
  #:inject (pluginConfig agents)
  #:provide (qqbot)
  (cfg <- read pluginConfig)
  (ag <- read agents)
  (eid <- ext (record [kind "env"] [name "QQBOT_APPID"]))
  (esec <- ext (record [kind "env"] [name "QQBOT_SECRET"]))
  (vis <- ext (record [kind "pluginConfig"] [name "vision"]))
  (e <- resource "dsh/qqbot/root.cjs"
       (record [events (list "system-prompt/assemble" "session/event" "agent/assistant-stream" "approval/request")]
               [injects (list "webServer")]
               [tools (list "qqbot_send_file" "qqbot_describe_image")])
       (record [agents ag] [config cfg] [envAppId eid] [envAppSecret esec]))
  (provide qqbot (record [engine e]))
  (spawn edsl-qqbot-routes)
  (spawn edsl-qqbot-events)
  (spawn edsl-qqbot-questions)
  (spawn edsl-qqbot-send-file)
  (spawn edsl-qqbot-services)
  (when (present? vis)
    (when (eq? (field vis enabled) #t)
      (when (present? (field vis provider))
        (when (not (eq? (field vis provider) ""))
          (when (present? (field vis model))
            (when (not (eq? (field vis model) ""))
              (spawn edsl-qqbot-describe-image))))))))

;; dsh-prime-memory 0.26.72 宿主半侧的改写 (docs/EDSL.md 10.48, 业务逻辑原样取自发布包, edsl/dsh/memory). 原插件一个 fiber
;; (inject llm tools systemPrompt connection webServer) 里建库、起嵌入 Worker 与蒸馏流水线, 根 ctx 上挂十五个监听器, 登记
;; 工具 (按 live 开关分组封印、热更时重注册)、/dsh-memory/rpc 路由 (经未声明的 ctx.get), 两处 ctx.on("internal/service") 在
;; settings 换代、webServer 换实例时补挂 (审计 S3). 这里 apply 只在外层跑一次 (配置经 pluginConfig, volatile 节经 liveConfig),
;; 句柄经私有键 memory 交给子 fiber: settings (设置页策略)、llm、路由、命令、两个会话投影、监听器、核心工具、live 开关
;; (它的子 fiber 是各工具组, 组的有无由 live 节决定). llm、tools、webServer 换实例只重载对应的子 fiber, 记忆引擎不重启;
;; internal/service 不再监听.

(define-plugin edsl-prime-memory-settings
  #:host dsh
  #:local (memory)
  #:inject (settings)
  (r <- read memory)
  (s <- read settings)
  (resource "dsh/memory/holder.cjs" (field r engine) "settings" s)
  (put settings (record [auto #f])))

(define-plugin edsl-prime-memory-llm
  #:host dsh
  #:local (memory)
  #:inject (llm)
  (r <- read memory)
  (l <- read llm)
  (resource "dsh/memory/holder.cjs" (field r engine) "llm" l))

(define-plugin edsl-prime-memory-agents
  #:host dsh
  #:local (memory)
  #:optional (agents)
  (r <- read memory)
  (a <- read? agents)
  (resource "dsh/memory/agents.cjs" (field r engine) a))

(define-plugin edsl-prime-memory-default-model
  #:host dsh
  #:local (memory)
  #:optional (agentDefaultModel)
  (r <- read memory)
  (m <- read? agentDefaultModel)
  (resource "dsh/memory/holder.cjs" (field r engine) "agentDefaultModel" m))

(define-plugin edsl-prime-memory-routes
  #:host dsh
  #:local (memory)
  #:inject (webServer)
  (r <- read memory)
  (w <- read webServer)
  (resource "dsh/memory/holder.cjs" (field r engine) "webServer" w)
  (put webServer (record [kind "prefix"] [path "/dsh-memory/rpc"] [handler (js "dsh/memory/payload.cjs" "route" (field r engine) "prefix" "/dsh-memory/rpc")])))

(define-plugin edsl-prime-memory-commands
  #:host dsh
  #:local (memory)
  #:inject (commands)
  (r <- read memory)
  (h <- resource "dsh/memory/part.cjs" (field r engine) "commands" 0)
  (put commands (record [name "memory"] [define (js "dsh/memory/payload.cjs" "definition" h)])))

(define-plugin edsl-prime-memory-slots-projection
  #:host dsh
  #:local (memory)
  #:inject (sessionProjections)
  (r <- read memory)
  (h <- resource "dsh/memory/part.cjs" (field r engine) "sessionProjections" 0)
  (put sessionProjections (record [key "memorySlots"] [stateVersion 0] [define (js "dsh/memory/payload.cjs" "definition" h)])))

(define-plugin edsl-prime-memory-recall-projection
  #:host dsh
  #:local (memory)
  #:inject (sessionProjections)
  (r <- read memory)
  (h <- resource "dsh/memory/part.cjs" (field r engine) "sessionProjections" 1)
  (put sessionProjections (record [key "memoryRecall"] [stateVersion 0] [define (js "dsh/memory/payload.cjs" "definition" h)])))

;; capture 与 recall-step 两段只在条目配置打开时有 (同原插件的条件, engine.cjs 的 expected 照同样的条件核对)
(define-plugin edsl-prime-memory-events
  #:host dsh
  #:local (memory)
  #:inject (events)
  (r <- read memory)
  (cap <- ext (record [kind "pluginConfig"] [name "capture"]))
  (rcl <- ext (record [kind "pluginConfig"] [name "recall"]))
  (put events (record [event "llm/adapters-updated"] [handler (js "dsh/memory/payload.cjs" "listener" (field r engine) "adapters" "llm/adapters-updated")]))
  (when (eq? (field cap enabled) #t)
    (put events (record [event "session/event"] [handler (js "dsh/memory/payload.cjs" "listener" (field r engine) "capture" "session/event")]))
    (put events (record [event "agent/created"] [handler (js "dsh/memory/payload.cjs" "listener" (field r engine) "capture" "agent/created")])))
  (put events (record [event "agent/disposed"] [handler (js "dsh/memory/payload.cjs" "listener" (field r engine) "recall" "agent/disposed")]))
  (put events (record [event "session/event"] [handler (js "dsh/memory/payload.cjs" "listener" (field r engine) "recall" "session/event")]))
  (put events (record [event "agent/created"] [handler (js "dsh/memory/payload.cjs" "listener" (field r engine) "recall" "agent/created")]))
  (when (eq? (field rcl enabled) #t)
    (put events (record [event "agent/pre-step"] [handler (js "dsh/memory/payload.cjs" "listener" (field r engine) "recall-step" "agent/pre-step")] [prepend #t])))
  (put events (record [event "agent/created"] [handler (js "dsh/memory/payload.cjs" "listener" (field r engine) "recall-context" "agent/created")]))
  (put events (record [event "session/event"] [handler (js "dsh/memory/payload.cjs" "listener" (field r engine) "slots" "session/event")]))
  (put events (record [event "agent/created"] [handler (js "dsh/memory/payload.cjs" "listener" (field r engine) "slots" "agent/created")]))
  (put events (record [event "agent/pre-step"] [handler (js "dsh/memory/payload.cjs" "listener" (field r engine) "slots" "agent/pre-step")] [prepend #t]))
  (put events (record [event "session/event"] [handler (js "dsh/memory/payload.cjs" "listener" (field r engine) "skills" "session/event")]))
  (put events (record [event "agent/created"] [handler (js "dsh/memory/payload.cjs" "listener" (field r engine) "skills" "agent/created")]))
  (put events (record [event "agent/pre-step"] [handler (js "dsh/memory/payload.cjs" "listener" (field r engine) "skills" "agent/pre-step")]))
  (put events (record [event "agent/pre-step"] [handler (js "dsh/memory/payload.cjs" "listener" (field r engine) "notice" "agent/pre-step")] [prepend #t])))

(define-plugin edsl-prime-memory-tools
  #:host dsh
  #:local (memory)
  #:inject (tools)
  (r <- read memory)
  (put tools (record [name "memory_search"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_search")]))
  (put tools (record [name "conversation_search"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "conversation_search")]))
  (put tools (record [name "memory_read_scene"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_read_scene")]))
  (put tools (record [name "memory_receipts"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_receipts")]))
  (put tools (record [name "memory_slot_list"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_slot_list")]))
  (put tools (record [name "memory_slot_write"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_slot_write")]))
  (put tools (record [name "memory_slot_close"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_slot_close")])))

(define-plugin edsl-prime-memory-tools-room
  #:host dsh
  #:local (memory)
  #:inject (tools)
  (r <- read memory)
  (put tools (record [name "memory_room_admin"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_room_admin")]))
  (put tools (record [name "memory_room_review"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_room_review")])))

(define-plugin edsl-prime-memory-tools-mutate
  #:host dsh
  #:local (memory)
  #:inject (tools)
  (r <- read memory)
  (put tools (record [name "memory_write"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_write")])))

(define-plugin edsl-prime-memory-tools-graph
  #:host dsh
  #:local (memory)
  #:inject (tools)
  (r <- read memory)
  (put tools (record [name "memory_search_graph"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_search_graph")]))
  (put tools (record [name "memory_expand_graph_node"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_expand_graph_node")])))

(define-plugin edsl-prime-memory-tools-ruminate
  #:host dsh
  #:local (memory)
  #:inject (tools)
  (r <- read memory)
  (put tools (record [name "memory_ruminate"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_ruminate")])))

(define-plugin edsl-prime-memory-tools-conflict
  #:host dsh
  #:local (memory)
  #:inject (tools)
  (r <- read memory)
  (put tools (record [name "memory_conflicts"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_conflicts")]))
  (put tools (record [name "memory_conflicts_rejected"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_conflicts_rejected")]))
  (put tools (record [name "memory_resolve_conflict"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_resolve_conflict")])))

(define-plugin edsl-prime-memory-tools-graph-admin
  #:host dsh
  #:local (memory)
  #:inject (tools)
  (r <- read memory)
  (put tools (record [name "memory_reproject"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_reproject")]))
  (put tools (record [name "memory_migrate_relation"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_migrate_relation")]))
  (put tools (record [name "memory_graph_admin"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_graph_admin")])))

(define-plugin edsl-prime-memory-tools-legacy
  #:host dsh
  #:local (memory)
  #:inject (tools)
  (r <- read memory)
  (put tools (record [name "memory_add"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_add")]))
  (put tools (record [name "memory_import"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_import")]))
  (put tools (record [name "memory_delete"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_delete")]))
  (put tools (record [name "memory_update"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_update")]))
  (put tools (record [name "memory_ruminate_cancel"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_ruminate_cancel")]))
  (put tools (record [name "memory_ruminate_status"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_ruminate_status")])))

(define-plugin edsl-prime-memory-tools-skills
  #:host dsh
  #:local (memory)
  #:inject (tools)
  (r <- read memory)
  (put tools (record [name "memory_skill_list"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_skill_list")]))
  (put tools (record [name "memory_skill_read"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_skill_read")]))
  (put tools (record [name "memory_skill_pin"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_skill_pin")]))
  (put tools (record [name "memory_skill_archive"] [define (js "dsh/memory/payload.cjs" "tool" (field r engine) "memory_skill_archive")])))

;; 工具组按条目配置的 live 节 (volatile) 封印, 同原插件的 toolSealed: 多数组只有显式 false 才封印, graph-admin 与 legacy
;; 显式 true 才解封, skills 另要功能开着 (skills.enabled 或 live.skillsEnabled). live 节变了只重载这里与它的子 fiber; 资源先让
;; 原插件跑它的三个 volatile-update 监听器 (重新封印会把新解封的组登记到替身上), 再生成工具组
(define-plugin edsl-prime-memory-live
  #:host dsh
  #:local (memory)
  (r <- read memory)
  (lv <- ext (record [kind "pluginConfig"] [name "live"]))
  (sk <- ext (record [kind "pluginConfig"] [name "skills"]))
  (resource "dsh/memory/live.cjs" (field r engine))
  (when (not (eq? (field lv toolRoom) #f)) (spawn edsl-prime-memory-tools-room))
  (when (not (eq? (field lv toolMutate) #f)) (spawn edsl-prime-memory-tools-mutate))
  (when (not (eq? (field lv toolGraph) #f)) (spawn edsl-prime-memory-tools-graph))
  (when (not (eq? (field lv toolRuminate) #f)) (spawn edsl-prime-memory-tools-ruminate))
  (when (not (eq? (field lv toolConflict) #f)) (spawn edsl-prime-memory-tools-conflict))
  (when (eq? (field lv toolGraphAdmin) #t) (spawn edsl-prime-memory-tools-graph-admin))
  (when (eq? (field lv toolLegacy) #t) (spawn edsl-prime-memory-tools-legacy))
  (when (not (eq? (field lv toolSkills) #f))
    (if (eq? (field sk enabled) #t)
        ((spawn edsl-prime-memory-tools-skills))
        ((when (eq? (field lv skillsEnabled) #t) (spawn edsl-prime-memory-tools-skills))))))

;; agents、agentDefaultModel、webStartup 原插件 apply 当时就读 (给已有的 agent 补挂召回、记蒸馏路由、取 trustedHosts), 所以是外层的可选输入
(define-plugin edsl-prime-memory
  #:host dsh
  #:inject (pluginConfig liveConfig entryId)
  #:optional (webStartup)
  #:provide (memory)
  (cfg <- read pluginConfig)
  (lc <- read liveConfig)
  (id <- read entryId)
  (ws <- read? webStartup)
  (e <- resource "dsh/memory/root.cjs"
       (record [injects (list "commands" "sessionProjections" "sessionProjections")]
               [routes (list "prefix /dsh-memory/rpc")]
               [tools (list "memory_search" "conversation_search" "memory_read_scene" "memory_receipts" "memory_slot_list" "memory_slot_write" "memory_slot_close" "memory_room_admin" "memory_room_review" "memory_write" "memory_search_graph" "memory_expand_graph_node" "memory_ruminate" "memory_conflicts" "memory_conflicts_rejected" "memory_resolve_conflict" "memory_reproject" "memory_migrate_relation" "memory_graph_admin" "memory_add" "memory_import" "memory_delete" "memory_update" "memory_ruminate_cancel" "memory_ruminate_status" "memory_skill_list" "memory_skill_read" "memory_skill_pin" "memory_skill_archive")]
               [auto #f])
       (record [config cfg] [live lc] [entry id] [webStartup ws]))
  (provide memory (record [engine e]))
  (spawn edsl-prime-memory-settings)
  (spawn edsl-prime-memory-llm)
  (spawn edsl-prime-memory-agents)
  (spawn edsl-prime-memory-default-model)
  (spawn edsl-prime-memory-routes)
  (spawn edsl-prime-memory-commands)
  (spawn edsl-prime-memory-slots-projection)
  (spawn edsl-prime-memory-recall-projection)
  (spawn edsl-prime-memory-events)
  (spawn edsl-prime-memory-tools)
  (spawn edsl-prime-memory-live))
