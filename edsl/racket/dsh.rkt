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
