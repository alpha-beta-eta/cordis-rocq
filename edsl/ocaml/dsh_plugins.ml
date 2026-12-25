(* 用 dsh 宿主端口写的插件, 与 ../racket/dsh.rkt 是同一组, 两边生成的 AST 与 JS 应逐字相同.
   edsl/dsh/demo 与 edsl/dsh/whale 装的就是生成的 JS (out/racket/dsh.js). *)
open Sym
open Dsh

(* 外层 edsl-wmcp 提供给两个子 fiber 的键: 原插件 apply 的资源句柄 *)
let wmcp : [> `Wmcp ] Key.t = Key.v "wmcp"

let whale_routes =
  List.map (fun p -> "/dsh-whale/" ^ p)
    [ "image.png"; "rua.gif"; "balance.json"; "last-turn.json"; "size.json"; "wait.json"; "about.json";
      "update-check.json"; "usage-records.json"; "balance-adjustments.json"; "usage-settings.json";
      "api-models.json"; "roles.json"; "role-pin.json"; "role-delete.json"; "role-image.png"; "audio.json";
      "audio-fragment"; "audio-fragment.wav"; "sound/press.mp3"; "sound/release.mp3"; "bubble.json";
      "bubble-imgs.json"; "bubble-img-upload.json"; "bubble-img.png"; "widget.js" ]

let whale_events = [ "subagent/start"; "subagent/end"; "session/event"; "session/disposed" ]

(* edsl-pet 提供的键: 原插件的服务 petApi7340 *)
let petApi7340 : [> `PetApi7340 ] Key.t = Key.v "petApi7340"

(* 外层 edsl-context 私有地提供给七个子 fiber 的键: 原插件 apply 的资源句柄 *)
let dshctx : [> `Dshctx ] Key.t = Key.v "dshctx"

(* 外层 edsl-ops 私有地提供给子 fiber 的键: 原插件 apply 的资源句柄 *)
let opsctx : [> `Opsctx ] Key.t = Key.v "opsctx"

(* dsh-ops 的部件私有地提供给子部件的键: 外层部件的资源句柄 (回调里再 inject, edsl/PROTOTYPE.md 10.28) *)
let opspart : [> `Opspart ] Key.t = Key.v "opspart"

(* dsh-ops 的模式包装私有地提供给它的部件的键: 这个模式的 consumer 的资源句柄 (edsl/PROTOTYPE.md 10.53) *)
let opsmode : [> `Opsmode ] Key.t = Key.v "opsmode"

(* 外层 edsl-token-diet 私有地提供给载体子 fiber 的键: 原插件 apply 的资源句柄 *)
let diet : [> `Diet ] Key.t = Key.v "diet"
let deepview : [> `Deepview ] Key.t = Key.v "deepview"
let compare_k : [> `Compare ] Key.t = Key.v "compare"
let wallpaper_k : [> `Wallpaper ] Key.t = Key.v "wallpaper"
let skillman_k : [> `Skillman ] Key.t = Key.v "skillman"
let onebot_k : [> `Onebot ] Key.t = Key.v "onebot"
(* 外层 edsl-genui 私有地提供给三个子 fiber 的键: 原插件 apply 的资源句柄 *)
let genui_k : [> `Genui ] Key.t = Key.v "genui"
let imagegen_k : [> `Imagegen ] Key.t = Key.v "imagegen"
let qqbot_k : [> `Qqbot ] Key.t = Key.v "qqbot"
let memory_k : [> `Memory ] Key.t = Key.v "memory"

module Make (S : Sym.S) = struct
  open S
  module D = Dsh.Make (S)

  (* 演示插件: 两条路由 (bare 登记) 和一个工具 (owned 登记) *)
  let demo =
    let p = "dsh/demo/payload.cjs" in
    plugin ~name:"edsl-dsh-demo" ~inject:[] ~ports:[ Port.decl webServer; Port.decl tools ] ~optional:[] ~provide:[]
      (put_port webServer (D.route ~path:(str "/edsl-demo/a") ~handler:(js p [ str "route"; str "a" ]) ())
         (put_port webServer (D.route ~path:(str "/edsl-demo/b") ~handler:(js p [ str "route"; str "b" ]) ())
            (put_port tools
               (D.tool ~name:(str "edsl_demo_echo") ~description:(str "EDSL demo tool")
                  ~parameters:(record [ ("type", str "object"); ("properties", record []) ])
                  ~output:(record [ ("schema", record [ ("type", str "string") ]); ("render", js p [ str "render" ]) ])
                  ~execute:(js p [ str "execute"; str "tool" ]) ())
               done_))
        : ([ `WebServer | `Tools ], _, _) prog)

  (* 交集生命期: 每个 agent 都看不到演示插件的工具, agent 结束或本插件卸载即撤销 *)
  let gate =
    plugin ~name:"edsl-dsh-gate" ~host:Dsh.host ~inject:[] ~optional:[] ~provide:[]
      (on_scoped "agent/created" agent (fun ev -> field ev "agent")
         (fun _ here -> put_scoped here restrict (D.deny (list [ str "edsl_demo_echo" ])) done_)
         done_
        : (_, _, _) prog)

  (* 同一个限制, 按实例集合 (edsl/PROTOTYPE.md 10.34): 不等 agent/created, 装上时已有的 agent 也挂上 *)
  let each_gate =
    plugin ~name:"edsl-dsh-each" ~host:Dsh.host ~inject:[] ~optional:[] ~provide:[]
      (each_scoped agent (fun _ here -> put_scoped here restrict (D.deny (list [ str "edsl_demo_echo" ])) done_) done_
        : (_, _, _) prog)

  (* 按谓词挑实例 (同 Racket 版): 成员读所在 agent 的条目, 只有 minimal 预设的 agent 看不到演示工具 *)
  let each_preset =
    plugin ~name:"edsl-dsh-each-preset" ~host:Dsh.host ~inject:[] ~optional:[] ~provide:[]
      (each_scoped agent
         (fun _ here ->
           entry here (fun e ->
               if_ (eq (field e "preset") (str "minimal")) (put_scoped here restrict (D.deny (list [ str "edsl_demo_echo" ])) done_) done_))
         done_
        : (_, _, _) prog)

  (* 挂进 agent 的上下文 (同 Racket 版): 每个 agent 挂一个子插件, 它登记的工具落在那个 agent 自己的 tools 上 *)
  let agent_tool =
    let p = "dsh/demo/payload.cjs" in
    plugin ~name:"edsl-dsh-agent-tool" ~inject:[] ~ports:[ Port.decl tools ] ~optional:[] ~provide:[]
      (put_port tools
         (D.tool ~name:(str "edsl_agent_echo") ~description:(str "EDSL tool mounted into one agent")
            ~parameters:(record [ ("type", str "object"); ("properties", record []) ])
            ~output:(record [ ("schema", record [ ("type", str "string") ]); ("render", js p [ str "render" ]) ])
            ~execute:(js p [ str "execute"; str "agent" ]) ())
         done_
        : ([ `Tools ], _, _) prog)

  let mount_agent =
    plugin ~name:"edsl-dsh-mount" ~host:Dsh.host ~inject:[] ~optional:[] ~provide:[]
      (each_scoped agent (fun _ here -> mount here agent_mount agent_tool done_) done_
        : (_, _, _) prog)

  (* dsh-whale-widget 0.4.2 的改写. 内层: 原插件 root.inject 回调的部分 *)
  let w = "dsh/whale/payload.cjs"

  let whale_core =
    plugin ~name:"edsl-whale-core" ~inject:[]
      ~ports:[ Port.decl webServer; Port.decl credentials; Port.decl connection; Port.decl events ]
      ~optional:[] ~optional_ports:[ Port.decl deepseekAccount; Port.decl sessionTitle ] ~provide:[]
      (read_port credentials (fun c ->
           read_port connection_view (fun n ->
               read_port_opt deepseekAccount (fun a ->
                   read_port_opt sessionTitle (fun t ->
                       resource "dsh/whale/core.cjs"
                         [ record [ ("credentials", c); ("connection", n); ("deepseekAccount", a); ("sessionTitle", t) ];
                           list (List.map str whale_routes); list (List.map str whale_events) ]
                         (fun h ->
                           List.fold_right
                             (fun ev k ->
                               put_port events (D.listener ~event:(str ev) ~handler:(js w [ str "listener"; h; str ev ])) k)
                             whale_events
                             (List.fold_right
                                (fun r k ->
                                  put_port webServer (D.route ~path:(str r) ~handler:(js w [ str "route"; h; str r ]) ()) k)
                                whale_routes
                                (put_port webServer (D.tap_index (js w [ str "tap"; h ])) done_)))))))
        : ([ `WebServer | `Credentials | `Connection | `Events ], [ `DeepseekAccount | `SessionTitle ], _) prog)

  (* 外层: dns 解析序 (层目标 dnsOrder 上的一层), 原插件 root 上的 index-inject 行, 再 spawn 内层 *)
  let whale =
    plugin ~name:"edsl-whale" ~inject:[] ~ports:[ Port.decl events; Port.decl dnsOrder ] ~optional:[] ~provide:[]
      (put_port dnsOrder (D.dns_order `Ipv4first)
         (resource "dsh/whale/root.cjs" [ list [ str "webserver/index-inject" ] ] (fun root ->
              put_port events
                (D.listener ~event:(str "webserver/index-inject")
                   ~handler:(js w [ str "listener"; root; str "webserver/index-inject" ]))
                (spawn whale_core done_)))
        : ([ `Events | `DnsOrder ], _, _) prog)

  (* 分层在真实宿主上的对照 (同 ../racket/dsh.rkt): 层写法的 edsl-dns6, 覆盖式写法的两个 -ow *)
  let dns6 =
    plugin ~name:"edsl-dns6" ~inject:[] ~ports:[ Port.decl dnsOrder ] ~optional:[] ~provide:[]
      (put_port dnsOrder (D.dns_order ~prio:1 `Ipv6first) done_ : ([ `DnsOrder ], _, _) prog)

  let dns_ow name order =
    plugin ~name ~host:Dsh.host ~inject:[] ~optional:[] ~provide:[]
      (resource "dsh/overwrite-dns.cjs" [ str order ] (fun _ -> done_) : ([ `None ], _, _) prog)

  let dns4_ow = dns_ow "edsl-dns4-ow" "ipv4first"
  let dns6_ow = dns_ow "edsl-dns6-ow" "ipv6first"

  (* dsh-pet 0.4.9 的改写 (同 ../racket/dsh.rkt): 宿主服务交给 core 资源, petApi7340 由程序提供, 路由, 三个会话监听,
     三个斜杠命令经端口登记, 轮询是另一个资源, 最后按外部读取的回答决定拉不拉起桌面 Helper *)
  let pp = "dsh/pet/payload.cjs"

  let pet =
    let api h g = record [ ("register", js pp [ str "api"; h; str g; str "register" ]); ("list", js pp [ str "api"; h; str g; str "list" ]) ] in
    let helper h = resource "dsh/pet/helper.cjs" [ h ] (fun _ -> done_) in
    plugin ~name:"edsl-pet" ~inject:[]
      ~ports:[ Port.decl webServer; Port.decl agentDefaultModel; Port.decl credentials; Port.decl llm; Port.decl commands;
               Port.decl connection; Port.decl events ]
      ~optional:[] ~optional_ports:[ Port.decl deepseekAccount; Port.decl speechToText; Port.decl attachments ]
      ~provide:[] ~export:[ (petApi7340, 0) ]
      (read_port webServer_view (fun w ->
           read_port agentDefaultModel (fun m ->
               read_port credentials (fun c ->
                   read_port llm (fun l ->
                       read_port connection_view (fun n ->
                           read_port_opt deepseekAccount (fun a ->
                               read_port_opt speechToText (fun s ->
                                   read_port_opt attachments (fun t ->
                                       resource "dsh/pet/core.cjs"
                                         [ record [ ("webServer", w); ("agentDefaultModel", m); ("credentials", c); ("llm", l);
                                                    ("connection", n); ("deepseekAccount", a); ("speechToText", s);
                                                    ("attachments", t) ];
                                           record [ ("routes", list [ str "prefix /dsh-pet-7340" ]);
                                                    ("commands", list [ str "balance"; str "pet"; str "chat" ]);
                                                    ("events", list [ str "session/event"; str "session/event"; str "agent/error" ]);
                                                    ("provides", list [ str "petApi7340" ]) ] ]
                                         (fun h ->
                                           provide petApi7340
                                             (record [ ("balance", api h "balance"); ("voice", api h "voice");
                                                       ("speech", api h "speech"); ("memory", api h "memory") ])
                                             (put_port webServer
                                                (D.route ~kind:(str "prefix") ~path:(str "/dsh-pet-7340") ~handler:(js pp [ str "route"; h ]) ())
                                                (put_port events
                                                   (D.listener ~event:(str "session/event") ~handler:(js pp [ str "listener"; h; str "session/event"; int 0 ]))
                                                   (put_port events
                                                      (D.listener ~event:(str "session/event") ~handler:(js pp [ str "listener"; h; str "session/event"; int 1 ]))
                                                      (put_port events
                                                         (D.listener ~event:(str "agent/error") ~handler:(js pp [ str "listener"; h; str "agent/error"; int 0 ]))
                                                         (put_port commands
                                                            (D.command ~name:(str "balance") ~description:(str "手动触发桌宠余额显示（立即弹出余额气泡）")
                                                               ~handler:(js pp [ str "command"; h; str "balance" ]) ())
                                                            (put_port commands
                                                               (D.command ~name:(str "pet") ~description:(str "选择桌宠（/chat 对话的目标；支持选择框或手输 id/名字）")
                                                                  ~input:(record [ ("hint", str "[宠物 id 或名字]（留空查看当前）") ])
                                                                  ~handler:(js pp [ str "command"; h; str "pet" ]) ())
                                                               (put_port commands
                                                                  (D.command ~name:(str "chat") ~description:(str "与桌宠对话：留空 = 碎碎念一句；输入消息 = 正常对话")
                                                                     ~input:(record [ ("hint", str "[消息]（留空 = 碎碎念）") ])
                                                                     ~handler:(js pp [ str "command"; h; str "chat" ]) ())
                                                                  (resource "dsh/pet/loops.cjs" [ h ] (fun _ ->
                                                                       ext (record [ ("kind", str "display") ]) (fun g ->
                                                                           ext (record [ ("kind", str "env"); ("name", str "DSH_PET_DESKTOP_FORCE") ]) (fun f ->
                                                                               if_ g (helper h) (if_ (eq f (str "1")) (helper h) done_)))))))))))))))))))))
        : ( [ `WebServer | `AgentDefaultModel | `Credentials | `Llm | `Commands | `Connection | `Events ],
            [ `DeepseekAccount | `SpeechToText | `Attachments ],
            [ `PetApi7340 ] )
          prog)

  (* dsh-windows-mcp 0.2.11 的改写 (同 ../racket/dsh.rkt). 子 fiber: 原插件三次 ctx.inject(['tools']) 的部分 *)
  let wp = "dsh/wmcp/payload.cjs"

  let wmcp_tools =
    plugin ~name:"edsl-wmcp-tools" ~inject:[] ~ports:[ Port.decl tools ] ~local:[ wmcp ] ~optional:[] ~provide:[]
      (read wmcp (fun r ->
           read_port tools_view (fun t ->
               resource "dsh/wmcp/part.cjs"
                 [ field r "engine"; record [ ("tools", t) ]; str "tools"; list [ str "windows_mcp_doctor"; str "windows_desktop" ]; list [] ]
                 (fun h ->
                   put_port tools
                     (D.tool ~name:(str "windows_mcp_doctor")
                        ~description:(str "Diagnose the Windows-MCP bridge bundled by dsh-windows-mcp: uv/uvx availability, the ~/.windows-mcp install, the effective bridge row, which mcp__windows__* tools are registered, and a live desktop probe (UI Automation windows and display scaling). Use this when the Windows desktop tools are missing, failing, or report success while doing nothing.")
                        ~parameters:(record
                          [ ("type", str "object");
                            ("properties", record []);
                            ("additionalProperties", bool false) ])
                        ~output:(record [ ("schema", record
                            [ ("type", str "object");
                              ("properties", record
                                [ ("report", record
                                    [ ("type", str "string") ]) ]);
                              ("required", list [ str "report" ]);
                              ("additionalProperties", bool false) ]); ("render", js wp [ str "render"; h; str "windows_mcp_doctor" ]) ])
                        ~execute:(js wp [ str "execute"; h; str "windows_mcp_doctor" ]) ())
                   (put_port tools
                     (D.tool ~name:(str "windows_desktop")
                        ~description:(str "Reveal the Windows desktop capabilities (screenshots, clicking, typing, windows, clipboard, processes) for this session. Call it with no arguments to reveal all of them; the definitions come back in the result and the tools become callable on the next step.")
                        ~parameters:(record
                          [ ("type", str "object");
                            ("additionalProperties", bool false);
                            ("properties", record
                              [ ("names", record
                                  [ ("type", str "array");
                                    ("items", record
                                      [ ("type", str "string") ]);
                                    ("description", str "Capability names to reveal, e.g. \"mcp__windows__Screenshot\". Omit to reveal every capability.") ]);
                                ("query", record
                                  [ ("type", str "string");
                                    ("description", str "Optional keyword filter (screenshot, click, type, window, clipboard, process) when the exact name is unknown.") ]) ]) ])
                        ~output:(record [ ("schema", record
                            [ ("type", str "object");
                              ("additionalProperties", bool false);
                              ("properties", record
                                [ ("revealed", record
                                    [ ("type", str "array");
                                      ("items", record
                                        [ ("type", str "string") ]) ]);
                                  ("tools", record
                                    [ ("type", str "array");
                                      ("items", record
                                        [ ("type", str "object") ]) ]);
                                  ("note", record
                                    [ ("type", str "string") ]) ]);
                              ("required", list [ str "revealed"; str "tools"; str "note" ]) ]); ("render", js wp [ str "render"; h; str "windows_desktop" ]) ])
                        ~execute:(js wp [ str "execute"; h; str "windows_desktop" ]) ())
                   (put_port tools (D.guard (js wp [ str "guard"; h ])) done_)))))
        : ([ `Wmcp | `Tools ], _, _) prog)

  (* 子 fiber: 原插件 ctx.inject(['webServer']) 的部分, 6 条路由 *)
  let wmcp_routes = [ "/dsh-windows-mcp/state"; "/dsh-windows-mcp/prepare"; "/dsh-windows-mcp/prepare/cancel"; "/dsh-windows-mcp/bridge"; "/dsh-windows-mcp/update"; "/dsh-windows-mcp/settings" ]

  let wmcp_web =
    plugin ~name:"edsl-wmcp-web" ~inject:[] ~ports:[ Port.decl webServer ] ~local:[ wmcp ] ~optional:[]
      ~optional_ports:[ Port.decl tools_view; Port.decl connection ] ~provide:[]
      (read wmcp (fun r ->
           read_port webServer_view (fun w ->
               read_port_opt tools_view (fun t ->
                   read_port_opt connection_view (fun c ->
                       resource "dsh/wmcp/part.cjs"
                         [ field r "engine"; record [ ("webServer", w); ("tools", t); ("connection", c) ]; str "webServer";
                           list []; list (List.map str wmcp_routes) ]
                         (fun h ->
                           List.fold_right
                             (fun p k -> put_port webServer (D.route ~path:(str p) ~handler:(js wp [ str "route"; h; str p ]) ()) k)
                             wmcp_routes done_)))))
        : ([ `Wmcp | `WebServer ], [ `Tools | `Connection ], _) prog)

  (* 外层: 原插件的 apply, 把句柄提供给子 fiber; root 上的两个监听器; 每个 agent 一个门 *)
  let wmcp_plugin =
    plugin ~name:"edsl-wmcp" ~inject:[] ~ports:[ Port.decl events ] ~optional:[]
      ~optional_ports:[ Port.decl sessions; Port.decl agents ] ~provide:[ wmcp ]
      (read_port_opt sessions (fun s ->
           read_port_opt agents (fun a ->
               resource "dsh/wmcp/root.cjs"
                 [ record [ ("sessions", s); ("agents", a) ]; list [ str "agent/created"; str "agent/disposed"; str "agent/pre-step"; str "tools/change" ] ]
                 (fun e ->
                   provide wmcp (record [ ("engine", e) ])
                     (put_port events (D.listener ~event:(str "agent/pre-step") ~handler:(js wp [ str "listener"; e; str "agent/pre-step" ]))
                        (put_port events (D.listener ~event:(str "tools/change") ~handler:(js wp [ str "listener"; e; str "tools/change" ]))
                           (on_scoped "agent/created" agent (fun ev -> field ev "agent")
                              (fun ev here ->
                                resource "dsh/wmcp/agent.cjs" [ e; field ev "agent" ] (fun g ->
                                    observe (record [ ("kind", str "source"); ("of", g) ]) (fun d ->
                                        if_ (field d "any") (put_scoped here restrict (D.deny (field d "deny")) done_) done_)))
                              (spawn wmcp_tools (spawn wmcp_web done_))))))))
        : ([ `Wmcp | `Events ], [ `Sessions | `Agents ], [ `Wmcp ]) prog)

  (* 依次读端口 (dsh-context 与 dsh-ops 的改写用), 把 (字段名, 值) 交给 k *)
  let rec reads ports k acc =
    match ports with [] -> k (List.rev acc) | (n, p) :: rest -> read_port p (fun v -> reads rest k ((n, v) :: acc))

  let rec reads_opt ports k acc =
    match ports with [] -> k (List.rev acc) | (n, p) :: rest -> read_port_opt p (fun v -> reads_opt rest k ((n, v) :: acc))

  (* dsh-context 0.87.1 宿主半侧的改写 (同 ../racket/dsh.rkt). 原插件每个 inject 回调对应一个子 fiber (part 资源) *)
  let cp = "dsh/context/payload.cjs"
  let ctx_api = "/api/dsh-context/"

  (* 子 fiber: 第 index 个回调, 依赖 ports 与 opt; 登记 routes (路径的末段) 与 sections *)
  let context_child ~name ~index ~ports ~opt ~routes ~sections =
    let decl l = List.map (fun (_, p) -> Port.decl p) l in
    let routes = List.map (( ^ ) ctx_api) routes in
    plugin ~name ~inject:[] ~ports:(decl ports) ~local:[ dshctx ] ~optional:[] ~optional_ports:(decl opt) ~provide:[]
      (read dshctx (fun r ->
           reads ports
             (fun vs ->
               reads_opt opt
                 (fun os ->
                   let args =
                     [ field r "engine"; record (vs @ os); int index; str (String.concat "," (List.map fst ports));
                       list (List.map str routes); list (List.map str sections) ]
                   in
                   if routes = [] && sections = [] then resource "dsh/context/part.cjs" args (fun _ -> done_)
                   else
                     resource "dsh/context/part.cjs" args (fun h ->
                         List.fold_right
                           (fun p k ->
                             put_port connection
                               (D.fetch_route ~path:(str p) ~methods:(list [ str "POST" ]) ~request_body:(str "buffered")
                                  ~fetch:(js cp [ str "route"; h; str p ]) ())
                               k)
                           routes
                           (List.fold_right
                              (fun n k -> put_port systemPrompt (D.section ~name:(str n) ~define:(js cp [ str "section"; h; str n ])) k)
                              sections done_)))
                 [])
             []))

  (* 第 0 个 inject 回调: 版本 *)
  let context_version =
    context_child ~name:"edsl-context-version" ~index:0 ~ports:[ ("connection", connection_view) ]
      ~opt:[] ~routes:["version"] ~sections:[]

  (* 第 1 个 inject 回调: 余额 (调用期从外层读账户与设置) *)
  let context_balance =
    context_child ~name:"edsl-context-balance" ~index:1 ~ports:[ ("connection", connection_view) ]
      ~opt:[] ~routes:["balance"] ~sections:[]

  (* 第 2 个 inject 回调: 推荐 *)
  let context_recom =
    context_child ~name:"edsl-context-recom" ~index:2 ~ports:[ ("connection", connection_view) ]
      ~opt:[] ~routes:["recom"] ~sections:[]

  (* 第 3 个 inject 回调: 技能目录 *)
  let context_skills =
    context_child ~name:"edsl-context-skills" ~index:3 ~ports:[ ("connection", connection_view) ]
      ~opt:[] ~routes:["skills"] ~sections:[]

  (* 第 4 个 inject 回调: 子 agent 一览 (装上时就读会话与持久化) *)
  let context_fleet =
    context_child ~name:"edsl-context-fleet" ~index:4 ~ports:[ ("connection", connection_view) ]
      ~opt:[ ("sessions", sessions); ("sessionPersistence", sessionPersistence) ] ~routes:["fleet"] ~sections:[]

  (* 第 5 个 inject 回调: 附件预览 *)
  let context_attachment =
    context_child ~name:"edsl-context-attachment" ~index:5 ~ports:[ ("connection", connection_view) ]
      ~opt:[] ~routes:["attachment"] ~sections:[]

  (* 第 6 个 inject 回调: 上下文明细 *)
  let context_detail =
    context_child ~name:"edsl-context-detail" ~index:6 ~ports:[ ("connection", connection_view); ("sessions", sessions) ]
      ~opt:[] ~routes:["detail"] ~sections:[]

  (* 第 7 个 inject 回调: 明细增量 *)
  let context_delta =
    context_child ~name:"edsl-context-delta" ~index:7 ~ports:[ ("connection", connection_view); ("sessions", sessions) ]
      ~opt:[] ~routes:["delta"] ~sections:[]

  (* 第 8 个 inject 回调: 会话事实 (调用期读会话与投影) *)
  let context_facts =
    context_child ~name:"edsl-context-facts" ~index:8 ~ports:[ ("connection", connection_view) ]
      ~opt:[ ("sessions", sessions); ("sessionProjections", sessionProjections_view) ] ~routes:["facts"] ~sections:[]

  (* 第 9 个 inject 回调: 历史 (装上时就读会话与查询) *)
  let context_history =
    context_child ~name:"edsl-context-history" ~index:9 ~ports:[ ("connection", connection_view) ]
      ~opt:[ ("sessions", sessions); ("sessionQuery", sessionQuery) ] ~routes:["history"] ~sections:[]

  (* 第 10 个 inject 回调: 命令页 (调用期读持久化) *)
  let context_commands =
    context_child ~name:"edsl-context-commands" ~index:10 ~ports:[ ("connection", connection_view); ("sessionQuery", sessionQuery) ]
      ~opt:[ ("sessionPersistence", sessionPersistence) ] ~routes:["commands"] ~sections:[]

  (* 第 11 个 inject 回调: 各会话的头部 (装上时就读持久化) *)
  let context_heads =
    context_child ~name:"edsl-context-heads" ~index:11 ~ports:[ ("connection", connection_view); ("sessionQuery", sessionQuery); ("sessions", sessions); ("sessionProjectionCache", sessionProjectionCache); ("sessionProjections", sessionProjections_view) ]
      ~opt:[ ("sessionPersistence", sessionPersistence) ] ~routes:["heads"] ~sections:[]

  (* 第 12 个 inject 回调: 持久化的 contextTimeline 行压缩成只有头部的形状 (后台遍历, 原插件不能中止, 这里也不能) *)
  let context_sweep =
    context_child ~name:"edsl-context-sweep" ~index:12 ~ports:[ ("sessionProjectionCache", sessionProjectionCache); ("storageDomain", storageDomain) ]
      ~opt:[] ~routes:[] ~sections:[]

  (* 第 13 个 inject 回调: 回填的状态与触发 *)
  let context_backfill =
    context_child ~name:"edsl-context-backfill" ~index:13 ~ports:[ ("connection", connection_view) ]
      ~opt:[] ~routes:["backfill"] ~sections:[]

  (* 第 14 个 inject 回调: 投影回填的执行者 (释放即 abort) *)
  let context_backfill_runner =
    context_child ~name:"edsl-context-backfill-runner" ~index:14 ~ports:[ ("sessionQuery", sessionQuery); ("sessionProjectionCache", sessionProjectionCache); ("sessionPersistence", sessionPersistence); ("sessions", sessions) ]
      ~opt:[] ~routes:[] ~sections:[]

  (* 第 15 个 inject 回调: 快照 *)
  let context_snapshot =
    context_child ~name:"edsl-context-snapshot" ~index:15 ~ports:[ ("connection", connection_view); ("sessionQuery", sessionQuery); ("sessions", sessions); ("sessionProjectionCache", sessionProjectionCache); ("sessionProjections", sessionProjections_view) ]
      ~opt:[] ~routes:["snapshot"] ~sections:[]

  (* 第 16 个 inject 回调: 概览 *)
  let context_overview =
    context_child ~name:"edsl-context-overview" ~index:16 ~ports:[ ("connection", connection_view); ("sessionQuery", sessionQuery); ("sessions", sessions); ("sessionProjectionCache", sessionProjectionCache); ("sessionProjections", sessionProjections_view) ]
      ~opt:[] ~routes:["overview"] ~sections:[]

  (* 第 17 个 inject 回调: 系统提示前后两段 (次序由宿主的 getSectionOrder 给出, 在载荷里算) *)
  let context_prompt =
    context_child ~name:"edsl-context-prompt" ~index:17 ~ports:[ ("systemPrompt", systemPrompt_view) ]
      ~opt:[] ~routes:[] ~sections:["dsh-context:prompt-prefix"; "dsh-context:prompt-suffix"]

  let context_listeners =
    [ ("agent/pre-step", 0, true); ("session/event", 0, false); ("session/disposed", 0, false);
      ("session/disposed", 1, false); ("session/created", 0, false); ("session/disposed", 2, false) ]

  let context_projections = [ ("contextTimeline", 47); ("contextHeaders", 1); ("contextActivity", 7) ]

  let context_injects =
    [ "connection";
      "connection";
      "connection";
      "connection";
      "connection";
      "connection";
      "connection,sessions";
      "connection,sessions";
      "connection";
      "connection";
      "connection,sessionQuery";
      "connection,sessionQuery,sessions,sessionProjectionCache,sessionProjections";
      "sessionProjectionCache,storageDomain";
      "connection";
      "sessionQuery,sessionProjectionCache,sessionPersistence,sessions";
      "connection,sessionQuery,sessions,sessionProjectionCache,sessionProjections";
      "connection,sessionQuery,sessions,sessionProjectionCache,sessionProjections";
      "systemPrompt" ]

  (* 外层: 原插件的 apply (root 资源), 三个投影, 六个监听器, 十八个子 fiber; 工具归因不运行 *)
  let context_plugin =
    let opt =
      [ ("appReady", appReady); ("deepseekAccount", deepseekAccount); ("credentials", credentials);
        ("settings", settings_view); ("llm", llm); ("agents", agents); ("agentPresets", agentPresets_view);
        ("skills", skills_view); ("workspaceRegistry", workspaceRegistry); ("attachments", attachments);
        ("dshHomePath", dshHomePath); ("sessionQuery", sessionQuery); ("sessionPersistence", sessionPersistence) ]
    in
    plugin ~name:"edsl-context" ~inject:[] ~ports:[ Port.decl sessionProjections; Port.decl events ] ~optional:[]
      ~optional_ports:(List.map (fun (_, p) -> Port.decl p) opt) ~provide:[ dshctx ]
      (read_port sessionProjections_view (fun j ->
           reads_opt opt
             (fun os ->
               resource "dsh/context/root.cjs"
                 [ record (("sessionProjections", j) :: os);
                   record
                     [ ("events", list (List.map (fun (e, _, p) -> str (if p then e ^ " prepend" else e)) context_listeners));
                       ("projections", list (List.map (fun (k, _) -> str k) context_projections));
                       ("injects", list (List.map str context_injects)) ] ]
                 (fun e ->
                   provide dshctx (record [ ("engine", e) ])
                     (List.fold_right
                        (fun (k, v) rest ->
                          put_port sessionProjections
                            (D.projection ~key:(str k) ~state_version:v ~define:(js cp [ str "projection"; e; str k ])
                               ~on_handle:(js cp [ str "handle"; e; str k ]) ())
                            rest)
                        context_projections
                        (List.fold_right
                           (fun (ev, i, p) rest ->
                             let handler = js cp [ str "listener"; e; str ev; int i ] in
                             put_port events
                               (if p then D.prepended ~event:(str ev) ~handler else D.listener ~event:(str ev) ~handler)
                               rest)
                           context_listeners
                           (spawn context_version (spawn context_balance (spawn context_recom (spawn context_skills (spawn context_fleet (spawn context_attachment (spawn context_detail (spawn context_delta (spawn context_facts (spawn context_history (spawn context_commands (spawn context_heads (spawn context_sweep (spawn context_backfill (spawn context_backfill_runner (spawn context_snapshot (spawn context_overview (spawn context_prompt done_))))))))))))))))))))))
             [])
        : (_, _, [ `Dshctx ]) prog)

  let context_plugins =
    [ context_version; context_balance; context_recom; context_skills; context_fleet; context_attachment; context_detail; context_delta; context_facts; context_history; context_commands; context_heads; context_sweep; context_backfill; context_backfill_runner; context_snapshot; context_overview; context_prompt; context_plugin ]

  (* dsh-ops 0.5.5 宿主半侧的改写 (同 ../racket/dsh.rkt). 原插件每个 inject 回调对应一个部件 (part 资源),
     回调里再 inject 的是部件的子部件 (经 opspart 拿到外层部件); 图按平台生成 (Sym.platform) *)
  let op = "dsh/ops/payload.cjs"
  let events_port = events
  (* 部件里按平台取值的字段 (Racket 版写成 platform-case) *)
  let pf l = List.assoc !Sym.platform l

  (* 同一事件上的第几个: [a; b; a] -> [(a, 0); (b, 0); (a, 1)] *)
  let ev_index events =
    let rec go seen = function
      | [] -> []
      | e :: rest ->
          let k = try List.assoc e seen with Not_found -> 0 in
          (e, k) :: go ((e, k + 1) :: List.remove_assoc e seen) rest
    in
    go [] events

  (* 部件: owner 的第 k 个以依赖 ports 登记的回调 (owner 为 "" 时是外层部件里的嵌套回调, 经 opspart 拿到外层部件);
     登记 sections、provides、typert、preset、events; nested 非空时私有地提供 opspart 并 spawn 子部件 *)
  let ops_part ~name ~owner ~k ~listens ~ports ~opt ~events ~sections ~provides ~typert:typ ~preset ~dispatch ~nested =
    let decl l = List.map (fun (_, p) -> Port.decl p) l in
    let ports_decl =
      decl ports @ (if provides = [] then [] else [ Port.decl hostServices ]) @ if listens then [ Port.decl events_port ] else []
    in
    let parent, handle =
      if owner = "" then (opspart, "part")
      else if String.length owner > 9 && String.sub owner 0 9 = "consumer-" then (opsmode, "consumer")
      else (opsctx, "engine")
    in
    plugin ~name ~inject:[] ~ports:ports_decl ~local:[ parent ] ~optional:[] ~optional_ports:(decl opt)
      ~provide:(if nested = [] then [] else [ opspart ])
      (read parent (fun r ->
           reads ports
             (fun vs ->
               reads_opt opt
                 (fun os ->
                   let strs l = list (List.map str l) in
                   let want =
                     record
                       [ ("events", strs events); ("sections", strs sections); ("provides", strs provides);
                         ("typert", strs typ); ("dispatch", int dispatch);
                         ("injects", strs (List.map (fun (_, g) -> g) nested)) ]
                   in
                   let args = [ field r handle; record (vs @ os); str owner; str (String.concat "," (List.map fst ports)); int k; want ] in
                   let puts h =
                     (if nested = [] then fun rest -> rest else fun rest -> provide opspart (record [ ("part", h) ]) rest)
                     (List.fold_right
                       (fun (k, n) rest -> put_port systemPrompt (D.section ~name:(str n) ~define:(js op [ str "section"; h; int k ])) rest)
                       (List.mapi (fun k n -> (k, n)) sections)
                       (List.fold_right
                          (fun n rest -> put_port hostServices (D.host_service ~name:(str n) ~define:(js op [ str "service"; h; str n ])) rest)
                          provides
                          (List.fold_right
                             (fun (k, x) rest ->
                               match String.split_on_char '/' x with
                               | [ pk; face ] ->
                                   put_port typert
                                     (D.typert_contribution ~package:(str pk) ~face:(str face) ~define:(js op [ str "typert"; h; int k ]))
                                     rest
                               | _ -> invalid_arg x)
                             (List.mapi (fun k x -> (k, x)) typ)
                             ((if preset then fun rest -> put_port agentPresets (D.preset ~id:(str "ops-ptc") ~define:(js op [ str "preset"; h ])) rest
                               else fun rest -> rest)
                                (List.fold_right
                                   (fun (e, k) rest ->
                                     put_port events_port (D.listener ~event:(str e) ~handler:(js op [ str "listener"; h; str e; int k ])) rest)
                                   (ev_index events)
                                   (List.fold_right (fun (c, _) rest -> spawn c rest) nested done_))))))
                   in
                   if sections = [] && provides = [] && typ = [] && (not preset) && events = [] && nested = [] then
                     resource "dsh/ops/part.cjs" args (fun _ -> done_)
                   else resource "dsh/ops/part.cjs" args puts)
                 [])
             []))

  (* 部件: root:agentPresets#0 -- ops-ptc 预设 (读宿主的补丁片段之后异步登记) *)
  let ops_preset =
    ops_part ~name:"edsl-ops-preset" ~owner:"root" ~k:0 ~listens:false ~ports:[ ("agentPresets", agentPresets_view) ] ~opt:[ ("settings", settings_view) ]
      ~events:[] ~sections:[] ~provides:[] ~typert:[] ~preset:true ~dispatch:0
      ~nested:[]

  (* 部件: runtime-settings:typert,subprocess#0 -- 运行时设置的动作: 服务 opsSettings (浏览器半侧用) 与 typert 的描述 *)
  let ops_settings =
    ops_part ~name:"edsl-ops-settings" ~owner:"runtime-settings" ~k:0 ~listens:false ~ports:[ ("typert", typert_view); ("subprocess", subprocess) ] ~opt:[]
      ~events:[] ~sections:[] ~provides:["opsSettings"] ~typert:["dsh-ops/host"] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-minimal:tools,systemPrompt,sandboxPolicy,subprocess#0 -- minimal 模式的文件工具 *)
  let ops_minimal =
    ops_part ~name:"edsl-ops-minimal" ~owner:"consumer-minimal" ~k:0 ~listens:true ~ports:[ ("tools", tools_view); ("systemPrompt", systemPrompt_view); ("sandboxPolicy", sandboxPolicy); ("subprocess", subprocess) ] ~opt:[ ("agents", agents) ]
      ~events:["agent/created"; "agent/disposed"; "session/disposed"; "session/event"; "session/event"; "system-prompt/assemble"] ~sections:["dsh-ops:discovery-tools"] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-standard:tools,systemPrompt,sandboxPolicy,subprocess#0 -- standard 模式的文件工具 *)
  let ops_standard =
    ops_part ~name:"edsl-ops-standard" ~owner:"consumer-standard" ~k:0 ~listens:true ~ports:[ ("tools", tools_view); ("systemPrompt", systemPrompt_view); ("sandboxPolicy", sandboxPolicy); ("subprocess", subprocess) ] ~opt:[ ("agents", agents) ]
      ~events:["agent/created"; "agent/disposed"; "session/disposed"; "session/event"; "session/event"; "system-prompt/assemble"] ~sections:["dsh-ops:repository-tooling:mode-standard"] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-standard:tools,systemPrompt,sandboxPolicy,subprocess#1 -- standard 模式的工具发现 *)
  let ops_standard_discovery =
    ops_part ~name:"edsl-ops-standard-discovery" ~owner:"consumer-standard" ~k:1 ~listens:true ~ports:[ ("tools", tools_view); ("systemPrompt", systemPrompt_view); ("sandboxPolicy", sandboxPolicy); ("subprocess", subprocess) ] ~opt:[ ("agents", agents) ]
      ~events:["agent/created"; "agent/disposed"; "session/disposed"; "session/event"; "session/event"; "system-prompt/assemble"] ~sections:["dsh-ops:discovery-tools"] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-standard:tools#0 -- standard 模式替换官方工具 (没有会话 Bash 时) *)
  let ops_standard_replace =
    ops_part ~name:"edsl-ops-standard-replace" ~owner:"consumer-standard" ~k:0 ~listens:true ~ports:[ ("tools", tools_view) ] ~opt:[ ("agents", agents) ]
      ~events:["agent/created"; "agent/disposed"; "session/event"] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:1
      ~nested:[]

  (* 部件: consumer-ptc:tools,systemPrompt,sandboxPolicy,subprocess#0 -- ptc 模式 *)
  let ops_ptc =
    ops_part ~name:"edsl-ops-ptc" ~owner:"consumer-ptc" ~k:0 ~listens:true ~ports:[ ("tools", tools_view); ("systemPrompt", systemPrompt_view); ("sandboxPolicy", sandboxPolicy); ("subprocess", subprocess) ] ~opt:[ ("agents", agents); ("ptcRuntime", ptcRuntime) ]
      ~events:["agent/created"; "agent/disposed"; "session/disposed"; "session/event"; "session/event"; "system-prompt/assemble"; "system-prompt/change"] ~sections:["dsh-ops:repository-tooling:mode-ptc"] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-ops-ptc:tools,systemPrompt,sandboxPolicy,subprocess#0 -- ops-ptc 模式 *)
  let ops_ops_ptc =
    ops_part ~name:"edsl-ops-ops-ptc" ~owner:"consumer-ops-ptc" ~k:0 ~listens:true ~ports:[ ("tools", tools_view); ("systemPrompt", systemPrompt_view); ("sandboxPolicy", sandboxPolicy); ("subprocess", subprocess) ] ~opt:[ ("agents", agents); ("ptcRuntime", ptcRuntime) ]
      ~events:["agent/created"; "agent/disposed"; "session/disposed"; "session/event"; "session/event"; "system-prompt/assemble"; "system-prompt/change"] ~sections:["dsh-ops:repository-tooling:mode-ptc"] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-cordis:tools,systemPrompt,sandboxPolicy,subprocess#0 -- cordis 模式的文件工具 *)
  let ops_cordis =
    ops_part ~name:"edsl-ops-cordis" ~owner:"consumer-cordis" ~k:0 ~listens:true ~ports:[ ("tools", tools_view); ("systemPrompt", systemPrompt_view); ("sandboxPolicy", sandboxPolicy); ("subprocess", subprocess) ] ~opt:[ ("agents", agents) ]
      ~events:["agent/created"; "agent/disposed"; "session/disposed"; "session/event"; "session/event"; "system-prompt/assemble"] ~sections:["dsh-ops:repository-tooling:mode-cordis"] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-cordis:tools,systemPrompt,sandboxPolicy,subprocess#1 -- cordis 模式的工具发现 *)
  let ops_cordis_discovery =
    ops_part ~name:"edsl-ops-cordis-discovery" ~owner:"consumer-cordis" ~k:1 ~listens:true ~ports:[ ("tools", tools_view); ("systemPrompt", systemPrompt_view); ("sandboxPolicy", sandboxPolicy); ("subprocess", subprocess) ] ~opt:[ ("agents", agents) ]
      ~events:["agent/created"; "agent/disposed"; "session/disposed"; "session/event"; "session/event"; "system-prompt/assemble"] ~sections:["dsh-ops:discovery-tools"] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-cordis:tools#0 -- cordis 模式替换官方工具 (没有会话 Bash 时) *)
  let ops_cordis_replace =
    ops_part ~name:"edsl-ops-cordis-replace" ~owner:"consumer-cordis" ~k:0 ~listens:true ~ports:[ ("tools", tools_view) ] ~opt:[ ("agents", agents) ]
      ~events:["agent/created"; "agent/disposed"; "session/event"] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:1
      ~nested:[]

  (* 部件: consumer-<模式>:tools,systemPrompt,sandboxPolicy,subprocess#0 -- 常驻工具关着时的工具发现 *)
  let ops_standard_discovery_0 =
    ops_part ~name:"edsl-ops-standard-discovery-0" ~owner:"consumer-standard" ~k:0 ~listens:true ~ports:[ ("tools", tools_view); ("systemPrompt", systemPrompt_view); ("sandboxPolicy", sandboxPolicy); ("subprocess", subprocess) ] ~opt:[ ("agents", agents) ]
      ~events:["agent/created"; "agent/disposed"; "session/disposed"; "session/event"; "session/event"; "system-prompt/assemble"] ~sections:["dsh-ops:discovery-tools"] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  let ops_cordis_discovery_0 =
    ops_part ~name:"edsl-ops-cordis-discovery-0" ~owner:"consumer-cordis" ~k:0 ~listens:true ~ports:[ ("tools", tools_view); ("systemPrompt", systemPrompt_view); ("sandboxPolicy", sandboxPolicy); ("subprocess", subprocess) ] ~opt:[ ("agents", agents) ]
      ~events:["agent/created"; "agent/disposed"; "session/disposed"; "session/event"; "session/event"; "system-prompt/assemble"] ~sections:["dsh-ops:discovery-tools"] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-<模式>:tools#1 -- Windows 上会话 Bash 在时替换官方工具 (也隐藏官方的 Windows shell) *)
  let ops_standard_replace_1 =
    ops_part ~name:"edsl-ops-standard-replace-1" ~owner:"consumer-standard" ~k:1 ~listens:true ~ports:[ ("tools", tools_view) ] ~opt:[ ("agents", agents) ]
      ~events:["agent/created"; "agent/disposed"; "session/event"] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:1
      ~nested:[]

  let ops_cordis_replace_1 =
    ops_part ~name:"edsl-ops-cordis-replace-1" ~owner:"consumer-cordis" ~k:1 ~listens:true ~ports:[ ("tools", tools_view) ] ~opt:[ ("agents", agents) ]
      ~events:["agent/created"; "agent/disposed"; "session/event"] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:1
      ~nested:[]

  (* 部件: consumer-<模式>:sandboxPolicy,tools#0 -- Windows 上会话 Bash 关着时 PTC 的工作区准备 *)
  let ops_ptc_workspace_2_0 =
    ops_part ~name:"edsl-ops-ptc-workspace-2-0" ~owner:"consumer-ptc" ~k:0 ~listens:true ~ports:[ ("sandboxPolicy", sandboxPolicy); ("tools", tools_view) ] ~opt:[]
      ~events:["tools/execute"] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  let ops_ops_ptc_workspace_2_0 =
    ops_part ~name:"edsl-ops-ops-ptc-workspace-2-0" ~owner:"consumer-ops-ptc" ~k:0 ~listens:true ~ports:[ ("sandboxPolicy", sandboxPolicy); ("tools", tools_view) ] ~opt:[]
      ~events:["tools/execute"] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-minimal:tools#1 -- minimal 模式隐藏官方的 Windows shell *)
  let ops_minimal_replace =
    ops_part ~name:"edsl-ops-minimal-replace" ~owner:"consumer-minimal" ~k:1 ~listens:true ~ports:[ ("tools", tools_view) ] ~opt:[ ("agents", agents) ]
      ~events:["agent/created"; "agent/disposed"; "session/event"] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:1
      ~nested:[]

  (* 部件: consumer-ptc:tools#1 -- ptc 模式隐藏官方的 Windows shell *)
  let ops_ptc_replace =
    ops_part ~name:"edsl-ops-ptc-replace" ~owner:"consumer-ptc" ~k:1 ~listens:true ~ports:[ ("tools", tools_view) ] ~opt:[ ("agents", agents) ]
      ~events:["agent/created"; "agent/disposed"; "session/event"] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:1
      ~nested:[]

  (* 部件: consumer-ops-ptc:tools#1 -- ops-ptc 模式隐藏官方的 Windows shell *)
  let ops_ops_ptc_replace =
    ops_part ~name:"edsl-ops-ops-ptc-replace" ~owner:"consumer-ops-ptc" ~k:1 ~listens:true ~ports:[ ("tools", tools_view) ] ~opt:[ ("agents", agents) ]
      ~events:["agent/created"; "agent/disposed"; "session/event"] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:1
      ~nested:[]

  (* 部件: consumer-minimal:sandboxPolicy,tools#0 -- minimal 模式执行 shell 类工具前准备工作区的 ACL (workspace-preparation.js) *)
  let ops_minimal_workspace =
    ops_part ~name:"edsl-ops-minimal-workspace" ~owner:"consumer-minimal" ~k:0 ~listens:true ~ports:[ ("sandboxPolicy", sandboxPolicy); ("tools", tools_view) ] ~opt:[]
      ~events:["tools/execute"] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-minimal:tools#0 / sandbox#0 -- 沙箱在场时重新协调 *)
  let ops_minimal_bash_sandbox =
    ops_part ~name:"edsl-ops-minimal-bash-sandbox" ~owner:"" ~k:0 ~listens:false ~ports:[ ("sandbox", sandbox) ] ~opt:[]
      ~events:[] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-minimal:tools#0 / jobs#0 -- 任务服务在场时记下它 *)
  let ops_minimal_bash_jobs =
    ops_part ~name:"edsl-ops-minimal-bash-jobs" ~owner:"" ~k:0 ~listens:false ~ports:[ ("jobs", jobs) ] ~opt:[]
      ~events:[] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-minimal:tools#0 / sandboxPolicy,subprocess#0 -- 权限与执行器在场时才发布 Bash *)
  let ops_minimal_bash_authority =
    ops_part ~name:"edsl-ops-minimal-bash-authority" ~owner:"" ~k:0 ~listens:false ~ports:[ ("sandboxPolicy", sandboxPolicy); ("subprocess", subprocess) ] ~opt:[]
      ~events:[] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-minimal:tools#0 -- minimal 模式的会话 Bash (session-shells.js 的 mountSessionBash) *)
  let ops_minimal_bash =
    ops_part ~name:"edsl-ops-minimal-bash" ~owner:"consumer-minimal" ~k:0 ~listens:true ~ports:[ ("tools", tools_view) ] ~opt:[ ("agents", agents); ("sandboxPolicy", sandboxPolicy); ("sandbox", sandbox); ("subprocess", subprocess) ]
      ~events:["agent/created"; "agent/disposed"; "session/event"] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[ (ops_minimal_bash_sandbox, "sandbox"); (ops_minimal_bash_jobs, "jobs"); (ops_minimal_bash_authority, "sandboxPolicy,subprocess") ]

  (* 部件: consumer-minimal:tools,systemPrompt#0 -- minimal 模式的 Bash 提示段与任务等待的提示 (job-wait-guidance.js) *)
  let ops_minimal_guidance =
    ops_part ~name:"edsl-ops-minimal-guidance" ~owner:"consumer-minimal" ~k:0 ~listens:true ~ports:[ ("tools", tools_view); ("systemPrompt", systemPrompt_view) ] ~opt:[]
      ~events:["tools/post-execute"] ~sections:["dsh-ops:tool-bash:minimal"] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-standard:sandboxPolicy,tools#0 -- standard 模式执行 shell 类工具前准备工作区的 ACL (workspace-preparation.js) *)
  let ops_standard_workspace =
    ops_part ~name:"edsl-ops-standard-workspace" ~owner:"consumer-standard" ~k:0 ~listens:true ~ports:[ ("sandboxPolicy", sandboxPolicy); ("tools", tools_view) ] ~opt:[]
      ~events:["tools/execute"] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-standard:tools#0 / sandbox#0 -- 沙箱在场时重新协调 *)
  let ops_standard_bash_sandbox =
    ops_part ~name:"edsl-ops-standard-bash-sandbox" ~owner:"" ~k:0 ~listens:false ~ports:[ ("sandbox", sandbox) ] ~opt:[]
      ~events:[] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-standard:tools#0 / jobs#0 -- 任务服务在场时记下它 *)
  let ops_standard_bash_jobs =
    ops_part ~name:"edsl-ops-standard-bash-jobs" ~owner:"" ~k:0 ~listens:false ~ports:[ ("jobs", jobs) ] ~opt:[]
      ~events:[] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-standard:tools#0 / sandboxPolicy,subprocess#0 -- 权限与执行器在场时才发布 Bash *)
  let ops_standard_bash_authority =
    ops_part ~name:"edsl-ops-standard-bash-authority" ~owner:"" ~k:0 ~listens:false ~ports:[ ("sandboxPolicy", sandboxPolicy); ("subprocess", subprocess) ] ~opt:[]
      ~events:[] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-standard:tools#0 -- standard 模式的会话 Bash (session-shells.js 的 mountSessionBash) *)
  let ops_standard_bash =
    ops_part ~name:"edsl-ops-standard-bash" ~owner:"consumer-standard" ~k:0 ~listens:true ~ports:[ ("tools", tools_view) ] ~opt:[ ("agents", agents); ("sandboxPolicy", sandboxPolicy); ("sandbox", sandbox); ("subprocess", subprocess) ]
      ~events:["agent/created"; "agent/disposed"; "session/event"] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[ (ops_standard_bash_sandbox, "sandbox"); (ops_standard_bash_jobs, "jobs"); (ops_standard_bash_authority, "sandboxPolicy,subprocess") ]

  (* 部件: consumer-standard:tools,systemPrompt#0 -- standard 模式的 Bash 提示段与任务等待的提示 (job-wait-guidance.js) *)
  let ops_standard_guidance =
    ops_part ~name:"edsl-ops-standard-guidance" ~owner:"consumer-standard" ~k:0 ~listens:true ~ports:[ ("tools", tools_view); ("systemPrompt", systemPrompt_view) ] ~opt:[]
      ~events:["tools/post-execute"] ~sections:["dsh-ops:tool-bash:standard"] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-ptc:sandboxPolicy,tools#0 -- ptc 模式执行 shell 类工具前准备工作区的 ACL (workspace-preparation.js) *)
  let ops_ptc_workspace =
    ops_part ~name:"edsl-ops-ptc-workspace" ~owner:"consumer-ptc" ~k:0 ~listens:true ~ports:[ ("sandboxPolicy", sandboxPolicy); ("tools", tools_view) ] ~opt:[]
      ~events:["tools/execute"] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-ptc:tools#0 / sandbox#0 -- 沙箱在场时重新协调 *)
  let ops_ptc_bash_sandbox =
    ops_part ~name:"edsl-ops-ptc-bash-sandbox" ~owner:"" ~k:0 ~listens:false ~ports:[ ("sandbox", sandbox) ] ~opt:[]
      ~events:[] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-ptc:tools#0 / jobs#0 -- 任务服务在场时记下它 *)
  let ops_ptc_bash_jobs =
    ops_part ~name:"edsl-ops-ptc-bash-jobs" ~owner:"" ~k:0 ~listens:false ~ports:[ ("jobs", jobs) ] ~opt:[]
      ~events:[] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-ptc:tools#0 / sandboxPolicy,subprocess#0 -- 权限与执行器在场时才发布 Bash *)
  let ops_ptc_bash_authority =
    ops_part ~name:"edsl-ops-ptc-bash-authority" ~owner:"" ~k:0 ~listens:false ~ports:[ ("sandboxPolicy", sandboxPolicy); ("subprocess", subprocess) ] ~opt:[]
      ~events:[] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-ptc:tools#0 -- ptc 模式的会话 Bash (session-shells.js 的 mountSessionBash) *)
  let ops_ptc_bash =
    ops_part ~name:"edsl-ops-ptc-bash" ~owner:"consumer-ptc" ~k:0 ~listens:true ~ports:[ ("tools", tools_view) ] ~opt:[ ("agents", agents); ("sandboxPolicy", sandboxPolicy); ("sandbox", sandbox); ("subprocess", subprocess) ]
      ~events:["agent/created"; "agent/disposed"; "session/event"] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[ (ops_ptc_bash_sandbox, "sandbox"); (ops_ptc_bash_jobs, "jobs"); (ops_ptc_bash_authority, "sandboxPolicy,subprocess") ]

  (* 部件: consumer-ptc:tools,systemPrompt#0 -- ptc 模式的 Bash 提示段与任务等待的提示 (job-wait-guidance.js) *)
  let ops_ptc_guidance =
    ops_part ~name:"edsl-ops-ptc-guidance" ~owner:"consumer-ptc" ~k:0 ~listens:true ~ports:[ ("tools", tools_view); ("systemPrompt", systemPrompt_view) ] ~opt:[]
      ~events:["tools/post-execute"] ~sections:["dsh-ops:tool-bash:ptc"] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-ptc:sandboxPolicy,tools#1 -- ptc 模式的第二个工作区准备 *)
  let ops_ptc_workspace_2 =
    ops_part ~name:"edsl-ops-ptc-workspace-2" ~owner:"consumer-ptc" ~k:1 ~listens:true ~ports:[ ("sandboxPolicy", sandboxPolicy); ("tools", tools_view) ] ~opt:[]
      ~events:["tools/execute"] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-ops-ptc:sandboxPolicy,tools#0 -- ops-ptc 模式执行 shell 类工具前准备工作区的 ACL (workspace-preparation.js) *)
  let ops_ops_ptc_workspace =
    ops_part ~name:"edsl-ops-ops-ptc-workspace" ~owner:"consumer-ops-ptc" ~k:0 ~listens:true ~ports:[ ("sandboxPolicy", sandboxPolicy); ("tools", tools_view) ] ~opt:[]
      ~events:["tools/execute"] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-ops-ptc:tools#0 / sandbox#0 -- 沙箱在场时重新协调 *)
  let ops_ops_ptc_bash_sandbox =
    ops_part ~name:"edsl-ops-ops-ptc-bash-sandbox" ~owner:"" ~k:0 ~listens:false ~ports:[ ("sandbox", sandbox) ] ~opt:[]
      ~events:[] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-ops-ptc:tools#0 / jobs#0 -- 任务服务在场时记下它 *)
  let ops_ops_ptc_bash_jobs =
    ops_part ~name:"edsl-ops-ops-ptc-bash-jobs" ~owner:"" ~k:0 ~listens:false ~ports:[ ("jobs", jobs) ] ~opt:[]
      ~events:[] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-ops-ptc:tools#0 / sandboxPolicy,subprocess#0 -- 权限与执行器在场时才发布 Bash *)
  let ops_ops_ptc_bash_authority =
    ops_part ~name:"edsl-ops-ops-ptc-bash-authority" ~owner:"" ~k:0 ~listens:false ~ports:[ ("sandboxPolicy", sandboxPolicy); ("subprocess", subprocess) ] ~opt:[]
      ~events:[] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-ops-ptc:tools#0 -- ops-ptc 模式的会话 Bash (session-shells.js 的 mountSessionBash) *)
  let ops_ops_ptc_bash =
    ops_part ~name:"edsl-ops-ops-ptc-bash" ~owner:"consumer-ops-ptc" ~k:0 ~listens:true ~ports:[ ("tools", tools_view) ] ~opt:[ ("agents", agents); ("sandboxPolicy", sandboxPolicy); ("sandbox", sandbox); ("subprocess", subprocess) ]
      ~events:["agent/created"; "agent/disposed"; "session/event"] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[ (ops_ops_ptc_bash_sandbox, "sandbox"); (ops_ops_ptc_bash_jobs, "jobs"); (ops_ops_ptc_bash_authority, "sandboxPolicy,subprocess") ]

  (* 部件: consumer-ops-ptc:tools,systemPrompt#0 -- ops-ptc 模式的 Bash 提示段与任务等待的提示 (job-wait-guidance.js) *)
  let ops_ops_ptc_guidance =
    ops_part ~name:"edsl-ops-ops-ptc-guidance" ~owner:"consumer-ops-ptc" ~k:0 ~listens:true ~ports:[ ("tools", tools_view); ("systemPrompt", systemPrompt_view) ] ~opt:[]
      ~events:["tools/post-execute"] ~sections:["dsh-ops:tool-bash:ops-ptc"] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-ops-ptc:sandboxPolicy,tools#1 -- ops-ptc 模式的第二个工作区准备 *)
  let ops_ops_ptc_workspace_2 =
    ops_part ~name:"edsl-ops-ops-ptc-workspace-2" ~owner:"consumer-ops-ptc" ~k:1 ~listens:true ~ports:[ ("sandboxPolicy", sandboxPolicy); ("tools", tools_view) ] ~opt:[]
      ~events:["tools/execute"] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-cordis:sandboxPolicy,tools#0 -- cordis 模式执行 shell 类工具前准备工作区的 ACL (workspace-preparation.js) *)
  let ops_cordis_workspace =
    ops_part ~name:"edsl-ops-cordis-workspace" ~owner:"consumer-cordis" ~k:0 ~listens:true ~ports:[ ("sandboxPolicy", sandboxPolicy); ("tools", tools_view) ] ~opt:[]
      ~events:["tools/execute"] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-cordis:tools#0 / sandbox#0 -- 沙箱在场时重新协调 *)
  let ops_cordis_bash_sandbox =
    ops_part ~name:"edsl-ops-cordis-bash-sandbox" ~owner:"" ~k:0 ~listens:false ~ports:[ ("sandbox", sandbox) ] ~opt:[]
      ~events:[] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-cordis:tools#0 / jobs#0 -- 任务服务在场时记下它 *)
  let ops_cordis_bash_jobs =
    ops_part ~name:"edsl-ops-cordis-bash-jobs" ~owner:"" ~k:0 ~listens:false ~ports:[ ("jobs", jobs) ] ~opt:[]
      ~events:[] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-cordis:tools#0 / sandboxPolicy,subprocess#0 -- 权限与执行器在场时才发布 Bash *)
  let ops_cordis_bash_authority =
    ops_part ~name:"edsl-ops-cordis-bash-authority" ~owner:"" ~k:0 ~listens:false ~ports:[ ("sandboxPolicy", sandboxPolicy); ("subprocess", subprocess) ] ~opt:[]
      ~events:[] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 部件: consumer-cordis:tools#0 -- cordis 模式的会话 Bash (session-shells.js 的 mountSessionBash) *)
  let ops_cordis_bash =
    ops_part ~name:"edsl-ops-cordis-bash" ~owner:"consumer-cordis" ~k:0 ~listens:true ~ports:[ ("tools", tools_view) ] ~opt:[ ("agents", agents); ("sandboxPolicy", sandboxPolicy); ("sandbox", sandbox); ("subprocess", subprocess) ]
      ~events:["agent/created"; "agent/disposed"; "session/event"] ~sections:[] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[ (ops_cordis_bash_sandbox, "sandbox"); (ops_cordis_bash_jobs, "jobs"); (ops_cordis_bash_authority, "sandboxPolicy,subprocess") ]

  (* 部件: consumer-cordis:tools,systemPrompt#0 -- cordis 模式的 Bash 提示段与任务等待的提示 (job-wait-guidance.js) *)
  let ops_cordis_guidance =
    ops_part ~name:"edsl-ops-cordis-guidance" ~owner:"consumer-cordis" ~k:0 ~listens:true ~ports:[ ("tools", tools_view); ("systemPrompt", systemPrompt_view) ] ~opt:[]
      ~events:["tools/post-execute"] ~sections:["dsh-ops:tool-bash:cordis"] ~provides:[] ~typert:[] ~preset:false ~dispatch:0
      ~nested:[]

  (* 按开关拆开的键 (edsl/PROTOTYPE.md 10.53, 同 ../racket/dsh.rkt): 每个模式一个包装, 经外部读取 pluginConfig 读自己那一节与
     global、discovery、other, 获取这个模式的 consumer, 再按开关 spawn 部件. 字段缺席读作开, 条件写成"不是 false" *)
  let when_on v f s = if_ (not_ (eq (field v f) (bool false))) s done_
  let if_on v f s t = if_ (eq (field v f) (bool false)) t s
  let when_dynamic c g d s = when_on c "dynamicTools" (when_on g "dynamicTools" (when_on d "enabled" s))
  let if_shell c g s t = if_on c "enabled" (if_on c "bash" (if_on g "bash" s t) t) t
  let when_hide_pwsh c g o s = when_on c "hidePwsh" (when_on g "hidePwsh" (if_ (not_ (eq (field o "pwsh7Link") (bool true))) s done_))
  let when_hide_official c g s = when_on c "enabled" (when_on c "hideOfficialTools" (when_on g "hideOfficialTools" s))
  let shell_parts ws bash guid rest = spawn ws (spawn bash (spawn guid rest))
  let native_parts c g d native disc disc0 =
    if_on c "enabled"
      (if_on c "residentTools" (spawn native (when_dynamic c g d (spawn disc done_))) (when_dynamic c g d (spawn disc0 done_)))
      (when_dynamic c g d (spawn disc0 done_))
  let cfg_default name = record [ ("kind", str "pluginConfig"); ("name", str name); ("default", record []) ]
  let ops_mode mode body =
    plugin ~name:("edsl-ops-" ^ mode ^ "-mode") ~inject:[] ~ports:[] ~local:[ opsctx ] ~optional:[] ~optional_ports:[]
      ~provide:[ opsmode ]
      (read opsctx (fun r ->
           ext (cfg_default mode) (fun c ->
           ext (cfg_default "global") (fun g ->
           ext (cfg_default "discovery") (fun d ->
           ext (cfg_default "other") (fun o ->
           resource "dsh/ops/consumer.cjs" [ field r "engine"; str mode; c; g; d; o ] (fun h ->
           provide opsmode (record [ ("consumer", h) ]) (body c g d o))))))))
  let win = Sym.on_platform [ "win32" ]
  (* standard 与 cordis: 常驻工具、工具发现、替换官方工具 *)
  let ops_mode_files mode native disc disc0 replace replace1 ws bash guid =
    ops_mode mode (fun c g d o ->
        if not win then seq (native_parts c g d native disc disc0) (when_hide_official c g (spawn replace done_))
        else
          if_shell c g
            (shell_parts ws bash guid
               (seq (native_parts c g d native disc disc0)
                  (if_on c "hideOfficialTools"
                     (if_on g "hideOfficialTools" (spawn replace1 done_) (when_hide_pwsh c g o (spawn replace1 done_)))
                     (when_hide_pwsh c g o (spawn replace1 done_)))))
            (seq (native_parts c g d native disc disc0) (when_hide_official c g (spawn replace done_))))
  (* 这几个部件只在 Windows 上有; Linux 上的包装不提它们 *)
  let w f = if win then f () else ops_minimal
  let ops_minimal_mode =
    ops_mode "minimal" (fun c g d o ->
        if not win then when_dynamic c g d (spawn ops_minimal done_)
        else
          if_shell c g
            (shell_parts ops_minimal_workspace ops_minimal_bash ops_minimal_guidance
               (seq (when_dynamic c g d (spawn ops_minimal done_)) (when_hide_pwsh c g o (spawn ops_minimal_replace done_))))
            (when_dynamic c g d (spawn ops_minimal done_)))
  let ops_standard_mode =
    ops_mode_files "standard" ops_standard ops_standard_discovery ops_standard_discovery_0 ops_standard_replace
      (w (fun () -> ops_standard_replace_1)) (w (fun () -> ops_standard_workspace)) (w (fun () -> ops_standard_bash)) (w (fun () -> ops_standard_guidance))
  (* ptc 与 ops-ptc: 模式开着才有 PTC 部件 *)
  let ops_mode_ptc mode part ws2 ws2_0 replace ws bash guid =
    ops_mode mode (fun c g _ o ->
        if not win then when_on c "enabled" (spawn part done_)
        else
          if_shell c g
            (shell_parts ws bash guid (spawn ws2 (spawn part (when_hide_pwsh c g o (spawn replace done_)))))
            (when_on c "enabled" (spawn ws2_0 (spawn part done_))))
  let ops_ptc_mode =
    ops_mode_ptc "ptc" ops_ptc (w (fun () -> ops_ptc_workspace_2)) (w (fun () -> ops_ptc_workspace_2_0)) (w (fun () -> ops_ptc_replace))
      (w (fun () -> ops_ptc_workspace)) (w (fun () -> ops_ptc_bash)) (w (fun () -> ops_ptc_guidance))
  let ops_ops_ptc_mode =
    ops_mode_ptc "ops-ptc" ops_ops_ptc (w (fun () -> ops_ops_ptc_workspace_2)) (w (fun () -> ops_ops_ptc_workspace_2_0)) (w (fun () -> ops_ops_ptc_replace))
      (w (fun () -> ops_ops_ptc_workspace)) (w (fun () -> ops_ops_ptc_bash)) (w (fun () -> ops_ops_ptc_guidance))
  let ops_cordis_mode =
    ops_mode_files "cordis" ops_cordis ops_cordis_discovery ops_cordis_discovery_0 ops_cordis_replace
      (w (fun () -> ops_cordis_replace_1)) (w (fun () -> ops_cordis_workspace)) (w (fun () -> ops_cordis_bash)) (w (fun () -> ops_cordis_guidance))

  (* 外层: 原插件的 apply (root 资源; tools 只用来取真实的 Cordis 根; consumer 由模式包装获取), 元层 internal/dispatch
     换成公开的 tools/change. 每个 agent 一个成员, 按预设获取 cover *)
  let ops_plugin =
    plugin ~name:"edsl-ops" ~inject:[] ~ports:[ Port.decl tools; Port.decl events_port ] ~optional:[]
      ~optional_ports:[ Port.decl agentPresets; Port.decl sessionProjections ] ~provide:[ opsctx ]
      (read_port tools_view (fun t ->
           read_port_opt agentPresets_view (fun a ->
           read_port_opt sessionProjections_view (fun j ->
          resource "dsh/ops/root.cjs"
            [ record [ ("tools", t); ("agentPresets", a); ("sessionProjections", j) ];
              record
                [ ("children", list (List.map str ["runtime-settings"; "consumer-minimal"; "consumer-standard"; "consumer-ptc"; "consumer-ops-ptc"; "consumer-cordis"]));
                  ("injects", list (List.map str [ "root:agentPresets"; "runtime-settings:typert,subprocess" ])) ] ]
            (fun e ->
              provide opsctx (record [ ("engine", e) ])
                (put_port events_port (D.prepended ~event:(str "tools/change") ~handler:(js op [ str "toolChange"; e ]))
                   (spawn ops_preset (spawn ops_settings (spawn ops_minimal_mode (spawn ops_standard_mode (spawn ops_ptc_mode (spawn ops_ops_ptc_mode (spawn ops_cordis_mode (each_scoped agent (fun g here -> entry here (fun v ->
                     seq (if_ (eq (field v "preset") (str "minimal")) (resource "dsh/ops/cover.cjs" [ e; str "minimal"; g ] (fun _ -> done_)) done_) (
                     seq (if_ (eq (field v "preset") (str "standard")) (resource "dsh/ops/cover.cjs" [ e; str "standard"; g ] (fun _ -> done_)) done_) (
                     seq (if_ (eq (field v "preset") (str "ptc")) (resource "dsh/ops/cover.cjs" [ e; str "ptc"; g ] (fun _ -> done_)) done_) (
                     seq (if_ (eq (field v "preset") (str "ops-ptc")) (resource "dsh/ops/cover.cjs" [ e; str "ops-ptc"; g ] (fun _ -> done_)) done_) (
                     seq (if_ (eq (field v "preset") (str "cordis")) (resource "dsh/ops/cover.cjs" [ e; str "cordis"; g ] (fun _ -> done_)) done_) (
                     if_ (not_ (present a)) (if_ (not_ (present (field v "preset"))) (resource "dsh/ops/cover.cjs" [ e; str "standard"; g ] (fun _ -> done_)) done_) done_))))))) done_))))))))))))))

  let ops_plugins =
    [ ops_preset; ops_settings; ops_minimal; ops_standard; ops_standard_discovery; ops_standard_discovery_0; ops_standard_replace; ops_ptc; ops_ops_ptc; ops_cordis; ops_cordis_discovery; ops_cordis_discovery_0; ops_cordis_replace ]
    @ (if win then [ ops_standard_replace_1; ops_cordis_replace_1; ops_minimal_replace; ops_ptc_replace; ops_ops_ptc_replace; ops_minimal_workspace; ops_minimal_bash; ops_minimal_bash_sandbox; ops_minimal_bash_jobs; ops_minimal_bash_authority; ops_minimal_guidance; ops_standard_workspace; ops_standard_bash; ops_standard_bash_sandbox; ops_standard_bash_jobs; ops_standard_bash_authority; ops_standard_guidance; ops_ptc_workspace; ops_ptc_bash; ops_ptc_bash_sandbox; ops_ptc_bash_jobs; ops_ptc_bash_authority; ops_ptc_guidance; ops_ptc_workspace_2; ops_ptc_workspace_2_0; ops_ops_ptc_workspace; ops_ops_ptc_bash; ops_ops_ptc_bash_sandbox; ops_ops_ptc_bash_jobs; ops_ops_ptc_bash_authority; ops_ops_ptc_guidance; ops_ops_ptc_workspace_2; ops_ops_ptc_workspace_2_0; ops_cordis_workspace; ops_cordis_bash; ops_cordis_bash_sandbox; ops_cordis_bash_jobs; ops_cordis_bash_authority; ops_cordis_guidance ] else [])
    @ [ ops_minimal_mode; ops_standard_mode; ops_ptc_mode; ops_ops_ptc_mode; ops_cordis_mode; ops_plugin ]

  (* dsh-token-diet 0.1.0 宿主半侧的改写 (同 ../racket/dsh.rkt). 载体子 fiber: connection 在就用它的 RPC 通道,
     否则退到 webServer 的 prefix 路由; connection 是可选依赖, 出现或消失时只有载体重载 *)
  let dp = "dsh/diet/payload.cjs"

  let diet_carrier =
    plugin ~name:"edsl-token-diet-carrier" ~inject:[] ~ports:[ Port.decl webServer ] ~local:[ diet ] ~optional:[]
      ~optional_ports:[ Port.decl connection ] ~provide:[]
      (read diet (fun r ->
           read_port webServer_view (fun w ->
               read_port_opt connection_view (fun c ->
                   if_ (present c)
                     (resource "dsh/diet/carrier.cjs" [ field r "engine"; record [ ("webServer", w); ("connection", c) ]; str "rpc" ]
                        (fun h ->
                          put_port_opt connection (D.rpc_channel ~channel:(str "/token-diet") ~handler:(js dp [ str "rpc"; h ])) done_))
                     (resource "dsh/diet/carrier.cjs" [ field r "engine"; record [ ("webServer", w); ("connection", c) ]; str "route" ]
                        (fun h ->
                          put_port webServer
                            (D.route ~kind:(str "prefix") ~path:(str "/token-diet") ~handler:(js dp [ str "route"; h ]) ())
                            done_)))))
        : ([ `Diet | `WebServer ], [ `Connection ], _) prog)

  (* 外层: 原插件的 apply (四个服务与预算守卫共享状态, 只跑一次), 句柄经私有键 diet 交给载体; 三个监听器 *)
  let token_diet =
    plugin ~name:"edsl-token-diet" ~inject:[] ~ports:[ Port.decl events ] ~optional:[]
      ~optional_ports:[ Port.decl sessionPersistence; Port.decl agents ] ~provide:[ diet ]
      (read_port_opt sessionPersistence (fun p ->
           read_port_opt agents (fun a ->
               resource "dsh/diet/root.cjs"
                 [ record [ ("sessionPersistence", p); ("agents", a) ];
                   record [ ("events", list [ str "session/event"; str "session/created"; str "agent/pre-step" ]);
                            ("injects", list [ str "connection" ]) ] ]
                 (fun e ->
                   provide diet (record [ ("engine", e) ])
                     (List.fold_right
                        (fun ev k -> put_port events (D.listener ~event:(str ev) ~handler:(js dp [ str "listener"; e; str ev ])) k)
                        [ "session/event"; "session/created"; "agent/pre-step" ]
                        (spawn diet_carrier done_)))))
        : ([ `Events ], [ `SessionPersistence | `Agents ], [ `Diet ]) prog)

  (* deep-view 0.1.2 宿主半侧的改写 (edsl/PROTOTYPE.md 10.39): install 在外层跑一次, 句柄经私有键 deepview 交给
     工具与路由两个子 fiber; 工具定义逐字段取自原插件 (同 dsh.rkt) *)
  let vp = "dsh/view/payload.cjs"

  let view_tool =
    plugin ~name:"edsl-deep-view-tool" ~inject:[] ~ports:[ Port.decl tools ] ~local:[ deepview ] ~optional:[]
      ~optional_ports:[ Port.decl agents ] ~provide:[]
      (read deepview (fun r ->
           read_port_opt agents (fun a ->
               resource "dsh/view/part.cjs" [ field r "engine"; record [ ("agents", a) ] ]
                 (fun h ->
                   put_port tools
                     (D.tool ~name:(str "show_view")
                        ~description:(str "Draw a view in the chat as part of your reply: a chart, key numbers, a table, a small calculator the user can try values in, or a choice, confirmation or short form. It appears under your reply for this turn. Use a view when it answers better than text: a chart to compare values or show a trend, inputs with formulas to let the user try numbers (worked out in the page, no new turn), options to let the user pick. Plain rows and columns read fine as a Markdown table, and one number needs no view. Give the answer first, then the view. Never invent data; mark sample numbers and assumptions as such. Do not repeat the same data as text, chart and table. Add only the controls the user needs. A view with options, confirm, form or submit ends your turn, and the answer arrives as the user's next message. Never collect a key, token or password. Keep the view under 8 KB.")
                        ~parameters:(record
                          [ ("type", str "object");
                            ("properties", record
                              [ ("title", record
                                  [ ("type", str "string");
                                    ("description", str "Optional short heading shown above the view") ]);
                                ("view", record
                                  [ ("type", str "object");
                                    ("description", str "One component { type, ...props }. Layout: stack (children, top to bottom) and row (children, side by side, wraps when narrow), 1 to 16 children; the outermost may define let: { name: \"formula\" }. Display: text ({ text: Markdown, tone?: \"muted\" }), metric ({ label, value, tone?: good|warn|bad, caption? }), table ({ columns: [{ key, label }], rows: [[cells]] }), chart ({ kind?: bar|hbar|line|area|donut, categories: [labels], series: [{ name?, values: [numbers] }], unit?, caption? }; donut takes one series), progress ({ label?, percent 0-100, or value with max, valueLabel?, tone? }), callout ({ text, tone?: info|good|warn|bad }), sources ({ items: [{ label, url }] }), html ({ html, summary, height? }: only for what nothing else can draw; it runs sandboxed with no network, cannot submit, and should use the CSS variables --view-ink, --view-ink-2, --view-line, --view-card, --view-accent, --view-green, --view-star, --view-danger). Inputs, which keep their value in the page: slider ({ id, label, min, max, step?, value, unit? }), number ({ id, label, value, min?, max?, step?, unit? }), choice ({ id, label, options: [{ label, value }], value? }), toggle ({ id, label, value? }); an input id is a plain name such as price. A metric value, caption or tone, a text, a progress field, a callout, a table cell or a chart value may be a formula { \"=\": \"expression\" } over input ids and let names: numbers, 'text', + - * / %, < <= > >= == !=, && || !, a ? b : c, and min max abs floor ceil sqrt pow round clamp fixed(x, digits) format(x, digits) percent(x, digits). Answers, which end your turn: options ({ id, options: [{ label, description? }], multi? }), confirm ({ id, confirmLabel?, cancelLabel? }), form ({ id, fields: [{ id, label, placeholder?, value?, multiline?, readOnly? }], submitLabel?, cancelLabel? }), submit ({ id, label }: sends the inputs' values to you).");
                                    ("additionalProperties", bool true) ]);
                                ("await_reply", record
                                  [ ("type", str "boolean");
                                    ("description", str "Wait for the user to submit the view. A view with options, confirm, form or submit always waits; a view without them cannot.") ]) ]);
                            ("required", list [ str "view" ]) ])
                        ~output:(record [ ("schema", record [ ("type", str "string") ]);
                                          ("render", js vp [ str "tool"; h; str "show_view"; str "render" ]);
                                          ("presentationMeta", js vp [ str "tool"; h; str "show_view"; str "presentationMeta" ]) ])
                        ~execute:(js vp [ str "tool"; h; str "show_view"; str "execute" ]) ())
                     done_)))
        : ([ `Deepview | `Tools ], [ `Agents ], _) prog)

  let view_api =
    plugin ~name:"edsl-deep-view-api" ~inject:[] ~ports:[ Port.decl connection; Port.decl sessionController; Port.decl sessions ]
      ~local:[ deepview ] ~optional:[] ~optional_ports:[] ~provide:[]
      (read deepview (fun r ->
           read_port sessionController (fun sc ->
               read_port sessions (fun ss ->
                   resource "dsh/view/part.cjs" [ field r "engine"; record [ ("sessionController", sc); ("sessions", ss) ] ]
                     (fun h ->
                       put_port connection
                         (D.fetch_route ~path:(str "/api/deep-view") ~methods:(list [ str "POST" ]) ~request_body:(str "buffered")
                            ~fetch:(js vp [ str "fetch"; h; str "/api/deep-view" ]) ())
                         done_))))
        : ([ `Deepview | `Connection | `SessionController | `Sessions ], _, _) prog)

  let deep_view =
    plugin ~name:"edsl-deep-view" ~inject:[] ~ports:[ Port.decl events ] ~optional:[] ~optional_ports:[] ~provide:[ deepview ]
      (resource "dsh/view/root.cjs"
         [ record [ ("tools", list [ str "show_view" ]); ("events", list [ str "session/event" ]);
                    ("fetch", list [ str "/api/deep-view" ]) ] ]
         (fun e ->
           provide deepview (record [ ("engine", e) ])
             (put_port events (D.listener ~event:(str "session/event") ~handler:(js vp [ str "listener"; e; str "session/event" ]))
                (spawn view_tool (spawn view_api done_))))
        : ([ `Events ], _, [ `Deepview ]) prog)

  (* dsh-agent-compare 3.3.0 宿主半侧的改写 (edsl/PROTOTYPE.md 10.40): apply 在外层跑一次, 句柄经私有键 compare 交给
     live (调用期读的六个可选服务)、两个工具、/ab 与 /agent-compare/api 五个子 fiber; 定义逐字段取自原插件 (同 dsh.rkt) *)
  let cp = "dsh/compare/payload.cjs"

  let compare_live =
    plugin ~name:"edsl-agent-compare-live" ~inject:[] ~ports:[] ~local:[ compare_k ] ~optional:[]
      ~optional_ports:[ Port.decl sandbox; Port.decl commands_view; Port.decl sessionController; Port.decl profileContext; Port.decl workingDirectory; Port.decl llm ] ~provide:[]
      (read compare_k (fun r ->
           read_port_opt sandbox (fun sa0 ->
               read_port_opt commands_view (fun co1 ->
                   read_port_opt sessionController (fun se2 ->
                       read_port_opt profileContext (fun pr3 ->
                           read_port_opt workingDirectory (fun wo4 ->
                               read_port_opt llm (fun ll5 ->
                                   resource "dsh/compare/part.cjs" [ field r "engine"; record [ ("sandbox", sa0); ("commands", co1); ("sessionController", se2); ("profileContext", pr3); ("workingDirectory", wo4); ("llm", ll5) ] ] (fun _ -> done_))))))))
        : ([ `Compare ], [ `Sandbox | `Commands | `SessionController | `ProfileContext | `WorkingDirectory | `Llm ], _) prog)

  let compare_start =
    plugin ~name:"edsl-agent-compare-start" ~inject:[] ~ports:[ Port.decl tools ] ~local:[ compare_k ] ~optional:[] ~optional_ports:[]
      ~provide:[]
      (read compare_k (fun r ->
           put_port tools
             (D.tool ~name:(str "agent_compare_start")
                ~description:(str "Build two to four independent versions of one task (a UI, a page, files or an answer) in isolated copies, run and serve each, and run the same bound checks on each. Use it when the user asks to compare versions or styles, or wants to try several approaches before choosing; do not use it for bug fixes or refactors with a single right answer. Returns immediately after admission with a runId; generation, verification and previews continue in the conversation A|B card while the main conversation remains available. The saved number of versions, styles, blind or open comparison, models and time budget are reused unless explicitly overridden. The user then tries every version, picks one, and reviews adoption. Use agent_compare_status for progress; do not start another comparison to poll. In a blind comparison, never claim which style or model produced which version before the user has chosen.")
                ~parameters:(record
                  [ ("type", str "object");
                    ("properties", record
                      [ ("task", record
                          [ ("type", str "string");
                            ("description", str "The complete task, as the user stated it, plus every requirement and constraint. Every version receives exactly this text.") ]);
                        ("time_limit_minutes", record
                          [ ("type", str "number");
                            ("description", str "Optional per-version generation budget, 5 to 120 minutes; defaults to the saved conversation setting.") ]);
                        ("mode", record
                          [ ("type", str "string");
                            ("description", str "Optional override; defaults to the saved comparison mode. Same-model gives each version a saved style; cross-model uses the saved model for each version.");
                            ("enum", list [ str "same-model"; str "cross-model" ]) ]);
                        ("versions", record
                          [ ("type", str "number");
                            ("description", str "Optional number of versions, 2 to 4; defaults to the saved setting. More versions use more model usage.") ]) ]);
                    ("required", list [ str "task" ]) ])
                ~output:(record [ ("schema", record []);
                                  ("render", js cp [ str "tool"; field r "engine"; str "agent_compare_start"; str "render" ]) ])
                ~execute:(js cp [ str "tool"; field r "engine"; str "agent_compare_start"; str "execute" ]) ())
             done_)
        : ([ `Compare | `Tools ], _, _) prog)

  let compare_status =
    plugin ~name:"edsl-agent-compare-status" ~inject:[] ~ports:[ Port.decl tools ] ~local:[ compare_k ] ~optional:[] ~optional_ports:[]
      ~provide:[]
      (read compare_k (fun r ->
           put_port tools
             (D.tool ~name:(str "agent_compare_status")
                ~description:(str "Report the state of an AgentCompare run (or the latest one for this main conversation): candidate stages, checks, adoption eligibility, the user's choice and adoption result. Reconcile interruption and owned previews when a previous host has exited. In a blind comparison, style and model names appear only after the user chose; an open comparison shows them throughout.")
                ~parameters:(record
                  [ ("type", str "object");
                    ("properties", record
                      [ ("run_id", record
                          [ ("type", str "string");
                            ("description", str "Run id; omit for the latest run of this conversation.") ]) ]) ])
                ~output:(record [ ("schema", record []);
                                  ("render", js cp [ str "tool"; field r "engine"; str "agent_compare_status"; str "render" ]) ])
                ~execute:(js cp [ str "tool"; field r "engine"; str "agent_compare_status"; str "execute" ]) ())
             done_)
        : ([ `Compare | `Tools ], _, _) prog)

  let compare_ab =
    plugin ~name:"edsl-agent-compare-ab" ~inject:[] ~ports:[ Port.decl commands ] ~local:[ compare_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read compare_k (fun r ->
           resource "dsh/compare/sub.cjs"
             [ field r "engine"; str "commands"; record [ ("commands", list [ str "ab" ]); ("routes", list []) ]; record [] ]
             (fun h ->
               put_port commands
                 (D.command ~name:(str "ab") ~description:(str "A|B 对比：同一需求做 2–4 版，真跑、验收，盲选或公开对比，再采用到项目")
                    ~input:(record [ ("hint", str "写下需求；模型、时长和示例在输入框上方选择") ])
                    ~handler:(js cp [ str "command"; h; str "ab" ]) ())
                 done_))
        : ([ `Compare | `Commands ], _, _) prog)

  let compare_api =
    plugin ~name:"edsl-agent-compare-api" ~inject:[] ~ports:[ Port.decl webServer; Port.decl connection ] ~local:[ compare_k ]
      ~optional:[] ~optional_ports:[] ~provide:[]
      (read compare_k (fun r ->
           read_port connection_view (fun c ->
               resource "dsh/compare/sub.cjs"
                 [ field r "engine"; str "webServer+connection";
                   record [ ("commands", list []); ("routes", list [ str "/agent-compare/api" ]) ];
                   record [ ("connection", c) ] ]
                 (fun h ->
                   put_port webServer
                     (D.route ~kind:(str "prefix") ~path:(str "/agent-compare/api")
                        ~handler:(js cp [ str "route"; h; str "/agent-compare/api" ]) ())
                     done_)))
        : ([ `Compare | `WebServer | `Connection ], _, _) prog)

  let agent_compare =
    plugin ~name:"edsl-agent-compare" ~inject:[] ~ports:[ Port.decl agents; Port.decl events ] ~optional:[]
      ~optional_ports:[ Port.decl subagents ] ~provide:[ compare_k ]
      (read_port agents (fun a ->
           read_port_opt subagents (fun s ->
               resource "dsh/compare/root.cjs"
                 [ record [ ("tools", list [ str "agent_compare_start"; str "agent_compare_status" ]);
                            ("events", list [ str "system-prompt/assemble"; str "agent/pre-step" ]);
                            ("injects", list [ str "commands"; str "webServer+connection" ]) ];
                   record [ ("agents", a); ("subagents", s) ] ]
                 (fun e ->
                   provide compare_k (record [ ("engine", e) ])
                     (put_port events
                        (D.listener ~event:(str "system-prompt/assemble") ~handler:(js cp [ str "listener"; e; str "system-prompt/assemble" ]))
                        (put_port events
                           (D.listener ~event:(str "agent/pre-step") ~handler:(js cp [ str "listener"; e; str "agent/pre-step" ]))
                           (spawn compare_live (spawn compare_start (spawn compare_status (spawn compare_ab (spawn compare_api done_))))))))))
        : ([ `Agents | `Events ], [ `Subagents ], [ `Compare ]) prog)

  (* dsh-plugin-wallpaper-engine 1.4.3 主行的改写 (edsl/PROTOTYPE.md 10.41): apply 在外层跑一次, 不依赖 webServer,
     服务 wallpaperEngineHost 经 hostServices 提供; 五族路由各一个子 fiber (同 dsh.rkt) *)
  let wp = "dsh/wallpaper/payload.cjs"

  let we_route r (kind, p) k =
    put_port webServer (D.route ~kind:(str kind) ~path:(str p) ~handler:(js wp [ str "route"; field r "engine"; str p ]) ()) k

  let we_family name routes =
    plugin ~name ~inject:[] ~ports:[ Port.decl webServer ] ~local:[ wallpaper_k ] ~optional:[] ~optional_ports:[] ~provide:[]
      (read wallpaper_k (fun r -> List.fold_right (we_route r) routes done_)
        : ([ `Wallpaper | `WebServer ], _, _) prog)

  let we_diag =
    we_family "edsl-wallpaper-engine-diag"
      [ ("exact", "/wallpaper-engine/client-diag"); ("exact", "/diag"); ("exact", "/wallpaper-engine/diag");
        ("exact", "/wallpaper-engine/diag-log") ]

  let we_presets = we_family "edsl-wallpaper-engine-presets" [ ("prefix", "/wallpaper-engine/glass-presets") ]

  let we_settings =
    plugin ~name:"edsl-wallpaper-engine-settings" ~inject:[] ~ports:[ Port.decl webServer ] ~local:[ wallpaper_k ] ~optional:[]
      ~optional_ports:[ Port.decl loader ] ~provide:[]
      (read wallpaper_k (fun r ->
           read_port_opt loader (fun l ->
               resource "dsh/wallpaper/part.cjs" [ field r "engine"; record [ ("loader", l) ] ] (fun h ->
                   put_port webServer
                     (D.route ~kind:(str "prefix") ~path:(str "/wallpaper-engine/settings")
                        ~handler:(js wp [ str "setting"; h; str "/wallpaper-engine/settings" ]) ())
                     done_)))
        : ([ `Wallpaper | `WebServer ], [ `Loader ], _) prog)

  let we_cachedir =
    we_family "edsl-wallpaper-engine-cachedir"
      [ ("exact", "/wallpaper-engine/cache-dir"); ("prefix", "/wallpaper-engine/cache-dir/browse") ]

  let we_rope = we_family "edsl-wallpaper-engine-rope" [ ("prefix", "/wallpaper-engine/rope-art") ]

  let wallpaper_engine =
    plugin ~name:"edsl-wallpaper-engine" ~inject:[] ~ports:[ Port.decl hostServices ] ~optional:[] ~optional_ports:[]
      ~provide:[ wallpaper_k ]
      (resource "dsh/wallpaper/root.cjs"
         [ record
             [ ( "routes",
                 list
                   (List.map str
                      [ "exact /wallpaper-engine/client-diag"; "exact /diag"; "exact /wallpaper-engine/diag";
                        "exact /wallpaper-engine/diag-log"; "prefix /wallpaper-engine/glass-presets";
                        "prefix /wallpaper-engine/settings"; "exact /wallpaper-engine/cache-dir";
                        "prefix /wallpaper-engine/cache-dir/browse"; "prefix /wallpaper-engine/rope-art" ]) );
               ("services", list [ str "wallpaperEngineHost" ]) ] ]
         (fun e ->
           provide wallpaper_k (record [ ("engine", e) ])
             (put_port hostServices
                (D.host_service ~name:(str "wallpaperEngineHost") ~define:(js wp [ str "service"; e; str "wallpaperEngineHost" ]))
                (spawn we_diag (spawn we_presets (spawn we_settings (spawn we_cachedir (spawn we_rope done_)))))))
        : ([ `HostServices ], _, [ `Wallpaper ]) prog)

  (* @michengai/dsh-skills-manager 1.5.0 宿主半侧的改写 (edsl/PROTOTYPE.md 10.42): apply 在外层跑一次, 句柄经私有键 skillman
     交给 live (调用期的服务与 events 的发射器)、工具连同守卫、全局 provider、路由四个子 fiber (同 dsh.rkt) *)
  let smp = "dsh/skills/payload.cjs"

  let sm_routes_table =
    [
        ("/api/michengai/dsh-skills-manager/state", [ "GET"; "HEAD" ]);
        ("/api/michengai/dsh-skills-manager/sidebar-entry", [ "GET"; "HEAD"; "POST" ]);
        ("/api/michengai/dsh-skills-manager/workspaces", [ "GET"; "HEAD" ]);
        ("/api/michengai/dsh-skills-manager/repositories", [ "GET"; "HEAD" ]);
        ("/api/michengai/dsh-skills-manager/clawhub/list", [ "GET" ]);
        ("/api/michengai/dsh-skills-manager/clawhub/search", [ "GET" ]);
        ("/api/michengai/dsh-skills-manager/skills-sh/search", [ "GET" ]);
        ("/api/michengai/dsh-skills-manager/browse", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/repositories/refresh", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/catalog/detail", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/catalog/install", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/repositories/add", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/repositories/remove", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/repositories/detail", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/repositories/install", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/repositories/installMany", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/repositories/uninstall", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/repositories/uninstallMany", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/repositories/preview", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/repositories/previewMany", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/repositories/update", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/repositories/updateMany", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/repositories/rollback", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/workspace-skills", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/enable", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/disable", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/source-enable", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/source-disable", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/root-path", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/custom-source-add", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/custom-source-update", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/custom-source-remove", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/custom-source-scan", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/category-create", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/category-rename", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/category-delete", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/category-assign", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/category-move", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/category-enable", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/category-disable", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/skill-note", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/delete", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/trash-restore", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/trash-delete", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/detail", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/create", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/import", [ "POST" ]);
        ("/api/michengai/dsh-skills-manager/upload", [ "POST" ]) ]

  let sm_live =
    plugin ~name:"edsl-skills-manager-live" ~inject:[] ~ports:[ Port.decl sessions; Port.decl events_view ] ~local:[ skillman_k ]
      ~optional:[] ~optional_ports:[ Port.decl workspaceRegistry; Port.decl agentPresets_view; Port.decl sandboxPolicy; Port.decl sessionProjections_view ] ~provide:[]
      (read skillman_k (fun r ->
           read_port sessions (fun ss ->
               read_port events_view (fun ev ->
                 read_port_opt workspaceRegistry (fun o0 ->
                     read_port_opt agentPresets_view (fun o1 ->
                         read_port_opt sandboxPolicy (fun o2 ->
                             read_port_opt sessionProjections_view (fun o3 ->
                                 resource "dsh/skills/part.cjs" [ field r "engine"; record [ ("sessions", ss); ("workspaceRegistry", o0); ("agentPresets", o1); ("sandboxPolicy", o2); ("sessionProjections", o3); ("events", ev) ] ] (fun _ -> done_))))))))
        : ([ `Skillman | `Sessions | `Events ], [ `WorkspaceRegistry | `AgentPresets | `SandboxPolicy | `SessionProjections ], _) prog)

  let sm_tool =
    plugin ~name:"edsl-skills-manager-tool" ~inject:[] ~ports:[ Port.decl tools; Port.decl events ] ~local:[ skillman_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read skillman_k (fun r ->
           put_port tools
             (D.tool ~name:(str "create_skill")
                ~description:(str "Create a new local DSH skill in DSH_HOME/skills. Use only when the user explicitly asks to create or save a reusable skill.")
                ~parameters:(record
                  [ ("type", str "object");
                    ("properties", record
                      [ ("name", record
                          [ ("type", str "string");
                            ("description", str "Skill name; it will be normalized to kebab-case.") ]);
                        ("description", record
                          [ ("type", str "string");
                            ("description", str "A concise routing description for when to use the skill.") ]);
                        ("body", record
                          [ ("type", str "string");
                            ("description", str "Markdown instructions that form the skill body.") ]) ]);
                    ("required", list [ str "name"; str "description"; str "body" ]);
                    ("additionalProperties", bool false) ])
                ~output:(record [ ("schema", record [ ("type", str "object") ]);
                                  ("render", js smp [ str "tool"; field r "engine"; str "create_skill"; str "render" ]) ])
                ~execute:(js smp [ str "tool"; field r "engine"; str "create_skill"; str "execute" ])
                ~present_call:(js smp [ str "tool"; field r "engine"; str "create_skill"; str "presentCall" ]) ())
             (put_port events
                (D.listener ~event:(str "tools/pre-execute") ~handler:(js smp [ str "listener"; field r "engine"; str "tools/pre-execute" ]))
                done_))
        : ([ `Skillman | `Tools | `Events ], _, _) prog)

  let sm_provider =
    plugin ~name:"edsl-skills-manager-provider" ~inject:[] ~ports:[ Port.decl skills ] ~local:[ skillman_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read skillman_k (fun r -> put_port skills (D.skill_provider (js smp [ str "provider"; field r "engine"; int 0 ])) done_)
        : ([ `Skillman | `Skills ], _, _) prog)

  let sm_routes =
    plugin ~name:"edsl-skills-manager-routes" ~inject:[] ~ports:[ Port.decl connection ] ~local:[ skillman_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read skillman_k (fun r ->
           List.fold_right
             (fun (p, ms) k ->
               put_port connection
                 (D.fetch_route ~path:(str p) ~methods:(list (List.map str ms)) ~request_body:(str "buffered")
                    ~fetch:(js smp [ str "route"; field r "engine"; str p ]) ())
                 k)
             sm_routes_table done_)
        : ([ `Skillman | `Connection ], _, _) prog)

  let skills_manager =
    plugin ~name:"edsl-skills-manager" ~inject:[] ~ports:[ Port.decl events ] ~optional:[] ~optional_ports:[ Port.decl agents ]
      ~provide:[ skillman_k ]
      (read_port_opt agents (fun a ->
           resource "dsh/skills/root.cjs"
             [ record
                 [ ("tools", list [ str "create_skill" ]);
                   ("events", list (List.map str [ "agent-preset/selected"; "agent/created"; "agent/disposed"; "tools/pre-execute" ]));
                   ("routes", list (List.map (fun (p, _) -> str p) sm_routes_table));
                   ("providers", int 1) ];
               record [ ("agents", a) ] ]
             (fun e ->
               provide skillman_k (record [ ("engine", e) ])
                 (List.fold_right
                    (fun ev k -> put_port events (D.listener ~event:(str ev) ~handler:(js smp [ str "listener"; e; str ev ])) k)
                    [ "agent-preset/selected"; "agent/created"; "agent/disposed" ]
                    (spawn sm_live (spawn sm_tool (spawn sm_provider (spawn sm_routes done_)))))))
        : ([ `Events ], [ `Agents ], [ `Skillman ]) prog)

  (* dsh-onebot-qq 0.11.0 主条目的改写 (edsl/PROTOTYPE.md 10.43): apply 在外层跑一次 (桥存下的 agent 与会话映射属于外层的
     依赖), 调用期的服务经 live 子 fiber 交给它, 句柄经私有键 onebot (同 dsh.rkt) *)
  let obp = "dsh/onebot/payload.cjs"

  let ob_live =
    plugin ~name:"edsl-onebot-qq-live" ~inject:[]
      ~ports:[ Port.decl commands_view; Port.decl agentDefaultModel; Port.decl llm ] ~local:[ onebot_k ] ~optional:[]
      ~optional_ports:[ Port.decl userQuestions; Port.decl sessionTitle ] ~provide:[]
      (read onebot_k (fun r ->
           read_port commands_view (fun c ->
               read_port agentDefaultModel (fun m ->
                   read_port llm (fun l ->
                       read_port_opt userQuestions (fun q ->
                           read_port_opt sessionTitle (fun t ->
                               resource "dsh/onebot/part.cjs"
                                 [ field r "engine";
                                   record
                                     [ ("commands", c); ("agentDefaultModel", m); ("llm", l); ("userQuestions", q);
                                       ("sessionTitle", t) ] ]
                                 (fun _ -> done_)))))))
        : ([ `Onebot | `Commands | `AgentDefaultModel | `Llm ], [ `UserQuestions | `SessionTitle ], _) prog)

  let onebot_qq =
    plugin ~name:"edsl-onebot-qq" ~inject:[]
      ~ports:
        [ Port.decl pluginConfig; Port.decl agents; Port.decl sessions; Port.decl agentPresets_view;
          Port.decl sessionPersistence; Port.decl workspaceRegistry; Port.decl events ]
      ~optional:[] ~optional_ports:[ Port.decl loader ] ~provide:[ onebot_k ]
      (read_port pluginConfig (fun cfg ->
           read_port agents (fun a ->
               read_port sessions (fun s ->
                   read_port agentPresets_view (fun p ->
                       read_port sessionPersistence (fun sp ->
                           read_port workspaceRegistry (fun w ->
                               read_port_opt loader (fun ld ->
                                   resource "dsh/onebot/root.cjs"
                                     [ record [ ("events", list [ str "session/event"; str "session/flush" ]) ];
                                       record
                                         [ ("config", cfg); ("agents", a); ("sessions", s); ("agentPresets", p);
                                           ("sessionPersistence", sp); ("workspaceRegistry", w); ("loader", ld) ] ]
                                     (fun e ->
                                       provide onebot_k (record [ ("engine", e) ])
                                         (put_port events
                                            (D.listener ~event:(str "session/event")
                                               ~handler:(js obp [ str "listener"; e; str "session/event" ]))
                                            (put_port events
                                               (D.listener ~event:(str "session/flush")
                                                  ~handler:(js obp [ str "listener"; e; str "session/flush" ]))
                                               (spawn ob_live done_)))))))))))
        : ([ `PluginConfig | `Agents | `Sessions | `AgentPresets | `SessionPersistence | `WorkspaceRegistry | `Events ],
            [ `Loader ], [ `Onebot ]) prog)

  (* 同一个主条目的另一种写法 (edsl/FREER.md 第 31 节, 同 dsh.rkt): 照原插件的 apply 写成一个 rewind 的程序, 调用期的服务是
     可选端口, 用 await_port 等; 不要私有键 onebot *)
  let onebot_qq_rw =
    plugin ~name:"edsl-onebot-qq-rw" ~inject:[]
      ~ports:
        [ Port.decl pluginConfig; Port.decl agents; Port.decl sessions; Port.decl agentPresets_view;
          Port.decl sessionPersistence; Port.decl workspaceRegistry; Port.decl events ]
      ~optional:[]
      ~optional_ports:
        [ Port.decl loader; Port.decl commands_view; Port.decl agentDefaultModel; Port.decl llm; Port.decl userQuestions;
          Port.decl sessionTitle ]
      ~provide:[] ~rewind:true
      (read_port pluginConfig (fun cfg ->
           read_port agents (fun a ->
               read_port sessions (fun s ->
                   read_port agentPresets_view (fun p ->
                       read_port sessionPersistence (fun sp ->
                           read_port workspaceRegistry (fun w ->
                               read_port_opt loader (fun ld ->
                                   resource "dsh/onebot/root.cjs"
                                     [ record [ ("events", list [ str "session/event"; str "session/flush" ]) ];
                                       record
                                         [ ("config", cfg); ("agents", a); ("sessions", s); ("agentPresets", p);
                                           ("sessionPersistence", sp); ("workspaceRegistry", w); ("loader", ld) ] ]
                                     (fun e ->
                                       put_port events
                                         (D.listener ~event:(str "session/event")
                                            ~handler:(js obp [ str "listener"; e; str "session/event" ]))
                                         (put_port events
                                            (D.listener ~event:(str "session/flush")
                                               ~handler:(js obp [ str "listener"; e; str "session/flush" ]))
                                            (await_port commands_view (fun c ->
                                                 await_port agentDefaultModel (fun m ->
                                                     await_port llm (fun l ->
                                                         read_port_opt userQuestions (fun q ->
                                                             read_port_opt sessionTitle (fun t ->
                                                                 resource "dsh/onebot/part.cjs"
                                                                   [ e;
                                                                     record
                                                                       [ ("commands", c); ("agentDefaultModel", m);
                                                                         ("llm", l); ("userQuestions", q);
                                                                         ("sessionTitle", t) ] ]
                                                                   (fun _ -> done_))))))))))))))))
        : ([ `PluginConfig | `Agents | `Sessions | `AgentPresets | `SessionPersistence | `WorkspaceRegistry | `Events ],
            [ `Loader | `Commands | `AgentDefaultModel | `Llm | `UserQuestions | `SessionTitle ], _) prog)

  (* dsh-genui 0.3.4 宿主半侧的改写 (edsl/PROTOTYPE.md 10.45、EDSL.md 20.6): 档位是外层的持久数据, 端点的 POST 经 events 发
     dsh-genui/prompt, 外层的反应 update_data; 没选过档位时照旧读条目配置的 volatile 字段. 外层没有依赖, 跑一次原插件的
     apply 取出三档文本与静态路由, 句柄经私有键 genui 交给子 fiber (同 dsh.rkt) *)
  let gp = "dsh/genui/payload.cjs"
  let cfg name = record [ ("kind", str "pluginConfig"); ("name", str name) ]

  let genui_prompt =
    plugin ~name:"edsl-genui-prompt" ~inject:[] ~ports:[ Port.decl systemPrompt ] ~local:[ genui_k ] ~optional:[]
      ~optional_ports:[] ~provide:[] ~data:Sym.Data.Inherit
      (read genui_k (fun r ->
           data (fun d ->
               ext (cfg "sectionName") (fun sec ->
                   ext (cfg "promptMode") (fun mode ->
                       ext (cfg "promptEnabled") (fun on ->
                           let section tier =
                             put_port systemPrompt (D.section ~name:sec ~define:(js gp [ str "section"; field r "engine"; str tier ])) done_
                           in
                           let pick m = seq (if_ (eq m (str "mini")) (section "mini") done_)
                               (seq (if_ (eq m (str "standard")) (section "standard") done_)
                                  (if_ (eq m (str "plus")) (section "plus") done_)) in
                           if_ (eq (field d "chosen") (bool true))
                             (pick (field d "mode"))
                             (seq (if_ (eq mode (str "mini")) (section "mini") done_)
                                (seq (if_ (eq mode (str "standard")) (section "standard") done_)
                                   (seq (if_ (eq mode (str "plus")) (section "plus") done_)
                                      (if_ (not_ (present mode)) (if_ (not_ (eq on (bool false))) (section "standard") done_) done_)))))))))
        : ([ `Genui | `SystemPrompt ], _, _) prog)

  let genui_runtime =
    plugin ~name:"edsl-genui-runtime" ~inject:[] ~ports:[ Port.decl webServer ] ~local:[ genui_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read genui_k (fun r ->
           List.fold_right
             (fun p k -> put_port webServer (D.route ~kind:(str "exact") ~path:(str p) ~handler:(js gp [ str "route"; field r "engine"; str p ]) ()) k)
             [ "/dsh-genui/runtime.js"; "/dsh-genui/runtime.js.map" ] done_)
        : ([ `Genui | `WebServer ], _, _) prog)

  let genui_api =
    plugin ~name:"edsl-genui-api" ~inject:[] ~ports:[ Port.decl webServer; Port.decl events_view ] ~optional:[]
      ~optional_ports:[] ~provide:[] ~data:Sym.Data.Inherit
      (data (fun d ->
           ext (cfg "promptMode") (fun mode ->
               ext (cfg "promptEnabled") (fun on ->
                   ext (cfg "showPromptToggle") (fun show ->
                       read_port events_view (fun ev ->
                           put_port webServer
                             (D.route ~kind:(str "exact") ~path:(str "/api/dsh-genui/prompt")
                                ~handler:(js gp [ str "control"; ev; d; mode; on; show ]) ())
                             done_)))))
        : ([ `WebServer | `Events ], _, _) prog)

  let genui =
    plugin ~name:"edsl-genui" ~host:Dsh.host ~inject:[] ~ports:[] ~optional:[] ~optional_ports:[] ~provide:[ genui_k ]
      ~data:(Sym.Data.Fields [ ("chosen", Sym.Data.Bool false); ("mode", Sym.Data.Str "standard"); ("show", Sym.Data.Bool true) ])
      (ext (cfg "sectionName") (fun sec ->
           ext (cfg "sectionOrder") (fun ord ->
               resource "dsh/genui/root.cjs"
                 [ record [ ("sectionName", sec); ("sectionOrder", ord) ];
                   record [ ("routes", list [ str "/api/dsh-genui/prompt"; str "/dsh-genui/runtime.js"; str "/dsh-genui/runtime.js.map" ]);
                            ("injects", list [ str "settings" ]) ] ]
                 (fun e ->
                   provide genui_k (record [ ("engine", e) ])
                     (spawn genui_prompt (spawn genui_runtime (spawn genui_api
                        (on "dsh-genui/prompt"
                           (fun x -> update_data [ ("chosen", bool true); ("mode", field x "mode"); ("show", field x "show") ] done_)
                           done_)))))))
        : (_, _, [ `Genui ]) prog)


  (* dsh-image-gen 0.11.4 宿主半侧的改写 (edsl/PROTOTYPE.md 10.46): apply 在外层跑一次, 每个工具、每个 inject 回调一个子 fiber,
     订阅登录的回调服务器归外层的资源 (同 dsh.rkt) *)
  let ip = "dsh/imagegen/payload.cjs"

  let imagegen_canvas_state =
    plugin ~name:"edsl-image-gen-canvas-state" ~inject:[] ~ports:[ Port.decl tools ] ~local:[ imagegen_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read imagegen_k (fun r ->
           put_port tools (D.tool_def ~name:(str "canvas_state") ~define:(js ip [ str "tool"; field r "engine"; str "canvas_state" ])) done_)
        : ([ `Imagegen | `Tools ], _, _) prog)

  let imagegen_view_canvas =
    plugin ~name:"edsl-image-gen-view-canvas" ~inject:[] ~ports:[ Port.decl tools ] ~local:[ imagegen_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read imagegen_k (fun r ->
           put_port tools (D.tool_def ~name:(str "view_canvas") ~define:(js ip [ str "tool"; field r "engine"; str "view_canvas" ])) done_)
        : ([ `Imagegen | `Tools ], _, _) prog)

  let imagegen_generate_image =
    plugin ~name:"edsl-image-gen-generate-image" ~inject:[] ~ports:[ Port.decl tools ] ~local:[ imagegen_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read imagegen_k (fun r ->
           put_port tools (D.tool_def ~name:(str "generate_image") ~define:(js ip [ str "tool"; field r "engine"; str "generate_image" ])) done_)
        : ([ `Imagegen | `Tools ], _, _) prog)

  let imagegen_generate_images =
    plugin ~name:"edsl-image-gen-generate-images" ~inject:[] ~ports:[ Port.decl tools ] ~local:[ imagegen_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read imagegen_k (fun r ->
           put_port tools (D.tool_def ~name:(str "generate_images") ~define:(js ip [ str "tool"; field r "engine"; str "generate_images" ])) done_)
        : ([ `Imagegen | `Tools ], _, _) prog)

  let imagegen_edit_image =
    plugin ~name:"edsl-image-gen-edit-image" ~inject:[] ~ports:[ Port.decl tools ] ~local:[ imagegen_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read imagegen_k (fun r ->
           put_port tools (D.tool_def ~name:(str "edit_image") ~define:(js ip [ str "tool"; field r "engine"; str "edit_image" ])) done_)
        : ([ `Imagegen | `Tools ], _, _) prog)

  let imagegen_find_inspiration =
    plugin ~name:"edsl-image-gen-find-inspiration" ~inject:[] ~ports:[ Port.decl tools ] ~local:[ imagegen_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read imagegen_k (fun r ->
           put_port tools (D.tool_def ~name:(str "find_inspiration") ~define:(js ip [ str "tool"; field r "engine"; str "find_inspiration" ])) done_)
        : ([ `Imagegen | `Tools ], _, _) prog)

  let imagegen_settings =
    plugin ~name:"edsl-image-gen-settings" ~inject:[] ~ports:[ Port.decl settings_view ] ~local:[ imagegen_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read imagegen_k (fun r ->
           read_port settings_view (fun s ->
               resource "dsh/imagegen/sub.cjs"
                 [ field r "engine"; str "settings"; int 0;
                   record [ ("routes", list []); ("contexts", list []); ("events", list []); ("nested", list []) ];
                   record [ ("settings", s) ] ]
                 (fun _h ->
                   done_)))
        : ([ `Imagegen | `Settings ], _, _) prog)

  let imagegen_admission =
    plugin ~name:"edsl-image-gen-admission" ~inject:[] ~ports:[ Port.decl connection ] ~local:[ imagegen_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read imagegen_k (fun r ->
           read_port connection_view (fun c ->
               resource "dsh/imagegen/sub.cjs"
                 [ field r "engine"; str "connection"; int 0;
                   record [ ("routes", list []); ("contexts", list []); ("events", list []); ("nested", list []) ];
                   record [ ("connection", c) ] ]
                 (fun _h ->
                   done_)))
        : ([ `Imagegen | `Connection ], _, _) prog)

  let imagegen_routes =
    plugin ~name:"edsl-image-gen-routes" ~inject:[] ~ports:[ Port.decl webServer ] ~local:[ imagegen_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read imagegen_k (fun r ->
               resource "dsh/imagegen/sub.cjs"
                 [ field r "engine"; str "webServer"; int 0;
                   record [ ("routes", list [ str "exact /plugins/dsh-image-gen/subscription-login"; str "exact /plugins/dsh-image-gen/subscription-status"; str "exact /plugins/dsh-image-gen/settings-health"; str "exact /plugins/dsh-image-gen/image"; str "exact /plugins/dsh-image-gen/thumb"; str "exact /plugins/dsh-image-gen/preview"; str "exact /plugins/dsh-image-gen/import"; str "exact /plugins/dsh-image-gen/zip"; str "exact /plugins/dsh-image-gen/zip/progress"; str "exact /plugins/dsh-image-gen/zip/cancel"; str "exact /plugins/dsh-image-gen/vault"; str "exact /plugins/dsh-image-gen/vault-refs"; str "exact /plugins/dsh-image-gen/vault-delete"; str "exact /plugins/dsh-image-gen/storage-stats"; str "exact /plugins/dsh-image-gen/delete"; str "exact /plugins/dsh-image-gen/save-workspace"; str "exact /plugins/dsh-image-gen/test"; str "exact /plugins/dsh-image-gen/canvas-state"; str "exact /plugins/dsh-image-gen/canvas-asset" ]); ("contexts", list []); ("events", list []); ("nested", list []) ];
                   record [] ]
                 (fun h ->
                   (put_port webServer (D.route ~kind:(str "exact") ~path:(str "/plugins/dsh-image-gen/subscription-login") ~handler:(js ip [ str "route"; h; str "exact"; str "/plugins/dsh-image-gen/subscription-login" ]) ()) (put_port webServer (D.route ~kind:(str "exact") ~path:(str "/plugins/dsh-image-gen/subscription-status") ~handler:(js ip [ str "route"; h; str "exact"; str "/plugins/dsh-image-gen/subscription-status" ]) ()) (put_port webServer (D.route ~kind:(str "exact") ~path:(str "/plugins/dsh-image-gen/settings-health") ~handler:(js ip [ str "route"; h; str "exact"; str "/plugins/dsh-image-gen/settings-health" ]) ()) (put_port webServer (D.route ~kind:(str "exact") ~path:(str "/plugins/dsh-image-gen/image") ~handler:(js ip [ str "route"; h; str "exact"; str "/plugins/dsh-image-gen/image" ]) ()) (put_port webServer (D.route ~kind:(str "exact") ~path:(str "/plugins/dsh-image-gen/thumb") ~handler:(js ip [ str "route"; h; str "exact"; str "/plugins/dsh-image-gen/thumb" ]) ()) (put_port webServer (D.route ~kind:(str "exact") ~path:(str "/plugins/dsh-image-gen/preview") ~handler:(js ip [ str "route"; h; str "exact"; str "/plugins/dsh-image-gen/preview" ]) ()) (put_port webServer (D.route ~kind:(str "exact") ~path:(str "/plugins/dsh-image-gen/import") ~handler:(js ip [ str "route"; h; str "exact"; str "/plugins/dsh-image-gen/import" ]) ()) (put_port webServer (D.route ~kind:(str "exact") ~path:(str "/plugins/dsh-image-gen/zip") ~handler:(js ip [ str "route"; h; str "exact"; str "/plugins/dsh-image-gen/zip" ]) ()) (put_port webServer (D.route ~kind:(str "exact") ~path:(str "/plugins/dsh-image-gen/zip/progress") ~handler:(js ip [ str "route"; h; str "exact"; str "/plugins/dsh-image-gen/zip/progress" ]) ()) (put_port webServer (D.route ~kind:(str "exact") ~path:(str "/plugins/dsh-image-gen/zip/cancel") ~handler:(js ip [ str "route"; h; str "exact"; str "/plugins/dsh-image-gen/zip/cancel" ]) ()) (put_port webServer (D.route ~kind:(str "exact") ~path:(str "/plugins/dsh-image-gen/vault") ~handler:(js ip [ str "route"; h; str "exact"; str "/plugins/dsh-image-gen/vault" ]) ()) (put_port webServer (D.route ~kind:(str "exact") ~path:(str "/plugins/dsh-image-gen/vault-refs") ~handler:(js ip [ str "route"; h; str "exact"; str "/plugins/dsh-image-gen/vault-refs" ]) ()) (put_port webServer (D.route ~kind:(str "exact") ~path:(str "/plugins/dsh-image-gen/vault-delete") ~handler:(js ip [ str "route"; h; str "exact"; str "/plugins/dsh-image-gen/vault-delete" ]) ()) (put_port webServer (D.route ~kind:(str "exact") ~path:(str "/plugins/dsh-image-gen/storage-stats") ~handler:(js ip [ str "route"; h; str "exact"; str "/plugins/dsh-image-gen/storage-stats" ]) ()) (put_port webServer (D.route ~kind:(str "exact") ~path:(str "/plugins/dsh-image-gen/delete") ~handler:(js ip [ str "route"; h; str "exact"; str "/plugins/dsh-image-gen/delete" ]) ()) (put_port webServer (D.route ~kind:(str "exact") ~path:(str "/plugins/dsh-image-gen/save-workspace") ~handler:(js ip [ str "route"; h; str "exact"; str "/plugins/dsh-image-gen/save-workspace" ]) ()) (put_port webServer (D.route ~kind:(str "exact") ~path:(str "/plugins/dsh-image-gen/test") ~handler:(js ip [ str "route"; h; str "exact"; str "/plugins/dsh-image-gen/test" ]) ()) (put_port webServer (D.route ~kind:(str "exact") ~path:(str "/plugins/dsh-image-gen/canvas-state") ~handler:(js ip [ str "route"; h; str "exact"; str "/plugins/dsh-image-gen/canvas-state" ]) ()) (put_port webServer (D.route ~kind:(str "exact") ~path:(str "/plugins/dsh-image-gen/canvas-asset") ~handler:(js ip [ str "route"; h; str "exact"; str "/plugins/dsh-image-gen/canvas-asset" ]) ()) done_)))))))))))))))))))))
        : ([ `Imagegen | `WebServer ], _, _) prog)

  let imagegen_studio =
    plugin ~name:"edsl-image-gen-studio" ~inject:[] ~ports:[ Port.decl webServer ] ~local:[ imagegen_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read imagegen_k (fun r ->
               resource "dsh/imagegen/sub.cjs"
                 [ field r "engine"; str "webServer"; int 1;
                   record [ ("routes", list [ str "exact /plugins/dsh-image-gen/studio"; str "prefix /plugins/dsh-image-gen/inspiration" ]); ("contexts", list []); ("events", list []); ("nested", list []) ];
                   record [] ]
                 (fun h ->
                   (put_port webServer (D.route ~kind:(str "exact") ~path:(str "/plugins/dsh-image-gen/studio") ~handler:(js ip [ str "route"; h; str "exact"; str "/plugins/dsh-image-gen/studio" ]) ()) (put_port webServer (D.route ~kind:(str "prefix") ~path:(str "/plugins/dsh-image-gen/inspiration") ~handler:(js ip [ str "route"; h; str "prefix"; str "/plugins/dsh-image-gen/inspiration" ]) ()) done_))))
        : ([ `Imagegen | `WebServer ], _, _) prog)

  let imagegen_prompt =
    plugin ~name:"edsl-image-gen-prompt" ~inject:[] ~ports:[ Port.decl systemPrompt; Port.decl credentials; Port.decl events ] ~local:[ imagegen_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read imagegen_k (fun r ->
           read_port credentials (fun c ->
               resource "dsh/imagegen/sub.cjs"
                 [ field r "engine"; str "systemPrompt"; int 0;
                   record [ ("routes", list []); ("contexts", list [ str "dsh-image-gen:image-defaults"; str "dsh-image-gen:canvas" ]); ("events", list [ str "credentials/reference-updated"; str "credentials/record-updated" ]); ("nested", list [ str "credentials" ]) ];
                   record [ ("credentials", c) ] ]
                 (fun h ->
                   (put_port systemPrompt (D.context ~name:(str "dsh-image-gen:image-defaults") ~define:(js ip [ str "context"; h; str "dsh-image-gen:image-defaults" ])) (put_port systemPrompt (D.context ~name:(str "dsh-image-gen:canvas") ~define:(js ip [ str "context"; h; str "dsh-image-gen:canvas" ])) (put_port events (D.listener ~event:(str "credentials/reference-updated") ~handler:(js ip [ str "listener"; h; str "credentials/reference-updated" ])) (put_port events (D.listener ~event:(str "credentials/record-updated") ~handler:(js ip [ str "listener"; h; str "credentials/record-updated" ])) done_)))))))
        : ([ `Imagegen | `SystemPrompt | `Credentials | `Events ], _, _) prog)

  let image_gen =
    plugin ~name:"edsl-image-gen" ~inject:[] ~ports:[ Port.decl attachments; Port.decl credentials; Port.decl liveConfig ]
      ~optional:[] ~optional_ports:[] ~provide:[ imagegen_k ]
      (read_port attachments (fun a ->
           read_port credentials (fun c ->
               read_port liveConfig (fun lc ->
                   resource "dsh/imagegen/root.cjs"
                     [ record [ ("tools", list [ str "canvas_state"; str "view_canvas"; str "generate_image"; str "generate_images"; str "edit_image"; str "find_inspiration" ]);
                                ("injects", list [ str "settings"; str "connection"; str "webServer"; str "systemPrompt"; str "webServer" ]) ];
                       record [ ("attachments", a); ("credentials", c); ("config", lc) ] ]
                     (fun e -> provide imagegen_k (record [ ("engine", e) ]) (spawn imagegen_canvas_state (spawn imagegen_view_canvas (spawn imagegen_generate_image (spawn imagegen_generate_images (spawn imagegen_edit_image (spawn imagegen_find_inspiration (spawn imagegen_settings (spawn imagegen_admission (spawn imagegen_routes (spawn imagegen_studio (spawn imagegen_prompt done_)))))))))))))))
        : ([ `Attachments | `Credentials | `LiveConfig ], _, [ `Imagegen ]) prog)

  (* @tencent-connect/dsh-qqbot 0.5.5 宿主半侧的改写 (edsl/PROTOTYPE.md 10.47): apply 在外层跑一次, 监听器、问答应答者、每个工具、
     可选服务、绑定页路由各一个子 fiber; userQuestions 不被改动 (同 dsh.rkt) *)
  let qp = "dsh/qqbot/payload.cjs"
  let qq_routes = [ "/qqbot/im-qqbot/bind"; "/qqbot/im-qqbot/bind/refresh"; "/qqbot/im-qqbot/bind/manual"; "/qqbot/im-qqbot/bind/unbind"; "/qqbot/im-qqbot/config" ]

  let qqbot_routes =
    plugin ~name:"edsl-qqbot-routes" ~inject:[] ~ports:[ Port.decl webServer ] ~local:[ qqbot_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read qqbot_k (fun r ->
           resource "dsh/qqbot/sub.cjs"
             [ field r "engine"; str "webServer"; int 0; record [ ("routes", list (List.map (fun p -> str ("exact " ^ p)) qq_routes)) ] ]
             (fun h ->
               List.fold_right
                 (fun p k -> put_port webServer (D.route ~kind:(str "exact") ~path:(str p) ~handler:(js qp [ str "route"; h; str "exact"; str p ]) ()) k)
                 qq_routes done_))
        : ([ `Qqbot | `WebServer ], _, _) prog)

  let qqbot_events =
    plugin ~name:"edsl-qqbot-events" ~inject:[] ~ports:[ Port.decl events ] ~local:[ qqbot_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read qqbot_k (fun r ->
           put_port events (D.listener ~event:(str "system-prompt/assemble") ~handler:(js qp [ str "listener"; field r "engine"; str "system-prompt/assemble" ])) (put_port events (D.listener ~event:(str "session/event") ~handler:(js qp [ str "listener"; field r "engine"; str "session/event" ])) (put_port events (D.global_listener ~event:(str "agent/assistant-stream") ~handler:(js qp [ str "listener"; field r "engine"; str "agent/assistant-stream" ]) ()) (put_port events (D.global_listener ~prepend:true ~event:(str "approval/request") ~handler:(js qp [ str "listener"; field r "engine"; str "approval/request" ]) ()) done_))))
        : ([ `Qqbot | `Events ], _, _) prog)

  let qqbot_questions =
    plugin ~name:"edsl-qqbot-questions" ~inject:[] ~ports:[ Port.decl userQuestions; Port.decl events ] ~local:[ qqbot_k ]
      ~optional:[] ~optional_ports:[] ~provide:[]
      (read qqbot_k (fun r ->
           put_port events
             (D.global_listener ~prepend:true ~event:(str "user-questions/request") ~handler:(js qp [ str "ask"; field r "engine" ]) ())
             done_)
        : ([ `Qqbot | `UserQuestions | `Events ], _, _) prog)

  let qqbot_send_file =
    plugin ~name:"edsl-qqbot-send-file" ~inject:[] ~ports:[ Port.decl tools ] ~local:[ qqbot_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read qqbot_k (fun r ->
           put_port tools (D.tool_def ~name:(str "qqbot_send_file") ~define:(js qp [ str "tool"; field r "engine"; str "qqbot_send_file" ])) done_)
        : ([ `Qqbot | `Tools ], _, _) prog)

  let qqbot_describe_image =
    plugin ~name:"edsl-qqbot-describe-image" ~inject:[] ~ports:[ Port.decl tools; Port.decl llm; Port.decl attachments ]
      ~local:[ qqbot_k ] ~optional:[] ~optional_ports:[] ~provide:[]
      (read qqbot_k (fun r ->
           read_port llm (fun l ->
               read_port attachments (fun a ->
                   resource "dsh/qqbot/vision.cjs" [ field r "engine"; record [ ("llm", l); ("attachments", a) ] ] (fun _v ->
                       put_port tools
                         (D.tool_def ~name:(str "qqbot_describe_image") ~define:(js qp [ str "tool"; field r "engine"; str "qqbot_describe_image" ]))
                         done_))))
        : ([ `Qqbot | `Tools | `Llm | `Attachments ], _, _) prog)

  let qqbot_services =
    plugin ~name:"edsl-qqbot-services" ~inject:[] ~ports:[] ~local:[ qqbot_k ] ~optional:[]
      ~optional_ports:[ Port.decl tools_view; Port.decl llm; Port.decl agentPresets_view; Port.decl sessionPersistence; Port.decl compaction ]
      ~provide:[]
      (read qqbot_k (fun r ->
           read_port_opt tools_view (fun t ->
               read_port_opt llm (fun l ->
                   read_port_opt agentPresets_view (fun p ->
                       read_port_opt sessionPersistence (fun s ->
                           read_port_opt compaction (fun c ->
                               resource "dsh/qqbot/services.cjs"
                                 [ field r "engine";
                                   record [ ("tools", t); ("llm", l); ("agentPresets", p); ("sessionPersistence", s); ("compaction", c) ] ]
                                 (fun _s -> done_)))))))
        : ([ `Qqbot ], [ `Tools | `Llm | `AgentPresets | `SessionPersistence | `Compaction ], _) prog)

  let qqbot =
    plugin ~name:"edsl-qqbot" ~inject:[] ~ports:[ Port.decl pluginConfig; Port.decl agents ] ~optional:[] ~optional_ports:[]
      ~provide:[ qqbot_k ]
      (read_port pluginConfig (fun cfg ->
           read_port agents (fun ag ->
               ext (record [ ("kind", str "env"); ("name", str "QQBOT_APPID") ]) (fun eid ->
                   ext (record [ ("kind", str "env"); ("name", str "QQBOT_SECRET") ]) (fun esec ->
                       ext (record [ ("kind", str "pluginConfig"); ("name", str "vision") ]) (fun vis ->
                           resource "dsh/qqbot/root.cjs"
                             [ record
                                 [ ("events", list [ str "system-prompt/assemble"; str "session/event"; str "agent/assistant-stream"; str "approval/request" ]);
                                   ("injects", list [ str "webServer" ]);
                                   ("tools", list [ str "qqbot_send_file"; str "qqbot_describe_image" ]) ];
                               record [ ("agents", ag); ("config", cfg); ("envAppId", eid); ("envAppSecret", esec) ] ]
                             (fun e ->
                               provide qqbot_k (record [ ("engine", e) ])
                                 (spawn qqbot_routes (spawn qqbot_events (spawn qqbot_questions (spawn qqbot_send_file (spawn qqbot_services
                                   (if_ (present vis)
                                      (if_ (eq (field vis "enabled") (bool true))
                                         (if_ (present (field vis "provider"))
                                            (if_ (not_ (eq (field vis "provider") (str "")))
                                               (if_ (present (field vis "model"))
                                                  (if_ (not_ (eq (field vis "model") (str ""))) (spawn qqbot_describe_image done_) done_)
                                                  done_)
                                               done_)
                                            done_)
                                         done_)
                                      done_))))))))))))
        : ([ `PluginConfig | `Agents ], _, [ `Qqbot ]) prog)

  (* dsh-prime-memory 0.26.72 宿主半侧的改写 (edsl/PROTOTYPE.md 10.48): apply 在外层跑一次, settings、llm、路由、命令、两个投影、
     监听器、核心工具、live 开关 (它的子 fiber 是各工具组) 各一个子 fiber (同 dsh.rkt) *)
  let mp = "dsh/memory/payload.cjs"
  let memory_settings =
    plugin ~name:"edsl-prime-memory-settings" ~inject:[] ~ports:[ Port.decl settings ] ~local:[ memory_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read memory_k (fun r ->
           read_port settings_view (fun s -> resource "dsh/memory/holder.cjs" [ field r "engine"; str "settings"; s ] (fun _ -> put_port settings (D.settings_policy ~auto:(bool false)) done_)))
        : ([ `Memory | `Settings ], _, _) prog)
  let memory_llm =
    plugin ~name:"edsl-prime-memory-llm" ~inject:[] ~ports:[ Port.decl llm ] ~local:[ memory_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read memory_k (fun r ->
           read_port llm (fun l -> resource "dsh/memory/holder.cjs" [ field r "engine"; str "llm"; l ] (fun _ -> done_)))
        : ([ `Memory | `Llm ], _, _) prog)
  let memory_agents =
    plugin ~name:"edsl-prime-memory-agents" ~inject:[] ~ports:[] ~local:[ memory_k ] ~optional:[]
      ~optional_ports:[ Port.decl agents ] ~provide:[]
      (read memory_k (fun r ->
           read_port_opt agents (fun a -> resource "dsh/memory/agents.cjs" [ field r "engine"; a ] (fun _ -> done_)))
        : ([ `Memory ], [ `Agents ], _) prog)
  let memory_default_model =
    plugin ~name:"edsl-prime-memory-default-model" ~inject:[] ~ports:[] ~local:[ memory_k ] ~optional:[]
      ~optional_ports:[ Port.decl agentDefaultModel ] ~provide:[]
      (read memory_k (fun r ->
           read_port_opt agentDefaultModel (fun m ->
               resource "dsh/memory/holder.cjs" [ field r "engine"; str "agentDefaultModel"; m ] (fun _ -> done_)))
        : ([ `Memory ], [ `AgentDefaultModel ], _) prog)
  let memory_routes =
    plugin ~name:"edsl-prime-memory-routes" ~inject:[] ~ports:[ Port.decl webServer ] ~local:[ memory_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read memory_k (fun r ->
           read_port webServer_view (fun w -> resource "dsh/memory/holder.cjs" [ field r "engine"; str "webServer"; w ] (fun _ -> put_port webServer (D.route ~kind:(str "prefix") ~path:(str "/dsh-memory/rpc") ~handler:(js mp [ str "route"; field r "engine"; str "prefix"; str "/dsh-memory/rpc" ]) ()) done_)))
        : ([ `Memory | `WebServer ], _, _) prog)
  let memory_commands =
    plugin ~name:"edsl-prime-memory-commands" ~inject:[] ~ports:[ Port.decl commands ] ~local:[ memory_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read memory_k (fun r ->
           resource "dsh/memory/part.cjs" [ field r "engine"; str "commands"; int 0 ] (fun h -> put_port commands (D.command_def ~name:(str "memory") ~define:(js mp [ str "definition"; h ])) done_))
        : ([ `Memory | `Commands ], _, _) prog)
  let memory_slots_projection =
    plugin ~name:"edsl-prime-memory-slots-projection" ~inject:[] ~ports:[ Port.decl sessionProjections ] ~local:[ memory_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read memory_k (fun r ->
           resource "dsh/memory/part.cjs" [ field r "engine"; str "sessionProjections"; int 0 ] (fun h -> put_port sessionProjections (D.projection ~key:(str "memorySlots") ~state_version:0 ~define:(js mp [ str "definition"; h ]) ()) done_))
        : ([ `Memory | `SessionProjections ], _, _) prog)
  let memory_recall_projection =
    plugin ~name:"edsl-prime-memory-recall-projection" ~inject:[] ~ports:[ Port.decl sessionProjections ] ~local:[ memory_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read memory_k (fun r ->
           resource "dsh/memory/part.cjs" [ field r "engine"; str "sessionProjections"; int 1 ] (fun h -> put_port sessionProjections (D.projection ~key:(str "memoryRecall") ~state_version:0 ~define:(js mp [ str "definition"; h ]) ()) done_))
        : ([ `Memory | `SessionProjections ], _, _) prog)
  let memory_events =
    plugin ~name:"edsl-prime-memory-events" ~inject:[] ~ports:[ Port.decl events ] ~local:[ memory_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read memory_k (fun r ->
           ext (record [ ("kind", str "pluginConfig"); ("name", str "capture") ]) (fun cap -> ext (record [ ("kind", str "pluginConfig"); ("name", str "recall") ]) (fun rcl -> put_port events (D.listener ~event:(str "llm/adapters-updated") ~handler:(js mp [ str "listener"; field r "engine"; str "adapters"; str "llm/adapters-updated" ])) (seq (if_ (eq (field cap "enabled") (bool true)) (put_port events (D.listener ~event:(str "session/event") ~handler:(js mp [ str "listener"; field r "engine"; str "capture"; str "session/event" ])) (put_port events (D.listener ~event:(str "agent/created") ~handler:(js mp [ str "listener"; field r "engine"; str "capture"; str "agent/created" ])) done_)) done_) (put_port events (D.listener ~event:(str "agent/disposed") ~handler:(js mp [ str "listener"; field r "engine"; str "recall"; str "agent/disposed" ])) (put_port events (D.listener ~event:(str "session/event") ~handler:(js mp [ str "listener"; field r "engine"; str "recall"; str "session/event" ])) (put_port events (D.listener ~event:(str "agent/created") ~handler:(js mp [ str "listener"; field r "engine"; str "recall"; str "agent/created" ])) (seq (if_ (eq (field rcl "enabled") (bool true)) (put_port events (D.prepended ~event:(str "agent/pre-step") ~handler:(js mp [ str "listener"; field r "engine"; str "recall-step"; str "agent/pre-step" ])) done_) done_) (put_port events (D.listener ~event:(str "agent/created") ~handler:(js mp [ str "listener"; field r "engine"; str "recall-context"; str "agent/created" ])) (put_port events (D.listener ~event:(str "session/event") ~handler:(js mp [ str "listener"; field r "engine"; str "slots"; str "session/event" ])) (put_port events (D.listener ~event:(str "agent/created") ~handler:(js mp [ str "listener"; field r "engine"; str "slots"; str "agent/created" ])) (put_port events (D.prepended ~event:(str "agent/pre-step") ~handler:(js mp [ str "listener"; field r "engine"; str "slots"; str "agent/pre-step" ])) (put_port events (D.listener ~event:(str "session/event") ~handler:(js mp [ str "listener"; field r "engine"; str "skills"; str "session/event" ])) (put_port events (D.listener ~event:(str "agent/created") ~handler:(js mp [ str "listener"; field r "engine"; str "skills"; str "agent/created" ])) (put_port events (D.listener ~event:(str "agent/pre-step") ~handler:(js mp [ str "listener"; field r "engine"; str "skills"; str "agent/pre-step" ])) (put_port events (D.prepended ~event:(str "agent/pre-step") ~handler:(js mp [ str "listener"; field r "engine"; str "notice"; str "agent/pre-step" ])) done_))))))))))))))))
        : ([ `Memory | `Events ], _, _) prog)
  let memory_tools =
    plugin ~name:"edsl-prime-memory-tools" ~inject:[] ~ports:[ Port.decl tools ] ~local:[ memory_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read memory_k (fun r ->
           put_port tools (D.tool_def ~name:(str "memory_search") ~define:(js mp [ str "tool"; field r "engine"; str "memory_search" ])) (put_port tools (D.tool_def ~name:(str "conversation_search") ~define:(js mp [ str "tool"; field r "engine"; str "conversation_search" ])) (put_port tools (D.tool_def ~name:(str "memory_read_scene") ~define:(js mp [ str "tool"; field r "engine"; str "memory_read_scene" ])) (put_port tools (D.tool_def ~name:(str "memory_receipts") ~define:(js mp [ str "tool"; field r "engine"; str "memory_receipts" ])) (put_port tools (D.tool_def ~name:(str "memory_slot_list") ~define:(js mp [ str "tool"; field r "engine"; str "memory_slot_list" ])) (put_port tools (D.tool_def ~name:(str "memory_slot_write") ~define:(js mp [ str "tool"; field r "engine"; str "memory_slot_write" ])) (put_port tools (D.tool_def ~name:(str "memory_slot_close") ~define:(js mp [ str "tool"; field r "engine"; str "memory_slot_close" ])) done_)))))))
        : ([ `Memory | `Tools ], _, _) prog)
  let memory_tools_room =
    plugin ~name:"edsl-prime-memory-tools-room" ~inject:[] ~ports:[ Port.decl tools ] ~local:[ memory_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read memory_k (fun r ->
           put_port tools (D.tool_def ~name:(str "memory_room_admin") ~define:(js mp [ str "tool"; field r "engine"; str "memory_room_admin" ])) (put_port tools (D.tool_def ~name:(str "memory_room_review") ~define:(js mp [ str "tool"; field r "engine"; str "memory_room_review" ])) done_))
        : ([ `Memory | `Tools ], _, _) prog)
  let memory_tools_mutate =
    plugin ~name:"edsl-prime-memory-tools-mutate" ~inject:[] ~ports:[ Port.decl tools ] ~local:[ memory_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read memory_k (fun r ->
           put_port tools (D.tool_def ~name:(str "memory_write") ~define:(js mp [ str "tool"; field r "engine"; str "memory_write" ])) done_)
        : ([ `Memory | `Tools ], _, _) prog)
  let memory_tools_graph =
    plugin ~name:"edsl-prime-memory-tools-graph" ~inject:[] ~ports:[ Port.decl tools ] ~local:[ memory_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read memory_k (fun r ->
           put_port tools (D.tool_def ~name:(str "memory_search_graph") ~define:(js mp [ str "tool"; field r "engine"; str "memory_search_graph" ])) (put_port tools (D.tool_def ~name:(str "memory_expand_graph_node") ~define:(js mp [ str "tool"; field r "engine"; str "memory_expand_graph_node" ])) done_))
        : ([ `Memory | `Tools ], _, _) prog)
  let memory_tools_ruminate =
    plugin ~name:"edsl-prime-memory-tools-ruminate" ~inject:[] ~ports:[ Port.decl tools ] ~local:[ memory_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read memory_k (fun r ->
           put_port tools (D.tool_def ~name:(str "memory_ruminate") ~define:(js mp [ str "tool"; field r "engine"; str "memory_ruminate" ])) done_)
        : ([ `Memory | `Tools ], _, _) prog)
  let memory_tools_conflict =
    plugin ~name:"edsl-prime-memory-tools-conflict" ~inject:[] ~ports:[ Port.decl tools ] ~local:[ memory_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read memory_k (fun r ->
           put_port tools (D.tool_def ~name:(str "memory_conflicts") ~define:(js mp [ str "tool"; field r "engine"; str "memory_conflicts" ])) (put_port tools (D.tool_def ~name:(str "memory_conflicts_rejected") ~define:(js mp [ str "tool"; field r "engine"; str "memory_conflicts_rejected" ])) (put_port tools (D.tool_def ~name:(str "memory_resolve_conflict") ~define:(js mp [ str "tool"; field r "engine"; str "memory_resolve_conflict" ])) done_)))
        : ([ `Memory | `Tools ], _, _) prog)
  let memory_tools_graph_admin =
    plugin ~name:"edsl-prime-memory-tools-graph-admin" ~inject:[] ~ports:[ Port.decl tools ] ~local:[ memory_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read memory_k (fun r ->
           put_port tools (D.tool_def ~name:(str "memory_reproject") ~define:(js mp [ str "tool"; field r "engine"; str "memory_reproject" ])) (put_port tools (D.tool_def ~name:(str "memory_migrate_relation") ~define:(js mp [ str "tool"; field r "engine"; str "memory_migrate_relation" ])) (put_port tools (D.tool_def ~name:(str "memory_graph_admin") ~define:(js mp [ str "tool"; field r "engine"; str "memory_graph_admin" ])) done_)))
        : ([ `Memory | `Tools ], _, _) prog)
  let memory_tools_legacy =
    plugin ~name:"edsl-prime-memory-tools-legacy" ~inject:[] ~ports:[ Port.decl tools ] ~local:[ memory_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read memory_k (fun r ->
           put_port tools (D.tool_def ~name:(str "memory_add") ~define:(js mp [ str "tool"; field r "engine"; str "memory_add" ])) (put_port tools (D.tool_def ~name:(str "memory_import") ~define:(js mp [ str "tool"; field r "engine"; str "memory_import" ])) (put_port tools (D.tool_def ~name:(str "memory_delete") ~define:(js mp [ str "tool"; field r "engine"; str "memory_delete" ])) (put_port tools (D.tool_def ~name:(str "memory_update") ~define:(js mp [ str "tool"; field r "engine"; str "memory_update" ])) (put_port tools (D.tool_def ~name:(str "memory_ruminate_cancel") ~define:(js mp [ str "tool"; field r "engine"; str "memory_ruminate_cancel" ])) (put_port tools (D.tool_def ~name:(str "memory_ruminate_status") ~define:(js mp [ str "tool"; field r "engine"; str "memory_ruminate_status" ])) done_))))))
        : ([ `Memory | `Tools ], _, _) prog)
  let memory_tools_skills =
    plugin ~name:"edsl-prime-memory-tools-skills" ~inject:[] ~ports:[ Port.decl tools ] ~local:[ memory_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read memory_k (fun r ->
           put_port tools (D.tool_def ~name:(str "memory_skill_list") ~define:(js mp [ str "tool"; field r "engine"; str "memory_skill_list" ])) (put_port tools (D.tool_def ~name:(str "memory_skill_read") ~define:(js mp [ str "tool"; field r "engine"; str "memory_skill_read" ])) (put_port tools (D.tool_def ~name:(str "memory_skill_pin") ~define:(js mp [ str "tool"; field r "engine"; str "memory_skill_pin" ])) (put_port tools (D.tool_def ~name:(str "memory_skill_archive") ~define:(js mp [ str "tool"; field r "engine"; str "memory_skill_archive" ])) done_))))
        : ([ `Memory | `Tools ], _, _) prog)
  let memory_live =
    plugin ~name:"edsl-prime-memory-live" ~host:"dsh" ~inject:[] ~ports:[] ~local:[ memory_k ] ~optional:[]
      ~optional_ports:[] ~provide:[]
      (read memory_k (fun r ->
           ext (record [ ("kind", str "pluginConfig"); ("name", str "live") ]) (fun lv -> ext (record [ ("kind", str "pluginConfig"); ("name", str "skills") ]) (fun sk -> resource "dsh/memory/live.cjs" [ field r "engine" ] (fun _ -> seq (if_ (not_ (eq (field lv "toolRoom") (bool false))) (spawn memory_tools_room done_) done_) (seq (if_ (not_ (eq (field lv "toolMutate") (bool false))) (spawn memory_tools_mutate done_) done_) (seq (if_ (not_ (eq (field lv "toolGraph") (bool false))) (spawn memory_tools_graph done_) done_) (seq (if_ (not_ (eq (field lv "toolRuminate") (bool false))) (spawn memory_tools_ruminate done_) done_) (seq (if_ (not_ (eq (field lv "toolConflict") (bool false))) (spawn memory_tools_conflict done_) done_) (seq (if_ (eq (field lv "toolGraphAdmin") (bool true)) (spawn memory_tools_graph_admin done_) done_) (seq (if_ (eq (field lv "toolLegacy") (bool true)) (spawn memory_tools_legacy done_) done_) (if_ (not_ (eq (field lv "toolSkills") (bool false))) (if_ (eq (field sk "enabled") (bool true)) (spawn memory_tools_skills done_) (if_ (eq (field lv "skillsEnabled") (bool true)) (spawn memory_tools_skills done_) done_)) done_)))))))))))
        : ([ `Memory ], _, _) prog)
  let prime_memory =
    plugin ~name:"edsl-prime-memory" ~inject:[] ~ports:[ Port.decl pluginConfig; Port.decl liveConfig; Port.decl entryId ] ~optional:[]
      ~optional_ports:[ Port.decl webStartup ]
      ~provide:[ memory_k ]
      (read_port pluginConfig (fun cfg ->
           read_port liveConfig (fun lc ->
             read_port entryId (fun id ->
                       read_port_opt webStartup (fun ws ->
                           resource "dsh/memory/root.cjs"
                             [ record
                                 [ ("injects", list [ str "commands"; str "sessionProjections"; str "sessionProjections" ]);
                                   ("routes", list [ str "prefix /dsh-memory/rpc" ]);
                                   ("tools", list [ str "memory_search"; str "conversation_search"; str "memory_read_scene"; str "memory_receipts"; str "memory_slot_list"; str "memory_slot_write"; str "memory_slot_close"; str "memory_room_admin"; str "memory_room_review"; str "memory_write"; str "memory_search_graph"; str "memory_expand_graph_node"; str "memory_ruminate"; str "memory_conflicts"; str "memory_conflicts_rejected"; str "memory_resolve_conflict"; str "memory_reproject"; str "memory_migrate_relation"; str "memory_graph_admin"; str "memory_add"; str "memory_import"; str "memory_delete"; str "memory_update"; str "memory_ruminate_cancel"; str "memory_ruminate_status"; str "memory_skill_list"; str "memory_skill_read"; str "memory_skill_pin"; str "memory_skill_archive" ]);
                                   ("auto", bool false) ];
                               record [ ("config", cfg); ("live", lc); ("entry", id); ("webStartup", ws) ] ]
                             (fun e -> provide memory_k (record [ ("engine", e) ]) (spawn memory_settings (spawn memory_llm (spawn memory_agents (spawn memory_default_model (spawn memory_routes (spawn memory_commands (spawn memory_slots_projection (spawn memory_recall_projection (spawn memory_events (spawn memory_tools (spawn memory_live done_))))))))))))))))
        : ([ `PluginConfig | `LiveConfig | `EntryId ], [ `WebStartup ], [ `Memory ]) prog)

  let plugins =
    [ demo; gate; each_gate; each_preset; agent_tool; mount_agent; whale_core; whale; wmcp_tools; wmcp_web; wmcp_plugin; dns6; dns4_ow; dns6_ow; pet ]
    @ context_plugins @ ops_plugins @ [ diet_carrier; token_diet; view_tool; view_api; deep_view;
        compare_live; compare_start; compare_status; compare_ab; compare_api; agent_compare;
        we_diag; we_presets; we_settings; we_cachedir; we_rope; wallpaper_engine;
        sm_live; sm_tool; sm_provider; sm_routes; skills_manager;
        ob_live; onebot_qq; onebot_qq_rw;
        genui_prompt; genui_runtime; genui_api; genui;
        imagegen_canvas_state; imagegen_view_canvas; imagegen_generate_image; imagegen_generate_images; imagegen_edit_image;
        imagegen_find_inspiration; imagegen_settings; imagegen_admission; imagegen_routes; imagegen_studio; imagegen_prompt; image_gen;
        qqbot_routes; qqbot_events; qqbot_questions; qqbot_send_file; qqbot_describe_image; qqbot_services; qqbot;
        memory_settings; memory_llm; memory_agents; memory_default_model; memory_routes; memory_commands; memory_slots_projection; memory_recall_projection; memory_events; memory_tools; memory_tools_room; memory_tools_mutate; memory_tools_graph; memory_tools_ruminate; memory_tools_conflict; memory_tools_graph_admin; memory_tools_legacy; memory_tools_skills; memory_live; prime_memory ]
end
