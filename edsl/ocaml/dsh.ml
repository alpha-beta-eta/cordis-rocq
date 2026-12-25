(* dsh.ml —— dsh 宿主的端口, 与 ../hosts/dsh.json 及 ../runtime/dsh.js 是同一张表.

   每个端口带能力: 只读端口是 read_cap, 可 put 的端口是 'sh put_cap, 'sh 是这个端口的形状类型.
   put_port 只收 'sh arg, 而 'sh arg 只能由下面 Make 里的构造子造出, 构造子的参数就是 dsh.json 里
   这种形状的字段 (必需的是带标签参数, 可选的是可选参数). 所以字段缺了、多了、拼错了都是类型错误,
   把路由交给 tools 端口也是类型错误.

   json 改了这里要跟着改; 两边不一致时, 运行时 (cordis.js 的 checkShape) 在 put 时抛错. *)
open Sym

type web = Web
type tool = Tool
type listener = Listener
type agent = Agent
type restriction = Restriction
type dns_layer = Dns_layer
type command = Command
type fetch_route = Fetch_route
type projection = Projection
type section = Section
type preset = Preset
type typert_contribution = Typert_contribution
type host_service = Host_service
type skill_provider = Skill_provider
type settings_policy = Settings_policy

let host = "dsh"
let webServer : ([> `WebServer ], web put_cap) Port.t = Port.v ~host "webServer"
let tools : ([> `Tools ], tool put_cap) Port.t = Port.v ~host "tools"
let events : ([> `Events ], listener put_cap) Port.t = Port.v ~host "events"
let credentials : ([> `Credentials ], read_cap) Port.t = Port.v ~host "credentials"
let connection : ([> `Connection ], fetch_route put_cap) Port.t = Port.v ~host "connection"
let deepseekAccount : ([> `DeepseekAccount ], read_cap) Port.t = Port.v ~host "deepseekAccount"
let sessionTitle : ([> `SessionTitle ], read_cap) Port.t = Port.v ~host "sessionTitle"
let sessions : ([> `Sessions ], read_cap) Port.t = Port.v ~host "sessions"
let sessionController : ([> `SessionController ], read_cap) Port.t = Port.v ~host "sessionController"
let agents : ([> `Agents ], read_cap) Port.t = Port.v ~host "agents"
let commands : ([> `Commands ], command put_cap) Port.t = Port.v ~host "commands"
let agentDefaultModel : ([> `AgentDefaultModel ], read_cap) Port.t = Port.v ~host "agentDefaultModel"
let llm : ([> `Llm ], read_cap) Port.t = Port.v ~host "llm"
let speechToText : ([> `SpeechToText ], read_cap) Port.t = Port.v ~host "speechToText"
let attachments : ([> `Attachments ], read_cap) Port.t = Port.v ~host "attachments"
let sessionProjections : ([> `SessionProjections ], projection put_cap) Port.t = Port.v ~host "sessionProjections"
let systemPrompt : ([> `SystemPrompt ], section put_cap) Port.t = Port.v ~host "systemPrompt"
let sessionQuery : ([> `SessionQuery ], read_cap) Port.t = Port.v ~host "sessionQuery"
let sessionProjectionCache : ([> `SessionProjectionCache ], read_cap) Port.t = Port.v ~host "sessionProjectionCache"
let sessionPersistence : ([> `SessionPersistence ], read_cap) Port.t = Port.v ~host "sessionPersistence"
let storageDomain : ([> `StorageDomain ], read_cap) Port.t = Port.v ~host "storageDomain"
let appReady : ([> `AppReady ], read_cap) Port.t = Port.v ~host "appReady"
let settings : ([> `Settings ], settings_policy put_cap) Port.t = Port.v ~host "settings"
let agentPresets : ([> `AgentPresets ], preset put_cap) Port.t = Port.v ~host "agentPresets"
let skills : ([> `Skills ], skill_provider put_cap) Port.t = Port.v ~host "skills"
let workspaceRegistry : ([> `WorkspaceRegistry ], read_cap) Port.t = Port.v ~host "workspaceRegistry"
let dshHomePath : ([> `DshHomePath ], read_cap) Port.t = Port.v ~host "dshHomePath"
let typert : ([> `Typert ], typert_contribution put_cap) Port.t = Port.v ~host "typert"
let hostServices : ([> `HostServices ], host_service put_cap) Port.t = Port.v ~host "hostServices"
let subprocess : ([> `Subprocess ], read_cap) Port.t = Port.v ~host "subprocess"
let sandboxPolicy : ([> `SandboxPolicy ], read_cap) Port.t = Port.v ~host "sandboxPolicy"
let sandbox : ([> `Sandbox ], read_cap) Port.t = Port.v ~host "sandbox"
let ptcRuntime : ([> `PtcRuntime ], read_cap) Port.t = Port.v ~host "ptcRuntime"
let shellEnv : ([> `ShellEnv ], read_cap) Port.t = Port.v ~host "shellEnv"
let fs : ([> `Fs ], read_cap) Port.t = Port.v ~host "fs"
let workingDirectory : ([> `WorkingDirectory ], read_cap) Port.t = Port.v ~host "workingDirectory"
let approval : ([> `Approval ], read_cap) Port.t = Port.v ~host "approval"
let jobs : ([> `Jobs ], read_cap) Port.t = Port.v ~host "jobs"
let remote : ([> `Remote ], read_cap) Port.t = Port.v ~host "remote"
let pluginPackages : ([> `PluginPackages ], read_cap) Port.t = Port.v ~host "pluginPackages"
let tuiPanels : ([> `TuiPanels ], read_cap) Port.t = Port.v ~host "tuiPanels"
let subagents : ([> `Subagents ], read_cap) Port.t = Port.v ~host "subagents"
let profileContext : ([> `ProfileContext ], read_cap) Port.t = Port.v ~host "profileContext"
let loader : ([> `Loader ], read_cap) Port.t = Port.v ~host "loader"
let userQuestions : ([> `UserQuestions ], read_cap) Port.t = Port.v ~host "userQuestions"
let compaction : ([> `Compaction ], read_cap) Port.t = Port.v ~host "compaction"
let webStartup : ([> `WebStartup ], read_cap) Port.t = Port.v ~host "webStartup"
let pluginConfig : ([> `PluginConfig ], read_cap) Port.t = Port.v ~host "pluginConfig"
let liveConfig : ([> `LiveConfig ], read_cap) Port.t = Port.v ~host "liveConfig"
let entryId : ([> `EntryId ], read_cap) Port.t = Port.v ~host "entryId"

(* 层目标 (docs/extensions/LAYERS.md): 进程的 dns 默认解析序, 值层 *)
let dnsOrder : ([> `DnsOrder ], dns_layer put_cap) Port.t = Port.v ~host "dnsOrder"

(* tools、webServer、connection、sessionProjections、systemPrompt、agentPresets、typert、commands、skills、events、settings 也能 read (得到服务本身, 载荷查询用). 同一个端口, 只读的那一面另起一个值:
   名字与标签相同, 能力是 read_cap. *)
let tools_view : ([> `Tools ], read_cap) Port.t = Port.v ~host "tools"
let webServer_view : ([> `WebServer ], read_cap) Port.t = Port.v ~host "webServer"
let connection_view : ([> `Connection ], read_cap) Port.t = Port.v ~host "connection"
let sessionProjections_view : ([> `SessionProjections ], read_cap) Port.t = Port.v ~host "sessionProjections"
let systemPrompt_view : ([> `SystemPrompt ], read_cap) Port.t = Port.v ~host "systemPrompt"
let agentPresets_view : ([> `AgentPresets ], read_cap) Port.t = Port.v ~host "agentPresets"
let typert_view : ([> `Typert ], read_cap) Port.t = Port.v ~host "typert"
let commands_view : ([> `Commands ], read_cap) Port.t = Port.v ~host "commands"
let skills_view : ([> `Skills ], read_cap) Port.t = Port.v ~host "skills"
let events_view : ([> `Events ], read_cap) Port.t = Port.v ~host "events"
let settings_view : ([> `Settings ], read_cap) Port.t = Port.v ~host "settings"

(* 作用域 agent: 实例是 agent/created 载荷里的 agent; restrict 落到它的 tools.restrict *)
let agent : agent Scope.t = Scope.v ~host ~ports:[ "restrict" ] ~mount:true "agent"
(* agent 能挂子插件 (edsl/PROTOTYPE.md 10.59): mount 进它的子插件跑在 agent 的上下文里 (agent.ctx.plugin) *)
let agent_mount : agent Scope.mount = Scope.mount agent
let restrict : (agent, restriction put_cap) Scope.port = Scope.port agent "restrict"

module Make (S : Sym.S) = struct
  open S

  let opt k = function Some v -> [ (k, v) ] | None -> []

  (* webServer: 路由 { kind?, path, handler }, 升级 { upgrade, handler }, 首页变换 { tapIndex } *)
  let route ?kind ~path ~handler () : web arg = shaped (opt "kind" kind @ [ ("path", path); ("handler", handler) ])
  let upgrade ~path ~handler : web arg = shaped [ ("upgrade", path); ("handler", handler) ]
  let tap_index f : web arg = shaped [ ("tapIndex", f) ]

  (* tools: { name, description, parameters, output, execute, presentCall?, when? } *)
  let tool ~name ~description ~parameters ~output ~execute ?present_call ?when_ () : tool arg =
    shaped
      ([ ("name", name); ("description", description); ("parameters", parameters); ("output", output);
         ("execute", execute) ]
      @ opt "presentCall" present_call @ opt "when" when_)

  (* tools: { name, define }, define 交出完整的工具定义的载荷 thunk *)
  let tool_def ~name ~define : tool arg = shaped [ ("name", name); ("define", define) ]

  (* skills: { provider } —— 全局层上的技能 provider (registerProvider 的参数) *)
  let skill_provider f : skill_provider arg = shaped [ ("provider", f) ]

  (* tools: { guard } *)
  let guard f : tool arg = shaped [ ("guard", f) ]

  (* agent.restrict: { deny, allow? } 或 { allow } *)
  let deny ?allow deny : restriction arg = shaped ([ ("deny", deny) ] @ opt "allow" allow)
  let allow allow : restriction arg = shaped [ ("allow", allow) ]

  (* dnsOrder: { set, prio? }, 值域 ipv4first ipv6first verbatim *)
  let dns_order ?prio (v : [ `Ipv4first | `Ipv6first | `Verbatim ]) : dns_layer arg =
    shaped
      (("set", str (match v with `Ipv4first -> "ipv4first" | `Ipv6first -> "ipv6first" | `Verbatim -> "verbatim"))
      :: (match prio with Some n -> [ ("prio", int n) ] | None -> []))

  (* commands: { name, description, handler, input? } *)
  let command ~name ~description ?input ~handler () : command arg =
    shaped ([ ("name", name); ("description", description) ] @ opt "input" input @ [ ("handler", handler) ])

  (* commands: { name, define }, define 交出完整的命令定义的载荷 thunk *)
  let command_def ~name ~define : command arg = shaped [ ("name", name); ("define", define) ]

  (* settings: { auto } —— 本条目的设置页策略 (settings.configure, 交条目的根 fiber) *)
  let settings_policy ~auto : settings_policy arg = shaped [ ("auto", auto) ]

  (* events: { event, handler, prepend?, global? } *)
  let listener ~event ~handler : listener arg = shaped [ ("event", event); ("handler", handler) ]
  let prepended ~event ~handler : listener arg = shaped [ ("event", event); ("handler", handler); ("prepend", bool true) ]

  (* global: 按作用域派发的事件, 根作用域上的监听器也收到 *)
  let global_listener ?(prepend = false) ~event ~handler () : listener arg =
    shaped ([ ("event", event); ("handler", handler) ] @ (if prepend then [ ("prepend", bool true) ] else []) @ [ ("global", bool true) ])

  (* connection: Fetch 路由 { path, methods, requestBody?, fetch } *)
  let fetch_route ~path ~methods ?request_body ~fetch () : fetch_route arg =
    shaped ([ ("path", path); ("methods", methods) ] @ opt "requestBody" request_body @ [ ("fetch", fetch) ])

  (* connection: RPC 通道 { channel, handler } (宿主经调用者的 webServer 登记 prefix 路由, 替它认证浏览器) *)
  let rpc_channel ~channel ~handler : fetch_route arg = shaped [ ("channel", channel); ("handler", handler) ]

  (* sessionProjections: { key, stateVersion, define, onHandle? }, define 是交出投影定义的载荷 thunk *)
  let projection ~key ~state_version ~define ?on_handle () : projection arg =
    shaped ([ ("key", key); ("stateVersion", int state_version); ("define", define) ] @ opt "onHandle" on_handle)

  (* systemPrompt: { name, define }, define 是交出段定义的载荷 thunk *)
  let section ~name ~define : section arg = shaped [ ("name", name); ("define", define) ]

  (* systemPrompt: { context, define }, 动态上下文 (systemPrompt.context), define 交出 { name, order, text } *)
  let context ~name ~define : section arg = shaped [ ("context", name); ("define", define) ]

  (* agentPresets: { id, define }, define 交出预设定义 (或它的 promise) 的载荷 thunk *)
  let preset ~id ~define : preset arg = shaped [ ("id", id); ("define", define) ]

  (* typert: { package, face, define }, define 交出完整贡献的载荷 thunk *)
  let typert_contribution ~package ~face ~define : typert_contribution arg =
    shaped [ ("package", package); ("face", face); ("define", define) ]

  (* hostServices: { name, define }, 给宿主的依赖者提供服务 name, 值由载荷 thunk 交出 *)
  let host_service ~name ~define : host_service arg = shaped [ ("name", name); ("define", define) ]
end
