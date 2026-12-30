(* sym.ml —— 插件 EDSL 的签名 (tagless final).

   与 Racket 版的不同在于纪律由类型保证:
   - 键带一个多态变体的幻影类型. 程序的类型 ('a, 'o, 'p) prog 记下可访问的键 'a (d ∪ p),
     可选依赖 'o, 可提供的键 'p. 插件把它们标注成闭的变体, 用到别的键就是类型错误.
   - 反应的程序的 'p 是 no_provide, 任何键都与它不合一, 所以反应中不能 provide.
   - 程序对 value 是参数化的: 插件写在 functor (S : S) 里, 拿不到 value 的表示, 检查不了操作结果
     (参数性).
   - 宿主端口 (../hosts/<宿主>.json) 是另一种键 ('k, 'cap) Port.t, 由宿主模块 (如 dsh.ml) 定义. 它不是
     Key.t, 所以不能 provide, 也不能用 read/put; 只能用 read_port (cap 为 read_cap 时) 与 put_port
     (cap 为 'sh put_cap 时, 值是宿主模块的构造子造出的 'sh arg, 字段符合端口的形状). 插件用 ?ports 与
     ?optional_ports 声明它用到的端口, 端口的 'k 与普通键共用 'a / 'o, 所以用到未声明的端口同样是类型错误.
   - 宿主的作用域 's Scope.t (交集生命期, edsl/PROTOTYPE.md 10.9): on_scoped 的反应子 fiber 依赖作用域的实例, 处理器
     收到一个见证 's here; 作用域端口 ('s, 'cap) Scope.port 只能经 put_scoped 用, 而 put_scoped 要这个见证, 所以
     作用域端口在反应之外用不了 (见证逃出闭包的情形同 bad/escape.ml). *)

module Key : sig
  type +'k t
  val v : string -> 'k t
  val name : 'k t -> string
end = struct
  type 'k t = string
  let v s = s
  let name s = s
end

(* 端口的能力: 只读, 或按形状 'sh put *)
type read_cap = Read_cap
type 'sh put_cap = Put_cap of 'sh

module Port : sig
  type (+'k, 'cap) t
  type +'k decl
  val v : host:string -> string -> ('k, 'cap) t   (* 只供宿主模块用 *)
  val name : (_, _) t -> string
  val decl : ('k, _) t -> 'k decl
  val decl_name : _ decl -> string
  val decl_host : _ decl -> string
end = struct
  type ('k, 'cap) t = { host : string; name : string }
  type 'k decl = { dhost : string; dname : string }
  let v ~host name = { host; name }
  let name p = p.name
  let decl p = { dhost = p.host; dname = p.name }
  let decl_name d = d.dname
  let decl_host d = d.dhost
end

module Scope : sig
  type 's t
  type ('s, 'cap) port
  (* 可挂子插件的能力 (edsl/PROTOTYPE.md 10.59): 只有端口表里标了 mount 的作用域给得出, mount 要它 *)
  type 's mount
  val v : host:string -> ports:string list -> ?mount:bool -> string -> 's t   (* 只供宿主模块用 *)
  val name : _ t -> string
  val host : _ t -> string
  val ports : _ t -> string list
  val port : 's t -> string -> ('s, 'cap) port
  val port_name : (_, _) port -> string
  val mount : 's t -> 's mount
end = struct
  type 's t = { host : string; name : string; ports : string list; mount : bool }
  type ('s, 'cap) port = string
  type 's mount = unit
  let v ~host ~ports ?(mount = false) name = { host; name; ports = List.sort compare ports; mount }
  let name s = s.name
  let host s = s.host
  let ports s = s.ports
  let port s p = if List.mem p s.ports then p else invalid_arg ("no port " ^ p ^ " in scope " ^ s.name)
  let port_name p = p
  let mount s = if s.mount then () else invalid_arg ("scope " ^ s.name ^ " cannot mount child plugins")
end

(* 插件的宿主: 由它声明的端口决定, 端口必须属于同一个宿主 *)
let host_of hosts =
  match List.sort_uniq compare hosts with
  | [] -> None
  | [ h ] -> Some h
  | hs -> invalid_arg ("ports of several hosts: " ^ String.concat " " hs)

type no_provide = [ `No_provide_in_reaction ]

(* 生成的目标平台 (edsl/PROTOTYPE.md 10.28, 同 Racket 版的 current-platform): gen.exe 在跑解释之前设好.
   平台是宿主层面的常量, 不是 value, 插件用普通的 OCaml 条件按它选语句、选进 plugins 列表的插件
   (Racket 版没有 if, 所以那边是 platform-case 与 #:platform). 输出里没有分支: 每个平台各得一张静态的图. *)
let platform = ref "linux"
let on_platform ps = List.mem !platform ps

(* 持久数据的声明 (edsl/PERSIST.md 3.1, 同 Racket 版的 #:data): 字段的名字与带类型的默认值, 或 Inherit (子插件读祖先根的数据) *)
module Data = struct
  type default = Int of int | Str of string | Bool of bool | Strs of string list | Ints of int list
  type decl = Inherit | Fields of (string * default) list
end

module type S = sig
  type ('a, 'o, 'p) prog
  type value
  type plugin

  val done_ : ('a, 'o, 'p) prog
  val fail : string -> ('a, 'o, 'p) prog
  val read : 'a Key.t -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  val read_opt : 'o Key.t -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  (* 外部读取 (errors/Async.v 的 EExt): 请求是值, 续延收到回答 *)
  val ext : value -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  (* 持续的外部读取 (edsl/PROTOTYPE.md 10.58, 同 Racket 版的 (x <- observe e)): 同 ext, 世界通知回答变了时重新问, 变了即重载 *)
  val observe : value -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  val put : 'a Key.t -> value -> ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog
  val provide : 'p Key.t -> value -> ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog
  val spawn : plugin -> ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog
  val on : string -> (value -> ('a, 'o, no_provide) prog) -> ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog
  (* 发出事件 (edsl/EDSL.md 第 18 节, 同 Racket 版的 (emit ev e)): 不对应 Prog 的构造子, 运行时在这一刻给出 Events.v 的
     emit_labels (一串 O-React), 程序接着走 *)
  val emit : string -> value -> ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog
  (* 续延收到资源句柄 (rt.js 的 handle), 只能交给载荷 *)
  val resource : string -> value list -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  (* 运行时的原语 (rt.js 的 prims, edsl/PRIMITIVES.md), 逆由运行时给出: 毫秒数, 回调 (通常是载荷闭包) *)
  val interval : value -> value -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  val timeout : value -> value -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  (* 长寿子进程: 命令, 参数列表, 可省的选项 (record: cwd, env, crash); 释放即终止整棵进程树; crash 为真时自己退出即所在
     fiber 外部失败 (edsl/PROTOTYPE.md 10.56) *)
  val process : ?opts:value -> value -> value -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  (* 调用期作用域: 句柄交给载荷, 载荷在调用期经它获取子进程与计时器; 释放即关闭, 逆序释放其中仍持有的项 *)
  val calls : (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  (* 单元格 (edsl/PARTS.md 第 3 节, 同 Racket 版的 cell 与 cell-set): read_late 展开出它们, 一般不直接写. cell 得到引用,
     ~of_ 给出时是那个引用归本 fiber 的视图; cell_set c v 往 c 放值, 释放即取回 *)
  val cell : ?of_:value -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  val cell_set : value -> value -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  (* 监听端口的 HTTP 服务器: 端口 (0 由系统选), 请求处理器, 可省的选项 (record: host); 异步获取, 端口被占即获取被拒 *)
  val listen : ?opts:value -> value -> value -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  (* 出站的 WebSocket 连接: URL, 可省的选项 (record: timeout 获取超时的毫秒数, reconnect 重连策略 (record: delay, tries),
     crash); 异步获取, 连上才算获取到 *)
  val connect : ?opts:value -> value -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  (* 文件监视器: 路径, 事件处理器, 可省的选项 (record: recursive); 路径不存在即获取被拒 *)
  val watch : ?opts:value -> value -> value -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  (* Worker 线程: 脚本路径 (相对 edsl/), 可省的选项 (record: data, limits, crash); 释放即 terminate, 连同线程里起的子进程 *)
  val worker : ?opts:value -> value -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  (* 裸 TCP 服务器: 端口 (0 由系统选), 连接处理器, 可省的选项 (record: host); 同 listen, 只是不经 HTTP *)
  val tcp : ?opts:value -> value -> value -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  (* 客户端原语 (edsl/PROTOTYPE.md 10.60, runtime/dom.js). 页面上的节点: 父选择器, 标签, 可省的选项 (record: attrs, text);
     释放即摘下, 句柄是元素 *)
  val dom_node : ?opts:value -> value -> value -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  (* 全局监听器: 目标 ("window" 或 "document"), 事件名, 处理器, 可省的选项 (record: capture, passive) *)
  val dom_listen : ?opts:value -> value -> value -> value -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  (* DOM 监视器 (MutationObserver): 选择器, 处理器, 可省的选项 (record: childList, attributes, characterData, subtree) *)
  val dom_watch : ?opts:value -> value -> value -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  val if_ : value -> ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog
  val seq : ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog
  (* 局部 catch (edsl/FREER.md 22, 同 Racket 版的 (try (s ...) (else h ...))): try_ body handler. body 中途失败 (fail 或操作失败) 时
     撤到 try 之前, 改走 handler; 两条都走完接着往下. 用了它的插件生成 freer 形式. 只在不提供、不导出的插件的启动程序里
     (分析器查); 外部失败 (ext 被拒等) 不接 *)
  val try_ : ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog
  (* 有界循环 (edsl/FREER.md 24, 同 Racket 版的 (loop (x e) #:max n s ...)): loop ~max e body 对列表 e 的每一项 x 走 body x,
     再接着往下. e 不是列表或长过 max 时程序失败. max 是正的整数常量, 启动程序因此仍然有界 *)
  val loop : max:int -> value -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  (* fiber 内的并发 (edsl/FREER.md 25, 同 Racket 版的 (par (s ...) (s ...) ...)): par [a; b; ...] 把至少两个分支交错着走,
     全走完再接着往下; 一个分支等外部回答时别的分支照走. 分支里绑定的名字出不了分支. 用了它的插件生成 freer 形式;
     只在不提供、不导出的插件的启动程序里 (分析器查), 分支里不能再写 try *)
  val par : ('a, 'o, 'p) prog list -> ('a, 'o, 'p) prog
  (* 加载中途等待 (edsl/FREER.md 26, 同 Racket 版的 (x <- await k)): 读可选键 k; k 不在时不失败, 停在这里等它出现.
     根上 (提供东西的、spawn 过的也是) 就地续上 (只撤碰过 k 的项), 别处整个重新加载. 用了它的插件生成 freer 形式; 不能写在 par 的分支里 *)
  val await : 'o Key.t -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog

  val str : string -> value
  val int : int -> value
  val bool : bool -> value
  val field : value -> string -> value
  val record : (string * value) list -> value
  val list : value list -> value
  val present : value -> value
  val js : string -> value list -> value
  val eq : value -> value -> value
  val not_ : value -> value

  (* 宿主端口 *)
  type 'sh arg
  val shaped : (string * value) list -> 'sh arg   (* 只供宿主模块的构造子用 *)
  val put_port : ('a, 'sh put_cap) Port.t -> 'sh arg -> ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog
  val read_port : ('a, read_cap) Port.t -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  val read_port_opt : ('o, read_cap) Port.t -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  (* 等可选的端口 (同 Racket 版对 #:optional 里的端口写 (x <- await k), edsl/FREER.md 第 26、31 节): 读法同 await *)
  val await_port : ('o, read_cap) Port.t -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  (* put 到可选的端口 (同 Racket 版对 #:optional 里的键 put): 生成的代码与 put_port 相同; 分析器要求它在
     if_ (present x) 的 then 分支里, x 由 read_port_opt 读的正是这个端口 (缺席时演算以 EUnresolved 失败) *)
  val put_port_opt : ('o, 'sh put_cap) Port.t -> 'sh arg -> ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog

  (* 宿主的作用域: on_scoped ev s of_ handler rest; of_ 由事件载荷算出作用域实例 *)
  type 's here
  val on_scoped :
    string -> 's Scope.t -> (value -> value) -> (value -> 's here -> ('a, 'o, no_provide) prog) ->
    ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog
  val put_scoped : 's here -> ('s, 'sh put_cap) Scope.port -> 'sh arg -> ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog
  (* 按作用域现有的实例集合维持子 fiber (edsl/PROTOTYPE.md 10.34): each_scoped s handler rest, handler 拿到实例 *)
  val each_scoped :
    's Scope.t -> (value -> 's here -> ('a, 'o, no_provide) prog) -> ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog
  (* 子 fiber 所在实例的条目的冻结值 (edsl/PROTOTYPE.md 10.49, 同 Racket 版的 (v <- entry)): 要见证 's here, 所以只能
     写在 on_scoped 与 each_scoped 的处理器里; 条目变了子 fiber 按新值重新加载 *)
  val entry : 's here -> (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  (* 把子插件挂在所在作用域实例的上下文里 (edsl/PROTOTYPE.md 10.59, 同 Racket 版的 (mount p)): 同 spawn, 另要见证 's here
     (只能写在 on_scoped 与 each_scoped 的处理器里) 与这个作用域的 's Scope.mount (只有标了 mount 的作用域给得出) *)
  val mount : 's here -> 's Scope.mount -> plugin -> ('a, 'o, 'p) prog -> ('a, 'o, 'p) prog

  (* 持久数据 (edsl/PERSIST.md, 同 Racket 版的 (x <- data) 与 (update-data [f e] ...)): data 读根这一段生命的数据;
     update_data 写即更新 (运行时按新数据重启根), 只在反应里: 类型上要求 no_provide (反应体的类型), 分析器另查 *)
  val data : (value -> ('a, 'o, 'p) prog) -> ('a, 'o, 'p) prog
  val update_data : (string * value) list -> ('a, 'o, no_provide) prog -> ('a, 'o, no_provide) prog

  (* inject 列表是 inject 的键接着 ports, optional 列表是 optional 的键接着 optional_ports *)
  (* ?host: 只用作用域、不用端口的插件要写明宿主; 写了就要与端口的宿主一致 *)
  (* 键卫生 (edsl/PROTOTYPE.md 10.18): provide 是私有的名字, export 是导出的名字与优先级; local 是私有依赖 (祖先私有地
     提供的名字), 与 inject 的键共用 'a *)
  val plugin :
    name:string -> ?host:string -> inject:'a Key.t list -> ?ports:'a Port.decl list -> ?local:'a Key.t list ->
    optional:'o Key.t list -> ?optional_ports:'o Port.decl list -> provide:'p Key.t list ->
    ?export:('p Key.t * int) list -> ?env:'p Key.t list -> ?data:Data.decl -> ?rewind:bool -> ?freer:bool -> ('a, 'o, 'p) prog -> plugin
  (* ?env: 依赖块的环境键, 接在 provide 与 export 之后 (只供 blocks.ml 用).
     ?freer (edsl/PRINCIPLES.md P8): 用了 try_、par、await 的插件要声明, 否则生成时 invalid_arg; ?rewind 也算声明了.
     ?rewind (edsl/FREER.md 21): 依赖换了提供者时只撤到不再碰它的地方, 再从那里续上. JS 生成 freer 形式的程序;
     可以与 provide、export 同用 (Ext/Rewind.v 2026-12-27 起, rt.js 与 fork 核心 +fork.12 跟上): 回卷不留提供, 依赖者先卸载;
     终止性 (Ext/RewindTerm.v) 对提供者也成立 *)
end

(* 与 Racket 版的 when 展开方式相同, 以便两边的 AST 逐字一致 *)
module Sugar (S : S) = struct
  open S
  let when_ c p = if_ c p done_
  let ( >> ) a b = seq a b
end

(* 生成名字的状态, 按渲染顺序 (从左到右, 深度优先) 分配 *)
type gen = { mutable vars : int; mutable labels : int }
let new_gen () = { vars = 0; labels = 0 }
let fresh_var g = g.vars <- g.vars + 1; Printf.sprintf "x%d" g.vars
let fresh_label g = g.labels <- g.labels + 1; Printf.sprintf "L%d" g.labels

let json_str s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter (function '"' -> Buffer.add_string b "\\\"" | '\\' -> Buffer.add_string b "\\\\"
                      | c -> Buffer.add_char b c) s;
  Buffer.add_char b '"';
  Buffer.contents b
