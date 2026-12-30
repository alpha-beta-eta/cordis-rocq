(* interp.ml —— 三个解释: 初始 AST, JS 生成, 静态分析. 输出格式与 Racket 版逐字相同. *)

open Sym

(* ------------------------------------------------------------------ *)
(* 解释 1: 初始 AST *)

type sx = A of string | S of string | I of int | B of bool | L of sx list

let rec sx_to_string = function
  | A a -> a
  | S s -> json_str s
  | I n -> string_of_int n
  | B b -> if b then "true" else "false"
  | L l -> "(" ^ String.concat " " (List.map sx_to_string l) ^ ")"

(* 插件声明: 键与端口的名字, 宿主由端口决定. 键卫生 (edsl/PROTOTYPE.md 10.18): provide 是私有的名字接着导出的名字,
   exports 是导出名与优先级, local 是私有依赖; ports 是 inject 与 optional 里的宿主端口 (只给链接期检查用). *)
type decl = { host : string option; inject : string list; local : string list; optional : string list;
              provide : string list; exports : (string * int) list; ports : string list; data : Data.decl option;
              rewind : bool; freer : bool }

let decl_names ?host ~inject ~ports ~local ~optional ~optional_ports ~provide ~export ~env ?data ?(rewind = false) ?(freer = false) () =
  let hosts = List.map Port.decl_host ports @ List.map Port.decl_host optional_ports in
  let host = host_of (match host with Some h -> h :: hosts | None -> hosts) in
  let exports = List.map (fun (k, n) -> (Key.name k, n)) export in
  let names l = List.map Key.name l in
  let dup what l =
    let rec go = function [] -> () | x :: r -> if List.mem x r then invalid_arg (what ^ " " ^ x ^ " twice") else go r in
    go l
  in
  dup "dependency" (names inject @ names local @ names optional);
  dup "provided name" (names provide @ List.map fst exports @ names env);
  { host;
    inject = names inject @ List.map Port.decl_name ports;
    local = names local;
    optional = names optional @ List.map Port.decl_name optional_ports;
    provide = names provide @ List.map fst exports @ names env;
    exports;
    ports = List.map Port.decl_name ports @ List.map Port.decl_name optional_ports;
    data; rewind; freer = freer || rewind }

(* 数据声明的渲染 (与 Racket 版的 data-sx、data-js 逐字相同) *)
let data_type = function
  | Data.Int _ -> "int" | Str _ -> "string" | Bool _ -> "bool" | Strs _ -> "list string" | Ints _ -> "list int"
let data_sx = function
  | Data.Inherit -> L [ A "data"; A "inherit" ]
  | Fields fs ->
    L (A "data" :: List.map (fun (f, d) ->
        let ty, v = match d with
          | Data.Int n -> A "int", I n | Str s -> A "string", S s | Bool b -> A "bool", B b
          | Strs l -> L [ A "list"; A "string" ], L (A "list" :: List.map (fun s -> S s) l)
          | Ints l -> L [ A "list"; A "int" ], L (A "list" :: List.map (fun n -> I n) l) in
        L [ S f; ty; v ]) fs)
let data_js = function
  | Data.Inherit -> "data: \"inherit\","
  | Fields fs ->
    let v = function
      | Data.Int n -> string_of_int n | Str s -> json_str s | Bool b -> if b then "true" else "false"
      | Strs l -> "[" ^ String.concat ", " (List.map json_str l) ^ "]"
      | Ints l -> "[" ^ String.concat ", " (List.map string_of_int l) ^ "]" in
    Printf.sprintf "data: {\"fields\": [%s]},"
      (String.concat ", " (List.map (fun (f, d) -> Printf.sprintf "[%s, %s, %s]" (json_str f) (json_str (data_type d)) (v d)) fs))

module Ast = struct
  type ('a, 'o, 'p) prog = gen -> sx
  type value = gen -> sx
  type 'sh arg = value
  type plugin = { name : string; d : decl; body : gen -> sx }

  let bind g k =
    let x = fresh_var g in
    let b = k (fun _ -> L [ A "var"; A x ]) g in
    (x, b)

  let done_ _ = L [ A "done" ]
  let fail m _ = L [ A "fail"; S m ]
  let read k kont g = let x, b = bind g kont in L [ A "read"; S (Key.name k); A x; b ]
  let read_opt k kont g = let x, b = bind g kont in L [ A "read?"; S (Key.name k); A x; b ]
  let ext e kont g = let e = e g in let x, b = bind g kont in L [ A "ext"; e; A x; b ]
  let observe e kont g = let e = e g in let x, b = bind g kont in L [ A "observe"; e; A x; b ]
  let put k e p g = let e = e g in let p = p g in L [ A "put"; S (Key.name k); e; p ]
  let provide k e p g = let e = e g in let p = p g in L [ A "provide"; S (Key.name k); e; p ]
  let spawn c p g = L [ A "spawn"; S c.name; p g ]
  let mount _ _ c p g = L [ A "mount"; S c.name; p g ]
  let on ev kont p g = let x, h = bind g kont in let p = p g in L [ A "on"; S ev; A x; h; p ]
  let emit ev e p g = let e = e g in let p = p g in L [ A "emit"; S ev; e; p ]
  let resource_ src args kont g =
    let args = List.map (fun a -> a g) args in
    let x, b = bind g kont in
    L [ A "resource"; src; L args; A x; b ]
  let resource path = resource_ (S path)
  let interval ms f = resource_ (A "interval") [ ms; f ]
  let timeout ms f = resource_ (A "timeout") [ ms; f ]
  let process ?opts cmd args = resource_ (A "process") (cmd :: args :: Option.to_list opts)
  let calls kont = resource_ (A "calls") [] kont
  let cell ?of_ = resource_ (A "cell") (Option.to_list of_)
  let cell_set c v = resource_ (A "cell-set") [ c; v ]
  let listen ?opts port h = resource_ (A "listen") (port :: h :: Option.to_list opts)
  let tcp ?opts port h = resource_ (A "tcp") (port :: h :: Option.to_list opts)
  let dom_node ?opts parent tag = resource_ (A "dom-node") (parent :: tag :: Option.to_list opts)
  let dom_listen ?opts target ev h = resource_ (A "dom-listen") (target :: ev :: h :: Option.to_list opts)
  let dom_watch ?opts sel h = resource_ (A "dom-watch") (sel :: h :: Option.to_list opts)
  let connect ?opts url = resource_ (A "connect") (url :: Option.to_list opts)
  let watch ?opts p h = resource_ (A "watch") (p :: h :: Option.to_list opts)
  let worker ?opts p = resource_ (A "worker") (p :: Option.to_list opts)
  let if_ c a b g = let c = c g in let a = a g in let b = b g in L [ A "if"; c; a; b ]
  let seq a b g = let a = a g in let b = b g in L [ A "seq"; a; b ]
  let try_ a b g = let a = a g in let b = b g in L [ A "try"; a; b ]
  let await k kont g = let x, b = bind g kont in L [ A "await"; S (Key.name k); A x; b ]
  let par bs g =
    if List.length bs < 2 then invalid_arg "par: at least two branches";
    L (A "par" :: List.map (fun b -> b g) bs)
  let loop ~max e kont g =
    if max < 1 then invalid_arg "loop: max must be positive";
    let e = e g in let x, b = bind g kont in L [ A "loop"; e; I max; A x; b ]
  let str s _ = L [ A "lit"; S s ]
  let int n _ = L [ A "lit"; I n ]
  let bool b _ = L [ A "lit"; B b ]
  let field e f g = L [ A "field"; e g; S f ]
  let record kvs g = L (A "record" :: List.map (fun (k, e) -> L [ S k; e g ]) kvs)
  let list es g = L (A "list" :: List.map (fun e -> e g) es)
  let present e g = L [ A "present"; e g ]
  let js path args g = L (A "js" :: S path :: List.map (fun a -> a g) args)
  let eq a b g = let a = a g in let b = b g in L [ A "eq"; a; b ]
  let not_ a g = L [ A "not"; a g ]

  let shaped = record
  let put_port k e p g = let e = e g in let p = p g in L [ A "put"; S (Port.name k); e; p ]
  let read_port k kont g = let x, b = bind g kont in L [ A "read"; S (Port.name k); A x; b ]
  let read_port_opt k kont g = let x, b = bind g kont in L [ A "read?"; S (Port.name k); A x; b ]
  let await_port k kont g = let x, b = bind g kont in L [ A "await"; S (Port.name k); A x; b ]
  let put_port_opt = put_port

  type 's here = unit
  let on_scoped ev sc of_ kont p g =
    let x = fresh_var g in
    let xr _ = L [ A "var"; A x ] in
    let sco = L [ A "scope"; S (Scope.name sc); of_ xr g; L (A "ports" :: List.map (fun s -> S s) (Scope.ports sc)) ] in
    let h = kont xr () g in
    let rest = p g in
    L [ A "on"; S ev; A x; sco; h; rest ]
  let each_scoped sc kont p g =
    let x = fresh_var g in
    let sco = L [ A "scope"; S (Scope.name sc); L (A "ports" :: List.map (fun s -> S s) (Scope.ports sc)) ] in
    let h = kont (fun _ -> L [ A "var"; A x ]) () g in
    let rest = p g in
    L [ A "each"; A x; sco; h; rest ]
  let put_scoped () k e p g = let e = e g in let p = p g in L [ A "put"; S (Scope.port_name k); e; p ]
  let entry () kont g = let x, b = bind g kont in L [ A "entry"; A x; b ]
  let data kont g = let x, b = bind g kont in L [ A "data"; A x; b ]
  let update_data kvs p g = let e = record kvs g in let p = p g in L [ A "update-data"; e; p ]

  let plugin ~name ?host ~inject ?(ports = []) ?(local = []) ~optional ?(optional_ports = []) ~provide ?(export = []) ?(env = []) ?data ?rewind ?freer body =
    { name; d = decl_names ?host ~inject ~ports ~local ~optional ~optional_ports ~provide ~export ~env ?data ?rewind ?freer (); body }

  let render p =
    sx_to_string
      (L ([ A "plugin"; S p.name ]
          @ (match p.d.host with Some h -> [ L [ A "host"; S h ] ] | None -> [])
          @ [ L (A "inject" :: List.map (fun s -> S s) p.d.inject);
           L (A "local" :: List.map (fun s -> S s) p.d.local);
           L (A "optional" :: List.map (fun s -> S s) p.d.optional);
           L (A "provide" :: List.map (fun s -> S s) p.d.provide);
           L (A "export" :: List.map (fun (s, n) -> L [ S s; I n ]) p.d.exports) ]
          @ (match p.d.data with Some d -> [ data_sx d ] | None -> [])
          @ (if p.d.rewind then [ L [ A "rewind" ] ] else [])
          @ [ p.body (new_gen ()) ]))
end

(* ------------------------------------------------------------------ *)
(* 解释 2: JS 生成 *)

let ln ind s = String.make (2 * ind) ' ' ^ s
let js_ident s = String.concat "$" (String.split_on_char '/' (String.map (fun c -> if c = '-' then '_' else c) s))
let js_array ss = "[" ^ String.concat ", " (List.map json_str ss) ^ "]"

(* 声明 rewind 的插件 (edsl/FREER.md 21) 生成 freer 形式: 每条指令是 return { op: 指令, next: (输出) => { 余下 } };,
   done 是 return { done: true };. 其余插件照旧生成生成器. 两种形式由 instr 统一产生 *)
let freer = ref false
(* 生成器形式的试渲染里见到 try_ 或 par: 插件改用 freer 形式重新生成 (render_plugin) *)
let saw_try = ref false
let done_stmt () = if !freer then "return { done: true };" else "return;"
(* 一条指令: x 是绑定输出的变量 (没有就不绑定), rest 是按缩进生成的余下程序 *)
let instr ind ?x op rest =
  if !freer then
    (ln ind (Printf.sprintf "return { op: %s, next: (%s) => {" op (Option.value x ~default:"")) :: rest (ind + 1))
    @ [ ln ind "} };" ]
  else
    ln ind (match x with Some x -> Printf.sprintf "const %s = yield %s;" x op | None -> Printf.sprintf "yield %s;" op)
    :: rest ind
(* 带处理器的指令 (on、each): head 是 I.on(…, 之前的部分, tail 是处理器之后的参数 *)
let handler ind head x h tail rest =
  if !freer then
    let hs = h (ind + 1) in
    let rs = rest (ind + 1) in
    (ln ind (Printf.sprintf "return { op: %s(%s) => {" head x) :: hs)
    @ (ln ind (Printf.sprintf "}%s), next: () => {" tail) :: rs) @ [ ln ind "} };" ]
  else
    let hs = h (ind + 1) in
    let rs = rest ind in
    (ln ind (Printf.sprintf "yield %sfunction* (%s) {" head x) :: hs)
    @ (ln ind (Printf.sprintf "}%s);" tail) :: rs)

module Js = struct
  type ('a, 'o, 'p) prog = gen -> int -> string -> string list
  type value = gen -> string
  type 'sh arg = value
  type plugin = { name : string; d : decl; body : gen -> int -> string -> string list }

  let done_ _ ind d = [ ln ind d ]
  let fail m _ ind _ =
    if !freer then [ ln ind (Printf.sprintf "return { op: I.fail(%s), next: null };" (json_str m)) ]
    else [ ln ind (Printf.sprintf "yield I.fail(%s);" (json_str m)); ln ind "return;" ]
  let read_gen op k kont g ind d =
    let x = fresh_var g in
    instr ind ~x (Printf.sprintf "I.%s(%s)" op (json_str k)) (fun ind -> kont (fun _ -> x) g ind d)
  let read k = read_gen "read" (Key.name k)
  let read_opt k = read_gen "readOpt" (Key.name k)
  let ext_gen op e kont g ind d =
    let x = fresh_var g in
    let op = Printf.sprintf "I.%s(%s)" op (e g) in
    instr ind ~x op (fun ind -> kont (fun _ -> x) g ind d)
  let ext e = ext_gen "ext" e
  let observe e = ext_gen "observe" e
  let put k e p g ind d =
    let op = Printf.sprintf "I.put(%s, %s)" (json_str (Key.name k)) (e g) in
    instr ind op (fun ind -> p g ind d)
  let provide k e p g ind d =
    let op = Printf.sprintf "I.provide(%s, %s)" (json_str (Key.name k)) (e g) in
    instr ind op (fun ind -> p g ind d)
  let spawn (c : plugin) p g ind d =
    instr ind (Printf.sprintf "I.spawn(%s)" (js_ident c.name)) (fun ind -> p g ind d)
  let mount _ _ (c : plugin) p g ind d =
    instr ind (Printf.sprintf "I.mount(%s)" (js_ident c.name)) (fun ind -> p g ind d)
  (* 处理器与余下程序按渲染顺序生成 (先处理器), 名字计数与生成器形式相同 *)
  let with_handler ind head x h tail p g d = handler ind head x h tail (fun i -> p g i d)
  let on ev kont p g ind d =
    let x = fresh_var g in
    let h i = kont (fun _ -> x) g i (done_stmt ()) in
    with_handler ind (Printf.sprintf "I.on(%s, " (json_str ev)) x h "" p g d
  let emit ev e p g ind d =
    let op = Printf.sprintf "I.emit(%s, %s)" (json_str ev) (e g) in
    instr ind op (fun ind -> p g ind d)
  (* src: 载荷模块 payload("路径") 或原语 prim("名字") *)
  let resource_ src args kont g ind d =
    let args = String.concat ", " (List.map (fun a -> a g) args) in
    let x = fresh_var g in
    instr ind ~x (Printf.sprintf "I.resource(%s, [%s])" src args) (fun ind -> kont (fun _ -> x) g ind d)
  let resource path = resource_ (Printf.sprintf "payload(%s)" (json_str path))
  let interval ms f = resource_ "prim(\"interval\")" [ ms; f ]
  let timeout ms f = resource_ "prim(\"timeout\")" [ ms; f ]
  let process ?opts cmd args = resource_ "prim(\"process\")" (cmd :: args :: Option.to_list opts)
  let calls kont = resource_ "prim(\"calls\")" [] kont
  let cell ?of_ = resource_ "prim(\"cell\")" (Option.to_list of_)
  let cell_set c v = resource_ "prim(\"cell-set\")" [ c; v ]
  let listen ?opts port h = resource_ "prim(\"listen\")" (port :: h :: Option.to_list opts)
  let tcp ?opts port h = resource_ "prim(\"tcp\")" (port :: h :: Option.to_list opts)
  let dom_node ?opts parent tag = resource_ "prim(\"dom-node\")" (parent :: tag :: Option.to_list opts)
  let dom_listen ?opts target ev h = resource_ "prim(\"dom-listen\")" (target :: ev :: h :: Option.to_list opts)
  let dom_watch ?opts sel h = resource_ "prim(\"dom-watch\")" (sel :: h :: Option.to_list opts)
  let connect ?opts url = resource_ "prim(\"connect\")" (url :: Option.to_list opts)
  let watch ?opts p h = resource_ "prim(\"watch\")" (p :: h :: Option.to_list opts)
  let worker ?opts p = resource_ "prim(\"worker\")" (p :: Option.to_list opts)
  let if_ c a b g ind d =
    let cs = c g in
    let a = a g (ind + 1) d in
    let b = b g (ind + 1) d in
    [ ln ind (Printf.sprintf "if (%s) {" cs) ] @ a @ [ ln ind "} else {" ] @ b @ [ ln ind "}" ]
  (* freer 形式里 break 跨不过续延的函数边界, a 之后的 b 写成一个局部函数, a 走完调它 *)
  let seq a b g ind d =
    let l = fresh_label g in
    if !freer then
      let a = a g ind (Printf.sprintf "return %s();" l) in
      let b = b g (ind + 1) d in
      [ ln ind (Printf.sprintf "const %s = () => {" l) ] @ b @ [ ln ind "};" ] @ a
    else
      let a = a g (ind + 1) (Printf.sprintf "break %s;" l) in
      let b = b g ind d in
      [ ln ind (l ^ ": {") ] @ a @ [ ln ind "}" ] @ b
  (* 有界循环: 先查 e 是长度至多 max 的列表 (否则程序失败). 生成器形式是 for ... of, 每一项走完 continue; freer 形式里
     continue 跨不过续延的函数边界, 写成按下标递归的局部函数 L(i), 每一项走完调 L(i + 1), 走到末尾接 d *)
  let loop ~max e kont g ind d =
    if max < 1 then invalid_arg "loop: max must be positive";
    let xs = fresh_var g in
    let l = fresh_label g in
    let i = fresh_var g in
    let x = fresh_var g in
    let es = e g in
    let bad = json_str (Printf.sprintf "loop: not a list of at most %d" max) in
    let check = [ ln ind (Printf.sprintf "const %s = %s;" xs es);
                  ln ind (Printf.sprintf "if (!(Array.isArray(%s) && %s.length <= %d)) {" xs xs max) ] in
    if !freer then
      check
      @ [ ln (ind + 1) (Printf.sprintf "return { op: I.fail(%s), next: null };" bad); ln ind "}";
          ln ind (Printf.sprintf "const %s = (%s) => {" l i);
          ln (ind + 1) (Printf.sprintf "if (%s === %s.length) {" i xs); ln (ind + 2) d; ln (ind + 1) "}";
          ln (ind + 1) (Printf.sprintf "const %s = %s[%s];" x xs i) ]
      @ kont (fun _ -> x) g (ind + 1) (Printf.sprintf "return %s(%s + 1);" l i)
      @ [ ln ind "};"; ln ind (Printf.sprintf "return %s(0);" l) ]
    else
      check
      @ [ ln (ind + 1) (Printf.sprintf "yield I.fail(%s);" bad); ln (ind + 1) "return;"; ln ind "}";
          ln ind (Printf.sprintf "for (const %s of %s) {" x xs) ]
      @ kont (fun _ -> x) g (ind + 1) "continue;"
      @ [ ln ind "}"; ln ind d ]
  (* 选择点 (rt.js 的 I.try、I.endTry): handler 是一个节点 (立即调用的函数交回它), 主体走完先交出 I.endTry() 再接 d.
     handler 先生成 (输出里在前) *)
  let try_ a b g ind d =
    if not !freer then (saw_try := true; [])
    else
      let hs = b g (ind + 1) d in
      let bs = a g (ind + 1) (Printf.sprintf "return { op: I.endTry(), next: () => { %s } };" d) in
      (ln ind "return { op: I.try((() => {" :: hs) @ (ln ind "})()), next: () => {" :: bs) @ [ ln ind "} };" ]
  (* 加载中途等待 (rt.js 的 I.await): 读法同 read; 生成器形式里见到它也改用 freer 形式 (就地续上要从节点重走) *)
  let await k kont g ind d = if not !freer then (saw_try := true; []) else read_gen "await" (Key.name k) kont g ind d
  (* 并发 (rt.js 的 I.par): 每个分支是一个节点 (立即调用的函数交回它), 走到 { done: true }; 全走完接 d *)
  let par bs g ind d =
    if List.length bs < 2 then invalid_arg "par: at least two branches";
    if not !freer then (saw_try := true; [])
    else
      let bs = List.map (fun b -> b g (ind + 1) (done_stmt ())) bs in
      let rec join = function
        | [] -> []
        | [ b ] -> b
        | b :: rest -> b @ (ln ind "})(), (() => {" :: join rest) in
      (ln ind "return { op: I.par([(() => {" :: join bs) @ [ ln ind "})()]), next: () => {"; ln (ind + 1) d; ln ind "} };" ]
  let str s _ = json_str s
  let int n _ = string_of_int n
  let bool b _ = if b then "true" else "false"
  let field e f g = Printf.sprintf "%s[%s]" (e g) (json_str f)
  let record kvs g =
    "{" ^ String.concat ", " (List.map (fun (k, e) -> Printf.sprintf "%s: %s" (json_str k) (e g)) kvs) ^ "}"
  let list es g = "[" ^ String.concat ", " (List.map (fun e -> e g) es) ^ "]"
  let present e g = Printf.sprintf "(%s != null)" (e g)
  let js path args g =
    Printf.sprintf "I.lazy(%s, [%s])" (json_str path) (String.concat ", " (List.map (fun a -> a g) args))
  let eq a b g = let a = a g in let b = b g in Printf.sprintf "(%s === %s)" a b
  let not_ a g = Printf.sprintf "(!%s)" (a g)

  let shaped = record
  let put_port k e p g ind d =
    let op = Printf.sprintf "I.put(%s, %s)" (json_str (Port.name k)) (e g) in
    instr ind op (fun ind -> p g ind d)
  let read_port k = read_gen "read" (Port.name k)
  let read_port_opt k = read_gen "readOpt" (Port.name k)
  let await_port k kont g ind d = if not !freer then (saw_try := true; []) else read_gen "await" (Port.name k) kont g ind d
  let put_port_opt = put_port

  type 's here = unit
  let on_scoped ev sc of_ kont p g ind d =
    let x = fresh_var g in
    let sco =
      Printf.sprintf "{\"name\": %s, \"of\": (%s) => %s, \"ports\": %s}" (json_str (Scope.name sc)) x
        (of_ (fun _ -> x) g) (js_array (Scope.ports sc))
    in
    let h i = kont (fun _ -> x) () g i (done_stmt ()) in
    with_handler ind (Printf.sprintf "I.on(%s, " (json_str ev)) x h (", " ^ sco) p g d
  let each_scoped sc kont p g ind d =
    let x = fresh_var g in
    let head = Printf.sprintf "I.each({\"name\": %s, \"ports\": %s}, " (json_str (Scope.name sc)) (js_array (Scope.ports sc)) in
    let h i = kont (fun _ -> x) () g i (done_stmt ()) in
    with_handler ind head x h "" p g d
  let put_scoped () k e p g ind d =
    let op = Printf.sprintf "I.put(%s, %s)" (json_str (Scope.port_name k)) (e g) in
    instr ind op (fun ind -> p g ind d)
  let entry () kont g ind d =
    let x = fresh_var g in
    instr ind ~x "I.entry()" (fun ind -> kont (fun _ -> x) g ind d)
  let data kont g ind d =
    let x = fresh_var g in
    instr ind ~x "I.data()" (fun ind -> kont (fun _ -> x) g ind d)
  let update_data kvs p g ind d =
    let op = Printf.sprintf "I.updateData(%s)" (record kvs g) in
    instr ind op (fun ind -> p g ind d)

  let plugin ~name ?host ~inject ?(ports = []) ?(local = []) ~optional ?(optional_ports = []) ~provide ?(export = []) ?(env = []) ?data ?rewind ?freer body =
    { name; d = decl_names ?host ~inject ~ports ~local ~optional ~optional_ports ~provide ~export ~env ?data ?rewind ?freer (); body }

  let render_plugin p =
    [ Printf.sprintf "const %s = {" (js_ident p.name);
      ln 1 (Printf.sprintf "name: %s," (json_str p.name)) ]
    @ (match p.d.host with Some h -> [ ln 1 (Printf.sprintf "host: %s," (json_str h)) ] | None -> [])
    @ [ ln 1 (Printf.sprintf "inject: %s," (js_array p.d.inject));
      ln 1 (Printf.sprintf "local: %s," (js_array p.d.local));
      ln 1 (Printf.sprintf "optional: %s," (js_array p.d.optional));
      ln 1 (Printf.sprintf "provide: %s," (js_array p.d.provide));
      ln 1 (Printf.sprintf "exports: {%s},"
              (String.concat ", " (List.map (fun (s, n) -> Printf.sprintf "%s: %d" (json_str s) n) p.d.exports))) ]
    @ (match p.d.data with Some dd -> [ ln 1 (data_js dd) ] | None -> [])
    @ (* 生成器形式先试一遍: 用了 try_ 的插件 (saw_try) 也生成 freer 形式 *)
    (saw_try := false;
     freer := p.d.rewind;
     let b = p.body (new_gen ()) 2 (done_stmt ()) in
     (* freer 形式要在头部声明 (edsl/PRINCIPLES.md P8): 同 Racket 版的 #:freer *)
     if !saw_try && not p.d.freer then
       invalid_arg ("plugin " ^ p.name ^ ": try_, par and await are freer forms; declare ~freer:true");
     let b = if !saw_try && not p.d.rewind then (freer := true; p.body (new_gen ()) 2 (done_stmt ())) else b in
     let fr = !freer in
     freer := false;
     (if p.d.rewind then [ ln 1 "freer: true,"; ln 1 "rewind: true,"; ln 1 "body: () => {" ]
      else if fr then [ ln 1 "freer: true,"; ln 1 "body: () => {" ]
      else [ ln 1 "body: function* () {" ])
     @ b)
    @ [ ln 1 "},"; "};"; "" ]

  let render_module ps =
    String.concat "\n"
      ([ "\"use strict\";"; "// generated by cordis-edsl; do not edit";
         "const { I, payload, prim } = require(\"../../runtime/rt.js\");" ]
       @ List.map (fun h -> Printf.sprintf "require(\"../../runtime/%s.js\");" h)
           (List.sort_uniq compare (List.filter_map (fun (p : plugin) -> p.d.host) ps))
       @ [ "" ]
       @ List.concat_map render_plugin ps
       @ [ Printf.sprintf "module.exports = { %s };"
             (String.concat ", " (List.map (fun (p : plugin) -> js_ident p.name) ps)); "" ])
end

(* ------------------------------------------------------------------ *)
(* 解释 3: 静态分析. 路径 = 事件列表 * 是否到达 done *)

(* 分析里的值: 字面量与 record 保留结构 (链接期看贡献的 name、public、prio), 其余不透明 *)
(* Aopt k: read? 读到的值 (k 是键名); Apresent k: present 作用在它上面. if_ (present x) 的 then 分支开头记一个 Present k,
   之后在那条路径上可以 put 到可选键 k (同 Racket 版) *)
type aval = Alit_s of string | Alit_i of int | Alit_b of bool | Arec of (string * aval) list | Alist of aval list | Aother
          | Aopt of string | Apresent of string

type ev =
  | Read of string | ReadOpt of string | Put of string * aval | Provide of string | Ext | Observe of aval | Present of string
  | Spawn of string | Mount of string | On of string * path list * string list | Resource of string | Entry | Emit of string
  | Data | UpdateData of string list | Try | Par of string list | Await of string
and path = ev list * bool

module Ana = struct
  type ('a, 'o, 'p) prog = path list
  type value = aval
  type 'sh arg = value
  type plugin = { name : string; d : decl; paths : path list }

  let prefix e ps = List.map (fun (es, d) -> (e :: es, d)) ps
  let done_ = [ ([], true) ]
  let fail _ = [ ([], false) ]
  let read k kont = prefix (Read (Key.name k)) (kont Aother)
  let read_opt k kont = prefix (ReadOpt (Key.name k)) (kont (Aopt (Key.name k)))
  (* 外部读取: 回答取符号值 (对任意世界), 另加一条拒绝即失败的路径 *)
  let ext _ kont = prefix Ext (kont Aother) @ [ ([ Ext ], false) ]
  (* 分析里同 ext, 另记下请求 (I3 的检查看它) *)
  let observe e kont = prefix (Observe e) (kont Aother) @ [ ([ Observe e ], false) ]
  let put k e p = prefix (Put (Key.name k, e)) p
  let provide k _ p = prefix (Provide (Key.name k)) p
  let spawn (c : plugin) p = prefix (Spawn c.name) p
  (* mount 记作 Mount: 秩、报告行里的 spawn= 与 spawn 一样算; 链接期的 kSub 与私有依赖不经它 (同 Racket 版) *)
  let mount _ _ (c : plugin) p = prefix (Mount c.name) p
  let on ev kont p = prefix (On (ev, kont Aother, [])) p
  let emit ev _ p = prefix (Emit ev) p
  let resource path _ kont = prefix (Resource path) (kont Aother)
  let interval _ _ kont = prefix (Resource "interval") (kont Aother)
  let timeout _ _ kont = prefix (Resource "timeout") (kont Aother)
  let process ?opts:_ _ _ kont = prefix (Resource "process") (kont Aother)
  let calls kont = prefix (Resource "calls") (kont Aother)
  let cell ?of_:_ kont = prefix (Resource "cell") (kont Aother)
  let cell_set _ _ kont = prefix (Resource "cell-set") (kont Aother)
  let listen ?opts:_ _ _ kont = prefix (Resource "listen") (kont Aother)
  let tcp ?opts:_ _ _ kont = prefix (Resource "tcp") (kont Aother)
  let dom_node ?opts:_ _ _ kont = prefix (Resource "dom-node") (kont Aother)
  let dom_listen ?opts:_ _ _ _ kont = prefix (Resource "dom-listen") (kont Aother)
  let dom_watch ?opts:_ _ _ kont = prefix (Resource "dom-watch") (kont Aother)
  let connect ?opts:_ _ kont = prefix (Resource "connect") (kont Aother)
  let watch ?opts:_ _ _ kont = prefix (Resource "watch") (kont Aother)
  let worker ?opts:_ _ kont = prefix (Resource "worker") (kont Aother)
  let if_ c a b = match c with Apresent k -> prefix (Present k) a @ b | _ -> a @ b
  (* try: 主体与 handler 的路径都列出 (主体失败的路径也查声明), 开头记一个 Try *)
  let try_ a b = prefix Try (a @ b)
  (* 有界循环: 值不是列表的失败路径, 零次, 每条到末尾的体路径重复 max 次 (循环里 provide 于是被"提供两次"查到),
     体里失败的路径照原样 *)
  let loop ~max _ kont =
    ([], false) :: ([], true)
    :: List.map (fun (es, d) -> if d then (List.concat (List.init max (fun _ -> es)), true) else (es, false)) (kont Aother)
  let seq a b =
    List.concat_map (fun (ea, da) -> if da then List.map (fun (eb, db) -> (ea @ eb, db)) b
                                     else [ (ea, da) ]) a
  (* par: 各分支的路径依次接起来 (检查只看一条路径上有什么, 不看次序), 开头记一个 Par, 带上分支里写了的 try、await *)
  let par bs =
    let has f = List.exists (List.exists (fun (es, _) -> List.exists f es)) bs in
    let bad = (if has (( = ) Try) then [ "try" ] else []) @ (if has (function Await _ -> true | _ -> false) then [ "await" ] else []) in
    prefix (Par bad) (List.fold_left seq done_ bs)
  let await k kont = prefix (Await (Key.name k)) (kont Aother)
  let str s = Alit_s s let int n = Alit_i n let bool b = Alit_b b
  let field _ _ = Aother let record kvs = Arec kvs let list es = Alist es
  let present = function Aopt k -> Apresent k | _ -> Aother
  let js _ _ = Aother let eq _ _ = Aother let not_ _ = Aother

  (* 端口的值也保留结构: I3 的检查看往 tools 登记的工具名 (端口不查贡献字段, 见 analyze) *)
  let shaped kvs = Arec kvs
  let put_port k e p = prefix (Put (Port.name k, e)) p
  let read_port k kont = prefix (Read (Port.name k)) (kont Aother)
  let read_port_opt k kont = prefix (ReadOpt (Port.name k)) (kont (Aopt (Port.name k)))
  let await_port k kont = prefix (Await (Port.name k)) (kont Aother)
  let put_port_opt = put_port

  type 's here = unit
  let on_scoped ev sc _ kont p = prefix (On (ev, kont Aother (), Scope.ports sc)) p
  let each_scoped sc kont p = prefix (On ("", kont Aother (), Scope.ports sc)) p
  let put_scoped () k _ p = prefix (Put (Scope.port_name k, Aother)) p
  (* 条目键是子 fiber 的依赖, 不是插件声明的键: 不查声明, 只记下这一步 *)
  let entry () kont = prefix Entry (kont Aother)
  let data kont = prefix Data (kont Aother)
  let update_data kvs p = prefix (UpdateData (List.map fst kvs)) p

  let plugin ~name ?host ~inject ?(ports = []) ?(local = []) ~optional ?(optional_ports = []) ~provide ?(export = []) ?(env = []) ?data ?rewind ?freer paths =
    { name; d = decl_names ?host ~inject ~ports ~local ~optional ~optional_ports ~provide ~export ~env ?data ?rewind ?freer (); paths }

  let uniq_sorted l = List.sort_uniq compare l

  (* 返回 (报告行, 错误, spawn 的名字) *)
  let analyze p =
    let errors = ref [] and seen = Hashtbl.create 8 in
    let err s = errors := s :: !errors in
    let see kind k = Hashtbl.replace seen kind (k :: (try Hashtbl.find seen kind with Not_found -> [])) in
    let mem k l = List.mem k l in
    (* scoped: 当前反应的作用域端口 (可以 put, 不必声明) *)
    (* 启动路径上, 对自己提供的键 (不是依赖) 的读写要在同一路径上的 provide 之后 (theories/ProvCheck.v 的 ProvOK) *)
    (* put 到可选键 k 只能在同一路径上先有 Present k 之后 *)
    let rec walk reacting scoped (es, _) =
      let provided = ref [] and present = ref [] in
      let own k =
        if (not reacting) && mem k p.d.provide && not (mem k (p.d.inject @ p.d.local)) && not (mem k !provided)
        then err ("use of " ^ k ^ " before provide")
      in
      List.iter
        (function
          | Read k -> see "read" k; own k; if not (mem k (p.d.inject @ p.d.local @ p.d.provide)) then err ("undeclared key " ^ k)
          | ReadOpt k -> see "read?" k; if not (mem k p.d.optional) then err ("undeclared optional key " ^ k)
          (* 加载中途等待 (edsl/FREER.md 26): 等的是可选键 *)
          | Await k -> see "read?" k; if not (mem k p.d.optional) then err ("undeclared optional key " ^ k)
          | Present k -> present := k :: !present
          | Put (k, e) ->
              see "put" k; own k;
              (* 贡献键 (edsl/PROTOTYPE.md 10.19, 同 Racket 版展开期的 contrib-check!): 对 EDSL 键 put 的 record 字面量, tag 由运行时填,
                 不能写; name 是字符串, public 是布尔, prio 是非负整数 (写成字面量时查, 不是字面量的由运行时查). 端口与作用域
                 端口的值由形状管, 这里不查 *)
              (match e with
               | Arec kvs when not (mem k (p.d.ports @ scoped)) ->
                   List.iter
                     (fun (f, v) ->
                       match (f, v) with
                       | "tag", _ -> err ("contribution to " ^ k ^ " carries tag")
                       | "name", (Alit_i _ | Alit_b _) -> err ("contribution to " ^ k ^ ": name is not a string")
                       | "public", (Alit_s _ | Alit_i _) -> err ("contribution to " ^ k ^ ": public is not a boolean")
                       | "prio", (Alit_s _ | Alit_b _) -> err ("contribution to " ^ k ^ ": prio is not a non-negative integer")
                       | "prio", Alit_i n when n < 0 -> err ("contribution to " ^ k ^ ": prio is not a non-negative integer")
                       | _ -> ())
                     kvs
               | _ -> ());
              if mem k (p.d.inject @ p.d.local @ p.d.provide @ scoped) then ()
              else if mem k p.d.optional then (if not (mem k !present) then err ("put to optional key " ^ k ^ " outside a presence test"))
              else err ("undeclared key " ^ k)
          | Provide k ->
              see "provide" k;
              provided := k :: !provided;
              if reacting then err ("provide in reaction " ^ k);
              if not (mem k p.d.provide) then err ("undeclared provide " ^ k)
          | Spawn n | Mount n -> see "spawn" n
          (* 局部 catch (edsl/FREER.md 22): 哪里都能写 (Ext/Catch.v 2026-12-27 起, rt.js 与 fork 在提供者、反应、spawn 过的插件里都接) *)
          | Try -> ()
          (* 并发 (edsl/FREER.md 25): rt.js 与 fork 的包在每个 fiber 上交错 (提供者、反应都可以写) *)
          | Par bad -> List.iter (fun f -> err (f ^ " inside a par branch")) bad
          | Ext | Observe _ -> ()
          | Resource _ | Entry | Emit _ -> ()
          (* 持久数据 (edsl/PERSIST.md, 同 Racket 版) *)
          | Data -> if p.d.data = None then err "data without a data declaration"
          | UpdateData fs ->
            if not reacting then err "update-data outside a reaction";
            (match p.d.data with
             | None -> err "update-data without a data declaration"
             | Some (Fields ds) -> List.iter (fun f -> if not (List.mem_assoc f ds) then err ("update-data of undeclared field " ^ f)) fs
             | Some Inherit -> ())
          | On (_, hs, ports) -> List.iter (walk true ports) hs)
        es
    in
    List.iter (walk false []) p.paths;
    (* I3 不自反馈 (同 Racket 版的 live-check!): #:live 地读工具表的 fiber, 回答不能含它自己与它的反应往 tools 登记的工具 *)
    let fld r f = match r with Arec kvs -> List.assoc_opt f kvs | _ -> None in
    let rec tool_names ps =
      List.concat_map
        (fun (es, _) ->
          List.concat_map
            (function
              | Put ("tools", (Arec _ as e)) -> (match fld e "name" with Some n -> [ n ] | None -> [])
              | Put ("tools", _) -> [ Aother ]
              | On (_, hs, _) -> tool_names hs
              | _ -> [])
            es)
        ps
    in
    let rec live_check ps =
      let ns = tool_names ps in
      List.iter
        (fun (es, _) ->
          List.iter
            (function
              | Observe rq when fld rq "kind" = Some (Alit_s "tools") ->
                  let pf = fld rq "prefix" in
                  List.iter
                    (fun n ->
                      match (n, pf) with
                      | Alit_s s, None -> err ("live read of tools covers own tool " ^ s)
                      | Alit_s s, Some (Alit_s p) ->
                          if String.length s >= String.length p && String.sub s 0 (String.length p) = p then
                            err ("live read of tools covers own tool " ^ s)
                      | _ -> err "live read of tools: cannot tell whether own tools are excluded")
                    ns
              | On (_, hs, _) -> live_check hs
              | _ -> ())
            es)
        ps
    in
    live_check p.paths;
    List.iter
      (fun (es, d) ->
        if d then
          let provided = List.filter_map (function Provide k -> Some k | _ -> None) es in
          List.iter
            (fun k ->
              let n = List.length (List.filter (( = ) k) provided) in
              if n = 0 then err ("a path to done misses provide " ^ k)
              else if n > 1 then err ("a path to done provides " ^ k ^ " twice"))
            p.d.provide)
      p.paths;
    let errs = uniq_sorted !errors in
    let keys kind = uniq_sorted (try Hashtbl.find seen kind with Not_found -> []) in
    let lst kind = "(" ^ String.concat " " (keys kind) ^ ")" in
    let maxlen = List.fold_left (fun m (es, _) -> max m (List.length (List.filter (function Present _ -> false | _ -> true) es))) 0 p.paths in
    let line =
      Printf.sprintf "%s: paths=%d maxlen=%d read=%s read?=%s put=%s provide=%s spawn=%s %s"
        p.name (List.length p.paths) maxlen (lst "read") (lst "read?") (lst "put")
        (lst "provide") (lst "spawn")
        (if errs = [] then "OK" else "ERRORS: " ^ String.concat "; " errs)
    in
    (line, errs, keys "spawn")

  (* 链接期 (与 Racket 版的 link-check 逐行相同, 见那里的注释): 有秩 (名字的边只从导出者出发), 私有依赖有祖先,
     kSub, 导出名的多个导出者作为诊断 *)
  (* 经过否定的环 (edsl/PROTOTYPE.md 10.51): 与 Racket 版 (sym.rkt 的 unstratified) 同一个算法、同样的次序与写法 *)
  type guard = Gtrue | Ghas of string * bool | Gnot of guard | Gand of guard list | Gor of guard list

  let rec guard_of = function
    | Alit_b true -> Some Gtrue
    | Alit_s s -> Some (Ghas (s, true))
    | Arec kvs -> (
        let ks = List.map fst kvs in
        let f k = List.assoc k kvs in
        if List.mem "has" ks then
          match f "has" with
          | Alit_s n when List.for_all (fun k -> k = "has" || k = "public") ks -> (
              if not (List.mem "public" ks) then Some (Ghas (n, true))
              else match f "public" with Alit_b b -> Some (Ghas (n, b)) | _ -> None)
          | _ -> None
        else
          match ks with
          | [ "not" ] -> Option.map (fun g -> Gnot g) (guard_of (f "not"))
          | [ ("all" | "any") as w ] -> (
              match f w with
              | Alist es ->
                  let gs = List.map guard_of es in
                  if List.for_all Option.is_some gs then
                    let gs = List.map Option.get gs in
                    Some (if w = "all" then Gand gs else Gor gs)
                  else None
              | _ -> None)
          | _ -> None)
    | _ -> None

  let private_node n p = Printf.sprintf "%s (in %s)" n p

  let rec guard_atoms p neg = function
    | Gtrue -> []
    | Ghas (n, pub) -> [ ((if pub then n else private_node n p), neg) ]
    | Gnot g -> guard_atoms p (not neg) g
    | Gand gs | Gor gs -> List.concat_map (guard_atoms p neg) gs

  and guard_public_names = function
    | Gtrue -> []
    | Ghas (n, pub) -> if pub then [ n ] else []
    | Gnot g -> guard_public_names g
    | Gand gs | Gor gs -> List.concat_map guard_public_names gs

  (* 静态可见的贡献: (键, 节点, 插件, 原子, 守卫里的公开名, 私有?) *)
  and static_contribs ps =
    let dedup l = List.fold_left (fun acc x -> if List.mem x acc then acc else acc @ [ x ]) [] l in
      dedup
        (List.concat_map
           (fun p ->
             let out = ref [] in
             let rec walk scoped (es, _) =
               List.iter
                 (function
                   | Put (k, Arec kvs) when (not (List.mem k p.d.ports)) && not (List.mem k scoped) -> (
                       let fld f = List.assoc_opt f kvs in
                       let pub = match fld "public" with None -> Some false | Some (Alit_b b) -> Some b | Some _ -> None in
                       match (fld "name", pub) with
                       | Some (Alit_s nm), Some pub ->
                           let node = if pub then nm else private_node nm p.name in
                           let g = match fld "when" with None -> None | Some w -> guard_of w in
                           let atoms = match g with Some g -> guard_atoms p.name false g | None -> [] in
                           let pubs = match g with Some g -> uniq_sorted (guard_public_names g) | None -> [] in
                           out := (k, node, p.name, atoms, pubs, not pub) :: !out
                       | _ -> ())
                   | On (_, hs, ports) -> List.iter (walk ports) hs
                   | _ -> ())
                 es
             in
             List.iter (walk []) p.paths;
             !out)
           ps)

  and unstratified ps =
    let dedup l = List.fold_left (fun acc x -> if List.mem x acc then acc else acc @ [ x ]) [] l in
    let cs = dedup (List.map (fun (k, n, p, a, _, _) -> (k, n, p, a)) (static_contribs ps)) in
    List.concat_map
      (fun k -> unstratified_key k (List.filter (fun (k', _, _, _) -> k' = k) cs))
      (uniq_sorted (List.map (fun (k, _, _, _) -> k) cs))

  and unstratified_key k cs =
    let nodes =
      uniq_sorted (List.map (fun (_, n, _, _) -> n) cs @ List.concat_map (fun (_, _, _, a) -> List.map fst a) cs)
    in
    let big = List.length nodes + 1 in
    let get r n = Option.value ~default:0 (List.assoc_opt n r) in
    let set r n v = (n, v) :: List.remove_assoc n r in
    let rec fix r =
      let r2 =
        List.fold_left
          (fun r2 (_, n, _, atoms) ->
            set r2 n (min big (List.fold_left (fun m (a, neg) -> max m (get r a + if neg then 1 else 0)) (get r2 n) atoms)))
          [] cs
      in
      if List.for_all (fun n -> get r n = get r2 n) nodes then r2 else fix r2
    in
    let rank = fix [] in
    let bad = List.filter (fun n -> get rank n = big) nodes in
    let edges = dedup_edges (List.concat_map (fun (_, n, _, atoms) -> List.map (fun (a, neg) -> (n, a, neg)) atoms) cs) in
    let succ u = uniq_sorted (List.filter_map (fun (a, b, _) -> if a = u then Some b else None) edges) in
    let neg u v = List.mem (u, v, true) edges in
    (* 从 v 到 u 的最短路 (BFS, 邻接按名字的次序) *)
    let path v u =
      let rec loop frontier parent =
        if List.mem_assoc u parent then
          let rec back n acc = match List.assoc n parent with None -> n :: acc | Some m -> back m (n :: acc) in
          Some (back u [])
        else if frontier = [] then None
        else
          let next, parent =
            List.fold_left
              (fun (next, par) n ->
                List.fold_left
                  (fun (next, par) m -> if List.mem_assoc m par then (next, par) else (m :: next, (m, Some n) :: par))
                  (next, par) (succ n))
              ([], parent) frontier
          in
          loop (List.rev next) parent
      in
      loop [ v ] [ (v, None) ]
    in
    let negs = List.sort compare (List.filter (fun (_, _, n) -> n) edges) in
    let cycles =
      List.rev
        (List.fold_left
           (fun acc (u, v, _) ->
             let covered = List.concat acc in
             if List.mem u bad && not (List.mem u covered) then
               match path v u with Some pa -> (u :: pa) :: acc | None -> acc
             else acc)
           [] negs)
    in
    let covered = List.concat cycles in
    List.map
      (fun cyc ->
        let on_cycle = cyc in
        let rec arrows = function
          | a :: (b :: _ as rest) -> (if neg a b then " -not-> " else " -> ") ^ b ^ arrows rest
          | _ -> ""
        in
        let shown = List.hd cyc ^ arrows cyc in
        let by = uniq_sorted (List.filter_map (fun (_, n, p, _) -> if List.mem n on_cycle then Some p else None) cs) in
        let also =
          List.filter
            (fun n -> (not (List.mem n covered)) && List.exists (fun t -> path n t <> None) on_cycle)
            bad
        in
        Printf.sprintf "unstratified %s: %s (by %s)%s" k shown (String.concat ", " by)
          (if also = [] then "" else Printf.sprintf " (also: %s)" (String.concat ", " also)))
      cycles

  and dedup_edges l = List.sort_uniq compare l

  (* 私有名的条件只提私有名 (CONTRIB.md 第 4 节的 GuardsOwn): 与 Racket 版 (sym.rkt 的 guard-public) 相同 *)
  and guard_public ps =
    let cs = List.filter (fun (_, _, _, _, pubs, priv) -> priv && pubs <> []) (static_contribs ps) in
    List.map
      (fun (k, n) ->
        let names =
          uniq_sorted (List.concat_map (fun (k', n', _, _, pubs, _) -> if (k', n') = (k, n) then pubs else []) cs)
        in
        Printf.sprintf "guard-public %s: %s has %s" k n (String.concat ", " names))
      (uniq_sorted (List.map (fun (k, n, _, _, _, _) -> (k, n)) cs))

  let link_check ps =
    let by_name n = List.find_opt (fun p -> p.name = n) ps in
    let spawns p = let _, _, s = analyze p in s in
    let exported p = List.map fst p.d.exports in
    let private_ p = List.filter (fun k -> not (List.mem k (exported p))) p.d.provide in
    let globals q = List.filter (fun k -> not (List.mem k q.d.ports)) (q.d.inject @ q.d.optional) in
    let succ p =
      uniq_sorted
        (List.filter_map
           (fun q -> if List.exists (fun k -> List.mem k (globals q)) (exported p) then Some q.name else None)
           ps
        @ spawns p)
    in
    let parents q = uniq_sorted (List.filter_map (fun p -> if List.mem q.name (spawns p) then Some p.name else None) ps) in
    (* 挂进作用域实例上下文的边与普通 spawn 的边分开 (同 Racket 版的 link-check) *)
    let edges p =
      let sp = ref [] and mt = ref [] in
      let rec walk (es, _) =
        List.iter (function Spawn n -> sp := n :: !sp | Mount n -> mt := n :: !mt | On (_, hs, _) -> List.iter walk hs | _ -> ()) es
      in
      List.iter walk p.paths;
      (uniq_sorted !sp, uniq_sorted !mt)
    in
    let plain p = fst (edges p) and mounts p = snd (edges p) in
    let rec local_ok q x seen =
      let ps' = parents q in
      ps' <> []
      && List.for_all
           (fun pn ->
             match by_name pn with
             | None -> false
             | Some p ->
                 (not (List.mem q.name (mounts p)))
                 && (List.mem x (private_ p) || ((not (List.mem pn seen)) && local_ok p x (pn :: seen))))
           ps'
    in
    let sorted = List.sort (fun a b -> compare a.name b.name) ps in
    let local_errors =
      List.concat_map
        (fun q ->
          List.filter_map
            (fun x ->
              if local_ok q x [] then None
              else Some (Printf.sprintf "local %s of %s: not provided privately by an ancestor on every spawn path" x q.name))
            q.d.local)
        sorted
    in
    let absent_errors =
      List.concat_map
        (fun p ->
          List.filter_map
            (fun cn ->
              match by_name cn with
              | None -> Some (Printf.sprintf "spawn %s of %s: not generated for this platform" cn p.name)
              | Some _ -> None)
            (spawns p))
        sorted
    in
    let ksub_errors =
      List.concat_map
        (fun p ->
          List.concat_map
            (fun cn ->
              match by_name cn with
              | None -> []
              | Some c ->
                  List.filter_map
                    (fun x ->
                      if List.mem x (p.d.inject @ p.d.optional) then None
                      else Some (Printf.sprintf "ksub %s: parent %s does not declare exported %s" cn p.name x))
                    (globals c))
            (plain p))
        sorted
    in
    let rank = Hashtbl.create 8 and cycle = ref None in
    let rec take_until n = function [] -> [] | m :: r -> if m = n then [] else m :: take_until n r in
    let rec visit n stack =
      if List.mem n stack then begin
        if !cycle = None then cycle := Some ((n :: List.rev (take_until n stack)) @ [ n ]);
        0
      end
      else
        match Hashtbl.find_opt rank n with
        | Some r -> r
        | None ->
            let r =
              match by_name n with
              | None -> 0
              | Some p -> List.fold_left (fun r m -> max r (1 + visit m (n :: stack))) 0 (succ p)
            in
            Hashtbl.replace rank n r;
            r
    in
    List.iter (fun p -> ignore (visit p.name [])) ps;
    let h = Hashtbl.fold (fun _ r m -> max r m) rank 0 in
    let shared =
      List.filter_map
        (fun k ->
          let owners =
            List.sort (fun (a, _) (b, _) -> compare a b)
              (List.filter_map (fun p -> Option.map (fun n -> (p.name, n)) (List.assoc_opt k p.d.exports)) ps)
          in
          if List.length owners <= 1 then None
          else
            let top = List.fold_left (fun m (_, n) -> max m n) min_int owners in
            let tie = List.length (List.filter (fun (_, n) -> n = top) owners) > 1 in
            Some (Printf.sprintf "export %s: %s%s" k
                    (String.concat ", " (List.map (fun (o, n) -> Printf.sprintf "%s %d" o n) owners))
                    (if tie then " (tie at top priority)" else "")))
        (uniq_sorted (List.concat_map exported ps))
    in
    (* 贡献键: 同一个公开名有多个插件贡献时列出来 (与 Racket 版的 public-shared 相同, 含排序与 ? 的写法) *)
    let contribs p =
      let out = ref [] in
      let rec walk scoped (es, _) =
        List.iter
          (function
            | Put (k, Arec kvs) when (not (List.mem k p.d.ports)) && not (List.mem k scoped) -> (
                let lit f = List.assoc_opt f kvs in
                match (lit "name", lit "public") with
                | Some (Alit_s nm), Some (Alit_b true) ->
                    let pr = match lit "prio" with None -> Some 0 | Some (Alit_i n) -> Some n | Some _ -> None in
                    if not (List.mem (k, nm, pr) !out) then out := !out @ [ (k, nm, pr) ]
                | _ -> ())
            | On (_, hs, ports) -> List.iter (walk ports) hs
            | _ -> ())
          es
      in
      List.iter (walk []) p.paths;
      !out
    in
    let all_contribs = List.concat_map (fun p -> List.map (fun (k, nm, pr) -> (p.name, k, nm, pr)) (contribs p)) ps in
    let prio_key = function Some n -> string_of_int n | None -> "#f" in
    let public_shared =
      List.filter_map
        (fun (k, nm) ->
          let owners =
            List.sort_uniq
              (fun (a, pa) (b, pb) -> compare (a ^ " " ^ prio_key pa) (b ^ " " ^ prio_key pb))
              (List.filter_map (fun (o, k', nm', pr) -> if k' = k && nm' = nm then Some (o, pr) else None) all_contribs)
          in
          if List.length (uniq_sorted (List.map fst owners)) <= 1 then None
          else
            let known = List.filter_map snd owners in
            let tie =
              known <> [] && List.length known = List.length owners
              && (let top = List.fold_left max min_int known in List.length (List.filter (( = ) top) known) > 1)
            in
            Some (Printf.sprintf "contrib %s %s (public): %s%s" k nm
                    (String.concat ", " (List.map (fun (o, pr) -> o ^ " " ^ (match pr with Some n -> string_of_int n | None -> "?")) owners))
                    (if tie then " (tie at top priority)" else "")))
        (uniq_sorted (List.map (fun (_, k, nm, _) -> (k, nm)) all_contribs))
    in
    (match !cycle with
     | Some c -> [ "cycle: " ^ String.concat " -> " c ]
     | None ->
         List.map (fun n -> Printf.sprintf "rank %s = %d" n (h - Hashtbl.find rank n))
           (uniq_sorted (Hashtbl.fold (fun n _ acc -> n :: acc) rank [])))
    @ local_errors @ absent_errors @ ksub_errors @ shared @ public_shared @ unstratified ps @ guard_public ps
end
