(* blocks.ml —— 依赖块 part 与调用期读取 read_late (edsl/PARTS.md 第 2、3 节), 与 ../racket/parts.rkt 是同一个展开.

   Make (S0) 是带 part 与 read_late 的签名: 程序先物化成一阶的项, plugin 时展开, 再解释到 S0. 三个解释与分析器看到的都是展开
   以后的程序, 不认识 part. 插件写在 functor (S0 : Sym.S) 里时, 开头 module S = Blocks.Make (S0) open S, 末尾
   let plugins = complete [ ... ] (块生成的插件插在所属插件的前面).

   由类型拒绝的 (反例在 bad/): 块写在反应里 (反应的 'p 是 no_provide, 而 part 要 'p 含 `Part), 块里 provide,
   块里用自己没有声明的键, 往 read_late 交导出名或不能 read 的端口.
   展开时拒绝的 (invalid_arg, 反例在 negative.ml): 块写在 loop、par、try_ 里; 块名重复, 键读了两次, 键已经是依赖;
   块捕获外层从端口读到的服务; 调用期引用用在载荷的参数以外. 这几样 Racket 版在宏展开时拒绝.

   OCaml 的变量没有名字可取, 而捕获的字段要以使用处的变量命名 (两版的输出才相同): part 的 ?env 给捕获的变量起名,
   read_late 的 ~name 是引用自己的名字. 不给就叫 x、x_2 …, 只影响生成的字段名. *)
open Sym

module type S = sig
  include Sym.S

  (* 依赖块: 名字在插件里唯一, 键与端口的参数同 plugin; 接着是块的程序与余下的程序. 块里直接用外面的变量 *)
  val part :
    name:string -> ?env:(string * value) list -> ?inject:'b Key.t list -> ?ports:'b Port.decl list ->
    ?optional:'q Key.t list -> ?optional_ports:'q Port.decl list -> ('b, 'q, [ `Part ]) prog ->
    ('a, 'o, ([> `Part ] as 'p)) prog -> ('a, 'o, 'p) prog

  (* 调用期读取 (Racket 版的 #:late 加 (x <- read k)): 续延收到引用, 只能交给载荷 (js、resource 的参数, 可以在其中的
     record、list 里); 端口来去都不重载. 不必另外声明 *)
  val read_late :
    name:string -> (_, read_cap) Port.t -> (value -> ('a, 'o, ([> `Part ] as 'p)) prog) -> ('a, 'o, 'p) prog

  type base
  val complete : plugin list -> base list
end

let err plugin fmt = Printf.ksprintf (fun m -> invalid_arg (Printf.sprintf "plugin %s: %s" plugin m)) fmt

module Make (S0 : Sym.S) : S with type base = S0.plugin = struct
  module M = Map.Make (Int)

  (* ---------------------------------------------------------------- *)
  (* 项. 变量是编号, 在一个插件里唯一, 代入不必改名; 名字只用来给捕获的字段命名 *)
  type e =
    | Var of int * string option
    | Str of string | Int of int | Bool of bool
    | Field of e * string | Record of (string * e) list | List of e list
    | Present of e | Js of string * e list | Eq of e * e | Not of e

  (* 别的原语不必逐个认识, 只记怎样解释回去 *)
  type prim = { f : 'a 'o 'p. S0.value list -> (S0.value -> ('a, 'o, 'p) S0.prog) -> ('a, 'o, 'p) S0.prog }
  type res = Path of string | Cell | Cell_set | Prim of prim
  type port = { host : string; pname : string }
  type key = Name of string | Port of port
  type scope = { sid : int; shost : string; sname : string; sports : string list }

  type bop =                                             (* 绑定一个变量的指令 *)
    | Read of key | Read_opt of key | Await of key | Ext of e | Observe of e | Resource of res * e list
    | Entry of int | Data
  type sop =                                             (* 不绑定的 *)
    | Put of key * e | Put_opt of port * e | Put_scoped of scope * string * e | Provide of string * e
    | Spawn of S0.plugin | Mount of scope * S0.plugin | Emit of string * e | Update_data of (string * e) list
  type trigger = On of string | On_scoped of string * scope * e | Each_scoped of scope

  type block = {
    bname : string;                                      (* 不带外层 *)
    deps : deps }
  and deps = { inject : string list; ports : port list; optional : string list; optional_ports : port list }

  type term =
    | Done | Fail of string
    | Bind of bop * int * term
    | Step of sop * term
    | React of trigger * int * term * term
    | If of e * term * term
    | Seq of term * term
    | Try of term * term
    | Loop of int * e * int * term
    | Par of term list
    | Part of block * term * term                        (* 只在展开之前有 *)

  (* ---------------------------------------------------------------- *)
  (* 1. 物化 *)
  type ctx = {
    owner : string;                                      (* 插件名, 报错用 *)
    next : int ref;
    names : (string, unit) Hashtbl.t;                    (* 用过的块名 *)
    block : string option;                               (* 正在哪一块里 *)
    declared : string list;                              (* 这一层声明的依赖 *)
    inside : string option }                             (* 正在 loop、par、try_ 里 *)

  type ('a, 'o, 'p) prog = ctx -> term
  type value = e
  type 'sh arg = e
  type 's here = scope
  type base = S0.plugin
  type plugin = { self : S0.plugin; who : string; made : (string * S0.plugin) list }

  let fresh c = incr c.next; !(c.next)
  let bind op ?name kont c = let x = fresh c in Bind (op, x, kont (Var (x, name)) c)
  let step op p c = Step (op, p c)
  let decl d = { host = Port.decl_host d; pname = Port.decl_name d }
  let port p = decl (Port.decl p)

  let done_ _ = Done
  let fail m _ = Fail m
  let read k kont = bind (Read (Name (Key.name k))) kont
  let read_opt k kont = bind (Read_opt (Name (Key.name k))) kont
  let await k kont = bind (Await (Name (Key.name k))) kont
  let read_port k kont = bind (Read (Port (port k))) kont
  let read_port_opt k kont = bind (Read_opt (Port (port k))) kont
  let await_port k kont = bind (Await (Port (port k))) kont
  let ext e kont = bind (Ext e) kont
  let observe e kont = bind (Observe e) kont
  let put k e = step (Put (Name (Key.name k), e))
  let put_port k e = step (Put (Port (port k), e))
  let put_port_opt k e = step (Put_opt (port k, e))
  let provide k e = step (Provide (Key.name k, e))
  let spawn c = step (Spawn c.self)
  let emit ev e = step (Emit (ev, e))
  let update_data kvs = step (Update_data kvs)
  let data kont = bind Data kont

  let res r args kont = bind (Resource (r, args)) kont
  let resource path = res (Path path)
  let cell ?of_ = res Cell (Option.to_list of_)
  let cell_set c v = res Cell_set [ c; v ]
  let bad_args _ = invalid_arg "blocks: wrong number of arguments"
  let prim2 f a b = res (Prim { f = (fun l -> match l with [ a; b ] -> f.f [ a; b ] | l -> bad_args l) }) [ a; b ]
  let interval a b = prim2 { f = (fun l -> match l with [ a; b ] -> S0.interval a b | l -> bad_args l) } a b
  let timeout a b = prim2 { f = (fun l -> match l with [ a; b ] -> S0.timeout a b | l -> bad_args l) } a b
  let calls kont = res (Prim { f = (fun _ -> S0.calls) }) [] kont
  (* 可省的选项排在最后 *)
  let with_opts p opts args = res (Prim p) (args @ Option.to_list opts)
  let process ?opts a b = with_opts { f = (function [ a; b ] -> S0.process a b | [ a; b; opts ] -> S0.process ~opts a b | l -> bad_args l) } opts [ a; b ]
  let listen ?opts a b = with_opts { f = (function [ a; b ] -> S0.listen a b | [ a; b; opts ] -> S0.listen ~opts a b | l -> bad_args l) } opts [ a; b ]
  let connect ?opts a = with_opts { f = (function [ a ] -> S0.connect a | [ a; opts ] -> S0.connect ~opts a | l -> bad_args l) } opts [ a ]
  let watch ?opts a b = with_opts { f = (function [ a; b ] -> S0.watch a b | [ a; b; opts ] -> S0.watch ~opts a b | l -> bad_args l) } opts [ a; b ]
  let worker ?opts a = with_opts { f = (function [ a ] -> S0.worker a | [ a; opts ] -> S0.worker ~opts a | l -> bad_args l) } opts [ a ]
  let tcp ?opts a b = with_opts { f = (function [ a; b ] -> S0.tcp a b | [ a; b; opts ] -> S0.tcp ~opts a b | l -> bad_args l) } opts [ a; b ]
  let dom_node ?opts a b = with_opts { f = (function [ a; b ] -> S0.dom_node a b | [ a; b; opts ] -> S0.dom_node ~opts a b | l -> bad_args l) } opts [ a; b ]
  let dom_listen ?opts a b d =
    with_opts { f = (function [ a; b; d ] -> S0.dom_listen a b d | [ a; b; d; opts ] -> S0.dom_listen ~opts a b d | l -> bad_args l) } opts [ a; b; d ]
  let dom_watch ?opts a b = with_opts { f = (function [ a; b ] -> S0.dom_watch a b | [ a; b; opts ] -> S0.dom_watch ~opts a b | l -> bad_args l) } opts [ a; b ]

  let within what c = { c with inside = Some (Option.value c.inside ~default:what) }
  let if_ e a b c = let a = a c in let b = b c in If (e, a, b)
  let seq a b c = let a = a c in let b = b c in Seq (a, b)
  let try_ a b c = let c = within "try_" c in let a = a c in let b = b c in Try (a, b)
  let loop ~max e kont c = let x = fresh c in Loop (max, e, x, kont (Var (x, None)) (within "loop" c))
  let par bs c = let c = within "par" c in Par (List.map (fun b -> b c) bs)

  let react tr kont p c = let x = fresh c in let h = kont x c in let r = p c in React (tr x, x, h, r)
  let on ev kont = react (fun _ -> On ev) (fun x -> kont (Var (x, None)))
  let scope_of c s = { sid = fresh c; shost = Scope.host s; sname = Scope.name s; sports = Scope.ports s }
  let on_scoped ev s of_ kont p c =
    let sc = scope_of c s in
    react (fun x -> On_scoped (ev, sc, of_ (Var (x, None)))) (fun x -> kont (Var (x, None)) sc) p c
  let each_scoped s kont p c =
    let sc = scope_of c s in
    react (fun _ -> Each_scoped sc) (fun x -> kont (Var (x, None)) sc) p c
  let put_scoped here k e = step (Put_scoped (here, Scope.port_name k, e))
  let entry here kont = bind (Entry here.sid) kont
  let mount here _ c = step (Mount (here, c.self))

  let str s = Str s let int n = Int n let bool b = Bool b
  let field e f = Field (e, f) let record kvs = Record kvs let list es = List es
  let present e = Present e let js path args = Js (path, args) let eq a b = Eq (a, b) let not_ a = Not a
  let shaped kvs = Record kvs

  (* ---------------------------------------------------------------- *)
  (* 对项里的每个变量用 f, 从左到右 (求自由变量也用它, 次序有关系). target 用在 cell_set 的第一个参数上 *)
  let rec map_e f = function
    | Var _ as v -> f v
    | (Str _ | Int _ | Bool _) as e -> e
    | Field (a, k) -> Field (map_e f a, k)
    | Record kvs -> Record (map_kvs f kvs)
    | List es -> List (map_es f es)
    | Present a -> Present (map_e f a)
    | Js (p, es) -> Js (p, map_es f es)
    | Eq (a, b) -> let a = map_e f a in let b = map_e f b in Eq (a, b)
    | Not a -> Not (map_e f a)
  and map_es f = function [] -> [] | e :: r -> let e = map_e f e in let r = map_es f r in e :: r
  and map_kvs f = function [] -> [] | (k, e) :: r -> let e = map_e f e in let r = map_kvs f r in (k, e) :: r

  let map_bop f target = function
    | (Read _ | Read_opt _ | Await _ | Entry _ | Data) as op -> op
    | Ext e -> Ext (map_e f e)
    | Observe e -> Observe (map_e f e)
    | Resource (Cell_set, c :: es) -> let c = map_e target c in Resource (Cell_set, c :: map_es f es)
    | Resource (r, es) -> Resource (r, map_es f es)
  let map_sop f = function
    | Put (k, e) -> Put (k, map_e f e)
    | Put_opt (k, e) -> Put_opt (k, map_e f e)
    | Put_scoped (h, k, e) -> Put_scoped (h, k, map_e f e)
    | Provide (k, e) -> Provide (k, map_e f e)
    | (Spawn _ | Mount _) as op -> op
    | Emit (ev, e) -> Emit (ev, map_e f e)
    | Update_data kvs -> Update_data (map_kvs f kvs)
  let map_term ?target f t =
    let target = Option.value target ~default:f in
    let rec go = function
      | (Done | Fail _) as t -> t
      | Bind (op, x, r) -> let op = map_bop f target op in Bind (op, x, go r)
      | Step (op, r) -> let op = map_sop f op in Step (op, go r)
      | React (tr, x, h, r) ->
        let tr = match tr with On_scoped (ev, sc, e) -> On_scoped (ev, sc, map_e f e) | tr -> tr in
        let h = go h in React (tr, x, h, go r)
      | If (e, a, b) -> let e = map_e f e in let a = go a in If (e, a, go b)
      | Seq (a, b) -> let a = go a in Seq (a, go b)
      | Try (a, b) -> let a = go a in Try (a, go b)
      | Loop (n, e, x, r) -> let e = map_e f e in Loop (n, e, x, go r)
      | Par bs -> Par (List.map go bs)
      | Part (b, body, r) -> let body = go body in Part (b, body, go r) in
    go t

  (* 项里绑定的变量 (连同没展开的块里的), 与绑定它的指令 (反应与循环的没有) *)
  let rec binders = function
    | Done | Fail _ -> []
    | Bind (op, x, r) -> (x, Some op) :: binders r
    | Step (_, r) -> binders r
    | React (_, x, h, r) -> ((x, None) :: binders h) @ binders r
    | If (_, a, b) | Seq (a, b) | Try (a, b) | Part (_, a, b) -> binders a @ binders b
    | Loop (_, _, x, r) -> (x, None) :: binders r
    | Par bs -> List.concat_map binders bs

  (* 自由变量与字段名, 按第一次出现的次序; 不同的变量同名时加后缀 *)
  let captures t =
    let inner = List.map fst (binders t) in
    let out = ref [] in
    ignore (map_term (fun v ->
        (match v with
         | Var (x, hint) when not (List.mem x inner || List.mem_assoc x !out) ->
           let base = Option.value hint ~default:"x" in
           let used = List.map snd !out in
           let rec pick n =
             let s = if n = 1 then base else Printf.sprintf "%s_%d" base n in
             if List.mem s used then pick (n + 1) else s in
           out := (x, pick 1) :: !out
         | _ -> ());
        v) t);
    List.rev !out

  (* ---------------------------------------------------------------- *)
  (* part 与 read_late *)
  let new_block c name =
    (match c.inside with
     | Some w -> err c.owner "part %s inside %s (edsl/PARTS.md 2.5)" name w
     | None -> ());
    if Hashtbl.mem c.names name then err c.owner "two parts named %s (or a late key read twice)" name;
    Hashtbl.add c.names name ()

  let part_ ~name ~env deps body rest c =
    new_block c name;
    let declared = deps.inject @ List.map (fun p -> p.pname) deps.ports @ deps.optional @ List.map (fun p -> p.pname) deps.optional_ports in
    let body = body { c with block = Some name; declared } in
    let named = List.map (function (n, Var (x, _)) -> (x, n) | (n, _) -> err c.owner "part %s: %s in ~env is not a variable" name n) env in
    let seen = ref [] in
    let body = map_term (function
        | Var (x, h) -> seen := x :: !seen; Var (x, if h = None then List.assoc_opt x named else h)
        | e -> e) body in
    List.iter (fun (x, n) -> if not (List.mem x !seen) then err c.owner "part %s does not use %s, named in ~env" name n) named;
    Part ({ bname = name; deps }, body, rest c)

  let part ~name ?(env = []) ?(inject = []) ?(ports = []) ?(optional = []) ?(optional_ports = []) body rest =
    part_ ~name ~env
      { inject = List.map Key.name inject; ports = List.map decl ports; optional = List.map Key.name optional;
        optional_ports = List.map decl optional_ports }
      body rest

  let read_late ~name k kont c =
    let p = port k in
    if List.mem p.pname c.declared then err c.owner "%s is a dependency and is also read late" p.pname;
    let nm = (match c.block with Some b -> b ^ "-late-" | None -> "late-") ^ p.pname in
    let block l =
      part_ ~name:nm ~env:[] { inject = []; ports = [ p ]; optional = []; optional_ports = [] }
        (bind (Read (Port p)) (fun v -> cell_set l v (fun _ -> done_))) in
    bind ~name (Resource (Cell, [])) (fun l -> block l (kont l)) c

  (* 调用期引用只出现在载荷的参数里: js 与 resource 的参数, 连同其中的 record、list *)
  let check_refs owner cells t =
    let rec e_ ok = function
      | Var (x, n) when List.mem x cells && not ok ->
        err owner "call-time reference %s may only be given to payloads (edsl/PARTS.md 3.1)" (Option.value n ~default:"x")
      | Var _ | Str _ | Int _ | Bool _ -> ()
      | Field (a, _) | Present a | Not a -> e_ false a
      | Eq (a, b) -> e_ false a; e_ false b
      | Record kvs -> List.iter (fun (_, a) -> e_ ok a) kvs
      | List es -> List.iter (e_ ok) es
      | Js (_, es) -> List.iter (e_ true) es in
    let rec go = function
      | Done | Fail _ -> ()
      | Bind (op, _, r) ->
        (match op with
         | Resource (_, es) -> List.iter (e_ true) es
         | Ext e | Observe e -> e_ false e
         | Read _ | Read_opt _ | Await _ | Entry _ | Data -> ());
        go r
      | Step (op, r) ->
        (match op with
         | Put (_, e) | Put_opt (_, e) | Put_scoped (_, _, e) | Provide (_, e) | Emit (_, e) -> e_ false e
         | Update_data kvs -> List.iter (fun (_, e) -> e_ false e) kvs
         | Spawn _ | Mount _ -> ());
        go r
      | React (tr, _, h, r) -> (match tr with On_scoped (_, _, e) -> e_ false e | _ -> ()); go h; go r
      | If (e, a, b) -> e_ false e; go a; go b
      | Seq (a, b) | Try (a, b) | Part (_, a, b) -> go a; go b
      | Loop (_, e, _, r) -> e_ false e; go r
      | Par bs -> List.iter go bs in
    go t

  (* ---------------------------------------------------------------- *)
  (* 3. 解释回去. update_data 只有反应的程序有类型, 所以记着是不是在反应里 *)
  type _ place = Startup : 'p place | Reaction : no_provide place
  type env = { vars : S0.value M.t; heres : unit S0.here M.t }

  let key_of = Key.v
  let port_of p = Port.v ~host:p.host p.pname
  let scope_v sc : unit Scope.t = Scope.v ~host:sc.shost ~ports:sc.sports ~mount:true sc.sname

  let rec ex env = function
    | Var (x, _) -> (match M.find_opt x env.vars with Some v -> v | None -> invalid_arg "variable used outside its scope")
    | Str s -> S0.str s | Int n -> S0.int n | Bool b -> S0.bool b
    | Field (a, k) -> S0.field (ex env a) k
    | Record kvs -> S0.record (exs env kvs)
    | List es -> S0.list (List.map (ex env) es)
    | Present a -> S0.present (ex env a)
    | Js (p, es) -> S0.js p (List.map (ex env) es)
    | Eq (a, b) -> S0.eq (ex env a) (ex env b)
    | Not a -> S0.not_ (ex env a)
  and exs env kvs = List.map (fun (k, e) -> (k, ex env e)) kvs
  (* 端口的贡献只由 shaped 造 *)
  let ex_arg env = function Record kvs -> S0.shaped (exs env kvs) | _ -> invalid_arg "blocks: not a contribution"

  let bound env x v = { env with vars = M.add x v env.vars }

  let rec reflect : type a o p. p place -> env -> term -> (a, o, p) S0.prog = fun place env t ->
    match t with
    | Done -> S0.done_
    | Fail m -> S0.fail m
    | Bind (op, x, r) ->
      let k v : (a, o, p) S0.prog = reflect place (bound env x v) r in
      (match op with
       | Read (Name n) -> S0.read (key_of n) k
       | Read (Port q) -> S0.read_port (port_of q) k
       | Read_opt (Name n) -> S0.read_opt (key_of n) k
       | Read_opt (Port q) -> S0.read_port_opt (port_of q) k
       | Await (Name n) -> S0.await (key_of n) k
       | Await (Port q) -> S0.await_port (port_of q) k
       | Ext e -> S0.ext (ex env e) k
       | Observe e -> S0.observe (ex env e) k
       | Entry s -> S0.entry (M.find s env.heres) k
       | Data -> S0.data k
       | Resource (r, es) ->
         let args = List.map (ex env) es in
         (match r, args with
          | Path path, _ -> S0.resource path args k
          | Prim p, _ -> p.f args k
          | Cell, [] -> S0.cell k
          | Cell, [ c ] -> S0.cell ~of_:c k
          | Cell_set, [ c; v ] -> S0.cell_set c v k
          | (Cell | Cell_set), l -> bad_args l))
    | Step (op, r) ->
      let rest () : (a, o, p) S0.prog = reflect place env r in
      (match op with
       | Put (Name n, e) -> S0.put (key_of n) (ex env e) (rest ())
       | Put (Port q, e) -> S0.put_port (port_of q) (ex_arg env e) (rest ())
       | Put_opt (q, e) -> S0.put_port_opt (port_of q) (ex_arg env e) (rest ())
       | Put_scoped (sc, q, e) -> S0.put_scoped (M.find sc.sid env.heres) (Scope.port (scope_v sc) q) (ex_arg env e) (rest ())
       | Provide (n, e) -> S0.provide (key_of n) (ex env e) (rest ())
       | Spawn c -> S0.spawn c (rest ())
       | Mount (sc, c) -> S0.mount (M.find sc.sid env.heres) (Scope.mount (scope_v sc)) c (rest ())
       | Emit (ev, e) -> S0.emit ev (ex env e) (rest ())
       | Update_data kvs ->
         (match place with
          | Reaction -> S0.update_data (exs env kvs) (rest ())
          | Startup -> invalid_arg "update_data outside a reaction"))
    | React (tr, x, h, r) ->
      let here sc v w : (a, o, no_provide) S0.prog =
        let env = bound env x v in reflect Reaction { env with heres = M.add sc.sid w env.heres } h in
      let rest : (a, o, p) S0.prog = reflect place env r in
      (match tr with
       | On ev -> S0.on ev (fun v -> reflect Reaction (bound env x v) h) rest
       | On_scoped (ev, sc, e) -> S0.on_scoped ev (scope_v sc) (fun v -> ex (bound env x v) e) (here sc) rest
       | Each_scoped sc -> S0.each_scoped (scope_v sc) (here sc) rest)
    | If (c, a, b) -> S0.if_ (ex env c) (reflect place env a) (reflect place env b)
    | Seq (a, b) -> S0.seq (reflect place env a) (reflect place env b)
    | Try (a, b) -> S0.try_ (reflect place env a) (reflect place env b)
    | Loop (max, e, x, r) -> S0.loop ~max (ex env e) (fun v -> reflect place (bound env x v) r)
    | Par bs -> S0.par (List.map (reflect place env) bs)
    | Part _ -> invalid_arg "blocks: a part was not expanded"

  let top t = reflect Startup { vars = M.empty; heres = M.empty } t

  (* ---------------------------------------------------------------- *)
  (* 2. 展开: 交回新的项与它提供的环境键; 生成的插件按源码次序 (里层在前) 交给 emit *)
  let elaborate ~owner ~host ~freer ~fresh ~emit t0 =
    let full n = owner ^ "/" ^ n in
    let bs = binders t0 in
    let cells = List.filter_map (function (x, Some (Resource (Cell, _))) -> Some x | _ -> None) bs in
    let services =
      List.filter_map (function
          | (x, Some (Read (Port q) | Read_opt (Port q) | Await (Port q))) -> Some (x, q.pname)
          | _ -> None) bs in
    check_refs owner cells t0;
    (* 没有走到那一块的分支: 在开头补一个空的环境, 每条走到末尾的路径才都恰好提供一次 (I1) *)
    let fill t have want =
      List.fold_right (fun k t -> if List.mem k have then t else Step (Provide (k, Record []), t)) want t in
    let rec go = function
      | (Done | Fail _) as t -> (t, [])
      | Bind (op, x, r) -> let r, ks = go r in (Bind (op, x, r), ks)
      | Step (op, r) -> let r, ks = go r in (Step (op, r), ks)
      | React (tr, x, h, r) -> let r, ks = go r in (React (tr, x, h, r), ks)
      | If (c, a, b) ->
        let a, ka = go a in
        let b, kb = go b in
        (If (c, fill a ka kb, fill b kb ka), ka @ kb)
      | Seq (a, b) -> let a, ka = go a in let b, kb = go b in (Seq (a, b), ka @ kb)
      | (Try _ | Loop _ | Par _) as t -> (t, [])         (* 里面没有块 (new_block) *)
      | Part (bl, body, r) ->
        (* 先展开里层的块: 它捕获的变量出现在它的 provide 里, 于是也算进这一块的捕获, 逐层传下去 *)
        let body, inner = go body in
        let caps = captures body in
        List.iter (fun (x, _) -> match List.assoc_opt x services with
            | Some k -> err owner "part %s uses the service %s read outside it: declare it in the part and read it there (edsl/PARTS.md 2.3)" bl.bname k
            | None -> ()) caps;
        let key = if caps = [] then None else Some (full bl.bname ^ "%env") in
        let term = match key with
          | None -> body
          | Some key ->
            let env = fresh () in
            let of_env = function
              | Var (x, _) as v -> (match List.assoc_opt x caps with Some f -> Field (Var (env, None), f) | None -> v)
              | e -> e in
            (* 捕获的调用期引用: 在块里另取一个归这一块的视图 (PARTS.md 3.2); 只拿它来放服务的 (cell_set 的目标) 不用 *)
            let used = ref [] in
            ignore (map_term ~target:Fun.id (function Var (x, _) as v -> used := x :: !used; v | e -> e) body);
            let views = List.filter_map (fun (x, _) -> if List.mem x cells && List.mem x !used then Some x else None) caps in
            let views = List.map (fun x -> (x, fresh ())) views in
            let closed = map_term ~target:of_env (function
                | Var (x, n) as v -> (match List.assoc_opt x views with Some w -> Var (w, n) | None -> of_env v)
                | e -> e) body in
            Bind (Read (Name key), env,
                  List.fold_right (fun (x, w) r -> Bind (Resource (Cell, [ of_env (Var (x, None)) ]), w, r)) views closed) in
        let d = bl.deps in
        let decls l = List.map (fun p -> Port.decl (port_of p)) l in
        let q =
          S0.plugin ~name:(full bl.bname) ?host ~inject:(List.map key_of d.inject) ~ports:(decls d.ports)
            ~local:(List.map key_of (Option.to_list key)) ~optional:(List.map key_of d.optional)
            ~optional_ports:(decls d.optional_ports) ~provide:[] ~env:(List.map key_of inner) ~freer (top term) in
        emit (full bl.bname) q;
        let r, kr = go r in
        let sp = Step (Spawn q, r) in
        (match key with
         | None -> (sp, kr)
         | Some key -> (Step (Provide (key, Record (List.map (fun (x, f) -> (f, Var (x, Some f))) caps)), sp), key :: kr)) in
    go t0

  let plugin ~name ?host ~inject ?(ports = []) ?(local = []) ~optional ?(optional_ports = []) ~provide ?(export = []) ?(env = [])
      ?data ?(rewind = false) ?(freer = false) body =
    let names l = List.map Key.name l and decls l = List.map Port.decl_name l in
    let host = host_of (Option.to_list host @ List.map Port.decl_host ports @ List.map Port.decl_host optional_ports) in
    let c = { owner = name; next = ref 0; names = Hashtbl.create 4; block = None; inside = None;
              declared = names inject @ decls ports @ names local @ names optional @ decls optional_ports } in
    let made = ref [] in
    let t, envs =
      elaborate ~owner:name ~host ~freer:(freer || rewind) ~fresh:(fun () -> fresh c) ~emit:(fun n q -> made := (n, q) :: !made)
        (body c) in
    { who = name; made = List.rev !made;
      self = S0.plugin ~name ?host ~inject ~ports ~local ~optional ~optional_ports ~provide ~export
          ~env:(env @ List.map Key.v envs) ?data ~rewind ~freer (top t) }

  let complete ps =
    let all = List.concat_map (fun p -> p.made @ [ (p.who, p.self) ]) ps in
    ignore (List.fold_left (fun seen (n, _) ->
        if List.mem n seen then invalid_arg (Printf.sprintf "two plugins named %s (a part is named outer/part)" n) else n :: seen) [] all);
    List.map snd all
end
