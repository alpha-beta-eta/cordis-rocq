(* 类型检查通过, 但分析器或链接期检查拒绝的插件 (与 ../racket/bad/{partial,early,cycle,local-root,ksub,platform-absent,opt-put}.rkt 相同;
   contrib-tag 与 contrib-prio 在 Racket 版是展开期错误, 这里由分析器拒绝) *)
open Keys

module Partial (S : Sym.S) = struct
  open S
  open Sym.Sugar (S)
  (* 只在某个分支提供键: 完整提供不成立 *)
  let partial =
    plugin ~name:"partial" ~inject:[] ~optional:[ config ] ~provide:[ api ]
      (read_opt config (fun cfg -> when_ (present cfg) (provide api (record [ ("v", int 1) ]) done_))
        : (_, [ `Config ], [ `Api ]) prog)
  let plugins = [ partial ]
end

module Early (S : Sym.S) = struct
  open S
  (* 在 provide 之前就往自己的键里 put: 演算里以 EUnresolved 失败 (theories/ProvCheck.v) *)
  let early =
    plugin ~name:"early" ~inject:[] ~optional:[] ~provide:[ api ]
      (put api (record [ ("v", int 1) ]) (provide api (record [ ("v", int 0) ]) done_)
        : ([ `Api ], _, [ `Api ]) prog)
  let plugins = [ early ]
end

module Opt_put (S : Sym.S) = struct
  open S
  module D = Dsh.Make (S)
  (* 往可选的端口 put, 却不在 if_ (present c) 的 then 分支里: 缺席时演算以 EUnresolved 失败 (Ext/Optional.v) *)
  let opt_put =
    plugin ~name:"opt-put" ~inject:[] ~optional:[] ~optional_ports:[ Sym.Port.decl Dsh.connection ] ~provide:[]
      (read_port_opt Dsh.connection_view (fun _ ->
           put_port_opt Dsh.connection (D.rpc_channel ~channel:(str "/x") ~handler:(js "p.cjs" [])) done_)
        : (_, [ `Connection ], _) prog)
  let plugins = [ opt_put ]
end

module Cycle (S : Sym.S) = struct
  open S
  (* 依赖成环 *)
  let a = plugin ~name:"a" ~inject:[ y ] ~optional:[] ~provide:[] ~export:[ (x, 0) ]
            (provide x (record []) done_ : ([ `X | `Y ], _, [ `X ]) prog)
  let b = plugin ~name:"b" ~inject:[ x ] ~optional:[] ~provide:[] ~export:[ (y, 0) ]
            (provide y (record []) done_ : ([ `X | `Y ], _, [ `Y ]) prog)
  let plugins = [ a; b ]
end

module Local_root (S : Sym.S) = struct
  open S
  (* 私有依赖没有祖先提供 *)
  let orphan = plugin ~name:"orphan" ~inject:[] ~local:[ secret ] ~optional:[] ~provide:[]
                 (read secret (fun _ -> done_) : ([ `Secret ], _, _) prog)
  let plugins = [ orphan ]
end

module Ksub (S : Sym.S) = struct
  open S
  (* 子插件依赖的导出名父插件没有声明 *)
  let child = plugin ~name:"child" ~inject:[ tools ] ~optional:[] ~provide:[]
                (put tools (record [ ("name", str "x") ]) done_ : ([ `Tools ], _, _) prog)
  let parent = plugin ~name:"parent" ~inject:[] ~optional:[] ~provide:[] (spawn child done_ : (_, _, _) prog)
  let plugins = [ child; parent ]
end

module Platform_absent (S : Sym.S) = struct
  open S
  (* spawn 了这个平台上没有生成的插件 (按 linux 生成, 子插件只在 win32 上) *)
  let win_child = plugin ~name:"win-child" ~inject:[] ~optional:[] ~provide:[] (done_ : (_, _, _) prog)
  let parent = plugin ~name:"parent" ~inject:[] ~optional:[] ~provide:[] (spawn win_child done_ : (_, _, _) prog)
  let plugins = (if Sym.on_platform [ "win32" ] then [ win_child ] else []) @ [ parent ]
end

module Contrib_tag (S : Sym.S) = struct
  open S
  (* 贡献带 tag: 标记由运行时按贡献者填 (宿主侧的 H3) *)
  let forger = plugin ~name:"forger" ~inject:[ tools ] ~optional:[] ~provide:[]
                 (put tools (record [ ("name", str "ls"); ("tag", str "tools-host") ]) done_ : ([ `Tools ], _, _) prog)
  let plugins = [ forger ]
end

module Contrib_prio (S : Sym.S) = struct
  open S
  (* 贡献的 public 要是布尔, prio 要是非负整数 *)
  let sloppy = plugin ~name:"sloppy" ~inject:[ tools ] ~optional:[] ~provide:[]
                 (put tools (record [ ("name", str "ls"); ("public", str "yes") ]) done_ : ([ `Tools ], _, _) prog)
  let negative = plugin ~name:"negative" ~inject:[ tools ] ~optional:[] ~provide:[]
                   (put tools (record [ ("name", str "ls"); ("prio", int (-1)) ]) done_ : ([ `Tools ], _, _) prog)
  let plugins = [ sloppy; negative ]
end

(* 循环里 provide (与 ../racket/bad/loop-provide.rkt 相同): 零次的路径漏了 provide, 两次的提供两次, 分析器拒绝 (edsl/FREER.md 24) *)
module Loop_provide (S : Sym.S) = struct
  open S
  let host =
    plugin ~name:"host" ~inject:[ config ] ~optional:[] ~provide:[] ~export:[ (tools, 0) ]
      (read config (fun cfg -> loop ~max:2 (field cfg "names") (fun n -> provide tools (record [ ("kind", n) ]) done_))
        : ([ `Tools | `Config ], _, [ `Tools ]) prog)
  let plugins = [ host ]
end

(* par 的分支里写了 try_ (与 ../racket/bad/par-try.rkt 相同): 分析器拒绝 (edsl/FREER.md 25) *)
module Par_try (S : Sym.S) = struct
  open S
  let racer =
    plugin ~name:"racer" ~inject:[ tools ] ~optional:[] ~provide:[] ~freer:true
      (par [ try_ (fail "x") done_;
             put tools (record [ ("name", str "b"); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ str "b" ]) ]) done_ ]
        : ([ `Tools ], _, _) prog)
  let plugins = [ racer ]
end

(* par 的分支里写了 await (与 ../racket/bad/par-await.rkt 相同): 分析器拒绝 (edsl/FREER.md 26) *)
module Par_await (S : Sym.S) = struct
  open S
  let racer =
    plugin ~name:"racer" ~inject:[ tools ] ~optional:[ config ] ~provide:[] ~freer:true
      (par [ await config (fun _ -> done_);
             put tools (record [ ("name", str "b"); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ str "b" ]) ]) done_ ]
        : ([ `Tools ], [ `Config ], _) prog)
  let plugins = [ racer ]
end

(* #:live 地读整张工具表, 又往 tools 登记自己的工具 (与 ../racket/bad/live-self.rkt 相同): I3 不自反馈 *)
module Live_self (S : Sym.S) = struct
  open S
  let self_lister =
    plugin ~name:"self-lister" ~inject:[ tools ] ~optional:[] ~provide:[]
      (observe (record [ ("kind", str "tools") ]) (fun ts ->
           put tools (record [ ("name", str "self-lister"); ("public", bool true); ("prio", int 0); ("exec", js "payload/echo.js" [ ts ]) ]) done_)
        : ([ `Tools ], _, _) prog)
  let plugins = [ self_lister ]
end

(* 写了 try_ 而没有声明 ~freer:true (与 ../racket/bad/freer-undeclared.rkt 相同; Racket 版是展开期错误, 这里是生成时的
   invalid_arg, edsl/PRINCIPLES.md P8) *)
module Freer_undeclared (S : Sym.S) = struct
  open S
  let namer =
    plugin ~name:"namer" ~inject:[ tools ] ~optional:[] ~provide:[]
      (try_ (put tools (record [ ("name", str "a") ]) done_) (fail "x") : ([ `Tools ], _, _) prog)
  let plugins = [ namer ]
end

(* part 与 read_late 用错地方 (blocks.ml, edsl/PARTS.md 2.3、2.5、3.1): 展开时 invalid_arg. Racket 版的对应反例是
   ../racket/bad/{part,late}-*.rkt; 由类型拒绝的在 bad/. gen.exe 的示例集名是 block:<名字> *)
module Blocks_bad = struct
  let cases = [ "loop"; "par"; "try"; "dup"; "service"; "env"; "dep"; "twice"; "field"; "provide"; "test" ]
  module Make (C : sig val case : string end) (S0 : Sym.S) = struct
    module S = Blocks.Make (S0)
    open S
    let use l = resource "x.cjs" [ l ] (fun _ -> done_)
    let body () : ([ `Config | `Llm ], _, [ `Part | `Api ]) prog =
      match C.case with
      | "loop" -> loop ~max:2 (list []) (fun _ -> part ~name:"b" done_ done_)
      | "par" -> par [ part ~name:"b" done_ done_; done_ ]
      | "try" -> try_ (part ~name:"b" done_ done_) done_
      | "dup" -> part ~name:"b" done_ (part ~name:"b" done_ done_)
      | "service" -> read_port Dsh.llm (fun s -> part ~name:"b" (use s) done_)
      | "env" -> read config (fun c -> part ~name:"b" ~env:[ ("c", c) ] done_ done_)
      | "dep" -> read_late ~name:"l" Dsh.llm use
      | "twice" -> read_late ~name:"l" Dsh.commands_view (fun l -> read_late ~name:"m" Dsh.commands_view (fun m -> use (list [ l; m ])))
      | "field" -> read_late ~name:"l" Dsh.commands_view (fun l -> use (field l "x"))
      | "provide" -> read_late ~name:"l" Dsh.commands_view (fun l -> provide api l done_)
      | "test" -> read_late ~name:"l" Dsh.commands_view (fun l -> if_ (present l) done_ done_)
      | c -> failwith ("unknown case " ^ c)
    let plugins = complete [ plugin ~name:"p" ~inject:[ config ] ~ports:[ Sym.Port.decl Dsh.llm ] ~optional:[] ~provide:[ api ] ~freer:true (body ()) ]
  end
end
