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

(* 提供名字的插件写了 try_ (与 ../racket/bad/try-provide.rkt 相同): 分析器拒绝 (edsl/FREER.md 22) *)
module Try_provide (S : Sym.S) = struct
  open S
  let host =
    plugin ~name:"host" ~inject:[] ~optional:[] ~provide:[] ~freer:true ~export:[ (tools, 0) ]
      (provide tools (record [ ("kind", str "tools") ]) (try_ (fail "x") done_) : ([ `Tools ], _, [ `Tools ]) prog)
  let plugins = [ host ]
end

(* 反应里写了 try_ (与 ../racket/bad/try-react.rkt 相同): 分析器拒绝 (edsl/FREER.md 22) *)
module Try_react (S : Sym.S) = struct
  open S
  let watcher =
    plugin ~name:"watcher" ~inject:[ tools ] ~optional:[] ~provide:[] ~freer:true
      (on "agent/created"
         (fun ev ->
           try_
             (put tools (record [ ("restrict", field ev "agent"); ("deny", str "rm") ]) (fail "x"))
             (put tools (record [ ("restrict", field ev "agent"); ("deny", str "ls") ]) done_))
         done_
        : ([ `Tools ], _, _) prog)
  let plugins = [ watcher ]
end

(* #:rewind 的插件提供名字 (与 ../racket/bad/rewind-provide.rkt 相同; Racket 版是展开期错误, 这里是生成时的 invalid_arg) *)
module Rewind_provide (S : Sym.S) = struct
  open S
  let host =
    plugin ~name:"host" ~inject:[] ~optional:[] ~provide:[] ~export:[ (tools, 0) ] ~rewind:true
      (provide tools (record [ ("kind", str "tools") ]) done_ : ([ `Tools ], _, [ `Tools ]) prog)
  let plugins = [ host ]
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
