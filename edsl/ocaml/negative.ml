(* 类型检查通过, 但分析器或链接期检查拒绝的插件 (与 ../racket/bad/{partial,early,cycle,local-root,ksub}.rkt 相同) *)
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
