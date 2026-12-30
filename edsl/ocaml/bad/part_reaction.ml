(* 依赖块写在反应里 (edsl/PARTS.md 2.5): part 要求程序的 'p 含 `Part, 反应的 'p 是 no_provide, 类型错误 *)
open Sym
module M (S0 : Sym.S) = struct
  module S = Blocks.Make (S0)
  open S
  let p =
    plugin ~name:"p" ~inject:[] ~optional:[] ~provide:[]
      (on "x/y" (fun _ -> part ~name:"b" done_ done_) done_)
end
