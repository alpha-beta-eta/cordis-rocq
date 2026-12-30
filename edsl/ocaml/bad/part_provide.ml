(* 块里提供键 (edsl/PARTS.md 2.4): 块的 'p 只有 `Part, 类型错误 *)
open Sym
module M (S0 : Sym.S) = struct
  module S = Blocks.Make (S0)
  open S
  let p =
    plugin ~name:"p" ~inject:[] ~optional:[] ~provide:[ Keys.api ]
      (part ~name:"b" (provide Keys.api (record []) done_) done_)
end
