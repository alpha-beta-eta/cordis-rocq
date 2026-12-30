(* 块里用外层声明了、块自己没有声明的键 (edsl/PARTS.md 2.3): 块的 'a 标注成闭的变体, 类型错误 *)
open Sym
module M (S0 : Sym.S) = struct
  module S = Blocks.Make (S0)
  open S
  let p =
    plugin ~name:"p" ~inject:[ Keys.config; Keys.tools ] ~optional:[] ~provide:[]
      (part ~name:"b" ~inject:[ Keys.tools ]
         (read Keys.config (fun c -> put Keys.tools c done_) : ([ `Tools ], _, _) prog)
       done_)
end
