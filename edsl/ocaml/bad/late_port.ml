(* 往 read_late 交不能读的端口 (edsl/PARTS.md 3.1): 要 read_cap, 类型错误 *)
open Sym
module M (S0 : Sym.S) = struct
  module S = Blocks.Make (S0)
  open S
  let p =
    plugin ~name:"p" ~inject:[] ~optional:[] ~provide:[]
      (read_late ~name:"d" Dsh.dnsOrder (fun d -> resource "x.cjs" [ d ] (fun _ -> done_)))
end
