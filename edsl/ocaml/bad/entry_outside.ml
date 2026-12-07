(* 在带作用域的子 fiber 之外读实例条目: 类型错误 (entry 要反应或成员给的见证 's here, 这里没有; 写 () 也不行,
   见证的类型是抽象的) *)
open Sym
module M (S : Sym.S) = struct
  open S
  let loose =
    plugin ~name:"loose" ~host:Dsh.host ~inject:[] ~optional:[] ~provide:[]
      (on "agent/created" (fun _ -> entry () (fun _ -> done_)) done_ : (_, _, _) prog)
end
