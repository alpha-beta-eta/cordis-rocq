(* 在带作用域的子 fiber 之外挂子插件: 类型错误 (mount 要反应或成员给的见证 's here, 这里没有; 写 () 也不行,
   见证的类型是抽象的) *)
open Sym
module M (S : Sym.S) = struct
  open S
  let inner = plugin ~name:"inner" ~host:Dsh.host ~inject:[] ~optional:[] ~provide:[] (done_ : (_, _, _) prog)
  let loose =
    plugin ~name:"loose" ~host:Dsh.host ~inject:[] ~optional:[] ~provide:[]
      (on "agent/created" (fun _ -> mount () Dsh.agent_mount inner done_) done_ : (_, _, _) prog)
end
