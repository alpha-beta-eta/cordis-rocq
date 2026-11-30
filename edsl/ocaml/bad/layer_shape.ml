(* 反例: 值层目标收到包装层的形状 *)
open Sym
open Lab
module M (S : Sym.S) = struct
  open S
  module L = Lab.Make (S)
  let p = plugin ~name:"bad" ~inject:[] ~ports:[ Port.decl knob ] ~optional:[] ~provide:[]
            (put_port knob (L.wrap (js "payload/greet.js" [ str "A" ])) done_ : ([ `Knob ], _, _) prog)
end
