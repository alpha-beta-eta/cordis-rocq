(* 反例: 值层的值不在值域里 (knob 的值域是 a b c) *)
open Sym
open Lab
module M (S : Sym.S) = struct
  open S
  module L = Lab.Make (S)
  let p = plugin ~name:"bad" ~inject:[] ~ports:[ Port.decl knob ] ~optional:[] ~provide:[]
            (put_port knob (L.set `Z) done_ : ([ `Knob ], _, _) prog)
end
