(* 分层 (docs/extensions/LAYERS.md) 的示例插件, 与 ../racket/layers.rkt 是同一组, 两边生成的 AST 与 JS 应逐字相同. *)
open Sym
open Lab

module Make (S : Sym.S) = struct
  open S
  module L = Lab.Make (S)

  let g label = js "payload/greet.js" [ str label ]
  let both = [ Port.decl knob; Port.decl greet ]

  let a =
    plugin ~name:"layer-a" ~inject:[] ~ports:both ~optional:[] ~provide:[]
      (put_port knob (L.set `A) (put_port greet (L.wrap (g "A")) done_) : ([ `Knob | `Greet ], _, _) prog)

  let b =
    plugin ~name:"layer-b" ~inject:[] ~ports:both ~optional:[] ~provide:[]
      (put_port knob (L.set `B) (put_port greet (L.wrap (g "B")) done_) : ([ `Knob | `Greet ], _, _) prog)

  let a2 =
    plugin ~name:"layer-a2" ~inject:[] ~ports:[ Port.decl knob ] ~optional:[] ~provide:[]
      (put_port knob (L.set `A) done_ : ([ `Knob ], _, _) prog)

  let hi =
    plugin ~name:"layer-hi" ~inject:[] ~ports:both ~optional:[] ~provide:[]
      (put_port knob (L.set ~prio:5 `C) (put_port greet (L.wrap ~prio:5 (g "H")) done_)
        : ([ `Knob | `Greet ], _, _) prog)

  let twice =
    plugin ~name:"layer-twice" ~inject:[] ~ports:[ Port.decl greet ] ~optional:[] ~provide:[]
      (put_port greet (L.wrap (g "T1")) (put_port greet (L.wrap (g "T2")) done_) : ([ `Greet ], _, _) prog)

  let c =
    plugin ~name:"layer-c" ~inject:[] ~ports:[ Port.decl knob ] ~optional:[] ~provide:[]
      (put_port knob (L.set `C) done_ : ([ `Knob ], _, _) prog)

  (* 组合层 (docs/extensions/LAYERS.md 2.3) *)
  let m role label = js "payload/mix.js" [ str role; str label ]

  let mix_a =
    plugin ~name:"mix-a" ~inject:[] ~ports:[ Port.decl mix ] ~optional:[] ~provide:[]
      (put_port mix (L.args (m "args" "A")) (put_port mix (L.result (m "result" "A")) done_) : ([ `Mix ], _, _) prog)

  let mix_b =
    plugin ~name:"mix-b" ~inject:[] ~ports:[ Port.decl mix ] ~optional:[] ~provide:[]
      (put_port mix (L.claim ~prio:1 (m "claim" "B") ~run:(m "run" "B")) done_ : ([ `Mix ], _, _) prog)

  let mix_b2 =
    plugin ~name:"mix-b2" ~inject:[] ~ports:[ Port.decl mix ] ~optional:[] ~provide:[]
      (put_port mix (L.claim ~prio:1 (m "claim" "B") ~run:(m "run" "B2")) done_ : ([ `Mix ], _, _) prog)

  let mix_o =
    plugin ~name:"mix-o" ~inject:[] ~ports:[ Port.decl mix ] ~optional:[] ~provide:[]
      (put_port mix (L.observe (m "observe" "O")) (put_port mix (L.around (m "around" "O")) done_) : ([ `Mix ], _, _) prog)

  let obj_ =
    plugin ~name:"layer-obj" ~inject:[] ~ports:[ Port.decl obj ] ~optional:[] ~provide:[]
      (put_port obj (L.obj ~prio:2 ~greet:(L.wrap_m (g "J")) ~mix:(L.result_m (m "result" "J")) ()) done_
        : ([ `Obj ], _, _) prog)

  let out_ =
    plugin ~name:"layer-out" ~inject:[] ~ports:[ Port.decl greet ] ~optional:[] ~provide:[]
      (put_port greet (L.wrap ~outside:[ "layer-hi" ] (g "K")) done_ : ([ `Greet ], _, _) prog)

  let sig_ =
    plugin ~name:"layer-sig" ~inject:[] ~ports:[ Port.decl greet ] ~optional:[] ~provide:[]
      (put_port greet (L.wrap ~arity:1 (g "S")) done_ : ([ `Greet ], _, _) prog)

  let plugins = [ a; b; a2; hi; twice; c; mix_a; mix_b; mix_b2; mix_o; obj_; out_; sig_ ]
end
