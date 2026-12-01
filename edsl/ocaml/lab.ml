(* lab.ml —— 测试用的宿主 lab 的层目标 (docs/LAYERS.md), 与 ../hosts/lab.json 及 ../runtime/lab.js 是同一张表.

   层目标是可 put 的端口, 形状由层的种类决定: 值层 { set, prio? }, 包装层 { wrap, prio? }.
   knob 是值层, 值域 a b c: set 只收这三个多态变体之一, 所以值域外的值是类型错误 (Racket 版在展开期查字面量).
   greet 是包装层: wrap 收一个值 (通常是载荷闭包 js ...). mix 是组合层, 每种角色一个构造子. 层目标只能写进 ?ports (总在场); 写进 ?optional_ports
   类型上拦不住, 运行时 put 即失败. *)
open Sym

type knob_layer = Knob_layer
type greet_layer = Greet_layer
type mix_layer = Mix_layer

let host = "lab"
let knob : ([> `Knob ], knob_layer put_cap) Port.t = Port.v ~host "knob"
let greet : ([> `Greet ], greet_layer put_cap) Port.t = Port.v ~host "greet"
let mix : ([> `Mix ], mix_layer put_cap) Port.t = Port.v ~host "mix"

module Make (S : Sym.S) = struct
  open S

  let prio_of = function Some n -> [ ("prio", int n) ] | None -> []

  (* 接口要求: ?arity 给出层要求的 sig.arity, 与端口表里目标的 sig 核对 (运行时 put 时查) *)
  let sig_of = function Some n -> [ ("sig", record [ ("arity", int n) ]) ] | None -> []

  (* knob: { set, prio? } *)
  let set ?prio (v : [ `A | `B | `C ]) : knob_layer arg =
    shaped ((("set", str (match v with `A -> "a" | `B -> "b" | `C -> "c")) :: prio_of prio))

  (* greet: { wrap, prio? } *)
  let wrap ?prio ?arity f : greet_layer arg = shaped ((("wrap", f) :: prio_of prio) @ sig_of arity)

  (* mix: 组合层 (docs/LAYERS.md 2.3), 五种角色各一个构造子, 都收载荷闭包 *)
  let observe ?prio f : mix_layer arg = shaped (("observe", f) :: prio_of prio)
  let args ?prio f : mix_layer arg = shaped (("args", f) :: prio_of prio)
  let claim ?prio p ~run : mix_layer arg = shaped (("claim", p) :: ("run", run) :: prio_of prio)
  let result ?prio f : mix_layer arg = shaped (("result", f) :: prio_of prio)
  let around ?prio f : mix_layer arg = shaped (("around", f) :: prio_of prio)
end
