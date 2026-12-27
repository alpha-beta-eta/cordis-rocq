
val length : 'a1 list -> int

val app : 'a1 list -> 'a1 list -> 'a1 list

module Nat :
 sig
  val min : int -> int -> int

  val iter : int -> ('a1 -> 'a1) -> 'a1 -> 'a1
 end

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val repeat : 'a1 -> int -> 'a1 list

val in_dec : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> bool

val list_eq_dec : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list -> bool

val flat_map : ('a1 -> 'a2 list) -> 'a1 list -> 'a2 list

val existsb : ('a1 -> bool) -> 'a1 list -> bool

val nodup : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list

type ('k, 'e) rd =
| RKey of 'k
| ROpt of 'k
| RExt of 'e
| RLoc of bool

type ('k, 'e, 'c0) stmt =
| SDone
| SFail
| SRead of ('k, 'e) rd * ('k, 'e, 'c0) stmt
| SPut of 'k * 'e * ('k, 'e, 'c0) stmt
| SEff of 'e * ('k, 'e, 'c0) stmt
| SProv of 'k * 'e * ('k, 'e, 'c0) stmt
| SSpawn of 'c0 * ('k, 'e, 'c0) stmt
| SOn of ('k, 'e, 'c0) stmt * ('k, 'e, 'c0) stmt
| SIf of 'e * ('k, 'e, 'c0) stmt * ('k, 'e, 'c0) stmt
| SSeq of ('k, 'e, 'c0) stmt * ('k, 'e, 'c0) stmt
| SLoop of 'e * int * ('k, 'e, 'c0) stmt
| STry of ('k, 'e, 'c0) stmt * ('k, 'e, 'c0) stmt
| SPar of ('k, 'e, 'c0) stmt list
| SAwait of 'k * ('k, 'e, 'c0) stmt

type cSt = int list

val incr : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 -> cSt -> cSt

val dd : cSt list -> cSt list

val step1 : (cSt list -> cSt list) -> cSt list -> cSt list

val outs :
  ('a1 -> 'a1 -> bool) -> 'a1 list -> ('a1, 'a2, 'a3) stmt -> cSt list -> cSt
  list

val cnt : ('a1 -> 'a1 -> bool) -> 'a1 list -> cSt -> 'a1 -> int

val zeros : 'a1 list -> cSt

val i1_errors :
  ('a1 -> 'a1 -> bool) -> 'a1 list -> ('a1, 'a2, 'a3) stmt -> ('a1 * bool)
  list
