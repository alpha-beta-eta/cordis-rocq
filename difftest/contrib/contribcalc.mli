
val negb : bool -> bool

val fst : ('a1 * 'a2) -> 'a1

val snd : ('a1 * 'a2) -> 'a2



val bool_dec : bool -> bool -> bool

val eqb : bool -> bool -> bool

module Nat :
 sig
  val ltb : int -> int -> bool
 end

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val nth : int -> 'a1 list -> 'a1 -> 'a1

val in_dec : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> bool

val fold_right : ('a2 -> 'a1 -> 'a1) -> 'a1 -> 'a2 list -> 'a1

val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list

val nodup : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list

val list_max : int list -> int

type ('tag, 'name, 'v) entry = ('tag * 'name) * 'v

val etag : ('a1, 'a2, 'a3) entry -> 'a1

val ename : ('a1, 'a2, 'a3) entry -> 'a2

val eval : ('a1, 'a2, 'a3) entry -> 'a3

val entry_eq_dec :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
  ('a1, 'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry -> bool

val teqb : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 -> bool

val neqb : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 -> bool

type ('tag, 'v) res =
| RAbsent
| ROne of 'tag * 'v
| RConflict

val visible_to :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> 'a1 -> 'a2
  -> ('a1, 'a2, 'a3) entry -> bool

val top :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
  ('a3 -> int) -> ('a1, 'a2, 'a3) entry list -> ('a1, 'a2, 'a3) entry list

val classify : ('a1, 'a2, 'a3) entry list -> ('a1, 'a3) res

val resolve :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
  ('a2 -> bool) -> ('a3 -> int) -> ('a1, 'a2, 'a3) entry list -> 'a1 -> 'a2
  -> ('a1, 'a3) res

val insert : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> 'a1 list

val isort : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list

val prio_le : ('a1 -> int) -> ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 -> bool

val chain :
  ('a2 -> 'a2 -> bool) -> (('a1, 'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry ->
  bool) -> ('a1, 'a2, 'a3) entry list -> 'a2 -> ('a1, 'a2, 'a3) entry list

val parties :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
  ('a2 -> bool) -> ('a3 -> int) -> (('a1, 'a2, 'a3) entry -> ('a1, 'a2, 'a3)
  entry -> bool) -> ('a1, 'a2, 'a3) entry list -> 'a1 -> 'a2 -> ('a1, 'a2,
  'a3) entry list

type cName = bool * int

val cname_eq_dec : cName -> cName -> bool

type cEntry = (int, cName, int) entry

val cprio : int list -> int -> int

val bltb : bool -> bool -> bool

val nlex : cName -> cName -> bool

val ctie : cEntry -> cEntry -> bool

val cele : int list -> cEntry -> cEntry -> bool

val cresolve : int list -> cEntry list -> int -> cName -> (int, int) res

val cparties : int list -> cEntry list -> int -> cName -> cEntry list

val cchain : int list -> cEntry list -> cName -> cEntry list
