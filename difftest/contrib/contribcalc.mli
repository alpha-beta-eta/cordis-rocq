
val negb : bool -> bool

val fst : ('a1 * 'a2) -> 'a1

val snd : ('a1 * 'a2) -> 'a2

val length : 'a1 list -> int

val app : 'a1 list -> 'a1 list -> 'a1 list

val add : int -> int -> int

val mul : int -> int -> int



val bool_dec : bool -> bool -> bool

val eqb : bool -> bool -> bool

module Nat :
 sig
  val ltb : int -> int -> bool

  val min : int -> int -> int
 end

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val nth : int -> 'a1 list -> 'a1 -> 'a1

val in_dec : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> bool

val list_eq_dec : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list -> bool

val flat_map : ('a1 -> 'a2 list) -> 'a1 list -> 'a2 list

val fold_right : ('a2 -> 'a1 -> 'a1) -> 'a1 -> 'a2 list -> 'a1

val existsb : ('a1 -> bool) -> 'a1 list -> bool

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

type 'name guard =
| GTrue
| GHas of 'name
| GNot of 'name guard
| GAnd of 'name guard * 'name guard
| GOr of 'name guard * 'name guard

type ('tag, 'v) gRes =
| GOk of ('tag, 'v) res
| GUnstrat

val eguard : ('a3 -> 'a2 guard) -> ('a1, 'a2, 'a3) entry -> 'a2 guard

val holds :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> ('a1, 'a2,
  'a3) entry list -> 'a1 -> 'a2 guard -> bool

val flip : (bool * 'a1) -> bool * 'a1

val atoms : 'a1 guard -> (bool * 'a1) list

type ('tag, 'name) node = 'name * 'tag option

val node_eq_dec :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a1, 'a2) node -> ('a1,
  'a2) node -> bool

val nodeb :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a1, 'a2) node -> ('a1,
  'a2) node -> bool

val node_of_atom : ('a2 -> bool) -> 'a1 -> 'a2 -> ('a1, 'a2) node

val enode : ('a2 -> bool) -> ('a1, 'a2, 'a3) entry -> ('a1, 'a2) node

val anodes :
  ('a2 -> bool) -> ('a3 -> 'a2 guard) -> ('a1, 'a2, 'a3) entry -> ('a1, 'a2)
  node list

val nodes :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> ('a3 ->
  'a2 guard) -> ('a1, 'a2, 'a3) entry list -> ('a1, 'a2) node list

val cap :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> ('a3 ->
  'a2 guard) -> ('a1, 'a2, 'a3) entry list -> int

val dlt : bool -> int

val succs :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> ('a3 ->
  'a2 guard) -> ('a1, 'a2, 'a3) entry list -> (('a1, 'a2) node -> int) ->
  ('a1, 'a2) node -> int list

val fuel :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> ('a3 ->
  'a2 guard) -> ('a1, 'a2, 'a3) entry list -> int

val lookup :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> (('a1, 'a2) node * int)
  list -> ('a1, 'a2) node -> int

val tstep_with :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> ('a3 ->
  'a2 guard) -> int -> ('a1, 'a2) node list -> ('a1, 'a2, 'a3) entry list ->
  (('a1, 'a2) node * int) list -> (('a1, 'a2) node * int) list

val tstep :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> ('a3 ->
  'a2 guard) -> ('a1, 'a2, 'a3) entry list -> (('a1, 'a2) node * int) list ->
  (('a1, 'a2) node * int) list

val tconv :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> ('a3 ->
  'a2 guard) -> ('a1, 'a2, 'a3) entry list -> int -> (('a1, 'a2) node * int)
  list -> (('a1, 'a2) node * int) list

val rank_tbl :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> ('a3 ->
  'a2 guard) -> ('a1, 'a2, 'a3) entry list -> (('a1, 'a2) node * int) list

val rank :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> ('a3 ->
  'a2 guard) -> ('a1, 'a2, 'a3) entry list -> ('a1, 'a2) node -> int

val bad :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> ('a3 ->
  'a2 guard) -> ('a1, 'a2, 'a3) entry list -> ('a1, 'a2) node -> bool

val memb :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
  ('a1, 'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry list -> bool

val ck :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> ('a3 ->
  'a2 guard) -> (('a1, 'a2) node -> int) -> int -> int -> ('a1, 'a2, 'a3)
  entry list -> ('a1, 'a2, 'a3) entry -> bool

val sstep :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
  ('a1, 'a2, 'a3) entry list -> (('a1, 'a2, 'a3) entry list -> ('a1, 'a2,
  'a3) entry -> bool) -> ('a1, 'a2, 'a3) entry list -> ('a1, 'a2, 'a3) entry
  list

val siter :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
  ('a1, 'a2, 'a3) entry list -> (('a1, 'a2, 'a3) entry list -> ('a1, 'a2,
  'a3) entry -> bool) -> int -> ('a1, 'a2, 'a3) entry list -> ('a1, 'a2, 'a3)
  entry list

val strata :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
  ('a2 -> bool) -> ('a3 -> 'a2 guard) -> ('a1, 'a2, 'a3) entry list -> (('a1,
  'a2) node -> int) -> int -> int -> ('a1, 'a2, 'a3) entry list

val eff_tbl :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
  ('a2 -> bool) -> ('a3 -> 'a2 guard) -> ('a1, 'a2, 'a3) entry list -> (('a1,
  'a2) node * int) list -> int -> ('a1, 'a2, 'a3) entry list

val effective :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
  ('a2 -> bool) -> ('a3 -> 'a2 guard) -> ('a1, 'a2, 'a3) entry list -> ('a1,
  'a2, 'a3) entry list

val gresolve :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
  ('a2 -> bool) -> ('a3 -> int) -> ('a3 -> 'a2 guard) -> ('a1, 'a2, 'a3)
  entry list -> 'a1 -> 'a2 -> ('a1, 'a3) gRes

val gchain :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
  ('a2 -> bool) -> ('a3 -> 'a2 guard) -> (('a1, 'a2, 'a3) entry -> ('a1, 'a2,
  'a3) entry -> bool) -> ('a1, 'a2, 'a3) entry list -> 'a2 -> ('a1, 'a2, 'a3)
  entry list

val gparties :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
  ('a2 -> bool) -> ('a3 -> int) -> ('a3 -> 'a2 guard) -> (('a1, 'a2, 'a3)
  entry -> ('a1, 'a2, 'a3) entry -> bool) -> ('a1, 'a2, 'a3) entry list ->
  'a1 -> 'a2 -> ('a1, 'a2, 'a3) entry list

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

val cguard : cName guard list -> int -> cName guard

val cgresolve :
  cName guard list -> int list -> cEntry list -> int -> cName -> (int, int)
  gRes

val cgchain :
  cName guard list -> int list -> cEntry list -> cName -> cEntry list

val cgparties :
  cName guard list -> int list -> cEntry list -> int -> cName -> cEntry list
