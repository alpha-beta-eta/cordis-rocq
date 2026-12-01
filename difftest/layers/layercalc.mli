
val negb : bool -> bool

val fst : ('a1 * 'a2) -> 'a1

val snd : ('a1 * 'a2) -> 'a2

val length : 'a1 list -> int

val app : 'a1 list -> 'a1 list -> 'a1 list

val add : int -> int -> int

val mul : int -> int -> int



module Nat :
 sig
  val sub : int -> int -> int

  val ltb : int -> int -> bool

  val divmod : int -> int -> int -> int -> int * int

  val div : int -> int -> int

  val modulo : int -> int -> int
 end

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val in_dec : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> bool

val rev : 'a1 list -> 'a1 list

val fold_left : ('a1 -> 'a2 -> 'a1) -> 'a2 list -> 'a1 -> 'a1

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

val neqb : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 -> bool

val top :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
  ('a3 -> int) -> ('a1, 'a2, 'a3) entry list -> ('a1, 'a2, 'a3) entry list

val insert : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> 'a1 list

val isort : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list

val rm : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> 'a1 list

val minb : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 -> 'a1

val pick : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 option

val blocked : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 -> bool

val cands : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list

val go :
  ('a1 -> 'a1 -> bool) -> ('a1 -> 'a1 -> bool) -> ('a1 -> 'a1 -> bool) -> int
  -> 'a1 list -> 'a1 list * bool

val csort :
  ('a1 -> 'a1 -> bool) -> ('a1 -> 'a1 -> bool) -> ('a1 -> 'a1 -> bool) -> 'a1
  list -> 'a1 list

val cbroken :
  ('a1 -> 'a1 -> bool) -> ('a1 -> 'a1 -> bool) -> ('a1 -> 'a1 -> bool) -> 'a1
  list -> bool

val prio_le : ('a1 -> int) -> ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 -> bool

val chain :
  ('a2 -> 'a2 -> bool) -> (('a1, 'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry ->
  bool) -> ('a1, 'a2, 'a3) entry list -> 'a2 -> ('a1, 'a2, 'a3) entry list

val on :
  ('a2 -> 'a2 -> bool) -> 'a2 -> ('a1, 'a2, 'a3) entry list -> ('a1, 'a2,
  'a3) entry list

val vals :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
  ('a3 -> int) -> ('a4 -> 'a4 -> bool) -> ('a3 -> 'a4) -> ('a1, 'a2, 'a3)
  entry list -> 'a2 -> 'a4 list

val pick0 : 'a1 -> 'a1 list -> 'a1

val eff_val :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
  ('a3 -> int) -> ('a4 -> 'a4 -> bool) -> ('a3 -> 'a4) -> ('a1, 'a2, 'a3)
  entry list -> 'a2 -> 'a4 -> 'a4

val lparties :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
  ('a3 -> int) -> (('a1, 'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry -> bool) ->
  ('a4 -> 'a4 -> bool) -> ('a3 -> 'a4) -> ('a1, 'a2, 'a3) entry list -> 'a2
  -> ('a1, 'a2, 'a3) entry list

val eff_wrap :
  ('a2 -> 'a2 -> bool) -> (('a1, 'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry ->
  bool) -> ('a3 -> 'a4 -> 'a4) -> ('a1, 'a2, 'a3) entry list -> 'a2 -> 'a4 ->
  'a4

val tied_with :
  ('a1 -> 'a1 -> bool) -> ('a3 -> int) -> ('a1, 'a2, 'a3) entry list -> ('a1,
  'a2, 'a3) entry -> bool

val ties :
  ('a1 -> 'a1 -> bool) -> ('a3 -> int) -> ('a1, 'a2, 'a3) entry list -> ('a1,
  'a2, 'a3) entry list

val wparties :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> int) -> (('a1, 'a2,
  'a3) entry -> ('a1, 'a2, 'a3) entry -> bool) -> ('a1, 'a2, 'a3) entry list
  -> 'a2 -> ('a1, 'a2, 'a3) entry list

val tmem : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> bool

val lbefore :
  ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 list) -> ('a1, 'a2, 'a3) entry -> ('a1,
  'a2, 'a3) entry -> bool

val rle :
  (('a1, 'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry -> bool) -> ('a1, 'a2, 'a3)
  entry -> ('a1, 'a2, 'a3) entry -> bool

val rbefore :
  ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 list) -> ('a1, 'a2, 'a3) entry -> ('a1,
  'a2, 'a3) entry -> bool

val cchain :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
  (('a1, 'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry -> bool) -> ('a3 -> 'a1
  list) -> ('a1, 'a2, 'a3) entry list -> 'a2 -> ('a1, 'a2, 'a3) entry list

val cbroken_at :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
  (('a1, 'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry -> bool) -> ('a3 -> 'a1
  list) -> ('a1, 'a2, 'a3) entry list -> 'a2 -> bool

val eff_wrap_c :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
  (('a1, 'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry -> bool) -> ('a3 -> 'a4 ->
  'a4) -> ('a3 -> 'a1 list) -> ('a1, 'a2, 'a3) entry list -> 'a2 -> 'a4 -> 'a4

type ('a, 'rs) role =
| RObserve
| RArgs of ('a -> 'a)
| RClaim of ('a -> bool) * ('a -> 'rs)
| RResult of ('a -> 'rs -> 'rs)
| RAround

val targ : ('a3 -> ('a4, 'a5) role) -> ('a1, 'a2, 'a3) entry -> 'a4 -> 'a4

val args_of :
  ('a3 -> ('a4, 'a5) role) -> ('a1, 'a2, 'a3) entry list -> 'a4 -> 'a4

val claims : ('a3 -> ('a4, 'a5) role) -> 'a4 -> ('a1, 'a2, 'a3) entry -> bool

val claimers :
  ('a3 -> ('a4, 'a5) role) -> ('a1, 'a2, 'a3) entry list -> 'a4 -> ('a1, 'a2,
  'a3) entry list

val run_claim :
  ('a3 -> ('a4, 'a5) role) -> ('a1, 'a2, 'a3) entry -> 'a4 -> 'a5 -> 'a5

val pick_run :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
  ('a3 -> int) -> ('a3 -> ('a4, 'a5) role) -> ('a1, 'a2, 'a3) entry list ->
  ('a4 -> 'a5) -> 'a4 -> 'a5

val tres :
  ('a3 -> ('a4, 'a5) role) -> 'a4 -> ('a1, 'a2, 'a3) entry -> 'a5 -> 'a5

val res_of :
  ('a3 -> ('a4, 'a5) role) -> ('a1, 'a2, 'a3) entry list -> 'a4 -> 'a5 -> 'a5

val eff_comb :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
  ('a3 -> int) -> (('a1, 'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry -> bool) ->
  ('a3 -> ('a4, 'a5) role) -> ('a1, 'a2, 'a3) entry list -> 'a2 -> ('a4 ->
  'a5) -> 'a4 -> 'a5

val eff_comb_c :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
  ('a3 -> int) -> (('a1, 'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry -> bool) ->
  ('a3 -> 'a1 list) -> ('a3 -> ('a4, 'a5) role) -> ('a1, 'a2, 'a3) entry list
  -> 'a2 -> ('a4 -> 'a5) -> 'a4 -> 'a5

val is_args : ('a3 -> ('a4, 'a5) role) -> ('a1, 'a2, 'a3) entry -> bool

val is_result : ('a3 -> ('a4, 'a5) role) -> ('a1, 'a2, 'a3) entry -> bool

val cparties :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> int) -> (('a1, 'a2,
  'a3) entry -> ('a1, 'a2, 'a3) entry -> bool) -> ('a3 -> ('a4, 'a5) role) ->
  ('a1, 'a2, 'a3) entry list -> 'a2 -> ('a1, 'a2, 'a3) entry list

type lV = (int * int) * int

val lv_eq_dec : lV -> lV -> bool

type lEntry = (int, int, lV) entry

val lprio : lV -> int

val lvalue : lV -> int

val lpush : lV -> int list -> int list

val ltie : lEntry -> lEntry -> bool

val lele : lEntry -> lEntry -> bool

val leff_val : lEntry list -> int -> int -> int

val lparties' : lEntry list -> int -> lEntry list

val leff_wrap : lEntry list -> int -> int list

val lrole : lV -> (int, int list) role

val louter : lV -> int list

val leff_wrap_c : lEntry list -> int -> int list

val lcbroken : lEntry list -> int -> bool

val lwparties : lEntry list -> int -> lEntry list

val lcparties : lEntry list -> int -> lEntry list

val leff_comb_c : lEntry list -> int -> int -> int list

val leff_comb : lEntry list -> int -> int -> int list
