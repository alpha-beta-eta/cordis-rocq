
(** val fst : ('a1 * 'a2) -> 'a1 **)

let fst = function
| (x, _) -> x

(** val snd : ('a1 * 'a2) -> 'a2 **)

let snd = function
| (_, y) -> y



module Nat =
 struct
  (** val ltb : int -> int -> bool **)

  let ltb n m =
    (<=) (Stdlib.Int.succ n) m
 end

(** val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list **)

let rec map f = function
| [] -> []
| a :: l0 -> (f a) :: (map f l0)

(** val in_dec : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> bool **)

let rec in_dec h a = function
| [] -> false
| y :: l0 -> let s = h y a in if s then true else in_dec h a l0

(** val fold_right : ('a2 -> 'a1 -> 'a1) -> 'a1 -> 'a2 list -> 'a1 **)

let rec fold_right f a0 = function
| [] -> a0
| b :: l0 -> f b (fold_right f a0 l0)

(** val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list **)

let rec filter f = function
| [] -> []
| x :: l0 -> if f x then x :: (filter f l0) else filter f l0

(** val nodup : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list **)

let rec nodup decA = function
| [] -> []
| x :: xs -> if in_dec decA x xs then nodup decA xs else x :: (nodup decA xs)

(** val list_max : int list -> int **)

let list_max l =
  fold_right Stdlib.max 0 l

type ('tag, 'name, 'v) entry = ('tag * 'name) * 'v

(** val ename : ('a1, 'a2, 'a3) entry -> 'a2 **)

let ename e =
  snd (fst e)

(** val eval : ('a1, 'a2, 'a3) entry -> 'a3 **)

let eval =
  snd

(** val entry_eq_dec :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
    ('a1, 'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry -> bool **)

let entry_eq_dec tag_eq_dec name_eq_dec v_eq_dec x y =
  let (p, v) = x in
  let (t, n) = p in
  let (p0, v0) = y in
  let (t0, n0) = p0 in
  let s = tag_eq_dec t t0 in
  if s
  then let s0 = name_eq_dec n n0 in if s0 then v_eq_dec v v0 else false
  else false

(** val neqb : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 -> bool **)

let neqb name_eq_dec x y =
  if name_eq_dec x y then true else false

(** val top :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
    ('a3 -> int) -> ('a1, 'a2, 'a3) entry list -> ('a1, 'a2, 'a3) entry list **)

let top tag_eq_dec name_eq_dec v_eq_dec prio l =
  let m = list_max (map (fun e -> prio (eval e)) l) in
  nodup (entry_eq_dec tag_eq_dec name_eq_dec v_eq_dec)
    (filter (fun e -> (=) (prio (eval e)) m) l)

(** val insert : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> 'a1 list **)

let rec insert le e = function
| [] -> e :: []
| x :: r -> if le e x then e :: (x :: r) else x :: (insert le e r)

(** val isort : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list **)

let rec isort le = function
| [] -> []
| x :: r -> insert le x (isort le r)

(** val prio_le :
    ('a1 -> int) -> ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 -> bool **)

let prio_le key tie a b =
  (||) (Nat.ltb (key b) (key a)) ((&&) ((=) (key a) (key b)) (tie a b))

(** val chain :
    ('a2 -> 'a2 -> bool) -> (('a1, 'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry
    -> bool) -> ('a1, 'a2, 'a3) entry list -> 'a2 -> ('a1, 'a2, 'a3) entry
    list **)

let chain name_eq_dec ele s x =
  isort ele (filter (fun e -> neqb name_eq_dec (ename e) x) s)

(** val on :
    ('a2 -> 'a2 -> bool) -> 'a2 -> ('a1, 'a2, 'a3) entry list -> ('a1, 'a2,
    'a3) entry list **)

let on name_eq_dec x s =
  filter (fun e -> neqb name_eq_dec (ename e) x) s

(** val vals :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
    ('a3 -> int) -> ('a4 -> 'a4 -> bool) -> ('a3 -> 'a4) -> ('a1, 'a2, 'a3)
    entry list -> 'a2 -> 'a4 list **)

let vals tag_eq_dec name_eq_dec v_eq_dec prio val_eq_dec lval s x =
  nodup val_eq_dec
    (map (fun e -> lval (eval e))
      (top tag_eq_dec name_eq_dec v_eq_dec prio (on name_eq_dec x s)))

(** val pick : 'a1 -> 'a1 list -> 'a1 **)

let pick base = function
| [] -> base
| v :: l0 -> (match l0 with
              | [] -> v
              | _ :: _ -> base)

(** val eff_val :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
    ('a3 -> int) -> ('a4 -> 'a4 -> bool) -> ('a3 -> 'a4) -> ('a1, 'a2, 'a3)
    entry list -> 'a2 -> 'a4 -> 'a4 **)

let eff_val tag_eq_dec name_eq_dec v_eq_dec prio val_eq_dec lval s x base =
  pick base (vals tag_eq_dec name_eq_dec v_eq_dec prio val_eq_dec lval s x)

(** val lparties :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
    ('a3 -> int) -> (('a1, 'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry -> bool)
    -> ('a4 -> 'a4 -> bool) -> ('a3 -> 'a4) -> ('a1, 'a2, 'a3) entry list ->
    'a2 -> ('a1, 'a2, 'a3) entry list **)

let lparties tag_eq_dec name_eq_dec v_eq_dec prio ele val_eq_dec lval s x =
  match vals tag_eq_dec name_eq_dec v_eq_dec prio val_eq_dec lval s x with
  | [] -> []
  | _ :: l ->
    (match l with
     | [] -> []
     | _ :: _ ->
       isort ele
         (top tag_eq_dec name_eq_dec v_eq_dec prio (on name_eq_dec x s)))

(** val eff_wrap :
    ('a2 -> 'a2 -> bool) -> (('a1, 'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry
    -> bool) -> ('a3 -> 'a4 -> 'a4) -> ('a1, 'a2, 'a3) entry list -> 'a2 ->
    'a4 -> 'a4 **)

let eff_wrap name_eq_dec ele lwrap s x base =
  fold_right (fun e acc -> lwrap (eval e) acc) base
    (chain name_eq_dec ele s x)

type lV = (int * int) * int

(** val lv_eq_dec : lV -> lV -> bool **)

let lv_eq_dec x y =
  let (a, b) = x in
  let (p, n) = y in
  if let (a0, b0) = a in
     let (n0, n1) = p in if (=) a0 n0 then (=) b0 n1 else false
  then (=) b n
  else false

type lEntry = (int, int, lV) entry

(** val lprio : lV -> int **)

let lprio = function
| (p0, _) -> let (p, _) = p0 in p

(** val lvalue : lV -> int **)

let lvalue = function
| (_, x) -> x

(** val lpush : lV -> int list -> int list **)

let lpush v d =
  (lvalue v) :: d

(** val ltie : lEntry -> lEntry -> bool **)

let ltie a b =
  let (p, l) = a in
  let (ta, na) = p in
  let (p0, va) = l in
  let (_, sa) = p0 in
  let (p1, l0) = b in
  let (tb, nb) = p1 in
  let (p2, vb) = l0 in
  let (_, sb) = p2 in
  (||) (Nat.ltb ta tb)
    ((&&) ((=) ta tb)
      ((||) (Nat.ltb sa sb)
        ((&&) ((=) sa sb)
          ((||) (Nat.ltb na nb) ((&&) ((=) na nb) ((<=) va vb))))))

(** val lele : lEntry -> lEntry -> bool **)

let lele =
  prio_le (fun e -> lprio (snd e)) ltie

(** val leff_val : lEntry list -> int -> int -> int **)

let leff_val s x base =
  eff_val (=) (=) lv_eq_dec lprio (=) lvalue s x base

(** val lparties' : lEntry list -> int -> lEntry list **)

let lparties' s x =
  lparties (=) (=) lv_eq_dec lprio lele (=) lvalue s x

(** val leff_wrap : lEntry list -> int -> int list **)

let leff_wrap s x =
  eff_wrap (=) lele lpush s x []
