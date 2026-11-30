
(** val negb : bool -> bool **)

let negb = function
| true -> false
| false -> true

(** val fst : ('a1 * 'a2) -> 'a1 **)

let fst = function
| (x, _) -> x

(** val snd : ('a1 * 'a2) -> 'a2 **)

let snd = function
| (_, y) -> y



(** val bool_dec : bool -> bool -> bool **)

let bool_dec b1 b2 =
  if b1 then if b2 then true else false else if b2 then false else true

(** val eqb : bool -> bool -> bool **)

let eqb b1 b2 =
  if b1 then b2 else if b2 then false else true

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

(** val nth : int -> 'a1 list -> 'a1 -> 'a1 **)

let rec nth n l default =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> match l with
              | [] -> default
              | x :: _ -> x)
    (fun m -> match l with
              | [] -> default
              | _ :: l' -> nth m l' default)
    n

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

(** val etag : ('a1, 'a2, 'a3) entry -> 'a1 **)

let etag e =
  fst (fst e)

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

(** val teqb : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 -> bool **)

let teqb tag_eq_dec x y =
  if tag_eq_dec x y then true else false

(** val neqb : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 -> bool **)

let neqb name_eq_dec x y =
  if name_eq_dec x y then true else false

type ('tag, 'v) res =
| RAbsent
| ROne of 'tag * 'v
| RConflict

(** val visible_to :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> 'a1 ->
    'a2 -> ('a1, 'a2, 'a3) entry -> bool **)

let visible_to tag_eq_dec name_eq_dec public q x e =
  (&&) (neqb name_eq_dec (ename e) x)
    ((||) (public x) (teqb tag_eq_dec (etag e) q))

(** val top :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
    ('a3 -> int) -> ('a1, 'a2, 'a3) entry list -> ('a1, 'a2, 'a3) entry list **)

let top tag_eq_dec name_eq_dec v_eq_dec prio l =
  let m = list_max (map (fun e -> prio (eval e)) l) in
  nodup (entry_eq_dec tag_eq_dec name_eq_dec v_eq_dec)
    (filter (fun e -> (=) (prio (eval e)) m) l)

(** val classify : ('a1, 'a2, 'a3) entry list -> ('a1, 'a3) res **)

let classify = function
| [] -> RAbsent
| e :: l0 ->
  (match l0 with
   | [] -> ROne ((etag e), (eval e))
   | _ :: _ -> RConflict)

(** val resolve :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
    ('a2 -> bool) -> ('a3 -> int) -> ('a1, 'a2, 'a3) entry list -> 'a1 -> 'a2
    -> ('a1, 'a3) res **)

let resolve tag_eq_dec name_eq_dec v_eq_dec public prio s q x =
  classify
    (top tag_eq_dec name_eq_dec v_eq_dec prio
      (filter (visible_to tag_eq_dec name_eq_dec public q x) s))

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

(** val parties :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
    ('a2 -> bool) -> ('a3 -> int) -> (('a1, 'a2, 'a3) entry -> ('a1, 'a2,
    'a3) entry -> bool) -> ('a1, 'a2, 'a3) entry list -> 'a1 -> 'a2 -> ('a1,
    'a2, 'a3) entry list **)

let parties tag_eq_dec name_eq_dec v_eq_dec public prio ele s q x =
  isort ele
    (top tag_eq_dec name_eq_dec v_eq_dec prio
      (filter (visible_to tag_eq_dec name_eq_dec public q x) s))

type cName = bool * int

(** val cname_eq_dec : cName -> cName -> bool **)

let cname_eq_dec x y =
  let (a, b) = x in
  let (b0, n) = y in if bool_dec a b0 then (=) b n else false

type cEntry = (int, cName, int) entry

(** val cprio : int list -> int -> int **)

let cprio prios v =
  nth v prios 0

(** val bltb : bool -> bool -> bool **)

let bltb a b =
  (&&) (negb a) b

(** val nlex : cName -> cName -> bool **)

let nlex a b =
  (||) (bltb (fst a) (fst b))
    ((&&) (eqb (fst a) (fst b)) (Nat.ltb (snd a) (snd b)))

(** val ctie : cEntry -> cEntry -> bool **)

let ctie a b =
  let (p, va) = a in
  let (ta, na) = p in
  let (p0, vb) = b in
  let (tb, nb) = p0 in
  (||) (Nat.ltb ta tb)
    ((&&) ((=) ta tb)
      ((||) (nlex na nb)
        ((&&) ((&&) (eqb (fst na) (fst nb)) ((=) (snd na) (snd nb)))
          ((<=) va vb))))

(** val cele : int list -> cEntry -> cEntry -> bool **)

let cele prios =
  prio_le (fun e -> cprio prios (snd e)) ctie

(** val cresolve :
    int list -> cEntry list -> int -> cName -> (int, int) res **)

let cresolve prios s q x =
  resolve (=) cname_eq_dec (=) fst (cprio prios) s q x

(** val cparties : int list -> cEntry list -> int -> cName -> cEntry list **)

let cparties prios s q x =
  parties (=) cname_eq_dec (=) fst (cprio prios) (cele prios) s q x

(** val cchain : int list -> cEntry list -> cName -> cEntry list **)

let cchain prios s x =
  chain cname_eq_dec (cele prios) s x
