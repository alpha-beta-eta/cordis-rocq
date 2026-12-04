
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

(** val length : 'a1 list -> int **)

let rec length = function
| [] -> 0
| _ :: l' -> Stdlib.Int.succ (length l')

(** val app : 'a1 list -> 'a1 list -> 'a1 list **)

let rec app l m =
  match l with
  | [] -> m
  | a :: l1 -> a :: (app l1 m)

(** val add : int -> int -> int **)

let rec add = (+)

(** val mul : int -> int -> int **)

let rec mul = ( * )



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

  (** val min : int -> int -> int **)

  let rec min n m =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> 0)
      (fun n' ->
      (fun fO fS n -> if n=0 then fO () else fS (n-1))
        (fun _ -> 0)
        (fun m' -> Stdlib.Int.succ (min n' m'))
        m)
      n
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

(** val list_eq_dec : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list -> bool **)

let rec list_eq_dec eq_dec l l' =
  match l with
  | [] -> (match l' with
           | [] -> true
           | _ :: _ -> false)
  | y :: l0 ->
    (match l' with
     | [] -> false
     | a :: l1 -> if eq_dec y a then list_eq_dec eq_dec l0 l1 else false)

(** val flat_map : ('a1 -> 'a2 list) -> 'a1 list -> 'a2 list **)

let rec flat_map f = function
| [] -> []
| x :: l0 -> app (f x) (flat_map f l0)

(** val fold_right : ('a2 -> 'a1 -> 'a1) -> 'a1 -> 'a2 list -> 'a1 **)

let rec fold_right f a0 = function
| [] -> a0
| b :: l0 -> f b (fold_right f a0 l0)

(** val existsb : ('a1 -> bool) -> 'a1 list -> bool **)

let rec existsb f = function
| [] -> false
| a :: l0 -> (||) (f a) (existsb f l0)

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

type 'name guard =
| GTrue
| GHas of 'name
| GNot of 'name guard
| GAnd of 'name guard * 'name guard
| GOr of 'name guard * 'name guard

type ('tag, 'v) gRes =
| GOk of ('tag, 'v) res
| GUnstrat

(** val eguard : ('a3 -> 'a2 guard) -> ('a1, 'a2, 'a3) entry -> 'a2 guard **)

let eguard guard0 e =
  guard0 (eval e)

(** val holds :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> ('a1,
    'a2, 'a3) entry list -> 'a1 -> 'a2 guard -> bool **)

let rec holds tag_eq_dec name_eq_dec public e t = function
| GTrue -> true
| GHas x -> existsb (visible_to tag_eq_dec name_eq_dec public t x) e
| GNot g0 -> negb (holds tag_eq_dec name_eq_dec public e t g0)
| GAnd (g0, h) ->
  (&&) (holds tag_eq_dec name_eq_dec public e t g0)
    (holds tag_eq_dec name_eq_dec public e t h)
| GOr (g0, h) ->
  (||) (holds tag_eq_dec name_eq_dec public e t g0)
    (holds tag_eq_dec name_eq_dec public e t h)

(** val flip : (bool * 'a1) -> bool * 'a1 **)

let flip a =
  ((negb (fst a)), (snd a))

(** val atoms : 'a1 guard -> (bool * 'a1) list **)

let rec atoms = function
| GTrue -> []
| GHas x -> (true, x) :: []
| GNot g0 -> map flip (atoms g0)
| GAnd (g0, h) -> app (atoms g0) (atoms h)
| GOr (g0, h) -> app (atoms g0) (atoms h)

type ('tag, 'name) node = 'name * 'tag option

(** val node_eq_dec :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a1, 'a2) node -> ('a1,
    'a2) node -> bool **)

let node_eq_dec tag_eq_dec name_eq_dec m n =
  let (n0, o) = m in
  let (n1, o0) = n in
  let s = name_eq_dec n0 n1 in
  if s
  then (match o with
        | Some t -> (match o0 with
                     | Some t0 -> tag_eq_dec t t0
                     | None -> false)
        | None -> (match o0 with
                   | Some _ -> false
                   | None -> true))
  else false

(** val nodeb :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a1, 'a2) node -> ('a1,
    'a2) node -> bool **)

let nodeb tag_eq_dec name_eq_dec m n =
  if node_eq_dec tag_eq_dec name_eq_dec m n then true else false

(** val node_of_atom : ('a2 -> bool) -> 'a1 -> 'a2 -> ('a1, 'a2) node **)

let node_of_atom public t x =
  (x, (if public x then None else Some t))

(** val enode : ('a2 -> bool) -> ('a1, 'a2, 'a3) entry -> ('a1, 'a2) node **)

let enode public e =
  node_of_atom public (etag e) (ename e)

(** val anodes :
    ('a2 -> bool) -> ('a3 -> 'a2 guard) -> ('a1, 'a2, 'a3) entry -> ('a1,
    'a2) node list **)

let anodes public guard0 e =
  map (fun a -> node_of_atom public (etag e) (snd a))
    (atoms (eguard guard0 e))

(** val nodes :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> ('a3 ->
    'a2 guard) -> ('a1, 'a2, 'a3) entry list -> ('a1, 'a2) node list **)

let nodes tag_eq_dec name_eq_dec public guard0 s =
  nodup (node_eq_dec tag_eq_dec name_eq_dec)
    (app (map (enode public) s) (flat_map (anodes public guard0) s))

(** val cap :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> ('a3 ->
    'a2 guard) -> ('a1, 'a2, 'a3) entry list -> int **)

let cap tag_eq_dec name_eq_dec public guard0 s =
  Stdlib.Int.succ (length (nodes tag_eq_dec name_eq_dec public guard0 s))

(** val dlt : bool -> int **)

let dlt = function
| true -> 0
| false -> Stdlib.Int.succ 0

(** val succs :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> ('a3 ->
    'a2 guard) -> ('a1, 'a2, 'a3) entry list -> (('a1, 'a2) node -> int) ->
    ('a1, 'a2) node -> int list **)

let succs tag_eq_dec name_eq_dec public guard0 s r n =
  flat_map (fun e ->
    if nodeb tag_eq_dec name_eq_dec (enode public e) n
    then map (fun a ->
           add (r (node_of_atom public (etag e) (snd a))) (dlt (fst a)))
           (atoms (eguard guard0 e))
    else []) s

(** val fuel :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> ('a3 ->
    'a2 guard) -> ('a1, 'a2, 'a3) entry list -> int **)

let fuel tag_eq_dec name_eq_dec public guard0 s =
  add
    (mul (cap tag_eq_dec name_eq_dec public guard0 s)
      (cap tag_eq_dec name_eq_dec public guard0 s))
    (Stdlib.Int.succ 0)

(** val lookup :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> (('a1, 'a2) node * int)
    list -> ('a1, 'a2) node -> int **)

let rec lookup tag_eq_dec name_eq_dec tbl n =
  match tbl with
  | [] -> 0
  | p :: r ->
    let (m, k) = p in
    if node_eq_dec tag_eq_dec name_eq_dec m n
    then k
    else lookup tag_eq_dec name_eq_dec r n

(** val tstep_with :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> ('a3 ->
    'a2 guard) -> int -> ('a1, 'a2) node list -> ('a1, 'a2, 'a3) entry list
    -> (('a1, 'a2) node * int) list -> (('a1, 'a2) node * int) list **)

let tstep_with tag_eq_dec name_eq_dec public guard0 n ns s tbl =
  map (fun n0 -> (n0,
    (Nat.min n
      (list_max
        (succs tag_eq_dec name_eq_dec public guard0 s
          (lookup tag_eq_dec name_eq_dec tbl) n0)))))
    ns

(** val tstep :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> ('a3 ->
    'a2 guard) -> ('a1, 'a2, 'a3) entry list -> (('a1, 'a2) node * int) list
    -> (('a1, 'a2) node * int) list **)

let tstep tag_eq_dec name_eq_dec public guard0 s tbl =
  tstep_with tag_eq_dec name_eq_dec public guard0
    (cap tag_eq_dec name_eq_dec public guard0 s)
    (nodes tag_eq_dec name_eq_dec public guard0 s) s tbl

(** val tconv :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> ('a3 ->
    'a2 guard) -> ('a1, 'a2, 'a3) entry list -> int -> (('a1, 'a2)
    node * int) list -> (('a1, 'a2) node * int) list **)

let rec tconv tag_eq_dec name_eq_dec public guard0 s k tbl =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> tbl)
    (fun k0 ->
    let t' = tstep tag_eq_dec name_eq_dec public guard0 s tbl in
    if list_eq_dec (=) (map snd t') (map snd tbl)
    then tbl
    else tconv tag_eq_dec name_eq_dec public guard0 s k0 t')
    k

(** val rank_tbl :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> ('a3 ->
    'a2 guard) -> ('a1, 'a2, 'a3) entry list -> (('a1, 'a2) node * int) list **)

let rank_tbl tag_eq_dec name_eq_dec public guard0 s =
  tconv tag_eq_dec name_eq_dec public guard0 s
    (fuel tag_eq_dec name_eq_dec public guard0 s)
    (tstep tag_eq_dec name_eq_dec public guard0 s [])

(** val rank :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> ('a3 ->
    'a2 guard) -> ('a1, 'a2, 'a3) entry list -> ('a1, 'a2) node -> int **)

let rank tag_eq_dec name_eq_dec public guard0 s n =
  lookup tag_eq_dec name_eq_dec
    (rank_tbl tag_eq_dec name_eq_dec public guard0 s) n

(** val bad :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> ('a3 ->
    'a2 guard) -> ('a1, 'a2, 'a3) entry list -> ('a1, 'a2) node -> bool **)

let bad tag_eq_dec name_eq_dec public guard0 s n =
  (=) (rank tag_eq_dec name_eq_dec public guard0 s n)
    (cap tag_eq_dec name_eq_dec public guard0 s)

(** val memb :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
    ('a1, 'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry list -> bool **)

let memb tag_eq_dec name_eq_dec v_eq_dec e e0 =
  if in_dec (entry_eq_dec tag_eq_dec name_eq_dec v_eq_dec) e e0
  then true
  else false

(** val ck :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a2 -> bool) -> ('a3 ->
    'a2 guard) -> (('a1, 'a2) node -> int) -> int -> int -> ('a1, 'a2, 'a3)
    entry list -> ('a1, 'a2, 'a3) entry -> bool **)

let ck tag_eq_dec name_eq_dec public guard0 r n k e e0 =
  (&&)
    ((&&) (negb ((=) (r (enode public e0)) n)) ((=) (r (enode public e0)) k))
    (holds tag_eq_dec name_eq_dec public e (etag e0) (eguard guard0 e0))

(** val sstep :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
    ('a1, 'a2, 'a3) entry list -> (('a1, 'a2, 'a3) entry list -> ('a1, 'a2,
    'a3) entry -> bool) -> ('a1, 'a2, 'a3) entry list -> ('a1, 'a2, 'a3)
    entry list **)

let sstep tag_eq_dec name_eq_dec v_eq_dec s c e =
  filter (fun e0 ->
    (||) (memb tag_eq_dec name_eq_dec v_eq_dec e0 e) (c e e0)) s

(** val siter :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
    ('a1, 'a2, 'a3) entry list -> (('a1, 'a2, 'a3) entry list -> ('a1, 'a2,
    'a3) entry -> bool) -> int -> ('a1, 'a2, 'a3) entry list -> ('a1, 'a2,
    'a3) entry list **)

let rec siter tag_eq_dec name_eq_dec v_eq_dec s c n e =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> e)
    (fun n0 ->
    sstep tag_eq_dec name_eq_dec v_eq_dec s c
      (siter tag_eq_dec name_eq_dec v_eq_dec s c n0 e))
    n

(** val strata :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
    ('a2 -> bool) -> ('a3 -> 'a2 guard) -> ('a1, 'a2, 'a3) entry list ->
    (('a1, 'a2) node -> int) -> int -> int -> ('a1, 'a2, 'a3) entry list **)

let rec strata tag_eq_dec name_eq_dec v_eq_dec public guard0 s r n k =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> [])
    (fun k0 ->
    siter tag_eq_dec name_eq_dec v_eq_dec s
      (ck tag_eq_dec name_eq_dec public guard0 r n k0) (Stdlib.Int.succ
      (length s))
      (strata tag_eq_dec name_eq_dec v_eq_dec public guard0 s r n k0))
    k

(** val eff_tbl :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
    ('a2 -> bool) -> ('a3 -> 'a2 guard) -> ('a1, 'a2, 'a3) entry list ->
    (('a1, 'a2) node * int) list -> int -> ('a1, 'a2, 'a3) entry list **)

let eff_tbl tag_eq_dec name_eq_dec v_eq_dec public guard0 s tbl n =
  strata tag_eq_dec name_eq_dec v_eq_dec public guard0 s
    (lookup tag_eq_dec name_eq_dec tbl) n n

(** val effective :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
    ('a2 -> bool) -> ('a3 -> 'a2 guard) -> ('a1, 'a2, 'a3) entry list ->
    ('a1, 'a2, 'a3) entry list **)

let effective tag_eq_dec name_eq_dec v_eq_dec public guard0 s =
  eff_tbl tag_eq_dec name_eq_dec v_eq_dec public guard0 s
    (rank_tbl tag_eq_dec name_eq_dec public guard0 s)
    (cap tag_eq_dec name_eq_dec public guard0 s)

(** val gresolve :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
    ('a2 -> bool) -> ('a3 -> int) -> ('a3 -> 'a2 guard) -> ('a1, 'a2, 'a3)
    entry list -> 'a1 -> 'a2 -> ('a1, 'a3) gRes **)

let gresolve tag_eq_dec name_eq_dec v_eq_dec public prio guard0 s q x =
  if bad tag_eq_dec name_eq_dec public guard0 s (node_of_atom public q x)
  then GUnstrat
  else GOk
         (resolve tag_eq_dec name_eq_dec v_eq_dec public prio
           (effective tag_eq_dec name_eq_dec v_eq_dec public guard0 s) q x)

(** val gchain :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
    ('a2 -> bool) -> ('a3 -> 'a2 guard) -> (('a1, 'a2, 'a3) entry -> ('a1,
    'a2, 'a3) entry -> bool) -> ('a1, 'a2, 'a3) entry list -> 'a2 -> ('a1,
    'a2, 'a3) entry list **)

let gchain tag_eq_dec name_eq_dec v_eq_dec public guard0 ele s x =
  chain name_eq_dec ele
    (effective tag_eq_dec name_eq_dec v_eq_dec public guard0 s) x

(** val gparties :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
    ('a2 -> bool) -> ('a3 -> int) -> ('a3 -> 'a2 guard) -> (('a1, 'a2, 'a3)
    entry -> ('a1, 'a2, 'a3) entry -> bool) -> ('a1, 'a2, 'a3) entry list ->
    'a1 -> 'a2 -> ('a1, 'a2, 'a3) entry list **)

let gparties tag_eq_dec name_eq_dec v_eq_dec public prio guard0 ele s q x =
  parties tag_eq_dec name_eq_dec v_eq_dec public prio ele
    (effective tag_eq_dec name_eq_dec v_eq_dec public guard0 s) q x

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

(** val cguard : cName guard list -> int -> cName guard **)

let cguard guards v =
  nth v guards GTrue

(** val cgresolve :
    cName guard list -> int list -> cEntry list -> int -> cName -> (int, int)
    gRes **)

let cgresolve guards prios s q x =
  gresolve (=) cname_eq_dec (=) fst (cprio prios) (cguard guards) s q x

(** val cgchain :
    cName guard list -> int list -> cEntry list -> cName -> cEntry list **)

let cgchain guards prios s x =
  gchain (=) cname_eq_dec (=) fst (cguard guards) (cele prios) s x

(** val cgparties :
    cName guard list -> int list -> cEntry list -> int -> cName -> cEntry list **)

let cgparties guards prios s q x =
  gparties (=) cname_eq_dec (=) fst (cprio prios) (cguard guards)
    (cele prios) s q x
