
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



module Nat =
 struct
  (** val sub : int -> int -> int **)

  let rec sub n m =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> n)
      (fun k ->
      (fun fO fS n -> if n=0 then fO () else fS (n-1))
        (fun _ -> n)
        (fun l -> sub k l)
        m)
      n

  (** val ltb : int -> int -> bool **)

  let ltb n m =
    (<=) (Stdlib.Int.succ n) m

  (** val divmod : int -> int -> int -> int -> int * int **)

  let rec divmod x y q u =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> (q, u))
      (fun x' ->
      (fun fO fS n -> if n=0 then fO () else fS (n-1))
        (fun _ -> divmod x' y (Stdlib.Int.succ q) y)
        (fun u' -> divmod x' y q u')
        u)
      x

  (** val div : int -> int -> int **)

  let div x y =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> y)
      (fun y' -> fst (divmod x y' 0 y'))
      y

  (** val modulo : int -> int -> int **)

  let modulo x y =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> x)
      (fun y' -> sub y' (snd (divmod x y' 0 y')))
      y
 end

(** val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list **)

let rec map f = function
| [] -> []
| a :: l0 -> (f a) :: (map f l0)

(** val in_dec : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> bool **)

let rec in_dec h a = function
| [] -> false
| y :: l0 -> let s = h y a in if s then true else in_dec h a l0

(** val rev : 'a1 list -> 'a1 list **)

let rec rev = function
| [] -> []
| x :: l' -> app (rev l') (x :: [])

(** val fold_left : ('a1 -> 'a2 -> 'a1) -> 'a2 list -> 'a1 -> 'a1 **)

let rec fold_left f l a0 =
  match l with
  | [] -> a0
  | b :: l0 -> fold_left f l0 (f a0 b)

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

(** val rm : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> 'a1 list **)

let rec rm eq_dec e = function
| [] -> []
| x :: r -> if eq_dec x e then r else x :: (rm eq_dec e r)

(** val minb : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 -> 'a1 **)

let minb le x y =
  if le x y then x else y

(** val pick : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 option **)

let pick le = function
| [] -> None
| x :: r -> Some (fold_left (minb le) r x)

(** val blocked : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 -> bool **)

let blocked before rs e =
  existsb (fun e' -> before e' e) rs

(** val cands : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list **)

let cands before rs =
  filter (fun e -> negb (blocked before rs e)) rs

(** val go :
    ('a1 -> 'a1 -> bool) -> ('a1 -> 'a1 -> bool) -> ('a1 -> 'a1 -> bool) ->
    int -> 'a1 list -> 'a1 list * bool **)

let rec go le eq_dec before n rs =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> ([], false))
    (fun n' ->
    match pick le (cands before rs) with
    | Some e ->
      let r = go le eq_dec before n' (rm eq_dec e rs) in
      ((e :: (fst r)), (snd r))
    | None ->
      (match pick le rs with
       | Some e ->
         let r = go le eq_dec before n' (rm eq_dec e rs) in
         ((e :: (fst r)), true)
       | None -> ([], false)))
    n

(** val csort :
    ('a1 -> 'a1 -> bool) -> ('a1 -> 'a1 -> bool) -> ('a1 -> 'a1 -> bool) ->
    'a1 list -> 'a1 list **)

let csort le eq_dec before l =
  fst (go le eq_dec before (length l) l)

(** val cbroken :
    ('a1 -> 'a1 -> bool) -> ('a1 -> 'a1 -> bool) -> ('a1 -> 'a1 -> bool) ->
    'a1 list -> bool **)

let cbroken le eq_dec before l =
  snd (go le eq_dec before (length l) l)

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

(** val pick0 : 'a1 -> 'a1 list -> 'a1 **)

let pick0 base = function
| [] -> base
| v :: l0 -> (match l0 with
              | [] -> v
              | _ :: _ -> base)

(** val eff_val :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
    ('a3 -> int) -> ('a4 -> 'a4 -> bool) -> ('a3 -> 'a4) -> ('a1, 'a2, 'a3)
    entry list -> 'a2 -> 'a4 -> 'a4 **)

let eff_val tag_eq_dec name_eq_dec v_eq_dec prio val_eq_dec lval s x base =
  pick0 base (vals tag_eq_dec name_eq_dec v_eq_dec prio val_eq_dec lval s x)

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

(** val tied_with :
    ('a1 -> 'a1 -> bool) -> ('a3 -> int) -> ('a1, 'a2, 'a3) entry list ->
    ('a1, 'a2, 'a3) entry -> bool **)

let tied_with tag_eq_dec prio cs e =
  existsb (fun e' ->
    (&&) ((=) (prio (eval e')) (prio (eval e)))
      (if tag_eq_dec (etag e') (etag e) then false else true))
    cs

(** val ties :
    ('a1 -> 'a1 -> bool) -> ('a3 -> int) -> ('a1, 'a2, 'a3) entry list ->
    ('a1, 'a2, 'a3) entry list **)

let ties tag_eq_dec prio cs =
  filter (tied_with tag_eq_dec prio cs) cs

(** val wparties :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> int) -> (('a1,
    'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry -> bool) -> ('a1, 'a2, 'a3)
    entry list -> 'a2 -> ('a1, 'a2, 'a3) entry list **)

let wparties tag_eq_dec name_eq_dec prio ele s x =
  ties tag_eq_dec prio (chain name_eq_dec ele s x)

(** val tmem : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> bool **)

let tmem tag_eq_dec t l =
  existsb (fun t' -> if tag_eq_dec t' t then true else false) l

(** val lbefore :
    ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 list) -> ('a1, 'a2, 'a3) entry ->
    ('a1, 'a2, 'a3) entry -> bool **)

let lbefore tag_eq_dec louter0 e1 e2 =
  (&&) (if tag_eq_dec (etag e1) (etag e2) then false else true)
    (tmem tag_eq_dec (etag e2) (louter0 (eval e1)))

(** val rle :
    (('a1, 'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry -> bool) -> ('a1, 'a2,
    'a3) entry -> ('a1, 'a2, 'a3) entry -> bool **)

let rle ele a b =
  ele b a

(** val rbefore :
    ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 list) -> ('a1, 'a2, 'a3) entry ->
    ('a1, 'a2, 'a3) entry -> bool **)

let rbefore tag_eq_dec louter0 a b =
  lbefore tag_eq_dec louter0 b a

(** val cchain :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
    (('a1, 'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry -> bool) -> ('a3 -> 'a1
    list) -> ('a1, 'a2, 'a3) entry list -> 'a2 -> ('a1, 'a2, 'a3) entry list **)

let cchain tag_eq_dec name_eq_dec v_eq_dec ele louter0 s x =
  rev
    (csort (rle ele) (entry_eq_dec tag_eq_dec name_eq_dec v_eq_dec)
      (rbefore tag_eq_dec louter0) (on name_eq_dec x s))

(** val cbroken_at :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
    (('a1, 'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry -> bool) -> ('a3 -> 'a1
    list) -> ('a1, 'a2, 'a3) entry list -> 'a2 -> bool **)

let cbroken_at tag_eq_dec name_eq_dec v_eq_dec ele louter0 s x =
  cbroken (rle ele) (entry_eq_dec tag_eq_dec name_eq_dec v_eq_dec)
    (rbefore tag_eq_dec louter0) (on name_eq_dec x s)

(** val eff_wrap_c :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
    (('a1, 'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry -> bool) -> ('a3 -> 'a4
    -> 'a4) -> ('a3 -> 'a1 list) -> ('a1, 'a2, 'a3) entry list -> 'a2 -> 'a4
    -> 'a4 **)

let eff_wrap_c tag_eq_dec name_eq_dec v_eq_dec ele lwrap louter0 s x base =
  fold_right (fun e acc -> lwrap (eval e) acc) base
    (cchain tag_eq_dec name_eq_dec v_eq_dec ele louter0 s x)

type ('a, 'rs) role =
| RObserve
| RArgs of ('a -> 'a)
| RClaim of ('a -> bool) * ('a -> 'rs)
| RResult of ('a -> 'rs -> 'rs)
| RAround

(** val targ :
    ('a3 -> ('a4, 'a5) role) -> ('a1, 'a2, 'a3) entry -> 'a4 -> 'a4 **)

let targ lrole0 e a =
  match lrole0 (eval e) with
  | RArgs f -> f a
  | _ -> a

(** val args_of :
    ('a3 -> ('a4, 'a5) role) -> ('a1, 'a2, 'a3) entry list -> 'a4 -> 'a4 **)

let args_of lrole0 cs a =
  fold_left (fun acc e -> targ lrole0 e acc) cs a

(** val claims :
    ('a3 -> ('a4, 'a5) role) -> 'a4 -> ('a1, 'a2, 'a3) entry -> bool **)

let claims lrole0 a e =
  match lrole0 (eval e) with
  | RClaim (p, _) -> p a
  | _ -> false

(** val claimers :
    ('a3 -> ('a4, 'a5) role) -> ('a1, 'a2, 'a3) entry list -> 'a4 -> ('a1,
    'a2, 'a3) entry list **)

let claimers lrole0 cs a =
  filter (claims lrole0 a) cs

(** val run_claim :
    ('a3 -> ('a4, 'a5) role) -> ('a1, 'a2, 'a3) entry -> 'a4 -> 'a5 -> 'a5 **)

let run_claim lrole0 e a dflt =
  match lrole0 (eval e) with
  | RClaim (_, h) -> h a
  | _ -> dflt

(** val pick_run :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
    ('a3 -> int) -> ('a3 -> ('a4, 'a5) role) -> ('a1, 'a2, 'a3) entry list ->
    ('a4 -> 'a5) -> 'a4 -> 'a5 **)

let pick_run tag_eq_dec name_eq_dec v_eq_dec prio lrole0 cs base a =
  match top tag_eq_dec name_eq_dec v_eq_dec prio (claimers lrole0 cs a) with
  | [] -> base a
  | e :: l ->
    (match l with
     | [] -> run_claim lrole0 e a (base a)
     | _ :: _ -> base a)

(** val tres :
    ('a3 -> ('a4, 'a5) role) -> 'a4 -> ('a1, 'a2, 'a3) entry -> 'a5 -> 'a5 **)

let tres lrole0 a e r =
  match lrole0 (eval e) with
  | RResult g -> g a r
  | _ -> r

(** val res_of :
    ('a3 -> ('a4, 'a5) role) -> ('a1, 'a2, 'a3) entry list -> 'a4 -> 'a5 ->
    'a5 **)

let res_of lrole0 cs a r =
  fold_right (tres lrole0 a) r cs

(** val eff_comb :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
    ('a3 -> int) -> (('a1, 'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry -> bool)
    -> ('a3 -> ('a4, 'a5) role) -> ('a1, 'a2, 'a3) entry list -> 'a2 -> ('a4
    -> 'a5) -> 'a4 -> 'a5 **)

let eff_comb tag_eq_dec name_eq_dec v_eq_dec prio ele lrole0 s x base a =
  let cs = chain name_eq_dec ele s x in
  let a' = args_of lrole0 cs a in
  res_of lrole0 cs a'
    (pick_run tag_eq_dec name_eq_dec v_eq_dec prio lrole0 cs base a')

(** val eff_comb_c :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> 'a3 -> bool) ->
    ('a3 -> int) -> (('a1, 'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry -> bool)
    -> ('a3 -> 'a1 list) -> ('a3 -> ('a4, 'a5) role) -> ('a1, 'a2, 'a3) entry
    list -> 'a2 -> ('a4 -> 'a5) -> 'a4 -> 'a5 **)

let eff_comb_c tag_eq_dec name_eq_dec v_eq_dec prio ele louter0 lrole0 s x base a =
  let cs = cchain tag_eq_dec name_eq_dec v_eq_dec ele louter0 s x in
  let a' = args_of lrole0 cs a in
  res_of lrole0 cs a'
    (pick_run tag_eq_dec name_eq_dec v_eq_dec prio lrole0 cs base a')

(** val is_args :
    ('a3 -> ('a4, 'a5) role) -> ('a1, 'a2, 'a3) entry -> bool **)

let is_args lrole0 e =
  match lrole0 (eval e) with
  | RArgs _ -> true
  | _ -> false

(** val is_result :
    ('a3 -> ('a4, 'a5) role) -> ('a1, 'a2, 'a3) entry -> bool **)

let is_result lrole0 e =
  match lrole0 (eval e) with
  | RResult _ -> true
  | _ -> false

(** val cparties :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> ('a3 -> int) -> (('a1,
    'a2, 'a3) entry -> ('a1, 'a2, 'a3) entry -> bool) -> ('a3 -> ('a4, 'a5)
    role) -> ('a1, 'a2, 'a3) entry list -> 'a2 -> ('a1, 'a2, 'a3) entry list **)

let cparties tag_eq_dec name_eq_dec prio ele lrole0 s x =
  app
    (ties tag_eq_dec prio
      (filter (is_args lrole0) (chain name_eq_dec ele s x)))
    (ties tag_eq_dec prio
      (filter (is_result lrole0) (chain name_eq_dec ele s x)))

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

(** val lrole : lV -> (int, int list) role **)

let lrole v =
  let x = lvalue v in
  ((fun fO fS n -> if n=0 then fO () else fS (n-1))
     (fun _ -> RObserve)
     (fun n ->
     (fun fO fS n -> if n=0 then fO () else fS (n-1))
       (fun _ -> RArgs (fun a ->
       add (mul (Stdlib.Int.succ (Stdlib.Int.succ 0)) a) x))
       (fun n0 ->
       (fun fO fS n -> if n=0 then fO () else fS (n-1))
         (fun _ -> RClaim ((fun a ->
         (=)
           (Nat.modulo a (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
             0))))
           (Nat.modulo x (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
             0))))),
         (fun a -> x :: (a :: []))))
         (fun n1 ->
         (fun fO fS n -> if n=0 then fO () else fS (n-1))
           (fun _ -> RResult (fun _ r -> x :: r))
           (fun _ -> RAround)
           n1)
         n0)
       n)
     (Nat.modulo x (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ 0)))))))

(** val louter : lV -> int list **)

let louter v =
  let id =
    Nat.div (lvalue v) (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ 0)))))
  in
  if (=)
       (Nat.modulo id (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))))
       0
  then (Nat.modulo
         (add
           (Nat.div id (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
             (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
             (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
             (Stdlib.Int.succ 0)))))))))))
           (Stdlib.Int.succ 0))
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0)))) :: []
  else []

(** val leff_wrap_c : lEntry list -> int -> int list **)

let leff_wrap_c s x =
  eff_wrap_c (=) (=) lv_eq_dec lele lpush louter s x []

(** val lcbroken : lEntry list -> int -> bool **)

let lcbroken s x =
  cbroken_at (=) (=) lv_eq_dec lele louter s x

(** val lwparties : lEntry list -> int -> lEntry list **)

let lwparties s x =
  wparties (=) (=) lprio lele s x

(** val lcparties : lEntry list -> int -> lEntry list **)

let lcparties s x =
  cparties (=) (=) lprio lele lrole s x

(** val leff_comb_c : lEntry list -> int -> int -> int list **)

let leff_comb_c s x a =
  eff_comb_c (=) (=) lv_eq_dec lprio lele louter lrole s x (fun a0 ->
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) :: (a0 :: []))
    a

(** val leff_comb : lEntry list -> int -> int -> int list **)

let leff_comb s x a =
  eff_comb (=) (=) lv_eq_dec lprio lele lrole s x (fun a0 -> (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ
    0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) :: (a0 :: []))
    a
