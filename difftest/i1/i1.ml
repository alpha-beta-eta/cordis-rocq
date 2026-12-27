
(** val length : 'a1 list -> int **)

let rec length = function
| [] -> 0
| _ :: l' -> Stdlib.Int.succ (length l')

(** val app : 'a1 list -> 'a1 list -> 'a1 list **)

let rec app l m =
  match l with
  | [] -> m
  | a :: l1 -> a :: (app l1 m)

module Nat =
 struct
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

  (** val iter : int -> ('a1 -> 'a1) -> 'a1 -> 'a1 **)

  let rec iter n f x =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> x)
      (fun n0 -> f (iter n0 f x))
      n
 end

(** val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list **)

let rec map f = function
| [] -> []
| a :: l0 -> (f a) :: (map f l0)

(** val repeat : 'a1 -> int -> 'a1 list **)

let rec repeat x n =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> [])
    (fun k -> x :: (repeat x k))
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

(** val existsb : ('a1 -> bool) -> 'a1 list -> bool **)

let rec existsb f = function
| [] -> false
| a :: l0 -> (||) (f a) (existsb f l0)

(** val nodup : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list **)

let rec nodup decA = function
| [] -> []
| x :: xs -> if in_dec decA x xs then nodup decA xs else x :: (nodup decA xs)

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

(** val incr : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 -> cSt -> cSt **)

let rec incr k_eq_dec ks k _UU03c3_ =
  match ks with
  | [] -> _UU03c3_
  | k' :: ks' ->
    (match _UU03c3_ with
     | [] -> _UU03c3_
     | c :: _UU03c3_' ->
       if k_eq_dec k k'
       then (Nat.min (Stdlib.Int.succ (Stdlib.Int.succ 0)) (Stdlib.Int.succ
              c)) :: _UU03c3_'
       else c :: (incr k_eq_dec ks' k _UU03c3_'))

(** val dd : cSt list -> cSt list **)

let dd l =
  nodup (list_eq_dec (=)) l

(** val step1 : (cSt list -> cSt list) -> cSt list -> cSt list **)

let step1 f u =
  dd (app u (f u))

(** val outs :
    ('a1 -> 'a1 -> bool) -> 'a1 list -> ('a1, 'a2, 'a3) stmt -> cSt list ->
    cSt list **)

let rec outs k_eq_dec prv s x =
  match s with
  | SDone -> x
  | SFail -> []
  | SRead (_, s0) -> outs k_eq_dec prv s0 x
  | SPut (_, _, s0) -> outs k_eq_dec prv s0 x
  | SEff (_, s0) -> outs k_eq_dec prv s0 x
  | SProv (k, _, s0) ->
    outs k_eq_dec prv s0 (dd (map (incr k_eq_dec prv k) x))
  | SSpawn (_, s0) -> outs k_eq_dec prv s0 x
  | SOn (_, s0) -> outs k_eq_dec prv s0 x
  | SIf (_, a, b) -> dd (app (outs k_eq_dec prv a x) (outs k_eq_dec prv b x))
  | SSeq (a, b) -> outs k_eq_dec prv b (outs k_eq_dec prv a x)
  | SLoop (_, n, body) -> Nat.iter n (step1 (outs k_eq_dec prv body)) x
  | STry (a, b) -> dd (app (outs k_eq_dec prv a x) (outs k_eq_dec prv b x))
  | SPar bs ->
    let rec go bs0 y =
      match bs0 with
      | [] -> y
      | b :: bs' -> go bs' (outs k_eq_dec prv b y)
    in go bs x
  | SAwait (_, s0) -> outs k_eq_dec prv s0 x

(** val cnt : ('a1 -> 'a1 -> bool) -> 'a1 list -> cSt -> 'a1 -> int **)

let rec cnt k_eq_dec ks _UU03c3_ k =
  match ks with
  | [] -> 0
  | k' :: ks' ->
    (match _UU03c3_ with
     | [] -> 0
     | c :: _UU03c3_' ->
       if k_eq_dec k k' then c else cnt k_eq_dec ks' _UU03c3_' k)

(** val zeros : 'a1 list -> cSt **)

let zeros prv =
  repeat 0 (length prv)

(** val i1_errors :
    ('a1 -> 'a1 -> bool) -> 'a1 list -> ('a1, 'a2, 'a3) stmt -> ('a1 * bool)
    list **)

let i1_errors k_eq_dec prv s =
  let o = outs k_eq_dec prv s ((zeros prv) :: []) in
  flat_map (fun k ->
    app
      (if existsb (fun _UU03c3_ -> (=) (cnt k_eq_dec prv _UU03c3_ k) 0) o
       then (k, false) :: []
       else [])
      (if existsb (fun _UU03c3_ ->
            (<=) (Stdlib.Int.succ (Stdlib.Int.succ 0))
              (cnt k_eq_dec prv _UU03c3_ k))
            o
       then (k, true) :: []
       else []))
    prv
