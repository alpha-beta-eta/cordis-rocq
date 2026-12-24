(** * Layer derivations as a reference for edsl/runtime/layers.js

    [eff_val], [lparties] and [eff_wrap] ([Services/Layer.v]) at an
    instance the JS side can mirror. Tags are natural numbers (rt.js's
    fiber scopes p0..p9, whose string order is the numeric order); a name
    is a target (0 is the value target [knob], 1 the wrap target
    [greet]); a layer's value is [(prio, seq, v)], where [v] is the value
    a value layer sets or the label a wrap layer writes. The order is
    [prio_le] on [prio]: greater priority first, ties broken by (tag,
    seq), then by name and [v] to make it total, which is how
    layers.js orders the layers of one target.

    A wrap layer's effect is to push its label, so [eff_wrap] with base
    [[]] lists the labels from the outermost layer in. [layers/run.mjs]
    drives rt.js's owners under random schedules and records, after every
    step, the live layers and what the real objects hold;
    [layers/replay.ml] checks them against these. Nothing here is
    proved. Compile from the repository root with [-Q theories Cordis].

    Target 2 is the combine target [mix] (docs/extensions/LAYERS.md 2.3). Its
    effective function takes one argument [a] and returns a list; the
    base gives [[99; a]]. A layer's role is [v mod 5]: 0 observes, 1 maps
    the argument [a] to [2 * a + v] (not commutative, so the order shows),
    2 claims the calls with [a mod 3 = v mod 3] and returns [[v; a]], 3
    puts [v] in front of the result, 4 is an around observer.
    [layers/run.mjs] builds the same functions on the JS side.

    Relative constraints (docs/extensions/LAYERS.md 2.6): a wrap or combine layer's
    value encodes its plugin, [v / 50] (wrap labels and combine values are
    both [5 * (10 * plugin + j) + r]); a layer whose [v / 5] is a multiple
    of 3 asks to sit outside the layers of plugin (plugin + 1) mod 3, so
    plugins 0, 1 and 2 can form a cycle. The wrap and
    combine targets are checked through [eff_wrap_c] and [eff_comb_c], and
    whether a cycle was broken through [cbroken_at]. *)

From Stdlib Require Import List PeanoNat Bool.
From Cordis Require Import Services.Contrib Services.ContribOrder Services.Layer.
Import ListNotations.

Definition LV := (nat * nat * nat)%type.
Definition lv_eq_dec : forall x y : LV, {x = y} + {x <> y}.
Proof. decide equality; [apply Nat.eq_dec|]; decide equality; apply Nat.eq_dec. Defined.

Definition LEntry := Entry nat nat LV.

Definition lprio (v : LV) : nat := let '(p, _, _) := v in p.
Definition lvalue (v : LV) : nat := let '(_, _, x) := v in x.
Definition lpush (v : LV) (d : list nat) : list nat := lvalue v :: d.

(** Ties: (tag, seq, name, v), non-strict. *)
Definition ltie (a b : LEntry) : bool :=
  let '(ta, na, (_, sa, va)) := a in
  let '(tb, nb, (_, sb, vb)) := b in
  Nat.ltb ta tb ||
  (Nat.eqb ta tb && (Nat.ltb sa sb ||
    (Nat.eqb sa sb && (Nat.ltb na nb || (Nat.eqb na nb && Nat.leb va vb))))).

Definition lele : LEntry -> LEntry -> bool := prio_le (fun e : LEntry => lprio (snd e)) ltie.

Definition leff_val (s : list LEntry) (x : nat) (base : nat) : nat :=
  eff_val nat nat LV Nat.eq_dec Nat.eq_dec lv_eq_dec lprio nat Nat.eq_dec lvalue s x base.

Definition lparties' (s : list LEntry) (x : nat) : list LEntry :=
  lparties nat nat LV Nat.eq_dec Nat.eq_dec lv_eq_dec lprio lele nat Nat.eq_dec lvalue s x.

Definition leff_wrap (s : list LEntry) (x : nat) : list nat :=
  eff_wrap nat nat LV Nat.eq_dec lele (list nat) lpush s x [].

Definition lrole (v : LV) : Role nat (list nat) :=
  let x := lvalue v in
  match x mod 5 with
  | 0 => RObserve nat (list nat)
  | 1 => RArgs nat (list nat) (fun a => 2 * a + x)
  | 2 => RClaim nat (list nat) (fun a => Nat.eqb (a mod 3) (x mod 3)) (fun a => [x; a])
  | 3 => RResult nat (list nat) (fun _ r => x :: r)
  | _ => RAround nat (list nat)
  end.

Definition louter (v : LV) : list nat :=
  let id := lvalue v / 5 in
  if Nat.eqb (id mod 3) 0 then [(id / 10 + 1) mod 3] else [].

Definition leff_wrap_c (s : list LEntry) (x : nat) : list nat :=
  eff_wrap_c nat nat LV Nat.eq_dec Nat.eq_dec lv_eq_dec lele (list nat) lpush louter s x [].

Definition lcbroken (s : list LEntry) (x : nat) : bool :=
  cbroken_at nat nat LV Nat.eq_dec Nat.eq_dec lv_eq_dec lele louter s x.

Definition lwparties (s : list LEntry) (x : nat) : list LEntry :=
  wparties nat nat LV Nat.eq_dec Nat.eq_dec lprio lele s x.

Definition lcparties (s : list LEntry) (x : nat) : list LEntry :=
  cparties nat nat LV Nat.eq_dec Nat.eq_dec lprio lele nat (list nat) lrole s x.

Definition leff_comb_c (s : list LEntry) (x : nat) (a : nat) : list nat :=
  eff_comb_c nat nat LV Nat.eq_dec Nat.eq_dec lv_eq_dec lprio lele louter nat (list nat) lrole s x
    (fun a => [99; a]) a.

Definition leff_comb (s : list LEntry) (x : nat) (a : nat) : list nat :=
  eff_comb nat nat LV Nat.eq_dec Nat.eq_dec lv_eq_dec lprio lele nat (list nat) lrole s x
    (fun a => [99; a]) a.

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory "difftest/layers".
Extraction "layercalc.ml" leff_val lparties' leff_wrap leff_comb lwparties lcparties leff_wrap_c leff_comb_c lcbroken.
