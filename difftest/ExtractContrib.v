(** * Contribution-key derivations as a reference for edsl/runtime/rt.js

    [resolve] ([Services/Contrib.v]) and [parties], [chain]
    ([Services/ContribOrder.v]) at an instance the JS side can mirror:
    tags and values are natural numbers, a name is [(public?, id)] so that
    [public] is the first projection (whether a name is public is part of
    the name, as in rt.js), and a value's priority comes from a table.
    The order is [prio_le]: greater priority first, ties broken by
    (tag, name, value) lexicographically, which is how rt.js orders
    entries (its value key compares the value id first in the test data).

    [contrib/run.mjs] draws random multisets, asks rt.js's
    [resolveContrib] and [chainContrib], and [contrib/replay.ml] checks the
    answers against these. Nothing here is proved. Compile from the
    repository root with [-Q theories Cordis]. *)

From Stdlib Require Import List PeanoNat Bool.
From Cordis Require Import Services.Contrib Services.ContribOrder.
Import ListNotations.

Definition CName := (bool * nat)%type.
Definition cname_eq_dec : forall x y : CName, {x = y} + {x <> y}.
Proof. decide equality; first [apply Nat.eq_dec | apply bool_dec]. Defined.

Definition CEntry := Entry nat CName nat.

Definition cprio (prios : list nat) (v : nat) : nat := nth v prios 0.

Definition bltb (a b : bool) : bool := negb a && b.
Definition nlex (a b : CName) : bool :=
  bltb (fst a) (fst b) || (Bool.eqb (fst a) (fst b) && Nat.ltb (snd a) (snd b)).

(** Ties: (tag, name, value) lexicographically, non-strict. *)
Definition ctie (a b : CEntry) : bool :=
  let '(ta, na, va) := a in
  let '(tb, nb, vb) := b in
  Nat.ltb ta tb ||
  (Nat.eqb ta tb && (nlex na nb ||
    (Bool.eqb (fst na) (fst nb) && Nat.eqb (snd na) (snd nb) && Nat.leb va vb))).

Definition cele (prios : list nat) : CEntry -> CEntry -> bool :=
  prio_le (fun e : CEntry => cprio prios (snd e)) ctie.

Definition cresolve (prios : list nat) (s : list CEntry) (q : nat) (x : CName) : Res nat nat :=
  resolve nat CName nat Nat.eq_dec cname_eq_dec Nat.eq_dec fst (cprio prios) s q x.

Definition cparties (prios : list nat) (s : list CEntry) (q : nat) (x : CName) : list CEntry :=
  parties nat CName nat Nat.eq_dec cname_eq_dec Nat.eq_dec fst (cprio prios) (cele prios) s q x.

Definition cchain (prios : list nat) (s : list CEntry) (x : CName) : list CEntry :=
  chain nat CName nat cname_eq_dec (cele prios) s x.

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory "difftest/contrib".
Extraction "contribcalc.ml" cresolve cparties cchain.
