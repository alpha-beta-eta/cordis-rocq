(** * Hygienic keys as a reference for edsl/runtime/rt.js

    The extended step [kstep] of [keys/theories/Scoped.v] at the instance
    rt.js implements: names are natural numbers, the service is the
    contribution multiset of [Services/Listeners.v] (as in [ExtractRt.v]),
    and a component table [xprog] built from the trace. The replay
    ([keys/replay.ml]) runs rt.js in its default [keys: "scoped"] mode and
    checks every rt step against one [kstep].

    [Scoped.v] is not combined with [errors/]: a failure sticks until
    [O-Reset], whereas rt.js clears it by view ([ViewFail.v]). The
    component library therefore has no failing components. It has no
    optional dependencies and no reactions either: neither is part of
    [Scoped.v] (the reaction scopes [Re i t] are, but the library leaves
    them out).

    External reads (keys × [errors/theories/Async.v], [KeysAsync.v]): the
    components' bodies may be extended programs over names; the replay
    unfolds them by the case's world ([kunfold]) before building the keys
    table. That is the first of [KeysAsync.v]'s two orders, and [ka_tables]
    says the other gives the same table, so [ka_step] makes [kstep] on it
    the reference for rt.js running keys and a world together.

    Nothing here is proved. Compile from the repository root with
    [-Q theories Cordis -Q keys/theories CordisKeys -Q errors/theories CordisErr]. *)

From Stdlib Require Import List PeanoNat.
From Cordis Require Import Prelude Service Calculus Services.Listeners.
From CordisErr Require Async.
From CordisKeys Require Import Scoped.
Import ListNotations.

Definition ΣL : Service := Listeners nat Nat.eq_dec.

Definition KProg := @Prog nat ΣL nat.
Definition KX := @XComponent nat ΣL nat.
Definition KXC := @XC nat nat.
Definition KKey := (Scope * nat)%type.
Definition KState := @State KKey ΣL KXC.
Definition KLabel := @Calculus.Label nat.

Definition kinit : KState := @init KKey ΣL KXC.

Definition kkstep (xprog : nat -> KX) (γ : KState) (ℓ : KLabel) : option KState :=
  kstep Nat.eq_dec ΣL xprog γ ℓ.

(** The lifecycle labels [kstep] accepts at [γ]: empty exactly when rt.js should have settled. *)
Definition kenabled (xprog : nat -> KX) (γ : KState) : list KLabel :=
  filter (fun ℓ => match kkstep xprog γ ℓ with Some _ => true | None => false end)
         (flat_map (@lifecycle_labels nat) (names ΣL γ)).

Definition kput (k v : nat) (P : KProg) : KProg := POp (Σ := ΣL) k (@LOn nat v) (fun _ => P).
Definition kprovide (k : nat) (P : KProg) : KProg := PProvide (Σ := ΣL) k (@nil nat) P.
Definition kspawn (c : nat) (P : KProg) : KProg := PSpawn (Σ := ΣL) c P.
Definition kdone : KProg := PDone (Σ := ΣL).

Definition klocal (x : nat) : @Dep nat := Local x.
Definition kglobal (x : nat) : @Dep nat := Global x.

Definition kprio (ps : list (nat * nat)) (y : nat) : nat :=
  match find (fun p => Nat.eqb (fst p) y) ps with Some (_, n) => n | None => 0 end.

(** A component: dependencies, private names, exported names with priorities, body, instance id. *)
Definition kcomp (deps : list (@Dep nat)) (privs exports : list nat) (prios : list (nat * nat))
    (body : KProg) (inst : nat) : KX :=
  @mkX nat ΣL nat deps privs exports (kprio prios) body [] inst.

(** The binding of key [(s, y)]: its owner and its contributions. *)
Definition kbinding (γ : KState) (s : Scope) (y : nat) : option (nat * list nat) :=
  match binds ΣL γ (s, y) with
  | Some b => Some (owner ΣL b, (bst ΣL b : St ΣL))
  | None => None
  end.

(** The next instruction of a loading fiber, over keys: 0 done, 1 fail, 2 put, 3 provide, 4 spawn. *)
Definition kinstr (P : @Prog KKey ΣL KXC) : nat * option KKey * list nat :=
  match P with
  | PDone => (0, None, [])
  | PFail => (1, None, [])
  | POp k a _ =>
      match (a : LOp nat) with
      | LOn _ v => (2, Some k, [v])
      | LPrepend _ v => (2, Some k, [v])
      end
  | PProvide k _ _ => (3, Some k, [])
  | PSpawn _ _ => (4, None, [])
  end.

(** Extended programs over names ([Async.v]): requests and answers are natural
    numbers; [keext e P0 P1] continues with [P0] on answer 0 and [P1] on any
    other answer. [kunfold w] unfolds every read by the world [w]. *)
Definition KEProg := @Async.EProg nat ΣL nat nat nat.
Definition keput (k v : nat) (P : KEProg) : KEProg := @Async.EOp nat ΣL nat nat nat k (@LOn nat v) (fun _ => P).
Definition keprovide (k : nat) (P : KEProg) : KEProg := @Async.EProvide nat ΣL nat nat nat k (@nil nat) P.
Definition kespawn (c : nat) (P : KEProg) : KEProg := @Async.ESpawn nat ΣL nat nat nat c P.
Definition kedone : KEProg := @Async.EDone nat ΣL nat nat nat.
Definition keext (e : nat) (P0 P1 : KEProg) : KEProg :=
  @Async.EExt nat ΣL nat nat nat e (fun r => match r with 0 => P0 | _ => P1 end).
Definition kunfold (w : nat -> option nat) (P : KEProg) : KProg := @Async.unfold nat ΣL nat nat nat w P.

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory "difftest/keys".
Extraction "keyscalc.ml"
  kinit kkstep kenabled kput kprovide kspawn kdone klocal kglobal kcomp kbinding kinstr
  keput keprovide kespawn kedone keext kunfold
  fibers binds next life comp parent disposed scope base held.
