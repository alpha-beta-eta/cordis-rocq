(** * Small languages inside their compositions, for difftest/compose/

    DIRECT-SEMANTICS.md section 6 takes two properties from Cartwright and
    Felleisen's fragments: the order of composition does not matter, and a
    program of a small language means the same in a larger one ("stable
    denotation"). Only [KeysAsync.v] has two orders to compare, and it
    proves them equal ([ka_tables]). The second property is proved only
    for single steps ([kostep_conservative], [kistep_conservative]) or for
    one pair ([ScopedCons.v]: core inside keys). This file extracts every
    step involved, at one instance, so that [compose/check.ml] can run a
    program of each small language in lockstep with its composition along
    every interleaving of a bounded set of executions:

    | small                | large                       |
    |----------------------|-----------------------------|
    | core [step]          | keys [kstep]                |
    | core [step]          | keys x optional [kostep]    |
    | core [step]          | keys x intersect [kistep]   |
    | keys [kstep]         | keys x optional [kostep]    |
    | keys [kstep]         | keys x intersect [kistep]   |
    | optional [xstep]     | keys x optional [kostep]    |
    | intersect [istep]    | keys x intersect [kistep]   |

    The instance is that of [ExtractKeys.v]: names and components are
    natural numbers, the service is the contribution multiset of
    [Services/Listeners.v]. A component of the small language is read in the
    large one with every provided name exported and every dependency
    [Global], as in [ScopedCons.v].

    Nothing here is proved. Compile from the repository root with
    [-Q theories Cordis -Q keys/theories CordisKeys -Q errors/theories CordisErr]. *)

From Stdlib Require Import List PeanoNat.
From Cordis Require Import Prelude Service Calculus Services.Listeners.
From Cordis Require Ext.Optional Ext.Intersect.
From CordisKeys Require Scoped KeysOptional KeysIntersect.
Import ListNotations.

Definition ΣL : Service := Listeners nat Nat.eq_dec.
Definition KProg := @Prog nat ΣL nat.
Definition KKey := (Scoped.Scope * nat)%type.

Definition kput (k v : nat) (P : KProg) : KProg := POp (Σ := ΣL) k (@LOn nat v) (fun _ => P).
Definition kprovide (k : nat) (P : KProg) : KProg := PProvide (Σ := ΣL) k (@nil nat) P.
Definition kspawn (c : nat) (P : KProg) : KProg := PSpawn (Σ := ΣL) c P.
Definition kdone : KProg := PDone (Σ := ΣL).
Definition kfail : KProg := PFail (Σ := ΣL).
Definition klocal (x : nat) : @Scoped.Dep nat := Scoped.Local x.
Definition kglobal (x : nat) : @Scoped.Dep nat := Scoped.Global x.

Definition kprio (ps : list (nat * nat)) (y : nat) : nat :=
  match find (fun p => Nat.eqb (fst p) y) ps with Some (_, n) => n | None => 0 end.

(** Handler families are offsets: the [i]-th handler at payload [e] is the
    component [off_i + e]. *)
Definition offsets (offs : list nat) : list (nat -> nat) := map (fun off => fun e => off + e) offs.

(** A body chosen by the presence of the first optional name. *)
Definition by_first (opt : list nat) (absent present : KProg) (pres : nat -> bool) : KProg :=
  match opt with y :: _ => if pres y then present else absent | [] => absent end.

(** ** Core *)
Definition CState := @State nat ΣL nat.
Definition ccomp (deps provs : list nat) (body : KProg) : @Component nat ΣL nat :=
  @mkComponent nat ΣL nat deps provs body [].
Definition cinit : CState := @init nat ΣL nat.
Definition cstep (prog : nat -> @Component nat ΣL nat) (γ : CState) (ℓ : @Label nat) : option CState :=
  step Nat.eq_dec ΣL prog γ ℓ.

(** ** Optional dependencies over core keys *)
Definition XOC := @Optional.C' nat nat.
Definition XOState := @State nat ΣL XOC.
Definition xocomp (deps opt provs : list nat) (absent present : KProg) : @Optional.XComponent nat ΣL nat :=
  @Optional.mkX nat ΣL nat deps opt provs (by_first opt absent present) [].
Definition xoinit : XOState := @init nat ΣL XOC.
Definition xostep (xprog : nat -> @Optional.XComponent nat ΣL nat) (γ : XOState) (ℓ : @Label nat)
    : option XOState :=
  Optional.xstep Nat.eq_dec ΣL xprog γ ℓ.

(** ** Intersection lifetimes over core keys *)
Definition IXState := @State nat ΣL nat.
Definition ixcomp (deps provs : list nat) (body : KProg) (offs : list nat) : @Intersect.IComponent nat ΣL nat nat :=
  @Intersect.mkI nat ΣL nat nat deps provs body (offsets offs).
Definition ixinit : IXState := @init nat ΣL nat.
Definition ixstep (iprog : nat -> @Intersect.IComponent nat ΣL nat nat) (γ : IXState)
    (ℓ : @Intersect.ILabel nat nat) : option IXState :=
  Intersect.istep Nat.eq_dec ΣL iprog γ ℓ.
Definition ixcore (ℓ : @Label nat) : @Intersect.ILabel nat nat := Intersect.ICore ℓ.
Definition ixreact (n i e : nat) : @Intersect.ILabel nat nat := Intersect.IReact n i e.

(** ** Keys *)
Definition KXC := @Scoped.XC nat nat.
Definition KState := @State KKey ΣL KXC.
Definition kcomp (deps : list (@Scoped.Dep nat)) (privs exports : list nat) (prios : list (nat * nat))
    (body : KProg) (inst : nat) : @Scoped.XComponent nat ΣL nat :=
  @Scoped.mkX nat ΣL nat deps privs exports (kprio prios) body [] inst.
Definition kinit : KState := @init KKey ΣL KXC.
Definition kkstep (xprog : nat -> @Scoped.XComponent nat ΣL nat) (γ : KState) (ℓ : @Label nat) : option KState :=
  Scoped.kstep Nat.eq_dec ΣL xprog γ ℓ.

(** ** Keys x optional *)
Definition KOXC := @Scoped.XC nat (@KeysOptional.C' nat nat).
Definition KOState := @State KKey ΣL KOXC.
Definition kocomp (deps : list (@Scoped.Dep nat)) (opt privs exports : list nat) (prios : list (nat * nat))
    (absent present : KProg) (inst : nat) : @KeysOptional.OComponent nat ΣL nat :=
  @KeysOptional.mkO nat ΣL nat deps opt privs exports (kprio prios) (by_first opt absent present) [] inst.
Definition koinit : KOState := @init KKey ΣL KOXC.
Definition kostep' (oprog : nat -> @KeysOptional.OComponent nat ΣL nat) (γ : KOState) (ℓ : @Label nat)
    : option KOState :=
  KeysOptional.kostep Nat.eq_dec ΣL oprog γ ℓ.

(** ** Keys x intersect *)
Definition KIXC := @Scoped.XC nat nat.
Definition KIState := @State KKey ΣL KIXC.
Definition kicomp (deps : list (@Scoped.Dep nat)) (privs exports : list nat) (prios : list (nat * nat))
    (body : KProg) (offs : list nat) (inst : nat) : @KeysIntersect.IComponent nat ΣL nat nat :=
  @KeysIntersect.mkI nat ΣL nat nat deps privs exports (kprio prios) body (offsets offs) inst.
Definition kiinit : KIState := @init KKey ΣL KIXC.
Definition kistep' (iprog : nat -> @KeysIntersect.IComponent nat ΣL nat nat) (γ : KIState)
    (ℓ : @KeysIntersect.KILabel nat nat) : option KIState :=
  KeysIntersect.kistep Nat.eq_dec ΣL iprog γ ℓ.
Definition kicore (ℓ : @Label nat) : @KeysIntersect.KILabel nat nat := KeysIntersect.KCore ℓ.
Definition kireact (n i e : nat) : @KeysIntersect.KILabel nat nat := KeysIntersect.KReact n i e.

(** ** Reading states *)

(** The kind of a life: 0 Inactive, 1 failed, 2 Loading, 3 Active, 4
    Unloading, 5 Unloading with an error. *)
Definition life_kind {K C : Type} (l : @Life K ΣL C) : nat :=
  match l with
  | Inactive _ None => 0
  | Inactive _ (Some _) => 1
  | Loading _ _ _ _ => 2
  | Active _ _ _ => 3
  | Unloading _ _ _ None => 4
  | Unloading _ _ _ (Some _) => 5
  end.

Definition acc_len {K C : Type} (l : @Life K ΣL C) : nat := length (acc_of ΣL l).

(** The next instruction of a loading fiber: 0 done, 1 fail, 2 put, 3
    provide, 4 spawn, 9 not loading; with its key. *)
Definition next_instr {K C : Type} (l : @Life K ΣL C) : nat * option K :=
  match l with
  | Loading _ P _ _ =>
      match P with
      | PDone => (0, None)
      | PFail => (1, None)
      | POp k _ _ => (2, Some k)
      | PProvide k _ _ => (3, Some k)
      | PSpawn _ _ => (4, None)
      end
  | _ => (9, None)
  end.


Definition binding_of {K C : Type} (γ : @State K ΣL C) (k : K) : option (nat * list nat) :=
  match binds ΣL γ k with
  | Some b => Some (owner ΣL b, (bst ΣL b : St ΣL))
  | None => None
  end.

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory "difftest/compose".
Extraction "composecalc.ml"
  kput kprovide kspawn kdone kfail klocal kglobal
  ccomp cinit cstep
  xocomp xoinit xostep
  ixcomp ixinit ixstep ixcore ixreact
  kcomp kinit kkstep
  kocomp koinit kostep'
  kicomp kiinit kistep' kicore kireact
  life_kind acc_len next_instr binding_of
  names fibers next life comp parent disposed Scoped.scope Scoped.base.
