(** * Compositions of hygienic keys as references for edsl/runtime/rt.js

    The steps of [keys/theories/KeysOptional.v] ([kostep]) and
    [keys/theories/KeysIntersect.v] ([kistep]) at the instance of
    [ExtractKeys.v]: names are natural numbers and the service is the
    contribution multiset of [Services/Listeners.v]. The replay
    ([keysext/replay.ml]) runs rt.js in its default [keys: "scoped"] mode
    with optional dependencies or scoped reactions, and checks every rt
    step against one step of the composition.

    Optional components choose their body by the presence of their first
    optional name ([b_absent] / [b_present]). Handler families are
    offsets: the [i]-th handler of a component at payload [e] is the
    component [off_i + e].

    Nothing here is proved. Compile from the repository root with
    [-Q theories Cordis -Q keys/theories CordisKeys -Q errors/theories CordisErr]. *)

From Stdlib Require Import List PeanoNat.
From Cordis Require Import Prelude Service Calculus Services.Listeners.
From CordisKeys Require Import Scoped KeysOptional KeysIntersect.
Import ListNotations.

Definition ΣL : Service := Listeners nat Nat.eq_dec.
Definition KProg := @Prog nat ΣL nat.
Definition KKey := (Scope * nat)%type.

Definition kput (k v : nat) (P : KProg) : KProg := POp (Σ := ΣL) k (@LOn nat v) (fun _ => P).
Definition kprovide (k : nat) (P : KProg) : KProg := PProvide (Σ := ΣL) k (@nil nat) P.
Definition kspawn (c : nat) (P : KProg) : KProg := PSpawn (Σ := ΣL) c P.
Definition kdone : KProg := PDone (Σ := ΣL).
Definition klocal (x : nat) : @Dep nat := Local x.
Definition kglobal (x : nat) : @Dep nat := Global x.

Definition kprio (ps : list (nat * nat)) (y : nat) : nat :=
  match find (fun p => Nat.eqb (fst p) y) ps with Some (_, n) => n | None => 0 end.

(** The next instruction of a loading fiber over keys, for any component type:
    0 done, 1 fail, 2 put, 3 provide, 4 spawn. *)
Definition xinstr {X : Type} (P : @Prog KKey ΣL X) : nat * option KKey * list nat :=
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

Definition xbinding {X : Type} (γ : @State KKey ΣL X) (s : Scope) (y : nat) : option (nat * list nat) :=
  match binds ΣL γ (s, y) with
  | Some b => Some (owner ΣL b, (bst ΣL b : St ΣL))
  | None => None
  end.

(** ** Optional dependencies *)
Definition OComp := @OComponent nat ΣL nat.
Definition OXC := @XC nat (@C' nat nat).
Definition OState := @State KKey ΣL OXC.

Definition kocomp (deps : list (@Dep nat)) (opt privs exports : list nat) (prios : list (nat * nat))
    (b_absent b_present : KProg) (inst : nat) : OComp :=
  @mkO nat ΣL nat deps opt privs exports (kprio prios)
       (fun pres => match opt with y :: _ => if pres y then b_present else b_absent | [] => b_absent end)
       [] inst.

Definition koinit : OState := @init KKey ΣL OXC.

Definition kostep' (oprog : nat -> OComp) (γ : OState) (ℓ : @Calculus.Label nat) : option OState :=
  kostep Nat.eq_dec ΣL oprog γ ℓ.

Definition koenabled (oprog : nat -> OComp) (γ : OState) : list (@Calculus.Label nat) :=
  filter (fun ℓ => match kostep' oprog γ ℓ with Some _ => true | None => false end)
         (flat_map (@lifecycle_labels nat) (names ΣL γ)).

(** ** Intersection lifetimes *)
Definition IComp := @IComponent nat ΣL nat nat.
Definition IXC := @XC nat nat.
Definition IState := @State KKey ΣL IXC.

Definition kicomp (deps : list (@Dep nat)) (privs exports : list nat) (prios : list (nat * nat))
    (body : KProg) (offs : list nat) (inst : nat) : IComp :=
  @mkI nat ΣL nat nat deps privs exports (kprio prios) body (map (fun off => fun e => off + e) offs) inst.

Definition kiinit : IState := @init KKey ΣL IXC.

Definition kistep' (iprog : nat -> IComp) (γ : IState) (ℓ : @KILabel nat nat) : option IState :=
  kistep Nat.eq_dec ΣL iprog γ ℓ.

Definition kicore (ℓ : @Calculus.Label nat) : @KILabel nat nat := KCore ℓ.
Definition kireact (n i e : nat) : @KILabel nat nat := KReact n i e.

Definition kienabled (iprog : nat -> IComp) (γ : IState) : list (@Calculus.Label nat) :=
  filter (fun ℓ => match kistep' iprog γ (KCore ℓ) with Some _ => true | None => false end)
         (flat_map (@lifecycle_labels nat) (names ΣL γ)).

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Set Extraction Output Directory "difftest/keysext".
Extraction "keysextcalc.ml"
  kput kprovide kspawn kdone klocal kglobal xinstr xbinding
  kocomp koinit kostep' koenabled
  kicomp kiinit kistep' kicore kireact kienabled
  fibers binds next life comp parent disposed scope base sel held.
