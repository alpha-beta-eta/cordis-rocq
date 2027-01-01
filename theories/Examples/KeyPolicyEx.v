(** * An append-only key (docs/properties/INTEGRITY.md §3)

    A key holds a base list, set by its provider, and entries appended by
    anybody, each under the token of its operation. The policy opens
    [Append] to others and keeps [SetBase] for the provider.

    - [base_safe]: under the policy no run in which the provider takes no
      step changes the base.
    - [entry_safe]: nor does it remove an entry whose author took no step.
    - [base_overwritten]: without the policy a dependent that declares the
      key passes integrity and overwrites the base.
    - [entry_retracted]: the policy does not make the entries grow only:
      an author that unloads takes its own entry back. *)

From Stdlib Require Import List PeanoNat Bool RelationClasses.
From Cordis Require Import Prelude Service Calculus Recovery Integrity KeyPolicy.
Import ListNotations.

Inductive LOp := Append (v : nat) | SetBase (l : list nat).

Definition LSt : Type := list nat * list (nat * nat).

Definition live (t : nat) (s : LSt) : bool := existsb (fun e => Nat.eqb (fst e) t) (snd s).

Definition drop (t : nat) (s : LSt) : LSt :=
  (fst s, filter (fun e => negb (Nat.eqb (fst e) t)) (snd s)).

(** [Append] refuses a token already in use, which a run never offers. *)
Definition lrun (a : LOp) (t : nat) (s : LSt) : option (LSt * (LSt -> LSt) * unit) :=
  match a with
  | Append v => if live t s then None else Some ((fst s, (t, v) :: snd s), drop t, tt)
  | SetBase l => Some ((l, snd s), fun x => (fst s, snd x), tt)
  end.

Definition Log : Service :=
  {| St := LSt; st_eq := eq; st_eq_equiv := eq_equivalence; Op := LOp; Out := unit; run := lrun |}.

(** Others may append. *)
Definition open (k : nat) (a : Op Log) : Prop := exists v, a = Append v.

(** Component 0 provides key 0 with base [1;2]; component 1 depends on it
    and appends, or, in the table [prog true], sets the base. *)
Definition prog (bad : bool) (c : bool) : @Component nat Log bool :=
  if c then
    {| deps := [0]; provs := [];
       body := POp (Σ := Log) 0 (if bad then SetBase [] else Append 7) (fun _ => PDone); reacts := [] |}
  else
    {| deps := []; provs := [0]; body := PProvide (Σ := Log) 0 ([1; 2], []) PDone; reacts := [] |}.

Local Notation run b := (run_labels Nat.eq_dec Log (prog b)).
Local Notation init := (@init nat Log bool).

Lemma good_policed c : Policed Nat.eq_dec Log (prog false) open c.
Proof.
  intros k a H _; destruct c; cbn in H.
  - inversion H; subst; [exists 7; reflexivity|].
    match goal with H' : OpAt _ _ _ PDone |- _ => inversion H' end.
  - inversion H; subst; match goal with H' : OpAt _ _ _ PDone |- _ => inversion H' end.
Qed.

Theorem base_safe ls0 γ ls γ' b :
  run false init ls0 = Some γ -> run false γ ls = Some γ' ->
  binds Log γ 0 = Some b -> Idle (owner Log b) ls ->
  exists b', binds Log γ' 0 = Some b' /\ pid Log b' = pid Log b /\ fst (bst Log b') = fst (bst Log b).
Proof.
  intros H0 H Hb HN.
  apply (outsiders_keep Nat.eq_dec Log (prog false) open good_policed
           (fun s : LSt => fst s = fst (bst Log b)) γ γ' ls 0 b); auto.
  - intros a t s s' g o [v ->] Hr E; cbn in Hr; destruct (live t s); [discriminate|].
    injection Hr as <- _ _; exact E.
  - intros a t g s [v ->] (x & x' & o & Hr) E; cbn in Hr; destruct (live t x); [discriminate|].
    injection Hr as _ <- _; exact E.
  - exact (iinv_reachable _ _ _ γ ls0 H0).
Qed.

Theorem entry_safe ls0 γ ls γ' b m fm p t v g :
  run false init ls0 = Some γ -> run false γ ls = Some γ' ->
  binds Log γ 0 = Some b ->
  fibers Log γ m = Some fm -> In (UOp Log 0 p t g) (acc_of Log (life Log fm)) ->
  Idle (owner Log b) ls -> Idle m ls ->
  In (t, v) (snd (bst Log b)) ->
  exists b', binds Log γ' 0 = Some b' /\ pid Log b' = pid Log b /\ In (t, v) (snd (bst Log b')).
Proof.
  intros H0 H Hb Hm Hin No Nm.
  apply (outsiders_keep_item Nat.eq_dec Log (prog false) open good_policed
           (fun s : LSt => In (t, v) (snd s)) γ γ' ls 0 b m fm 0 p t g); auto.
  - intros a t' s s' g' o Ne [v' ->] Hr E; cbn in Hr; destruct (live t' s); [discriminate|].
    injection Hr as <- _ _; right; exact E.
  - intros a t' g' s Ne [v' ->] (x & x' & o & Hr) E; cbn in Hr; destruct (live t' x); [discriminate|].
    injection Hr as _ <- _; cbn.
    apply filter_In; split; [exact E|]; cbn.
    destruct (Nat.eqb_spec t t'); [congruence | reflexivity].
  - exact (iinv_reachable _ _ _ γ ls0 H0).
Qed.

(** ** Computed runs *)

(** Insert the provider, let it load; insert the dependent (fiber 2). *)
Definition up : list (@Label bool) :=
  [OInsert false; LBegin 0; LStep 0; LStep 0; OInsert true].
Definition load : list (@Label bool) := [LBegin 2; LStep 2; LStep 2].
Definition unload : list (@Label bool) := [ODispose 2; LLeave 2; LUndo 2; LUnloaded 2].

Definition shown (γ : option (@State nat Log bool)) : option (option LSt) :=
  option_map (fun g => option_map (bst Log) (binds Log g 0)) γ.

Theorem base_overwritten :
  Idle 0 load /\
  shown (run true init up) = Some (Some ([1; 2], [])) /\
  shown (run true init (up ++ load)) = Some (Some ([], [])).
Proof.
  split; [repeat constructor; discriminate|]; split; reflexivity.
Qed.

Theorem entry_retracted :
  Idle 0 unload /\
  shown (run false init (up ++ load)) = Some (Some ([1; 2], [(3, 7)])) /\
  shown (run false init (up ++ load ++ unload)) = Some (Some ([1; 2], [])).
Proof.
  split; [repeat constructor; discriminate|]; split; reflexivity.
Qed.
