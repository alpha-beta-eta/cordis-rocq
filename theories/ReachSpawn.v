(** * L4 fails with spawn, already for one input (docs/LOCALITY.md, section 3.2)

    [ReachOnce.reach_L4] assumes no component body spawns. Here one input
    at a settled state, then a run of lifecycle steps, and a fiber begins
    twice; every other hypothesis of [reach_L4] holds ([spawn_hyps]).

    Five components, two keys, no operations. [A] spawns [G] and [P] and
    then fails; [G] provides [j]; [Y] declares [j] and spawns a [P]; [P]
    provides [k]; [D] declares [k]. At the settled state [g0] only [Y] and
    [D] are present, both waiting (nothing provides [j] or [k]). The input
    inserts [A]. [A] spawns [G] and [P], both load, so [D] begins against
    [P] and [Y] begins against [G]. Then [A] fails: rolling back it
    retires [P], [D] leaves, [P] unloads and is removed. [G] is retired
    later, so [Y] is still loading against it; [Y]'s spawn of a new [P]
    no longer conflicts, the new [P] loads, and [D] begins again
    ([twice]).

    Without spawn a loading fiber's failure removes nothing visible: its
    provisions are visible only once it is Active. With spawn its
    children are Active while it is still loading, so its rollback can
    take visible bindings away in the middle of the up phase that
    [ReachOnce] relies on. Counting by canonical name ([SpawnConf.CN])
    does not help: [D] is top level. *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses.
From Cordis Require Import Prelude Service Calculus Preservation Progress Termination.
From Cordis Require Reach ReachOnce ReactRace ReachTwice.
Import ListNotations.

Definition ΣT : Service := ReachTwice.ΣT.

Definition kj : nat := 0.
Definition kk : nat := 1.

(** Component 0 is [A], 1 is [G], 2 is [Y], 3 is [P], 4 is [D]. *)
Definition progS (c : nat) : @Component nat ΣT nat :=
  match c with
  | 0 => mkComponent [] [] (PSpawn 1 (PSpawn 3 PFail)) []
  | 1 => mkComponent [] [kj] (PProvide kj (tt : St ΣT) PDone) []
  | 2 => mkComponent [kj] [] (PSpawn 3 PDone) []
  | 3 => mkComponent [] [kk] (PProvide kk (tt : St ΣT) PDone) []
  | 4 => mkComponent [kk] [] PDone []
  | _ => mkComponent [] [] PDone []
  end.

Definition rankS (c : nat) : nat := Nat.min c 5.

Lemma hypS_HK : forall c, Bounded ΣT 2 (body ΣT (progS c)).
Proof. intros [|[|[|[|[|c]]]]]; cbn; repeat constructor. Qed.

Lemma hypS_rank : forall c c', Above ΣT progS c c' -> rankS c < rankS c'.
Proof.
  intros c c' [(k & Hp & Hd)|[Hs|Hr]].
  - destruct c as [|[|[|[|[|c]]]]]; cbn in Hp; try contradiction;
      destruct Hp as [<-|[]]; destruct c' as [|[|[|[|[|c']]]]]; cbn in Hd;
      repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] | H : False |- _ => destruct H end;
      cbv in *; first [discriminate | lia].
  - destruct c as [|[|[|[|[|c]]]]]; cbn in Hs;
      repeat match goal with H : SpawnIn _ _ _ |- _ => inversion H; clear H; subst end;
      cbv; lia.
  - destruct c as [|[|[|[|[|c]]]]]; cbn in Hr; contradiction.
Qed.

Local Notation ST := (@State nat ΣT nat).
Notation stepS := (Calculus.step Nat.eq_dec ΣT progS).
Notation runS := (Calculus.run_labels Nat.eq_dec ΣT progS).
Definition get (o : option ST) : ST := match o with Some γ => γ | None => @init nat ΣT nat end.

Lemma run_get (γ : ST) L : runS γ L <> None -> runS γ L = Some (get (runS γ L)).
Proof. destruct (runS γ L); [reflexivity | congruence]. Qed.

Lemma step_get (γ : ST) ℓ : stepS γ ℓ <> None -> stepS γ ℓ = Some (get (stepS γ ℓ)).
Proof. destruct (stepS γ ℓ); [reflexivity | congruence]. Qed.

(** [Y] is fiber 0, [D] fiber 1; both wait. *)
Definition g0 : ST := get (runS (@init nat ΣT nat) [OInsert 2; OInsert 4]).

(** The input: insert [A] (fiber 2). *)
Definition g1 : ST := get (stepS g0 (OInsert 0)).

(** [A] spawns [G] (fiber 3) and [P] (fiber 4); [G] provides [j] (pid 5),
    [P] provides [k] (pid 6); [D] begins against [P], [Y] against [G].
    [A] fails and retires [P]; [D] leaves, [P] unloads and is removed.
    [Y] spawns a new [P] (fiber 7), which provides [k] (pid 8), and [D]
    begins again. *)
Definition run1 : list (@Label nat) :=
  [LBegin 2; LStep 2; LStep 2;
   LBegin 3; LStep 3; LStep 3;
   LBegin 4; LStep 4; LStep 4;
   LBegin 1; LStep 1;
   LBegin 0;
   LStep 2; LRetireChild 2; LLeave 4; LLeave 1; LUnloaded 1;
   LUndo 4; LUnloaded 4; LRemove 4;
   LStep 0; LBegin 7; LStep 7; LStep 7;
   LBegin 1].

Definition gr : ST := get (runS g1 run1).

Ltac nn := vm_compute; discriminate.

Lemma tinv_g0 : TInv Nat.eq_dec ΣT progS 2 g0.
Proof.
  assert (H : forall L (γ : ST), TInv Nat.eq_dec ΣT progS 2 γ -> runS γ L <> None ->
                TInv Nat.eq_dec ΣT progS 2 (get (runS γ L))).
  { induction L as [|ℓ L IH]; intros γ T Hr; cbn in Hr |- *; [exact T|].
    destruct (stepS γ ℓ) as [γ1|] eqn:Hs; [|congruence].
    exact (IH γ1 (tinv_step Nat.eq_dec ΣT progS 2 hypS_HK γ γ1 ℓ T Hs) Hr). }
  apply H; [exact (tinv_init Nat.eq_dec ΣT progS 2) | nn].
Qed.

Lemma lifecycle_of (L : list (@Label nat)) :
  forallb ReactRace.lifeb L = true -> @ReachOnce.Lifecycle nat L.
Proof.
  intros H ℓ Hin; pose proof (proj1 (forallb_forall _ _) H ℓ Hin) as Hl.
  destruct ℓ; cbn in Hl; try discriminate; eexists; cbn; tauto.
Qed.

(** Every hypothesis of [reach_L4] except the absence of spawn. *)
Lemma spawn_hyps :
  (forall c, Bounded ΣT 2 (body ΣT (progS c))) /\
  (forall c c', Above ΣT progS c c' -> rankS c < rankS c') /\
  TInv Nat.eq_dec ΣT progS 2 g0 /\ settled ΣT progS g0 /\
  Reach.InputAt ΣT g0 (OInsert 0) (next ΣT g0) /\ stepS g0 (OInsert 0) = Some g1 /\
  SpawnIn ΣT 3 (body ΣT (progS 2)).
Proof.
  split; [exact hypS_HK|]; split; [exact hypS_rank|].
  split; [exact tinv_g0|].
  split; [apply (ReachTwice.settledb_ok Nat.eq_dec ΣT progS _ (t_wf _ _ _ _ _ tinv_g0));
          vm_compute; reflexivity|].
  split; [left; exists 0; split; reflexivity|].
  split; [apply step_get; nn|].
  cbn; repeat constructor.
Qed.

(** One input at a settled state, then lifecycle steps only, and fiber 1
    ([D]) begins twice. *)
Theorem twice :
  ReachOnce.Lifecycle run1 /\ runS g1 run1 = Some gr /\ ReachOnce.begins 1 run1 = 2.
Proof.
  split; [apply lifecycle_of; vm_compute; reflexivity|].
  split; [apply run_get; nn|].
  vm_compute; reflexivity.
Qed.
