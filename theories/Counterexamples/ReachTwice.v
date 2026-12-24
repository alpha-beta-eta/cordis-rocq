(** * L4 fails with two inputs in flight (docs/properties/LOCALITY.md, section 3.2)

    [ReachOnce.reach_L4]: one input at a settled state, then any run of
    lifecycle steps, and every fiber begins at most once. Here a second
    input arrives before the first has settled, and the bound fails under
    some schedules but not others.

    Three components and two keys, no operations, no spawns. [E] provides
    [k0]; [A] declares [k0] and provides [k1]; [D] declares [k1]. At the
    settled state [g0], [E] and [A] are Active. The first input inserts
    [D]; the second restarts [E]. [A]'s target is now ⊥ but [A] is still
    Active until it takes [L-Leave], so [D] can begin against the old [A]
    ([bad]): [A] then leaves, [D] diverts, and after [E] and [A] reload
    [D] begins again. If [A] leaves first ([good]), [D] waits and begins
    once. Both runs end quiet in the same fibers and bindings
    ([two_inputs]).

    So with several inputs in flight the bound depends on the schedule;
    [ReachOnce]'s guard argument needs the cone torn down before anything
    in it begins, which a second input arriving mid-way can undo. The
    instance meets every hypothesis of [reach_L4] ([twice_hyps]). *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses.
From Cordis Require Import Prelude Service Calculus Preservation Progress Termination.
From Cordis Require Reach ReachOnce Counterexamples.ReactRace.
Import ListNotations.

(** ** Checking settledness of a concrete state *)
Section Check.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).

  Definition settledb (γ : State) : bool :=
    forallb (fun n => match fibers Σ γ n with
                      | Some f =>
                          match life Σ f with
                          | Inactive _ (Some _) => negb (disposed Σ f)
                          | Inactive _ None =>
                              negb (disposed Σ f) &&
                              match target Σ prog γ n with None => true | Some _ => false end
                          | Active _ _ w => target_is K_eq_dec Σ prog γ n w
                          | _ => false
                          end
                      | None => true
                      end) (names Σ γ).

  Lemma settledb_ok (γ : State) : WF K_eq_dec Σ prog γ -> settledb γ = true -> settled Σ prog γ.
  Proof.
    intros W Q n f Hn.
    pose proof (proj1 (forallb_forall _ _) Q n (in_names K_eq_dec Σ prog γ n f W Hn)) as Qn.
    cbn beta in Qn; rewrite Hn in Qn; unfold settled_fiber.
    destruct (life Σ f) as [[z|]|P acc w|acc w|acc w z]; try discriminate.
    - apply negb_true_iff; exact Qn.
    - apply andb_true_iff in Qn as [Q1 Q2]; split; [apply negb_true_iff; exact Q1|].
      destruct (target Σ prog γ n); [discriminate | reflexivity].
    - unfold target_is in Qn; destruct (target Σ prog γ n) as [w'|]; [|discriminate].
      destruct (view_eq_dec K_eq_dec w w') as [->|]; [reflexivity | discriminate].
  Qed.
End Check.

(** ** The instance *)
Definition ΣT : Service :=
  {| St := unit; st_eq := eq; st_eq_equiv := @eq_equivalence unit; Op := Empty_set; Out := unit;
     run := fun a _ _ => match a with end |}.

Definition k0 : nat := 0.
Definition k1 : nat := 1.

(** Component 0 is [E], 1 is [A], 2 is [D]. *)
Definition progT (c : nat) : @Component nat ΣT nat :=
  match c with
  | 0 => mkComponent [] [k0] (PProvide k0 (tt : St ΣT) PDone) []
  | 1 => mkComponent [k0] [k1] (PProvide k1 (tt : St ΣT) PDone) []
  | 2 => mkComponent [k1] [] PDone []
  | _ => mkComponent [] [] PDone []
  end.

Definition rankT (c : nat) : nat := Nat.min c 3.

Lemma hypT_HK : forall c, Bounded ΣT 1 (body ΣT (progT c)).
Proof. intros [|[|[|c]]]; cbn; repeat constructor. Qed.

Lemma hypT_rank : forall c c', Above ΣT progT c c' -> rankT c < rankT c'.
Proof.
  intros c c' [(k & Hp & Hd)|[Hs|Hr]].
  - destruct c as [|[|[|c]]]; cbn in Hp; try contradiction;
      destruct Hp as [<-|[]]; destruct c' as [|[|[|c']]]; cbn in Hd;
      repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] | H : False |- _ => destruct H end;
      cbv in *; first [discriminate | lia].
  - destruct c as [|[|[|c]]]; cbn in Hs;
      repeat match goal with H : SpawnIn _ _ _ |- _ => inversion H; clear H; subst end.
  - destruct c as [|[|[|c]]]; cbn in Hr; contradiction.
Qed.

Lemma hypT_ns : forall c c', ~ SpawnIn ΣT c' (body ΣT (progT c)).
Proof.
  intros [|[|[|c]]] c' H; cbn in H;
    repeat match goal with H : SpawnIn _ _ _ |- _ => inversion H; clear H; subst end.
Qed.

Local Notation ST := (@State nat ΣT nat).
Notation stepT := (Calculus.step Nat.eq_dec ΣT progT).
Notation runT := (Calculus.run_labels Nat.eq_dec ΣT progT).
Definition get (o : option ST) : ST := match o with Some γ => γ | None => @init nat ΣT nat end.

Lemma run_get (γ : ST) L : runT γ L <> None -> runT γ L = Some (get (runT γ L)).
Proof. destruct (runT γ L); [reflexivity | congruence]. Qed.

Lemma step_get (γ : ST) ℓ : stepT γ ℓ <> None -> stepT γ ℓ = Some (get (stepT γ ℓ)).
Proof. destruct (stepT γ ℓ); [reflexivity | congruence]. Qed.

(** [E] (fiber 0) and [A] (fiber 1) inserted and loaded. *)
Definition L0 : list (@Label nat) :=
  [OInsert 0; OInsert 1; LBegin 0; LStep 0; LStep 0; LBegin 1; LStep 1; LStep 1].
Definition g0 : ST := get (runT (@init nat ΣT nat) L0).

(** First input: insert [D] (fiber 4; names 2 and 3 went to pids). Second:
    restart [E]. *)
Definition g1 : ST := get (stepT g0 (OInsert 2)).
Definition g2 : ST := get (stepT g1 (ORestart 0)).

(** [D] begins against the old [A], which then leaves. *)
Definition bad : list (@Label nat) :=
  [LBegin 4; LLeave 1; LDivert 4; LUnloaded 4; LUndo 1; LUnloaded 1; LUndo 0; LUnloaded 0;
   LBegin 0; LStep 0; LStep 0; LBegin 1; LStep 1; LStep 1; LBegin 4; LStep 4].

(** [A] leaves first; [D] waits. *)
Definition good : list (@Label nat) :=
  [LLeave 1; LUndo 1; LUnloaded 1; LUndo 0; LUnloaded 0;
   LBegin 0; LStep 0; LStep 0; LBegin 1; LStep 1; LStep 1; LBegin 4; LStep 4].

Definition gb : ST := get (runT g2 bad).
Definition gg : ST := get (runT g2 good).

Ltac nn := vm_compute; discriminate.

Lemma tinv_g0 : TInv Nat.eq_dec ΣT progT 1 g0.
Proof.
  assert (H : forall L (γ : ST), TInv Nat.eq_dec ΣT progT 1 γ -> runT γ L <> None ->
                TInv Nat.eq_dec ΣT progT 1 (get (runT γ L))).
  { induction L as [|ℓ L IH]; intros γ T Hr; cbn in Hr |- *; [exact T|].
    destruct (stepT γ ℓ) as [γ1|] eqn:Hs; [|congruence].
    exact (IH γ1 (tinv_step Nat.eq_dec ΣT progT 1 hypT_HK γ γ1 ℓ T Hs) Hr). }
  apply H; [exact (tinv_init Nat.eq_dec ΣT progT 1) | nn].
Qed.

Lemma wf_run (γ : ST) L : WF Nat.eq_dec ΣT progT γ -> runT γ L <> None -> WF Nat.eq_dec ΣT progT (get (runT γ L)).
Proof. intros W H; exact (ReactRace.run_wf Nat.eq_dec ΣT progT _ _ _ W (run_get γ L H)). Qed.

Lemma wf_step (γ : ST) ℓ : WF Nat.eq_dec ΣT progT γ -> stepT γ ℓ <> None -> WF Nat.eq_dec ΣT progT (get (stepT γ ℓ)).
Proof. intros W H; exact (preservation Nat.eq_dec ΣT progT _ _ _ W (step_get γ ℓ H)). Qed.

Lemma wf_g2 : WF Nat.eq_dec ΣT progT g2.
Proof. unfold g2, g1; apply wf_step; [|nn]; apply wf_step; [exact (t_wf _ _ _ _ _ tinv_g0) | nn]. Qed.

Lemma lifecycle_of (L : list (@Label nat)) :
  forallb ReactRace.lifeb L = true -> @ReachOnce.Lifecycle nat L.
Proof.
  intros H ℓ Hin; pose proof (proj1 (forallb_forall _ _) H ℓ Hin) as Hl.
  destruct ℓ; cbn in Hl; try discriminate; eexists; cbn; tauto.
Qed.

(** The instance meets the hypotheses of [reach_L4], and the first input
    alone is an input at a settled state. *)
Lemma twice_hyps :
  (forall c, Bounded ΣT 1 (body ΣT (progT c))) /\
  (forall c c', Above ΣT progT c c' -> rankT c < rankT c') /\
  (forall c c', ~ SpawnIn ΣT c' (body ΣT (progT c))) /\
  TInv Nat.eq_dec ΣT progT 1 g0 /\ settled ΣT progT g0 /\
  Reach.InputAt ΣT g0 (OInsert 2) (next ΣT g0) /\ stepT g0 (OInsert 2) = Some g1 /\
  Reach.InputAt ΣT g1 (ORestart 0) 0 /\ stepT g1 (ORestart 0) = Some g2.
Proof.
  split; [exact hypT_HK|]; split; [exact hypT_rank|]; split; [exact hypT_ns|].
  split; [exact tinv_g0|].
  split; [apply (settledb_ok Nat.eq_dec ΣT progT _ (t_wf _ _ _ _ _ tinv_g0)); vm_compute; reflexivity|].
  split; [left; exists 2; split; reflexivity|].
  split; [apply step_get; nn|].
  split; [right; right; left; reflexivity|].
  apply step_get; nn.
Qed.

(** Two schedules after the same two inputs: in [bad] fiber 4 begins
    twice, in [good] once; both end quiet, with the same fibers and
    bindings. *)
Theorem two_inputs :
  ReachOnce.Lifecycle bad /\ runT g2 bad = Some gb /\ quiet Nat.eq_dec ΣT progT gb /\
  ReachOnce.begins 4 bad = 2 /\
  ReachOnce.Lifecycle good /\ runT g2 good = Some gg /\ quiet Nat.eq_dec ΣT progT gg /\
  ReachOnce.begins 4 good = 1 /\
  next ΣT gb = next ΣT gg /\
  (forall n, n < next ΣT gb -> fibers ΣT gb n = fibers ΣT gg n) /\
  binds ΣT gb k0 = binds ΣT gg k0 /\ binds ΣT gb k1 = binds ΣT gg k1.
Proof.
  split; [apply lifecycle_of; vm_compute; reflexivity|].
  split; [apply run_get; nn|].
  split; [apply (ReactRace.quietb_ok Nat.eq_dec ΣT progT _ (wf_run g2 bad wf_g2 ltac:(nn))); vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [apply lifecycle_of; vm_compute; reflexivity|].
  split; [apply run_get; nn|].
  split; [apply (ReactRace.quietb_ok Nat.eq_dec ΣT progT _ (wf_run g2 good wf_g2 ltac:(nn))); vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [|split; vm_compute; reflexivity].
  assert (E : next ΣT gb = 7) by (vm_compute; reflexivity).
  rewrite E; intros n Hn.
  do 7 (destruct n as [|n]; [vm_compute; reflexivity|]); lia.
Qed.
