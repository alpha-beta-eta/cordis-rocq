(** * Each input cuts over at one point (P2s, input granularity; docs/properties/PROPERTIES.md P2)

    At input granularity a transaction is an input together with its
    propagation, and serializability asks for an order of the inputs such
    that every episode sees exactly a prefix of it, restricted to what its
    upstream reaches, with inputs whose propagation finished before
    another began kept in real-time order.

    This file gives that order inside one execution, comparing histories
    rather than states. An input acting on fiber [o] (a forced restart, a
    reset, an insertion, a reaction's spawn) draws pids from [t], the
    counter at the input. Along the run it cuts over at one point:

    - [restart_cut]: after a restart, as long as [o] is still unloading
      its old life, every key [o] binds carries a pid below [t]; no state
      is settled then, and [o] cannot be restarted again. From the first
      state where that ends, every key [o] binds carries a pid at or
      above [t], in every later state.
    - [fresh_cut]: a reset, an insertion or a spawn cuts over at once.

    A read anywhere up an episode's closure is a key bound now
    ([Glitch.closure_bound]), so in each state the reads of [o] are all
    old or all new, across every fiber and every closure
    ([restart_uniform]): no episode sees half of an input.

    Order the inputs by their cut-over points and the episodes by their
    begins. Cut-over is a single point and permanent, so an episode
    begun at a given point sees exactly the inputs cut over before it,
    among the fibers its closure reaches; and its reads stay as they
    were for its whole life ([GlitchSerial.episode_serial]). Real time:
    a restart cuts over before any settled state that follows it
    ([restart_settled]), so inputs separated by a settled state keep
    their order, and two restarts of one fiber keep theirs.

    Not covered: a disposal (what it changes is that [o] goes away, not
    which pid is read), and comparing each episode's view with the state
    an actual serial execution reaches. The latter has to match fibers
    and pids across executions, and needs an episode to behave the same
    given the same view; the stored values that interleaved operations
    and their undos leave behind probably make that need an assumption
    that undo restores exactly. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Progress ReactTwo Glitch.
From Cordis Require Dynamic.
Import ListNotations.

Section Cut.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation run := (run_labels K_eq_dec Σ prog).

  Local Ltac crush H :=
    cbn [Calculus.step] in H; unfold load_step, undo_step in H; cbv zeta in H;
    repeat match type of H with context [match ?e with _ => _ end] => destruct e eqn:? end;
    try discriminate; injection H as <-.
  Local Ltac eqbs H :=
    repeat match type of H with context [Nat.eqb ?a ?b] =>
      let E := fresh "E" in destruct (Nat.eqb_spec a b) as [E|E] end.

  (** A provision a fiber holds after a step it held before, or it was
      just drawn. *)
  Lemma uprov_step (γ γ' : State) ℓ x f' k p :
    step γ ℓ = Some γ' -> fibers Σ γ' x = Some f' -> In (UProv Σ k p) (acc_of Σ (life Σ f')) ->
    (exists f, fibers Σ γ x = Some f /\ In (UProv Σ k p) (acc_of Σ (life Σ f))) \/ next Σ γ <= p.
  Proof.
    intros H Hx Hin; destruct ℓ; crush H; cbn in Hx; unfold fupd in Hx; eqbs Hx; subst;
      try (left; eexists; split; [eassumption|exact Hin]; fail);
      try (injection Hx as <-; cbn in Hin).
    all: try (destruct Hin; fail).
    all: try (match goal with E : life Σ ?f = _ |- _ =>
               left; exists f; split; [assumption|]; rewrite E; cbn in Hin |- *; auto with datatypes end; fail).
    all: try (destruct Hin as [E0|Hin];
              [ first [discriminate | injection E0 as <- <-; right; lia]
              | match goal with E : life Σ ?f = _ |- _ =>
                  left; exists f; split; [assumption|]; rewrite E; cbn; auto with datatypes end ]; fail).
    all: try (left; eexists; split; eassumption; fail).
    all: discriminate.
  Qed.

  (** [o] holds only provisions drawn at or after [t]. *)
  Definition Cut (o t : nat) (γ : State) : Prop :=
    forall f k p, fibers Σ γ o = Some f -> In (UProv Σ k p) (acc_of Σ (life Σ f)) -> t <= p.

  (** [o] is unloading a life whose provisions were all drawn before [t]. *)
  Definition Old (o t : nat) (γ : State) : Prop :=
    exists f acc w z, fibers Σ γ o = Some f /\ life Σ f = Unloading Σ acc w z /\
      forall k p, In (UProv Σ k p) acc -> p < t.

  (** A key bound by [o] under pid [p]. *)
  Definition Owned (γ : State) (o : nat) (k : K) (p : nat) : Prop :=
    exists b, binds Σ γ k = Some b /\ pid Σ b = p /\ owner Σ b = o.

  Lemma cut_step (γ γ' : State) ℓ o t :
    Cut o t γ -> t <= next Σ γ -> step γ ℓ = Some γ' -> Cut o t γ'.
  Proof.
    intros Hc Ht Hs f' k p Ho Hin.
    destruct (uprov_step γ γ' ℓ o f' k p Hs Ho Hin) as [(f & Hf & Hin0)|Hp]; [|lia].
    exact (Hc f k p Hf Hin0).
  Qed.

  Lemma cut_run (γ γ' : State) ls o t :
    Cut o t γ -> t <= next Σ γ -> run γ ls = Some γ' -> Cut o t γ' /\ t <= next Σ γ'.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; cbn; intros γ Hc Ht Hr; [injection Hr as <-; auto|].
    destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
    pose proof (Dynamic.step_next K_eq_dec Σ prog γ γ1 ℓ Hs).
    apply (IH γ1); [exact (cut_step γ γ1 ℓ o t Hc Ht Hs) | lia | exact Hr].
  Qed.

  Lemma old_step (γ γ' : State) ℓ o t :
    WF γ -> Old o t γ -> step γ ℓ = Some γ' -> Old o t γ' \/ Cut o t γ'.
  Proof.
    intros W (f & acc & w & z & Hf & Hl & Hp) Hs.
    destruct (fibers Σ γ' o) as [f'|] eqn:Ho; [|right; intros f0 k p E; congruence].
    assert (Hne : o <> next Σ γ) by (pose proof (wf_names _ _ _ _ W o f Hf); lia).
    destruct (life_trans K_eq_dec Σ prog γ γ' ℓ o f' Hs Ho Hne) as (f0 & H0 & T).
    rewrite Hf in H0; injection H0 as <-; rewrite Hl in T.
    remember (Unloading Σ acc w z) as l0 eqn:El; remember (life Σ f') as l1 eqn:El1.
    destruct T; try discriminate.
    - left; exists f', acc, w, z; subst; auto.
    - injection El as <- <- <-; left; exists f', acc0, w0, z0; split; [exact Ho|]; split; [auto|].
      intros k p Hin; apply (Hp k p); right; exact Hin.
    - right; intros f1 k p E Hin; rewrite Ho in E; injection E as <-.
      rewrite <- El1 in Hin; destruct Hin.
  Qed.

  Lemma phase_run (γ γ' : State) ls o t :
    WF γ -> Old o t γ \/ Cut o t γ -> t <= next Σ γ -> run γ ls = Some γ' ->
    WF γ' /\ (Old o t γ' \/ Cut o t γ') /\ t <= next Σ γ'.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; cbn; intros γ W Hph Ht Hr; [injection Hr as <-; auto|].
    destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
    pose proof (Dynamic.step_next K_eq_dec Σ prog γ γ1 ℓ Hs).
    apply (IH γ1); [exact (preservation _ _ _ _ _ _ W Hs) | | lia | exact Hr].
    destruct Hph as [Ho|Hc]; [exact (old_step γ γ1 ℓ o t W Ho Hs)|].
    right; exact (cut_step γ γ1 ℓ o t Hc Ht Hs).
  Qed.
  Lemma owned_acc (γ : State) o k p : WF γ -> Owned γ o k p ->
    exists f, fibers Σ γ o = Some f /\ In (UProv Σ k p) (acc_of Σ (life Σ f)).
  Proof.
    intros W (b & Hb & <- & <-).
    destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Hfo & _ & _ & Hin); eauto.
  Qed.

  Lemma old_owned (γ : State) o t k p : WF γ -> Old o t γ -> Owned γ o k p -> p < t.
  Proof.
    intros W (f & acc & w & z & Hf & Hl & Hp) Ho.
    destruct (owned_acc γ o k p W Ho) as (f' & Hf' & Hin).
    rewrite Hf in Hf'; injection Hf' as <-; rewrite Hl in Hin; exact (Hp k p Hin).
  Qed.

  Lemma cut_owned (γ : State) o t k p : WF γ -> Cut o t γ -> Owned γ o k p -> t <= p.
  Proof.
    intros W Hc Ho; destruct (owned_acc γ o k p W Ho) as (f & Hf & Hin); exact (Hc f k p Hf Hin).
  Qed.

  Lemma old_unsettled (γ : State) o t : Old o t γ -> ~ settled Σ prog γ.
  Proof.
    intros (f & acc & w & z & Hf & Hl & _) Hs.
    specialize (Hs o f Hf); unfold settled_fiber in Hs; rewrite Hl in Hs; exact Hs.
  Qed.

  Lemma old_no_restart (γ γ' : State) o t : Old o t γ -> step γ (ORestart o) <> Some γ'.
  Proof.
    intros (f & acc & w & z & Hf & Hl & _) Hs; cbn [Calculus.step] in Hs.
    rewrite Hf, Hl in Hs; destruct (disposed Σ f); discriminate.
  Qed.

  (** A forced restart leaves its fiber unloading an old life. *)
  Lemma restart_old (γ γ' : State) o : WF γ -> step γ (ORestart o) = Some γ' -> Old o (next Σ γ) γ'.
  Proof.
    intros W Hs; pose proof Hs as Hs0; cbn [Calculus.step] in Hs.
    destruct (fibers Σ γ o) as [f|] eqn:Hf; [|discriminate].
    destruct (disposed Σ f); [discriminate|].
    destruct (life Σ f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate;
      injection Hs as <-; exists (mkFiber Σ (comp Σ f) (parent Σ f) (disposed Σ f) (Unloading Σ acc w None)), acc, w, None;
      (split; [rewrite fibers_set_life, Nat.eqb_refl; reflexivity|]); split; [reflexivity| |reflexivity|];
      intros k p Hin;
      destruct (wf_uprov _ _ _ _ W o f k p Hf ltac:(rewrite Hl; exact Hin)) as (b & Hb & <- & _);
      exact (wf_pids _ _ _ _ W k b Hb).
  Qed.

  (** Insertions, reactions and resets start from a fiber holding nothing. *)
  Lemma fresh_input (γ γ' : State) ℓ o :
    WF γ -> step γ ℓ = Some γ' ->
    (ℓ = OReset o \/ (exists c, ℓ = OInsert c /\ o = next Σ γ) \/
     (exists n i, ℓ = OReact n i /\ o = next Σ γ)) ->
    Cut o (next Σ γ) γ'.
  Proof.
    intros W Hs Hl f k p Ho Hin.
    destruct Hl as [->|[(c & -> & ->)|(n & i & -> & ->)]]; crush Hs; cbn in Ho; unfold fupd in Ho;
      eqbs Ho; subst; try lia; injection Ho as <-; cbn in Hin; try destruct Hin.
    all: first [discriminate | exfalso; match goal with Hq : fibers Σ ?g (next Σ ?g) = Some _ |- _ =>
                 pose proof (wf_names _ _ _ _ W _ _ Hq); lia end].
  Qed.
  Lemma run_wf (γ γ' : State) ls : WF γ -> run γ ls = Some γ' -> WF γ'.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; cbn; intros γ W Hr; [congruence|].
    destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
    exact (IH γ1 (preservation _ _ _ _ _ _ W Hs) Hr).
  Qed.

  (** A forced restart of [o] at [γ] cuts over at one point: before it,
      every key [o] binds still carries a pid of the old life, no state is
      settled and [o] cannot be restarted again; from it on, every key
      [o] binds carries a pid drawn after the restart, for good. *)
  Theorem restart_cut ls (γ γ1 γ2 : State) o ls2 :
    run (init Σ) ls = Some γ -> step γ (ORestart o) = Some γ1 -> run γ1 ls2 = Some γ2 ->
    ((forall k p, Owned γ2 o k p -> p < next Σ γ) /\ ~ settled Σ prog γ2 /\
       forall γ', step γ2 (ORestart o) <> Some γ') \/
    ((forall k p, Owned γ2 o k p -> next Σ γ <= p) /\
       forall ls3 γ3, run γ2 ls3 = Some γ3 -> forall k p, Owned γ3 o k p -> next Σ γ <= p).
  Proof.
    intros Hr Hs Hr2.
    pose proof (wf_reachable K_eq_dec Σ prog γ ls Hr) as W.
    pose proof (preservation _ _ _ _ _ _ W Hs) as W1.
    pose proof (Dynamic.step_next K_eq_dec Σ prog γ γ1 _ Hs) as Hn1.
    destruct (phase_run γ1 γ2 ls2 o (next Σ γ) W1 (or_introl (restart_old γ γ1 o W Hs)) Hn1 Hr2)
      as (W2 & [Ho|Hc] & Hn2).
    - left; split; [intros k p; exact (old_owned γ2 o _ k p W2 Ho)|].
      split; [exact (old_unsettled γ2 o _ Ho)|intros γ'; exact (old_no_restart γ2 γ' o _ Ho)].
    - right; split; [intros k p; exact (cut_owned γ2 o _ k p W2 Hc)|].
      intros ls3 γ3 Hr3 k p.
      destruct (cut_run γ2 γ3 ls3 o _ Hc Hn2 Hr3) as (Hc3 & _).
      exact (cut_owned γ3 o _ k p (run_wf γ2 γ3 ls3 W2 Hr3) Hc3).
  Qed.

  (** A reset, an insertion or a reaction cuts over at once. *)
  Theorem fresh_cut ls (γ γ1 γ2 : State) ℓ o ls2 :
    run (init Σ) ls = Some γ -> step γ ℓ = Some γ1 ->
    (ℓ = OReset o \/ (exists c, ℓ = OInsert c /\ o = next Σ γ) \/
     (exists n i, ℓ = OReact n i /\ o = next Σ γ)) ->
    run γ1 ls2 = Some γ2 -> forall k p, Owned γ2 o k p -> next Σ γ <= p.
  Proof.
    intros Hr Hs Hl Hr2 k p.
    pose proof (wf_reachable K_eq_dec Σ prog γ ls Hr) as W.
    pose proof (Dynamic.step_next K_eq_dec Σ prog γ γ1 _ Hs) as Hn1.
    destruct (cut_run γ1 γ2 ls2 o _ (fresh_input γ γ1 ℓ o W Hs Hl) Hn1 Hr2) as (Hc & _).
    exact (cut_owned γ2 o _ k p (run_wf γ1 γ2 ls2 (preservation _ _ _ _ _ _ W Hs) Hr2) Hc).
  Qed.

  (** What an episode reads of [o], anywhere up its closure, is a key [o]
      binds now: so its reads of [o] are all old or all new, as the state
      is. *)
  Lemma up_owned (γ : State) n k p b : WF γ -> Up Σ γ n k p -> binds Σ γ k = Some b ->
    Owned γ (owner Σ b) k p.
  Proof.
    intros W H Hb; destruct (closure_bound K_eq_dec Σ prog γ n k p W H) as (b' & _ & Hb' & Hp & _).
    rewrite Hb in Hb'; injection Hb' as <-; exists b; auto.
  Qed.
  (** No half: two reads of [o], by any two fibers up any two closures,
      are both before the restart or both after. *)
  Corollary restart_uniform ls (γ γ1 γ2 : State) o ls2 n m k k' p p' b b' :
    run (init Σ) ls = Some γ -> step γ (ORestart o) = Some γ1 -> run γ1 ls2 = Some γ2 ->
    Up Σ γ2 n k p -> binds Σ γ2 k = Some b -> owner Σ b = o ->
    Up Σ γ2 m k' p' -> binds Σ γ2 k' = Some b' -> owner Σ b' = o ->
    (p < next Σ γ <-> p' < next Σ γ).
  Proof.
    intros Hr Hs Hr2 H1 Hb1 Ho1 H2 Hb2 Ho2.
    pose proof (run_wf _ _ _ (preservation _ _ _ _ _ _ (wf_reachable K_eq_dec Σ prog γ ls Hr) Hs) Hr2) as W2.
    pose proof (up_owned γ2 n k p b W2 H1 Hb1) as O1; rewrite Ho1 in O1.
    pose proof (up_owned γ2 m k' p' b' W2 H2 Hb2) as O2; rewrite Ho2 in O2.
    destruct (restart_cut ls γ γ1 γ2 o ls2 Hr Hs Hr2) as [(Hold & _)|(Hnew & _)].
    - pose proof (Hold k p O1); pose proof (Hold k' p' O2); lia.
    - pose proof (Hnew k p O1); pose proof (Hnew k' p' O2); lia.
  Qed.

  (** Real time: once a settled state has passed after the restart, every
      read of [o] is of the new life. *)
  Corollary restart_settled ls (γ γ1 σ γ2 : State) o l1 l2 n k p b :
    run (init Σ) ls = Some γ -> step γ (ORestart o) = Some γ1 ->
    run γ1 l1 = Some σ -> settled Σ prog σ -> run σ l2 = Some γ2 ->
    Up Σ γ2 n k p -> binds Σ γ2 k = Some b -> owner Σ b = o -> next Σ γ <= p.
  Proof.
    intros Hr Hs H1 Hst H2 Hu Hb Ho.
    pose proof (preservation _ _ _ _ _ _ (wf_reachable K_eq_dec Σ prog γ ls Hr) Hs) as W1.
    pose proof (up_owned γ2 n k p b (run_wf _ _ _ (run_wf _ _ _ W1 H1) H2) Hu Hb) as O; rewrite Ho in O.
    destruct (restart_cut ls γ γ1 σ o l1 Hr Hs H1) as [(_ & Hn & _)|(_ & Hlater)];
      [contradiction|exact (Hlater l2 γ2 H2 k p O)].
  Qed.
End Cut.
