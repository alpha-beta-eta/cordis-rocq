(** * Confluence and totality: the control layer needs it

    [Confluence.control_confluence] assumes totality ([Total], the
    paper's Definition 76): every path of a body that reaches [Done]
    provides every key the component declares. It keeps the provision
    invariant [ProvideInv], which [Confluence.active_iff] reads: at a
    settled state a fiber is Active iff each key it needs is declared by
    an Active fiber.

    Without service hypotheses [Total] is needed
    ([control_confluence_needs_total]). An operation's outcome may depend
    on the token, which depends on the schedule; a component that
    provides a key only on one outcome then leaves its dependent Active
    under one schedule and Inactive under another. Every other hypothesis
    of [control_confluence] holds in the example; what fails besides
    [Total] is token irrelevance ([HTI]).

    Under the service hypotheses ([Hwb], [HUI], [HTI], [HRI], [HCom])
    [Total] can go, at every layer above: [StateConf.confluence_no_total]
    (no spawn: the conclusions of [control_confluence] and
    [state_confluence] at once), [SpawnConf.spawn_confluence] and
    [final_agree_w], [Dynamic.dynamic_agree], and [Summary]'s confluence
    tier. There an Active fiber follows the ideal trace of its body
    ([Episode.EPInv]), so two final states agree at once, by induction on
    the rank, on which fibers are Active and on which keys they bind. *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses Permutation Sorted Wf_nat.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering Recovery
  Progress Termination Confluence StateInv Episode StateConf.
Import ListNotations.

(** ** The control layer needs [Total] *)
Module TotalNeeded.

  (** One service: the outcome of the only operation is the parity of the
      token the runtime hands it. *)
  Definition ΣT : Service :=
    {| St := unit; st_eq := eq; st_eq_equiv := eq_equivalence;
       Op := unit; Out := bool;
       run := fun _ t _ => Some (tt, fun s => s, Nat.even t) |}.

  (** Component 0 provides key 0. Component 1 provides key 1, runs the
      operation on it and provides key 2 only if the outcome is [true]; it
      declares both keys, so it is not total. Component 2 needs key 2. *)
  Definition progT (c : nat) : @Component nat ΣT nat :=
    match c with
    | 0 => mkComponent [] [0] (PProvide (Σ := ΣT) 0 tt PDone) []
    | 1 => mkComponent [] [1; 2]
             (PProvide (Σ := ΣT) 1 tt
                (POp (Σ := ΣT) 1 tt (fun o : bool => if o then PProvide (Σ := ΣT) 2 tt PDone else PDone))) []
    | 2 => mkComponent [2] [] PDone []
    | _ => mkComponent [] [] PDone []
    end.

  Definition stepT := step Nat.eq_dec ΣT progT.
  Definition runT := run_labels Nat.eq_dec ΣT progT.

  Definition get (o : option (@State nat ΣT nat)) : @State nat ΣT nat :=
    match o with Some γ => γ | None => @init nat ΣT nat end.

  (** Fiber 0 runs component 1, fiber 1 component 2, fiber 2 component 0. *)
  Definition γ0 := get (runT (@init nat ΣT nat) [OInsert 1; OInsert 2; OInsert 0]).

  (** Fiber 0 first: its operation gets token 4. *)
  Definition γ1 := get (runT γ0 [LBegin 0; LStep 0; LStep 0; LStep 0; LStep 0;
                                 LBegin 2; LStep 2; LStep 2; LBegin 1; LStep 1]).
  (** Fiber 2 first: the operation gets token 5. *)
  Definition γ2 := get (runT γ0 [LBegin 2; LStep 2; LStep 2;
                                 LBegin 0; LStep 0; LStep 0; LStep 0]).

  Definition rankT (c : nat) : nat := match c with 2 => 1 | _ => 0 end.

  Ltac nospawn :=
    repeat match goal with
      | H : SpawnIn _ _ PDone |- _ => inversion H
      | H : SpawnIn _ _ (PProvide _ _ _) |- _ => inversion H; clear H; subst
      | H : SpawnIn _ _ (POp _ _ _) |- _ => inversion H; clear H; subst
      | H : SpawnIn _ _ ((fun _ => _) _) |- _ => cbn beta in H
      | H : SpawnIn _ _ (if ?o then _ else _) |- _ => destruct o
      end.

  Lemma noSpawnT : forall c c', ~ SpawnIn ΣT c' (body ΣT (progT c)).
  Proof. intros c c' Hs; destruct c as [|[|[|c]]]; cbn in Hs; nospawn. Qed.

  Lemma rankT_ok : forall c c', Above ΣT progT c c' -> rankT c < rankT c'.
  Proof.
    intros c c' [(k & Hp & Hd)|[Hs|Hr]].
    - destruct c as [|[|[|c]]]; cbn in Hp; try tauto;
        destruct c' as [|[|[|c']]]; cbn in Hd; try tauto; intuition (subst; try discriminate; cbn; lia).
    - exfalso; exact (noSpawnT c c' Hs).
    - destruct c as [|[|[|c]]]; cbn in Hr; destruct Hr.
  Qed.

  Lemma not_totalT : ~ (forall c k, In k (provs ΣT (progT c)) -> AllDoneProv ΣT k (body ΣT (progT c))).
  Proof.
    intros H; specialize (H 1 2 ltac:(cbn; tauto)); cbn in H.
    inversion H; subst; match goal with H : AllDoneProv _ _ _ |- _ => inversion H; subst end.
    match goal with H : forall o, _ |- _ => specialize (H false); cbn in H; inversion H end.
  Qed.

  Lemma run_lrun (γ : @State nat ΣT nat) ls γ' :
    Forall (is_lifecycle (C := nat)) ls -> runT γ ls = Some γ' -> LRun Nat.eq_dec ΣT progT γ γ'.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ HF H; cbn in H.
    - injection H as <-; constructor.
    - inversion HF as [|? ? Hl HF']; subst.
      destruct (step Nat.eq_dec ΣT progT γ ℓ) as [γa|] eqn:Hs; [|discriminate].
      exact (lr_cons _ _ _ γ ℓ γa γ' Hl Hs (IH γa HF' H)).
  Qed.

  Ltac lc :=
    apply Forall_forall; intros l Hl; cbn in Hl;
    repeat (destruct Hl as [<-|Hl]; [match goal with |- is_lifecycle (LBegin ?n) => exists n | |- is_lifecycle (LStep ?n) => exists n end; cbn; tauto|]); destruct Hl.

  Lemma lrun1 : LRun Nat.eq_dec ΣT progT γ0 γ1.
  Proof. apply (run_lrun γ0 [LBegin 0; LStep 0; LStep 0; LStep 0; LStep 0;
                             LBegin 2; LStep 2; LStep 2; LBegin 1; LStep 1]); [lc | vm_compute; reflexivity]. Qed.

  Lemma lrun2 : LRun Nat.eq_dec ΣT progT γ0 γ2.
  Proof. apply (run_lrun γ0 [LBegin 2; LStep 2; LStep 2; LBegin 0; LStep 0; LStep 0; LStep 0]); [lc | vm_compute; reflexivity]. Qed.

  Ltac quiet_tac :=
    intros n ℓ Hin; destruct n as [|[|[|n]]];
    [ .. | refine (step_absent Nat.eq_dec ΣT progT _ _ _ _ Hin); vm_compute; reflexivity];
    cbn [lifecycle_labels In] in Hin;
    repeat (destruct Hin as [<-|Hin]; [vm_compute; reflexivity|]); destruct Hin.

  Lemma quiet1 : quiet Nat.eq_dec ΣT progT γ1.
  Proof. quiet_tac. Qed.
  Lemma quiet2 : quiet Nat.eq_dec ΣT progT γ2.
  Proof. quiet_tac. Qed.

  Ltac nofailed_tac :=
    intros n f e Hn; destruct n as [|[|[|n]]]; vm_compute in Hn;
    try discriminate; injection Hn as <-; discriminate.

  Lemma nf1 : NoFailed ΣT γ1.
  Proof. nofailed_tac. Qed.
  Lemma nf2 : NoFailed ΣT γ2.
  Proof. nofailed_tac. Qed.

  Lemma cinv0 : CInv Nat.eq_dec ΣT progT γ0.
  Proof.
    split.
    - pose proof (tinvw_init Nat.eq_dec ΣT progT) as I.
      unfold γ0, get, runT; cbn [run_labels].
      destruct (step Nat.eq_dec ΣT progT (@init nat ΣT nat) (OInsert 1)) as [γa|] eqn:Ea; [|discriminate].
      pose proof (tinvw_step Nat.eq_dec ΣT progT _ _ _ I Ea) as Ia.
      destruct (step Nat.eq_dec ΣT progT γa (OInsert 2)) as [γb|] eqn:Eb; [|vm_compute in Ea; injection Ea as <-; discriminate].
      pose proof (tinvw_step Nat.eq_dec ΣT progT _ _ _ Ia Eb) as Ib.
      destruct (step Nat.eq_dec ΣT progT γb (OInsert 0)) as [γc|] eqn:Ec;
        [exact (tinvw_step Nat.eq_dec ΣT progT _ _ _ Ib Ec)|].
      vm_compute in Ea; injection Ea as <-; vm_compute in Eb; injection Eb as <-; discriminate.
    - intros n f Hn; destruct n as [|[|[|n]]]; vm_compute in Hn; try discriminate; injection Hn as <-; exact I.
    - intros n f m Hn; destruct n as [|[|[|n]]]; vm_compute in Hn; try discriminate; injection Hn as <-; cbn; tauto.
  Qed.

  (** Fiber 1 is Active at one final state and Inactive at the other. *)
  Lemma split_activity :
    exists f1 f2, fibers ΣT γ1 1 = Some f1 /\ fibers ΣT γ2 1 = Some f2 /\
      is_active ΣT (life ΣT f1) = true /\ is_active ΣT (life ΣT f2) = false.
  Proof. vm_compute; eauto 6. Qed.

End TotalNeeded.

(** [Confluence.control_confluence] with [Total] dropped is false: every
    other hypothesis holds, and two quiet, failure-free lifecycle runs from
    one state leave a fiber Active at one end and Inactive at the other.
    The outcome of an operation depends on the token, so whether component
    1 provides key 2 depends on the schedule. *)
Theorem control_confluence_needs_total :
  exists (Σ : Service) (prog : nat -> @Component nat Σ nat) (rank : nat -> nat),
    (forall c c', Above Σ prog c c' -> rank c < rank c') /\
    (forall c c', ~ SpawnIn Σ c' (body Σ (prog c))) /\
    ~ (forall c k, In k (provs Σ (prog c)) -> AllDoneProv Σ k (body Σ (prog c))) /\
    ~ (forall γ0 γ1 γ2,
         CInv Nat.eq_dec Σ prog γ0 -> LRun Nat.eq_dec Σ prog γ0 γ1 -> LRun Nat.eq_dec Σ prog γ0 γ2 ->
         quiet Nat.eq_dec Σ prog γ1 -> quiet Nat.eq_dec Σ prog γ2 ->
         NoFailed Σ γ1 -> NoFailed Σ γ2 ->
         forall n f1 f2, fibers Σ γ1 n = Some f1 -> fibers Σ γ2 n = Some f2 ->
           is_active Σ (life Σ f1) = is_active Σ (life Σ f2)).
Proof.
  exists TotalNeeded.ΣT, TotalNeeded.progT, TotalNeeded.rankT.
  split; [exact TotalNeeded.rankT_ok|]; split; [exact TotalNeeded.noSpawnT|].
  split; [exact TotalNeeded.not_totalT|].
  intros H; destruct TotalNeeded.split_activity as (f1 & f2 & H1 & H2 & A1 & A2).
  pose proof (H _ _ _ TotalNeeded.cinv0 TotalNeeded.lrun1 TotalNeeded.lrun2 TotalNeeded.quiet1
                TotalNeeded.quiet2 TotalNeeded.nf1 TotalNeeded.nf2 1 f1 f2 H1 H2) as E.
  congruence.
Qed.
