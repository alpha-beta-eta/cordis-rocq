(** * Escalation: instances and a counterexample (companion to [Ext/Escalate.v])

    Four computed cases under the OTP policy of [Escalate.v]:

    - [retries_invisible]: a root that always fails is retried once under a
      budget of 1 and twice under a budget of 2, and given up in both; the
      two executions have different supervisor logs and agree up to
      renaming ([Escalate.esc_same_gives] with every premise discharged, so
      the theorem is not vacuous).
    - [child_escalates]: a root spawns a child that always fails. The
      child's node resets it once; with that node exhausted, the parent
      node pays for restarting the parent fiber (which retires the child
      and spawns a new one); when that fails too, the root is given up.
      The end is quiet, with no failure, and agrees with installing nothing
      ([Escalate.esc_static]).
    - [gives_depend_on_schedule]: with a one-cell service whose [Set] and
      [Check] do not commute ([Check] fails once the cell is 1), the same
      user inputs, the same policy and the same budget give two quiet ends
      with no failed fiber: in one the checking plugin ran before the
      setter and stays Active, nothing is given up; in the other it failed,
      was retried, failed again and was given up. The survivors differ, so
      the set of given-up roots, hence the end, depends on the schedule.
      The table fails the confluence tier's [HCom] ([schedule_not_HCom]).
      The premise of [Escalate.otp_no_fail] is false for this table
      ([otp_no_fail_premise_false]): a reachable state has a failed fiber,
      although the run [runa] meets none.
    - [gives_depend_on_schedule_conf]: the same under every confluence
      premise of [Escalate.esc_agree] (a service with no operations, so
      [Hwb], [HUI], [HTI], [HRI], [HCom] hold vacuously, and [Bounded],
      rank and [Total] hold). Roots P (0) and Q (1) each spawn a child
      providing key 0; a spawn conflict is decided first come first
      served, so whichever child is spawned second makes its root fail on
      every retry, and that root is given up: [[1]] in one schedule, [[0]]
      in the other. So the given-up set is not determined under the
      confluence tier, and the cause is a spawn conflict, not operations
      that do not commute. *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode StateConf SpawnConf Dynamic Compose
  Summary ReactRace ReachTwice.
From Cordis Require Import Ext.Orchestrator Ext.Supervisor Ext.Escalate.
Import ListNotations.

(** ** Decidable forms of the policy's premises *)
Section Dec.
  Context {K : Type} (Σ : Service) {C : Type}.
  Variable sv : C -> nat.
  Variable chain : nat -> list nat.

  Definition failb (γ : @State K Σ C) (n : nat) : bool :=
    match fibers Σ γ n with
    | Some f => match life Σ f with Inactive _ (Some _) => true | _ => false end
    | None => false
    end.

  Definition chain_of (γ : @State K Σ C) (n : nat) : list nat :=
    match fibers Σ γ n with Some f => chain (sv (comp Σ f)) | None => [] end.

  Definition parent_of (γ : @State K Σ C) (n : nat) : option nat :=
    match fibers Σ γ n with Some f => parent Σ f | None => None end.

  Fixpoint payerb (B : nat -> nat) (cs : list nat) (j : nat) : bool :=
    match cs with
    | [] => false
    | j' :: cs => if Nat.eqb (B j') 0 then payerb B cs j else Nat.eqb j' j
    end.

  Lemma payerb_ok B cs j : payerb B cs j = true -> payer B cs j.
  Proof.
    induction cs as [|j' cs IH]; cbn; [discriminate|].
    destruct (Nat.eqb_spec (B j') 0) as [E|E].
    - intros H; destruct (IH H) as (pre & post & -> & F).
      exists (j' :: pre), post; split; [reflexivity | constructor; assumption].
    - intros H; apply Nat.eqb_eq in H as ->; exists [], cs; split; [reflexivity | constructor].
  Qed.

  Lemma failb_ok γ n : failb γ n = true -> exists f, fibers Σ γ n = Some f /\ failed_at Σ γ n.
  Proof.
    unfold failb, failed_at; destruct (fibers Σ γ n) as [f|]; [|discriminate].
    destruct (life Σ f) as [[e|]| | |] eqn:El; try discriminate; intros _.
    exists f; split; [reflexivity|]; exists f, e; split; [reflexivity | exact El].
  Qed.

  Lemma fix_reset_b γ rs B n j :
    failb γ n = true -> payerb B (chain_of γ n) j = true -> otp_fix Σ sv chain γ rs B (AReset n) j.
  Proof.
    intros Hf Hp; destruct (failb_ok γ n Hf) as (f & E & Fa).
    unfold chain_of in Hp; rewrite E in Hp.
    exists n, f; split; [exact Fa|]; split; [exact E|]; split; [constructor|].
    split; [right; reflexivity | exact (payerb_ok _ _ _ Hp)].
  Qed.

  Lemma fix_restart_b γ rs B n m j :
    failb γ n = true -> parent_of γ n = Some m -> payerb B (chain_of γ n) j = true ->
    otp_fix Σ sv chain γ rs B (ARestart m) j.
  Proof.
    intros Hf Hm Hp; destruct (failb_ok γ n Hf) as (f & E & Fa).
    unfold chain_of in Hp; unfold parent_of in Hm; rewrite E in Hp, Hm.
    exists n, f; split; [exact Fa|]; split; [exact E|]; split.
    - exact (anc_up Σ γ m n m f E Hm (anc_refl Σ γ m)).
    - split; [left; reflexivity | exact (payerb_ok _ _ _ Hp)].
  Qed.

  Lemma give_b γ rs B i r n :
    nth_error rs i = Some r -> failb γ n = true -> (Nat.eqb r n || match parent_of γ n with
                                                                   | Some p => Nat.eqb p r | None => false end) = true ->
    forallb (fun j => Nat.eqb (B j) 0) (chain_of γ n) = true -> otp_give Σ sv chain γ rs B i.
  Proof.
    intros Hr Hf Ha Hb; destruct (failb_ok γ n Hf) as (f & E & Fa).
    unfold chain_of in Hb; unfold parent_of in Ha; rewrite E in Hb, Ha.
    exists r, n, f; split; [exact Hr|]; split; [exact Fa|]; split; [exact E|]; split.
    - apply orb_true_iff in Ha as [Ha|Ha].
      + apply Nat.eqb_eq in Ha as ->; constructor.
      + destruct (parent Σ f) as [p|] eqn:Ep; [|discriminate]; apply Nat.eqb_eq in Ha as ->.
        exact (anc_up Σ γ r n r f E Ep (anc_refl Σ γ r)).
    - apply Forall_forall; intros j Hj; apply forallb_forall with (x := j) in Hb; [|exact Hj].
      apply Nat.eqb_eq; exact Hb.
  Qed.
End Dec.

(** Building executions label by label. *)
Ltac islife := eexists; unfold lifecycle_labels; cbn [In]; repeat (first [left; reflexivity | right]).

(** ** 1. Retries are invisible; only giving up counts *)
Module Retries.
  Definition prog (c : nat) : @Component nat ΣT nat :=
    match c with
    | 0 => mkComponent [] [] PFail []
    | _ => mkComponent [] [] PDone []
    end.
  Local Notation State := (@State nat ΣT nat).
  Definition st (ls : list (@Label nat)) : State :=
    match run_labels Nat.eq_dec ΣT prog (@init nat ΣT nat) ls with Some g => g | None => @init nat ΣT nat end.
  Definition sv (c : nat) : nat := 0.
  Definition chain (j : nat) : list nat := [0].
  Local Notation pf := (otp_fix ΣT sv chain).
  Local Notation pg := (otp_give ΣT sv chain).
  Local Notation ERun := (ERun Nat.eq_dec ΣT prog pf pg).

  Ltac lif l0 := lazymatch goal with |- ERun (st ?ls) _ _ _ _ _ _ =>
    eapply er_life with (ℓ := l0) (γ1 := st (ls ++ [l0])); [islife | vm_compute; reflexivity | cbn [app]] end.
  Ltac usr x0 l0 := lazymatch goal with |- ERun (st ?ls) _ _ _ _ _ _ =>
    eapply er_user with (x := x0) (ℓ := l0) (γ1 := st (ls ++ [l0])); [reflexivity | vm_compute; reflexivity | cbn [app]] end.
  Ltac rst n0 j0 := lazymatch goal with |- ERun (st ?ls) _ _ _ _ _ _ =>
    eapply er_fix with (a := AReset n0) (j := j0) (γ1 := st (ls ++ [OReset n0]));
      [apply fix_reset_b; vm_compute; reflexivity | vm_compute; lia | vm_compute; reflexivity | cbn [app]] end.
  Ltac giv i0 r0 n0 := lazymatch goal with |- ERun (st ?ls) _ _ _ _ _ _ =>
    eapply er_give with (i := i0) (n := r0) (γ1 := st (ls ++ [ODispose r0]));
      [apply (give_b ΣT sv chain _ _ _ i0 r0 n0); vm_compute; reflexivity | vm_compute; reflexivity
      | vm_compute; reflexivity | cbn [app]] end.

  Definition user : list (@Input nat) := [IIns 0; IIns 1].
  Definition L1 : list (@Label nat) :=
    [OInsert 0; OInsert 1; LBegin 0; LStep 0; LUnloaded 0; LBegin 1; LStep 1;
     OReset 0; LBegin 0; LStep 0; LUnloaded 0; ODispose 0; LRemove 0].
  Definition L2 : list (@Label nat) :=
    [OInsert 0; OInsert 1; LBegin 0; LStep 0; LUnloaded 0; LBegin 1; LStep 1;
     OReset 0; LBegin 0; LStep 0; LUnloaded 0; OReset 0; LBegin 0; LStep 0; LUnloaded 0;
     ODispose 0; LRemove 0].
  Definition log1 := [EFix (AReset 0) 0; EGive 0].
  Definition log2 := [EFix (AReset 0) 0; EFix (AReset 0) 0; EGive 0].

  Lemma run1 : ERun (st []) [] user (fun _ => 1) (st L1) [0; 1] log1.
  Proof.
    usr (@IIns nat 0) (@OInsert nat 0); usr (@IIns nat 1) (@OInsert nat 1).
    lif (@LBegin nat 0); lif (@LStep nat 0); lif (@LUnloaded nat 0); lif (@LBegin nat 1); lif (@LStep nat 1).
    rst 0 0; lif (@LBegin nat 0); lif (@LStep nat 0); lif (@LUnloaded nat 0).
    giv 0 0 0; lif (@LRemove nat 0); exact (er_nil _ _ _ _ _ _ _ _).
  Qed.

  Lemma run2 : ERun (st []) [] user (fun _ => 2) (st L2) [0; 1] log2.
  Proof.
    usr (@IIns nat 0) (@OInsert nat 0); usr (@IIns nat 1) (@OInsert nat 1).
    lif (@LBegin nat 0); lif (@LStep nat 0); lif (@LUnloaded nat 0); lif (@LBegin nat 1); lif (@LStep nat 1).
    rst 0 0; lif (@LBegin nat 0); lif (@LStep nat 0); lif (@LUnloaded nat 0).
    rst 0 0; lif (@LBegin nat 0); lif (@LStep nat 0); lif (@LUnloaded nat 0).
    giv 0 0 0; lif (@LRemove nat 0); exact (er_nil _ _ _ _ _ _ _ _).
  Qed.

  Lemma HK : forall c, Bounded ΣT 0 (body ΣT (prog c)).
  Proof. intros [|c]; constructor. Qed.

  Lemma Hrank : forall c c', Above ΣT prog c c' -> 0 < 0.
  Proof.
    intros c c' [(k & Hp & _)|[Hs|Hr]].
    - destruct c; cbn in Hp; contradiction.
    - destruct c; cbn in Hs; inversion Hs.
    - destruct c; cbn in Hr; contradiction.
  Qed.

  Lemma Total : forall c k, In k (provs ΣT (prog c)) -> AllDoneProv ΣT k (body ΣT (prog c)).
  Proof. intros [|c] k []. Qed.

  Lemma nf1 : NoFailed ΣT (st L1).
  Proof.
    intros n f e H; destruct n as [|[|n]]; vm_compute in H; try discriminate.
    injection H as <-; discriminate.
  Qed.

  Lemma nf2 : NoFailed ΣT (st L2).
  Proof.
    intros n f e H; destruct n as [|[|n]]; vm_compute in H; try discriminate.
    injection H as <-; discriminate.
  Qed.

  Lemma q1 : quiet Nat.eq_dec ΣT prog (st L1).
  Proof.
    apply (quietb_ok Nat.eq_dec ΣT prog _ (erun_wf Nat.eq_dec ΣT prog pf pg _ _ _ _ _ run1)).
    vm_compute; reflexivity.
  Qed.

  Lemma q2 : quiet Nat.eq_dec ΣT prog (st L2).
  Proof.
    apply (quietb_ok Nat.eq_dec ΣT prog _ (erun_wf Nat.eq_dec ΣT prog pf pg _ _ _ _ _ run2)).
    vm_compute; reflexivity.
  Qed.

  (** Retried once and twice, given up both times: the ends agree. *)
  Theorem retries_invisible :
    nfix log1 = 1 /\ nfix log2 = 2 /\ gives log1 = [0] /\ gives log2 = [0] /\
    AgreeL ΣT (slab [0; 1] (eff user log1)) (slab [0; 1] (eff user log2)) (st L1) (st L2).
  Proof.
    split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|].
    apply (esc_same_gives Nat.eq_dec ΣT prog 0 HK (fun _ => 0) 0 Hrank (fun _ => le_n 0) Total
             (fun a => match a with end) (fun a => match a with end) (fun a => match a with end)
             (fun k a => match a with end) (fun k a => match a with end)
             pf pg pf pg user (fun _ => 1) (fun _ => 2) (st L1) (st L2) [0; 1] [0; 1] log1 log2 run1 run2).
    - intros i; cbn; tauto.
    - exact q1.
    - exact q2.
    - exact nf1.
    - exact nf2.
  Qed.
End Retries.

(** ** 2. A failing child: reset, then escalated to a restart of its parent, then given up *)
Module Child.
  Definition prog (c : nat) : @Component nat ΣT nat :=
    match c with
    | 0 => mkComponent [] [] PFail []
    | 2 => mkComponent [] [] (PSpawn 0 PDone) []
    | _ => mkComponent [] [] PDone []
    end.
  Local Notation State := (@State nat ΣT nat).
  Definition st (ls : list (@Label nat)) : State :=
    match run_labels Nat.eq_dec ΣT prog (@init nat ΣT nat) ls with Some g => g | None => @init nat ΣT nat end.
  (** Component 0 (the child) is in the charge of node 0, whose parent is
      node 1; component 2 (the parent) of node 1. *)
  Definition sv (c : nat) : nat := match c with 0 => 0 | _ => 1 end.
  Definition chain (j : nat) : list nat := match j with 0 => [0; 1] | _ => [1] end.
  Local Notation pf := (otp_fix ΣT sv chain).
  Local Notation pg := (otp_give ΣT sv chain).
  Local Notation ERun := (ERun Nat.eq_dec ΣT prog pf pg).

  Ltac lif l0 := lazymatch goal with |- ERun (st ?ls) _ _ _ _ _ _ =>
    eapply er_life with (ℓ := l0) (γ1 := st (ls ++ [l0])); [islife | vm_compute; reflexivity | cbn [app]] end.
  Ltac usr x0 l0 := lazymatch goal with |- ERun (st ?ls) _ _ _ _ _ _ =>
    eapply er_user with (x := x0) (ℓ := l0) (γ1 := st (ls ++ [l0])); [reflexivity | vm_compute; reflexivity | cbn [app]] end.
  Ltac rst n0 j0 := lazymatch goal with |- ERun (st ?ls) _ _ _ _ _ _ =>
    eapply er_fix with (a := AReset n0) (j := j0) (γ1 := st (ls ++ [OReset n0]));
      [apply fix_reset_b; vm_compute; reflexivity | vm_compute; lia | vm_compute; reflexivity | cbn [app]] end.
  Ltac rsp n0 m0 j0 := lazymatch goal with |- ERun (st ?ls) _ _ _ _ _ _ =>
    eapply er_fix with (a := ARestart m0) (j := j0) (γ1 := st (ls ++ [ORestart m0]));
      [apply (fix_restart_b ΣT sv chain _ _ _ n0 m0 j0); vm_compute; reflexivity | vm_compute; lia
      | vm_compute; reflexivity | cbn [app]] end.
  Ltac giv i0 r0 n0 := lazymatch goal with |- ERun (st ?ls) _ _ _ _ _ _ =>
    eapply er_give with (i := i0) (n := r0) (γ1 := st (ls ++ [ODispose r0]));
      [apply (give_b ΣT sv chain _ _ _ i0 r0 n0); vm_compute; reflexivity | vm_compute; reflexivity
      | vm_compute; reflexivity | cbn [app]] end.

  Definition user : list (@Input nat) := [IIns 2].
  Definition L : list (@Label nat) :=
    [OInsert 2; LBegin 0; LStep 0; LStep 0; LBegin 1; LStep 1; LUnloaded 1;
     OReset 1; LBegin 1; LStep 1; LUnloaded 1;
     ORestart 0; LRetireChild 0; LRemove 1; LUndo 0; LUnloaded 0;
     LBegin 0; LStep 0; LStep 0; LBegin 2; LStep 2; LUnloaded 2;
     ODispose 0; LLeave 0; LRetireChild 0; LRemove 2; LUndo 0; LUnloaded 0; LRemove 0].
  Definition log := [EFix (AReset 1) 0; EFix (ARestart 0) 1; EGive 0].

  Lemma run : ERun (st []) [] user (fun _ => 1) (st L) [0] log.
  Proof.
    usr (@IIns nat 2) (@OInsert nat 2).
    lif (@LBegin nat 0); lif (@LStep nat 0); lif (@LStep nat 0).
    lif (@LBegin nat 1); lif (@LStep nat 1); lif (@LUnloaded nat 1).
    rst 1 0; lif (@LBegin nat 1); lif (@LStep nat 1); lif (@LUnloaded nat 1).
    rsp 1 0 1; lif (@LRetireChild nat 0); lif (@LRemove nat 1); lif (@LUndo nat 0); lif (@LUnloaded nat 0).
    lif (@LBegin nat 0); lif (@LStep nat 0); lif (@LStep nat 0).
    lif (@LBegin nat 2); lif (@LStep nat 2); lif (@LUnloaded nat 2).
    giv 0 0 2; lif (@LLeave nat 0); lif (@LRetireChild nat 0); lif (@LRemove nat 2); lif (@LUndo nat 0);
      lif (@LUnloaded nat 0); lif (@LRemove nat 0).
    exact (er_nil _ _ _ _ _ _ _ _).
  Qed.

  Lemma HK : forall c, Bounded ΣT 1 (body ΣT (prog c)).
  Proof. intros [|[|[|c]]]; cbn; repeat constructor. Qed.

  Definition rank (c : nat) : nat := match c with 2 => 0 | _ => 1 end.

  Lemma Hrank : forall c c', Above ΣT prog c c' -> rank c < rank c'.
  Proof.
    intros c c' [(k & Hp & _)|[Hs|Hr]].
    - destruct c as [|[|[|c]]]; cbn in Hp; contradiction.
    - destruct c as [|[|[|c]]]; cbn in Hs;
        repeat match goal with H : SpawnIn _ _ _ |- _ => inversion H; clear H; subst end; cbn; lia.
    - destruct c as [|[|[|c]]]; cbn in Hr; contradiction.
  Qed.

  Lemma Total : forall c k, In k (provs ΣT (prog c)) -> AllDoneProv ΣT k (body ΣT (prog c)).
  Proof. intros [|[|[|c]]] k []. Qed.

  Lemma empty_end : forall n, fibers ΣT (st L) n = None.
  Proof. intros n; destruct n as [|[|[|n]]]; vm_compute; reflexivity. Qed.

  Lemma q : quiet Nat.eq_dec ΣT prog (st L).
  Proof. intros n ℓ Hin; exact (ReactRace.step_absent Nat.eq_dec ΣT prog (st L) n ℓ (empty_end n) Hin). Qed.

  Lemma nf : NoFailed ΣT (st L).
  Proof. intros n f e H; rewrite empty_end in H; discriminate. Qed.

  (** Nothing survives: the end agrees with installing nothing. *)
  Theorem child_escalates :
    gives log = [0] /\ scomps (eff user log) = [] /\
    quiet Nat.eq_dec ΣT prog (st L) /\ NoFailed ΣT (st L) /\
    AgreeL ΣT (slab [0] (eff user log)) (slab [] (map IIns (scomps (eff user log)))) (st L) (@init nat ΣT nat).
  Proof.
    assert (Es : scomps (eff user log) = []) by reflexivity.
    split; [reflexivity|]; split; [exact Es|]; split; [exact q|]; split; [exact nf|].
    apply (esc_static Nat.eq_dec ΣT prog 1 HK rank 1 Hrank (fun c => ltac:(destruct c as [|[|[|c]]]; cbn; lia)) Total
             (fun a => match a with end) (fun a => match a with end) (fun a => match a with end)
             (fun k a => match a with end) (fun k a => match a with end)
             pf pg user (fun _ => 1) (st L) (@init nat ΣT nat) [0] [] log run).
    - rewrite Es; constructor.
    - exact q.
    - intros n ℓ Hin; exact (ReactRace.step_absent Nat.eq_dec ΣT prog (@init nat ΣT nat) n ℓ eq_refl Hin).
    - exact nf.
    - intros n f e H; discriminate.
  Qed.
End Child.

(** ** 3. Which roots are given up depends on the schedule *)
Module Schedule.
  Inductive cop := CSet | CCheck.
  (** One cell. [Set] writes 1; [Check] fails once the cell is 1. *)
  Definition ΣC : Service :=
    {| St := nat; st_eq := eq; st_eq_equiv := @eq_equivalence nat; Op := cop; Out := unit;
       run := fun a _ s => match a with
                           | CSet => Some (1, (fun _ => s), tt)
                           | CCheck => if Nat.eqb s 1 then None else Some (s, (fun x => x), tt)
                           end |}.
  (** P provides the cell; A sets it; B checks it. *)
  Definition prog (c : nat) : @Component nat ΣC nat :=
    match c with
    | 0 => mkComponent [] [0] (PProvide 0 (0 : St ΣC) PDone) []
    | 1 => mkComponent [0] [] (POp 0 (CSet : Op ΣC) (fun _ => PDone)) []
    | _ => mkComponent [0] [] (POp 0 (CCheck : Op ΣC) (fun _ => PDone)) []
    end.
  Local Notation State := (@State nat ΣC nat).
  Definition st (ls : list (@Label nat)) : State :=
    match run_labels Nat.eq_dec ΣC prog (@init nat ΣC nat) ls with Some g => g | None => @init nat ΣC nat end.
  Definition sv (c : nat) : nat := 0.
  Definition chain (j : nat) : list nat := [0].
  Local Notation pf := (otp_fix ΣC sv chain).
  Local Notation pg := (otp_give ΣC sv chain).
  Local Notation ERun := (ERun Nat.eq_dec ΣC prog pf pg).

  Ltac lif l0 := lazymatch goal with |- ERun (st ?ls) _ _ _ _ _ _ =>
    eapply er_life with (ℓ := l0) (γ1 := st (ls ++ [l0])); [islife | vm_compute; reflexivity | cbn [app]] end.
  Ltac usr x0 l0 := lazymatch goal with |- ERun (st ?ls) _ _ _ _ _ _ =>
    eapply er_user with (x := x0) (ℓ := l0) (γ1 := st (ls ++ [l0])); [reflexivity | vm_compute; reflexivity | cbn [app]] end.
  Ltac rst n0 j0 := lazymatch goal with |- ERun (st ?ls) _ _ _ _ _ _ =>
    eapply er_fix with (a := AReset n0) (j := j0) (γ1 := st (ls ++ [OReset n0]));
      [apply fix_reset_b; vm_compute; reflexivity | vm_compute; lia | vm_compute; reflexivity | cbn [app]] end.
  Ltac giv i0 r0 n0 := lazymatch goal with |- ERun (st ?ls) _ _ _ _ _ _ =>
    eapply er_give with (i := i0) (n := r0) (γ1 := st (ls ++ [ODispose r0]));
      [apply (give_b ΣC sv chain _ _ _ i0 r0 n0); vm_compute; reflexivity | vm_compute; reflexivity
      | vm_compute; reflexivity | cbn [app]] end.

  Definition user : list (@Input nat) := [IIns 0; IIns 1; IIns 2].
  (** B checks before A sets. *)
  Definition La : list (@Label nat) :=
    [OInsert 0; OInsert 1; OInsert 2; LBegin 0; LStep 0; LStep 0;
     LBegin 2; LStep 2; LStep 2; LBegin 1; LStep 1; LStep 1].
  (** A sets first; B fails, is reset, fails again, and is given up. *)
  Definition Lb : list (@Label nat) :=
    [OInsert 0; OInsert 1; OInsert 2; LBegin 0; LStep 0; LStep 0;
     LBegin 1; LStep 1; LStep 1; LBegin 2; LStep 2; LUnloaded 2;
     OReset 2; LBegin 2; LStep 2; LUnloaded 2; ODispose 2; LRemove 2].
  Definition loga : list Ev := [].
  Definition logb := [EFix (AReset 2) 0; EGive 2].

  Lemma runa : ERun (st []) [] user (fun _ => 1) (st La) [0; 1; 2] loga.
  Proof.
    usr (@IIns nat 0) (@OInsert nat 0); usr (@IIns nat 1) (@OInsert nat 1); usr (@IIns nat 2) (@OInsert nat 2).
    lif (@LBegin nat 0); lif (@LStep nat 0); lif (@LStep nat 0).
    lif (@LBegin nat 2); lif (@LStep nat 2); lif (@LStep nat 2).
    lif (@LBegin nat 1); lif (@LStep nat 1); lif (@LStep nat 1).
    exact (er_nil _ _ _ _ _ _ _ _).
  Qed.

  Lemma runb : ERun (st []) [] user (fun _ => 1) (st Lb) [0; 1; 2] logb.
  Proof.
    usr (@IIns nat 0) (@OInsert nat 0); usr (@IIns nat 1) (@OInsert nat 1); usr (@IIns nat 2) (@OInsert nat 2).
    lif (@LBegin nat 0); lif (@LStep nat 0); lif (@LStep nat 0).
    lif (@LBegin nat 1); lif (@LStep nat 1); lif (@LStep nat 1).
    lif (@LBegin nat 2); lif (@LStep nat 2); lif (@LUnloaded nat 2).
    rst 2 0; lif (@LBegin nat 2); lif (@LStep nat 2); lif (@LUnloaded nat 2).
    giv 2 2 2; lif (@LRemove nat 2).
    exact (er_nil _ _ _ _ _ _ _ _).
  Qed.

  Lemma qa : quiet Nat.eq_dec ΣC prog (st La).
  Proof.
    apply (quietb_ok Nat.eq_dec ΣC prog _ (erun_wf Nat.eq_dec ΣC prog pf pg _ _ _ _ _ runa)).
    vm_compute; reflexivity.
  Qed.

  Lemma qb : quiet Nat.eq_dec ΣC prog (st Lb).
  Proof.
    apply (quietb_ok Nat.eq_dec ΣC prog _ (erun_wf Nat.eq_dec ΣC prog pf pg _ _ _ _ _ runb)).
    vm_compute; reflexivity.
  Qed.

  Lemma nfa : NoFailed ΣC (st La).
  Proof.
    intros n f e H; destruct n as [|[|[|n]]]; vm_compute in H; try discriminate; injection H as <-; discriminate.
  Qed.

  Lemma nfb : NoFailed ΣC (st Lb).
  Proof.
    intros n f e H; destruct n as [|[|[|n]]]; vm_compute in H; try discriminate; injection H as <-; discriminate.
  Qed.

  (** Same user inputs, same policy, same budget: one schedule gives up
      nothing and B stays Active, the other gives B up. *)
  Theorem gives_depend_on_schedule :
    ERun (st []) [] user (fun _ => 1) (st La) [0; 1; 2] loga /\
    ERun (st []) [] user (fun _ => 1) (st Lb) [0; 1; 2] logb /\
    quiet Nat.eq_dec ΣC prog (st La) /\ quiet Nat.eq_dec ΣC prog (st Lb) /\
    NoFailed ΣC (st La) /\ NoFailed ΣC (st Lb) /\
    gives loga = [] /\ gives logb = [2] /\
    scomps (eff user loga) = [0; 1; 2] /\ scomps (eff user logb) = [0; 1] /\
    (exists f, fibers ΣC (st La) 2 = Some f /\ comp ΣC f = 2 /\ is_active ΣC (life ΣC f) = true) /\
    (forall n f, fibers ΣC (st Lb) n = Some f -> comp ΣC f <> 2).
  Proof.
    split; [exact runa|]; split; [exact runb|]; split; [exact qa|]; split; [exact qb|].
    split; [exact nfa|]; split; [exact nfb|].
    split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|].
    split.
    - eexists; split; [vm_compute; reflexivity|]; split; vm_compute; reflexivity.
    - intros n f H; destruct n as [|[|[|n]]]; vm_compute in H; try discriminate; injection H as <-; discriminate.
  Qed.

  (** The table does not satisfy the confluence tier's [HCom]: [Set] then
      [Check] fails, [Check] then [Set] does not. *)
  Lemma schedule_not_HCom :
    ~ (forall (k : nat) (a b : Op ΣC) (ta tb : nat),
         CoPair ΣC prog k a b -> ta <> tb -> Commute (Σ := ΣC) a ta b tb).
  Proof.
    intros H.
    assert (Cp : CoPair ΣC prog 0 CSet CCheck).
    { exists 1, 2; split; [apply at_here|]; split; [apply at_here|]. intros k []. }
    specialize (H 0 _ _ 0 1 Cp ltac:(discriminate) 0). cbn in H. exact H.
  Qed.

  (** The prefix of [Lb] up to B's first failure. *)
  Definition Lfail : list (@Label nat) :=
    [OInsert 0; OInsert 1; OInsert 2; LBegin 0; LStep 0; LStep 0;
     LBegin 1; LStep 1; LStep 1; LBegin 2; LStep 2; LUnloaded 2].

  Lemma schedule_reachable_failure :
    exists γ, Reachable Nat.eq_dec ΣC prog γ /\ ~ NoFailed ΣC γ.
  Proof.
    exists (st Lfail); split.
    - exists Lfail; unfold st.
      destruct (run_labels Nat.eq_dec ΣC prog (@init nat ΣC nat) Lfail) eqn:E;
        [reflexivity | vm_compute in E; discriminate].
    - intros NF.
      assert (H2 : exists f e, fibers ΣC (st Lfail) 2 = Some f /\ life ΣC f = Inactive ΣC (Some e)).
      { destruct (fibers ΣC (st Lfail) 2) as [f|] eqn:E; [|vm_compute in E; discriminate].
        exists f. pose proof E as E'. vm_compute in E'. injection E' as <-. eexists; split; [reflexivity|].
        vm_compute; reflexivity. }
      destruct H2 as (f & e & E & El); exact (NF 2 f e E El).
  Qed.

  (** The global premise of [otp_no_fail] is false for this table, though
      [runa] meets no failure; [otp_acts_only_on_failure] is the local form. *)
  Lemma otp_no_fail_premise_false :
    ~ (forall γ0, Reachable Nat.eq_dec ΣC prog γ0 -> NoFailed ΣC γ0).
  Proof.
    intros H; destruct schedule_reachable_failure as (γ & R & NF); exact (NF (H γ R)).
  Qed.
End Schedule.

(** ** 4. Under the confluence tier too: a spawn-conflict race

    A service with no operations, so every confluence premise of
    [esc_agree] holds ([HK], [Hrank], [Total], [Hwb], [HCom] below; [HUI],
    [HTI], [HRI] likewise, [Op ΣT] being empty). Roots P (0) and Q (1)
    each spawn a child providing key 0 (components 2 and 3). Whichever
    child is spawned first stays; the other root fails with [EConflict] on
    every retry and is given up once the budget is spent. Same user
    inputs, same OTP policy, same budget. *)
Module Race.
  Definition prog (c : nat) : @Component nat ΣT nat :=
    match c with
    | 0 => mkComponent [] [] (PSpawn 2 PDone) []
    | 1 => mkComponent [] [] (PSpawn 3 PDone) []
    | _ => mkComponent [] [0] (PProvide 0 (tt : St ΣT) PDone) []
    end.
  Local Notation State := (@State nat ΣT nat).
  Definition st (ls : list (@Label nat)) : State :=
    match run_labels Nat.eq_dec ΣT prog (@init nat ΣT nat) ls with Some g => g | None => @init nat ΣT nat end.
  Definition sv (c : nat) : nat := 0.
  Definition chain (j : nat) : list nat := [0].
  Local Notation pf := (otp_fix ΣT sv chain).
  Local Notation pg := (otp_give ΣT sv chain).
  Local Notation ERun := (ERun Nat.eq_dec ΣT prog pf pg).

  Ltac lif l0 := lazymatch goal with |- ERun (st ?ls) _ _ _ _ _ _ =>
    eapply er_life with (ℓ := l0) (γ1 := st (ls ++ [l0])); [islife | vm_compute; reflexivity | cbn [app]] end.
  Ltac usr x0 l0 := lazymatch goal with |- ERun (st ?ls) _ _ _ _ _ _ =>
    eapply er_user with (x := x0) (ℓ := l0) (γ1 := st (ls ++ [l0])); [reflexivity | vm_compute; reflexivity | cbn [app]] end.
  Ltac rst n0 j0 := lazymatch goal with |- ERun (st ?ls) _ _ _ _ _ _ =>
    eapply er_fix with (a := AReset n0) (j := j0) (γ1 := st (ls ++ [OReset n0]));
      [apply fix_reset_b; vm_compute; reflexivity | vm_compute; lia | vm_compute; reflexivity | cbn [app]] end.
  Ltac giv i0 r0 n0 := lazymatch goal with |- ERun (st ?ls) _ _ _ _ _ _ =>
    eapply er_give with (i := i0) (n := r0) (γ1 := st (ls ++ [ODispose r0]));
      [apply (give_b ΣT sv chain _ _ _ i0 r0 n0); vm_compute; reflexivity | vm_compute; reflexivity
      | vm_compute; reflexivity | cbn [app]] end.

  Definition user : list (@Input nat) := [IIns 0; IIns 1].
  (** P spawns first; Q fails twice and is given up. *)
  Definition La : list (@Label nat) :=
    [OInsert 0; OInsert 1; LBegin 0; LStep 0; LStep 0; LBegin 2; LStep 2; LStep 2;
     LBegin 1; LStep 1; LUnloaded 1; OReset 1; LBegin 1; LStep 1; LUnloaded 1; ODispose 1; LRemove 1].
  (** Q spawns first; P fails twice and is given up. *)
  Definition Lb : list (@Label nat) :=
    [OInsert 0; OInsert 1; LBegin 1; LStep 1; LStep 1; LBegin 2; LStep 2; LStep 2;
     LBegin 0; LStep 0; LUnloaded 0; OReset 0; LBegin 0; LStep 0; LUnloaded 0; ODispose 0; LRemove 0].
  Definition loga := [EFix (AReset 1) 0; EGive 1].
  Definition logb := [EFix (AReset 0) 0; EGive 0].

  Lemma runa : ERun (st []) [] user (fun _ => 1) (st La) [0; 1] loga.
  Proof.
    usr (@IIns nat 0) (@OInsert nat 0); usr (@IIns nat 1) (@OInsert nat 1).
    lif (@LBegin nat 0); lif (@LStep nat 0); lif (@LStep nat 0).
    lif (@LBegin nat 2); lif (@LStep nat 2); lif (@LStep nat 2).
    lif (@LBegin nat 1); lif (@LStep nat 1); lif (@LUnloaded nat 1).
    rst 1 0; lif (@LBegin nat 1); lif (@LStep nat 1); lif (@LUnloaded nat 1).
    giv 1 1 1; lif (@LRemove nat 1); exact (er_nil _ _ _ _ _ _ _ _).
  Qed.

  Lemma runb : ERun (st []) [] user (fun _ => 1) (st Lb) [0; 1] logb.
  Proof.
    usr (@IIns nat 0) (@OInsert nat 0); usr (@IIns nat 1) (@OInsert nat 1).
    lif (@LBegin nat 1); lif (@LStep nat 1); lif (@LStep nat 1).
    lif (@LBegin nat 2); lif (@LStep nat 2); lif (@LStep nat 2).
    lif (@LBegin nat 0); lif (@LStep nat 0); lif (@LUnloaded nat 0).
    rst 0 0; lif (@LBegin nat 0); lif (@LStep nat 0); lif (@LUnloaded nat 0).
    giv 0 0 0; lif (@LRemove nat 0); exact (er_nil _ _ _ _ _ _ _ _).
  Qed.

  Lemma qa : quiet Nat.eq_dec ΣT prog (st La).
  Proof. apply (quietb_ok Nat.eq_dec ΣT prog _ (erun_wf Nat.eq_dec ΣT prog pf pg _ _ _ _ _ runa)); vm_compute; reflexivity. Qed.
  Lemma qb : quiet Nat.eq_dec ΣT prog (st Lb).
  Proof. apply (quietb_ok Nat.eq_dec ΣT prog _ (erun_wf Nat.eq_dec ΣT prog pf pg _ _ _ _ _ runb)); vm_compute; reflexivity. Qed.
  Lemma nfa : NoFailed ΣT (st La).
  Proof. intros n f e H; destruct n as [|[|[|n]]]; vm_compute in H; try discriminate; injection H as <-; discriminate. Qed.
  Lemma nfb : NoFailed ΣT (st Lb).
  Proof. intros n f e H; destruct n as [|[|[|n]]]; vm_compute in H; try discriminate; injection H as <-; discriminate. Qed.

  (** The confluence-tier premises of [esc_agree] hold for this table. *)
  Lemma HK : forall c, Bounded ΣT 1 (body ΣT (prog c)).
  Proof. intros [|[|c]]; cbn; repeat constructor. Qed.
  Definition rank (c : nat) : nat := match c with 0 | 1 => 0 | _ => 1 end.
  Lemma Hrank : forall c c', Above ΣT prog c c' -> rank c < rank c'.
  Proof.
    intros c c' [(k & _ & Hd)|[Hs|Hr]].
    - destruct c' as [|[|c']]; cbn in Hd; contradiction.
    - destruct c as [|[|c]]; cbn in Hs;
        repeat match goal with H : SpawnIn _ _ _ |- _ => inversion H; clear H; subst end; cbn; lia.
    - destruct c as [|[|c]]; cbn in Hr; contradiction.
  Qed.
  Lemma Total : forall c k, In k (provs ΣT (prog c)) -> AllDoneProv ΣT k (body ΣT (prog c)).
  Proof. intros [|[|c]] k Hk; cbn in Hk; try contradiction. destruct Hk as [<-|[]]; repeat constructor. Qed.
  Lemma Hwb : forall (a : Op ΣT) t, WellBehaved (Σ := ΣT) a t.
  Proof. intros a; destruct a. Qed.
  Lemma HCom : forall (k : nat) (a b : Op ΣT) (ta tb : nat), CoPair ΣT prog k a b -> ta <> tb -> Commute (Σ := ΣT) a ta b tb.
  Proof. intros k a; destruct a. Qed.

  (** Same user inputs, same policy, same budget, every confluence premise:
      one schedule gives up Q, the other gives up P. *)
  Theorem gives_depend_on_schedule_conf :
    ERun (st []) [] user (fun _ => 1) (st La) [0; 1] loga /\
    ERun (st []) [] user (fun _ => 1) (st Lb) [0; 1] logb /\
    gives loga = [1] /\ gives logb = [0] /\
    scomps (eff user loga) = [0] /\ scomps (eff user logb) = [1] /\
    quiet Nat.eq_dec ΣT prog (st La) /\ quiet Nat.eq_dec ΣT prog (st Lb) /\
    NoFailed ΣT (st La) /\ NoFailed ΣT (st Lb) /\
    (exists f, fibers ΣT (st La) 2 = Some f /\ comp ΣT f = 2 /\ is_active ΣT (life ΣT f) = true) /\
    (exists f, fibers ΣT (st Lb) 2 = Some f /\ comp ΣT f = 3 /\ is_active ΣT (life ΣT f) = true).
  Proof.
    split; [exact runa|]; split; [exact runb|].
    do 4 (split; [reflexivity|]).
    split; [exact qa|]; split; [exact qb|]; split; [exact nfa|]; split; [exact nfb|].
    split; eexists; (split; [vm_compute; reflexivity|]); split; vm_compute; reflexivity.
  Qed.
End Race.
