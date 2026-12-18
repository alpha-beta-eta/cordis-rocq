(* BS / B: under the full confluence tier (a service with no operations, so Hwb, HUI, HTI,
   HRI, HCom hold vacuously; Bounded, rank, Total hold), the set of given-up roots still
   depends on the schedule. The failure is a spawn conflict, decided first come first served:
   roots P (0) and Q (1) each spawn a child providing key 0 (components 2 and 3). Whichever
   child is spawned first stays; the other root fails with EConflict on every retry and is
   given up once the budget is spent. Same user inputs, same OTP policy, same budget. *)
From Stdlib Require Import List PeanoNat Bool Lia RelationClasses.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode StateConf SpawnConf Dynamic Compose
  Summary ReactRace ReachTwice.
From Cordis Require Import Ext.Orchestrator Ext.Supervisor Ext.Escalate Ext.EscalateEx.
Import ListNotations.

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
  (* P spawns first; Q fails twice and is given up. *)
  Definition La : list (@Label nat) :=
    [OInsert 0; OInsert 1; LBegin 0; LStep 0; LStep 0; LBegin 2; LStep 2; LStep 2;
     LBegin 1; LStep 1; LUnloaded 1; OReset 1; LBegin 1; LStep 1; LUnloaded 1; ODispose 1; LRemove 1].
  (* Q spawns first; P fails twice and is given up. *)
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

  (* The confluence-tier premises of esc_agree hold for this table. *)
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

  Theorem gives_depend_on_schedule_conf :
    gives loga = [1] /\ gives logb = [0] /\
    scomps (eff user loga) = [0] /\ scomps (eff user logb) = [1] /\
    quiet Nat.eq_dec ΣT prog (st La) /\ quiet Nat.eq_dec ΣT prog (st Lb) /\
    NoFailed ΣT (st La) /\ NoFailed ΣT (st Lb) /\
    (exists f, fibers ΣT (st La) 2 = Some f /\ comp ΣT f = 2 /\ is_active ΣT (life ΣT f) = true) /\
    (exists f, fibers ΣT (st Lb) 2 = Some f /\ comp ΣT f = 3 /\ is_active ΣT (life ΣT f) = true).
  Proof.
    do 4 (split; [reflexivity|]).
    split; [exact qa|]; split; [exact qb|]; split; [exact nfa|]; split; [exact nfb|].
    split; eexists; (split; [vm_compute; reflexivity|]); split; vm_compute; reflexivity.
  Qed.
End Race.
Print Assumptions Race.gives_depend_on_schedule_conf.
Print Assumptions Race.Hrank.
