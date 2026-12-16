From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Progress Termination.
From Cordis Require Reach ReachOnce ReachTwice ReachSpawn ReachSafe ReactRace.
Import ListNotations.

(* Non-vacuity of ReachSafe: a run in which a body spawns, with no load
   failure, after one input at a settled state. Components of
   ReachSpawn.progR: X (0) provides kx and spawns P (1); P provides kk. *)
Local Notation ΣT := ReachSpawn.ΣT.
Local Notation prog := ReachSpawn.progR.
Local Notation ST := (@State nat ΣT nat).
Local Notation stepR := (Calculus.step Nat.eq_dec ΣT prog).
Local Notation runR := (Calculus.run_labels Nat.eq_dec ΣT prog).

Definition noerrb (γ : ST) : bool :=
  forallb (fun n => match fibers ΣT γ n with
                    | Some f => match life ΣT f with Unloading _ _ _ (Some _) => false | _ => true end
                    | None => true end) (names ΣT γ).

Fixpoint nfb (γ : ST) (ls : list (@Label nat)) : bool :=
  match ls with
  | [] => true
  | ℓ :: ls' => match stepR γ ℓ with Some γ' => noerrb γ' && nfb γ' ls' | None => true end
  end.

Lemma nfb_ok ls : forall γ, WF Nat.eq_dec ΣT prog γ -> nfb γ ls = true ->
  ReachSafe.NoFailRun Nat.eq_dec ΣT prog γ ls.
Proof.
  induction ls as [|ℓ ls IH]; intros γ W H; cbn in H |- *; [exact I|].
  destruct (stepR γ ℓ) as [γ'|] eqn:Hs.
  - apply andb_true_iff in H as [H1 H2].
    pose proof (preservation Nat.eq_dec ΣT prog _ _ _ W Hs) as W'.
    split; [|exact (IH γ' W' H2)].
    intros γ'' x fx P acc w fx' acc' w' e Hs' _ _ Hx' Hl'.
    rewrite Hs in Hs'; injection Hs' as <-.
    pose proof (proj1 (forallb_forall _ _) H1 x (in_names Nat.eq_dec ΣT prog γ' x fx' W' Hx')) as Q.
    cbn beta in Q; rewrite Hx', Hl' in Q; discriminate.
  - split; [|exact I].
    intros γ'' x fx P acc w fx' acc' w' e Hs'; congruence.
Qed.

Definition γ0 : ST := @init nat ΣT nat.
Definition γ1 : ST := ReachSpawn.get (stepR γ0 (OInsert 0)).
Definition run : list (@Label nat) := [LBegin 0; LStep 0; LStep 0; LStep 0; LBegin 2; LStep 2; LStep 2].
Definition γe : ST := ReachSpawn.get (runR γ1 run).

Lemma settled_init : settled ΣT prog γ0.
Proof. intros n f H; discriminate H. Qed.

Lemma step1 : stepR γ0 (OInsert 0) = Some γ1.
Proof. unfold γ1; destruct (stepR γ0 (OInsert 0)) eqn:E; [reflexivity|vm_compute in E; discriminate]. Qed.

Lemma run_ok : runR γ1 run = Some γe.
Proof. unfold γe; destruct (runR γ1 run) eqn:E; [reflexivity|vm_compute in E; discriminate]. Qed.

(* The run spawned: fiber 2 is a P whose parent is X (fiber 0), and it is Active. *)
Lemma spawned : exists f acc w, fibers ΣT γe 2 = Some f /\ parent ΣT f = Some 0 /\ comp ΣT f = 1 /\
  life ΣT f = Active ΣT acc w.
Proof. eexists; eexists; eexists; split; [vm_compute; reflexivity|]; vm_compute; auto. Qed.

Lemma nofail : ReachSafe.NoFailRun Nat.eq_dec ΣT prog γ1 run.
Proof.
  apply nfb_ok; [|vm_compute; reflexivity].
  exact (preservation Nat.eq_dec ΣT prog _ _ _ (wf_init _ _ _) step1).
Qed.

Lemma lc : ReachOnce.Lifecycle run.
Proof. apply ReachSpawn.lifecycle_of; vm_compute; reflexivity. Qed.

(* All premises of reach_L4_safe hold on a spawning run; the theorem applies. *)
Lemma applies n : ReachOnce.begins n run <= 1.
Proof.
  exact (ReachSafe.reach_L4_nofail Nat.eq_dec ΣT prog 2 ReachSpawn.hypR_HK ReachSpawn.rankR ReachSpawn.hypR_rank
           γ0 (OInsert 0) 0 γ1 run γe n (tinv_init _ _ _ _) settled_init
           (or_introl (ex_intro _ 0 (conj eq_refl eq_refl))) step1 lc nofail run_ok).
Qed.
Print Assumptions applies.
