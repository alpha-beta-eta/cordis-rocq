(** * [reach_L4_rank] needs [Hns] (docs/properties/LOCALITY.md, section 3.2)

    [ReachRank.reach_L4_rank] asks that no component body spawn ([Hns]).
    [ReachSpawn.twice_rank] breaks it from a start whose undo lists hold
    spawn items. Here the start holds none: [ReachSpawn]'s first instance,
    from [g1] (one input after a settled state, no undo item anywhere), is
    a rank-ordered run ([RankRun]: no fiber of lower rank can take
    [L-Leave] at any [L-Begin]) in which [D] begins twice
    ([rank_spawn_twice]). So [Hns] cannot be dropped, even where no
    reaction has left a spawn item. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Progress Termination.
From Cordis Require Reach ReachOnce ReachRank Counterexamples.ReachSpawn Confluence.
Import ListNotations.

Local Notation ΣT := ReachSpawn.ΣT.
Local Notation progS := ReachSpawn.progS.
Local Notation rankS := ReachSpawn.rankS.
Local Notation ST := (@State nat ΣT nat).
Local Notation stepS := (Calculus.step Nat.eq_dec ΣT progS).
Local Notation runS := (Calculus.run_labels Nat.eq_dec ΣT progS).

(** Checking [RankOK] and [RankRun] on a concrete run. *)
Definition rankokb (γ : ST) (n : nat) : bool :=
  match fibers ΣT γ n with
  | Some f =>
      forallb (fun m => match fibers ΣT γ m with
                        | Some fm =>
                            if rankS (comp ΣT fm) <? rankS (comp ΣT f)
                            then match stepS γ (LLeave m) with Some _ => false | None => true end
                            else true
                        | None => true
                        end) (names ΣT γ)
  | None => true
  end.

Fixpoint rankrunb (γ : ST) (ls : list (@Label nat)) : bool :=
  match ls with
  | [] => true
  | ℓ :: ls' =>
      match stepS γ ℓ with
      | Some γ1 => match ℓ with LBegin n => rankokb γ n | _ => true end && rankrunb γ1 ls'
      | None => false
      end
  end.

Lemma rankokb_ok (γ : ST) n :
  WF Nat.eq_dec ΣT progS γ -> rankokb γ n = true -> ReachRank.RankOK Nat.eq_dec ΣT progS rankS γ n.
Proof.
  intros W H f Hf m fm Hm Hr; unfold rankokb in H; rewrite Hf in H.
  pose proof (proj1 (forallb_forall _ _) H m (in_names Nat.eq_dec ΣT progS γ m fm W Hm)) as Hm'.
  cbn beta in Hm'; rewrite Hm in Hm'; apply Nat.ltb_lt in Hr; rewrite Hr in Hm'.
  destruct (stepS γ (LLeave m)); [discriminate | reflexivity].
Qed.

Lemma rankrunb_ok ls : forall (γ : ST), WF Nat.eq_dec ΣT progS γ -> rankrunb γ ls = true ->
  ReachRank.RankRun Nat.eq_dec ΣT progS rankS γ ls.
Proof.
  induction ls as [|ℓ ls IH]; intros γ W H; [constructor|]; cbn in H.
  destruct (stepS γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
  apply andb_true_iff in H as [H1 H2].
  apply (ReachRank.rr_cons _ _ _ _ γ ℓ γ1 ls Hs).
  - intros n ->; exact (rankokb_ok γ n W H1).
  - exact (IH γ1 (preservation Nat.eq_dec ΣT progS _ _ _ W Hs) H2).
Qed.

Lemma tinv_g1 : TInv Nat.eq_dec ΣT progS 2 ReachSpawn.g1.
Proof.
  apply (tinv_step Nat.eq_dec ΣT progS 2 ReachSpawn.hypS_HK ReachSpawn.g0 ReachSpawn.g1 (OInsert 0)
           ReachSpawn.tinv_g0).
  apply ReachSpawn.step_get; vm_compute; discriminate.
Qed.

(** Every hypothesis of [reach_L4_rank] but [Hns]: load bound, rank,
    [TInv], [NoSpawnInv], a lifecycle run that is rank-ordered; and
    fiber 1 ([D]) begins twice. *)
Theorem rank_spawn_twice :
  (forall c, Bounded ΣT 2 (body ΣT (progS c))) /\
  (forall c c', Above ΣT progS c c' -> rankS c < rankS c') /\
  SpawnIn ΣT 3 (body ΣT (progS 2)) /\
  TInv Nat.eq_dec ΣT progS 2 ReachSpawn.g1 /\ Confluence.NoSpawnInv ΣT ReachSpawn.g1 /\
  ReachOnce.Lifecycle ReachSpawn.run1 /\
  ReachRank.RankRun Nat.eq_dec ΣT progS rankS ReachSpawn.g1 ReachSpawn.run1 /\
  runS ReachSpawn.g1 ReachSpawn.run1 <> None /\ ReachOnce.begins 1 ReachSpawn.run1 = 2.
Proof.
  split; [exact ReachSpawn.hypS_HK|]; split; [exact ReachSpawn.hypS_rank|].
  split; [cbn; repeat constructor|].
  split; [exact tinv_g1|].
  split.
  { intros n f m Hf Hin.
    pose proof (wf_names _ _ _ _ (t_wf _ _ _ _ _ tinv_g1) n f Hf) as Hlt.
    assert (E : next ΣT ReachSpawn.g1 = 3) by (vm_compute; reflexivity); rewrite E in Hlt.
    do 3 (destruct n as [|n]; [vm_compute in Hf; injection Hf as <-; cbn in Hin; exact Hin|]); lia. }
  split; [apply ReachSpawn.lifecycle_of; vm_compute; reflexivity|].
  split; [apply rankrunb_ok; [exact (t_wf _ _ _ _ _ tinv_g1) | vm_compute; reflexivity]|].
  split; [vm_compute; discriminate|].
  vm_compute; reflexivity.
Qed.
