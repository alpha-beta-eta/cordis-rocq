(** * F on a set closed under providers, where the global F says nothing

    The table of review I1 (docs/review/review2/checks/iso/F1.v, deleted;
    see commit 4b81248): component 0
    declares key 0 and never provides it; component 1 fails; component 2
    has no dependency and provides nothing; component 3 provides the key
    it declares, so no rank exists for the whole table, and is never
    inserted. At the settled state [gF] fiber 1 has failed and
    [CInv0] fails (component 0), so [FailAbsent.fail_absent] cannot be
    used, and its rank premise cannot be met at all. With [U] = {2}
    every premise of [FailLoc] holds: fiber 2 of [gF] agrees on activity
    with fiber 1 of a run that never inserted the failing component. *)

From Stdlib Require Import List PeanoNat Lia.
From Cordis Require Import Prelude Service Calculus Preservation Progress Termination Confluence.
From Cordis Require Import FailAbsent ClosureLoc FailLoc Counterexamples.ReachTwice.
Import ListNotations.

Definition progF (c : nat) : @Component nat ΣT nat :=
  match c with
  | 0 => mkComponent [] [0] PDone []
  | 1 => mkComponent [] [] PFail []
  | 2 => mkComponent [] [] PDone []
  | 3 => mkComponent [5] [5] PDone []
  | _ => mkComponent [] [] PDone []
  end.

Notation runF := (Calculus.run_labels Nat.eq_dec ΣT progF).
Definition getF (o : option (@State nat ΣT nat)) := match o with Some g => g | None => @init nat ΣT nat end.

(** With the failing component. *)
Definition LF : list (@Label nat) :=
  [OInsert 0; OInsert 1; OInsert 2; LBegin 0; LStep 0; LBegin 1; LStep 1; LUnloaded 1; LBegin 2; LStep 2].
Definition gF := getF (runF (@init nat ΣT nat) LF).
Lemma runF_ok : runF (@init nat ΣT nat) LF = Some gF.
Proof. vm_compute. reflexivity. Qed.

(** Without it. *)
Definition LG : list (@Label nat) := [OInsert 0; OInsert 2; LBegin 0; LStep 0; LBegin 1; LStep 1].
Definition gG := getF (runF (@init nat ΣT nat) LG).
Lemma runG_ok : runF (@init nat ΣT nat) LG = Some gG.
Proof. vm_compute. reflexivity. Qed.

Definition U (c : nat) : Prop := c = 2.

Lemma U_closed c c' k : U c -> In k (deps ΣT (progF c)) -> In k (provs ΣT (progF c')) -> U c'.
Proof. intros -> []. Qed.

Lemma U_rank c c' k : U c -> In k (deps ΣT (progF c)) -> In k (provs ΣT (progF c')) -> 0 < 0.
Proof. intros -> []. Qed.

Lemma U_total c k : U c -> In k (provs ΣT (progF c)) -> AllDoneProv ΣT k (body ΣT (progF c)).
Proof. intros -> []. Qed.

Lemma wf_of ls γ : runF (@init nat ΣT nat) ls = Some γ -> WF Nat.eq_dec ΣT progF γ.
Proof. intros H; exact (ClosureLoc.wf_run Nat.eq_dec ΣT progF _ _ ls (wf_init Nat.eq_dec ΣT progF) H). Qed.

Lemma ok_F : FailOK Nat.eq_dec ΣT progF U gF.
Proof.
  apply (failok_run Nat.eq_dec ΣT progF U LF gF U_total runF_ok).
  intros n f Hn _.
  exact (settledb_ok Nat.eq_dec ΣT progF gF (wf_of _ _ runF_ok) ltac:(vm_compute; reflexivity) n f Hn).
Qed.

Lemma ok_G : FailOK Nat.eq_dec ΣT progF U gG.
Proof.
  apply (failok_run Nat.eq_dec ΣT progF U LG gG U_total runG_ok).
  intros n f Hn _.
  exact (settledb_ok Nat.eq_dec ΣT progF gG (wf_of _ _ runG_ok) ltac:(vm_compute; reflexivity) n f Hn).
Qed.

Lemma live_same c : FailAbsent.Live ΣT gF c <-> FailAbsent.Live ΣT gG c.
Proof.
  rewrite <- (live_comps_spec Nat.eq_dec ΣT progF gF c (wf_of _ _ runF_ok)),
          <- (live_comps_spec Nat.eq_dec ΣT progF gG c (wf_of _ _ runG_ok)).
  assert (E : live_comps ΣT gF = live_comps ΣT gG) by (vm_compute; reflexivity).
  rewrite E; reflexivity.
Qed.

(** The global premise fails at [gF], and no rank exists for the table. *)
Lemma gF_not_cinv0 : ~ CInv0 Nat.eq_dec ΣT progF gF.
Proof.
  intros [_ PI].
  assert (H0 : exists f, fibers ΣT gF 0 = Some f) by (vm_compute; eexists; reflexivity).
  destruct H0 as [f Hf].
  pose proof (PI 0 f Hf) as P. revert P Hf. vm_compute.
  intros P Hf. injection Hf as <-. destruct (P 0 (or_introl eq_refl)) as [p Hp]; destruct Hp.
Qed.

Lemma no_rank : ~ exists rank : nat -> nat, forall c c', Above ΣT progF c c' -> rank c < rank c'.
Proof.
  intros [rank H]. specialize (H 3 3).
  assert (A : Above ΣT progF 3 3) by (left; exists 5; cbn; auto).
  specialize (H A); lia.
Qed.

(** Fiber 1 of [gF] failed; fiber 2 of [gF] and fiber 1 of [gG] (both of
    component 2) agree on activity, by F on [U]. *)
Lemma fiber1_failed : exists f, fibers ΣT gF 1 = Some f /\ failedb ΣT f = true.
Proof. vm_compute. eexists; split; reflexivity. Qed.

Theorem innocent_agrees : exists f f',
  fibers ΣT gF 2 = Some f /\ fibers ΣT gG 1 = Some f' /\
  is_active ΣT (life ΣT f) = is_active ΣT (life ΣT f') /\ is_active ΣT (life ΣT f) = true.
Proof.
  assert (H2 : exists f, fibers ΣT gF 2 = Some f) by (vm_compute; eexists; reflexivity).
  assert (H1 : exists f, fibers ΣT gG 1 = Some f) by (vm_compute; eexists; reflexivity).
  destruct H2 as [f Hf]; destruct H1 as [f' Hf'].
  exists f, f'; split; [exact Hf|]; split; [exact Hf'|]; split.
  - apply (fail_absent_loc Nat.eq_dec ΣT progF U U_closed (fun _ => 0) U_rank
             gF gG 2 f 1 f' ok_F ok_G live_same Hf); [| exact Hf' | ..];
      revert Hf Hf'; vm_compute; intros Hf Hf'; injection Hf as <-; injection Hf' as <-; reflexivity.
  - revert Hf; vm_compute; intros Hf; injection Hf as <-; reflexivity.
Qed.
