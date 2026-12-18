(** * A reason, and recovery once it is gone ([Explain.v])

    Three plugins on the registry bus. A declares key 0 and provides key
    1; B declares key 1; P provides key 0. The user inserts A and B. At
    the settled state that follows, neither is Active, and the reason B
    gets is the chain "B waits for key 1, which A would provide; A waits
    for key 0, which nobody provides" ([why_b]). The user then inserts P
    and touches neither A nor B. At the next settled state B is Active,
    under the name its insertion drew, with the component it was inserted
    with ([b_recovers]).

    The two theorems are then applied to this run, their premises
    discharged: [no_silent_failure_root] gives B a reason at the first
    settled state ([b_explained]); [recover_visible] and [recover_auto]
    give B Active at the second ([b_recovers_vis], [b_recovers_auto]),
    the latter with its [CInv0] obtained from a bound and complete
    provision ([cinv0_reachable]). *)

From Stdlib Require Import List PeanoNat Lia.
From Cordis Require Import Prelude Service Calculus Preservation Progress ReactRace ReachTwice
  Termination Confluence Summary Structured FailAbsent Dynamic Explain.
From Cordis Require Import Services.EventBus.
Import ListNotations.

Inductive Comp := CA | CB | CP.
Local Notation Bus := (RegBus nat Nat.eq_dec).
Local Notation State := (@State nat Bus Comp).

Definition e0 : St Bus := [].

Definition prog (c : Comp) : @Component nat Bus Comp :=
  match c with
  | CA => {| deps := [0]; provs := [1]; body := PProvide 1 e0 PDone; reacts := [] |}
  | CB => {| deps := [1]; provs := []; body := PDone; reacts := [] |}
  | CP => {| deps := []; provs := [0]; body := PProvide 0 e0 PDone; reacts := [] |}
  end.

Local Notation run := (run_labels Nat.eq_dec Bus prog).

(** Insert A (name 0) and B (name 1). *)
Definition first : list (@Label Comp) := [OInsert CA; OInsert CB].
(** Insert P (name 2); P, A and B load in turn. *)
Definition then_p : list (@Label Comp) :=
  [OInsert CP; LBegin 2; LStep 2; LStep 2; LBegin 0; LStep 0; LStep 0; LBegin 1; LStep 1].

Theorem why_b :
  exists γ1, run (init Bus) first = Some γ1 /\
    WF Nat.eq_dec Bus prog γ1 /\ settled Bus prog γ1 /\
    Explains Bus prog γ1 1 (RVia 1 1 0 (RNoProvider 0 0)).
Proof.
  destruct (run (init Bus) first) as [γ1|] eqn:E; [|vm_compute in E; discriminate].
  assert (W : WF Nat.eq_dec Bus prog γ1)
    by exact (ReactRace.run_wf Nat.eq_dec Bus prog _ _ first (wf_init Nat.eq_dec Bus prog) E).
  exists γ1; split; [reflexivity|split; [exact W|split]].
  - apply (settledb_ok Nat.eq_dec Bus prog γ1 W); vm_compute in E; injection E as <-; vm_compute; reflexivity.
  - vm_compute in E; injection E as <-.
    eapply ex_via; [reflexivity | reflexivity | cbn; auto | reflexivity
                   | reflexivity | cbn; auto | reflexivity |].
    eapply ex_none; [reflexivity | reflexivity | cbn; auto | reflexivity |].
    intros [|[|p]] fp Hp; cbn in Hp; [injection Hp as <-; cbn; intuition discriminate
                                    | injection Hp as <-; cbn; tauto | discriminate].
Qed.

Theorem b_recovers :
  exists γ1 γ2, run (init Bus) first = Some γ1 /\ run γ1 then_p = Some γ2 /\
    settled Bus prog γ2 /\
    exists f1 f2, fibers Bus γ1 1 = Some f1 /\ fibers Bus γ2 1 = Some f2 /\
      is_active Bus (life Bus f1) = false /\ is_active Bus (life Bus f2) = true /\
      comp Bus f2 = CB.
Proof.
  destruct (run (init Bus) first) as [γ1|] eqn:E1; [|vm_compute in E1; discriminate].
  destruct (run γ1 then_p) as [γ2|] eqn:E2;
    [|vm_compute in E1; injection E1 as <-; vm_compute in E2; discriminate].
  assert (W : WF Nat.eq_dec Bus prog γ2).
  { apply (ReactRace.run_wf Nat.eq_dec Bus prog γ1 γ2 then_p); [|exact E2].
    exact (ReactRace.run_wf Nat.eq_dec Bus prog _ _ first (wf_init Nat.eq_dec Bus prog) E1). }
  exists γ1, γ2; split; [reflexivity|split; [exact E2|split]].
  - apply (settledb_ok Nat.eq_dec Bus prog γ2 W).
    vm_compute in E1; injection E1 as <-; vm_compute in E2; injection E2 as <-; vm_compute; reflexivity.
  - vm_compute in E1; injection E1 as <-; vm_compute in E2; injection E2 as <-.
    eexists; eexists; repeat split; reflexivity.
Qed.

(** ** The theorems, applied to this run *)

Definition rk (c : Comp) : nat := match c with CP => 0 | CA => 1 | CB => 2 end.

Lemma rk_above : forall c c', Progress.Above Bus prog c c' -> rk c < rk c'.
Proof.
  intros c c' [(k & Hp & Hd)|[Hs|Hs]].
  - destruct c, c'; cbn in Hp, Hd |- *; lia.
  - destruct c; cbn in Hs; repeat match goal with H : SpawnIn _ _ _ |- _ => inversion H; subst; clear H end.
  - destruct c; cbn in Hs; contradiction.
Qed.

Lemma bounded2 : forall c, Bounded Bus 2 (body Bus (prog c)).
Proof. intros []; cbn; repeat constructor. Qed.

Lemma total : TotalProv Bus prog.
Proof. intros [] k Hk; cbn in Hk; repeat destruct Hk as [<-|Hk]; try contradiction; cbn; constructor. Qed.

Definition g1 := match run (init Bus) first with Some g => g | None => init Bus end.
Definition g2 := match run g1 then_p with Some g => g | None => init Bus end.
Lemma run_g1 : run (init Bus) first = Some g1. Proof. vm_compute; reflexivity. Qed.
Lemma run_g2 : run (init Bus) (first ++ then_p) = Some g2. Proof. vm_compute; reflexivity. Qed.
Lemma wf_g1 : WF Nat.eq_dec Bus prog g1.
Proof. exact (ReactRace.run_wf Nat.eq_dec Bus prog _ _ _ (wf_init Nat.eq_dec Bus prog) run_g1). Qed.
Lemma wf_g2 : WF Nat.eq_dec Bus prog g2.
Proof. exact (ReactRace.run_wf Nat.eq_dec Bus prog _ _ _ (wf_init Nat.eq_dec Bus prog) run_g2). Qed.
Lemma settled_g1 : settled Bus prog g1.
Proof. apply (settledb_ok Nat.eq_dec Bus prog g1 wf_g1); vm_compute; reflexivity. Qed.
Lemma settled_g2 : settled Bus prog g2.
Proof. apply (settledb_ok Nat.eq_dec Bus prog g2 wf_g2); vm_compute; reflexivity. Qed.

(** [no_silent_failure_root] applied: B has a reason at [g1]. *)
Example b_explained : exists r, Explains Bus prog g1 1 r /\ RootSays Bus prog g1 (root r).
Proof.
  destruct (fibers Bus g1 1) as [f|] eqn:Hf; [|vm_compute in Hf; discriminate].
  apply (no_silent_failure_root Nat.eq_dec Bus prog rk rk_above g1 1 f wf_g1 settled_g1 Hf).
  vm_compute in Hf; injection Hf as <-; reflexivity.
Qed.

Local Ltac st := match goal with |- ?a = Some _ => let v := eval vm_compute in a in change a with v; reflexivity end.

(** The same run as an orchestrated execution: inputs, then loading. *)
Lemma drun_g2 : DRun Nat.eq_dec Bus prog (init Bus) [] [IIns CA; IIns CB; IIns CP] g2 [0; 1; 2].
Proof.
  eapply dr_orch; [reflexivity | st |].
  eapply dr_orch; [reflexivity | st |].
  eapply dr_orch; [reflexivity | st |].
  eapply dr_life with (ℓ := LBegin 2); [exists 2; cbn; tauto | st |].
  eapply dr_life with (ℓ := LStep 2); [exists 2; cbn; tauto | st |].
  eapply dr_life with (ℓ := LStep 2); [exists 2; cbn; tauto | st |].
  eapply dr_life with (ℓ := LBegin 0); [exists 0; cbn; tauto | st |].
  eapply dr_life with (ℓ := LStep 0); [exists 0; cbn; tauto | st |].
  eapply dr_life with (ℓ := LStep 0); [exists 0; cbn; tauto | st |].
  eapply dr_life with (ℓ := LBegin 1); [exists 1; cbn; tauto | st |].
  eapply dr_life with (ℓ := LStep 1); [exists 1; cbn; tauto | st |].
  vm_compute; apply dr_nil.
Qed.

(** [recover_visible] applied: the second insertion (B, name 1) is
    Active at [g2]; nothing about the table is needed. *)
Example b_recovers_vis :
  exists f, fibers Bus g2 1 = Some f /\ comp Bus f = CB /\ is_active Bus (life Bus f) = true.
Proof.
  destruct (recover_visible Nat.eq_dec Bus prog _ g2 _ 1 1 drun_g2 settled_g2 eq_refl
              ltac:(cbn; intuition discriminate)) as (f & Hf & Hc & Iff).
  exists f; split; [exact Hf|]; split; [cbn in Hc; congruence|].
  assert (Hf' := Hf); vm_compute in Hf'; injection Hf' as <-.
  apply (proj2 (Iff eq_refl)).
  intros k [<-|[]]; eexists; vm_compute; reflexivity.
Qed.

Lemma cinv_g2 : CInv0 Nat.eq_dec Bus prog 2 g2.
Proof. exact (cinv0_reachable Nat.eq_dec Bus prog 2 _ g2 bounded2 total run_g2). Qed.

(** [recover_auto] applied, its [CInv0] from a bound and complete
    provision. *)
Example b_recovers_auto :
  exists f, fibers Bus g2 1 = Some f /\ comp Bus f = CB /\ is_active Bus (life Bus f) = true.
Proof.
  destruct (recover_auto Nat.eq_dec Bus prog 2 _ g2 _ 1 1 drun_g2 cinv_g2 settled_g2 eq_refl
              ltac:(cbn; intuition discriminate)) as (f & Hf & Hc & Imp).
  exists f; split; [exact Hf|]; split; [cbn in Hc; congruence|].
  assert (Hf' := Hf); vm_compute in Hf'; injection Hf' as <-.
  apply Imp; [reflexivity|].
  intros k [<-|[]]; exists 0; eexists; split; [vm_compute; reflexivity | split; [reflexivity | cbn; auto]].
Qed.
