(* B: the premise of otp_no_fail quantifies over every reachable state of the program.
   1. On the table of EscalateEx.Schedule it is false (a reachable state has a failed fiber),
      although the run [runa] never meets a failure; so otp_no_fail says nothing about runa.
   2. A local form (BS): the supervisor acts only if some state reached from the start of the
      run has a failed fiber; it needs no reachability from init and no global premise. *)
From Stdlib Require Import List PeanoNat Lia.
From Cordis Require Import Prelude Service Calculus Confluence Summary Dynamic.
From Cordis Require Import Ext.Orchestrator Ext.Supervisor Ext.Escalate Ext.EscalateEx.
Import ListNotations.

Module Sch := EscalateEx.Schedule.

(* the prefix of Lb up to B's first failure *)
Definition Lfail : list (@Label nat) :=
  [OInsert 0; OInsert 1; OInsert 2; LBegin 0; LStep 0; LStep 0;
   LBegin 1; LStep 1; LStep 1; LBegin 2; LStep 2; LUnloaded 2].

Lemma schedule_reachable_failure :
  exists γ, Reachable Nat.eq_dec Sch.ΣC Sch.prog γ /\ ~ NoFailed Sch.ΣC γ.
Proof.
  exists (Sch.st Lfail); split.
  - exists Lfail; unfold Sch.st.
    destruct (run_labels Nat.eq_dec Sch.ΣC Sch.prog (@init nat Sch.ΣC nat) Lfail) eqn:E;
      [reflexivity | vm_compute in E; discriminate].
  - intros NF.
    assert (H2 : exists f e, fibers Sch.ΣC (Sch.st Lfail) 2 = Some f /\ life Sch.ΣC f = Inactive Sch.ΣC (Some e)).
    { destruct (fibers Sch.ΣC (Sch.st Lfail) 2) as [f|] eqn:E; [|vm_compute in E; discriminate].
      exists f. pose proof E as E'. vm_compute in E'. injection E' as <-. eexists; split; [reflexivity|].
      vm_compute; reflexivity. }
    destruct H2 as (f & e & E & El); exact (NF 2 f e E El).
Qed.

Lemma otp_no_fail_premise_false :
  ~ (forall γ0, Reachable Nat.eq_dec Sch.ΣC Sch.prog γ0 -> NoFailed Sch.ΣC γ0).
Proof.
  intros H; destruct schedule_reachable_failure as (γ & R & NF); exact (NF (H γ R)).
Qed.

(* 2. Local form. *)
Section Local.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).
  Variable sv : C -> nat.
  Variable chain : nat -> list nat.

  Theorem otp_acts_only_on_failure (γ : State Σ) rs user B γ' rs' log :
    ERun K_eq_dec Σ prog (otp_fix Σ sv chain) (otp_give Σ sv chain) γ rs user B γ' rs' log ->
    log <> [] ->
    exists ls γ0, run_labels K_eq_dec Σ prog γ ls = Some γ0 /\ ~ NoFailed Σ γ0.
  Proof.
    induction 1 as [γ rs B|γ rs user B ℓ γ1 γ2 rs2 log _ Hs _ IH
                   |γ rs x user B ℓ γ1 γ2 rs2 log _ Hs _ IH
                   |γ rs user B a j γ1 γ2 rs2 log Hp _ _ _ _
                   |γ rs user B i n γ1 γ2 rs2 log Hp _ _ _ _]; intros Hne.
    - congruence.
    - destruct (IH Hne) as (ls & γ0 & H & NF); exists (ℓ :: ls), γ0; cbn [run_labels]; rewrite Hs; auto.
    - destruct (IH Hne) as (ls & γ0 & H & NF); exists (ℓ :: ls), γ0; cbn [run_labels]; rewrite Hs; auto.
    - destruct Hp as (m & f & (f0 & e & Hf0 & Hl) & _).
      exists [], γ; split; [reflexivity|]; intros NF; exact (NF m f0 e Hf0 Hl).
    - destruct Hp as (r & m & f & _ & (f0 & e & Hf0 & Hl) & _).
      exists [], γ; split; [reflexivity|]; intros NF; exact (NF m f0 e Hf0 Hl).
  Qed.
End Local.
Print Assumptions otp_no_fail_premise_false.
Print Assumptions otp_acts_only_on_failure.
