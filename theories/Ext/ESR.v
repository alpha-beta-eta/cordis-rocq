(** * Eventually stable reconciliation (research/incremental.md, topic A)

    Anvil (Sun et al., OSDI 2024) states the correctness of a Kubernetes
    controller as ESR: once the desired state stops changing, the cluster
    eventually reaches a state that matches it and stays there. Read on the
    calculus:

    - the desired state is given by the orchestration inputs: once the
      last input has run ([DRun init [] ins γ rs]), what should hold is
      fixed. The calculus has no explicit description of it; confluence
      defines it as the state static assembly reaches, inserting the
      surviving components in their order ([scomps ins]);
    - "eventually": lifecycle steps from [γ] terminate whatever the
      schedule ([Acc LStepRel]), with no fairness assumption, because the
      model has no environment that keeps disturbing it;
    - "stays": a run that cannot go on ends in a quiet state, where no
      lifecycle rule applies, so nothing changes until the next input;
    - "matches": such a state is settled, and, when neither it nor the
      static assembly has a failed fiber, it agrees with the static
      assembly up to renaming ([AgreeL]).

    [esr] packs [orch_live] and [summary_static] into one statement of
    this shape; [drun_lrun] lets the lifecycle steps after the last input
    count as part of the same orchestrated run. Unlike Anvil, the match is
    conditional on the static assembly reaching a state without failures:
    a component whose program fails fails in both. With failures scoped to
    their view (errors/), the match needs no such condition:
    [CordisErr.DynamicF.vstatic_assembly] states it for quiet states
    failed fibers included, and [CordisErr.VTermination] gives the
    "eventually" under the new measure; that build does not import this
    file, so the two are not packed into one statement here. *)

From Stdlib Require Import List.
From Cordis Require Import Prelude Service Calculus Preservation Progress Termination Confluence
  SpawnConf Dynamic Compose Summary Ext.Orchestrator.
Import ListNotations.

Section ESR.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation DRun := (DRun K_eq_dec Σ prog).

  (** Lifecycle steps only. *)
  Inductive LRun : State -> State -> Prop :=
  | lr_nil γ : LRun γ γ
  | lr_step γ ℓ γ1 γ2 : is_lifecycle ℓ -> step γ ℓ = Some γ1 -> LRun γ1 γ2 -> LRun γ γ2.

  Lemma drun_lrun γ0 rs0 ins γ rs γ' :
    DRun γ0 rs0 ins γ rs -> LRun γ γ' -> DRun γ0 rs0 ins γ' rs.
  Proof.
    intros R; induction R as [γ rs|γ rs ins ℓ γ1 γ2 rs2 Hl Hs _ IH|γ rs x ins ℓ γ1 γ2 rs2 Ho Hs _ IH];
      intros L.
    - induction L as [γ|γ ℓ γ1 γ2 Hl Hs _ IH]; [constructor|].
      exact (dr_life K_eq_dec Σ prog γ rs [] ℓ γ1 γ2 rs Hl Hs IH).
    - exact (dr_life K_eq_dec Σ prog γ rs ins ℓ γ1 _ rs2 Hl Hs (IH L)).
    - exact (dr_orch K_eq_dec Σ prog γ rs x ins ℓ γ1 _ rs2 Ho Hs (IH L)).
  Qed.

  Theorem esr G Kb rank Rb ins (γ : State) rs :
    ConfHyps Σ G -> Covers Σ prog G -> Obligations Σ prog Kb rank Rb -> TotalProv Σ prog ->
    DRun (@init K Σ C) [] ins γ rs ->
    (* eventually: every schedule of lifecycle steps from [γ] is finite *)
    Acc (LStepRel K_eq_dec Σ prog Kb) γ /\
    forall γ', LRun γ γ' -> quiet K_eq_dec Σ prog γ' ->
      (* stays: no lifecycle rule applies, and the state is settled *)
      settled Σ prog γ' /\
      (* matches the desired state: the static assembly of the survivors *)
      (NoFailed Σ γ' ->
       forall γs rss,
         DRun (@init K Σ C) [] (map IIns (scomps ins)) γs rss ->
         quiet K_eq_dec Σ prog γs -> NoFailed Σ γs ->
         AgreeL Σ (slab rs ins) (slab rss (map IIns (scomps ins))) γ' γs).
  Proof.
    intros H HG O T R; split.
    - exact (proj1 (orch_live K_eq_dec Σ prog Kb rank Rb ins γ rs O R)).
    - intros γ' L Q.
      pose proof (drun_lrun _ _ _ _ _ _ R L) as R'.
      split; [exact (proj2 (orch_live K_eq_dec Σ prog Kb rank Rb ins γ' rs O R') Q)|].
      intros N γs rss Rs Qs Ns.
      exact (summary_static K_eq_dec Σ prog G Kb rank Rb ins γ' γs rs rss H HG O T R' Rs Q Qs N Ns).
  Qed.

  (** Two schedules after the same inputs end alike: the desired state is
      a function of the inputs. *)
  Corollary esr_unique G Kb rank Rb ins (γ1 γ2 : State) rs1 rs2 :
    ConfHyps Σ G -> Covers Σ prog G -> Obligations Σ prog Kb rank Rb -> TotalProv Σ prog ->
    DRun (@init K Σ C) [] ins γ1 rs1 -> DRun (@init K Σ C) [] ins γ2 rs2 ->
    quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    AgreeL Σ (slab rs1 ins) (slab rs2 ins) γ1 γ2.
  Proof. exact (summary_confluence K_eq_dec Σ prog G Kb rank Rb ins γ1 γ2 rs1 rs2). Qed.
End ESR.
