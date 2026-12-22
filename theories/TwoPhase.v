(** * A two-phase runtime simulates the calculus (docs/research/concurrency.md C3, DESIGN D6)

    An implementation cannot run a service operation as one atomic step
    when the operation awaits external data first: it prepares (awaits),
    then commits in one synchronous slice. Between the two, anything may
    happen: other fibers step, the orchestrator disposes, the fiber's
    target moves. DESIGN D6 names two strategies at commit:

    - land: commit anyway; the fiber then diverts at its next check (the
      paper's inertial host, the calculus's [may_step], which lets a step in
      flight land after the target turned);
    - abort: if the target has moved off the committed view, drop the
      prepared operation and divert now (Trio's "Cancelled means it did not
      happen").

    [rstep] is such a runtime: a state of the calculus plus, per fiber, a
    prepared marker. Preparing and dropping a stale marker change nothing in
    the calculus state; landing is [L-Step]; aborting is [L-Divert]
    ([rstep_sim]). So every runtime execution projects to an execution of
    the calculus ([rrun_reachable]) and the summary theorem's safety,
    liveness and recovery tiers hold of every state it reaches
    ([rt_wf], [rt_live], [rt_recovery], the last under the narrower
    premises of [RecoveryDep.summary_recovery_dep]), under either
    strategy. The commit
    must compute the operation on the store at commit time: preparing a
    result and writing it back later is the read-await-write that
    [checker/linear.mjs] catches, and is no step of the calculus. *)

From Stdlib Require Import List PeanoNat Bool.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence SpawnConf Dynamic Compose Summary RecoveryDep.
Import ListNotations.

Section TwoPhase.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation step := (step K_eq_dec Σ prog).

  Inductive Strategy := Land | Abort.

  (** A runtime state: the calculus state, and the fibers with an operation
      prepared (awaiting its external data). *)
  Record RState := mkR { rst : State; prepared : nat -> bool }.

  Definition pupd (p : nat -> bool) (n : nat) (b : bool) : nat -> bool :=
    fun m => if Nat.eqb m n then b else p m.

  Inductive RLabel : Type :=
  | RCore (ℓ : @Label C)   (* any rule of the calculus, taken synchronously *)
  | RPrepare (n : nat)     (* n starts awaiting the data of its next operation *)
  | RCommit (n : nat)      (* the data arrived: commit, by the strategy *)
  | RDrop (n : nat).       (* the fiber is no longer at that operation: forget it *)

  (** n is Loading at an operation. *)
  Definition at_op (γ : State) (n : nat) : bool :=
    match fibers γ n with
    | Some f => match life f with Loading _ (POp _ _ _) _ _ => true | _ => false end
    | None => false
    end.

  Definition view_at (γ : State) (n : nat) : option View :=
    match fibers γ n with
    | Some f => match life f with Loading _ _ _ w => Some w | _ => None end
    | None => None
    end.

  Definition rstep (σ : Strategy) (r : RState) (x : RLabel) : option RState :=
    let γ := rst r in
    match x with
    | RCore ℓ =>
        (* a prepared operation is committed by RCommit, not by a plain L-Step *)
        match ℓ with
        | LStep n => if prepared r n then None else option_map (fun γ' => mkR γ' (prepared r)) (step γ ℓ)
        | _ => option_map (fun γ' => mkR γ' (prepared r)) (step γ ℓ)
        end
    | RPrepare n =>
        if at_op γ n && negb (prepared r n) then Some (mkR γ (pupd (prepared r) n true)) else None
    | RCommit n =>
        if prepared r n && at_op γ n then
          match σ, view_at γ n with
          | Abort, Some w =>
              if target_is K_eq_dec Σ prog γ n w
              then option_map (fun γ' => mkR γ' (pupd (prepared r) n false)) (step γ (LStep n))
              else option_map (fun γ' => mkR γ' (pupd (prepared r) n false)) (step γ (LDivert n))
          | _, _ => option_map (fun γ' => mkR γ' (pupd (prepared r) n false)) (step γ (LStep n))
          end
        else None
    | RDrop n =>
        if prepared r n && negb (at_op γ n) then Some (mkR γ (pupd (prepared r) n false)) else None
    end.

  (** Every runtime step is a calculus step or leaves the calculus state as
      it is. *)
  Theorem rstep_sim σ r x r' :
    rstep σ r x = Some r' -> rst r' = rst r \/ exists ℓ, step (rst r) ℓ = Some (rst r').
  Proof.
    destruct r as [γ p]; destruct x as [ℓ|n|n|n]; cbn [rstep rst prepared].
    - assert (G : option_map (fun γ' => mkR γ' p) (step γ ℓ) = Some r' ->
                  rst r' = γ \/ exists ℓ0, step γ ℓ0 = Some (rst r')).
      { destruct (step γ ℓ) as [γ'|] eqn:E; cbn; [intros [= <-]; right; eauto | discriminate]. }
      destruct ℓ; try exact G; destruct (p n); [discriminate | exact G].
    - destruct (at_op γ n && negb (p n)); [intros [= <-]; left; reflexivity | discriminate].
    - destruct (p n && at_op γ n); [|discriminate].
      assert (G : forall ℓ, option_map (fun γ' => mkR γ' (pupd p n false)) (step γ ℓ) = Some r' ->
                  exists ℓ0, step γ ℓ0 = Some (rst r')).
      { intros ℓ; destruct (step γ ℓ) as [γ'|] eqn:E; cbn; [intros [= <-]; eauto | discriminate]. }
      intros H; right.
      destruct σ, (view_at γ n) as [w|]; try exact (G _ H).
      destruct (target_is K_eq_dec Σ prog γ n w); exact (G _ H).
    - destruct (p n && negb (at_op γ n)); [intros [= <-]; left; reflexivity | discriminate].
  Qed.

  Fixpoint rrun (σ : Strategy) (r : RState) (xs : list RLabel) : option RState :=
    match xs with
    | [] => Some r
    | x :: xs' => match rstep σ r x with Some r' => rrun σ r' xs' | None => None end
    end.

  Definition rinit : RState := mkR (@init K Σ C) (fun _ => false).

  (** Every runtime execution projects to an execution of the calculus. *)
  Theorem rrun_labels σ r xs r' :
    rrun σ r xs = Some r' -> exists ls, run_labels K_eq_dec Σ prog (rst r) ls = Some (rst r').
  Proof.
    revert r; induction xs as [|x xs IH]; intros r H; cbn in H.
    - injection H as <-; exists []; reflexivity.
    - destruct (rstep σ r x) as [r1|] eqn:E; [|discriminate].
      destruct (IH r1 H) as (ls & Hls).
      destruct (rstep_sim σ r x r1 E) as [Eq|(ℓ & Hs)].
      + exists ls; rewrite <- Eq; exact Hls.
      + exists (ℓ :: ls); cbn; rewrite Hs; exact Hls.
  Qed.

  Corollary rrun_reachable σ xs r : rrun σ rinit xs = Some r -> Reachable K_eq_dec Σ prog (rst r).
  Proof. intros H; exact (rrun_labels σ rinit xs r H). Qed.

  (** ** The summary theorem's tiers, for either strategy *)
  Theorem rt_wf σ xs r : rrun σ rinit xs = Some r -> WF K_eq_dec Σ prog (rst r).
  Proof. intros H; exact (summary_wf K_eq_dec Σ prog _ (rrun_reachable σ xs r H)). Qed.

  Theorem rt_live σ rank Rb xs r :
    Obligations Σ prog rank Rb -> rrun σ rinit xs = Some r ->
    NoInfiniteRun K_eq_dec Σ prog (rst r) /\
    (quiet K_eq_dec Σ prog (rst r) -> settled Σ prog (rst r)).
  Proof. intros O H; exact (summary_live K_eq_dec Σ prog rank Rb _ O (rrun_reachable σ xs r H)). Qed.

  (** Recovery under the weakest service premises the recovery tier has:
      well-behavedness only for operations the bodies perform
      ([RevertibleU]), independence only for the pairs [CoversD] covers
      (not a dependent's operation against its provider's). *)
  Theorem rt_recovery σ G n xs r :
    RevertibleU Σ prog G -> CoversD Σ prog G -> rrun σ rinit xs = Some r ->
    match fibers (rst r) n with Some f => is_installed Σ (life f) = false | None => True end ->
    (exists ls σs, shadow_run K_eq_dec Σ prog n (@init K Σ C) ls (fun _ => None) = Some (rst r, σs)) /\
    forall ls σs,
      shadow_run K_eq_dec Σ prog n (@init K Σ C) ls (fun _ => None) = Some (rst r, σs) ->
      forall k, match binds Σ (rst r) k, σs k with
                | Some b, Some s => bst Σ b ≃ s
                | None, None => True
                | _, _ => False
                end.
  Proof.
    intros Rv Cv H Hn; split.
    - destruct (rrun_labels σ rinit xs r H) as (ls & Hls).
      destruct (shadow_run_total K_eq_dec Σ prog n _ ls (fun _ => None) _ Hls) as (σs & Hs).
      exists ls, σs; exact Hs.
    - intros ls σs Hs; exact (summary_recovery_dep K_eq_dec Σ prog G n ls _ σs Rv Cv Hs Hn).
  Qed.

  (** Aborting is exactly the calculus's divert: it happens only when the
      target has moved off the committed view. *)
  Theorem abort_is_divert r n r' :
    rstep Abort r (RCommit n) = Some r' ->
    rst r' <> rst r ->
    (exists w, view_at (rst r) n = Some w /\ target_is K_eq_dec Σ prog (rst r) n w = false /\
               step (rst r) (LDivert n) = Some (rst r')) \/
    step (rst r) (LStep n) = Some (rst r').
  Proof.
    destruct r as [γ p]; cbn [rstep rst prepared].
    destruct (p n && at_op γ n); [|discriminate].
    destruct (view_at γ n) as [w|] eqn:Ev.
    - destruct (target_is K_eq_dec Σ prog γ n w) eqn:Et.
      + destruct (step γ (LStep n)) as [γ'|] eqn:E; cbn; [intros [= <-] _; right; reflexivity | discriminate].
      + destruct (step γ (LDivert n)) as [γ'|] eqn:E; cbn; [intros [= <-] _; left; exists w; auto | discriminate].
    - destruct (step γ (LStep n)) as [γ'|] eqn:E; cbn; [intros [= <-] _; right; reflexivity | discriminate].
  Qed.
End TwoPhase.
