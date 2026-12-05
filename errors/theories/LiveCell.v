(** * Services handed back to the outer fiber's closures (docs/EDSL.md 13.4)

    The rewrites of dsh-agent-compare, dsh-skills-manager and dsh-onebot-qq
    read call-time services in a child fiber, [live], and hand them to the
    closures of the outer fiber: [live]'s resource ([part.cjs]) writes the
    services it read into an object the outer resource owns (the fake ctx,
    or a forwarding object), and its release clears them. The outer fiber's
    closures read that object when they are called.

    The data flows from child to parent, the direction [HandleScope.v] does
    not cover (there the child uses a handle the parent acquired). Read on
    the core calculus, the write is an acquire of [live]: an undo item
    [UOp k p t g] in [live]'s accumulator, live while the item is there
    ([Resource.Live]). What the closures must be able to rely on is:

    - [write_fresh]: while the write is live, [live] is installed, and every
      provision in its view is still bound under the pid it resolved, its
      provider installed and holding the provision, which it cannot
      withdraw ([dependent_relies]): the object never holds a service
      whose provision is gone;
    - [write_view_step], [write_view_run]: the write is made under one view
      and stays live only under it: a step that keeps the write keeps
      [live]'s view, so a change of provider must first undo the write
      (the core's [LLeave]/[LDivert], then [LUndo]) before a new write
      under the new view: the object is never stale;
    - [write_handle]: if the outer fiber provides the object's handle on a
      private key that [live] resolves, the object itself (acquired by the
      outer fiber before the provision) outlives the write
      ([HandleScope.child_keeps_handle]).

    The release of the write (clearing the object) is the inverse of an
    acquire; that it happens, or is logged as leaked, once [live] is not
    installed is [Resource.all_unloaded]. What a closure does with the
    services it reads is outside the calculus, as for every closure. With
    optional dependencies the view is that of [Ext/Optional.v] (present
    optional keys included) and the same reading applies, the view being
    fixed for the episode there too.

    Nothing in the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering.
From CordisErr Require Import Resource HandleScope.
Import ListNotations.

Section LiveCell.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Label := (@Label C).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation accf f := (acc_of Σ (life Σ f)).
  Local Notation viewf f := (view_of Σ (life Σ f)).

  (** [live] (fiber [m]) holds the write with token [t]. *)
  Definition Holds (m t : nat) (s : State) : Prop :=
    exists fm k p g, fibers Σ s m = Some fm /\ In (UOp Σ k p t g) (accf fm).

  Lemma holds_live m t s : Holds m t s -> Live Σ s t.
  Proof. intros (fm & k & p & g & Hm & Hin); exists m, fm, k, p, g; split; assumption. Qed.

  Lemma acc_installed (l : @Life K Σ C) x : In x (acc_of Σ l) -> is_installed Σ l = true.
  Proof. destruct l; cbn; [intros []|reflexivity..]. Qed.

  (** ** The object never holds a service whose provision is gone *)
  Theorem write_fresh (γ : State) m t fm :
    WF γ -> fibers Σ γ m = Some fm -> (exists k p g, In (UOp Σ k p t g) (accf fm)) ->
    is_installed Σ (life Σ fm) = true /\
    forall k p, In (k, p) (viewf fm) ->
      exists b fo, binds Σ γ k = Some b /\ pid Σ b = p /\ owner Σ b <> m /\
        fibers Σ γ (owner Σ b) = Some fo /\ is_installed Σ (life Σ fo) = true /\
        In (UProv Σ k p) (accf fo) /\ relied Σ γ (owner Σ b) p = true.
  Proof.
    intros W Hm (k0 & p0 & g0 & Hin).
    pose proof (acc_installed _ _ Hin) as Hi; split; [exact Hi|].
    intros k p Hv.
    destruct (dependent_relies K_eq_dec Σ prog γ m fm k p W Hm Hi Hv)
      as (b & fo & Hb & Hp & Ho & Hfo & Hu & Hr).
    exists b, fo; repeat split; try assumption.
    exact (acc_installed _ _ Hu).
  Qed.

  (** ** The write lives under one view *)
  Theorem write_view_step (γ γ' : State) ℓ m t fm fm' :
    WF γ -> step γ ℓ = Some γ' ->
    fibers Σ γ m = Some fm -> fibers Σ γ' m = Some fm' ->
    (exists k p g, In (UOp Σ k p t g) (accf fm)) ->
    (exists k p g, In (UOp Σ k p t g) (accf fm')) ->
    viewf fm' = viewf fm.
  Proof.
    intros W H Hm Hm' (k & p & g & Hin) (k' & p' & g' & Hin').
    destruct (fiber_step K_eq_dec Σ prog γ γ' ℓ m fm fm' W H Hm Hm') as (_ & _ & _ & Hv).
    exact (Hv (acc_installed _ _ Hin) (acc_installed _ _ Hin')).
  Qed.

  (** A run every state of which, the last included, holds the write. *)
  Fixpoint HoldRun (m t : nat) (γ : State) (ls : list Label) (γ' : State) : Prop :=
    match ls with
    | [] => γ' = γ /\ Holds m t γ
    | ℓ :: ls' => Holds m t γ /\ exists γ1, step γ ℓ = Some γ1 /\ HoldRun m t γ1 ls' γ'
    end.

  Lemma holdrun_first m t γ ls γ' : HoldRun m t γ ls γ' -> Holds m t γ.
  Proof. destruct ls; cbn; intros H; exact (proj2 H) || exact (proj1 H). Qed.

  Theorem write_view_run (γ γ' : State) ls m t fm fm' :
    WF γ -> HoldRun m t γ ls γ' ->
    fibers Σ γ m = Some fm -> fibers Σ γ' m = Some fm' -> viewf fm' = viewf fm.
  Proof.
    revert γ fm; induction ls as [|ℓ ls IH]; intros γ fm W R Hm Hm'; cbn in R.
    - destruct R as [-> _]; rewrite Hm in Hm'; injection Hm' as <-; reflexivity.
    - destruct R as (Hh & γ1 & H & R).
      pose proof (holdrun_first m t γ1 ls γ' R) as (fm1 & k1 & p1 & g1 & Hm1 & Hin1).
      destruct Hh as (fm0 & k0 & p0 & g0 & Hm0 & Hin0).
      rewrite Hm in Hm0; injection Hm0 as <-.
      rewrite (IH γ1 fm1 (preservation K_eq_dec Σ prog γ γ1 ℓ W H) R Hm1 Hm').
      apply (write_view_step γ γ1 ℓ m t fm fm1 W H Hm Hm1); eauto.
  Qed.

  (** ** The object outlives the write *)

  (** The outer fiber [o] acquired the object ([UOp k' p' t' g'], below
      its provision [UProv k p] of the handle); [live] resolves [k] to [p]
      for the whole run. The object stays held. *)
  Corollary write_handle (γ γ' : State) ls m o k p post k' p' t' g' :
    WF γ -> RunWhile K_eq_dec Σ prog (Resolving Σ m k p) γ ls γ' ->
    Below Σ γ o k p post -> In (UOp Σ k' p' t' g') post -> Live Σ γ' t'.
  Proof. exact (child_keeps_handle K_eq_dec Σ prog γ γ' ls m o k p post k' p' t' g'). Qed.
End LiveCell.
