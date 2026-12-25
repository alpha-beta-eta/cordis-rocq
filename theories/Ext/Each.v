(** * Extension 3, level-triggered: a member for every present instance
    (edsl/PROTOTYPE.md 10.34 and 10.37)

    The EDSL's [(each s (x) body ...)] keeps one child fiber per present
    instance of the scope [s]. Here a member is recognized by its
    component [h e] ([member]), not by a recorded payload: two instances
    with [h e1 = h e2] share one child, and a child of the same component
    spawned otherwise counts as a member too. "One member per instance"
    holds when [h] is injective on the present instances. Its semantics was given as the component
    family [i ↦ h i] of [Intersect.v] installed in full, members of absent
    instances sitting Inactive; the runtime instead materializes a member
    when its instance appears. This file checks that reading.

    An each-step [EEach n i e] is the payload-indexed reaction
    [IReact n i e] of [Intersect.v], allowed only when the instance's entry
    key [ent e] has a visible provider and [n] has no child that is already
    [e]'s member. Edge-triggered reactions [EOn n i e] stay as they were.
    So every execution with each-steps is an execution of [Intersect.v]
    ([ereach_ireach]), and its theorems hold as they are: safety,
    containment, recovery of an effect, termination and no deadlock
    ([ewf_reachable], [einv_reachable], [equiet_settled]). None of them,
    nor the level below, needs a bound on the bodies; no deadlock and the
    level hold at every state an execution of [Intersect.v] reaches,
    each-steps or not.

    What the guard adds is the level ([each_level]): at a quiet state where
    no each-step is enabled, every Active fiber that has a handler family
    [h] has, for every instance [e] whose entry is visible, a child that is
    [e]'s member [h e], and that child is settled (Active exactly when its
    target is defined). This is what installing the whole family would
    give at such a state: there, the member of a visible instance exists
    and is settled, and a member of an absent instance is Inactive and
    unseen. Members provide nothing ([NoProv]: the EDSL refuses [provide]
    inside a reaction), so materializing one never conflicts. And the
    guard never makes a second member ([each_once]). *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Progress.
From Cordis Require Import Ext.Intersect Ext.IntersectLive.
Import ListNotations.

Section Each.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Context {E : Type}.
  Context (iprog : C -> @IComponent K Σ C E).
  Variable ent : E -> K.

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation fparent := (Calculus.parent Σ).
  Local Notation progE := (progE Σ iprog).
  Local Notation progN := (progE None).
  Local Notation istep := (istep K_eq_dec Σ iprog).

  (** ** Each-steps *)
  Definition member (γ : State) (n : nat) (c : C) : Prop :=
    exists m g, fibers γ m = Some g /\ fparent g = Some n /\ fcomp g = c.

  Definition EGuard (γ : State) (n i : nat) (e : E) : Prop :=
    exists f acc w h, fibers γ n = Some f /\ life f = Active Σ acc w /\
      nth_error (ireacts Σ (iprog (fcomp f))) i = Some h /\
      visible Σ γ (ent e) <> None /\ ~ member γ n (h e).

  Inductive ELabel : Type :=
  | ECore (ℓ : @Label C)
  | EOn (n i : nat) (e : E)       (* an edge-triggered reaction, [on] *)
  | EEach (n i : nat) (e : E).    (* materializing a member, [each] *)

  Inductive EStep : State -> ELabel -> State -> Prop :=
  | es_core γ ℓ γ' : istep γ (ICore ℓ) = Some γ' -> EStep γ (ECore ℓ) γ'
  | es_on γ n i e γ' : istep γ (IReact n i e) = Some γ' -> EStep γ (EOn n i e) γ'
  | es_each γ n i e γ' :
      EGuard γ n i e -> istep γ (IReact n i e) = Some γ' -> EStep γ (EEach n i e) γ'.

  Inductive EReach : State -> Prop :=
  | er_init : EReach (@init K Σ C)
  | er_step γ ℓ γ' : EReach γ -> EStep γ ℓ γ' -> EReach γ'.

  (** ** Executions with each-steps are executions of [Intersect.v] *)
  Lemma irun_snoc (γ0 γ γ' : State) ls ℓ :
    irun K_eq_dec Σ iprog γ0 ls = Some γ -> istep γ ℓ = Some γ' ->
    irun K_eq_dec Σ iprog γ0 (ls ++ [ℓ]) = Some γ'.
  Proof.
    revert γ0; induction ls as [|ℓ0 ls IH]; cbn; intros γ0 H Hs.
    - injection H as ->; rewrite Hs; reflexivity.
    - destruct (istep γ0 ℓ0) as [γ1|]; [exact (IH γ1 H Hs) | discriminate].
  Qed.

  Lemma estep_istep (γ γ' : State) ℓ : EStep γ ℓ γ' -> exists ℓ', istep γ ℓ' = Some γ'.
  Proof. intros H; destruct H; eauto. Qed.

  Theorem ereach_ireach (γ : State) : EReach γ -> IReachable K_eq_dec Σ iprog γ.
  Proof.
    induction 1 as [|γ ℓ γ' _ [ls IH] H].
    - exists []; reflexivity.
    - destruct (estep_istep γ γ' ℓ H) as [ℓ' H'].
      exists (ls ++ [ℓ']); exact (irun_snoc _ _ _ ls ℓ' IH H').
  Qed.

  Corollary ewf_reachable (γ : State) : EReach γ -> WF K_eq_dec Σ progN γ.
  Proof. intros R; exact (iwf_reachable K_eq_dec Σ iprog γ (ereach_ireach γ R)). Qed.

  Lemma react_nth (γ : State) (f : Fiber) i h e :
    nth_error (ireacts Σ (iprog (fcomp f))) i = Some h ->
    nth_error (reacts Σ (progE (Some e) (fcomp f))) i = Some (h e).
  Proof. intros Hh; unfold Intersect.progE; cbn [reacts]; rewrite nth_error_map, Hh; reflexivity. Qed.

  (** ** The guard never makes a second member *)
  Theorem each_once (γ γ' : State) n i e :
    WF K_eq_dec Σ progN γ ->
    EStep γ (EEach n i e) γ' ->
    exists f acc w h, fibers γ n = Some f /\ life f = Active Σ acc w /\
      nth_error (ireacts Σ (iprog (fcomp f))) i = Some h /\
      ~ member γ n (h e) /\ member γ' n (h e).
  Proof.
    intros W; inversion 1 as [| |γ0 n0 i0 e0 γ1 G Hs]; subst.
    destruct G as (f & acc & w & h & Hn & Hl & Hh & _ & Hm).
    exists f, acc, w, h; repeat split; auto.
    destruct (ireact_shape K_eq_dec Σ iprog γ γ' n i e Hs) as (f' & acc' & w' & h' & Hn' & Hl' & Hh' & H').
    rewrite Hn in Hn'; injection Hn' as <-; rewrite Hh in Hh'; injection Hh' as <-.
    cbn [Calculus.step] in H'; rewrite Hn, Hl, (react_nth γ f i h e Hh) in H'.
    destruct (disposed Σ f || conflict K_eq_dec Σ (progE (Some e)) γ (h e)); [discriminate|].
    injection H' as <-.
    exists (next Σ γ), (mkFiber Σ (h e) (Some n) false (Inactive Σ None)); repeat split.
    rewrite fibers_set_life; destruct (Nat.eqb_spec (next Σ γ) n) as [E1|].
    - exfalso; pose proof (wf_names K_eq_dec Σ progN γ W n f Hn); lia.
    - cbn; unfold fupd; rewrite Nat.eqb_refl; reflexivity.
  Qed.

  (** ** The level *)
  Hypothesis NoProv : forall c h e, In h (ireacts Σ (iprog c)) -> iprovs Σ (iprog (h e)) = [].

  Definition memberb (γ : State) (n : nat) (c : C) : bool :=
    existsb (fun m => match fibers γ m with
                      | Some g => match fparent g with
                                  | Some q => Nat.eqb q n && (if C_eq_dec (fcomp g) c then true else false)
                                  | None => false
                                  end
                      | None => false
                      end) (names Σ γ).

  Lemma memberb_spec (γ : State) n c :
    WF K_eq_dec Σ progN γ -> memberb γ n c = true <-> member γ n c.
  Proof.
    intros W; unfold memberb, member; rewrite existsb_exists; split.
    - intros (m & _ & H); destruct (fibers γ m) as [g|] eqn:Hg; [|discriminate].
      destruct (fparent g) as [q|] eqn:Hq; [|discriminate].
      apply andb_prop in H as [Hq' Hc]; apply Nat.eqb_eq in Hq'; subst q.
      destruct (C_eq_dec (fcomp g) c); [|discriminate]; eauto.
    - intros (m & g & Hg & Hq & Hc); exists m; split; [exact (in_names K_eq_dec Σ progN γ m g W Hg)|].
      rewrite Hg, Hq, Nat.eqb_refl; cbn; destruct (C_eq_dec (fcomp g) c); [reflexivity|contradiction].
  Qed.

  Lemma no_conflict (γ : State) c h e :
    In h (ireacts Σ (iprog c)) -> conflict K_eq_dec Σ (progE (Some e)) γ (h e) = false.
  Proof.
    intros Hh; unfold conflict; apply Bool.not_true_iff_false; rewrite existsb_exists.
    intros (m & _ & H); destruct (fibers γ m); [|discriminate].
    unfold Intersect.progE in H; cbn [provs] in H; rewrite (NoProv c h e Hh) in H; discriminate.
  Qed.

  (** At a reachable state, an Active fiber is not disposed once it is
      settled; so at a quiet state an each-step whose guard holds runs. *)
  Lemma guard_runs (γ : State) n i e :
    settled Σ progN γ -> EGuard γ n i e -> exists γ', istep γ (IReact n i e) = Some γ'.
  Proof.
    intros S (f & acc & w & h & Hn & Hl & Hh & _ & _).
    pose proof (S n f Hn) as Sf; unfold settled_fiber in Sf; rewrite Hl in Sf.
    assert (Hd : disposed Σ f = false).
    { unfold target in Sf; rewrite Hn in Sf; destruct (disposed Σ f); [discriminate | reflexivity]. }
    cbn [istep Calculus.step]; rewrite Hn, Hl, (react_nth γ f i h e Hh).
    rewrite Hd, (no_conflict γ (fcomp f) h e (nth_error_In _ _ Hh)); cbn; eauto.
  Qed.

  Section Live.
    Variable rank : C -> nat.
    Variable Rb : nat.
    Hypothesis Hrank : forall c c', IAbove Σ iprog c c' -> rank c < rank c'.
    Hypothesis Hbnd : forall c, rank c <= Rb.

    Corollary einv_reachable (γ : State) : EReach γ -> IInv K_eq_dec Σ iprog γ.
    Proof. intros R; exact (iinv_reachable K_eq_dec Σ C_eq_dec iprog γ (ereach_ireach γ R)). Qed.

    (** No bound on the bodies, and any execution of [Intersect.v], each-steps
        or not, will do. *)
    Corollary equiet_settled (γ : State) :
      IReachable K_eq_dec Σ iprog γ -> quiet K_eq_dec Σ progN γ -> settled Σ progN γ.
    Proof. exact (iquiet_settled_reachable K_eq_dec Σ C_eq_dec iprog rank Rb Hrank Hbnd γ). Qed.

    (** No each-step is enabled. *)
    Definition EachQuiet (γ : State) : Prop := forall n i e γ', ~ EStep γ (EEach n i e) γ'.

    Theorem each_level (γ : State) n f acc w i h e :
      IReachable K_eq_dec Σ iprog γ -> quiet K_eq_dec Σ progN γ -> EachQuiet γ ->
      fibers γ n = Some f -> life f = Active Σ acc w ->
      nth_error (ireacts Σ (iprog (fcomp f))) i = Some h ->
      visible Σ γ (ent e) <> None ->
      exists m g, fibers γ m = Some g /\ fparent g = Some n /\ fcomp g = h e /\ settled_fiber Σ progN γ m g.
    Proof.
      intros R Q EQ Hn Hl Hh Hv.
      pose proof (equiet_settled γ R Q) as S.
      destruct (memberb γ n (h e)) eqn:Hm.
      - apply (memberb_spec γ n (h e) (iwf_reachable K_eq_dec Σ iprog γ R)) in Hm as (m & g & Hg & Hq & Hc).
        exists m, g; repeat split; auto.
      - assert (G : EGuard γ n i e).
        { exists f, acc, w, h; repeat split; auto.
          intros M; apply (memberb_spec γ n (h e) (iwf_reachable K_eq_dec Σ iprog γ R)) in M; congruence. }
        destruct (guard_runs γ n i e S G) as [γ' Hs].
        exfalso; exact (EQ n i e γ' (es_each γ n i e γ' G Hs)).
    Qed.
  End Live.
End Each.
