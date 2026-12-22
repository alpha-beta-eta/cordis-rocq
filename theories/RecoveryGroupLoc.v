(** * Recovery for a group of fibers, asked only where the group reaches

    [RecoveryGroup.v] withdraws a group [inN] of fibers under the global
    hypotheses of [Recovery.v]; [RecoveryLoc.v] withdraws one fiber [n]
    and asks the service only about the keys [n]'s component may operate
    on. Here both at once: a group, asked only where the group reaches.

    Let [cg] be a decidable set of components holding the component of
    every fiber of the group ([GI], carried along the execution as in
    [RecoveryLoc.v]), and [kn] a decidable set of keys holding every key
    at which a component of [cg] may operate ([Hkn]). Then it is enough
    that
    - every operation any component may perform at a key of [kn] is well
      behaved ([HwbL], as in [RecoveryLoc.v]);
    - an operation of a component of [cg] at a key is revert-independent
      of the operations at that key of every component whose provided
      keys are disjoint from its own, except when the first declares the
      key and the other provides it ([HindG]: [RecoveryLoc.HindL] for
      every component of [cg]).

    The conclusion is that of [RecoveryGroup.v] together with that of
    [RecoveryLoc.v]: once no fiber of the group holds a pending operation,
    the store agrees up to ≃ with the shadow store that skipped every
    operation and undo of the group, and equals it outside [kn].

    The invariant and its step lemma are [RecoveryGroup.RNL] and
    [RecoveryGroup.RNL_step_at]. What is new here is only the supplier:
    the pending inverses of a group fiber [m] commute with a foreign
    operation or undo by [RecoveryLoc]'s per-fiber lemmas, taken with
    [n := m] and [cn] the component of [m] ([shift_gl], [comm_gl]).
    Distinct fibers of the group are foreign to each other, so their
    inverses commute by the same lemmas. With the group a single fiber
    [n] and [cg] holding only its component, the hypotheses are those of
    [RecoveryLoc.v]. *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses.
From Cordis Require Import Prelude Service Calculus Preservation Recovery.
From Cordis Require RecoveryDep RecoveryGroup RecoveryLoc.
Import ListNotations.

Section GroupLoc.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation S := (St Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation pid := (pid Σ).
  Local Notation bst := (bst Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation Prov := (Prov Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation OpAt := (OpAt Σ).
  Local Notation LoadFree := (RecoveryDep.LoadFree Σ).
  Local Notation pacc := (pacc Σ).
  Local Notation pend_list := (pend_list K_eq_dec Σ).
  Local Notation store := (store Σ).
  Local Notation Store := (Store Σ).
  Local Notation Along := (RecoveryLoc.Along K_eq_dec Σ prog).

  Variable inN : nat -> bool.
  Variable cg : C -> bool.
  Variable kn : K -> bool.

  Local Notation RNL := (RecoveryGroup.RNL K_eq_dec Σ inN kn).
  Local Notation shadowN := (RecoveryGroup.shadowN K_eq_dec Σ inN).
  Local Notation shadowN_run := (RecoveryGroup.shadowN_run K_eq_dec Σ prog inN).
  Local Notation no_pendingN := (RecoveryGroup.no_pendingN K_eq_dec Σ inN).

  (** [kn] holds every key at which a component of [cg] may operate. *)
  Hypothesis Hkn : forall c k a, cg c = true -> OpAt k a (cbody c) -> kn k = true.
  Hypothesis HwbL : forall k a t c, kn k = true -> OpAt k a (cbody c) -> WellBehaved (Σ := Σ) a t.
  Hypothesis HindG : forall k a b ta tb c c',
    cg c = true -> OpAt k a (cbody c) -> OpAt k b (cbody c') ->
    (forall k', In k' (cprovs c) -> ~ In k' (cprovs c')) ->
    ~ (In k (cdeps c) /\ In k (cprovs c')) -> ta <> tb ->
    RevertIndep (Σ := Σ) a ta b tb.

  (** Every fiber of the group, when present, is of a component of [cg]. *)
  Definition GI (γ : State) : Prop :=
    forall m fm, inN m = true -> fibers γ m = Some fm -> cg (fcomp fm) = true.

  Lemma gop_gi (γ : State) : GI γ -> RecoveryGroup.GOp Σ prog inN kn γ.
  Proof. intros HG m fm k a Hm Hf Ha; exact (Hkn _ k a (HG m fm Hm Hf) Ha). Qed.

  (** The per-fiber hypotheses of [RecoveryLoc.v] for a fiber [m] of the
      group, present as [fm]. *)
  Lemma ci_of (γ : State) m fm : fibers γ m = Some fm -> RecoveryLoc.CI Σ m (fcomp fm) γ.
  Proof. intros Hf fn Hn; rewrite Hf in Hn; injection Hn as <-; reflexivity. Qed.

  (** ** The supplier *)
  Lemma shift_gl (γ : State) :
    WF γ -> Prov γ -> GI γ -> LoadFree γ -> RecoveryGroup.ShiftAtNL K_eq_dec Σ prog inN kn γ.
  Proof.
    intros W PV HG LF x f k a κ acc w b G Hx Hl Hxn Hob _ HT.
    apply shifted_all.
    intros g Hin; apply in_map_iff in Hin as [[m g0] [<- Hin]]; cbn [snd].
    destruct (RecoveryGroup.tagged_good K_eq_dec Σ inN γ k (pid b) G m g0 HT Hin) as [Hm Hin'].
    destruct (pend_good K_eq_dec Σ prog m γ k (pid b) g0 PV Hin') as (fm & _ & _ & Hfm & _).
    assert (Hxm : x <> m) by (intros ->; congruence).
    pose proof (HG m fm Hm Hfm) as Hc.
    exact (RecoveryLoc.pend_shift_loc K_eq_dec Σ prog m (fcomp fm) kn
             (fun k a => Hkn _ k a Hc) HwbL (fun k a b ta tb c' => HindG k a b ta tb _ c' Hc)
             γ x f k a κ acc w b W PV (ci_of γ m fm Hfm) LF Hx Hl Hxm Hob g0 Hin').
  Qed.

  Lemma comm_gl (γ : State) :
    WF γ -> Prov γ -> GI γ -> RecoveryGroup.CommAtNL K_eq_dec Σ inN kn γ.
  Proof.
    intros W PV HG x f k t h acc w z b pre post Hx Hl Hh Hb _ HT Hpre _.
    apply commute_all.
    intros g Hin; apply in_map_iff in Hin as [[m g0] [<- Hin]]; cbn [snd].
    assert (Hxm : x <> m) by exact (fun E => Hpre (m, g0) Hin (eq_sym E)).
    assert (HinG : In (m, g0) (pre ++ post)) by (apply in_or_app; left; exact Hin).
    destruct (RecoveryGroup.tagged_good K_eq_dec Σ inN γ k (pid b) _ m g0 HT HinG) as [Hm Hin'].
    destruct (pend_good K_eq_dec Σ prog m γ k (pid b) g0 PV Hin') as (fm & _ & _ & Hfm & _).
    pose proof (HG m fm Hm Hfm) as Hc.
    exact (RecoveryLoc.pend_commute_loc K_eq_dec Σ prog m (fcomp fm) kn
             (fun k a => Hkn _ k a Hc) HwbL (fun k a b ta tb c' => HindG k a b ta tb _ c' Hc)
             γ x f k (pid b) t h acc w z W PV (ci_of γ m fm Hfm) Hx Hl Hxm Hh
             (ex_intro _ b (conj Hb eq_refl)) g0 Hin').
  Qed.

  Theorem RNL_step_gl (γ γ' : State) ℓ σ :
    WF γ -> Prov γ -> GI γ -> LoadFree γ -> RNL γ σ -> step γ ℓ = Some γ' ->
    RNL γ' (shadowN (event K_eq_dec Σ prog γ ℓ) σ).
  Proof.
    intros W PV HG LF HR H.
    exact (RecoveryGroup.RNL_step_at K_eq_dec Σ prog inN kn HwbL γ γ' ℓ σ W PV
             (gop_gi γ HG) (shift_gl γ W PV HG LF) (comm_gl γ W PV HG) HR H).
  Qed.

  (** ** Executions *)
  Theorem recovery_gl (γ : State) ls σ γ' σ' :
    WF γ -> Prov γ -> LoadFree γ -> RNL γ σ -> Along GI γ ls ->
    shadowN_run γ ls σ = Some (γ', σ') ->
    WF γ' /\ Prov γ' /\ LoadFree γ' /\ RNL γ' σ'.
  Proof.
    revert γ σ; induction ls as [|ℓ ls IH]; cbn; intros γ σ W PV LF HR [HG HA] H.
    - injection H as <- <-; auto.
    - destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      apply (IH γ1 _ (preservation K_eq_dec Σ prog γ γ1 ℓ W Hs)
                (prov_step K_eq_dec Σ prog γ γ1 ℓ W PV Hs)
                (RecoveryDep.loadfree_step K_eq_dec Σ prog γ γ1 ℓ W LF Hs)
                (RNL_step_gl γ γ1 ℓ σ W PV HG LF HR Hs) HA H).
  Qed.

  Lemma RNL_store (γ : State) : no_pendingN γ -> RNL γ (store γ).
  Proof.
    intros H; split; [exact (RecoveryGroup.RN_store K_eq_dec Σ inN γ H) | intros k _; reflexivity].
  Qed.

  (** Key by key, with nothing asked of the end state: the two stores
      bind the same keys, agree up to ≃ at a key where no fiber of the
      group holds a pending inverse, and are equal outside [kn]. *)
  Theorem recovery_key_gl (γ0 γ : State) ls (σ : Store) :
    WF γ0 -> Prov γ0 -> LoadFree γ0 -> no_pendingN γ0 -> Along GI γ0 ls ->
    shadowN_run γ0 ls (store γ0) = Some (γ, σ) ->
    forall k, match binds γ k, σ k with
              | Some b, Some s =>
                  (forall m, inN m = true -> pend_list k (pid b) (pacc γ m) = []) -> bst b ≃ s
              | None, None => True
              | _, _ => False
              end /\
              (kn k = false -> σ k = store γ k).
  Proof.
    intros W PV LF H0 HA Hrun k.
    destruct (recovery_gl γ0 ls (store γ0) γ σ W PV LF (RNL_store γ0 H0) HA Hrun)
      as (_ & _ & _ & HR & O).
    exact (conj (RecoveryGroup.RN_key K_eq_dec Σ inN γ σ HR k) (O k)).
  Qed.

  (** Once no fiber of the group holds anything pending, everywhere. *)
  Theorem recovery_exact_gl (γ0 γ : State) ls (σ : Store) :
    WF γ0 -> Prov γ0 -> LoadFree γ0 -> no_pendingN γ0 -> Along GI γ0 ls ->
    shadowN_run γ0 ls (store γ0) = Some (γ, σ) -> no_pendingN γ ->
    forall k, match binds γ k, σ k with
              | Some b, Some s => bst b ≃ s
              | None, None => True
              | _, _ => False
              end /\
              (kn k = false -> σ k = store γ k).
  Proof.
    intros W PV LF H0 HA Hrun H1 k.
    destruct (recovery_key_gl γ0 γ ls σ W PV LF H0 HA Hrun k) as [Hk E]; split; [|exact E].
    destruct (binds γ k) as [b|], (σ k); try exact Hk.
    apply Hk; intros m Hm; exact (H1 m k (pid b) Hm).
  Qed.

  (** From the initial state: whenever no fiber of the group is
      installed, the store is, up to ≃, what the fibers outside the group
      alone produce, and exactly that outside [kn]. *)
  Corollary recovery_gl_from_init ls (γ : State) σ :
    shadowN_run (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
    Along GI (@init K Σ C) ls ->
    (forall m, inN m = true ->
       match fibers γ m with Some f => is_installed Σ (life f) = false | None => True end) ->
    forall k, match binds γ k, σ k with
              | Some b, Some s => bst b ≃ s
              | None, None => True
              | _, _ => False
              end /\
              (kn k = false -> σ k = store γ k).
  Proof.
    intros Hrun HA Hn.
    apply (recovery_exact_gl (@init K Σ C) γ ls σ).
    - exact (wf_init K_eq_dec Σ prog).
    - exact (prov_init Σ prog).
    - exact (RecoveryDep.loadfree_init Σ).
    - intros m k p _; reflexivity.
    - exact HA.
    - exact Hrun.
    - apply RecoveryGroup.no_pendingN_inactive; exact Hn.
  Qed.

  (** ** Where [GI] comes from

      [GI] along an execution follows from [RecoveryLoc.CI] along it for
      each fiber of the group, with a component of [cg]; for one fiber,
      [RecoveryLoc.along_seen] gives that as soon as the fiber was present
      with that component at some point of the execution, and
      [RecoveryLoc.along_absent] when it never appears. *)
  Lemma along_gi (γ : State) ls :
    (forall m, inN m = true -> exists cm, cg cm = true /\ Along (RecoveryLoc.CI Σ m cm) γ ls) ->
    Along GI γ ls.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ H.
    - split; [|exact I].
      intros m fm Hm Hf; destruct (H m Hm) as (cm & Hc & HC & _).
      rewrite (HC fm Hf); exact Hc.
    - split.
      + intros m fm Hm Hf; destruct (H m Hm) as (cm & Hc & HC & _).
        rewrite (HC fm Hf); exact Hc.
      + cbn; destruct (step γ ℓ) as [γ1|] eqn:Hs; [|exact I].
        apply IH; intros m Hm; destruct (H m Hm) as (cm & Hc & _ & HA).
        exists cm; split; [exact Hc|]; cbn in HA; rewrite Hs in HA; exact HA.
  Qed.
End GroupLoc.
