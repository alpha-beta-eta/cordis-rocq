(** * L2 and L3 with reactions in the run (docs/properties/LOCALITY.md, L2, L3)

    [ReachState.v] proves L2 and L3 along runs of lifecycle steps.
    Here the run may also contain reactions ([OReact x i]), at any fiber,
    as in [ReachReact.v], and the reach is [ReachReact.ConeR]: the input
    fiber, the fibers fed by the handlers that fire, and what reached
    fibers feed or have as children.

    - L2, [state_frame_react]. A binding owned at [γ1] by a fiber outside
      the reach keeps its pid and its owner. A key that no component
      descending from the reach or from a fired handler declares
      ([ReachDeclR]) keeps its binding exactly, value included.
    - L3, [measure_frame_react]. A fiber outside the reach at which no
      reaction fires contributes to the termination measure exactly what
      it contributed at [γ1]. One at which a reaction fires does not: the
      reaction pushes a spawn item on its undo list, which counts in the
      measure. Reactions raise the measure, so a run with reactions is
      not paid for by any measure; L3 here says only where the measure
      stays put.

    The invariant ([SInvR]) is [ReachReact.RRInv] plus the facts of
    [ReachState.SInv], with one more: an outside fiber at which no
    reaction fires keeps its record exactly ([sr_quiet]).

    The start state is [Reach.SelfFree]: no component spawns itself, or
    (as at every reachable state) a parent is named below its child. *)

From Stdlib Require Import List Bool Lia PeanoNat.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence Dynamic Locality Reach ReachState ReachReact.
Import ListNotations.

Section ReachStateR.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation settled_fiber := (settled_fiber Σ prog).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation KeyAgree := (@KeyAgree K Σ C).
  Local Notation childflag := (@childflag K Σ C).
  Local Notation Decl := (Decl K_eq_dec Σ prog).
  Local Notation RStar := (RStar Σ prog).
  Local Notation Grown := (Grown Σ).

  Variable Kb : nat.
  Variable rank : C -> nat.

  Local Notation TInvW := (TInvW K_eq_dec Σ prog).
  Local Notation contrib := (contrib K_eq_dec Σ prog Kb rank).
  Local Notation mu := (mu K_eq_dec Σ prog Kb).

  Lemma grown_acc (f1 f : Fiber) u :
    Grown f1 f -> In u (acc_of (life f1)) -> In u (acc_of (life f)).
  Proof.
    intros (_ & _ & _ & [E|(acc & w & pre & E1 & E2 & _)]) H.
    - rewrite E; exact H.
    - rewrite E2; rewrite E1 in H; cbn in H |- *; apply in_or_app; right; exact H.
  Qed.

  Variable γ1 : State.
  Variable S0 : nat -> Prop.
  Variable Fired : nat -> nat -> Prop.

  Local Notation ConeR := (ConeR Σ prog γ1 S0 Fired).
  Local Notation InR := (InR Σ prog γ1 S0 Fired).
  Local Notation Src := (Src Σ prog γ1 S0 Fired).
  Local Notation RRInv := (RRInv K_eq_dec Σ prog γ1 S0 Fired).

  Hypothesis Ht1 : TInvW γ1.
  Hypothesis Hd1 : Decl γ1.
  Hypothesis Hout : forall n f, fibers γ1 n = Some f -> ~ ConeR n -> settled_fiber γ1 n f.
  Hypothesis Hsf1 : SelfFree Σ prog γ1.

  Local Notation q_out := (q_out K_eq_dec Σ prog γ1 S0 Fired).
  Local Notation q_new := (q_new K_eq_dec Σ prog γ1 S0 Fired).
  Local Notation q_comp := (q_comp K_eq_dec Σ prog γ1 S0 Fired).
  Local Notation q_next := (q_next K_eq_dec Σ prog γ1 S0 Fired).
  Local Notation q_t := (q_t K_eq_dec Σ prog γ1 S0 Fired).

  (** A key declared by a component descending from the reach, or from a
      handler that fires. *)
  Definition ReachDeclR (k : K) : Prop :=
    exists c0 e, Src c0 /\ RStar c0 e /\ (In k (cdeps e) \/ In k (cprovs e)).

  (** A fiber that is not outside the reach has a component descending
      from the reach or from a fired handler. *)
  Lemma stepping_src γ n fn (P : C -> Prop) :
    RRInv γ -> ~ ~ InR n -> fibers γ n = Some fn -> P (fcomp fn) ->
    ~ ~ exists c0 e, Src c0 /\ RStar c0 e /\ P e.
  Proof.
    intros R Hn Hfn HP Hneg; apply Hn; intros HZ.
    destruct (fibers γ1 n) as [f1|] eqn:Hf1.
    - destruct HZ as [HC|HN]; [|congruence].
      rewrite (q_comp γ R n fn f1 Hfn Hf1) in HP.
      apply Hneg; exists (fcomp f1), (fcomp f1); split; [left; exists n, f1; auto|].
      split; [constructor|exact HP].
    - apply (q_new γ R n fn Hfn Hf1); intros (c0 & Hs & Hst).
      apply Hneg; exists c0, (fcomp fn); auto.
  Qed.

  Record SInvR (γ : State) : Prop := {
    sr_r : RRInv γ;
    sr_decl : Decl γ;
    sr_own : forall k b1, binds γ1 k = Some b1 -> ~ InR (owner b1) -> KeyAgree γ γ1 k;
    sr_free : forall k, ~ ReachDeclR k -> binds γ k = binds γ1 k;
    sr_kid : forall m fm1 x, fibers γ1 m = Some fm1 -> parent fm1 = Some x -> ~ InR x ->
      childflag γ m = childflag γ1 m;
    sr_fresh : forall m fm, fibers γ m = Some fm -> fibers γ1 m = None -> next γ1 <= m;
    sr_quiet : forall n f1, ~ InR n -> (forall i, ~ Fired n i) -> fibers γ1 n = Some f1 ->
      fibers γ n = Some f1 }.

  Lemma srinv_init : SInvR γ1.
  Proof.
    constructor.
    - exact (rr_init K_eq_dec Σ prog γ1 S0 Fired Ht1 Hsf1).
    - exact Hd1.
    - intros; unfold Reach.KeyAgree; reflexivity.
    - intros; reflexivity.
    - intros; reflexivity.
    - intros m fm H H1; congruence.
    - intros n f1 _ _ H; exact H.
  Qed.

  Lemma srinv_lstep γ γ' n ℓ :
    SInvR γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> SInvR γ'.
  Proof.
    intros S Hin Hs; pose proof (sr_r _ S) as R.
    assert (Hn : ~ ~ InR n).
    { intros Hn; rewrite (outside_stuck K_eq_dec Σ prog γ1 S0 Fired Ht1 Hout γ n ℓ R Hn Hin) in Hs.
      discriminate. }
    destruct (lstep_present K_eq_dec Σ prog γ γ' n ℓ Hin Hs) as [fn Hfn].
    pose proof (q_t γ R) as T.
    pose proof (tw_wf _ _ _ _ T) as W.
    pose proof (tw_wf _ _ _ _ Ht1) as W1.
    destruct (lstep_effects_sf K_eq_dec Σ prog γ γ' n ℓ fn T
                (ReachReact.q_sf K_eq_dec Σ prog γ1 S0 Fired γ R) Hin Hs Hfn)
      as (E1 & E2 & E3 & E4 & E5).
    constructor.
    - exact (rr_lstep K_eq_dec Σ prog γ1 S0 Fired Ht1 Hout γ γ' n ℓ R Hin Hs).
    - exact (decl_step K_eq_dec Σ prog γ γ' ℓ W (sr_decl _ S) Hs).
    - (* bindings owned outside keep pid and owner *)
      intros k b1 Hb1 Ho; pose proof (sr_own _ S k b1 Hb1 Ho) as Ha.
      destruct (E5 k) as [H|[(b & b' & Hb & Hb' & Hp & Hq)|Hm]].
      + unfold Reach.KeyAgree; rewrite H; exact Ha.
      + unfold Reach.KeyAgree in *; rewrite Hb'; rewrite Hb in Ha; rewrite <- Ha.
        cbn [option_map]; unfold po; rewrite Hp, Hq; reflexivity.
      + exfalso; unfold Reach.KeyAgree in Ha; rewrite Hb1 in Ha.
        destruct (binds γ k) as [b|] eqn:Hb; cbn [option_map] in Ha; [|discriminate].
        unfold po in Ha; injection Ha as _ Hq.
        destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Hfo & _ & Hko & _).
        assert (Hne : owner b <> n) by (intros E; apply Hn; rewrite <- E, Hq; exact Ho).
        pose proof (wf_disjoint _ _ _ _ W (owner b) n fo fn Hne Hfo Hfn) as Hd.
        rewrite (overlaps_in K_eq_dec k _ _ (kmem_In K_eq_dec k _ Hko) (kmem_In K_eq_dec k _ Hm)) in Hd.
        discriminate.
    - (* undeclared keys keep their bindings *)
      intros k Hk; rewrite <- (sr_free _ S k Hk).
      destruct (E5 k) as [H|[(b & b' & Hb & Hb' & Hp & Hq)|Hm]]; [exact H| |].
      + destruct (value_moves K_eq_dec Σ prog γ γ' ℓ k b b' W (sr_decl _ S) Hs Hb Hb' Hp)
          as [->|(x & fx & Hx & Hl & Hdx)].
        * rewrite Hb', Hb; reflexivity.
        * exfalso.
          assert (x = n) as ->
            by (destruct Hl as [->| ->]; cbn in Hin; intuition congruence).
          rewrite Hfn in Hx; injection Hx as <-.
          apply (stepping_src γ n fn (fun e => In k (cdeps e) \/ In k (cprovs e)) R Hn Hfn).
          { destruct Hdx as [D|D]; [left|right]; exact (kmem_In K_eq_dec k _ D). }
          intros H; exact (Hk H).
      + exfalso.
        apply (stepping_src γ n fn (fun e => In k (cdeps e) \/ In k (cprovs e)) R Hn Hfn).
        { right; exact (kmem_In K_eq_dec k _ Hm). }
        intros H; exact (Hk H).
    - (* children of outside fibers keep their disposal flag *)
      intros m fm1 x Hm1 Hpar Hx; rewrite <- (sr_kid _ S m fm1 x Hm1 Hpar Hx).
      destruct (wf_parent _ _ _ _ W1 m fm1 x Hm1 Hpar) as (fq & Hq & _ & Hsp).
      destruct (q_out γ R x fq Hx Hq) as (fx & Hxγ & Hg).
      pose proof (grown_acc fq fx _ Hg Hsp) as Hsp0.
      unfold Termination.childflag.
      destruct (Nat.eq_dec m n) as [->|Hmn].
      + rewrite Hfn; destruct (fibers γ' n) as [fn'|] eqn:Hn'.
        * destruct (E3 fn' eq_refl) as [_ Hd]; rewrite Hd; reflexivity.
        * rewrite (E4 eq_refl); reflexivity.
      + destruct (fibers γ m) as [fm|] eqn:Hm.
        * destruct (E1 m fm Hmn Hm) as [H|[H Hsp']]; rewrite H; [reflexivity|exfalso].
          pose proof (tw_so _ _ _ _ T n fn m fm Hfn Hsp' Hm) as P1.
          pose proof (tw_so _ _ _ _ T x fx m fm Hxγ Hsp0 Hm) as P2.
          rewrite P1 in P2; injection P2 as E; apply Hn; rewrite E; exact Hx.
        * destruct (fibers γ' m) as [fm'|] eqn:Hm'; [|reflexivity].
          destruct (E2 m fm' Hm Hm') as [-> _]; exfalso.
          pose proof (wf_names _ _ _ _ W1 _ _ Hm1).
          pose proof (q_next γ R); lia.
    - (* names new since [γ1] are fresh *)
      intros m fm Hm' Hm1.
      destruct (fibers γ m) as [fm0|] eqn:Hm; [exact (sr_fresh _ S m fm0 Hm Hm1)|].
      destruct (E2 m fm Hm Hm') as [-> _]; pose proof (q_next γ R); lia.
    - (* outside fibers without reactions keep their record *)
      intros x f1 Hx Hfx Hx1.
      pose proof (sr_quiet _ S x f1 Hx Hfx Hx1) as Hxγ.
      assert (Hxn : x <> n) by (intros ->; exact (Hn Hx)).
      destruct (E1 x f1 Hxn Hxγ) as [H|[H Hsp]]; [exact H|exfalso].
      pose proof (tw_so _ _ _ _ T n fn x f1 Hfn Hsp Hxγ) as Hpar.
      apply Hn; intros [HC|HN].
      + apply Hx; left; exact (cr_child Σ prog γ1 S0 Fired x n f1 Hx1 Hpar HC).
      + destruct (wf_parent _ _ _ _ W1 x f1 n Hx1 Hpar) as (fq & Hq & _); congruence.
  Qed.

  Lemma srinv_react γ γ' x i :
    SInvR γ -> Fired x i -> step γ (OReact x i) = Some γ' -> SInvR γ'.
  Proof.
    intros S Hfi Hs; pose proof (sr_r _ S) as R.
    pose proof (tw_wf _ _ _ _ Ht1) as W1.
    pose proof (tw_wf _ _ _ _ (q_t γ R)) as W.
    destruct (react_shape K_eq_dec Σ prog γ γ' x i (q_t γ R) Hs)
      as (f & acc & w & c & Hf & Hl & Hc & Hxm & Hx' & Hnew & Hoth & Hb & Hnx).
    assert (Old : forall m fm1, fibers γ1 m = Some fm1 -> m <> next γ).
    { intros m fm1 Hm1 ->; pose proof (wf_names _ _ _ _ W1 _ _ Hm1); pose proof (q_next γ R); lia. }
    constructor.
    - exact (rr_react K_eq_dec Σ prog γ1 S0 Fired Ht1 γ γ' x i R Hfi Hs).
    - exact (decl_step K_eq_dec Σ prog γ γ' _ W (sr_decl _ S) Hs).
    - intros k b1 Hb1 Ho; unfold Reach.KeyAgree; rewrite Hb; exact (sr_own _ S k b1 Hb1 Ho).
    - intros k Hk; rewrite Hb; exact (sr_free _ S k Hk).
    - intros m fm1 y Hm1 Hpar Hy; rewrite <- (sr_kid _ S m fm1 y Hm1 Hpar Hy).
      unfold Termination.childflag.
      destruct (Nat.eq_dec m x) as [->|Hmx]; [rewrite Hx', Hf; reflexivity|].
      rewrite (Hoth m Hmx (Old m fm1 Hm1)); reflexivity.
    - intros m fm Hm' Hm1.
      destruct (Nat.eq_dec m (next γ)) as [->|Hmn]; [exact (q_next γ R)|].
      destruct (Nat.eq_dec m x) as [->|Hmx]; [exact (sr_fresh _ S x f Hf Hm1)|].
      rewrite (Hoth m Hmx Hmn) in Hm'; exact (sr_fresh _ S m fm Hm' Hm1).
    - intros y f1 Hy Hfy Hy1.
      assert (Hyx : y <> x) by (intros ->; exact (Hfy i Hfi)).
      rewrite (Hoth y Hyx (Old y f1 Hy1)); exact (sr_quiet _ S y f1 Hy Hfy Hy1).
  Qed.

  Lemma srinv_run ls γ γ' :
    (forall ℓ, In ℓ ls -> RLabel Fired ℓ) -> run_labels K_eq_dec Σ prog γ ls = Some γ' ->
    SInvR γ -> SInvR γ'.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ Hl Hr S; cbn [run_labels] in Hr.
    - injection Hr as <-; exact S.
    - destruct (step γ ℓ) as [γa|] eqn:Hs; [|discriminate].
      apply (IH γa); [intros ℓ' H; apply Hl; right; exact H|exact Hr|].
      destruct (Hl ℓ (or_introl eq_refl)) as [(n & Hin)|(x & i & -> & Hfi)].
      + exact (srinv_lstep γ γa n ℓ S Hin Hs).
      + exact (srinv_react γ γa x i S Hfi Hs).
  Qed.

  (** L2 with reactions, from [γ1]. *)
  Theorem state_frame_react ls γ :
    (forall ℓ, In ℓ ls -> RLabel Fired ℓ) -> run_labels K_eq_dec Σ prog γ1 ls = Some γ ->
    (forall k b1, binds γ1 k = Some b1 -> ~ InR (owner b1) -> KeyAgree γ γ1 k) /\
    (forall k, ~ ReachDeclR k -> binds γ k = binds γ1 k).
  Proof.
    intros Hl Hr; pose proof (srinv_run ls γ1 γ Hl Hr srinv_init) as S.
    split; [exact (sr_own _ S)|exact (sr_free _ S)].
  Qed.

  Lemma mu_keep_react γ x f :
    SInvR γ -> ~ InR x -> fibers γ1 x = Some f -> mu γ x f = mu γ1 x f.
  Proof.
    intros S Hx Hf; pose proof (sr_r _ S) as R.
    pose proof (target_keep K_eq_dec Σ prog γ1 S0 Fired Ht1 γ x f R Hx Hf) as Ht.
    assert (Hw : forall l, (forall m, In (USpawn Σ m) l -> In (USpawn Σ m) (acc_of (life f))) ->
               Wt Σ γ l = Wt Σ γ1 l).
    { intros l Hl; apply Wt_ext; intros m Hm; specialize (Hl m Hm).
      destruct (fibers γ1 m) as [fm1|] eqn:Hm1.
      - exact (sr_kid _ S m fm1 x Hm1 (tw_so _ _ _ _ Ht1 x f m fm1 Hf Hl Hm1) Hx).
      - pose proof (wf_spawn_lt _ _ _ _ (tw_wf _ _ _ _ Ht1) x f m Hf Hl).
        unfold Termination.childflag; rewrite Hm1.
        destruct (fibers γ m) as [fm|] eqn:Hm'; [|reflexivity].
        pose proof (sr_fresh _ S m fm Hm' Hm1); lia. }
    unfold Termination.mu, Calculus.target_is, Termination.muU; rewrite Ht.
    destruct (life f) as [[e|]|P acc w|acc w|acc w z] eqn:Hl; try reflexivity;
      (rewrite (Hw acc) by (intros m Hm; exact Hm); reflexivity).
  Qed.

  (** L3 with reactions, from [γ1]: outside the reach, a fiber at which
      no reaction fires keeps its part of the termination measure. *)
  Theorem measure_frame_react ls γ x r :
    (forall ℓ, In ℓ ls -> RLabel Fired ℓ) -> run_labels K_eq_dec Σ prog γ1 ls = Some γ ->
    ~ InR x -> (forall i, ~ Fired x i) -> contrib γ r x = contrib γ1 r x.
  Proof.
    intros Hl Hr Hx Hfx; pose proof (srinv_run ls γ1 γ Hl Hr srinv_init) as S.
    unfold Termination.contrib.
    destruct (fibers γ1 x) as [f|] eqn:Hf; [|exfalso; apply Hx; right; exact Hf].
    rewrite (sr_quiet _ S x f Hx Hfx Hf), (mu_keep_react γ x f S Hx Hf); reflexivity.
  Qed.
End ReachStateR.

Section InputR.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).
  Variable Kb : nat.
  Variable rank : C -> nat.

  (** L2 and L3 after one input at a settled state, then any run of
      lifecycle steps and reactions. *)
  Theorem reach_L2_L3_react γ0 ℓ n0 γ1 ls γ :
    TInvW K_eq_dec Σ prog γ0 -> SelfFree Σ prog γ0 -> Decl K_eq_dec Σ prog γ0 -> settled Σ prog γ0 ->
    InputAt Σ γ0 ℓ n0 -> step K_eq_dec Σ prog γ0 ℓ = Some γ1 ->
    ReactRun ls -> run_labels K_eq_dec Σ prog γ1 ls = Some γ ->
    (forall k b1, binds Σ γ1 k = Some b1 -> ~ InR Σ prog γ1 (eq n0) (FiredIn ls) (owner Σ b1) ->
       KeyAgree Σ γ γ1 k) /\
    (forall k, ~ ReachDeclR Σ prog γ1 (eq n0) (FiredIn ls) k -> binds Σ γ k = binds Σ γ1 k) /\
    (forall x r, ~ InR Σ prog γ1 (eq n0) (FiredIn ls) x -> (forall i, ~ FiredIn ls x i) ->
       contrib K_eq_dec Σ prog Kb rank γ r x = contrib K_eq_dec Σ prog Kb rank γ1 r x).
  Proof.
    intros Ht0 P0 Hd0 Hset Hi Hs Hl Hr.
    pose proof (tinvw_step K_eq_dec Σ prog γ0 γ1 ℓ Ht0 Hs) as Ht1.
    pose proof (decl_step K_eq_dec Σ prog γ0 γ1 ℓ (tw_wf _ _ _ _ Ht0) Hd0 Hs) as Hd1.
    pose proof (selffree_step K_eq_dec Σ prog γ0 γ1 ℓ Ht0 P0 Hs) as Hsf1.
    assert (Hout : forall x f, fibers Σ γ1 x = Some f -> ~ ConeR Σ prog γ1 (eq n0) (FiredIn ls) x ->
                     settled_fiber Σ prog γ1 x f).
    { intros x f Hx Hc; apply (input_out K_eq_dec Σ prog γ0 ℓ n0 γ1 Ht0 Hset Hi Hs x f Hx).
      intros H; exact (Hc (cone_react Σ prog γ1 n0 _ x H)). }
    pose proof (react_run_r ls Hl) as HL.
    destruct (state_frame_react K_eq_dec Σ prog γ1 (eq n0) (FiredIn ls) Ht1 Hd1 Hout Hsf1 ls γ HL Hr)
      as [A B].
    split; [exact A|split; [exact B|]].
    intros x r Hx Hfx.
    exact (measure_frame_react K_eq_dec Σ prog Kb rank γ1 (eq n0) (FiredIn ls) Ht1 Hd1 Hout Hsf1
             ls γ x r HL Hr Hx Hfx).
  Qed.

End InputR.
