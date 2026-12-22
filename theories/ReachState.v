(** * What else stays outside the reach (docs/properties/LOCALITY.md, L2, L3)

    [Reach.v] shows that fibers outside the reach of an input keep their
    records along every lifecycle run from the state [γ1] after the
    input. Here the same run keeps two more things outside the reach.

    - L2, [owner_frame]. A binding owned at [γ1] by a fiber outside the
      reach keeps its pid and its owner.
    - L2, [free_frame]. A key that no reached component, nor any
      component one may spawn, declares (as a dependency or a provision,
      [ReachDecl]) keeps its binding exactly, value included. Read the
      other way, a binding changes only through a step of a fiber whose
      component descends from the reach and declares the key. This part
      alone needs [Decl] of the start, to follow values
      ([Dynamic.value_moves]).
    - L3, [measure_frame]. Each fiber outside the reach contributes to
      the termination measure ([Termination.contrib]) exactly what it
      contributed at [γ1]. Every lifecycle step lowers that measure
      ([Termination.phi_drop]) at the rank of the stepping fiber, and
      the stepping fiber is in the reach. So the length of the run is
      paid for by the reach alone. The formalization's measure is
      lexicographic over ranks, not a number of steps; a numeric bound
      paid by the reach alone is [ReachCost.reach_L3_bound], a per-fiber
      one is [ReachFiber.fiber_bound].

    One invariant carries the owners and L3 ([SInv]): [Reach.RInv], plus
    facts about owners, children of outside fibers and fresh names. The
    undeclared keys ride on top of it, with [Decl] ([FInv]). [reach_L2_L3]
    gathers the three after one input at a settled state.

    The start state is [Reach.SelfFree]: no component spawns itself, or
    (as at every reachable state) a parent is named below its child. *)

From Stdlib Require Import List Bool Lia PeanoNat.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence Dynamic Locality Reach.
Import ListNotations.

Section ReachState.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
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
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation LRun := (LRun K_eq_dec Σ prog).
  Local Notation SpawnStar := (SpawnStar Σ prog).
  Local Notation KeyAgree := (@KeyAgree K Σ C).
  Local Notation childflag := (@childflag K Σ C).
  Local Notation Decl := (Decl K_eq_dec Σ prog).

  Variable Kb : nat.
  Variable rank : C -> nat.

  Local Notation TInvW := (TInvW K_eq_dec Σ prog).
  Local Notation contrib := (contrib K_eq_dec Σ prog Kb rank).
  Local Notation mu := (mu K_eq_dec Σ prog Kb).

  Lemma overlaps_in k l1 l2 : In k l1 -> In k l2 -> overlaps K_eq_dec l1 l2 = true.
  Proof.
    intros H1 H2; unfold overlaps; apply existsb_exists; exists k; split; [exact H1|].
    exact (In_kmem K_eq_dec k l2 H2).
  Qed.

  Variable γ1 : State.
  Variable Seed : nat -> Prop.

  Local Notation ConeN := (ConeN Σ prog γ1 Seed).
  Local Notation InZ := (InZ Σ prog γ1 Seed).
  Local Notation RInv := (RInv K_eq_dec Σ prog γ1 Seed).

  Hypothesis Ht1 : TInvW γ1.
  Hypothesis Hout : forall n f, fibers γ1 n = Some f -> ~ ConeN n -> settled_fiber γ1 n f.
  Hypothesis Hsf1 : SelfFree Σ prog γ1.

  Lemma lstep_inz γ γ' n ℓ :
    RInv γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> ~ ~ InZ n.
  Proof.
    intros R Hin Hs Hn.
    rewrite (outside_stuck K_eq_dec Σ prog γ1 Seed Ht1 Hout γ n ℓ R Hn Hin) in Hs.
    discriminate.
  Qed.

  (** The component of a stepping fiber descends, through spawns, from a
      fiber in the reach. *)
  Lemma stepping_from_cone γ n fn (P : C -> Prop) :
    RInv γ -> ~ ~ InZ n -> fibers γ n = Some fn -> P (fcomp fn) ->
    ~ ~ exists m0 f0 e, ConeN m0 /\ fibers γ1 m0 = Some f0 /\ SpawnStar (fcomp f0) e /\ P e.
  Proof.
    intros R Hn Hfn HP Hneg; apply Hn; intros HZ.
    destruct (fibers γ1 n) as [f1|] eqn:Hf1.
    - destruct HZ as [HC|HN]; [|congruence].
      apply Hneg; exists n, f1, (fcomp fn).
      split; [exact HC|split; [exact Hf1|split; [|exact HP]]].
      rewrite (r_comp _ _ _ _ _ _ R n fn f1 Hfn Hf1); constructor.
    - apply (r_new _ _ _ _ _ _ R n fn Hfn Hf1); intros (m0 & f0 & HC & Hf0 & Hss).
      apply Hneg; exists m0, f0, (fcomp fn); auto.
  Qed.

  (** A key declared by a component that descends from the reach. *)
  Definition ReachDecl (k : K) : Prop :=
    exists m0 f0 e, ConeN m0 /\ fibers γ1 m0 = Some f0 /\ SpawnStar (fcomp f0) e /\
      (In k (cdeps e) \/ In k (cprovs e)).

  Record SInv (γ : State) : Prop := {
    s_r : RInv γ;
    s_own : forall k b1, binds γ1 k = Some b1 -> ~ InZ (owner b1) -> KeyAgree γ γ1 k;
    s_kid : forall m fm1 x, fibers γ1 m = Some fm1 -> parent fm1 = Some x -> ~ InZ x ->
      childflag γ m = childflag γ1 m;
    s_fresh : forall m fm, fibers γ m = Some fm -> fibers γ1 m = None -> next γ1 <= m;
    s_sf : SelfFree Σ prog γ }.

  Lemma sinv_init : SInv γ1.
  Proof.
    constructor.
    - exact (rinv_init K_eq_dec Σ prog γ1 Seed Ht1).
    - intros; unfold Reach.KeyAgree; reflexivity.
    - intros; reflexivity.
    - intros m fm H H1; congruence.
    - exact Hsf1.
  Qed.

  Lemma sinv_step γ γ' n ℓ :
    SInv γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> SInv γ'.
  Proof.
    intros S Hin Hs; pose proof (s_r _ S) as R.
    pose proof (lstep_inz γ γ' n ℓ R Hin Hs) as Hn.
    destruct (lstep_present K_eq_dec Σ prog γ γ' n ℓ Hin Hs) as [fn Hfn].
    pose proof (r_t _ _ _ _ _ _ R) as T.
    pose proof (tw_wf _ _ _ _ T) as W.
    pose proof (lstep_effects_sf K_eq_dec Σ prog γ γ' n ℓ fn T (s_sf _ S) Hin Hs Hfn) as EF.
    destruct EF as (E1 & E2 & E3 & E4 & E5).
    constructor.
    - exact (reach_step_eff K_eq_dec Σ prog γ1 Seed Ht1 Hout γ γ' n ℓ fn R Hin Hs Hfn
               (lstep_effects_sf K_eq_dec Σ prog γ γ' n ℓ fn T (s_sf _ S) Hin Hs Hfn)).
    - (* bindings owned outside keep pid and owner *)
      intros k b1 Hb1 Ho; pose proof (s_own _ S k b1 Hb1 Ho) as Ha.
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
        rewrite (overlaps_in k _ _ (kmem_In K_eq_dec k _ Hko) (kmem_In K_eq_dec k _ Hm)) in Hd.
        discriminate.
    - (* children of outside fibers keep their disposal flag *)
      intros m fm1 x Hm1 Hpar Hx; rewrite <- (s_kid _ S m fm1 x Hm1 Hpar Hx).
      destruct (wf_parent _ _ _ _ (tw_wf _ _ _ _ Ht1) m fm1 x Hm1 Hpar) as (fq & Hq & _ & Hsp).
      assert (Hxγ : fibers γ x = Some fq) by (rewrite (r_out _ _ _ _ _ _ R x Hx); exact Hq).
      unfold Termination.childflag.
      destruct (Nat.eq_dec m n) as [->|Hmn].
      + rewrite Hfn; destruct (fibers γ' n) as [fn'|] eqn:Hn'.
        * destruct (E3 fn' eq_refl) as [_ Hd]; rewrite Hd; reflexivity.
        * rewrite (E4 eq_refl); reflexivity.
      + destruct (fibers γ m) as [fm|] eqn:Hm.
        * destruct (E1 m fm Hmn Hm) as [H|[H Hsp']]; rewrite H; [reflexivity|exfalso].
          pose proof (tw_so _ _ _ _ T n fn m fm Hfn Hsp' Hm) as P1.
          pose proof (tw_so _ _ _ _ T x fq m fm Hxγ Hsp Hm) as P2.
          rewrite P1 in P2; injection P2 as E; apply Hn; rewrite E; exact Hx.
        * destruct (fibers γ' m) as [fm'|] eqn:Hm'; [|reflexivity].
          destruct (E2 m fm' Hm Hm') as [-> _]; exfalso.
          pose proof (wf_names _ _ _ _ (tw_wf _ _ _ _ Ht1) _ _ Hm1).
          pose proof (r_next _ _ _ _ _ _ R); lia.
    - (* names new since [γ1] are fresh *)
      intros m fm Hm' Hm1.
      destruct (fibers γ m) as [fm0|] eqn:Hm; [exact (s_fresh _ S m fm0 Hm Hm1)|].
      destruct (E2 m fm Hm Hm') as [-> _]; pose proof (r_next _ _ _ _ _ _ R); lia.
    - exact (selffree_step K_eq_dec Σ prog γ γ' ℓ T (s_sf _ S) Hs).
  Qed.

  Lemma sinv_run γ γ' : LRun γ γ' -> SInv γ -> SInv γ'.
  Proof.
    induction 1 as [γ|γ ℓ γa γb [n Hin] Hs _ IH]; intros S; [exact S|].
    exact (IH (sinv_step γ γa n ℓ S Hin Hs)).
  Qed.

  (** L2, owners, from [γ1]. *)
  Theorem owner_frame γ :
    LRun γ1 γ -> forall k b1, binds γ1 k = Some b1 -> ~ InZ (owner b1) -> KeyAgree γ γ1 k.
  Proof. intros Hr; exact (s_own _ (sinv_run γ1 γ Hr sinv_init)). Qed.

  (** A key no reached component declares keeps its binding, value
      included. Following the value needs [Decl] ([Dynamic.value_moves]),
      which every step keeps. *)
  Definition FInv (γ : State) : Prop :=
    Decl γ /\ forall k, ~ ReachDecl k -> binds γ k = binds γ1 k.

  Lemma finv_step γ γ' n ℓ :
    SInv γ -> FInv γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> FInv γ'.
  Proof.
    intros S [Dc F] Hin Hs; pose proof (s_r _ S) as R.
    pose proof (lstep_inz γ γ' n ℓ R Hin Hs) as Hn.
    destruct (lstep_present K_eq_dec Σ prog γ γ' n ℓ Hin Hs) as [fn Hfn].
    pose proof (r_t _ _ _ _ _ _ R) as T.
    pose proof (tw_wf _ _ _ _ T) as W.
    destruct (lstep_effects_sf K_eq_dec Σ prog γ γ' n ℓ fn T (s_sf _ S) Hin Hs Hfn)
      as (E1 & E2 & E3 & E4 & E5).
    split; [exact (decl_step K_eq_dec Σ prog γ γ' ℓ W Dc Hs)|].
    intros k Hk; rewrite <- (F k Hk).
    destruct (E5 k) as [H|[(b & b' & Hb & Hb' & Hp & Hq)|Hm]]; [exact H| |].
    + destruct (value_moves K_eq_dec Σ prog γ γ' ℓ k b b' W Dc Hs Hb Hb' Hp)
        as [->|(x & fx & Hx & Hl & Hdx)].
      * rewrite Hb', Hb; reflexivity.
      * exfalso.
        assert (x = n) as ->
          by (destruct Hl as [->| ->]; cbn in Hin; intuition congruence).
        rewrite Hfn in Hx; injection Hx as <-.
        apply (stepping_from_cone γ n fn (fun e => In k (cdeps e) \/ In k (cprovs e)) R Hn Hfn).
        { destruct Hdx as [D|D]; [left|right]; exact (kmem_In K_eq_dec k _ D). }
        intros H; exact (Hk H).
    + exfalso.
      apply (stepping_from_cone γ n fn (fun e => In k (cdeps e) \/ In k (cprovs e)) R Hn Hfn).
      { right; exact (kmem_In K_eq_dec k _ Hm). }
      intros H; exact (Hk H).
  Qed.

  Lemma finv_run γ γ' : LRun γ γ' -> SInv γ -> FInv γ -> FInv γ'.
  Proof.
    induction 1 as [γ|γ ℓ γa γb [n Hin] Hs _ IH]; intros S F; [exact F|].
    exact (IH (sinv_step γ γa n ℓ S Hin Hs) (finv_step γ γa n ℓ S F Hin Hs)).
  Qed.

  (** L2, undeclared keys, from [γ1]. *)
  Theorem free_frame γ :
    Decl γ1 -> LRun γ1 γ -> forall k, ~ ReachDecl k -> binds γ k = binds γ1 k.
  Proof.
    intros D Hr; exact (proj2 (finv_run γ1 γ Hr sinv_init (conj D (fun _ _ => eq_refl)))).
  Qed.

  Lemma mu_keep γ x f :
    SInv γ -> ~ InZ x -> fibers γ1 x = Some f -> mu γ x f = mu γ1 x f.
  Proof.
    intros S Hx Hf; pose proof (s_r _ S) as R.
    pose proof (target_keep K_eq_dec Σ prog γ1 Seed Ht1 γ x f R Hx Hf) as Ht.
    assert (Hw : forall l, (forall m, In (USpawn Σ m) l -> In (USpawn Σ m) (acc_of (life f))) ->
               Wt Σ γ l = Wt Σ γ1 l).
    { intros l Hl; apply Wt_ext; intros m Hm; specialize (Hl m Hm).
      destruct (fibers γ1 m) as [fm1|] eqn:Hm1.
      - exact (s_kid _ S m fm1 x Hm1 (tw_so _ _ _ _ Ht1 x f m fm1 Hf Hl Hm1) Hx).
      - pose proof (wf_spawn_lt _ _ _ _ (tw_wf _ _ _ _ Ht1) x f m Hf Hl).
        unfold Termination.childflag; rewrite Hm1.
        destruct (fibers γ m) as [fm|] eqn:Hm'; [|reflexivity].
        pose proof (s_fresh _ S m fm Hm' Hm1); lia. }
    unfold Termination.mu, Calculus.target_is, Termination.muU; rewrite Ht.
    destruct (life f) as [[e|]|P acc w|acc w|acc w z] eqn:Hl; try reflexivity;
      (rewrite (Hw acc) by (intros m Hm; exact Hm); reflexivity).
  Qed.

  (** L3 from [γ1]: outside the reach the termination measure is frozen. *)
  Theorem measure_frame γ x r :
    LRun γ1 γ -> ~ InZ x -> contrib γ r x = contrib γ1 r x.
  Proof.
    intros Hr Hx; pose proof (sinv_run γ1 γ Hr sinv_init) as S.
    unfold Termination.contrib; rewrite (r_out _ _ _ _ _ _ (s_r _ S) x Hx).
    destruct (fibers γ1 x) as [f|] eqn:Hf; [|reflexivity].
    rewrite (mu_keep γ x f S Hx Hf); reflexivity.
  Qed.

  (** And every step is taken by a fiber that is not outside. *)
  Lemma run_steps_inside γ γ' n ℓ :
    LRun γ1 γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> ~ ~ InZ n.
  Proof.
    intros Hr Hin Hs; pose proof (sinv_run γ1 γ Hr sinv_init) as S.
    exact (lstep_inz γ γ' n ℓ (s_r _ S) Hin Hs).
  Qed.
End ReachState.

Section Input.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).
  Variable Kb : nat.
  Variable rank : C -> nat.

  (** L2 and L3 after one input at a settled state. Only the second part
      (undeclared keys) needs [Decl]. *)
  Theorem reach_L2_L3 γ0 ℓ n0 γ1 γ :
    TInvW K_eq_dec Σ prog γ0 -> SelfFree Σ prog γ0 -> settled Σ prog γ0 ->
    InputAt Σ γ0 ℓ n0 -> step K_eq_dec Σ prog γ0 ℓ = Some γ1 ->
    LRun K_eq_dec Σ prog γ1 γ ->
    (forall k b1, binds Σ γ1 k = Some b1 -> ~ InZ Σ prog γ1 (eq n0) (owner Σ b1) ->
       KeyAgree Σ γ γ1 k) /\
    (Decl K_eq_dec Σ prog γ0 -> forall k, ~ ReachDecl Σ prog γ1 (eq n0) k -> binds Σ γ k = binds Σ γ1 k) /\
    (forall x r, ~ InZ Σ prog γ1 (eq n0) x ->
       contrib K_eq_dec Σ prog Kb rank γ r x = contrib K_eq_dec Σ prog Kb rank γ1 r x).
  Proof.
    intros Ht0 P0 Hset Hi Hs Hr.
    pose proof (tinvw_step K_eq_dec Σ prog γ0 γ1 ℓ Ht0 Hs) as Ht1.
    pose proof (input_out K_eq_dec Σ prog γ0 ℓ n0 γ1 Ht0 Hset Hi Hs) as Hout.
    pose proof (selffree_step K_eq_dec Σ prog γ0 γ1 ℓ Ht0 P0 Hs) as Hsf1.
    split; [exact (owner_frame K_eq_dec Σ prog γ1 (eq n0) Ht1 Hout Hsf1 γ Hr)|split].
    - intros Hd0.
      exact (free_frame K_eq_dec Σ prog γ1 (eq n0) Ht1 Hout Hsf1 γ
               (decl_step K_eq_dec Σ prog γ0 γ1 ℓ (tw_wf _ _ _ _ Ht0) Hd0 Hs) Hr).
    - intros x r Hx.
      exact (measure_frame K_eq_dec Σ prog Kb rank γ1 (eq n0) Ht1 Hout Hsf1 γ x r Hr Hx).
  Qed.

End Input.
