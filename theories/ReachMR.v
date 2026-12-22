(** * L1 with inputs and reactions in one run (docs/properties/LOCALITY.md, section 3.2)

    [ReachMulti.v] lets the run take orchestration inputs at any point;
    [ReachReact.v] lets it take reactions at any point. Here a run takes
    both, with lifecycle steps in between ([XRun]):

    - an insertion of a component in [SeedC];
    - a disposal, forced restart or reset at a fiber not outside the
      reach;
    - a reaction that fires ([Fired x i]), at any fiber.

    The reach is [ReachReact.ConeR], read off the start [γ1], with the
    seed of [ReachMulti.v] put in: the fibers the inputs act on ([Seed]),
    and the fibers of [γ1] fed, through spawns and reactions
    ([ReachReact.FeedsR]), by a component the run may insert
    ([SeedX]). The handlers that fire add their own seeds, as in
    [ReachReact.v].

    Outside the reach a fiber keeps its record up to reaction spawn items
    ([ReachReact.Grown]) and its target, and no lifecycle rule applies to
    it ([outside_frozen_mr]). [reach_L1_mr] is the settled-start form;
    [reach_L1_mr_unsettled] puts the unsettled fibers of the start into
    the seed.

    The invariant is [ReachReact.RRInv] with one change: a fiber created
    during the run descends, through spawns and reactions, from a reached
    fiber of [γ1], a fired handler, or an inserted component ([SrcX]).

    The start state is [Reach.SelfFree]: no component spawns itself, or
    (as at every reachable state) a parent is named below its child. *)

From Stdlib Require Import List Bool Lia PeanoNat.
From Cordis Require Import Prelude Service Calculus Preservation Progress Termination Dynamic Reach ReachReact.
From Cordis Require ReachMulti.
Import ListNotations.

Section ReachMR.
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
  Local Notation owner := (owner Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation target := (target Σ prog).
  Local Notation settled_fiber := (settled_fiber Σ prog).
  Local Notation KeyAgree := (@KeyAgree K Σ C).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation creacts c := (reacts Σ (prog c)).
  Local Notation Grown := (Grown Σ).
  Local Notation RStar := (RStar Σ prog).
  Local Notation FeedsR := (FeedsR Σ prog).


  Local Notation TInvW := (TInvW K_eq_dec Σ prog).

  Section Run.
    Variable γ1 : State.
    Variable Seed : nat -> Prop.
    Variable SeedC : C -> Prop.
    Variable Fired : nat -> nat -> Prop.

    Definition SeedX (n : nat) : Prop :=
      Seed n \/ exists c fn, SeedC c /\ fibers γ1 n = Some fn /\ FeedsR c (fcomp fn).

    Local Notation Cone := (ConeR Σ prog γ1 SeedX Fired).
    Local Notation InX := (InR Σ prog γ1 SeedX Fired).
    Local Notation Handler := (Handler Σ prog γ1 Fired).

    Definition SrcX (c : C) : Prop :=
      (exists m0 f0, Cone m0 /\ fibers γ1 m0 = Some f0 /\ c = fcomp f0) \/ Handler c \/ SeedC c.

    Record XInv (γ : State) : Prop := {
      x_t : TInvW γ;
      x_out : forall n f1, ~ InX n -> fibers γ1 n = Some f1 ->
        exists f, fibers γ n = Some f /\ Grown f1 f;
      x_keys : forall n fn k, ~ InX n -> fibers γ1 n = Some fn ->
        In k (cdeps (fcomp fn)) -> KeyAgree γ γ1 k;
      x_comp : forall n f f1, fibers γ n = Some f -> fibers γ1 n = Some f1 ->
        fcomp f = fcomp f1;
      x_new : forall m fm, fibers γ m = Some fm -> fibers γ1 m = None ->
        ~ ~ (exists c0, SrcX c0 /\ RStar c0 (fcomp fm));
      x_next : next γ1 <= next γ;
      x_sf : SelfFree Σ prog γ }.

    Hypothesis Ht1 : TInvW γ1.
    Hypothesis Hout : forall n f, fibers γ1 n = Some f -> ~ Cone n -> settled_fiber γ1 n f.
    Hypothesis Hsf1 : SelfFree Σ prog γ1.

    Lemma x_init : XInv γ1.
    Proof.
      constructor; auto.
      - intros n f1 _ H; exists f1; split; [exact H|apply grown_refl].
      - intros; reflexivity.
      - intros n f f1 H H1; rewrite H in H1; injection H1 as ->; reflexivity.
      - intros m fm H H1; congruence.
    Qed.

    Lemma owner_out n fn k b :
      ~ InX n -> fibers γ1 n = Some fn -> In k (cdeps (fcomp fn)) ->
      binds γ1 k = Some b -> ~ InX (owner b).
    Proof.
      intros Hn Hf Hk Hb.
      destruct (wf_bind _ _ _ _ (tw_wf _ _ _ _ Ht1) k b Hb) as (fo & Ho & _ & Hkm & _).
      intros [Hc|Hno]; [|congruence].
      apply Hn; left; apply (cr_feed Σ prog γ1 SeedX Fired (owner b) n fo fn Hc Ho Hf).
      exists (fcomp fo), k; split; [constructor|split; [|exact Hk]].
      exact (kmem_In K_eq_dec k _ Hkm).
    Qed.

    Lemma target_keep γ n f1 :
      XInv γ -> ~ InX n -> fibers γ1 n = Some f1 -> target γ n = target γ1 n.
    Proof.
      intros R Hn Hf1.
      destruct (x_out _ R n f1 Hn Hf1) as (f & Hf & Hc & _ & Hd & _).
      unfold Calculus.target; rewrite Hf, Hf1, Hd, Hc.
      destruct (disposed f1); [reflexivity|].
      apply resolve_same; intros k Hk.
      pose proof (x_keys _ R n f1 k Hn Hf1 Hk) as Ha; unfold KeyAgree, Reach.KeyAgree in Ha.
      unfold Calculus.visible.
      destruct (binds γ k) as [b|] eqn:Hb, (binds γ1 k) as [b1|] eqn:Hb1;
        cbn [option_map] in Ha; try discriminate; [|reflexivity].
      unfold po in Ha; injection Ha as Hp Ho; rewrite Hp, Ho.
      pose proof (owner_out n f1 k b1 Hn Hf1 Hk Hb1) as Hob.
      destruct (wf_bind _ _ _ _ (tw_wf _ _ _ _ Ht1) k b1 Hb1) as (fo1 & Hfo1 & _).
      destruct (x_out _ R (owner b1) fo1 Hob Hfo1) as (fo & Hfo & Hg).
      rewrite Hfo, Hfo1, (grown_active Σ fo1 fo Hg); reflexivity.
    Qed.

    Lemma outside_stuck γ n ℓ :
      XInv γ -> ~ InX n -> In ℓ (lifecycle_labels n) -> step γ ℓ = None.
    Proof.
      intros R Hn Hin.
      destruct (fibers γ1 n) as [f1|] eqn:Hf1; [|exfalso; apply Hn; right; exact Hf1].
      destruct (x_out _ R n f1 Hn Hf1) as (f & Hf & Hg).
      apply (settled_stuck K_eq_dec Σ prog γ n f ℓ Hf); [|exact Hin].
      apply (settled_grown Σ prog γ γ1 n f1 f Hg (target_keep γ n f1 R Hn Hf1)).
      exact (Hout n f1 Hf1 (fun Hc => Hn (or_introl Hc))).
    Qed.

    Lemma x_lstep γ γ' n ℓ :
      XInv γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> XInv γ'.
    Proof.
      intros R Hin Hs.
      assert (Hn : ~ ~ InX n).
      { intros Hn; rewrite (outside_stuck γ n ℓ R Hn Hin) in Hs; discriminate. }
      destruct (lstep_present K_eq_dec Σ prog γ γ' n ℓ Hin Hs) as [fn Hfn].
      destruct (lstep_effects_sf K_eq_dec Σ prog γ γ' n ℓ fn (x_t _ R) (x_sf _ R) Hin Hs Hfn)
        as (E1 & E2 & E3 & E4 & E5).
      pose proof (step_next K_eq_dec Σ prog γ γ' ℓ Hs) as Hnext.
      pose proof (tw_wf _ _ _ _ Ht1) as W1.
      assert (Hfeed : forall x fx k, fibers γ1 x = Some fx -> In k (cdeps (fcomp fx)) ->
                 In k (cprovs (fcomp fn)) -> ~ ~ Cone x).
      { intros x fx k Hx Hk Hp Hc; apply Hn; intros HZ.
        destruct (fibers γ1 n) as [f1|] eqn:Hf1.
        - destruct HZ as [HC|HN]; [|congruence].
          apply Hc; apply (cr_feed Σ prog γ1 SeedX Fired n x f1 fx HC Hf1 Hx).
          exists (fcomp f1), k; split; [constructor|split; [|exact Hk]].
          rewrite <- (x_comp _ R n fn f1 Hfn Hf1); exact Hp.
        - apply (x_new _ R n fn Hfn Hf1); intros (c0 & [(m0 & f0 & HC & Hf0 & ->)|[Hh|HS]] & Hst).
          + apply Hc; apply (cr_feed Σ prog γ1 SeedX Fired m0 x f0 fx HC Hf0 Hx).
            exists (fcomp fn), k; split; [exact Hst|split; [exact Hp|exact Hk]].
          + apply Hc; apply cr_seed; right; exists c0, fx; split; [exact Hh|split; [exact Hx|]].
            exists (fcomp fn), k; split; [exact Hst|split; [exact Hp|exact Hk]].
          + apply Hc; apply cr_seed; left; right; exists c0, fx; split; [exact HS|split; [exact Hx|]].
            exists (fcomp fn), k; split; [exact Hst|split; [exact Hp|exact Hk]]. }
      constructor.
      - exact (tinvw_step K_eq_dec Σ prog γ γ' ℓ (x_t _ R) Hs).
      - intros x f1 Hx Hx1.
        assert (Hxn : x <> n) by (intros ->; exact (Hn Hx)).
        destruct (x_out _ R x f1 Hx Hx1) as (fx & Hxγ & Hg).
        destruct (E1 x fx Hxn Hxγ) as [H|[H Hsp]]; [exists fx; split; [exact H|exact Hg]|exfalso].
        pose proof (tw_so _ _ _ _ (x_t _ R) n fn x fx Hfn Hsp Hxγ) as Hpar.
        destruct Hg as (_ & Hp & _); rewrite Hp in Hpar.
        apply Hn; intros [HC|HN].
        + apply Hx; left; exact (cr_child Σ prog γ1 SeedX Fired x n f1 Hx1 Hpar HC).
        + destruct (wf_parent _ _ _ _ W1 x f1 n Hx1 Hpar) as (fq & Hq & _); congruence.
      - intros x fx k Hx Hx1 Hk.
        pose proof (x_keys _ R x fx k Hx Hx1 Hk) as Ha.
        destruct (E5 k) as [H|[(b & b' & Hb & Hb' & Hp & Ho)|Hm]].
        + unfold KeyAgree, Reach.KeyAgree; rewrite H; exact Ha.
        + unfold KeyAgree, Reach.KeyAgree in *; rewrite Hb'; rewrite Hb in Ha; rewrite <- Ha.
          cbn [option_map]; unfold po; rewrite Hp, Ho; reflexivity.
        + exfalso; apply (Hfeed x fx k Hx1 Hk (kmem_In K_eq_dec k _ Hm)).
          intros HC; apply Hx; left; exact HC.
      - intros x f f1 Hx' Hx1.
        destruct (Nat.eq_dec x n) as [->|Hxn].
        + destruct (E3 f Hx') as [Hc _]; rewrite Hc; exact (x_comp _ R n fn f1 Hfn Hx1).
        + destruct (fibers γ x) as [fx|] eqn:Hx.
          * destruct (E1 x fx Hxn Hx) as [H|[H _]]; rewrite H in Hx'; injection Hx' as <-;
              exact (x_comp _ R x fx f1 Hx Hx1).
          * destruct (E2 x f Hx Hx') as [-> _]; exfalso.
            pose proof (wf_names _ _ _ _ W1 _ _ Hx1); pose proof (x_next _ R); lia.
      - intros m fm Hm' Hm1.
        destruct (Nat.eq_dec m n) as [->|Hmn].
        + destruct (E3 fm Hm') as [Hc _]; rewrite Hc; exact (x_new _ R n fn Hfn Hm1).
        + destruct (fibers γ m) as [fm0|] eqn:Hm.
          * destruct (E1 m fm0 Hmn Hm) as [H|[H _]]; rewrite H in Hm'; injection Hm' as <-;
              exact (x_new _ R m fm0 Hm Hm1).
          * destruct (E2 m fm Hm Hm') as [_ Hsp].
            intros Hneg; apply Hn; intros HZ.
            destruct (fibers γ1 n) as [f1|] eqn:Hf1.
            -- destruct HZ as [HC|HN]; [|congruence].
               apply Hneg; exists (fcomp f1); split; [left; exists n, f1; auto|].
               apply (rs_spawn Σ prog _ (fcomp fn)); [|exact Hsp].
               rewrite (x_comp _ R n fn f1 Hfn Hf1); constructor.
            -- apply (x_new _ R n fn Hfn Hf1); intros (c0 & Hsrc & Hst).
               apply Hneg; exists c0; split; [exact Hsrc|].
               exact (rs_spawn Σ prog _ _ _ Hst Hsp).
      - pose proof (x_next _ R); lia.
      - exact (selffree_step K_eq_dec Σ prog γ _ _ (x_t _ R) (x_sf _ R) Hs).
    Qed.

    Lemma x_react γ γ' x i :
      XInv γ -> Fired x i -> step γ (OReact x i) = Some γ' -> XInv γ'.
    Proof.
      intros R Hfi Hs; pose proof (tw_wf _ _ _ _ Ht1) as W1.
      destruct (react_shape K_eq_dec Σ prog γ γ' x i (x_t _ R) Hs)
        as (f & acc & w & c & Hf & Hl & Hc & Hxm & Hx' & Hm' & Hoth & Hb & Hnx).
      assert (Hm1 : fibers γ1 (next γ) = None).
      { destruct (fibers γ1 (next γ)) as [g|] eqn:E; [|reflexivity].
        pose proof (wf_names _ _ _ _ W1 _ _ E); pose proof (x_next _ R); lia. }
      constructor.
      - exact (tinvw_step K_eq_dec Σ prog γ γ' _ (x_t _ R) Hs).
      - intros y f1 Hy Hy1.
        assert (Hym : y <> next γ) by congruence.
        destruct (x_out _ R y f1 Hy Hy1) as (fy & Hyγ & Hg).
        destruct (Nat.eq_dec y x) as [->|Hyx].
        + rewrite Hf in Hyγ; injection Hyγ as <-.
          eexists; split; [exact Hx'|exact (grown_react Σ f1 f acc w (next γ) Hg Hl)].
        + exists fy; split; [rewrite (Hoth y Hyx Hym); exact Hyγ|exact Hg].
      - intros y fy k Hy Hy1 Hk; unfold KeyAgree, Reach.KeyAgree; rewrite Hb.
        exact (x_keys _ R y fy k Hy Hy1 Hk).
      - intros y g g1 Hy' Hy1.
        destruct (Nat.eq_dec y x) as [->|Hyx].
        + rewrite Hx' in Hy'; injection Hy' as <-; exact (x_comp _ R x f g1 Hf Hy1).
        + destruct (Nat.eq_dec y (next γ)) as [->|Hym]; [congruence|].
          rewrite (Hoth y Hyx Hym) in Hy'; exact (x_comp _ R y g g1 Hy' Hy1).
      - intros y g Hy' Hy1.
        destruct (Nat.eq_dec y x) as [->|Hyx].
        + rewrite Hx' in Hy'; injection Hy' as <-; exact (x_new _ R x f Hf Hy1).
        + destruct (Nat.eq_dec y (next γ)) as [->|Hym].
          * rewrite Hm' in Hy'; injection Hy' as <-; cbn [Calculus.comp].
            destruct (fibers γ1 x) as [fx1|] eqn:Hx1.
            -- intros Hneg; apply Hneg; exists c; split; [right; left|constructor].
               exists x, i, fx1; split; [exact Hfi|split; [exact Hx1|]].
               rewrite <- (x_comp _ R x f fx1 Hf Hx1); exact Hc.
            -- intros Hneg; apply (x_new _ R x f Hf Hx1); intros (c0 & Hsrc & Hst).
               apply Hneg; exists c0; split; [exact Hsrc|].
               exact (rs_react Σ prog _ _ _ Hst (nth_error_In _ _ Hc)).
          * rewrite (Hoth y Hyx Hym) in Hy'; exact (x_new _ R y g Hy' Hy1).
      - pose proof (x_next _ R); lia.
      - exact (selffree_step K_eq_dec Σ prog γ _ _ (x_t _ R) (x_sf _ R) Hs).
    Qed.

    Lemma x_insert γ γ' c :
      XInv γ -> SeedC c -> step γ (OInsert c) = Some γ' -> XInv γ'.
    Proof.
      intros R Hc Hs.
      pose proof (tw_wf _ _ _ _ Ht1) as W1.
      pose proof (x_next _ R) as Hle.
      assert (Hs' := Hs); cbn [step] in Hs'.
      destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection Hs' as <-.
      assert (Old : forall x, x <> next γ -> fibers (bump Σ (with_fibers Σ γ
                      (fupd Σ (fibers γ) (next γ) (Some (mkFiber Σ c None false (Inactive Σ None)))))) x
                      = fibers γ x).
      { intros x Hx; cbn; unfold fupd; destruct (Nat.eqb_spec x (next γ)); [contradiction|reflexivity]. }
      assert (New : fibers γ1 (next γ) = None).
      { destruct (fibers γ1 (next γ)) as [f|] eqn:E; [|reflexivity].
        pose proof (wf_names _ _ _ _ W1 _ _ E); lia. }
      constructor.
      - exact (tinvw_step K_eq_dec Σ prog γ _ _ (x_t _ R) Hs).
      - intros x f1 Hx Hx1; rewrite Old; [exact (x_out _ R x f1 Hx Hx1)|].
        intros ->; congruence.
      - intros x fx k Hx Hx1 Hk; exact (x_keys _ R x fx k Hx Hx1 Hk).
      - intros x f f1 Hx' Hx1.
        destruct (Nat.eq_dec x (next γ)) as [->|Hxn]; [congruence|].
        rewrite (Old x Hxn) in Hx'; exact (x_comp _ R x f f1 Hx' Hx1).
      - intros m fm Hm' Hm1.
        destruct (Nat.eq_dec m (next γ)) as [->|Hmn].
        + cbn in Hm'; unfold fupd in Hm'; rewrite Nat.eqb_refl in Hm'; injection Hm' as <-.
          intros Hneg; apply Hneg; exists c; split; [right; right; exact Hc|constructor].
        + rewrite (Old m Hmn) in Hm'; exact (x_new _ R m fm Hm' Hm1).
      - cbn; lia.
      - exact (selffree_step K_eq_dec Σ prog γ _ _ (x_t _ R) (x_sf _ R) Hs).
    Qed.

    Lemma x_at γ γ' ℓ x :
      XInv γ -> (ℓ = ODispose x \/ ℓ = ORestart x \/ ℓ = OReset x) -> ~ ~ InX x ->
      step γ ℓ = Some γ' -> XInv γ'.
    Proof.
      intros R Hl Hx Hs.
      destruct (input_shape K_eq_dec Σ prog γ γ' ℓ x ltac:(right; exact Hl) Hs) as [Hb Hf].
      assert (Hc : forall f', fibers γ' x = Some f' -> exists f, fibers γ x = Some f /\ fcomp f' = fcomp f).
      { intros f' H'.
        destruct Hl as [ -> | [ -> | -> ]]; cbn [step] in Hs; destruct (fibers γ x) as [f|] eqn:Hfx; try discriminate.
        - injection Hs as <-; cbn in H'; unfold fupd in H'; rewrite Nat.eqb_refl in H'.
          injection H' as <-; exists f; auto.
        - destruct (disposed f); [discriminate|].
          destruct (life f); try discriminate; injection Hs as <-; cbn in H'; unfold fupd in H';
            rewrite Nat.eqb_refl in H'; injection H' as <-; exists f; auto.
        - destruct (life f) as [[e|]| | |]; try discriminate; injection Hs as <-; cbn in H';
            unfold fupd in H'; rewrite Nat.eqb_refl in H'; injection H' as <-; exists f; auto. }
      constructor.
      - exact (tinvw_step K_eq_dec Σ prog γ γ' ℓ (x_t _ R) Hs).
      - intros y f1 Hy Hy1; assert (y <> x) by (intros ->; exact (Hx Hy)).
        rewrite (Hf y H); exact (x_out _ R y f1 Hy Hy1).
      - intros y fy k Hy Hy1 Hk; unfold KeyAgree, Reach.KeyAgree; rewrite Hb.
        exact (x_keys _ R y fy k Hy Hy1 Hk).
      - intros y f f1 Hy' Hy1.
        destruct (Nat.eq_dec y x) as [->|Hyx].
        + destruct (Hc f Hy') as (f0 & H0 & E); rewrite E; exact (x_comp _ R x f0 f1 H0 Hy1).
        + rewrite (Hf y Hyx) in Hy'; exact (x_comp _ R y f f1 Hy' Hy1).
      - intros m fm Hm' Hm1.
        destruct (Nat.eq_dec m x) as [->|Hmx].
        + destruct (Hc fm Hm') as (f0 & H0 & E); rewrite E; exact (x_new _ R x f0 H0 Hm1).
        + rewrite (Hf m Hmx) in Hm'; exact (x_new _ R m fm Hm' Hm1).
      - pose proof (x_next _ R); pose proof (step_next K_eq_dec Σ prog γ γ' ℓ Hs); lia.
      - exact (selffree_step K_eq_dec Σ prog γ _ _ (x_t _ R) (x_sf _ R) Hs).
    Qed.

    (** Runs: lifecycle steps, the inputs the seed allows, and the
        reactions that fire. *)
    Inductive XRun : State -> State -> Prop :=
    | xr_nil γ : XRun γ γ
    | xr_life γ ℓ n γa γb : In ℓ (lifecycle_labels n) -> step γ ℓ = Some γa -> XRun γa γb -> XRun γ γb
    | xr_ins γ c γa γb : SeedC c -> step γ (OInsert c) = Some γa -> XRun γa γb -> XRun γ γb
    | xr_at γ ℓ x γa γb : (ℓ = ODispose x \/ ℓ = ORestart x \/ ℓ = OReset x) -> ~ ~ InX x ->
        step γ ℓ = Some γa -> XRun γa γb -> XRun γ γb
    | xr_react γ x i γa γb : Fired x i -> step γ (OReact x i) = Some γa -> XRun γa γb -> XRun γ γb.

    Lemma xrun_inv γ γ' : XRun γ γ' -> XInv γ -> XInv γ'.
    Proof.
      induction 1 as [γ|γ ℓ n γa γb Hin Hs _ IH|γ c γa γb Hc Hs _ IH|γ ℓ x γa γb Hl Hx Hs _ IH
                     |γ x i γa γb Hfi Hs _ IH]; intros R; [exact R| | | |].
      - exact (IH (x_lstep γ γa n ℓ R Hin Hs)).
      - exact (IH (x_insert γ γa c R Hc Hs)).
      - exact (IH (x_at γ γa ℓ x R Hl Hx Hs)).
      - exact (IH (x_react γ γa x i R Hfi Hs)).
    Qed.

    (** L1 over a run with inputs and reactions. *)
    Theorem outside_frozen_mr γ n :
      XRun γ1 γ -> ~ InX n ->
      exists f1 f, fibers γ1 n = Some f1 /\ fibers γ n = Some f /\ Grown f1 f /\
        target γ n = target γ1 n /\
        forall ℓ, In ℓ (lifecycle_labels n) -> step γ ℓ = None.
    Proof.
      intros Hr Hn; pose proof (xrun_inv γ1 γ Hr x_init) as R.
      destruct (fibers γ1 n) as [f1|] eqn:Hf1; [|exfalso; apply Hn; right; exact Hf1].
      destruct (x_out _ R n f1 Hn Hf1) as (f & Hf & Hg).
      exists f1, f; split; [reflexivity|split; [exact Hf|split; [exact Hg|split]]].
      - exact (target_keep γ n f1 R Hn Hf1).
      - intros ℓ Hin; exact (outside_stuck γ n ℓ R Hn Hin).
    Qed.
  End Run.

  Corollary reach_L1_mr γ0 Seed SeedC Fired γ n :
    TInvW γ0 -> SelfFree Σ prog γ0 -> settled Σ prog γ0 -> XRun γ0 Seed SeedC Fired γ0 γ ->
    ~ InR Σ prog γ0 (SeedX γ0 Seed SeedC) Fired n ->
    exists f0 f, fibers γ0 n = Some f0 /\ fibers γ n = Some f /\ Grown f0 f /\
      target γ n = target γ0 n /\
      forall ℓ, In ℓ (lifecycle_labels n) -> step γ ℓ = None.
  Proof.
    intros T P S Hr Hn.
    exact (outside_frozen_mr γ0 Seed SeedC Fired T (fun x f Hx _ => S x f Hx) P γ n Hr Hn).
  Qed.

  Corollary reach_L1_mr_unsettled γ0 Seed SeedC Fired γ n :
    TInvW γ0 -> SelfFree Σ prog γ0 ->
    let Seed' := fun x => Seed x \/ ReachMulti.Unsettled Σ prog γ0 x in
    XRun γ0 Seed' SeedC Fired γ0 γ -> ~ InR Σ prog γ0 (SeedX γ0 Seed' SeedC) Fired n ->
    exists f0 f, fibers γ0 n = Some f0 /\ fibers γ n = Some f /\ Grown f0 f /\
      target γ n = target γ0 n /\
      forall ℓ, In ℓ (lifecycle_labels n) -> step γ ℓ = None.
  Proof.
    intros T P Seed' Hr Hn.
    apply (outside_frozen_mr γ0 Seed' SeedC Fired T); [|exact P|exact Hr|exact Hn].
    intros x f Hx Hc.
    destruct (ReachMulti.settled_fiber_dec K_eq_dec Σ prog γ0 x f) as [H|H]; [exact H|exfalso].
    apply Hc; apply cr_seed; left; left; right; exists f; auto.
  Qed.


End ReachMR.
