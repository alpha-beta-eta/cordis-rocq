(** * L1 with inputs during the run and unsettled starts (docs/properties/LOCALITY.md, section 3.2)

    [Reach.reach_L1] applies one input at a settled state, then runs
    lifecycle steps only. Here the run may take orchestration inputs at
    any point (insertions, disposals, forced restarts, resets), and the
    start need not be settled.

    The reach is still [Reach.ConeN], read off the start [γ1], with a
    larger seed ([SeedM]):
    - the fibers the inputs act on ([Seed]), and the fibers not settled
      at the start;
    - the fibers of [γ1] depending on a key that a component the run may
      insert ([SeedC]), or one it may spawn, may provide.
    An insertion is allowed for a component in [SeedC]; a disposal,
    restart or reset for a fiber that is not outside the reach
    ([MRun]). Fibers the run creates, inserted or spawned, count as
    reached, as before.

    Then outside the reach nothing moves: a fiber's record and target at
    the end are those at the start, and no lifecycle rule applies to it
    ([outside_frozen_multi]). [reach_L1_multi] is the settled-start
    form; [reach_L1_unsettled] puts the unsettled fibers of the start
    into the seed.

    The invariant [MInv] is [Reach.RInv] with one change: a fiber created
    during the run descends through spawns from a reached fiber of [γ1]
    or from a component in [SeedC]. An inserted fiber is of a [SeedC]
    component; a key it may provide feeds only fibers in the seed.

    The start state is [Reach.SelfFree]: no component spawns itself, or
    (as at every reachable state) a parent is named below its child. *)

From Stdlib Require Import List Bool Lia PeanoNat.
From Cordis Require Import Prelude Service Calculus Preservation Progress Termination Dynamic Reach.
Import ListNotations.

Section ReachMulti.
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
  Local Notation owner := (owner Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation target := (target Σ prog).
  Local Notation settled_fiber := (settled_fiber Σ prog).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation SpawnStar := (SpawnStar Σ prog).
  Local Notation FeedsS := (FeedsS Σ prog).
  Local Notation KeyAgree := (@KeyAgree K Σ C).


  Local Notation TInvW := (TInvW K_eq_dec Σ prog).

  Section Run.
    Variable γ1 : State.
    Variable Seed : nat -> Prop.
    Variable SeedC : C -> Prop.

    (** The seed: [Seed], and the fibers fed by a component the run may
        insert. *)
    Definition SeedM (n : nat) : Prop :=
      Seed n \/ exists c fn, SeedC c /\ fibers γ1 n = Some fn /\ FeedsS c (fcomp fn).

    Local Notation Cone := (ConeN Σ prog γ1 SeedM).
    Local Notation InZ := (InZ Σ prog γ1 SeedM).

    (** Where a fiber created during the run may come from. *)
    Definition Src (c : C) : Prop :=
      (exists m0 f0, Cone m0 /\ fibers γ1 m0 = Some f0 /\ fcomp f0 = c) \/ SeedC c.

    Record MInv (γ : State) : Prop := {
      m_t : TInvW γ;
      m_out : forall n, ~ InZ n -> fibers γ n = fibers γ1 n;
      m_keys : forall n fn k, ~ InZ n -> fibers γ1 n = Some fn ->
        In k (cdeps (fcomp fn)) -> KeyAgree γ γ1 k;
      m_comp : forall n f f1, fibers γ n = Some f -> fibers γ1 n = Some f1 ->
        fcomp f = fcomp f1;
      m_new : forall m fm, fibers γ m = Some fm -> fibers γ1 m = None ->
        ~ ~ (exists c, Src c /\ SpawnStar c (fcomp fm));
      m_next : next γ1 <= next γ;
      m_sf : SelfFree Σ prog γ }.

    Hypothesis Ht1 : TInvW γ1.
    Hypothesis Hout : forall n f, fibers γ1 n = Some f -> ~ Cone n -> settled_fiber γ1 n f.
    Hypothesis Hsf1 : SelfFree Σ prog γ1.

    Lemma minv_init : MInv γ1.
    Proof.
      constructor; auto.
      - intros; reflexivity.
      - intros n f f1 H H1; rewrite H in H1; injection H1 as ->; reflexivity.
      - intros m fm H H1; congruence.
    Qed.

    Lemma owner_out n fn k b :
      ~ InZ n -> fibers γ1 n = Some fn -> In k (cdeps (fcomp fn)) ->
      binds γ1 k = Some b -> ~ InZ (owner b).
    Proof.
      intros Hn Hf Hk Hb.
      destruct (wf_bind _ _ _ _ (tw_wf _ _ _ _ Ht1) k b Hb) as (fo & Ho & _ & Hkm & _).
      intros [Hc|Hno]; [|congruence].
      apply Hn; left; apply (cn_feed Σ prog γ1 SeedM (owner b) n fo fn Hc Ho Hf).
      exists (fcomp fo), k; split; [constructor|split; [|exact Hk]].
      exact (kmem_In K_eq_dec k _ Hkm).
    Qed.

    Lemma target_keep γ n f :
      MInv γ -> ~ InZ n -> fibers γ1 n = Some f -> target γ n = target γ1 n.
    Proof.
      intros R Hn Hf.
      apply (target_eq Σ prog γ γ1 n f); [rewrite (m_out _ R n Hn); exact Hf|exact Hf|].
      intros k Hk; pose proof (m_keys _ R n f k Hn Hf Hk) as Ha.
      apply visible_eq; [exact Ha|].
      intros b Hb; unfold KeyAgree, Reach.KeyAgree in Ha; rewrite Hb in Ha.
      destruct (binds γ1 k) as [b1|] eqn:Hb1; cbn [option_map] in Ha; [|discriminate].
      unfold po in Ha; injection Ha as _ Ho; rewrite Ho.
      exact (m_out _ R _ (owner_out n f k b1 Hn Hf Hk Hb1)).
    Qed.

    Lemma outside_stuck γ n ℓ :
      MInv γ -> ~ InZ n -> In ℓ (lifecycle_labels n) -> step γ ℓ = None.
    Proof.
      intros R Hn Hin.
      destruct (fibers γ1 n) as [f|] eqn:Hf; [|exfalso; apply Hn; right; exact Hf].
      apply (settled_stuck K_eq_dec Σ prog γ n f ℓ); [rewrite (m_out _ R n Hn); exact Hf| |exact Hin].
      apply (settled_fiber_eq Σ prog γ1 γ n f); [symmetry; exact (target_keep γ n f R Hn Hf)|].
      exact (Hout n f Hf (fun Hc => Hn (or_introl Hc))).
    Qed.

    (** One lifecycle step keeps the invariant. *)
    Lemma mstep_life γ γ' n ℓ :
      MInv γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> MInv γ'.
    Proof.
      intros R Hin Hs.
      assert (Hn : ~ ~ InZ n).
      { intros Hn; rewrite (outside_stuck γ n ℓ R Hn Hin) in Hs; discriminate. }
      destruct (lstep_present K_eq_dec Σ prog γ γ' n ℓ Hin Hs) as [fn Hfn].
      destruct (lstep_effects_sf K_eq_dec Σ prog γ γ' n ℓ fn (m_t _ R) (m_sf _ R) Hin Hs Hfn)
        as (E1 & E2 & E3 & E4 & E5).
      pose proof (step_next K_eq_dec Σ prog γ γ' ℓ Hs) as Hnext.
      pose proof (tw_wf _ _ _ _ Ht1) as W1.
      (* a key the stepping fiber provides feeds reached fibers only *)
      assert (Hfeed : forall x fx k, fibers γ1 x = Some fx -> In k (cdeps (fcomp fx)) ->
                 In k (cprovs (fcomp fn)) -> ~ ~ Cone x).
      { intros x fx k Hx Hk Hp Hc; apply Hn; intros HZ.
        destruct (fibers γ1 n) as [f1|] eqn:Hf1.
        - destruct HZ as [HC|HN]; [|congruence].
          apply Hc; apply (cn_feed Σ prog γ1 SeedM n x f1 fx HC Hf1 Hx).
          exists (fcomp f1), k; split; [constructor|split; [|exact Hk]].
          rewrite <- (m_comp _ R n fn f1 Hfn Hf1); exact Hp.
        - apply (m_new _ R n fn Hfn Hf1); intros (c & [(m0 & f0 & HC & Hf0 & Ec)|HS] & Hss).
          + apply Hc; apply (cn_feed Σ prog γ1 SeedM m0 x f0 fx HC Hf0 Hx).
            exists (fcomp fn), k; split; [rewrite Ec; exact Hss|split; [exact Hp|exact Hk]].
          + apply Hc; apply cn_seed; right; exists c, fx; split; [exact HS|split; [exact Hx|]].
            exists (fcomp fn), k; split; [exact Hss|split; [exact Hp|exact Hk]]. }
      constructor.
      - exact (tinvw_step K_eq_dec Σ prog γ γ' ℓ (m_t _ R) Hs).
      - (* outside records *)
        intros x Hx.
        assert (Hxn : x <> n) by (intros ->; exact (Hn Hx)).
        destruct (fibers γ1 x) as [fx|] eqn:Hx1; [|exfalso; apply Hx; right; exact Hx1].
        pose proof (m_out _ R x Hx) as Hxγ; rewrite Hx1 in Hxγ.
        destruct (E1 x fx Hxn Hxγ) as [H|[H Hsp]]; [exact H|exfalso].
        pose proof (tw_so _ _ _ _ (m_t _ R) n fn x fx Hfn Hsp Hxγ) as Hpar.
        apply Hn; intros [HC|HN].
        + apply Hx; left; exact (cn_child Σ prog γ1 SeedM x n fx Hx1 Hpar HC).
        + destruct (wf_parent _ _ _ _ W1 x fx n Hx1 Hpar) as (fq & Hq & _); congruence.
      - (* bindings outside fibers read *)
        intros x fx k Hx Hx1 Hk.
        pose proof (m_keys _ R x fx k Hx Hx1 Hk) as Ha.
        destruct (E5 k) as [H|[(b & b' & Hb & Hb' & Hp & Ho)|Hm]].
        + unfold KeyAgree, Reach.KeyAgree; rewrite H; exact Ha.
        + unfold KeyAgree, Reach.KeyAgree in *; rewrite Hb'; rewrite Hb in Ha; rewrite <- Ha.
          cbn [option_map]; unfold po; rewrite Hp, Ho; reflexivity.
        + exfalso; apply (Hfeed x fx k Hx1 Hk (kmem_In K_eq_dec k _ Hm)).
          intros HC; apply Hx; left; exact HC.
      - (* components *)
        intros x f f1 Hx' Hx1.
        destruct (Nat.eq_dec x n) as [->|Hxn].
        + destruct (E3 f Hx') as [Hc _]; rewrite Hc; exact (m_comp _ R n fn f1 Hfn Hx1).
        + destruct (fibers γ x) as [fx|] eqn:Hx.
          * destruct (E1 x fx Hxn Hx) as [H|[H _]]; rewrite H in Hx'; injection Hx' as <-;
              exact (m_comp _ R x fx f1 Hx Hx1).
          * destruct (E2 x f Hx Hx') as [-> _]; exfalso.
            pose proof (wf_names _ _ _ _ W1 _ _ Hx1); pose proof (m_next _ R); lia.
      - (* new fibers *)
        intros m fm Hm' Hm1.
        destruct (Nat.eq_dec m n) as [->|Hmn].
        + destruct (E3 fm Hm') as [Hc _]; rewrite Hc; exact (m_new _ R n fn Hfn Hm1).
        + destruct (fibers γ m) as [fm0|] eqn:Hm.
          * destruct (E1 m fm0 Hmn Hm) as [H|[H _]]; rewrite H in Hm'; injection Hm' as <-;
              exact (m_new _ R m fm0 Hm Hm1).
          * destruct (E2 m fm Hm Hm') as [_ Hsp].
            intros Hneg; apply Hn; intros HZ.
            destruct (fibers γ1 n) as [f1|] eqn:Hf1.
            -- destruct HZ as [HC|HN]; [|congruence].
               apply Hneg; exists (fcomp f1); split; [left; exists n, f1; auto|].
               apply (ss_step Σ prog _ (fcomp fn)); [|exact Hsp].
               rewrite (m_comp _ R n fn f1 Hfn Hf1); constructor.
            -- apply (m_new _ R n fn Hfn Hf1); intros (c & Hc & Hss).
               apply Hneg; exists c; split; [exact Hc|].
               apply (ss_step Σ prog _ (fcomp fn)); [exact Hss|exact Hsp].
      - pose proof (m_next _ R); lia.
      - exact (selffree_step K_eq_dec Σ prog γ γ' ℓ (m_t _ R) (m_sf _ R) Hs).
    Qed.

    (** An insertion of a [SeedC] component keeps the invariant. *)
    Lemma mstep_insert γ γ' c :
      MInv γ -> SeedC c -> step γ (OInsert c) = Some γ' -> MInv γ'.
    Proof.
      intros R Hc Hs.
      pose proof (tw_wf _ _ _ _ Ht1) as W1.
      pose proof (m_next _ R) as Hle.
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
      - exact (tinvw_step K_eq_dec Σ prog γ _ _ (m_t _ R) Hs).
      - intros x Hx; rewrite Old; [exact (m_out _ R x Hx)|].
        intros ->; apply Hx; right; exact New.
      - intros x fx k Hx Hx1 Hk; exact (m_keys _ R x fx k Hx Hx1 Hk).
      - intros x f f1 Hx' Hx1.
        destruct (Nat.eq_dec x (next γ)) as [->|Hxn]; [congruence|].
        rewrite (Old x Hxn) in Hx'; exact (m_comp _ R x f f1 Hx' Hx1).
      - intros m fm Hm' Hm1.
        destruct (Nat.eq_dec m (next γ)) as [->|Hmn].
        + cbn in Hm'; unfold fupd in Hm'; rewrite Nat.eqb_refl in Hm'; injection Hm' as <-.
          intros Hneg; apply Hneg; exists c; split; [right; exact Hc|constructor].
        + rewrite (Old m Hmn) in Hm'; exact (m_new _ R m fm Hm' Hm1).
      - cbn; lia.
      - exact (selffree_step K_eq_dec Σ prog γ _ _ (m_t _ R) (m_sf _ R) Hs).
    Qed.

    (** A disposal, restart or reset at a fiber not outside the reach
        keeps the invariant. *)
    Lemma mstep_at γ γ' ℓ x :
      MInv γ -> (ℓ = ODispose x \/ ℓ = ORestart x \/ ℓ = OReset x) -> ~ ~ InZ x ->
      step γ ℓ = Some γ' -> MInv γ'.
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
      - exact (tinvw_step K_eq_dec Σ prog γ γ' ℓ (m_t _ R) Hs).
      - intros y Hy; assert (y <> x) by (intros ->; exact (Hx Hy)).
        rewrite (Hf y H); exact (m_out _ R y Hy).
      - intros y fy k Hy Hy1 Hk; unfold KeyAgree, Reach.KeyAgree; rewrite Hb.
        exact (m_keys _ R y fy k Hy Hy1 Hk).
      - intros y f f1 Hy' Hy1.
        destruct (Nat.eq_dec y x) as [->|Hyx].
        + destruct (Hc f Hy') as (f0 & H0 & E); rewrite E; exact (m_comp _ R x f0 f1 H0 Hy1).
        + rewrite (Hf y Hyx) in Hy'; exact (m_comp _ R y f f1 Hy' Hy1).
      - intros m fm Hm' Hm1.
        destruct (Nat.eq_dec m x) as [->|Hmx].
        + destruct (Hc fm Hm') as (f0 & H0 & E); rewrite E; exact (m_new _ R x f0 H0 Hm1).
        + rewrite (Hf m Hmx) in Hm'; exact (m_new _ R m fm Hm' Hm1).
      - pose proof (m_next _ R); pose proof (step_next K_eq_dec Σ prog γ γ' ℓ Hs); lia.
      - exact (selffree_step K_eq_dec Σ prog γ γ' ℓ (m_t _ R) (m_sf _ R) Hs).
    Qed.

    (** Runs: lifecycle steps, and the inputs the seed allows. *)
    Inductive MRun : State -> State -> Prop :=
    | mr_nil γ : MRun γ γ
    | mr_life γ ℓ n γa γb : In ℓ (lifecycle_labels n) -> step γ ℓ = Some γa -> MRun γa γb -> MRun γ γb
    | mr_ins γ c γa γb : SeedC c -> step γ (OInsert c) = Some γa -> MRun γa γb -> MRun γ γb
    | mr_at γ ℓ x γa γb : (ℓ = ODispose x \/ ℓ = ORestart x \/ ℓ = OReset x) -> ~ ~ InZ x ->
        step γ ℓ = Some γa -> MRun γa γb -> MRun γ γb.

    Lemma mrun_inv γ γ' : MRun γ γ' -> MInv γ -> MInv γ'.
    Proof.
      induction 1 as [γ|γ ℓ n γa γb Hin Hs _ IH|γ c γa γb Hc Hs _ IH|γ ℓ x γa γb Hl Hx Hs _ IH];
        intros R; [exact R| | |].
      - exact (IH (mstep_life γ γa n ℓ R Hin Hs)).
      - exact (IH (mstep_insert γ γa c R Hc Hs)).
      - exact (IH (mstep_at γ γa ℓ x R Hl Hx Hs)).
    Qed.

    (** L1 over a run with inputs: outside the reach nothing moves. *)
    Theorem outside_frozen_multi γ n :
      MRun γ1 γ -> ~ InZ n ->
      fibers γ n = fibers γ1 n /\ target γ n = target γ1 n /\
      forall ℓ, In ℓ (lifecycle_labels n) -> step γ ℓ = None.
    Proof.
      intros Hr Hn; pose proof (mrun_inv γ1 γ Hr minv_init) as R.
      split; [exact (m_out _ R n Hn)|split].
      - destruct (fibers γ1 n) as [f|] eqn:Hf; [|exfalso; apply Hn; right; exact Hf].
        exact (target_keep γ n f R Hn Hf).
      - intros ℓ Hin; exact (outside_stuck γ n ℓ R Hn Hin).
    Qed.
  End Run.

  (** ** Settled starts *)
  Corollary reach_L1_multi γ0 Seed SeedC γ n :
    TInvW γ0 -> SelfFree Σ prog γ0 -> settled Σ prog γ0 -> MRun γ0 Seed SeedC γ0 γ ->
    ~ InZ Σ prog γ0 (SeedM γ0 Seed SeedC) n ->
    fibers γ n = fibers γ0 n /\ target γ n = target γ0 n /\
    forall ℓ, In ℓ (lifecycle_labels n) -> step γ ℓ = None.
  Proof.
    intros T P S Hr Hn.
    exact (outside_frozen_multi γ0 Seed SeedC T (fun x f Hx _ => S x f Hx) P γ n Hr Hn).
  Qed.

  (** ** Unsettled starts: the unsettled fibers join the seed *)
  Lemma settled_fiber_dec γ n f : settled_fiber γ n f \/ ~ settled_fiber γ n f.
  Proof.
    unfold Progress.settled_fiber.
    destruct (life f) as [[e|]|P acc w|acc w|acc w z].
    - destruct (disposed f); [right; discriminate|left; reflexivity].
    - destruct (disposed f); [right; intros [H _]; discriminate|].
      destruct (target γ n); [right; intros [_ H]; discriminate|left; split; reflexivity].
    - right; intros [].
    - destruct (target γ n) as [w'|]; [|right; discriminate].
      destruct (view_eq_dec K_eq_dec w' w) as [->|Hne]; [left; reflexivity|right; congruence].
    - right; intros [].
  Qed.

  Definition Unsettled (γ0 : State) (n : nat) : Prop :=
    exists f, fibers γ0 n = Some f /\ ~ settled_fiber γ0 n f.

  Corollary reach_L1_unsettled γ0 Seed SeedC γ n :
    TInvW γ0 -> SelfFree Σ prog γ0 ->
    let Seed' := fun x => Seed x \/ Unsettled γ0 x in
    MRun γ0 Seed' SeedC γ0 γ -> ~ InZ Σ prog γ0 (SeedM γ0 Seed' SeedC) n ->
    fibers γ n = fibers γ0 n /\ target γ n = target γ0 n /\
    forall ℓ, In ℓ (lifecycle_labels n) -> step γ ℓ = None.
  Proof.
    intros T P Seed' Hr Hn.
    apply (outside_frozen_multi γ0 Seed' SeedC T); [|exact P|exact Hr|exact Hn].
    intros x f Hx Hc.
    destruct (settled_fiber_dec γ0 x f) as [H|H]; [exact H|exfalso].
    apply Hc; apply cn_seed; left; right; exists f; auto.
  Qed.


End ReachMulti.
