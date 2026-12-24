(** * Reach of one input over a run (docs/properties/LOCALITY.md, L1)

    Start from a settled state [γ0] and apply one input [ℓ] at a fiber
    [n0]: an insertion, a disposal, a forced restart or a reset
    ([InputAt]). Call the resulting state [γ1]. Then every fiber outside
    the reach of [n0] keeps its record, its target and its silence
    along every run of lifecycle steps from [γ1]:

    - [reach_L1]: such a fiber's record at the end of the run is the one
      at [γ0], its target is the one at [γ0], and no lifecycle rule
      applies to it there;
    - [reach_changed]: read the other way, a fiber whose record differs
      at the end of the run is not outside the reach.

    The reach [ConeN γ1 (eq n0)] is a set of fiber names read off [γ1]
    alone, computed from the static component table:

    - the seed [n0];
    - every fiber whose component declares a dependency on a key that a
      reached fiber's component, or a component it may spawn transitively
      ([SpawnStar]), declares it may provide ([FeedsS]);
    - every child of a reached fiber.

    Names absent at [γ1], the fibers the run creates, count as reached
    too ([InZ]). The cone is decided neither by guard nor by schedule, so
    "outside" is stated negatively: a fiber is outside when it cannot
    be in the cone ([~ InZ γ1 (eq n0) n]); the core uses no axioms, so
    membership is not decided.

    The proof keeps one invariant along the run ([RInv]). Outside fibers
    keep their records. The bindings for the keys outside fibers depend
    on keep their pid and owner, and those owners are outside. Fibers
    present at [γ1] keep their component. Every fiber created after
    [γ1] descends, through spawns, from a fiber in the cone. From
    this, an outside fiber sees the target it saw at [γ1], and a settled
    fiber with an unchanged target has no rule ([outside_stuck]): it
    is Inactive, or Active with the target it holds. A step at a reached
    fiber changes a binding only for a key that fiber's component
    provides, and a fiber depending on such a key is reached by
    [FeedsS]. It disposes only its own children, and a child of a
    reached fiber is reached.

    Out of scope here (LOCALITY.md §3.4): reactions ([OReact]) during the
    run are in [ReachReact.v]; other orchestration steps during the run,
    and starts that are not settled, in [ReachMulti.v]. *)

From Stdlib Require Import List Bool Lia PeanoNat.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence Dynamic.
From Cordis Require Summary.
Import ListNotations.

(** ** What a lifecycle step does, without a rank

    [Termination.lstep_effects] carries the global [Hrank], but uses it
    only once: a fiber never holds a spawn item for itself, because its
    component does not spawn (or react to) itself.
    [Termination.lstep_effects_irr_w] takes just that ([Hirr]);
    [lstep_effects_irr] is its [TInvW] form; [irr_of_rank] and [irr_of_wf]
    derive [Hirr] from a rank or from the well-foundedness of [Above]. A provide cycle
    elsewhere in the component table (two components providing a key the
    other depends on) breaks [Hrank] but not [Hirr]. What the proof
    really uses is that the stepper holds no spawn item for itself
    ([Termination.lstep_effects_own_w]). That also follows from a fact
    about states: a parent is named below its child ([Summary.ParLt]),
    kept by every step and true at [init]. [SelfFree] is either one; it
    is kept by every step ([selffree_step]), and the theorems of the reach
    family take it of the start state. So a component may spawn copies of
    itself, as long as the start is reachable ([reachable_tinv_par]). *)
Section Irr.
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
  Local Notation acc_of := (acc_of Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation target := (target Σ prog).
  Local Notation SpawnIn := (SpawnIn Σ).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation TInvW := (TInvW K_eq_dec Σ prog).
  Local Notation Effects := (Effects K_eq_dec Σ prog).

  Hypothesis Hirr : forall c, ~ Spawns Σ prog c c.

  Lemma lstep_effects_irr (γ γ' : State) (n : nat) (ℓ : @Label C) (fn : Fiber) :
    TInvW γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' ->
    fibers γ n = Some fn -> Effects γ γ' n fn.
  Proof. exact (lstep_effects_irr_w K_eq_dec Σ prog Hirr γ γ' n ℓ fn). Qed.
End Irr.

Lemma irr_of_rank {K} (Σ : Service) {C} (prog : C -> @Component K Σ C) rank :
  (forall c c', Above Σ prog c c' -> rank c < rank c') -> forall c, ~ Spawns Σ prog c c.
Proof. intros H c Hs; pose proof (H c c (or_intror Hs)); lia. Qed.

Lemma irr_of_wf {K} (Σ : Service) {C} (prog : C -> @Component K Σ C) :
  well_founded (fun c' c => Above Σ prog c c') -> forall c, ~ Spawns Σ prog c c.
Proof.
  intros Hwf c; induction (Hwf c) as [c _ IH]; intros Hs.
  exact (IH c (or_intror Hs) Hs).
Qed.

Section Self.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation TInvW := (TInvW K_eq_dec Σ prog).

  (** No fiber holds a spawn item for itself, two ways: no component
      spawns (or reacts with) itself, or a parent is named below its
      child. *)
  Definition SelfFree (γ : State) : Prop :=
    (forall c, ~ Spawns Σ prog c c) \/ Summary.ParLt Σ γ.

  Lemma selffree_step γ γ' ℓ : TInvW γ -> SelfFree γ -> step γ ℓ = Some γ' -> SelfFree γ'.
  Proof.
    intros T [H|P] Hs; [left; exact H|right].
    exact (Summary.parlt_step K_eq_dec Σ prog γ γ' ℓ (tw_wf _ _ _ _ T) P Hs).
  Qed.

  Lemma selffree_own γ n fn :
    TInvW γ -> SelfFree γ -> fibers γ n = Some fn -> ~ In (USpawn Σ n) (acc_of (life fn)).
  Proof.
    intros T [H|P] Hn Hin.
    - exact (H _ (i2_spawn Σ prog γ (tw_inv2 _ _ _ _ T) n fn n fn Hn Hin Hn)).
    - pose proof (tw_so _ _ _ _ T n fn n fn Hn Hin Hn) as Hp.
      pose proof (P n fn n Hn Hp); lia.
  Qed.

  Lemma lstep_effects_sf γ γ' n ℓ fn :
    TInvW γ -> SelfFree γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' ->
    fibers γ n = Some fn -> Effects K_eq_dec Σ prog γ γ' n fn.
  Proof.
    intros T S Hin Hs Hn.
    exact (lstep_effects_own_w K_eq_dec Σ prog γ γ' n ℓ fn T (selffree_own γ n fn T S Hn) Hin Hs Hn).
  Qed.

  (** Every reachable state meets [TInvW] and [ParLt]. *)
  Lemma reachable_tinv_par γ : Summary.Reachable K_eq_dec Σ prog γ -> TInvW γ /\ Summary.ParLt Σ γ.
  Proof.
    assert (G : forall ls γ0 γ, TInvW γ0 -> Summary.ParLt Σ γ0 ->
                  run_labels K_eq_dec Σ prog γ0 ls = Some γ -> TInvW γ /\ Summary.ParLt Σ γ).
    { induction ls as [|ℓ ls IH]; intros γ0 γ2 T P H; cbn in H; [injection H as <-; auto|].
      destruct (step γ0 ℓ) as [γa|] eqn:Hs; [|discriminate].
      exact (IH γa γ2 (tinvw_step K_eq_dec Σ prog γ0 γa ℓ T Hs)
               (Summary.parlt_step K_eq_dec Σ prog γ0 γa ℓ (tw_wf _ _ _ _ T) P Hs) H). }
    intros [ls Hr].
    exact (G ls _ γ (tinvw_init K_eq_dec Σ prog)
             (Summary.i0_par _ _ _ _ (Summary.inv0_init K_eq_dec Σ prog)) Hr).
  Qed.
End Self.

Section Reach.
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
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation target := (target Σ prog).
  Local Notation visible := (@visible K Σ C).
  Local Notation resolve := (@resolve K Σ C).
  Local Notation settled_fiber := (settled_fiber Σ prog).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation LRun := (LRun K_eq_dec Σ prog).

  Local Notation SelfFree := (SelfFree Σ prog).

  Local Notation TInvW := (TInvW K_eq_dec Σ prog).

  (** ** Targets read through bindings *)

  Definition po b := (pid b, owner b).

  (** The binding for [k] has the same pid and owner in both states. *)
  Definition KeyAgree (γ γ' : State) (k : K) : Prop :=
    option_map po (binds γ k) = option_map po (binds γ' k).

  Lemma visible_eq γ γ' k :
    KeyAgree γ γ' k ->
    (forall b, binds γ k = Some b -> fibers γ (owner b) = fibers γ' (owner b)) ->
    visible γ k = visible γ' k.
  Proof.
    unfold KeyAgree, visible, Calculus.visible; intros Ha Hf.
    destruct (binds γ k) as [b|] eqn:Hb, (binds γ' k) as [b'|] eqn:Hb';
      cbn [option_map] in Ha; try discriminate; [|reflexivity].
    unfold po in Ha; injection Ha as Hp Ho.
    rewrite (Hf b eq_refl), Ho, Hp; reflexivity.
  Qed.

  Lemma resolve_eq γ γ' ks :
    (forall k, In k ks -> visible γ k = visible γ' k) -> resolve γ ks = resolve γ' ks.
  Proof.
    induction ks as [|k ks IH]; intros H; cbn; [reflexivity|].
    rewrite (H k (or_introl eq_refl)), IH; [reflexivity|].
    intros k' Hk'; apply H; right; exact Hk'.
  Qed.

  Lemma target_eq γ γ' n f :
    fibers γ n = Some f -> fibers γ' n = Some f ->
    (forall k, In k (cdeps (fcomp f)) -> visible γ k = visible γ' k) ->
    target γ n = target γ' n.
  Proof.
    intros H H' Hv; unfold Calculus.target; rewrite H, H'.
    destruct (disposed f); [reflexivity|].
    apply resolve_eq; exact Hv.
  Qed.

  Lemma settled_fiber_eq γ γ' n f :
    target γ n = target γ' n -> settled_fiber γ n f -> settled_fiber γ' n f.
  Proof. intros Ht; unfold Progress.settled_fiber; rewrite Ht; exact (fun H => H). Qed.

  (** A settled fiber has no lifecycle rule. *)
  Lemma settled_stuck γ n f ℓ :
    fibers γ n = Some f -> settled_fiber γ n f -> In ℓ (lifecycle_labels n) ->
    step γ ℓ = None.
  Proof.
    intros Hn Hs Hin; unfold Progress.settled_fiber in Hs.
    destruct (life f) as [[e|]|P acc w|acc w|acc w z] eqn:Hl; try contradiction;
      cbn in Hin; repeat (destruct Hin as [<-|Hin]; [cbn [step]; rewrite Hn, Hl|]);
      try contradiction; try reflexivity.
    - rewrite Hs; reflexivity.
    - destruct Hs as [_ Ht]; rewrite Ht; reflexivity.
    - destruct Hs as [Hd _]; rewrite Hd; reflexivity.
    - unfold Calculus.target_is; rewrite Hs.
      destruct (view_eq_dec K_eq_dec w w); [reflexivity|congruence].
  Qed.

  Lemma lstep_present γ γ' n ℓ :
    In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> exists fn, fibers γ n = Some fn.
  Proof.
    intros Hin Hs; destruct (fibers γ n) as [fn|] eqn:Hn; [exists fn; reflexivity|].
    rewrite (step_absent K_eq_dec Σ prog γ n ℓ Hn Hin) in Hs; discriminate.
  Qed.

  (** ** The static reach *)

  (** [SpawnStar c e]: a fiber of [c] may come to have a descendant of
      [e] through spawns written in component bodies. *)
  Inductive SpawnStar : C -> C -> Prop :=
  | ss_refl c : SpawnStar c c
  | ss_step c d e : SpawnStar c d -> SpawnIn Σ e (cbody d) -> SpawnStar c e.

  (** [FeedsS c d]: [c] or a component it may spawn declares it may
      provide a key [d] declares it depends on. *)
  Definition FeedsS (c d : C) : Prop :=
    exists e k, SpawnStar c e /\ In k (cprovs e) /\ In k (cdeps d).

  Section Run.
    Variable γ1 : State.
    Variable Seed : nat -> Prop.

    Inductive ConeN : nat -> Prop :=
    | cn_seed n : Seed n -> ConeN n
    | cn_feed m n fm fn :
        ConeN m -> fibers γ1 m = Some fm -> fibers γ1 n = Some fn ->
        FeedsS (fcomp fm) (fcomp fn) -> ConeN n
    | cn_child n m fn :
        fibers γ1 n = Some fn -> parent fn = Some m -> ConeN m -> ConeN n.

    (** Reached, or not yet present at [γ1]. *)
    Definition InZ (n : nat) : Prop := ConeN n \/ fibers γ1 n = None.

    Record RInv (γ : State) : Prop := {
      r_t : TInvW γ;
      r_out : forall n, ~ InZ n -> fibers γ n = fibers γ1 n;
      r_keys : forall n fn k, ~ InZ n -> fibers γ1 n = Some fn ->
        In k (cdeps (fcomp fn)) -> KeyAgree γ γ1 k;
      r_comp : forall n f f1, fibers γ n = Some f -> fibers γ1 n = Some f1 ->
        fcomp f = fcomp f1;
      r_new : forall m fm, fibers γ m = Some fm -> fibers γ1 m = None ->
        ~ ~ (exists m0 f0, ConeN m0 /\ fibers γ1 m0 = Some f0 /\
                           SpawnStar (fcomp f0) (fcomp fm));
      r_next : next γ1 <= next γ }.

    Hypothesis Ht1 : TInvW γ1.
    Hypothesis Hout : forall n f, fibers γ1 n = Some f -> ~ ConeN n -> settled_fiber γ1 n f.

    Lemma rinv_init : RInv γ1.
    Proof.
      constructor; auto.
      - intros; reflexivity.
      - intros n f f1 H H1; rewrite H in H1; injection H1 as ->; reflexivity.
      - intros m fm H H1; congruence.
    Qed.

    (** A key an outside fiber depends on is owned, if bound, outside. *)
    Lemma owner_out n fn k b :
      ~ InZ n -> fibers γ1 n = Some fn -> In k (cdeps (fcomp fn)) ->
      binds γ1 k = Some b -> ~ InZ (owner b).
    Proof.
      intros Hn Hf Hk Hb.
      destruct (wf_bind _ _ _ _ (tw_wf _ _ _ _ Ht1) k b Hb) as (fo & Ho & _ & Hkm & _).
      intros [Hc|Hno]; [|congruence].
      apply Hn; left; apply (cn_feed (owner b) n fo fn Hc Ho Hf).
      exists (fcomp fo), k; split; [constructor|split; [|exact Hk]].
      exact (kmem_In K_eq_dec k _ Hkm).
    Qed.

    Lemma target_keep γ n f :
      RInv γ -> ~ InZ n -> fibers γ1 n = Some f -> target γ n = target γ1 n.
    Proof.
      intros R Hn Hf.
      apply (target_eq γ γ1 n f); [rewrite (r_out _ R n Hn); exact Hf|exact Hf|].
      intros k Hk; pose proof (r_keys _ R n f k Hn Hf Hk) as Ha.
      apply visible_eq; [exact Ha|].
      intros b Hb; unfold KeyAgree in Ha; rewrite Hb in Ha.
      destruct (binds γ1 k) as [b1|] eqn:Hb1; cbn [option_map] in Ha; [|discriminate].
      unfold po in Ha; injection Ha as _ Ho; rewrite Ho.
      exact (r_out _ R _ (owner_out n f k b1 Hn Hf Hk Hb1)).
    Qed.

    Lemma outside_stuck γ n ℓ :
      RInv γ -> ~ InZ n -> In ℓ (lifecycle_labels n) -> step γ ℓ = None.
    Proof.
      intros R Hn Hin.
      destruct (fibers γ1 n) as [f|] eqn:Hf; [|exfalso; apply Hn; right; exact Hf].
      apply (settled_stuck γ n f ℓ); [rewrite (r_out _ R n Hn); exact Hf| |exact Hin].
      apply (settled_fiber_eq γ1 γ n f); [symmetry; exact (target_keep γ n f R Hn Hf)|].
      exact (Hout n f Hf (fun Hc => Hn (or_introl Hc))).
    Qed.

    (** One lifecycle step keeps the invariant, given what the step does
        ([reach_step_eff] needs no [SelfFree]; the other files of the
        reach family use it with their own invariants). *)
    Lemma reach_step_eff γ γ' n ℓ fn :
      RInv γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> fibers γ n = Some fn ->
      Termination.Effects K_eq_dec Σ prog γ γ' n fn -> RInv γ'.
    Proof.
      intros R Hin Hs Hfn EF.
      assert (Hn : ~ ~ InZ n).
      { intros Hn; rewrite (outside_stuck γ n ℓ R Hn Hin) in Hs; discriminate. }
      destruct EF as (E1 & E2 & E3 & E4 & E5).
      pose proof (step_next K_eq_dec Σ prog γ γ' ℓ Hs) as Hnext.
      pose proof (tw_wf _ _ _ _ Ht1) as W1.
      (* a key the stepping fiber provides feeds reached fibers only *)
      assert (Hfeed : forall x fx k, fibers γ1 x = Some fx -> In k (cdeps (fcomp fx)) ->
                 In k (cprovs (fcomp fn)) -> ~ ~ ConeN x).
      { intros x fx k Hx Hk Hp Hc; apply Hn; intros HZ.
        destruct (fibers γ1 n) as [f1|] eqn:Hf1.
        - destruct HZ as [HC|HN]; [|congruence].
          apply Hc; apply (cn_feed n x f1 fx HC Hf1 Hx).
          exists (fcomp f1), k; split; [constructor|split; [|exact Hk]].
          rewrite <- (r_comp _ R n fn f1 Hfn Hf1); exact Hp.
        - apply (r_new _ R n fn Hfn Hf1); intros (m0 & f0 & HC & Hf0 & Hss).
          apply Hc; apply (cn_feed m0 x f0 fx HC Hf0 Hx).
          exists (fcomp fn), k; split; [exact Hss|split; [exact Hp|exact Hk]]. }
      constructor.
      - exact (tinvw_step K_eq_dec Σ prog γ γ' ℓ (r_t _ R) Hs).
      - (* outside records *)
        intros x Hx.
        assert (Hxn : x <> n) by (intros ->; exact (Hn Hx)).
        destruct (fibers γ1 x) as [fx|] eqn:Hx1; [|exfalso; apply Hx; right; exact Hx1].
        pose proof (r_out _ R x Hx) as Hxγ; rewrite Hx1 in Hxγ.
        destruct (E1 x fx Hxn Hxγ) as [H|[H Hsp]]; [exact H|exfalso].
        pose proof (tw_so _ _ _ _ (r_t _ R) n fn x fx Hfn Hsp Hxγ) as Hpar.
        apply Hn; intros [HC|HN].
        + apply Hx; left; exact (cn_child x n fx Hx1 Hpar HC).
        + destruct (wf_parent _ _ _ _ W1 x fx n Hx1 Hpar) as (fq & Hq & _); congruence.
      - (* bindings outside fibers read *)
        intros x fx k Hx Hx1 Hk.
        pose proof (r_keys _ R x fx k Hx Hx1 Hk) as Ha.
        destruct (E5 k) as [H|[(b & b' & Hb & Hb' & Hp & Ho)|Hm]].
        + unfold KeyAgree; rewrite H; exact Ha.
        + unfold KeyAgree in *; rewrite Hb'; rewrite Hb in Ha; rewrite <- Ha.
          cbn [option_map]; unfold po; rewrite Hp, Ho; reflexivity.
        + exfalso; apply (Hfeed x fx k Hx1 Hk (kmem_In K_eq_dec k _ Hm)).
          intros HC; apply Hx; left; exact HC.
      - (* components *)
        intros x f f1 Hx' Hx1.
        destruct (Nat.eq_dec x n) as [->|Hxn].
        + destruct (E3 f Hx') as [Hc _]; rewrite Hc; exact (r_comp _ R n fn f1 Hfn Hx1).
        + destruct (fibers γ x) as [fx|] eqn:Hx.
          * destruct (E1 x fx Hxn Hx) as [H|[H _]]; rewrite H in Hx'; injection Hx' as <-;
              exact (r_comp _ R x fx f1 Hx Hx1).
          * destruct (E2 x f Hx Hx') as [-> _]; exfalso.
            pose proof (wf_names _ _ _ _ W1 _ _ Hx1); pose proof (r_next _ R); lia.
      - (* new fibers descend from the cone *)
        intros m fm Hm' Hm1.
        destruct (Nat.eq_dec m n) as [->|Hmn].
        + destruct (E3 fm Hm') as [Hc _]; rewrite Hc; exact (r_new _ R n fn Hfn Hm1).
        + destruct (fibers γ m) as [fm0|] eqn:Hm.
          * destruct (E1 m fm0 Hmn Hm) as [H|[H _]]; rewrite H in Hm'; injection Hm' as <-;
              exact (r_new _ R m fm0 Hm Hm1).
          * destruct (E2 m fm Hm Hm') as [_ Hsp].
            intros Hneg; apply Hn; intros HZ.
            destruct (fibers γ1 n) as [f1|] eqn:Hf1.
            -- destruct HZ as [HC|HN]; [|congruence].
               apply Hneg; exists n, f1; split; [exact HC|split; [exact Hf1|]].
               apply (ss_step _ (fcomp fn)); [|exact Hsp].
               rewrite (r_comp _ R n fn f1 Hfn Hf1); constructor.
            -- apply (r_new _ R n fn Hfn Hf1); intros (m0 & f0 & HC & Hf0 & Hss).
               apply Hneg; exists m0, f0; split; [exact HC|split; [exact Hf0|]].
               apply (ss_step _ (fcomp fn)); [exact Hss|exact Hsp].
      - pose proof (r_next _ R); lia.
    Qed.

    Lemma reach_step γ γ' n ℓ :
      RInv γ -> SelfFree γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> RInv γ' /\ SelfFree γ'.
    Proof.
      intros R S Hin Hs.
      destruct (lstep_present γ γ' n ℓ Hin Hs) as [fn Hfn].
      split; [|exact (selffree_step K_eq_dec Σ prog γ γ' ℓ (r_t _ R) S Hs)].
      exact (reach_step_eff γ γ' n ℓ fn R Hin Hs Hfn
               (lstep_effects_sf K_eq_dec Σ prog γ γ' n ℓ fn (r_t _ R) S Hin Hs Hfn)).
    Qed.

    Lemma reach_run γ γ' : LRun γ γ' -> RInv γ -> SelfFree γ -> RInv γ' /\ SelfFree γ'.
    Proof.
      induction 1 as [γ|γ ℓ γa γb [n Hin] Hs _ IH]; intros R S; [auto|].
      destruct (reach_step γ γa n ℓ R S Hin Hs) as [R' S']; exact (IH R' S').
    Qed.

    (** L1 from [γ1]: outside the reach nothing moves. *)
    Theorem outside_frozen γ n :
      SelfFree γ1 -> LRun γ1 γ -> ~ InZ n ->
      fibers γ n = fibers γ1 n /\ target γ n = target γ1 n /\
      forall ℓ, In ℓ (lifecycle_labels n) -> step γ ℓ = None.
    Proof.
      intros S1 Hr Hn; destruct (reach_run γ1 γ Hr rinv_init S1) as [R _].
      split; [exact (r_out _ R n Hn)|split].
      - destruct (fibers γ1 n) as [f|] eqn:Hf; [|exfalso; apply Hn; right; exact Hf].
        exact (target_keep γ n f R Hn Hf).
      - intros ℓ Hin; exact (outside_stuck γ n ℓ R Hn Hin).
    Qed.
  End Run.

  (** ** One input at a settled state *)

  Definition InputAt (γ0 : State) (ℓ : @Label C) (n0 : nat) : Prop :=
    (exists c, ℓ = OInsert c /\ n0 = next γ0) \/
    ℓ = ODispose n0 \/ ℓ = ORestart n0 \/ ℓ = OReset n0.

  Lemma input_shape γ0 γ1 ℓ n0 :
    InputAt γ0 ℓ n0 -> step γ0 ℓ = Some γ1 ->
    binds γ1 = binds γ0 /\ forall x, x <> n0 -> fibers γ1 x = fibers γ0 x.
  Proof.
    intros [(c & -> & ->) | [ -> | [ -> | -> ]]] Hs; cbn [step] in Hs.
    - match type of Hs with context [if ?b then _ else _] => destruct b end; [discriminate|]; injection Hs as <-.
      split; [reflexivity|]; intros x Hx; cbn; unfold fupd.
      destruct (Nat.eqb_spec x (next γ0)); [contradiction|reflexivity].
    - destruct (fibers γ0 n0) as [f|]; [|discriminate]; injection Hs as <-.
      split; [reflexivity|]; intros x Hx; cbn; unfold fupd.
      destruct (Nat.eqb_spec x n0); [contradiction|reflexivity].
    - destruct (fibers γ0 n0) as [f|]; [|discriminate].
      destruct (disposed f); [discriminate|].
      destruct (life f); try discriminate; injection Hs as <-;
        (split; [reflexivity|]; intros x Hx; cbn; unfold fupd;
         destruct (Nat.eqb_spec x n0); [contradiction|reflexivity]).
    - destruct (fibers γ0 n0) as [f|]; [|discriminate].
      destruct (life f) as [[e|]| | |]; try discriminate; injection Hs as <-.
      split; [reflexivity|]; intros x Hx; cbn; unfold fupd.
      destruct (Nat.eqb_spec x n0); [contradiction|reflexivity].
  Qed.

  (** Outside the reach of [n0], [γ1] reads as [γ0]: same record, same
      target, so still settled. *)
  Lemma input_frame γ0 γ1 ℓ n0 x f :
    TInvW γ1 -> InputAt γ0 ℓ n0 -> step γ0 ℓ = Some γ1 ->
    fibers γ1 x = Some f -> ~ ConeN γ1 (eq n0) x ->
    fibers γ0 x = Some f /\ target γ1 x = target γ0 x.
  Proof.
    intros Ht1 Hi Hs Hx Hc.
    destruct (input_shape γ0 γ1 ℓ n0 Hi Hs) as [Hb Hf].
    assert (Hxn : x <> n0) by (intros ->; apply Hc; constructor; reflexivity).
    assert (Hx0 : fibers γ0 x = Some f) by (rewrite <- (Hf x Hxn); exact Hx).
    split; [exact Hx0|].
    apply (target_eq γ1 γ0 x f Hx Hx0); intros k Hk.
    apply visible_eq; [unfold KeyAgree; rewrite Hb; reflexivity|].
    intros b Hbk; apply Hf; intros Ho.
    destruct (wf_bind _ _ _ _ (tw_wf _ _ _ _ Ht1) k b Hbk) as (fo & Hfo & _ & Hkm & _).
    apply Hc; apply (cn_feed γ1 (eq n0) (owner b) x fo f); [constructor; symmetry; exact Ho|exact Hfo|exact Hx|].
    exists (fcomp fo), k; split; [constructor|split; [|exact Hk]].
    exact (kmem_In K_eq_dec k _ Hkm).
  Qed.

  (** After one input at a settled state, every fiber outside the reach
      is settled at [γ1]: the hypothesis [outside_frozen] needs. *)
  Lemma input_out γ0 ℓ n0 γ1 :
    TInvW γ0 -> settled Σ prog γ0 -> InputAt γ0 ℓ n0 -> step γ0 ℓ = Some γ1 ->
    forall x f, fibers γ1 x = Some f -> ~ ConeN γ1 (eq n0) x -> settled_fiber γ1 x f.
  Proof.
    intros Ht0 Hset Hi Hs x f Hx Hc.
    pose proof (tinvw_step K_eq_dec Σ prog γ0 γ1 ℓ Ht0 Hs) as Ht1.
    destruct (input_frame γ0 γ1 ℓ n0 x f Ht1 Hi Hs Hx Hc) as [Hx0 Ht].
    apply (settled_fiber_eq γ0 γ1 x f); [symmetry; exact Ht|exact (Hset x f Hx0)].
  Qed.

  (** L1. One input at a settled state, then any run of lifecycle steps:
      a fiber outside the input's reach keeps the record and the target
      it had before the input, and no lifecycle rule applies to it. In
      particular an outside fiber that was Active stays Active with the
      same view, and one that was Inactive is never begun. *)
  Theorem reach_L1 γ0 ℓ n0 γ1 γ n :
    TInvW γ0 -> SelfFree γ0 -> settled Σ prog γ0 -> InputAt γ0 ℓ n0 -> step γ0 ℓ = Some γ1 ->
    LRun γ1 γ -> ~ InZ γ1 (eq n0) n ->
    fibers γ n = fibers γ0 n /\ target γ n = target γ0 n /\
    forall ℓ', In ℓ' (lifecycle_labels n) -> step γ ℓ' = None.
  Proof.
    intros Ht0 S0 Hset Hi Hs Hr Hn.
    pose proof (tinvw_step K_eq_dec Σ prog γ0 γ1 ℓ Ht0 Hs) as Ht1.
    pose proof (selffree_step K_eq_dec Σ prog γ0 γ1 ℓ Ht0 S0 Hs) as S1.
    pose proof (input_out γ0 ℓ n0 γ1 Ht0 Hset Hi Hs) as Hout.
    destruct (outside_frozen γ1 (eq n0) Ht1 Hout γ n S1 Hr Hn) as (Hf & Ht & Hst).
    destruct (fibers γ1 n) as [f|] eqn:Hf1; [|exfalso; apply Hn; right; exact Hf1].
    destruct (input_frame γ0 γ1 ℓ n0 n f Ht1 Hi Hs Hf1 (fun Hc => Hn (or_introl Hc)))
      as [Hx0 Ht0'].
    split; [rewrite Hf, Hx0; reflexivity|split; [rewrite Ht, Ht0'; reflexivity|exact Hst]].
  Qed.

  (** The same read the other way: whatever changed is not outside. *)
  Corollary reach_changed γ0 ℓ n0 γ1 γ n :
    TInvW γ0 -> SelfFree γ0 -> settled Σ prog γ0 -> InputAt γ0 ℓ n0 -> step γ0 ℓ = Some γ1 ->
    LRun γ1 γ -> fibers γ n <> fibers γ0 n -> ~ ~ InZ γ1 (eq n0) n.
  Proof.
    intros Ht0 S0 Hset Hi Hs Hr Hd Hn.
    apply Hd; exact (proj1 (reach_L1 γ0 ℓ n0 γ1 γ n Ht0 S0 Hset Hi Hs Hr Hn)).
  Qed.

  (** L1 at a reachable settled state: no hypothesis on the components
      (not even bounded bodies), and a component may spawn copies of
      itself. *)
  Corollary reach_L1_reachable γ0 ℓ n0 γ1 γ n :
    Summary.Reachable K_eq_dec Σ prog γ0 -> settled Σ prog γ0 ->
    InputAt γ0 ℓ n0 -> step γ0 ℓ = Some γ1 ->
    LRun γ1 γ -> ~ InZ γ1 (eq n0) n ->
    fibers γ n = fibers γ0 n /\ target γ n = target γ0 n /\
    forall ℓ', In ℓ' (lifecycle_labels n) -> step γ ℓ' = None.
  Proof.
    intros Hre; destruct (reachable_tinv_par K_eq_dec Σ prog γ0 Hre) as [T P].
    exact (reach_L1 γ0 ℓ n0 γ1 γ n T (or_intror P)).
  Qed.
End Reach.
