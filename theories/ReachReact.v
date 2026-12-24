(** * Reach with reactions in the run (docs/properties/LOCALITY.md §7 step 4)

    [Reach.v] lets only lifecycle steps follow the input. Here the run
    may also contain reactions ([OReact x i]), at any fiber, inside or
    outside the reach, at any point. Each reaction is an input of its
    own. Its reach is the handler's: the fibers that depend on a key the
    handler, or what it may spawn or react with, may provide. The
    reacting fiber itself stays where it was, Active with the same view;
    it only gains the spawn item for its new child.

    The reach [ConeR γ1 S0 Fired] is read off [γ1] and the reactions
    that fire ([Fired x i]):

    - the seeds [S0] (the input fiber, or none);
    - every fiber whose component depends on a key that a fired
      handler may provide, through spawns and reactions ([RStar]);
    - every fiber fed by a reached fiber ([FeedsR], as [FeedsS] but
      through reactions as well as spawns);
    - every child of a reached fiber.

    Names absent at [γ1] count as reached ([InR]). Outside the reach a
    fiber keeps its component, parent and disposal flag. Its life is
    unchanged, or it was Active and stays Active with the same view,
    with reaction spawn items pushed on its undo list ([Grown]). Its
    target is unchanged and no lifecycle rule applies to it.

    - [reach_react]: from a settled state, a run of lifecycle steps and
      reactions. This covers a reaction as the single input.
    - [reach_L1_react]: one input ([InputAt]) at a settled state, then
      such a run. When no reaction fires this is [Reach.reach_L1],
      except that the reach follows a reached fiber's possible
      reactions too.

    The start state is [Reach.SelfFree]: no component spawns itself, or
    (as at every reachable state) a parent is named below its child. *)

From Stdlib Require Import List Bool Lia PeanoNat.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence Dynamic Reach.
Import ListNotations.

Section ReachReact.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation is_active := (is_active Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation target := (target Σ prog).
  Local Notation visible := (@visible K Σ C).
  Local Notation resolve := (@resolve K Σ C).
  Local Notation mkFiber := (@mkFiber K Σ C).
  Local Notation settled_fiber := (settled_fiber Σ prog).
  Local Notation KeyAgree := (@KeyAgree K Σ C).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation creacts c := (reacts Σ (prog c)).


  Local Notation TInvW := (TInvW K_eq_dec Σ prog).

  (** ** Spawns and reactions *)

  (** [RStar c e]: a fiber of [c] may come to have a descendant of [e],
      through spawns in component bodies or reaction handlers. *)
  Inductive RStar : C -> C -> Prop :=
  | rs_refl c : RStar c c
  | rs_spawn c d e : RStar c d -> SpawnIn Σ e (cbody d) -> RStar c e
  | rs_react c d e : RStar c d -> In e (creacts d) -> RStar c e.

  Definition FeedsR (c d : C) : Prop :=
    exists e k, RStar c e /\ In k (cprovs e) /\ In k (cdeps d).

  Lemma spawn_rstar c d : SpawnStar Σ prog c d -> RStar c d.
  Proof. induction 1; [constructor|eapply rs_spawn; eassumption]. Qed.

  Definition AllSpawn (pre : list Undo) : Prop :=
    forall u, In u pre -> exists m, u = USpawn Σ m.

  (** [f] is [f1], up to reaction spawn items pushed on an Active undo
      list. *)
  Definition Grown (f1 f : Fiber) : Prop :=
    fcomp f = fcomp f1 /\ parent f = parent f1 /\ disposed f = disposed f1 /\
    (life f = life f1 \/
     exists acc w pre, life f1 = Active Σ acc w /\ life f = Active Σ (pre ++ acc) w /\
                       AllSpawn pre).

  Lemma grown_refl f : Grown f f.
  Proof. repeat split; left; reflexivity. Qed.

  Lemma grown_active f1 f : Grown f1 f -> is_active (life f) = is_active (life f1).
  Proof.
    intros (_ & _ & _ & [E|(acc & w & pre & E1 & E & _)]); rewrite E; [reflexivity|].
    rewrite E1; reflexivity.
  Qed.

  Lemma grown_react f1 f acc w m :
    Grown f1 f -> life f = Active Σ acc w ->
    Grown f1 (mkFiber (fcomp f) (parent f) (disposed f) (Active Σ (USpawn Σ m :: acc) w)).
  Proof.
    intros (Hc & Hp & Hd & HL) Hl; cbn [Calculus.comp Calculus.parent Calculus.disposed Calculus.life].
    split; [exact Hc|split; [exact Hp|split; [exact Hd|right]]].
    destruct HL as [E|(acc0 & w0 & pre & E1 & E2 & Ha)].
    - exists acc, w, [USpawn Σ m]; split; [rewrite <- E; exact Hl|split; [reflexivity|]].
      intros u [<-|[]]; eexists; reflexivity.
    - rewrite Hl in E2; injection E2 as Ea Ew; subst acc w.
      exists acc0, w0, (USpawn Σ m :: pre); split; [exact E1|split; [reflexivity|]].
      intros u [<-|Hu]; [eexists; reflexivity|exact (Ha u Hu)].
  Qed.

  Lemma resolve_same γ γ' ks :
    (forall k, In k ks -> visible γ k = visible γ' k) -> resolve γ ks = resolve γ' ks.
  Proof.
    induction ks as [|k ks IH]; intros H; cbn; [reflexivity|].
    rewrite (H k (or_introl eq_refl)), IH; [reflexivity|].
    intros k' Hk'; apply H; right; exact Hk'.
  Qed.

  Lemma settled_grown γ γ1 n f1 f :
    Grown f1 f -> target γ n = target γ1 n -> settled_fiber γ1 n f1 -> settled_fiber γ n f.
  Proof.
    intros (_ & _ & Hd & [E|(acc & w & pre & E1 & E2 & _)]) Ht H;
      unfold Progress.settled_fiber in *.
    - rewrite E, Hd, Ht; exact H.
    - rewrite E2, Ht; rewrite E1 in H; exact H.
  Qed.

  (** What a reaction step does. *)
  Lemma react_shape γ γ' x i :
    TInvW γ -> step γ (OReact x i) = Some γ' ->
    exists f acc w c, fibers γ x = Some f /\ life f = Active Σ acc w /\
      nth_error (creacts (fcomp f)) i = Some c /\ x <> next γ /\
      fibers γ' x = Some (mkFiber (fcomp f) (parent f) (disposed f)
                                  (Active Σ (USpawn Σ (next γ) :: acc) w)) /\
      fibers γ' (next γ) = Some (mkFiber c (Some x) false (Inactive Σ None)) /\
      (forall y, y <> x -> y <> next γ -> fibers γ' y = fibers γ y) /\
      binds γ' = binds γ /\ next γ' = S (next γ).
  Proof.
    intros T Hs; cbn [step] in Hs.
    destruct (fibers γ x) as [f|] eqn:Hf; [|discriminate].
    destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
    destruct (nth_error (creacts (fcomp f)) i) as [c|] eqn:Hc; [|discriminate].
    match type of Hs with context [if ?b then _ else _] => destruct b end; [discriminate|].
    injection Hs as <-.
    assert (Hx : x <> next γ).
    { pose proof (wf_names _ _ _ _ (tw_wf _ _ _ _ T) x f Hf); lia. }
    exists f, acc, w, c; split; [reflexivity|split; [exact Hl|split; [exact Hc|split; [exact Hx|]]]].
    split; [rewrite fibers_set_life, Nat.eqb_refl; reflexivity|].
    split.
    - rewrite fibers_set_life; destruct (Nat.eqb_spec (next γ) x) as [E|_]; [congruence|].
      cbn; unfold fupd; rewrite Nat.eqb_refl; reflexivity.
    - split; [|split; reflexivity].
      intros y Hyx Hym; rewrite fibers_set_life; destruct (Nat.eqb_spec y x) as [E|_]; [congruence|].
      cbn; unfold fupd; destruct (Nat.eqb_spec y (next γ)); [congruence|reflexivity].
  Qed.

  (** ** The reach with reactions *)

  Section Run.
    Variable γ1 : State.
    Variable S0 : nat -> Prop.
    Variable Fired : nat -> nat -> Prop.

    (** A handler fired at a fiber present at [γ1]. *)
    Definition Handler (e : C) : Prop :=
      exists x i fx, Fired x i /\ fibers γ1 x = Some fx /\ nth_error (creacts (fcomp fx)) i = Some e.

    Definition Seed (n : nat) : Prop :=
      S0 n \/ exists e fn, Handler e /\ fibers γ1 n = Some fn /\ FeedsR e (fcomp fn).

    Inductive ConeR : nat -> Prop :=
    | cr_seed n : Seed n -> ConeR n
    | cr_feed m n fm fn :
        ConeR m -> fibers γ1 m = Some fm -> fibers γ1 n = Some fn ->
        FeedsR (fcomp fm) (fcomp fn) -> ConeR n
    | cr_child n m fn :
        fibers γ1 n = Some fn -> parent fn = Some m -> ConeR m -> ConeR n.

    Definition InR (n : nat) : Prop := ConeR n \/ fibers γ1 n = None.

    (** Where a fiber created after [γ1] may come from. *)
    Definition Src (c : C) : Prop :=
      (exists m0 f0, ConeR m0 /\ fibers γ1 m0 = Some f0 /\ c = fcomp f0) \/ Handler c.

    Record RRInv (γ : State) : Prop := {
      q_t : TInvW γ;
      q_out : forall n f1, ~ InR n -> fibers γ1 n = Some f1 ->
        exists f, fibers γ n = Some f /\ Grown f1 f;
      q_keys : forall n fn k, ~ InR n -> fibers γ1 n = Some fn ->
        In k (cdeps (fcomp fn)) -> KeyAgree γ γ1 k;
      q_comp : forall n f f1, fibers γ n = Some f -> fibers γ1 n = Some f1 ->
        fcomp f = fcomp f1;
      q_new : forall m fm, fibers γ m = Some fm -> fibers γ1 m = None ->
        ~ ~ (exists c0, Src c0 /\ RStar c0 (fcomp fm));
      q_next : next γ1 <= next γ;
      q_sf : SelfFree Σ prog γ }.

    Hypothesis Ht1 : TInvW γ1.
    Hypothesis Hout : forall n f, fibers γ1 n = Some f -> ~ ConeR n -> settled_fiber γ1 n f.
    Hypothesis Hsf1 : SelfFree Σ prog γ1.

    Lemma rr_init : RRInv γ1.
    Proof.
      constructor; auto.
      - intros n f1 _ H; exists f1; split; [exact H|apply grown_refl].
      - intros; reflexivity.
      - intros n f f1 H H1; rewrite H in H1; injection H1 as ->; reflexivity.
      - intros m fm H H1; congruence.
    Qed.

    Lemma owner_out n fn k b :
      ~ InR n -> fibers γ1 n = Some fn -> In k (cdeps (fcomp fn)) ->
      binds γ1 k = Some b -> ~ InR (owner b).
    Proof.
      intros Hn Hf Hk Hb.
      destruct (wf_bind _ _ _ _ (tw_wf _ _ _ _ Ht1) k b Hb) as (fo & Ho & _ & Hkm & _).
      intros [Hc|Hno]; [|congruence].
      apply Hn; left; apply (cr_feed (owner b) n fo fn Hc Ho Hf).
      exists (fcomp fo), k; split; [constructor|split; [|exact Hk]].
      exact (kmem_In K_eq_dec k _ Hkm).
    Qed.

    Lemma target_keep γ n f1 :
      RRInv γ -> ~ InR n -> fibers γ1 n = Some f1 -> target γ n = target γ1 n.
    Proof.
      intros R Hn Hf1.
      destruct (q_out _ R n f1 Hn Hf1) as (f & Hf & Hc & _ & Hd & _).
      unfold Calculus.target; rewrite Hf, Hf1, Hd, Hc.
      destruct (disposed f1); [reflexivity|].
      apply resolve_same; intros k Hk.
      pose proof (q_keys _ R n f1 k Hn Hf1 Hk) as Ha; unfold KeyAgree in Ha.
      unfold Calculus.visible.
      destruct (binds γ k) as [b|] eqn:Hb, (binds γ1 k) as [b1|] eqn:Hb1;
        cbn [option_map] in Ha; try discriminate; [|reflexivity].
      unfold po in Ha; injection Ha as Hp Ho; rewrite Hp, Ho.
      pose proof (owner_out n f1 k b1 Hn Hf1 Hk Hb1) as Hob.
      destruct (wf_bind _ _ _ _ (tw_wf _ _ _ _ Ht1) k b1 Hb1) as (fo1 & Hfo1 & _).
      destruct (q_out _ R (owner b1) fo1 Hob Hfo1) as (fo & Hfo & Hg).
      rewrite Hfo, Hfo1, (grown_active fo1 fo Hg); reflexivity.
    Qed.

    Lemma outside_stuck γ n ℓ :
      RRInv γ -> ~ InR n -> In ℓ (lifecycle_labels n) -> step γ ℓ = None.
    Proof.
      intros R Hn Hin.
      destruct (fibers γ1 n) as [f1|] eqn:Hf1; [|exfalso; apply Hn; right; exact Hf1].
      destruct (q_out _ R n f1 Hn Hf1) as (f & Hf & Hg).
      apply (settled_stuck K_eq_dec Σ prog γ n f ℓ Hf); [|exact Hin].
      apply (settled_grown γ γ1 n f1 f Hg (target_keep γ n f1 R Hn Hf1)).
      exact (Hout n f1 Hf1 (fun Hc => Hn (or_introl Hc))).
    Qed.

    (** A lifecycle step keeps the invariant. *)
    Lemma rr_lstep γ γ' n ℓ :
      RRInv γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> RRInv γ'.
    Proof.
      intros R Hin Hs.
      assert (Hn : ~ ~ InR n).
      { intros Hn; rewrite (outside_stuck γ n ℓ R Hn Hin) in Hs; discriminate. }
      destruct (lstep_present K_eq_dec Σ prog γ γ' n ℓ Hin Hs) as [fn Hfn].
      destruct (lstep_effects_sf K_eq_dec Σ prog γ γ' n ℓ fn (q_t _ R) (q_sf _ R) Hin Hs Hfn)
        as (E1 & E2 & E3 & E4 & E5).
      pose proof (step_next K_eq_dec Σ prog γ γ' ℓ Hs) as Hnext.
      pose proof (tw_wf _ _ _ _ Ht1) as W1.
      (* a key the stepping fiber provides feeds reached fibers only *)
      assert (Hfeed : forall x fx k, fibers γ1 x = Some fx -> In k (cdeps (fcomp fx)) ->
                 In k (cprovs (fcomp fn)) -> ~ ~ ConeR x).
      { intros x fx k Hx Hk Hp Hc; apply Hn; intros HZ.
        destruct (fibers γ1 n) as [f1|] eqn:Hf1.
        - destruct HZ as [HC|HN]; [|congruence].
          apply Hc; apply (cr_feed n x f1 fx HC Hf1 Hx).
          exists (fcomp f1), k; split; [constructor|split; [|exact Hk]].
          rewrite <- (q_comp _ R n fn f1 Hfn Hf1); exact Hp.
        - apply (q_new _ R n fn Hfn Hf1); intros (c0 & [(m0 & f0 & HC & Hf0 & ->)|Hh] & Hst).
          + apply Hc; apply (cr_feed m0 x f0 fx HC Hf0 Hx).
            exists (fcomp fn), k; split; [exact Hst|split; [exact Hp|exact Hk]].
          + apply Hc; apply cr_seed; right; exists c0, fx; split; [exact Hh|split; [exact Hx|]].
            exists (fcomp fn), k; split; [exact Hst|split; [exact Hp|exact Hk]]. }
      constructor.
      - exact (tinvw_step K_eq_dec Σ prog γ γ' ℓ (q_t _ R) Hs).
      - intros x f1 Hx Hx1.
        assert (Hxn : x <> n) by (intros ->; exact (Hn Hx)).
        destruct (q_out _ R x f1 Hx Hx1) as (fx & Hxγ & Hg).
        destruct (E1 x fx Hxn Hxγ) as [H|[H Hsp]]; [exists fx; split; [exact H|exact Hg]|exfalso].
        pose proof (tw_so _ _ _ _ (q_t _ R) n fn x fx Hfn Hsp Hxγ) as Hpar.
        destruct Hg as (_ & Hp & _); rewrite Hp in Hpar.
        apply Hn; intros [HC|HN].
        + apply Hx; left; exact (cr_child x n f1 Hx1 Hpar HC).
        + destruct (wf_parent _ _ _ _ W1 x f1 n Hx1 Hpar) as (fq & Hq & _); congruence.
      - intros x fx k Hx Hx1 Hk.
        pose proof (q_keys _ R x fx k Hx Hx1 Hk) as Ha.
        destruct (E5 k) as [H|[(b & b' & Hb & Hb' & Hp & Ho)|Hm]].
        + unfold KeyAgree; rewrite H; exact Ha.
        + unfold KeyAgree in *; rewrite Hb'; rewrite Hb in Ha; rewrite <- Ha.
          cbn [option_map]; unfold po; rewrite Hp, Ho; reflexivity.
        + exfalso; apply (Hfeed x fx k Hx1 Hk (kmem_In K_eq_dec k _ Hm)).
          intros HC; apply Hx; left; exact HC.
      - intros x f f1 Hx' Hx1.
        destruct (Nat.eq_dec x n) as [->|Hxn].
        + destruct (E3 f Hx') as [Hc _]; rewrite Hc; exact (q_comp _ R n fn f1 Hfn Hx1).
        + destruct (fibers γ x) as [fx|] eqn:Hx.
          * destruct (E1 x fx Hxn Hx) as [H|[H _]]; rewrite H in Hx'; injection Hx' as <-;
              exact (q_comp _ R x fx f1 Hx Hx1).
          * destruct (E2 x f Hx Hx') as [-> _]; exfalso.
            pose proof (wf_names _ _ _ _ W1 _ _ Hx1); pose proof (q_next _ R); lia.
      - intros m fm Hm' Hm1.
        destruct (Nat.eq_dec m n) as [->|Hmn].
        + destruct (E3 fm Hm') as [Hc _]; rewrite Hc; exact (q_new _ R n fn Hfn Hm1).
        + destruct (fibers γ m) as [fm0|] eqn:Hm.
          * destruct (E1 m fm0 Hmn Hm) as [H|[H _]]; rewrite H in Hm'; injection Hm' as <-;
              exact (q_new _ R m fm0 Hm Hm1).
          * destruct (E2 m fm Hm Hm') as [_ Hsp].
            intros Hneg; apply Hn; intros HZ.
            destruct (fibers γ1 n) as [f1|] eqn:Hf1.
            -- destruct HZ as [HC|HN]; [|congruence].
               apply Hneg; exists (fcomp f1); split; [left; exists n, f1; auto|].
               apply (rs_spawn _ (fcomp fn)); [|exact Hsp].
               rewrite (q_comp _ R n fn f1 Hfn Hf1); constructor.
            -- apply (q_new _ R n fn Hfn Hf1); intros (c0 & Hsrc & Hst).
               apply Hneg; exists c0; split; [exact Hsrc|].
               exact (rs_spawn _ _ _ Hst Hsp).
      - pose proof (q_next _ R); lia.
      - exact (selffree_step K_eq_dec Σ prog γ γ' ℓ (q_t _ R) (q_sf _ R) Hs).
    Qed.

    (** A reaction that fires keeps the invariant, wherever it fires. *)
    Lemma rr_react γ γ' x i :
      RRInv γ -> Fired x i -> step γ (OReact x i) = Some γ' -> RRInv γ'.
    Proof.
      intros R Hfi Hs; pose proof (tw_wf _ _ _ _ Ht1) as W1.
      destruct (react_shape γ γ' x i (q_t _ R) Hs)
        as (f & acc & w & c & Hf & Hl & Hc & Hxm & Hx' & Hm' & Hoth & Hb & Hnx).
      assert (Hm1 : fibers γ1 (next γ) = None).
      { destruct (fibers γ1 (next γ)) as [g|] eqn:E; [|reflexivity].
        pose proof (wf_names _ _ _ _ W1 _ _ E); pose proof (q_next _ R); lia. }
      constructor.
      - exact (tinvw_step K_eq_dec Σ prog γ γ' _ (q_t _ R) Hs).
      - intros y f1 Hy Hy1.
        assert (Hym : y <> next γ) by congruence.
        destruct (q_out _ R y f1 Hy Hy1) as (fy & Hyγ & Hg).
        destruct (Nat.eq_dec y x) as [->|Hyx].
        + rewrite Hf in Hyγ; injection Hyγ as <-.
          eexists; split; [exact Hx'|exact (grown_react f1 f acc w (next γ) Hg Hl)].
        + exists fy; split; [rewrite (Hoth y Hyx Hym); exact Hyγ|exact Hg].
      - intros y fy k Hy Hy1 Hk; unfold KeyAgree; rewrite Hb.
        exact (q_keys _ R y fy k Hy Hy1 Hk).
      - intros y g g1 Hy' Hy1.
        destruct (Nat.eq_dec y x) as [->|Hyx].
        + rewrite Hx' in Hy'; injection Hy' as <-; exact (q_comp _ R x f g1 Hf Hy1).
        + destruct (Nat.eq_dec y (next γ)) as [->|Hym]; [congruence|].
          rewrite (Hoth y Hyx Hym) in Hy'; exact (q_comp _ R y g g1 Hy' Hy1).
      - intros y g Hy' Hy1.
        destruct (Nat.eq_dec y x) as [->|Hyx].
        + rewrite Hx' in Hy'; injection Hy' as <-; exact (q_new _ R x f Hf Hy1).
        + destruct (Nat.eq_dec y (next γ)) as [->|Hym].
          * rewrite Hm' in Hy'; injection Hy' as <-; cbn [Calculus.comp].
            destruct (fibers γ1 x) as [fx1|] eqn:Hx1.
            -- intros Hneg; apply Hneg; exists c; split; [right|constructor].
               exists x, i, fx1; split; [exact Hfi|split; [exact Hx1|]].
               rewrite <- (q_comp _ R x f fx1 Hf Hx1); exact Hc.
            -- intros Hneg; apply (q_new _ R x f Hf Hx1); intros (c0 & Hsrc & Hst).
               apply Hneg; exists c0; split; [exact Hsrc|].
               exact (rs_react _ _ _ Hst (nth_error_In _ _ Hc)).
          * rewrite (Hoth y Hyx Hym) in Hy'; exact (q_new _ R y g Hy' Hy1).
      - pose proof (q_next _ R); lia.
      - exact (selffree_step K_eq_dec Σ prog γ γ' _ (q_t _ R) (q_sf _ R) Hs).
    Qed.

    (** A label of the run: a lifecycle step, or a reaction that fires. *)
    Definition RLabel (ℓ : @Label C) : Prop :=
      (exists n, In ℓ (lifecycle_labels n)) \/ (exists x i, ℓ = OReact x i /\ Fired x i).

    Lemma rr_run ls γ γ' :
      (forall ℓ, In ℓ ls -> RLabel ℓ) -> run_labels K_eq_dec Σ prog γ ls = Some γ' ->
      RRInv γ -> RRInv γ'.
    Proof.
      revert γ; induction ls as [|ℓ ls IH]; intros γ Hl Hr R; cbn [run_labels] in Hr.
      - injection Hr as <-; exact R.
      - destruct (step γ ℓ) as [γa|] eqn:Hs; [|discriminate].
        apply (IH γa); [intros ℓ' H; apply Hl; right; exact H|exact Hr|].
        destruct (Hl ℓ (or_introl eq_refl)) as [(n & Hin)|(x & i & -> & Hfi)].
        + exact (rr_lstep γ γa n ℓ R Hin Hs).
        + exact (rr_react γ γa x i R Hfi Hs).
    Qed.

    Theorem outside_frozen_react ls γ n :
      (forall ℓ, In ℓ ls -> RLabel ℓ) -> run_labels K_eq_dec Σ prog γ1 ls = Some γ -> ~ InR n ->
      exists f1 f, fibers γ1 n = Some f1 /\ fibers γ n = Some f /\ Grown f1 f /\
        target γ n = target γ1 n /\
        forall ℓ, In ℓ (lifecycle_labels n) -> step γ ℓ = None.
    Proof.
      intros Hl Hr Hn; pose proof (rr_run ls γ1 γ Hl Hr rr_init) as R.
      destruct (fibers γ1 n) as [f1|] eqn:Hf1; [|exfalso; apply Hn; right; exact Hf1].
      destruct (q_out _ R n f1 Hn Hf1) as (f & Hf & Hg).
      exists f1, f; split; [reflexivity|split; [exact Hf|split; [exact Hg|split]]].
      - exact (target_keep γ n f1 R Hn Hf1).
      - intros ℓ Hin; exact (outside_stuck γ n ℓ R Hn Hin).
    Qed.
  End Run.

  (** The reactions a list of labels fires. *)
  Definition FiredIn (ls : list (@Label C)) (x i : nat) : Prop := In (OReact x i) ls.

  Definition ReactRun (ls : list (@Label C)) : Prop :=
    forall ℓ, In ℓ ls -> (exists n, In ℓ (lifecycle_labels n)) \/ (exists x i, ℓ = OReact x i).

  Lemma react_run_r ls : ReactRun ls -> forall ℓ, In ℓ ls -> RLabel (FiredIn ls) ℓ.
  Proof.
    intros H ℓ Hin; destruct (H ℓ Hin) as [Hl|(x & i & ->)]; [left; exact Hl|].
    right; exists x, i; split; [reflexivity|exact Hin].
  Qed.

  (** Reactions alone: from a settled state, a run of lifecycle steps and
      reactions moves only the reach of the handlers that fire. *)
  Theorem reach_react γ0 ls γ n :
    TInvW γ0 -> SelfFree Σ prog γ0 -> settled Σ prog γ0 -> ReactRun ls ->
    run_labels K_eq_dec Σ prog γ0 ls = Some γ ->
    ~ InR γ0 (fun _ => False) (FiredIn ls) n ->
    exists f0 f, fibers γ0 n = Some f0 /\ fibers γ n = Some f /\ Grown f0 f /\
      target γ n = target γ0 n /\
      forall ℓ, In ℓ (lifecycle_labels n) -> step γ ℓ = None.
  Proof.
    intros T0 P0 Hset Hl Hr Hn.
    exact (outside_frozen_react γ0 (fun _ => False) (FiredIn ls) T0
             (fun x f Hx _ => Hset x f Hx) P0 ls γ n (react_run_r ls Hl) Hr Hn).
  Qed.

  Lemma cone_react γ1 n0 F n : ConeN Σ prog γ1 (eq n0) n -> ConeR γ1 (eq n0) F n.
  Proof.
    induction 1 as [n Hs|m n fm fn _ IH Hm Hn (e & k & Hss & Hp & Hd)|n m fn Hn Hp _ IH].
    - apply cr_seed; left; exact Hs.
    - apply (cr_feed γ1 (eq n0) F m n fm fn IH Hm Hn).
      exists e, k; split; [exact (spawn_rstar _ _ Hss)|split; assumption].
    - exact (cr_child γ1 (eq n0) F n m fn Hn Hp IH).
  Qed.

  (** L1 with reactions: one input at a settled state, then any run of
      lifecycle steps and reactions. Outside the reach of the input and
      of the handlers that fire, a fiber keeps its record up to reaction
      spawn items, keeps its target from before the input, and no
      lifecycle rule applies to it. *)
  Theorem reach_L1_react γ0 ℓ n0 γ1 ls γ n :
    TInvW γ0 -> SelfFree Σ prog γ0 -> settled Σ prog γ0 -> InputAt Σ γ0 ℓ n0 -> step γ0 ℓ = Some γ1 ->
    ReactRun ls -> run_labels K_eq_dec Σ prog γ1 ls = Some γ ->
    ~ InR γ1 (eq n0) (FiredIn ls) n ->
    exists f0 f, fibers γ0 n = Some f0 /\ fibers γ n = Some f /\ Grown f0 f /\
      target γ n = target γ0 n /\
      forall ℓ', In ℓ' (lifecycle_labels n) -> step γ ℓ' = None.
  Proof.
    intros T0 P0 Hset Hi Hs Hl Hr Hn.
    pose proof (tinvw_step K_eq_dec Σ prog γ0 γ1 ℓ T0 Hs) as T1.
    pose proof (selffree_step K_eq_dec Σ prog γ0 γ1 ℓ T0 P0 Hs) as Hsf1.
    assert (Hout : forall x f, fibers γ1 x = Some f -> ~ ConeR γ1 (eq n0) (FiredIn ls) x ->
                     settled_fiber γ1 x f).
    { intros x f Hx Hc; apply (input_out K_eq_dec Σ prog γ0 ℓ n0 γ1 T0 Hset Hi Hs x f Hx).
      intros H; exact (Hc (cone_react γ1 n0 _ x H)). }
    destruct (outside_frozen_react γ1 (eq n0) (FiredIn ls) T1 Hout Hsf1 ls γ n
                (react_run_r ls Hl) Hr Hn) as (f1 & f & Hf1 & Hf & Hg & Ht & Hst).
    destruct (input_frame K_eq_dec Σ prog γ0 γ1 ℓ n0 n f1 T1 Hi Hs Hf1
                (fun H => Hn (or_introl (cone_react γ1 n0 _ n H)))) as [Hf0 Ht0].
    exists f1, f; split; [exact Hf0|split; [exact Hf|split; [exact Hg|split; [|exact Hst]]]].
    rewrite Ht, Ht0; reflexivity.
  Qed.


End ReachReact.
