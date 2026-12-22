(** * The reach of a restart or a disposal cannot be shrunk (docs/properties/LOCALITY.md, L5)

    Restart a fiber [n0] at a state [γ0], giving [γ1]. Read the
    actual reach [ConeA] off [γ0]'s bindings and parents. It holds [n0];
    every fiber that depends on a key bound by a fiber in [ConeA]; and
    every child of a fiber in [ConeA]. Let every fiber of [ConeA] be
    settled at [γ0]; elsewhere runs may still be in flight. Then:

    - [reach_L5]: every fiber of [ConeA] that is Active at [γ0] moves in
      every run from [γ1] to a quiet state, the run made of lifecycle
      steps and reactions at any fiber. A reaction pushes a spawn item on
      an Active fiber's undo list and leaves it Active with the same view
      ([ReachReact.Grown]); that is not moving. So the statement is: no
      such run keeps the fiber [Grown] from its record at [γ0] throughout
      ([GRun]). Without reactions [Grown] is equality;
    - [reach_L5_dispose]: the same for a disposal ([ODispose]) in place
      of the restart;
    - [reach_L5_idle]: for an insertion or a reset L5 is empty, since
      [ConeA] holds no fiber Active at [γ0];
    - [cone_actual_in]: [ConeA] lies inside the static reach
      [Reach.ConeN] that L1 uses.

    So L1's reach is tight up to the gap between "is bound by" and
    "may provide": the static reach also counts components that only
    declare a key, or that a fiber only may spawn, and those need not
    move.

    The proof is by induction on [ConeA]. Suppose a dependent [n] keeps
    its record along a run. Then the fiber [m] it depends on cannot
    finish unloading, because [n] still resolves [m]'s provision and
    the guard [held] stops every undo of [m]. A child [n] is the
    same: its parent cannot retire it without changing it, and cannot
    undo its spawn while it is present. A quiet state is settled
    ([quiet_settled]), and an unloading or disposed fiber is not.
    No rank is needed: the well-foundedness of [Above] ([Hwf]) gives
    both [quiet_settled] and that no component spawns itself
    ([Reach.irr_of_wf]). So
    [m] never left: it too kept its record throughout, and the induction
    hypothesis says it cannot. A reaction does not help: it needs an
    Active fiber that is not disposed, it leaves the view (and so what
    the fiber resolves) as it was, and it touches no other present
    fiber. *)

From Stdlib Require Import List Bool Lia PeanoNat.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence Dynamic Locality Reach ReachReact.
Import ListNotations.

Section ReachTight.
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
  Local Notation acc_of := (acc_of Σ).
  Local Notation view_of := (view_of Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation target := (target Σ prog).
  Local Notation visible := (@visible K Σ C).
  Local Notation resolve := (@resolve K Σ C).
  Local Notation settled_fiber := (settled_fiber Σ prog).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation relied := (@relied K Σ C).
  Local Notation held := (@held K Σ C).
  Local Notation set_fiber := (@set_fiber K Σ C).
  Local Notation mkFiber := (@mkFiber K Σ C).
  Local Notation undo_step := (@undo_step K K_eq_dec Σ C).
  Local Notation creacts c := (reacts Σ (prog c)).
  Local Notation Grown := (@ReachReact.Grown K Σ C).

  Hypothesis Hwf : well_founded (fun c' c => Above Σ prog c c').
  (** No rank: a component does not spawn itself, by [Hwf]. *)
  Let Hirr : forall c, ~ Spawns Σ prog c c := irr_of_wf Σ prog Hwf.

  Local Notation TInvW := (TInvW K_eq_dec Σ prog).


  (** ** One fiber's own steps from Active and from Unloading *)

  Lemma active_step γ γ' m fm acc w ℓ :
    fibers γ m = Some fm -> life fm = Active Σ acc w -> In ℓ (lifecycle_labels m) ->
    step γ ℓ = Some γ' -> γ' = set_life Σ γ m fm (Unloading Σ acc w None).
  Proof.
    intros Hm Hl Hin Hs; cbn in Hin.
    repeat (destruct Hin as [<-|Hin];
      [cbn [step] in Hs; rewrite Hm, Hl in Hs; cbv beta iota in Hs; try discriminate|]);
      try contradiction.
    match type of Hs with context [if ?b then _ else _] => destruct b end;
      [discriminate|injection Hs as <-; reflexivity].
  Qed.

  Lemma unloading_step γ γ' m fm acc w z ℓ :
    fibers γ m = Some fm -> life fm = Unloading Σ acc w z -> In ℓ (lifecycle_labels m) ->
    step γ ℓ = Some γ' ->
    (exists u acc', acc = u :: acc' /\ held γ m acc = false /\
       undo_step γ m fm u acc' w z = Some γ') \/
    (exists x g, fibers γ x = Some g /\
       γ' = set_fiber γ x (mkFiber (fcomp g) (parent g) true (life g))) \/
    acc = [].
  Proof.
    intros Hm Hl Hin Hs; cbn in Hin.
    repeat (destruct Hin as [<-|Hin];
      [cbn [step] in Hs; rewrite Hm, Hl in Hs; cbv beta iota in Hs; try discriminate|]);
      try contradiction.
    - destruct acc as [|u acc']; [discriminate|].
      destruct (held γ m (u :: acc')) eqn:Hh; [discriminate|].
      left; exists u, acc'; auto.
    - destruct acc as [|u acc']; [discriminate|].
      destruct u as [k p t g|k p|x]; try discriminate.
      destruct (fibers γ x) as [g|] eqn:Hg; [|discriminate].
      destruct (held γ m (USpawn Σ x :: acc') || disposed g); [discriminate|].
      injection Hs as <-; right; left; exists x, g; auto.
    - destruct acc; [right; right; reflexivity|discriminate].
  Qed.

  Lemma undo_step_shape γ γ' m fm u acc w z :
    undo_step γ m fm u acc w z = Some γ' ->
    fibers γ' = fibers (set_life Σ γ m fm (Unloading Σ acc w z)) /\
    (forall x, u = USpawn Σ x -> fibers γ x = None) /\
    (forall k p, u = UProv Σ k p -> relied γ m p = false).
  Proof.
    unfold Calculus.undo_step; destruct u as [k p t g|k p|x]; intros H.
    - destruct (binds γ k) as [b|]; [destruct (Nat.eqb (pid b) p)|];
        injection H as <-; (split; [reflexivity|split; intros; discriminate]).
    - destruct (relied γ m p) eqn:Hr; [discriminate|].
      destruct (binds γ k) as [b|]; [destruct (Nat.eqb (pid b) p)|];
        injection H as <-;
        (split; [reflexivity|split; [intros; discriminate|intros k' p' E; injection E as _ <-; exact Hr]]).
    - destruct (fibers γ x) as [g|] eqn:Hx; [discriminate|]; injection H as <-.
      split; [reflexivity|split; [intros x' E; injection E as <-; exact Hx|intros; discriminate]].
  Qed.

  Lemma relied_by γ m n fn k p :
    WF K_eq_dec Σ prog γ -> fibers γ n = Some fn -> n <> m ->
    is_installed Σ (life fn) = true -> In (k, p) (view_of (life fn)) -> relied γ m p = true.
  Proof.
    intros W Hn Hnm Hi Hv; unfold Calculus.relied; apply existsb_exists; exists n; split.
    - unfold Calculus.names; apply in_seq; pose proof (wf_names _ _ _ _ W n fn Hn); lia.
    - apply andb_true_intro; split; [apply negb_true_iff, Nat.eqb_neq; exact Hnm|].
      unfold Calculus.resolves; rewrite Hn, Hi; cbn [andb].
      apply existsb_exists; exists (k, p); split; [exact Hv|apply Nat.eqb_refl].
  Qed.

  Lemma held_by γ m acc k p :
    In (UProv Σ k p) acc -> relied γ m p = true -> held γ m acc = true.
  Proof.
    intros Hin Hr; unfold Calculus.held; apply existsb_exists; exists (UProv Σ k p); split; [exact Hin|exact Hr].
  Qed.

  (** ** Pinning: a fiber that keeps a hold on [m] keeps [m] in place *)

  (** [m] has left and still carries the item [u]. *)
  Definition BadF (u : Undo) (fm : Fiber) : Prop :=
    In u (acc_of (life fm)) /\
    ((exists acc w z, life fm = Unloading Σ acc w z) \/
     (disposed fm = true /\ exists acc w, life fm = Active Σ acc w)).

  Definition Bad (m : nat) (u : Undo) (γ : State) : Prop :=
    exists fm, fibers γ m = Some fm /\ BadF u fm.

  Lemma bad_unsettled γ m u : settled Σ prog γ -> Bad m u γ -> False.
  Proof.
    intros Hs (fm & Hm & _ & [(acc & w & z & Hl)|(Hd & acc & w & Hl)]);
      pose proof (Hs m fm Hm) as H; unfold Progress.settled_fiber in H; rewrite Hl in H;
      [exact H|].
    unfold Calculus.target in H; rewrite Hm, Hd in H; discriminate.
  Qed.

  (** ** The actual reach of a restart *)

  Section Restart.
    Variables (γ0 γ1 : State) (n0 : nat).
    Hypothesis Ht0 : TInvW γ0.
    Hypothesis Hs : step γ0 (ORestart n0) = Some γ1.

    Inductive ConeA : nat -> Prop :=
    | ca_seed : ConeA n0
    | ca_feed m n fn k b :
        ConeA m -> fibers γ0 n = Some fn -> In k (cdeps (fcomp fn)) ->
        binds γ0 k = Some b -> owner b = m -> ConeA n
    | ca_child n m fn :
        fibers γ0 n = Some fn -> parent fn = Some m -> ConeA m -> ConeA n.

    (** Settled only on the actual reach: elsewhere runs may be in flight. *)
    Hypothesis Hset : forall n f, ConeA n -> fibers γ0 n = Some f -> settled_fiber γ0 n f.

    Lemma restart_facts :
      exists f acc w, fibers γ0 n0 = Some f /\ life f = Active Σ acc w /\
        fibers γ1 n0 = Some (mkFiber (fcomp f) (parent f) (disposed f) (Unloading Σ acc w None)) /\
        forall x, x <> n0 -> fibers γ1 x = fibers γ0 x.
    Proof.
      destruct (restart_shape K_eq_dec Σ prog γ0 γ1 n0 Hs) as (f & acc & w & Hf & _ & (P & HL) & ->).
      destruct HL as [HL|HA].
      - pose proof (Hset n0 f ca_seed Hf) as H; unfold Progress.settled_fiber in H; rewrite HL in H.
        contradiction.
      - exists f, acc, w; split; [exact Hf|split; [exact HA|split]].
        + rewrite fibers_set_life, Nat.eqb_refl; reflexivity.
        + intros x Hx; rewrite fibers_set_life; destruct (Nat.eqb_spec x n0); [contradiction|reflexivity].
    Qed.

    Lemma restart_keeps x f :
      fibers γ0 x = Some f -> exists f', fibers γ1 x = Some f' /\ fcomp f' = fcomp f /\ parent f' = parent f.
    Proof.
      intros Hx; destruct (restart_facts) as (g & acc & w & Hg & _ & Hg1 & Hrest).
      destruct (Nat.eq_dec x n0) as [->|Hxn].
      - rewrite Hg in Hx; injection Hx as <-; eexists; split; [exact Hg1|split; reflexivity].
      - exists f; rewrite (Hrest x Hxn); auto.
    Qed.

    (** [ConeA] lies inside the static reach of L1. *)
    Lemma cone_actual_in n : ConeA n -> ConeN Σ prog γ1 (eq n0) n.
    Proof.
      pose proof (tw_wf _ _ _ _ Ht0) as W.
      induction 1 as [|m n fn k b _ IH Hn Hk Hb Ho|n m fn Hn Hp _ IH].
      - constructor; reflexivity.
      - destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Hfo & _ & Hko & _).
        rewrite Ho in Hfo.
        destruct (restart_keeps m fo Hfo) as (fo' & Hfo' & Hco & _).
        destruct (restart_keeps n fn Hn) as (fn' & Hfn' & Hcn & _).
        apply (cn_feed Σ prog γ1 (eq n0) m n fo' fn' IH Hfo' Hfn').
        exists (fcomp fo'), k; split; [constructor|split].
        + rewrite Hco; exact (kmem_In K_eq_dec k _ Hko).
        + rewrite Hcn; exact Hk.
      - destruct (restart_keeps n fn Hn) as (fn' & Hfn' & _ & Hpn).
        apply (cn_child Σ prog γ1 (eq n0) n m fn' Hfn'); [rewrite Hpn; exact Hp|exact IH].
    Qed.

    Lemma resolve_in γ ks w k :
      resolve γ ks = Some w -> In k ks -> exists p, visible γ k = Some p /\ In (k, p) w.
    Proof.
      revert w; induction ks as [|k0 ks IH]; intros w H Hk; [destruct Hk|].
      cbn in H; destruct (visible γ k0) as [p0|] eqn:Hv; [|discriminate].
      destruct (resolve γ ks) as [w'|]; [|discriminate]; injection H as <-.
      destruct Hk as [<-|Hk].
      - exists p0; split; [exact Hv|left; reflexivity].
      - destruct (IH w' eq_refl Hk) as (p & Hp & Hin); exists p; split; [exact Hp|right; exact Hin].
    Qed.

  End Restart.


  (** ** The actual reach of a disposal

      The induction of [reach_L5] below, with [ODispose] in place of
      [ORestart]. The
      seed keeps its life at [γ1] but is now marked disposed, so it is
      not unchanged; if it is Active it is "disposed and Active", the
      [BadF] case that [pin] needs. *)
  Section Dispose.
    Variables (γ0 γ1 : State) (n0 : nat).
    Hypothesis Ht0 : TInvW γ0.
    Hypothesis Hs : step γ0 (ODispose n0) = Some γ1.
    Local Notation ConeA := (ConeA γ0 n0).
    Hypothesis Hset : forall n f, ConeA n -> fibers γ0 n = Some f -> settled_fiber γ0 n f.

    Lemma dispose_facts :
      exists f, fibers γ0 n0 = Some f /\
        fibers γ1 n0 = Some (mkFiber (fcomp f) (parent f) true (life f)) /\
        forall x, x <> n0 -> fibers γ1 x = fibers γ0 x.
    Proof.
      pose proof Hs as H; cbn [Calculus.step] in H.
      destruct (fibers γ0 n0) as [f|] eqn:Hf; [|discriminate]; injection H as <-.
      exists f; split; [reflexivity|split].
      - cbn; unfold fupd; rewrite Nat.eqb_refl; reflexivity.
      - intros x Hx; cbn; unfold fupd; destruct (Nat.eqb_spec x n0); [contradiction|reflexivity].
    Qed.

  End Dispose.

  (** For an insertion or a reset L5 is empty: the seed is absent or
      Inactive at [γ0], binds no key and has no child, so [ConeA] is the
      seed alone ([cone_idle_seed]) and holds no Active fiber
      ([reach_L5_idle]). *)
  Lemma cone_idle_seed γ0 n0 n :
    TInvW γ0 -> (forall f, fibers γ0 n0 = Some f -> is_installed Σ (life f) = false) ->
    ConeA γ0 n0 n -> n = n0.
  Proof.
    intros T Hi; pose proof (tw_wf _ _ _ _ T) as W.
    induction 1 as [|m n fn k b _ IH Hn Hk Hb Ho|n m fn Hn Hp _ IH]; [reflexivity| |].
    - destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Hfo & Hin & _).
      rewrite Ho, IH in Hfo; rewrite (Hi fo Hfo) in Hin; discriminate.
    - rewrite IH in Hp; destruct (wf_parent _ _ _ _ W n fn n0 Hn Hp) as (fq & Hq & Hin & _).
      rewrite (Hi fq Hq) in Hin; discriminate.
  Qed.

  Theorem reach_L5_idle γ0 γ1 ℓ n0 n f acc w :
    TInvW γ0 -> ((exists c, ℓ = OInsert c /\ n0 = next γ0) \/ ℓ = OReset n0) -> step γ0 ℓ = Some γ1 ->
    ConeA γ0 n0 n -> fibers γ0 n = Some f -> life f = Active Σ acc w -> False.
  Proof.
    intros T Hℓ Hs Hc Hf Hl.
    assert (Hi : forall g, fibers γ0 n0 = Some g -> is_installed Σ (life g) = false).
    { intros g Hg; destruct Hℓ as [(c & -> & ->)| ->].
      - pose proof (wf_names _ _ _ _ (tw_wf _ _ _ _ T) _ g Hg); lia.
      - cbn [Calculus.step] in Hs; rewrite Hg in Hs.
        destruct (life g) as [[z|]| | |]; try discriminate; reflexivity. }
    pose proof (cone_idle_seed γ0 n0 n T Hi Hc) as ->.
    pose proof (Hi f Hf) as H; rewrite Hl in H; discriminate.
  Qed.
  (** ** L5 with reactions in the run *)

  (** A step of the run: a lifecycle step or a reaction. *)
  Definition RStep (ℓ : @Label C) : Prop :=
    (exists x, In ℓ (lifecycle_labels x)) \/ (exists x i, ℓ = OReact x i).

  (** Runs along which fiber [n] stays [Grown] from [f]. *)
  Inductive GRun (n : nat) (f : Fiber) : State -> State -> Prop :=
  | gr_nil γ fn : fibers γ n = Some fn -> Grown f fn -> GRun n f γ γ
  | gr_cons γ ℓ γa γb fn : fibers γ n = Some fn -> Grown f fn -> RStep ℓ ->
      step γ ℓ = Some γa -> GRun n f γa γb -> GRun n f γ γb.

  Lemma grun_first n f γa γb : GRun n f γa γb -> exists fn, fibers γa n = Some fn /\ Grown f fn.
  Proof. intros H; destruct H; eauto. Qed.

  Lemma grun_tinv n f γa γb : GRun n f γa γb -> TInvW γa -> TInvW γb.
  Proof.
    induction 1 as [γ|γ ℓ γa γb fn _ _ _ Hs _ IH]; intros T; [exact T|].
    exact (IH (tinvw_step K_eq_dec Σ prog γ γa ℓ T Hs)).
  Qed.

  Lemma grown_active_life (f1 f : Fiber) acc w :
    Grown f1 f -> life f1 = Active Σ acc w ->
    exists acc', life f = Active Σ acc' w /\ forall u, In u acc -> In u acc'.
  Proof.
    intros (_ & _ & _ & [E|(acc0 & w0 & pre & E1 & E2 & _)]) Hl.
    - exists acc; rewrite E, Hl; split; [reflexivity|auto].
    - rewrite Hl in E1; injection E1 as <- <-.
      exists (pre ++ acc); split; [exact E2|intros u Hu; apply in_or_app; right; exact Hu].
  Qed.

  Lemma grown_trans f1 f2 f3 : Grown f1 f2 -> Grown f2 f3 -> Grown f1 f3.
  Proof.
    intros (C1 & P1 & D1 & L1) (C2 & P2 & D2 & L2).
    split; [congruence|split; [congruence|split; [congruence|]]].
    destruct L2 as [E2|(acc2 & w2 & pre2 & E21 & E22 & A2)].
    - rewrite E2; exact L1.
    - right; destruct L1 as [E1|(acc1 & w1 & pre1 & E11 & E12 & A1)].
      + exists acc2, w2, pre2; rewrite <- E1; auto.
      + rewrite E12 in E21; injection E21 as <- <-.
        exists acc1, w1, (pre2 ++ pre1); split; [exact E11|split; [rewrite <- app_assoc; exact E22|]].
        intros u Hu; apply in_app_or in Hu as [Hu|Hu]; [exact (A2 u Hu)|exact (A1 u Hu)].
  Qed.

  (** The shape of a reaction, with the disposal flag. *)
  Lemma react_at γ γ' x i fx :
    TInvW γ -> fibers γ x = Some fx -> step γ (OReact x i) = Some γ' ->
    disposed fx = false /\ exists acc w, life fx = Active Σ acc w /\
      fibers γ' x = Some (mkFiber (fcomp fx) (parent fx) (disposed fx) (Active Σ (USpawn Σ (next γ) :: acc) w)) /\
      (forall y, y <> x -> y <> next γ -> fibers γ' y = fibers γ y).
  Proof.
    intros T Hx Hs.
    destruct (react_shape K_eq_dec Σ prog γ γ' x i T Hs)
      as (f & acc & w & c & Hf & Hl & Hc & _ & Hx' & _ & Hoth & _).
    rewrite Hx in Hf; injection Hf as <-.
    split.
    - cbn [step] in Hs; rewrite Hx, Hl, Hc in Hs.
      destruct (disposed fx); [discriminate|reflexivity].
    - exists acc, w; auto.
  Qed.

  (** ** Pinning, with reactions *)
  Definition GB (m : nat) (fm0 : Fiber) (u : Undo) (γ : State) : Prop :=
    exists fm, fibers γ m = Some fm /\ (Grown fm0 fm \/ BadF u fm).

  Section Pin.
    Variables (m : nat) (fm0 : Fiber) (acc0 : list Undo) (w0 : @View K) (u : Undo).
    Variables (n : nat) (fn0 : Fiber).
    Hypothesis Hl0 : life fm0 = Active Σ acc0 w0.
    Hypothesis Hu0 : In u acc0.
    (** While [n] stays grown from its record, no undo of [m] removes [u]. *)
    Hypothesis Block : forall γ fn fm u' acc' w z γ',
      TInvW γ -> fibers γ n = Some fn -> Grown fn0 fn -> fibers γ m = Some fm ->
      life fm = Unloading Σ (u' :: acc') w z -> In u (u' :: acc') ->
      held γ m (u' :: acc') = false ->
      undo_step γ m fm u' acc' w z = Some γ' -> In u acc'.

    Ltac bad_out :=
      match goal with |- (_ \/ ?B) /\ _ =>
        let H := fresh "B" in assert (H : B); [|split; [right; exact H|intros _; exact H]]
      end.

    Lemma step_m γ γ' ℓ fm fn :
      TInvW γ -> fibers γ n = Some fn -> Grown fn0 fn -> RStep ℓ -> step γ ℓ = Some γ' ->
      fibers γ m = Some fm -> Grown fm0 fm \/ BadF u fm ->
      exists fm', fibers γ' m = Some fm' /\ (Grown fm0 fm' \/ BadF u fm') /\ (BadF u fm -> BadF u fm').
    Proof.
      intros T Hn Hgn [(x & Hin)|(x & i & ->)] Hs Hm Hfm.
      - destruct (Nat.eq_dec x m) as [->|Hxm].
        + destruct Hfm as [Hg|(Hu & [(acc & w & z & Hl)|(Hd & acc & w & Hl)])].
          * destruct (grown_active_life fm0 fm acc0 w0 Hg Hl0) as (acc & Hl & Hsub).
            rewrite (active_step γ γ' m fm acc w0 ℓ Hm Hl Hin Hs).
            eexists; split; [rewrite fibers_set_life, Nat.eqb_refl; reflexivity|bad_out].
            split; [cbn; exact (Hsub u Hu0)|left; do 3 eexists; reflexivity].
          * destruct (unloading_step γ γ' m fm acc w z ℓ Hm Hl Hin Hs)
              as [(u' & acc' & -> & Hh & Hun)|[(y & g & Hg & ->)| ->]].
            -- destruct (undo_step_shape γ γ' m fm u' acc' w z Hun) as (Hf' & _ & _).
               eexists; split; [rewrite Hf', fibers_set_life, Nat.eqb_refl; reflexivity|bad_out].
               split; [|left; do 3 eexists; reflexivity].
               rewrite Hl in Hu; exact (Block γ fn fm u' acc' w z γ' T Hn Hgn Hm Hl Hu Hh Hun).
            -- destruct (Nat.eq_dec m y) as [<-|Hmy].
               ++ rewrite Hm in Hg; injection Hg as <-.
                  eexists; split.
                  ** unfold set_fiber, with_fibers, fupd; cbn [Calculus.fibers].
                     rewrite Nat.eqb_refl; reflexivity.
                  ** bad_out; split; [exact Hu|left; exists acc, w, z; exact Hl].
               ++ exists fm; split.
                  ** unfold set_fiber, with_fibers, fupd; cbn [Calculus.fibers].
                     destruct (Nat.eqb_spec m y); [contradiction|exact Hm].
                  ** bad_out; split; [exact Hu|left; exists acc, w, z; exact Hl].
            -- rewrite Hl in Hu; destruct Hu.
          * rewrite (active_step γ γ' m fm acc w ℓ Hm Hl Hin Hs).
            eexists; split; [rewrite fibers_set_life, Nat.eqb_refl; reflexivity|bad_out].
            split; [rewrite Hl in Hu; exact Hu|left; do 3 eexists; reflexivity].
        + destruct (lstep_present K_eq_dec Σ prog γ γ' x ℓ Hin Hs) as [fx Hfx].
          destruct (lstep_effects_irr K_eq_dec Σ prog Hirr γ γ' x ℓ fx T Hin Hs Hfx)
            as (E1 & _).
          destruct (E1 m fm (fun E => Hxm (eq_sym E)) Hm) as [H|[H _]].
          * exists fm; split; [exact H|split; [exact Hfm|intros B; exact B]].
          * eexists; split; [exact H|bad_out].
            destruct Hfm as [Hg|(Hu & [Hun|(_ & Ha)])].
            -- destruct (grown_active_life fm0 fm acc0 w0 Hg Hl0) as (acc & Hl & Hsub).
               split; [cbn; rewrite Hl; exact (Hsub u Hu0)|right; split; [reflexivity|]].
               exists acc, w0; exact Hl.
            -- split; [exact Hu|left; exact Hun].
            -- split; [exact Hu|right; split; [reflexivity|exact Ha]].
      - pose proof (wf_names _ _ _ _ (tw_wf _ _ _ _ T) m fm Hm) as Hmn.
        destruct (Nat.eq_dec x m) as [->|Hxm].
        + destruct (react_at γ γ' m i fm T Hm Hs) as (Hd & acc & w & Hl & Hm' & _).
          eexists; split; [exact Hm'|].
          destruct Hfm as [Hg|(_ & [(acc1 & w1 & z1 & Hl1)|(Hd1 & _)])];
            [|rewrite Hl in Hl1; discriminate|rewrite Hd in Hd1; discriminate].
          split; [left; exact (grown_trans _ _ _ Hg (grown_react Σ fm fm acc w (next γ) (grown_refl Σ fm) Hl))|].
          intros (_ & [(acc1 & w1 & z1 & Hl1)|(Hd1 & _)]); [rewrite Hl in Hl1; discriminate|rewrite Hd in Hd1; discriminate].
        + destruct (fibers γ x) as [fx|] eqn:Hx; [|cbn [step] in Hs; rewrite Hx in Hs; discriminate].
          destruct (react_at γ γ' x i fx T Hx Hs) as (_ & _ & _ & _ & _ & Hoth).
          exists fm; split; [rewrite (Hoth m (fun E => Hxm (eq_sym E)) ltac:(lia)); exact Hm|].
          split; [exact Hfm|intros B; exact B].
    Qed.

    Lemma bad_persist γa γb :
      GRun n fn0 γa γb -> TInvW γa -> Bad m u γa -> Bad m u γb.
    Proof.
      induction 1 as [γ|γ ℓ γa γb fn Hn Hgn Hst Hs _ IH]; intros T B; [exact B|].
      apply IH; [exact (tinvw_step K_eq_dec Σ prog γ γa ℓ T Hs)|].
      destruct B as (fm & Hm & Hb).
      destruct (step_m γ γa ℓ fm fn T Hn Hgn Hst Hs Hm (or_intror Hb)) as (fm' & Hm' & _ & Hb').
      exists fm'; split; [exact Hm'|exact (Hb' Hb)].
    Qed.

    Lemma pin γa γb :
      GRun n fn0 γa γb -> TInvW γa -> GB m fm0 u γa -> settled Σ prog γb ->
      GRun m fm0 γa γb.
    Proof.
      induction 1 as [γ fn Hn Hgn|γ ℓ γa γb fn Hn Hgn Hst Hs Hr IH]; intros T (fm & Hm & Hfm) Hset.
      - destruct Hfm as [Hg|Hb]; [exact (gr_nil m fm0 γ fm Hm Hg)|].
        exfalso; exact (bad_unsettled γ m u Hset (ex_intro _ fm (conj Hm Hb))).
      - destruct Hfm as [Hg|Hb].
        + apply (gr_cons m fm0 γ ℓ γa γb fm Hm Hg Hst Hs).
          apply IH; [exact (tinvw_step K_eq_dec Σ prog γ γa ℓ T Hs)| |exact Hset].
          destruct (step_m γ γa ℓ fm fn T Hn Hgn Hst Hs Hm (or_introl Hg)) as (fm' & Hm' & Hfm' & _).
          exists fm'; auto.
        + exfalso; apply (bad_unsettled γb m u Hset).
          apply (bad_persist γ γb); [exact (gr_cons n fn0 γ ℓ γa γb fn Hn Hgn Hst Hs Hr)
                                    |exact T|exists fm; auto].
    Qed.
  End Pin.
  Lemma grown_view (f1 f : Fiber) acc w :
    Grown f1 f -> life f1 = Active Σ acc w ->
    is_installed Σ (life f) = true /\ view_of (life f) = w.
  Proof.
    intros Hg Hl; destruct (grown_active_life f1 f acc w Hg Hl) as (acc' & Hl' & _).
    rewrite Hl'; split; reflexivity.
  Qed.

  (** ** The actual reach of a restart, with reactions in the run *)
  Section Restart.
    Variables (γ0 γ1 : State) (n0 : nat).
    Hypothesis Ht0 : TInvW γ0.
    Hypothesis Hs : step γ0 (ORestart n0) = Some γ1.

    Local Notation ConeA := (ConeA γ0 n0).
    (** Settled only on the actual reach. *)
    Hypothesis Hset : forall n f, ConeA n -> fibers γ0 n = Some f -> settled_fiber γ0 n f.

    Definition Moves (n : nat) : Prop :=
      forall fn0 acc w γ, fibers γ0 n = Some fn0 -> life fn0 = Active Σ acc w ->
        quiet K_eq_dec Σ prog γ -> GRun n fn0 γ1 γ -> False.

    Lemma gb_init m fm0 acc0 w0 u :
      fibers γ0 m = Some fm0 -> life fm0 = Active Σ acc0 w0 -> In u acc0 -> GB m fm0 u γ1.
    Proof.
      intros Hm Hl Hu; destruct (restart_facts γ0 γ1 n0 Hs Hset)
        as (g & acc & w & Hg & Hgl & Hg1 & Hrest).
      destruct (Nat.eq_dec m n0) as [->|Hmn].
      - rewrite Hg in Hm; injection Hm as <-; rewrite Hl in Hgl; injection Hgl as <- <-.
        eexists; split; [exact Hg1|right; split; [exact Hu|left; do 3 eexists; reflexivity]].
      - exists fm0; split; [rewrite (Hrest m Hmn); exact Hm|left; exact (grown_refl Σ fm0)].
    Qed.

    Lemma moves_all n : ConeA n -> Moves n.
    Proof.
      pose proof (tw_wf _ _ _ _ Ht0) as W.
      pose proof (tinvw_step K_eq_dec Σ prog γ0 γ1 (ORestart n0) Ht0 Hs) as Ht1.
      induction 1 as [|m n fn k b Hcm IH Hn Hk Hb Ho|n m fn Hn Hp Hcm IH];
        intros fn0 accn wn γ Hn0 Hl Q Hcr.
      - (* the restarted fiber is Unloading at [γ1] *)
        destruct (restart_facts γ0 γ1 n0 Hs Hset) as (g & acc & w & Hg & Hgl & Hg1 & _).
        destruct (grun_first _ _ _ _ Hcr) as (fn & H1 & Hgr); rewrite Hg1 in H1; injection H1 as <-.
        destruct (grown_active_life fn0 _ accn wn Hgr Hl) as (acc' & Hl' & _); discriminate.
      - (* a dependent pins its provider *)
        rewrite Hn in Hn0; injection Hn0 as <-.
        destruct (Nat.eq_dec n m) as [->|Hnm]; [exact (IH fn accn wn γ Hn Hl Q Hcr)|].
        pose proof (Hset n fn (ca_feed γ0 n0 m n fn k b Hcm Hn Hk Hb Ho) Hn) as Sn; unfold Progress.settled_fiber in Sn; rewrite Hl in Sn.
        unfold Calculus.target in Sn; rewrite Hn in Sn.
        destruct (disposed fn); [discriminate|].
        destruct (resolve_in γ0 _ wn k Sn Hk) as (p & Hv & Hkp).
        destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Hfo & _ & _ & Hup).
        unfold Calculus.visible in Hv; rewrite Hb, Hfo in Hv.
        destruct (life fo) as [z|P acco wo|acco wo|acco wo z] eqn:Hlo; cbn in Hv; try discriminate.
        injection Hv as Hp; rewrite Ho in Hfo.
        apply (IH fo acco wo γ Hfo Hlo Q).
        apply (pin m fo acco wo (UProv Σ k (pid b)) n fn Hlo); auto.
        + intros γ' fn' fm u' acc' w z γ'' T Hnγ Hgn Hmγ Hlm Hu Hh _; exfalso.
          rewrite (held_by γ' m (u' :: acc') k (pid b) Hu) in Hh; [discriminate|].
          destruct (grown_view fn fn' accn wn Hgn Hl) as [Hi Hvw].
          apply (relied_by γ' m n fn' k (pid b) (tw_wf _ _ _ _ T) Hnγ Hnm Hi).
          rewrite Hvw, Hp; exact Hkp.
        + apply (gb_init m fo acco wo); auto.
        + exact (quiet_settled K_eq_dec Σ prog Hwf γ
                   (tw_wf _ _ _ _ (grun_tinv _ _ _ _ Hcr Ht1))
                   (tw_inv2 _ _ _ _ (grun_tinv _ _ _ _ Hcr Ht1)) Q).
      - (* a child pins its parent *)
        rewrite Hn in Hn0; injection Hn0 as <-.
        destruct (Nat.eq_dec n m) as [->|Hnm]; [exact (IH fn accn wn γ Hn Hl Q Hcr)|].
        destruct (wf_parent _ _ _ _ W n fn m Hn Hp) as (fq & Hq & Hi & Hsp).
        pose proof (Hset m fq Hcm Hq) as Sm; unfold Progress.settled_fiber in Sm.
        destruct (life fq) as [z|P accq wq|accq wq|accq wq z] eqn:Hlq;
          try contradiction; try discriminate Hi.
        apply (IH fq accq wq γ Hq Hlq Q).
        apply (pin m fq accq wq (USpawn Σ n) n fn Hlq); auto.
        + intros γ' fn' fm u' acc' w z γ'' _ Hnγ _ _ _ Hu _ Hun.
          destruct Hu as [ -> | Hu]; [|exact Hu].
          destruct (undo_step_shape γ' γ'' m fm (USpawn Σ n) acc' w z Hun) as (_ & Hx & _).
          rewrite (Hx n eq_refl) in Hnγ; discriminate.
        + apply (gb_init m fq accq wq); auto.
        + exact (quiet_settled K_eq_dec Σ prog Hwf γ
                   (tw_wf _ _ _ _ (grun_tinv _ _ _ _ Hcr Ht1))
                   (tw_inv2 _ _ _ _ (grun_tinv _ _ _ _ Hcr Ht1)) Q).
    Qed.
  End Restart.

  (** L5 with reactions. After a restart at a settled state, every fiber
      of the actual reach that was Active moves in every run of lifecycle
      steps and reactions that ends quiet: no such run keeps it grown from
      its record throughout. *)
  Theorem reach_L5 γ0 γ1 n0 n f acc w γ :
    TInvW γ0 -> (forall x g, ConeA γ0 n0 x -> fibers γ0 x = Some g -> settled_fiber γ0 x g) ->
    step γ0 (ORestart n0) = Some γ1 ->
    ConeA γ0 n0 n -> fibers γ0 n = Some f -> life f = Active Σ acc w ->
    quiet K_eq_dec Σ prog γ -> ~ GRun n f γ1 γ.
  Proof.
    intros Ht0 Hset Hs Hc Hf Hl Q Hcr.
    exact (moves_all γ0 γ1 n0 Ht0 Hs Hset n Hc f acc w γ Hf Hl Q Hcr).
  Qed.

  (** ** The actual reach of a disposal, with reactions in the run *)
  Section Dispose.
    Variables (γ0 γ1 : State) (n0 : nat).
    Hypothesis Ht0 : TInvW γ0.
    Hypothesis Hs : step γ0 (ODispose n0) = Some γ1.

    Local Notation ConeA := (ConeA γ0 n0).
    Hypothesis Hset : forall n f, ConeA n -> fibers γ0 n = Some f -> settled_fiber γ0 n f.

    Definition MovesD (n : nat) : Prop :=
      forall fn0 acc w γ, fibers γ0 n = Some fn0 -> life fn0 = Active Σ acc w ->
        quiet K_eq_dec Σ prog γ -> GRun n fn0 γ1 γ -> False.

    Lemma gb_init_d m fm0 acc0 w0 u :
      fibers γ0 m = Some fm0 -> life fm0 = Active Σ acc0 w0 -> In u acc0 -> GB m fm0 u γ1.
    Proof.
      intros Hm Hl Hu; destruct (dispose_facts γ0 γ1 n0 Hs) as (g & Hg & Hg1 & Hrest).
      destruct (Nat.eq_dec m n0) as [->|Hmn].
      - rewrite Hg in Hm; injection Hm as <-.
        eexists; split; [exact Hg1|right; split; [cbn; rewrite Hl; exact Hu|]].
        right; split; [reflexivity|exists acc0, w0; exact Hl].
      - exists fm0; split; [rewrite (Hrest m Hmn); exact Hm|left; exact (grown_refl Σ fm0)].
    Qed.

    Lemma moves_all_d n : ConeA n -> MovesD n.
    Proof.
      pose proof (tw_wf _ _ _ _ Ht0) as W.
      pose proof (tinvw_step K_eq_dec Σ prog γ0 γ1 (ODispose n0) Ht0 Hs) as Ht1.
      induction 1 as [|m n fn k b Hcm IH Hn Hk Hb Ho|n m fn Hn Hp Hcm IH];
        intros fn0 accn wn γ Hn0 Hl Q Hcr.
      - (* the disposed fiber is marked disposed at [γ1] *)
        destruct (dispose_facts γ0 γ1 n0 Hs) as (g & Hg & Hg1 & _).
        rewrite Hg in Hn0; injection Hn0 as <-.
        destruct (grun_first _ _ _ _ Hcr) as (fn & H1 & Hgr); rewrite Hg1 in H1; injection H1 as <-.
        destruct Hgr as (_ & _ & Hd & _); cbn in Hd.
        pose proof (Hset n0 g (ca_seed γ0 n0) Hg) as S0; unfold Progress.settled_fiber in S0; rewrite Hl in S0.
        unfold Calculus.target_is, Calculus.target in S0; rewrite Hg, <- Hd in S0; cbn in S0; discriminate.
      - (* a dependent pins its provider *)
        rewrite Hn in Hn0; injection Hn0 as <-.
        destruct (Nat.eq_dec n m) as [->|Hnm]; [exact (IH fn accn wn γ Hn Hl Q Hcr)|].
        pose proof (Hset n fn (ca_feed γ0 n0 m n fn k b Hcm Hn Hk Hb Ho) Hn) as Sn; unfold Progress.settled_fiber in Sn; rewrite Hl in Sn.
        unfold Calculus.target in Sn; rewrite Hn in Sn.
        destruct (disposed fn); [discriminate|].
        destruct (resolve_in γ0 _ wn k Sn Hk) as (p & Hv & Hkp).
        destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Hfo & _ & _ & Hup).
        unfold Calculus.visible in Hv; rewrite Hb, Hfo in Hv.
        destruct (life fo) as [z|P acco wo|acco wo|acco wo z] eqn:Hlo; cbn in Hv; try discriminate.
        injection Hv as Hp; rewrite Ho in Hfo.
        apply (IH fo acco wo γ Hfo Hlo Q).
        apply (pin m fo acco wo (UProv Σ k (pid b)) n fn Hlo); auto.
        + intros γ' fn' fm u' acc' w z γ'' T Hnγ Hgn Hmγ Hlm Hu Hh _; exfalso.
          rewrite (held_by γ' m (u' :: acc') k (pid b) Hu) in Hh; [discriminate|].
          destruct (grown_view fn fn' accn wn Hgn Hl) as [Hi Hvw].
          apply (relied_by γ' m n fn' k (pid b) (tw_wf _ _ _ _ T) Hnγ Hnm Hi).
          rewrite Hvw, Hp; exact Hkp.
        + apply (gb_init_d m fo acco wo); auto.
        + exact (quiet_settled K_eq_dec Σ prog Hwf γ
                   (tw_wf _ _ _ _ (grun_tinv _ _ _ _ Hcr Ht1))
                   (tw_inv2 _ _ _ _ (grun_tinv _ _ _ _ Hcr Ht1)) Q).
      - (* a child pins its parent *)
        rewrite Hn in Hn0; injection Hn0 as <-.
        destruct (Nat.eq_dec n m) as [->|Hnm]; [exact (IH fn accn wn γ Hn Hl Q Hcr)|].
        destruct (wf_parent _ _ _ _ W n fn m Hn Hp) as (fq & Hq & Hi & Hsp).
        pose proof (Hset m fq Hcm Hq) as Sm; unfold Progress.settled_fiber in Sm.
        destruct (life fq) as [z|P accq wq|accq wq|accq wq z] eqn:Hlq;
          try contradiction; try discriminate Hi.
        apply (IH fq accq wq γ Hq Hlq Q).
        apply (pin m fq accq wq (USpawn Σ n) n fn Hlq); auto.
        + intros γ' fn' fm u' acc' w z γ'' _ Hnγ _ _ _ Hu _ Hun.
          destruct Hu as [ -> | Hu]; [|exact Hu].
          destruct (undo_step_shape γ' γ'' m fm (USpawn Σ n) acc' w z Hun) as (_ & Hx & _).
          rewrite (Hx n eq_refl) in Hnγ; discriminate.
        + apply (gb_init_d m fq accq wq); auto.
        + exact (quiet_settled K_eq_dec Σ prog Hwf γ
                   (tw_wf _ _ _ _ (grun_tinv _ _ _ _ Hcr Ht1))
                   (tw_inv2 _ _ _ _ (grun_tinv _ _ _ _ Hcr Ht1)) Q).
    Qed.
  End Dispose.

  (** L5 with reactions, for a disposal. *)
  Theorem reach_L5_dispose γ0 γ1 n0 n f acc w γ :
    TInvW γ0 -> (forall x g, ConeA γ0 n0 x -> fibers γ0 x = Some g -> settled_fiber γ0 x g) ->
    step γ0 (ODispose n0) = Some γ1 ->
    ConeA γ0 n0 n -> fibers γ0 n = Some f -> life f = Active Σ acc w ->
    quiet K_eq_dec Σ prog γ -> ~ GRun n f γ1 γ.
  Proof.
    intros Ht0 Hset Hs Hc Hf Hl Q Hcr.
    exact (moves_all_d γ0 γ1 n0 Ht0 Hs Hset n Hc f acc w γ Hf Hl Q Hcr).
  Qed.
End ReachTight.
