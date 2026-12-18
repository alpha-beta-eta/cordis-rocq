(** * Event delivery, E6: order and the subscription boundary
    (docs/PROPERTIES.md, P3)

    Two questions the P3 draft left open (research/reports, 2.9):

    - Order. In which order do events reach a handler? A delivery is an
      [O-React]: it spawns a handler child under the reactor. The
      children of a list of reactions take consecutive names in the
      order of the reactions ([reacts_run]); so an emit's deliveries are
      named in hook order ([emit_order]), and every delivery of an
      earlier emit is named below every delivery of a later one
      ([emit_fifo]). Delivery is first in, first out. Processing is not:
      two idle handler children can begin in either order
      ([begin_other], [begin_any_order]), so a later event's handler may
      start first. FIFO processing needs a scheduling rule, as L4 does.

    - The boundary of a subscription. Delivery stops when the reactor
      leaves Active ([Events.emit_only_active]). An event delivered
      before that is in flight: its handler child may not have begun.
      Its fate is decided by the reactor's unload. The reactor retires
      the child ([L-RetireChild] disposes it) and cannot finish its
      unload while any child is left: an uninstalled fiber has no
      children ([no_child_uninstalled], [unloaded_no_child]). A child
      retired before it began never runs: a disposed fiber that is not
      installed stays so along every run, inputs included
      ([retired_never_runs]). So an in-flight event is dropped, never
      handled by a handler already revoked.

      Between leaving Active and the retirement, though, the handler may
      still begin: the reactor undoes nothing while a dependent holds it
      ([held]). [Examples/EmitInFlight.v] shows it. A handler that reads
      a key its plugin provides cannot begin then ([owner_down_no_begin]):
      the key is not visible once its owner left Active. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation EventBus Events.
From Cordis Require Dynamic ReactSurv NoReuse.
Import ListNotations.

Section Order.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Label := (@Label C).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation run := (run_labels K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation target := (Calculus.target Σ prog).
  Local Notation visible := (@Calculus.visible K Σ C).
  Local Notation resolve := (@Calculus.resolve K Σ C).

  Lemma run_next (γ γ' : State) ls : run γ ls = Some γ' -> next γ <= next γ'.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ H; cbn [Calculus.run_labels] in H; [injection H as <-; lia|].
    destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
    pose proof (Dynamic.step_next K_eq_dec Σ prog γ γ1 ℓ Hs); pose proof (IH γ1 H); lia.
  Qed.

  Lemma run_wf (γ γ' : State) ls : WF γ -> run γ ls = Some γ' -> WF γ'.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ W H; cbn [Calculus.run_labels] in H; [injection H as <-; exact W|].
    destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
    exact (IH γ1 (preservation K_eq_dec Σ prog γ γ1 ℓ W Hs) H).
  Qed.

  (** ** Order of delivery *)

  (** A reaction spawns its handler child under the next name. *)
  Lemma react_shape (γ γ' : State) n i :
    WF γ -> step γ (OReact n i) = Some γ' ->
    exists f c acc w, fibers γ n = Some f /\ life f = Calculus.Active Σ acc w /\
      nth_error (reacts Σ (prog (fcomp f))) i = Some c /\
      next γ' = S (next γ) /\
      fibers γ' (next γ) = Some (mkFiber Σ c (Some n) false (Inactive Σ None)) /\
      fibers γ' n = Some (mkFiber Σ (fcomp f) (parent f) (disposed f)
                            (Calculus.Active Σ (USpawn Σ (next γ) :: acc) w)) /\
      forall x, x <> n -> x <> next γ -> fibers γ' x = fibers γ x.
  Proof.
    intros W H; cbn [Calculus.step] in H.
    destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
    destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
    destruct (nth_error (reacts Σ (prog (fcomp f))) i) as [c|] eqn:Hc; [|discriminate].
    destruct (disposed f || conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
    pose proof (wf_names K_eq_dec Σ prog γ W n f Hn) as Hlt.
    exists f, c, acc, w; repeat split; auto.
    - rewrite fibers_set_life; cbn [Calculus.fibers bump with_fibers]; unfold fupd.
      destruct (Nat.eqb_spec (next γ) n); [lia|]; rewrite Nat.eqb_refl; reflexivity.
    - rewrite fibers_set_life, Nat.eqb_refl; reflexivity.
    - intros x Hxn Hxe; rewrite fibers_set_life; cbn [Calculus.fibers bump with_fibers]; unfold fupd.
      destruct (Nat.eqb_spec x n); [contradiction|]; destruct (Nat.eqb_spec x (next γ)); [contradiction|].
      reflexivity.
  Qed.

  Definition rx (L : list (nat * nat)) : list Label := map (fun e => OReact (fst e) (snd e)) L.

  (** An idle fiber below the counter is left alone by reactions. *)
  Lemma rx_keep L : forall (γ γ' : State) x g,
    WF γ -> run γ (rx L) = Some γ' -> fibers γ x = Some g -> life g = Inactive Σ None ->
    fibers γ' x = Some g.
  Proof.
    induction L as [|[n i] L IH]; intros γ γ' x g W H Hx Hg; cbn [Calculus.run_labels rx map fst snd] in H; [injection H as <-; exact Hx|].
    destruct (step γ (OReact n i)) as [γ1|] eqn:Hs; [|discriminate].
    destruct (react_shape γ γ1 n i W Hs) as (f & c & acc & w & Hn & Hl & _ & _ & _ & _ & Ho).
    apply (IH γ1 γ' x g (preservation K_eq_dec Σ prog γ γ1 _ W Hs) H); [|exact Hg].
    rewrite Ho; [exact Hx| |].
    - intros ->; rewrite Hn in Hx; injection Hx as <-; congruence.
    - pose proof (wf_names K_eq_dec Σ prog γ W x g Hx); lia.
  Qed.

  (** Reactions keep the reactors' components and Active lives. *)
  Lemma rx_back L : forall (γ γ' : State) x f',
    WF γ -> run γ (rx L) = Some γ' -> fibers γ' x = Some f' -> x < next γ ->
    exists f, fibers γ x = Some f /\ fcomp f' = fcomp f /\
      (Calculus.is_active Σ (life f') = true -> Calculus.is_active Σ (life f) = true).
  Proof.
    induction L as [|[n i] L IH]; intros γ γ' x f' W H Hx Hlt; cbn [Calculus.run_labels rx map fst snd] in H.
    { injection H as <-; exists f'; auto. }
    destruct (step γ (OReact n i)) as [γ1|] eqn:Hs; [|discriminate].
    destruct (react_shape γ γ1 n i W Hs) as (f & c & acc & w & Hn & Hl & _ & Hnx & _ & Hn1 & Ho).
    destruct (IH γ1 γ' x f' (preservation K_eq_dec Σ prog γ γ1 _ W Hs) H Hx ltac:(lia))
      as (f1 & Hx1 & Hc & Ha).
    destruct (Nat.eq_dec x n) as [->|Hxn].
    - rewrite Hn1 in Hx1; injection Hx1 as <-; exists f; split; [exact Hn|split; [exact Hc|]].
      rewrite Hl; reflexivity.
    - rewrite (Ho x Hxn ltac:(lia)) in Hx1; exists f1; auto.
  Qed.

  (** The handler children of a list of reactions take consecutive names,
      in the order of the reactions: the [j]-th one is [next γ + j], a
      child of the [j]-th reactor running the handler it names. *)
  Theorem reacts_run L : forall (γ γ' : State),
    WF γ -> run γ (rx L) = Some γ' ->
    next γ' = next γ + length L /\
    forall j n i, nth_error L j = Some (n, i) ->
      exists f c, fibers γ n = Some f /\ Calculus.is_active Σ (life f) = true /\
        nth_error (reacts Σ (prog (fcomp f))) i = Some c /\
        fibers γ' (next γ + j) = Some (mkFiber Σ c (Some n) false (Inactive Σ None)).
  Proof.
    induction L as [|[n0 i0] L IH]; intros γ γ' W H; cbn [Calculus.run_labels rx map fst snd] in H.
    { injection H as <-; split; [cbn; lia|intros [|j] ? ? E; discriminate]. }
    destruct (step γ (OReact n0 i0)) as [γ1|] eqn:Hs; [|discriminate].
    pose proof (preservation K_eq_dec Σ prog γ γ1 _ W Hs) as W1.
    destruct (react_shape γ γ1 n0 i0 W Hs) as (f0 & c0 & acc & w & Hn0 & Hl0 & Hc0 & Hnx & Hch & Hn1 & Ho).
    destruct (IH γ1 γ' W1 H) as [Hlen Hj].
    split; [cbn [length]; lia|].
    intros [|j] n i E; cbn in E.
    - injection E as <- <-.
      exists f0, c0; split; [exact Hn0|split; [rewrite Hl0; reflexivity|split; [exact Hc0|]]].
      rewrite Nat.add_0_r; exact (rx_keep L γ1 γ' _ _ W1 H Hch eq_refl).
    - destruct (Hj j n i E) as (f1 & c & Hf1 & Ha1 & Hc & Hch').
      assert (Hne : n <> next γ) by (intros ->; rewrite Hch in Hf1; injection Hf1 as <-; discriminate).
      assert (Hf : exists f, fibers γ n = Some f /\ fcomp f1 = fcomp f /\ Calculus.is_active Σ (life f) = true).
      { destruct (Nat.eq_dec n n0) as [->|Hnn].
        - rewrite Hn1 in Hf1; injection Hf1 as <-; exists f0; rewrite Hl0; auto.
        - rewrite (Ho n Hnn Hne) in Hf1; exists f1; auto. }
      destruct Hf as (f & Hf & Hcf & Ha).
      exists f, c; split; [exact Hf|split; [exact Ha|split; [rewrite <- Hcf; exact Hc|]]].
      rewrite Hnx in Hch'; replace (next γ + S j) with (S (next γ) + j) by lia; exact Hch'.
  Qed.

  (** ** Processing is not in order *)

  (** Beginning one fiber leaves every other fiber, and its target, alone. *)
  Lemma begin_other (γ γ1 : State) a b fa :
    a <> b -> step γ (LBegin b) = Some γ1 -> fibers γ a = Some fa ->
    fibers γ1 a = Some fa /\ target γ1 a = target γ a.
  Proof.
    intros Hab H Ha; cbn [Calculus.step] in H.
    destruct (fibers γ b) as [fb|] eqn:Hb; [|discriminate].
    destruct (life fb) as [[z|]|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
    destruct (target γ b) as [w|]; [|discriminate]; injection H as <-.
    assert (Fa : fibers (set_life Σ γ b fb (Loading Σ (body Σ (prog (fcomp fb))) [] w)) a = Some fa)
      by (rewrite fibers_set_life; apply Nat.eqb_neq in Hab; rewrite Hab; exact Ha).
    split; [exact Fa|].
    unfold Calculus.target; rewrite Fa, Ha.
    destruct (disposed fa); [reflexivity|].
    generalize (deps Σ (prog (fcomp fa))); intros ks; induction ks as [|k ks IHk]; [reflexivity|].
    cbn [Calculus.resolve]; rewrite IHk; f_equal.
    unfold Calculus.visible; cbn [Calculus.binds set_life set_fiber with_fibers].
    destruct (Calculus.binds Σ γ k) as [bk|]; [|reflexivity].
    rewrite fibers_set_life.
    destruct (Nat.eqb_spec (owner Σ bk) b) as [->|]; [|reflexivity].
    rewrite Hb, Hl; reflexivity.
  Qed.

  (** Two idle fibers whose targets are set can begin in either order: a
      handler child delivered later may start first. *)
  Theorem begin_any_order (γ : State) a b fa fb wa wb :
    a <> b -> fibers γ a = Some fa -> life fa = Inactive Σ None -> target γ a = Some wa ->
    fibers γ b = Some fb -> life fb = Inactive Σ None -> target γ b = Some wb ->
    exists γ1 γ2, step γ (LBegin b) = Some γ1 /\ step γ1 (LBegin a) = Some γ2.
  Proof.
    intros Hab Ha Hla Hta Hb Hlb Htb.
    assert (Hs : exists γ1, step γ (LBegin b) = Some γ1)
      by (cbn [Calculus.step]; rewrite Hb, Hlb, Htb; eexists; reflexivity).
    destruct Hs as [γ1 Hs]; exists γ1.
    destruct (begin_other γ γ1 a b fa Hab Hs Ha) as [Fa Ta].
    cbn [Calculus.step]; rewrite Fa, Hla, Ta, Hta; eexists; split; [exact Hs|reflexivity].
  Qed.

  (** ** The boundary of a subscription *)

  (** An uninstalled fiber has no children: the parent of a fiber holds
      its spawn item, and only an installed life holds items. *)
  Theorem no_child_uninstalled (γ : State) n fn m fm :
    WF γ -> fibers γ n = Some fn -> Calculus.is_installed Σ (life fn) = false ->
    fibers γ m = Some fm -> parent fm <> Some n.
  Proof.
    intros W Hn Hi Hm Hp.
    destruct (wf_parent K_eq_dec Σ prog γ W m fm n Hm Hp) as (fq & Hq & Hiq & _).
    rewrite Hn in Hq; injection Hq as <-; congruence.
  Qed.

  (** When a reactor finishes its unload, none of its handler children is
      left. *)
  Corollary unloaded_no_child (γ γ' : State) n m fm :
    WF γ -> step γ (LUnloaded n) = Some γ' -> fibers γ' m = Some fm -> parent fm <> Some n.
  Proof.
    intros W H Hm.
    pose proof (preservation K_eq_dec Σ prog γ γ' _ W H) as W'.
    cbn [Calculus.step] in H.
    destruct (fibers γ n) as [fn|] eqn:Hn; [|discriminate].
    destruct (life fn) as [z|P acc w|acc w|[|u acc] w z]; try discriminate; injection H as <-.
    apply (no_child_uninstalled _ n (mkFiber Σ (fcomp fn) (parent fn) (disposed fn) (Inactive Σ z)) m fm W');
      [rewrite fibers_set_life, Nat.eqb_refl; reflexivity|reflexivity|exact Hm].
  Qed.

  Local Ltac crush H :=
    cbn [Calculus.step] in H; unfold load_step, undo_step in H; cbv zeta in H;
    repeat match type of H with context [match ?e with _ => _ end] => destruct e eqn:? end;
    try discriminate; injection H as <-.

  (** One step keeps a retired idle fiber idle (or removes it). *)
  Lemma retired_step (γ γ' : State) ℓ x f f' :
    step γ ℓ = Some γ' -> fibers γ x = Some f -> disposed f = true ->
    Calculus.is_installed Σ (life f) = false -> x <> next γ ->
    fibers γ' x = Some f' -> Calculus.is_installed Σ (life f') = false.
  Proof.
    intros H Hx Hd Hi Hne Hx'.
    destruct ℓ; crush H; cbn [Calculus.fibers set_life set_fiber with_fibers bump log_op log_ini with_binds] in Hx';
      unfold fupd in Hx';
      repeat match type of Hx' with context [Nat.eqb ?a ?b] =>
        let E := fresh "E" in destruct (Nat.eqb_spec a b) as [E|E] end;
      subst; try congruence;
      try (injection Hx' as <-);
      repeat match goal with
             | H1 : fibers γ ?y = Some _, H2 : fibers γ ?y = Some _ |- _ =>
                 rewrite H1 in H2; injection H2 as ?; subst
             end;
      cbn [Calculus.life Calculus.is_installed]; try reflexivity;
      repeat match goal with E : life _ = _ |- _ => rewrite E in Hi end; try discriminate;
      try (rewrite Hx' in Hx; injection Hx as <-; exact Hi).
    all: try exact Hi.
    all: try (match goal with E : Calculus.target _ _ _ ?y = Some _, F : fibers _ ?y = Some _ |- _ =>
        unfold Calculus.target in E; rewrite F, Hd in E; discriminate end).
  Qed.

  (** A handler child retired before it began never runs: along any run,
      inputs included, it stays uninstalled until it is removed, and its
      name is never reused. *)
  Lemma retired_run ls : forall (γ γ' : State) x,
    WF γ -> run γ ls = Some γ' -> x < next γ ->
    (fibers γ x = None \/ exists f, fibers γ x = Some f /\ disposed f = true /\
       Calculus.is_installed Σ (life f) = false) ->
    forall f', fibers γ' x = Some f' -> disposed f' = true /\ Calculus.is_installed Σ (life f') = false.
  Proof.
    induction ls as [|ℓ ls IH]; intros γ γ' x W H Hlt Hs f' Hx'; cbn [Calculus.run_labels] in H.
    - injection H as <-; destruct Hs as [Hn|(f0 & H0 & Hd0 & Hi0)]; [congruence|].
      rewrite H0 in Hx'; injection Hx' as <-; auto.
    - destruct (step γ ℓ) as [γ1|] eqn:Hs1; [|discriminate].
      pose proof (Dynamic.step_next K_eq_dec Σ prog γ γ1 ℓ Hs1).
      apply (IH γ1 γ' x (preservation K_eq_dec Σ prog γ γ1 ℓ W Hs1) H ltac:(lia)); [|exact Hx'].
      destruct (fibers γ1 x) as [f1|] eqn:Hx1; [right|left; reflexivity].
      destruct Hs as [Hn|(f0 & Hf0 & Hd0 & Hi0)].
      + exfalso; destruct (ReactSurv.fiber_step K_eq_dec Σ prog γ γ1 ℓ x f1 Hs1 Hx1 ltac:(lia))
          as (g0 & Hg0 & _); congruence.
      + exists f1; split; [reflexivity|split].
        * exact (NoReuse.disposed_stays K_eq_dec Σ prog γ γ1 ℓ x f0 f1 W Hs1 Hf0 Hd0 Hx1).
        * exact (retired_step γ γ1 ℓ x f0 f1 Hs1 Hf0 Hd0 Hi0 ltac:(lia) Hx1).
  Qed.

  Theorem retired_never_runs (γ γ' : State) ls x f :
    WF γ -> run γ ls = Some γ' -> fibers γ x = Some f -> disposed f = true ->
    Calculus.is_installed Σ (life f) = false ->
    forall f', fibers γ' x = Some f' -> disposed f' = true /\ Calculus.is_installed Σ (life f') = false.
  Proof.
    intros W H Hx Hd Hi.
    apply (retired_run ls γ γ' x W H (wf_names K_eq_dec Σ prog γ W x f Hx)); right; exists f; auto.
  Qed.

  (** A handler that reads a key whose owner is not Active cannot begin:
      the key is not visible, so the handler has no target. *)
  Theorem owner_down_no_begin (γ : State) m fm k b fo :
    fibers γ m = Some fm -> In k (deps Σ (prog (fcomp fm))) -> binds γ k = Some b ->
    fibers γ (owner Σ b) = Some fo -> Calculus.is_active Σ (life fo) = false ->
    target γ m = None /\ step γ (LBegin m) = None.
  Proof.
    intros Hm Hk Hb Ho Ha.
    assert (Hv : visible γ k = None) by (unfold Calculus.visible; rewrite Hb, Ho, Ha; reflexivity).
    assert (Ht : target γ m = None).
    { unfold Calculus.target; rewrite Hm; destruct (disposed fm); [reflexivity|].
      revert Hk; generalize (deps Σ (prog (fcomp fm))); intros ks; induction ks as [|k' ks IHk]; intros Hk;
        [destruct Hk|]; cbn [Calculus.resolve].
      destruct Hk as [<-|Hk]; [rewrite Hv; reflexivity|].
      rewrite (IHk Hk); destruct (visible γ k'); reflexivity. }
    split; [exact Ht|]; cbn [Calculus.step]; rewrite Hm, Ht.
    destruct (life fm) as [[z|]| | |]; reflexivity.
  Qed.
End Order.

Section Emit.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Local Notation Bus := (RegBus nat Nat.eq_dec).
  Context {C : Type} (prog : C -> @Component K Bus C).

  Local Notation State := (@State K Bus C).
  Local Notation run := (run_labels K_eq_dec Bus prog).
  Local Notation next := (next Bus).
  Local Notation fibers := (fibers Bus).

  (** The deliveries of an emit, one per live registration of an Active
      fiber in hook order ([Events.emit_exact]), spawn their handler
      children under consecutive names in that order. *)
  Theorem emit_order (γ γ' : State) k b :
    EInv K_eq_dec prog γ -> binds Bus γ k = Some b -> EmitStep K_eq_dec prog γ k γ' ->
    exists L : list (nat * nat * nat),
      NoDup (map (fun e => fst (fst e)) L) /\
      (forall t n i, In (t, n, i) L <-> RegBy γ k (pid Bus b) t i n /\ Events.Active γ n) /\
      next γ' = next γ + length L /\
      forall j t n i, nth_error L j = Some (t, n, i) ->
        exists f c, fibers γ n = Some f /\ nth_error (reacts Bus (prog (comp Bus f))) i = Some c /\
          fibers γ' (next γ + j) = Some (mkFiber Bus c (Some n) false (Inactive Bus None)).
  Proof.
    intros I Hb He.
    destruct (emit_exact K_eq_dec prog γ k b I Hb) as (L & E & Hnd & HL).
    exists L; split; [exact Hnd|split; [exact HL|]].
    unfold EmitStep in He; rewrite E in He.
    assert (Er : map (fun e => @OReact C (snd (fst e)) (snd e)) L
                 = rx (map (fun e => (snd (fst e), snd e)) L))
      by (unfold rx; rewrite map_map; reflexivity).
    rewrite Er in He.
    destruct (reacts_run K_eq_dec Bus prog _ γ γ' (proj1 I) He) as [Hlen Hj].
    rewrite length_map in Hlen; split; [exact Hlen|].
    intros j t n i Ej.
    destruct (Hj j n i ltac:(rewrite nth_error_map, Ej; reflexivity)) as (f & c & Hf & _ & Hc & Hch).
    exists f, c; auto.
  Qed.

  (** First in, first out: every delivery of an emit is named below every
      delivery of a later emit. *)
  Theorem emit_fifo (γ1 γ1' γ2 γ2' : State) k1 k2 ls x y :
    EmitStep K_eq_dec prog γ1 k1 γ1' -> run γ1' ls = Some γ2 -> EmitStep K_eq_dec prog γ2 k2 γ2' ->
    next γ1 <= x < next γ1' -> next γ2 <= y < next γ2' -> x < y.
  Proof.
    intros _ H _ Hx Hy; pose proof (run_next K_eq_dec Bus prog γ1' γ2 ls H); lia.
  Qed.
End Emit.

Print Assumptions emit_order.
Print Assumptions emit_fifo.
Print Assumptions begin_any_order.
Print Assumptions unloaded_no_child.
Print Assumptions retired_never_runs.
Print Assumptions owner_down_no_begin.
