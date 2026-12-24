(** * Which reactions survive (docs/properties/REACT-CONFLUENCE.md, Theorem B)

    Theorem A ([ReactConf.react_agree]) asks the caller for the surviving
    reactions ([RxMatch]). Here, for one execution: when [O-React n i] is
    taken with the upstream cone of [n] settled, the reaction's child is
    still there at a quiet end exactly when no later label hits the cone
    ([react_survival]).

    The cone ([Cone]) is [n], closed under parents and under the owners of
    the keys a member declares, read in the state just after the reaction.
    Upstream-settled ([Up]): every member is Active under its target. A
    hit ([Hit]) is [O-Restart] or [O-Dispose] of a member, or [O-Dispose]
    of the child. [O-Reset] needs an Inactive fiber and [O-Insert] adds a
    fiber, so neither is a hit.

    - With no hit, every member stays Active over what it held, under the
      same view, and the child stays ([survive_no_hit]); no quiet end is
      needed. A member cannot leave because its providers stay Active and
      keep their bindings; it cannot be retired because its parent is a
      member, so Active.
    - A hit breaks its target for good: it is gone, disposed, missing one
      of the items it held, or Unloading ([Broken]); items are never drawn
      again, so a missing one never comes back. At a quiet end with the
      child present, the child's spawn item sits on [n], so [n] is Active
      over all it held; following spawn and provision items upwards, so
      is every member ([all_intact]). So no member was broken
      ([hit_loses]).

    Nothing is asked of the service or of the components: the invariant
    carried is [Termination.TInvW], which every step keeps; [hit_loses]
    adds only that [Above] be well-founded. From any state reachable
    from [init], by any labels, no invariant need be supplied either
    ([react_survival_reach]).

    What is left to compare two executions is that their cones and hits
    correspond; see docs/properties/REACT-CONFLUENCE.md, section 8. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv.
Import ListNotations.

Section ReactSurv.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Life := (@Life K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation S := (St Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation view_of := (view_of Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation target := (target Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).

  (** ** Hypotheses

      None for the structural part: the invariant carried along the run is
      [Termination.TInvW] (WF, Prov, Inv2, SpawnOwn), which every step keeps
      with no hypothesis on the components or the service
      ([tinvw_step]). [hit_loses] and [react_survival] add only
      well-foundedness of [Above], to turn a quiet end into a settled one
      ([Progress.quiet_settled]). *)
  Hypothesis HwfA : well_founded (fun c' c : C => Above Σ prog c c').

  Local Notation SInv := (TInvW K_eq_dec Σ prog) (only parsing).
  Local Notation sinv_step := (tinvw_step K_eq_dec Σ prog) (only parsing).
  Local Notation sinv_wf := (tw_wf K_eq_dec Σ prog) (only parsing).
  Local Notation in_uops := (@in_uops K Σ) (only parsing).

  (** Every [StateInv.SInv] state is a [TInvW] state. *)
  Lemma sinv_tinv (γ : State) : StateInv.SInv K_eq_dec Σ prog γ -> TInvW K_eq_dec Σ prog γ.
  Proof. intros SI; exact (c0_t K_eq_dec Σ prog γ (s_c K_eq_dec Σ prog γ SI)). Qed.

  Lemma uacc_bound (γ : State) m f k p t g :
    SInv γ -> fibers γ m = Some f -> In (k, p, t, g) (@uacc K Σ C f) -> p < next γ /\ t < next γ.
  Proof.
    intros SI Hm I; unfold uacc in I; apply in_uops in I.
    destruct (proj2 (pv_fib Σ prog γ (tw_prov K_eq_dec Σ prog γ SI) m f Hm) k p t g I) as (Hp & Ht & _).
    auto.
  Qed.

  (** * Per-step facts about one fiber and one binding *)

  Definition uid (u : Undo) : nat :=
    match u with UOp _ _ _ t _ => t | UProv _ _ p => p | USpawn _ m => m end.
  Definition unloading (l : Life) : bool :=
    match l with Unloading _ _ _ _ => true | _ => false end.

  Lemma uid_lt (γ : State) x f u :
    SInv γ -> fibers γ x = Some f -> In u (acc_of (life f)) -> uid u < next γ.
  Proof.
    intros SI Hx Hin; pose proof (sinv_wf γ SI) as W.
    destruct u as [k p t g|k p|m]; cbn.
    - apply (in_uops k p t g) in Hin; exact (proj2 (uacc_bound γ x f k p t g SI Hx Hin)).
    - destruct (wf_uprov _ _ _ _ W x f k p Hx Hin) as (b & Hb & <- & _).
      exact (wf_pids _ _ _ _ W k b Hb).
    - exact (wf_spawn_lt _ _ _ _ W x f m Hx Hin).
  Qed.

  Lemma step_next' (γ γ' : State) ℓ : step γ ℓ = Some γ' -> next γ <= next γ'.
  Proof.
    intros H; destruct ℓ; cbn [Calculus.step] in H; unfold load_step, undo_step in H; cbv zeta in H;
      repeat match type of H with context [match ?e with _ => _ end] => destruct e end;
      try discriminate; injection H as <-; cbn; lia.
  Qed.

  Local Ltac crush H :=
    cbn [Calculus.step] in H; unfold load_step, undo_step in H; cbv zeta in H;
    repeat match type of H with context [match ?e with _ => _ end] => destruct e eqn:? end;
    try discriminate; injection H as <-.

  (** A fiber present after a step, other than a newly drawn name, was
      present before with the same component and parent; it stays disposed;
      its accumulator only gains the item just drawn; and an Unloading
      fiber stays Unloading unless its accumulator was empty. *)
  Lemma fiber_step (γ γ' : State) ℓ x f' :
    step γ ℓ = Some γ' -> fibers γ' x = Some f' -> x <> next γ ->
    exists f, fibers γ x = Some f /\ fcomp f' = fcomp f /\ parent f' = parent f /\
      (disposed f = true -> disposed f' = true) /\
      (forall u, In u (acc_of (life f')) -> In u (acc_of (life f)) \/ uid u = next γ) /\
      (unloading (life f) = true -> unloading (life f') = true \/ acc_of (life f) = []).
  Proof.
    intros H Hx Hne; destruct ℓ; crush H; cbn in Hx; unfold fupd in Hx;
      repeat match type of Hx with context [Nat.eqb ?a ?b] =>
        let E := fresh "E" in destruct (Nat.eqb_spec a b) as [E|E] end;
      subst; try congruence;
      try (injection Hx as <-);
      try (eexists; split; [eassumption|]; cbn;
           repeat match goal with E : life _ = _ |- _ => rewrite E; clear E end; cbn;
           repeat split; intros; try discriminate; try assumption;
           repeat match goal with Hi : _ = _ \/ _ |- _ => destruct Hi as [<-|?] end;
           cbn; try reflexivity; try (left; assumption); try (right; reflexivity); intuition; fail).
  Qed.

  Local Ltac eqbs H :=
    repeat match type of H with context [Nat.eqb ?a ?b] =>
      let E := fresh "E" in destruct (Nat.eqb_spec a b) as [E|E] end.

  (** Only [L-Remove] takes a fiber away, and only a disposed Inactive one. *)
  Lemma fiber_gone (γ γ' : State) ℓ x f :
    step γ ℓ = Some γ' -> fibers γ x = Some f -> fibers γ' x = None ->
    disposed f = true /\ is_installed Σ (life f) = false.
  Proof.
    intros H Hx Hx'; destruct ℓ; crush H; cbn in Hx'; unfold fupd in Hx'; eqbs Hx';
      subst; try congruence.
    apply andb_true_iff in Heqb as [Hd _]; rewrite Heqo in Hx; injection Hx as <-.
    rewrite Heql; auto.
  Qed.

  (** Only [O-Dispose] of the fiber and [L-RetireChild] of a fiber
      holding its spawn item at the head dispose it. *)
  Lemma fiber_dispose (γ γ' : State) ℓ x f f' :
    step γ ℓ = Some γ' -> fibers γ x = Some f -> fibers γ' x = Some f' ->
    disposed f = false -> disposed f' = true -> x <> next γ ->
    ℓ = ODispose x \/ exists y fy acc w z, fibers γ y = Some fy /\
      life fy = Unloading Σ (USpawn Σ x :: acc) w z.
  Proof.
    intros H Hx Hx' D D' Hne; destruct ℓ; crush H; cbn in Hx'; unfold fupd in Hx'; eqbs Hx';
      subst; try congruence; try (rewrite Hx in Hx'; congruence);
      try (injection Hx' as <-; cbn in D'; rewrite Heqo in Hx; injection Hx as <-; congruence);
      try (rewrite Heqo in Hx; congruence); auto.
    right; do 5 eexists; split; [exact Heqo | exact Heql].
  Qed.

  (** An Active fiber stays Active under the same view, gains an item on
      top ([O-React]), or unloads its accumulator, by [O-Restart] or when
      its target no longer is its view ([L-Leave]). *)
  Lemma active_step (γ γ' : State) ℓ x f acc w f' :
    step γ ℓ = Some γ' -> fibers γ x = Some f -> life f = Active Σ acc w -> fibers γ' x = Some f' ->
    x <> next γ ->
    life f' = Active Σ acc w \/ (exists u, life f' = Active Σ (u :: acc) w) \/
    (life f' = Unloading Σ acc w None /\
     (ℓ = ORestart x \/ target_is K_eq_dec Σ prog γ x w = false)).
  Proof.
    intros H Hx Hl Hx' Hne; destruct ℓ; crush H; cbn in Hx'; unfold fupd in Hx'; eqbs Hx';
      subst; try congruence; try (rewrite Hx in Hx'; injection Hx' as <-; rewrite Hl; auto; fail);
      try (rewrite Heqo in Hx; injection Hx as <-; congruence);
      try (injection Hx' as <-; cbn; rewrite Heqo in Hx; injection Hx as <-;
           rewrite Hl in *; repeat match goal with E : Active _ _ _ = Active _ _ _ |- _ =>
             injection E as <- <- end; cbn; eauto; fail).
    all: try (rewrite Heqo0 in Hx; injection Hx as <-; injection Hx' as <-; cbn; left; exact Hl).
  Qed.

  Local Ltac keqs H :=
    unfold bupd, keqb in H;
    repeat match type of H with context [K_eq_dec ?a ?b] =>
      let E := fresh "E" in destruct (K_eq_dec a b) as [E|E] end.

  (** A binding after a step was there before, under the same pid and
      owner, or carries the pid just drawn. *)
  Lemma bind_step (γ γ' : State) ℓ k b' :
    step γ ℓ = Some γ' -> binds γ' k = Some b' ->
    (exists b, binds γ k = Some b /\ pid b' = pid b /\ owner b' = owner b) \/ pid b' = next γ.
  Proof.
    intros H Hk; destruct ℓ; crush H; cbn in Hk; keqs Hk; subst;
      try (left; eexists; split; [eassumption|]; auto; fail);
      try (injection Hk as <-; cbn; auto; fail);
      try (left; eexists; split; [eassumption|]; injection Hk as <-; cbn; auto; fail);
      congruence.
  Qed.

  (** A binding is withdrawn only by its owner unloading. *)
  Lemma bind_keep (γ γ' : State) ℓ k b :
    WF γ -> step γ ℓ = Some γ' -> binds γ k = Some b ->
    (exists b', binds γ' k = Some b' /\ pid b' = pid b /\ owner b' = owner b) \/
    (exists fo, fibers γ (owner b) = Some fo /\ unloading (life fo) = true).
  Proof.
    intros W H Hk; destruct ℓ; crush H; cbn; unfold bupd, keqb;
      repeat match goal with |- context [K_eq_dec ?a ?b] =>
        let E := fresh "E" in destruct (K_eq_dec a b) as [E|E] end; subst;
      try (left; eexists; split; [eassumption|]; auto; fail);
      try congruence;
      try (rewrite Hk in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end;
           left; eexists; split; [reflexivity|]; cbn; auto; fail).
    (* the provision withdrawn is the owner's own *)
    right; match goal with Hl : life f = Unloading _ (UProv _ ?kk ?pp :: _) _ _ |- _ =>
      assert (Hin : In (UProv Σ kk pp) (acc_of (life f))) by (rewrite Hl; left; reflexivity);
      destruct (wf_uprov _ _ _ _ W n f kk pp Heqo Hin) as (b1 & Hb1 & _ & Ho) end.
    rewrite Hk in Hb1; injection Hb1 as <-; rewrite Ho; exists f; split; [exact Heqo|].
    rewrite Heql; reflexivity.
  Qed.

  Lemma run_app (γ γ' : State) l1 l2 :
    run_labels K_eq_dec Σ prog γ (l1 ++ l2) = Some γ' ->
    exists γm, run_labels K_eq_dec Σ prog γ l1 = Some γm /\ run_labels K_eq_dec Σ prog γm l2 = Some γ'.
  Proof.
    revert γ; induction l1 as [|ℓ l1 IH]; intros γ H; cbn in *; [eauto|].
    destruct (step γ ℓ) as [γ1|]; [exact (IH γ1 H) | discriminate].
  Qed.

  Lemma resolve_ext (γ γ' : State) ks :
    (forall k, In k ks -> visible Σ γ k = visible Σ γ' k) ->
    resolve Σ γ ks = resolve Σ γ' ks.
  Proof.
    induction ks as [|k ks IH]; intros E; cbn; [reflexivity|].
    rewrite (E k (or_introl eq_refl)), IH; [reflexivity|]; intros k' H; apply E; right; exact H.
  Qed.

  Lemma resolve_some (γ : State) ks w k :
    resolve Σ γ ks = Some w -> In k ks -> exists p, visible Σ γ k = Some p.
  Proof.
    revert w; induction ks as [|k' ks IH]; intros w H Hin; [destruct Hin|]; cbn in H.
    destruct (visible Σ γ k') as [p|] eqn:Ev; [|discriminate].
    destruct (resolve Σ γ ks) as [w'|] eqn:Er; [|discriminate].
    destruct Hin as [<-|Hin]; [eauto | exact (IH w' eq_refl Hin)].
  Qed.

  Lemma resolve_in (γ : State) ks w k p :
    resolve Σ γ ks = Some w -> In k ks -> visible Σ γ k = Some p -> In (k, p) w.
  Proof.
    revert w; induction ks as [|k' ks IH]; intros w H Hin Hv; [destruct Hin|]; cbn in H.
    destruct (visible Σ γ k') as [p'|] eqn:Ev; [|discriminate].
    destruct (resolve Σ γ ks) as [w'|] eqn:Er; [|discriminate].
    injection H as <-; destruct Hin as [<-|Hin].
    - rewrite Hv in Ev; injection Ev as <-; left; reflexivity.
    - right; exact (IH w' eq_refl Hin Hv).
  Qed.

  Lemma target_some (γ : State) x w :
    target γ x = Some w -> exists f, fibers γ x = Some f /\ disposed f = false /\
      resolve Σ γ (cdeps (fcomp f)) = Some w.
  Proof.
    unfold Calculus.target; destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
    destruct (disposed f) eqn:Hd; [discriminate|]; intros H; exists f; auto.
  Qed.

  Lemma visible_some (γ : State) k p :
    visible Σ γ k = Some p -> exists b fo, binds γ k = Some b /\ pid b = p /\
      fibers γ (owner b) = Some fo /\ is_active Σ (life fo) = true.
  Proof.
    unfold visible; destruct (binds γ k) as [b|] eqn:Hb; [|discriminate].
    destruct (fibers γ (owner b)) as [fo|] eqn:Ho; [|discriminate].
    destruct (is_active Σ (life fo)) eqn:Ea; [|discriminate]; intros [= <-]; exists b, fo; auto.
  Qed.

  (** * The upstream cone of a reaction

      [O-React n i] takes [γ0] to [γ1] and draws the child [next γ0]. The
      cone of [n] is closed under parents and under the providers of the
      keys its members declare, read in [γ1]. *)
  Section Cone.
    Variables (γ0 γ1 : State) (n i : nat).
    Hypothesis SI0 : SInv γ0.
    Hypothesis HR : step γ0 (OReact n i) = Some γ1.

    Inductive Cone : nat -> Prop :=
    | cone_here : Cone n
    | cone_parent x f q : Cone x -> fibers γ1 x = Some f -> parent f = Some q -> Cone q
    | cone_prov x f k b : Cone x -> fibers γ1 x = Some f -> In k (cdeps (fcomp f)) ->
        binds γ1 k = Some b -> Cone (owner b).

    (** Delivered upstream-settled: every member is Active under its target. *)
    Hypothesis Up : forall x, Cone x ->
      exists f acc w, fibers γ1 x = Some f /\ life f = Active Σ acc w /\ target γ1 x = Some w.

    (** A hit: a member restarted or disposed, or the child disposed. *)
    Definition Hit (ℓ : @Label C) : Prop :=
      (exists x, Cone x /\ (ℓ = ODispose x \/ ℓ = ORestart x)) \/ ℓ = ODispose (next γ0).

    (** ** Facts at [γ1] *)
    Lemma react_facts : exists f acc w c,
      fibers γ0 n = Some f /\ life f = Active Σ acc w /\
      fibers γ1 n = Some (mkFiber Σ (fcomp f) (parent f) (disposed f) (Active Σ (USpawn Σ (next γ0) :: acc) w)) /\
      fibers γ1 (next γ0) = Some (mkFiber Σ c (Some n) false (Inactive Σ None)) /\
      next γ1 = Nat.succ (next γ0) /\ n < next γ0.
    Proof.
      pose proof HR as H; cbn [Calculus.step] in H.
      destruct (fibers γ0 n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      destruct (nth_error (reacts Σ (prog (fcomp f))) i) as [c|] eqn:Hc; [|discriminate].
      destruct (disposed f || conflict K_eq_dec Σ prog γ0 c); [discriminate|]; injection H as <-.
      pose proof (wf_names _ _ _ _ (sinv_wf γ0 SI0) n f Hn) as Hlt.
      exists f, acc, w, c; cbn; unfold fupd; rewrite ?Nat.eqb_refl.
      repeat match goal with |- context [Nat.eqb ?a ?b] =>
        destruct (Nat.eqb_spec a b); [lia|] end; repeat split; auto.
    Qed.

    Lemma SI1 : SInv γ1.
    Proof. exact (sinv_step γ0 γ1 _ SI0 HR). Qed.

    Lemma W1 : WF γ1.
    Proof. exact (sinv_wf γ1 SI1). Qed.

    (** A member's accumulator in [γ1] is not empty: it holds the reaction's
        spawn, a child's spawn, or a provision. *)
    Lemma cone_acc x f A w : Cone x -> fibers γ1 x = Some f -> life f = Active Σ A w -> A <> [].
    Proof.
      intros Hc Hx Hl E; subst A; inversion Hc; subst.
      - destruct react_facts as (f0 & acc & w0 & c & _ & _ & H1 & _); rewrite H1 in Hx.
        injection Hx as <-; discriminate.
      - destruct (wf_parent _ _ _ _ W1 x0 f0 x H0 H1) as (fq & Hq & _ & Hin).
        rewrite Hx in Hq; injection Hq as <-; rewrite Hl in Hin; destruct Hin.
      - destruct (wf_bind _ _ _ _ W1 k b H2) as (fo & Ho & _ & _ & Hin).
        rewrite Hx in Ho; injection Ho as <-; rewrite Hl in Hin; destruct Hin.
    Qed.

    (** ** Invariants along any run from [γ1] *)
    Record RInv (γ : State) : Prop := {
      r_s : SInv γ;
      r_next : next γ1 <= next γ;
      r_same : forall x f1 f, fibers γ1 x = Some f1 -> fibers γ x = Some f ->
        fcomp f = fcomp f1 /\ parent f = parent f1;
      r_po : forall k b1 b, binds γ1 k = Some b1 -> binds γ k = Some b -> pid b = pid b1 ->
        owner b = owner b1;
      (* while any of its items in [γ1] is left, a fiber Active in [γ1] is
         Active over them under the same view, or Unloading *)
      r_g : forall x f1 A w f, fibers γ1 x = Some f1 -> life f1 = Active Σ A w ->
        fibers γ x = Some f -> (exists u, In u A /\ In u (acc_of (life f))) ->
        (exists pre, life f = Active Σ (pre ++ A) w) \/ unloading (life f) = true
    }.

    Lemma rinv_1 : RInv γ1.
    Proof.
      split; [exact SI1 | lia | |  |].
      - intros x f1 f H1 H; rewrite H1 in H; injection H as <-; auto.
      - intros k b1 b H1 H; rewrite H1 in H; injection H as <-; auto.
      - intros x f1 A w f H1 Hl H _; rewrite H1 in H; injection H as <-; left; exists []; exact Hl.
    Qed.

    Lemma old_name (γ : State) x f1 : RInv γ -> fibers γ1 x = Some f1 -> x <> next γ.
    Proof.
      intros R H1; pose proof (wf_names _ _ _ _ W1 x f1 H1); pose proof (r_next _ R); lia.
    Qed.

    Lemma uid_old (γ : State) x f1 u : RInv γ -> fibers γ1 x = Some f1 ->
      In u (acc_of (life f1)) -> uid u < next γ.
    Proof.
      intros R H1 Hin; pose proof (uid_lt γ1 x f1 u SI1 H1 Hin); pose proof (r_next _ R); lia.
    Qed.

    Lemma rinv_step (γ γ' : State) ℓ : RInv γ -> step γ ℓ = Some γ' -> RInv γ'.
    Proof.
      intros R H; pose proof (step_next' _ _ _ H) as Hn.
      split; [exact (sinv_step _ _ _ (r_s _ R) H) | pose proof (r_next _ R); lia | | |].
      - intros x f1 f' H1 H'.
        destruct (fiber_step _ _ _ _ _ H H' (old_name γ x f1 R H1)) as (f & Hx & Ec & Ep & _).
        destruct (r_same _ R x f1 f H1 Hx); split; congruence.
      - intros k b1 b' H1 H' Ep.
        destruct (bind_step _ _ _ _ _ H H') as [(b & Hb & Ep' & Eo)|E].
        + rewrite Eo; apply (r_po _ R k b1 b H1 Hb); congruence.
        + exfalso; pose proof (wf_pids _ _ _ _ W1 k b1 H1); pose proof (r_next _ R); lia.
      - intros x f1 A w f' H1 Hl H' (u & HuA & Hu').
        pose proof (old_name γ x f1 R H1) as Hne.
        destruct (fiber_step _ _ _ _ _ H H' Hne) as (f & Hx & _ & _ & _ & Hacc & Hunl).
        assert (Hu : In u (acc_of (life f))).
        { destruct (Hacc u Hu') as [Hu|Hu]; [exact Hu|].
          exfalso; pose proof (uid_old γ x f1 u R H1 ltac:(rewrite Hl; exact HuA)); lia. }
        destruct (r_g _ R x f1 A w f H1 Hl Hx (ex_intro _ u (conj HuA Hu))) as [(pre & Ha)|Hun].
        + destruct (active_step _ _ _ _ _ _ _ _ H Hx Ha H' Hne) as [E|[(u' & E)|(E & _)]].
          * left; exists pre; exact E.
          * left; exists (u' :: pre); exact E.
          * right; rewrite E; reflexivity.
        + destruct (Hunl Hun) as [E|E]; [right; exact E|].
          rewrite E in Hu; destruct Hu.
    Qed.

    Lemma rinv_run (γ γ' : State) ls :
      RInv γ -> run_labels K_eq_dec Σ prog γ ls = Some γ' -> RInv γ'.
    Proof.
      revert γ; induction ls as [|ℓ ls IH]; intros γ R H; cbn in H; [injection H as <-; exact R|].
      destruct (step γ ℓ) as [γm|] eqn:Hs; [|discriminate].
      exact (IH γm (rinv_step γ γm ℓ R Hs) H).
    Qed.

    (** ** No hit: the cone stays put and the child stays *)

    (** A member still Active over its accumulator of [γ1], under the same
        view, not disposed. *)
    Definition Intact (γ : State) x : Prop :=
      exists f1 A w f pre, fibers γ1 x = Some f1 /\ life f1 = Active Σ A w /\
        fibers γ x = Some f /\ fcomp f = fcomp f1 /\ parent f = parent f1 /\
        disposed f = false /\ life f = Active Σ (pre ++ A) w.

    Record GInv (γ : State) : Prop := {
      g_int : forall x, Cone x -> Intact γ x;
      g_bind : forall x f1 k b1, Cone x -> fibers γ1 x = Some f1 -> In k (cdeps (fcomp f1)) ->
        binds γ1 k = Some b1 -> exists b, binds γ k = Some b /\ pid b = pid b1 /\ owner b = owner b1;
      g_m : exists fm, fibers γ (next γ0) = Some fm /\ disposed fm = false
    }.

    Lemma up_disposed x f acc w : Cone x -> fibers γ1 x = Some f -> life f = Active Σ acc w ->
      disposed f = false /\ target γ1 x = Some w.
    Proof.
      intros Hc Hx Hl; destruct (Up x Hc) as (f' & acc' & w' & Hx' & Hl' & Ht).
      rewrite Hx in Hx'; injection Hx' as <-; rewrite Hl in Hl'; injection Hl' as <- <-.
      destruct (target_some γ1 x w Ht) as (f' & Hx' & Hd & _); rewrite Hx in Hx'; injection Hx' as <-.
      auto.
    Qed.

    Lemma ginv_1 : GInv γ1.
    Proof.
      split.
      - intros x Hc; destruct (Up x Hc) as (f & acc & w & Hx & Hl & _).
        exists f, acc, w, f, []; repeat split; auto; exact (proj1 (up_disposed x f acc w Hc Hx Hl)).
      - intros x f1 k b1 _ _ _ H; exists b1; auto.
      - destruct react_facts as (_ & _ & _ & c & _ & _ & _ & Hm & _); eexists; split; [exact Hm|reflexivity].
    Qed.

    Lemma intact_active (γ : State) x : GInv γ -> Cone x ->
      exists f, fibers γ x = Some f /\ is_active Σ (life f) = true.
    Proof.
      intros G Hc; destruct (g_int _ G x Hc) as (f1 & A & w & f & pre & _ & _ & Hx & _ & _ & _ & Hl).
      exists f; rewrite Hl; auto.
    Qed.

    (** The view of a member is still its target. *)
    Lemma target_keep (γ : State) x f1 A w : GInv γ -> Cone x ->
      fibers γ1 x = Some f1 -> life f1 = Active Σ A w -> target γ x = Some w.
    Proof.
      intros G Hc H1 Hl1; destruct (up_disposed x f1 A w Hc H1 Hl1) as [_ Ht1].
      destruct (target_some γ1 x w Ht1) as (f1' & H1' & Hd1 & Hr1); rewrite H1 in H1'; injection H1' as <-.
      destruct (g_int _ G x Hc) as (f1' & A' & w' & f & pre & H1' & _ & Hx & Ec & _ & Hd & _).
      rewrite H1 in H1'; injection H1' as <-.
      unfold Calculus.target; rewrite Hx, Hd, Ec, <- Hr1; apply resolve_ext.
      intros k Hk; destruct (resolve_some γ1 _ w k Hr1 Hk) as (p & Hv).
      rewrite Hv; destruct (visible_some γ1 k p Hv) as (b1 & fo1 & Hb1 & <- & _ & _).
      pose proof (cone_prov x f1 k b1 Hc H1 Hk Hb1) as Hco.
      destruct (g_bind _ G x f1 k b1 Hc H1 Hk Hb1) as (b & Hb & Ep & Eo).
      destruct (intact_active γ _ G Hco) as (fo & Ho & Ha).
      unfold visible; rewrite Hb, Eo, Ho, Ha, Ep; reflexivity.
    Qed.

    Lemma ginv_step (γ γ' : State) ℓ : RInv γ -> GInv γ -> ~ Hit ℓ -> step γ ℓ = Some γ' -> GInv γ'.
    Proof.
      intros R G NH H; pose proof (sinv_wf γ (r_s _ R)) as W.
      pose proof (tw_so K_eq_dec Σ prog γ (r_s _ R)) as SO.
      (* a fiber held by a member is never retired *)
      assert (NoRet : forall x f, fibers γ x = Some f -> (exists q, parent f = Some q /\ Cone q) ->
                forall y fy acc w z, fibers γ y = Some fy -> life fy = Unloading Σ (USpawn Σ x :: acc) w z -> False).
      { intros x f Hx (q & Hp & Hq) y fy acc w z Hy Hly.
        pose proof (SO y fy x f Hy ltac:(rewrite Hly; left; reflexivity) Hx) as Ep.
        rewrite Hp in Ep; injection Ep as ->.
        destruct (intact_active γ y G Hq) as (fy' & Hy' & Ha); rewrite Hy in Hy'; injection Hy' as <-.
        rewrite Hly in Ha; discriminate. }
      split.
      - intros x Hc; destruct (g_int _ G x Hc) as (f1 & A & w & f & pre & H1 & Hl1 & Hx & Ec & Ep & Hd & Hl).
        pose proof (old_name γ x f1 R H1) as Hne.
        destruct (fibers γ' x) as [f'|] eqn:Hx'.
        2:{ destruct (fiber_gone _ _ _ _ _ H Hx Hx') as [Hd' _]; congruence. }
        destruct (fiber_step _ _ _ _ _ H Hx' Hne) as (f0 & Hx0 & Ec' & Ep' & _).
        rewrite Hx in Hx0; injection Hx0 as <-.
        assert (Hd' : disposed f' = false).
        { destruct (disposed f') eqn:D'; [|reflexivity]; exfalso.
          destruct (fiber_dispose _ _ _ _ _ _ H Hx Hx' Hd D' Hne) as [->|(y & fy & acc & w' & z & Hy & Hly)].
          - apply NH; left; exists x; auto.
          - apply (NoRet x f Hx) with (y := y) (fy := fy) (acc := acc) (w := w') (z := z); auto.
            destruct (parent f1) as [q|] eqn:Hq.
            + exists q; split; [congruence | exact (cone_parent x f1 q Hc H1 Hq)].
            + exfalso; pose proof (SO y fy x f Hy ltac:(rewrite Hly; left; reflexivity) Hx); congruence. }
        destruct (active_step _ _ _ _ _ _ _ _ H Hx Hl Hx' Hne) as [E|[(u & E)|(E & [->|Ht])]].
        + exists f1, A, w, f', pre; repeat split; auto; congruence.
        + exists f1, A, w, f', (u :: pre); repeat split; auto; congruence.
        + exfalso; apply NH; left; exists x; auto.
        + exfalso; unfold target_is in Ht; rewrite (target_keep γ x f1 A w G Hc H1 Hl1) in Ht.
          destruct (view_eq_dec K_eq_dec w w); congruence.
      - intros x f1 k b1 Hc H1 Hk Hb1.
        destruct (g_bind _ G x f1 k b1 Hc H1 Hk Hb1) as (b & Hb & Ep & Eo).
        destruct (bind_keep _ _ _ _ _ W H Hb) as [(b' & Hb' & Ep' & Eo')|(fo & Ho & Hu)].
        + exists b'; repeat split; congruence.
        + exfalso; rewrite Eo in Ho.
          destruct (intact_active γ _ G (cone_prov x f1 k b1 Hc H1 Hk Hb1)) as (fo' & Ho' & Ha).
          rewrite Ho in Ho'; injection Ho' as <-; destruct (life fo); discriminate.
      - destruct (g_m _ G) as (fm & Hm & Hd).
        destruct react_facts as (_ & _ & _ & c & _ & _ & _ & Hm1 & Hn1 & _).
        assert (Hne : next γ0 <> next γ).
        { pose proof (r_next _ R) as Hr; rewrite Hn1 in Hr; intros E; rewrite <- E in Hr; exact (Nat.nle_succ_diag_l _ Hr). }
        destruct (fibers γ' (next γ0)) as [fm'|] eqn:Hm'.
        2:{ destruct (fiber_gone _ _ _ _ _ H Hm Hm') as [Hd' _]; congruence. }
        exists fm'; split; [reflexivity|].
        destruct (disposed fm') eqn:D'; [|reflexivity]; exfalso.
        destruct (fiber_dispose _ _ _ _ _ _ H Hm Hm' Hd D' Hne) as [->|(y & fy & acc & w' & z & Hy & Hly)].
        + apply NH; right; reflexivity.
        + apply (NoRet (next γ0) fm Hm) with (y := y) (fy := fy) (acc := acc) (w := w') (z := z); auto.
          exists n; split; [|exact cone_here].
          destruct (r_same _ R _ _ _ Hm1 Hm) as [_ ->]; reflexivity.
    Qed.

    Lemma ginv_run (γ γ' : State) ls : RInv γ -> GInv γ ->
      (forall ℓ, In ℓ ls -> ~ Hit ℓ) -> run_labels K_eq_dec Σ prog γ ls = Some γ' -> GInv γ'.
    Proof.
      revert γ; induction ls as [|ℓ ls IH]; intros γ R G NH H; cbn in H; [injection H as <-; exact G|].
      destruct (step γ ℓ) as [γm|] eqn:Hs; [|discriminate].
      apply (IH γm (rinv_step γ γm ℓ R Hs) (ginv_step γ γm ℓ R G (NH ℓ (or_introl eq_refl)) Hs)); auto.
      intros ℓ' Hin; apply NH; right; exact Hin.
    Qed.

    (** Survival, the easy half: with no hit the child is still there, and
        every member is still Active over what it held. *)
    Theorem survive_no_hit (γ : State) ls :
      run_labels K_eq_dec Σ prog γ1 ls = Some γ -> (forall ℓ, In ℓ ls -> ~ Hit ℓ) ->
      (exists fm, fibers γ (next γ0) = Some fm /\ disposed fm = false) /\
      (forall x, Cone x -> Intact γ x).
    Proof.
      intros H NH; pose proof (ginv_run γ1 γ ls rinv_1 ginv_1 NH H) as G.
      split; [exact (g_m _ G) | exact (g_int _ G)].
    Qed.

    (** ** A hit: the member never comes back as it was *)

    Definition Dead (γ : State) x : Prop :=
      fibers γ x = None \/ exists f, fibers γ x = Some f /\ disposed f = true.

    (** Gone, disposed, short of an item of [A], or Unloading. *)
    Definition Broken (γ : State) x (A : list Undo) : Prop :=
      Dead γ x \/ exists f, fibers γ x = Some f /\
        ((exists u, In u A /\ ~ In u (acc_of (life f))) \/ unloading (life f) = true).

    Lemma dead_step (γ γ' : State) ℓ x : step γ ℓ = Some γ' -> x <> next γ -> Dead γ x -> Dead γ' x.
    Proof.
      intros H Hne D; unfold Dead in *; destruct (fibers γ' x) as [f'|] eqn:Hx'; [|left; reflexivity].
      destruct (fiber_step _ _ _ _ _ H Hx' Hne) as (f & Hx & _ & _ & Hd & _).
      destruct D as [D|(f0 & Hx0 & D)]; [congruence|].
      rewrite Hx in Hx0; injection Hx0 as <-; right; exists f'; auto.
    Qed.

    Lemma broken_step (γ γ' : State) ℓ x f1 A w : RInv γ -> step γ ℓ = Some γ' ->
      fibers γ1 x = Some f1 -> life f1 = Active Σ A w -> A <> [] -> Broken γ x A -> Broken γ' x A.
    Proof.
      intros R H H1 Hl1 HA B; pose proof (old_name γ x f1 R H1) as Hne; unfold Broken, Dead in *.
      destruct (fibers γ' x) as [f'|] eqn:Hx'; [|left; left; reflexivity].
      destruct (fiber_step _ _ _ _ _ H Hx' Hne) as (f & Hx & _ & _ & Hd & Hacc & Hunl).
      assert (Miss : forall u, In u A -> ~ In u (acc_of (life f)) -> ~ In u (acc_of (life f'))) by
        (intros u Hu Hn Hin; destruct (Hacc u Hin) as [Hin'|E]; [exact (Hn Hin')|];
         pose proof (uid_old γ x f1 u R H1 ltac:(rewrite Hl1; exact Hu)); lia).
      destruct B as [[D|(f0 & Hx0 & D)]|(f0 & Hx0 & [(u & Hu & Hn)|Hun])]; try congruence;
        rewrite Hx in Hx0; injection Hx0 as <-.
      - left; right; exists f'; auto.
      - right; exists f'; split; [reflexivity|]; left; exists u; split; [exact Hu|]; exact (Miss u Hu Hn).
      - destruct (Hunl Hun) as [E|E]; [right; exists f'; auto|].
        destruct A as [|u A']; [congruence|].
        right; exists f'; split; [reflexivity|]; left; exists u; split; [left; reflexivity|].
        apply (Miss u (or_introl eq_refl)); rewrite E; intros [].
    Qed.

    Lemma broken_run (γ γ' : State) ls x f1 A w : RInv γ ->
      run_labels K_eq_dec Σ prog γ ls = Some γ' ->
      fibers γ1 x = Some f1 -> life f1 = Active Σ A w -> A <> [] -> Broken γ x A -> Broken γ' x A.
    Proof.
      revert γ; induction ls as [|ℓ ls IH]; intros γ R H H1 Hl1 HA B; cbn in H; [injection H as <-; exact B|].
      destruct (step γ ℓ) as [γm|] eqn:Hs; [|discriminate].
      exact (IH γm (rinv_step γ γm ℓ R Hs) H H1 Hl1 HA (broken_step γ γm ℓ x f1 A w R Hs H1 Hl1 HA B)).
    Qed.

    Lemma dead_run (γ γ' : State) ls : RInv γ ->
      run_labels K_eq_dec Σ prog γ ls = Some γ' -> Dead γ (next γ0) -> Dead γ' (next γ0).
    Proof.
      destruct react_facts as (_ & _ & _ & c & _ & _ & _ & Hm1 & _).
      revert γ; induction ls as [|ℓ ls IH]; intros γ R H D; cbn in H; [injection H as <-; exact D|].
      destruct (step γ ℓ) as [γm|] eqn:Hs; [|discriminate].
      exact (IH γm (rinv_step γ γm ℓ R Hs) H (dead_step γ γm ℓ _ Hs (old_name γ _ _ R Hm1) D)).
    Qed.

    (** The hit itself breaks its target. *)
    Lemma hit_broken (γ γ' : State) ℓ : step γ ℓ = Some γ' -> Hit ℓ ->
      (exists x f1 A w, Cone x /\ fibers γ1 x = Some f1 /\ life f1 = Active Σ A w /\ Broken γ' x A) \/
      Dead γ' (next γ0).
    Proof.
      intros H [(x & Hc & [-> | ->])| ->].
      - left; destruct (Up x Hc) as (f1 & A & w & H1 & Hl1 & _); exists x, f1, A, w; repeat split; auto.
        cbn [Calculus.step] in H; destruct (fibers γ x) as [f|]; [|discriminate]; injection H as <-.
        left; right; eexists; split; [cbn; unfold fupd; rewrite Nat.eqb_refl; reflexivity | reflexivity].
      - left; destruct (Up x Hc) as (f1 & A & w & H1 & Hl1 & _); exists x, f1, A, w; repeat split; auto.
        destruct (restart_shape K_eq_dec Σ prog _ _ x H) as (f & acc & w' & _ & _ & _ & ->).
        right; eexists; split; [cbn; unfold fupd; rewrite Nat.eqb_refl; reflexivity|]; right; reflexivity.
      - right; cbn [Calculus.step] in H; destruct (fibers γ (next γ0)) as [f|]; [|discriminate].
        injection H as <-; right; eexists; split; [cbn; unfold fupd; rewrite Nat.eqb_refl; reflexivity | reflexivity].
    Qed.

    (** ** At a quiet end *)
    Lemma settled_nd (γ : State) x f : settled Σ prog γ -> fibers γ x = Some f ->
      disposed f = false /\ unloading (life f) = false.
    Proof.
      intros ST Hx; pose proof (ST x f Hx) as S1; unfold settled_fiber in S1.
      destruct (life f) as [[z|]| | |] eqn:Hl; try contradiction; cbn.
      - auto.
      - destruct S1; auto.
      - destruct (target_some γ x _ S1) as (f' & Hx' & Hd & _); rewrite Hx in Hx'; injection Hx' as <-; auto.
    Qed.

    Lemma end_intact (γ : State) x f1 A w f : RInv γ -> settled Σ prog γ ->
      fibers γ1 x = Some f1 -> life f1 = Active Σ A w -> fibers γ x = Some f ->
      (exists u, In u A /\ In u (acc_of (life f))) -> Intact γ x.
    Proof.
      intros R ST H1 Hl1 Hx Hu; destruct (settled_nd γ x f ST Hx) as [Hd Hun].
      destruct (r_g _ R x f1 A w f H1 Hl1 Hx Hu) as [(pre & Hl)|E]; [|congruence].
      destruct (r_same _ R x f1 f H1 Hx) as [Ec Ep].
      exists f1, A, w, f, pre; repeat split; auto.
    Qed.

    (** With the child still there, the whole cone is intact: follow the
        spawn and provision items from the child upwards. *)
    Lemma all_intact (γ : State) : RInv γ -> settled Σ prog γ ->
      (exists fm, fibers γ (next γ0) = Some fm) -> forall x, Cone x -> Intact γ x.
    Proof.
      intros R ST (fm & Hm) x Hc; pose proof (sinv_wf γ (r_s _ R)) as W.
      induction Hc as [|x f q Hc IH H1 Hp|x f k b Hc IH H1 Hk Hb].
      - destruct react_facts as (f0 & acc & w & c & _ & _ & Hn1 & Hm1 & _).
        destruct (r_same _ R _ _ _ Hm1 Hm) as [_ Ep].
        destruct (wf_parent _ _ _ _ W _ fm n Hm Ep) as (fn & Hn & _ & Hin).
        apply (end_intact γ n _ _ w fn R ST Hn1 eq_refl Hn).
        exists (USpawn Σ (next γ0)); split; [left; reflexivity | exact Hin].
      - destruct IH as (f1 & A & w & fx & pre & H1' & _ & Hx & _ & Ep & _ & _).
        rewrite H1 in H1'; injection H1' as <-.
        destruct (wf_parent _ _ _ _ W x fx q Hx ltac:(congruence)) as (fq & Hq & _ & Hin).
        destruct (wf_parent _ _ _ _ W1 x f q H1 Hp) as (fq1 & Hq1 & _ & Hin1).
        destruct (Up q (cone_parent x f q Hc H1 Hp)) as (fq1' & Aq & wq & Hq1' & Hlq & _).
        rewrite Hq1 in Hq1'; injection Hq1' as <-.
        apply (end_intact γ q fq1 Aq wq fq R ST Hq1 Hlq Hq).
        exists (USpawn Σ x); split; [rewrite Hlq in Hin1; exact Hin1 | exact Hin].
      - destruct IH as (f1 & A & w & fx & pre & H1' & Hl1 & Hx & _ & _ & _ & Hl).
        rewrite H1 in H1'; injection H1' as <-.
        destruct (up_disposed x f A w Hc H1 Hl1) as [_ Ht1].
        destruct (target_some γ1 x w Ht1) as (f' & H1' & _ & Hr1); rewrite H1 in H1'; injection H1' as <-.
        pose proof (cone_prov x f k b Hc H1 Hk Hb) as Hco.
        destruct (Up _ Hco) as (fo1 & Ao & wo & Ho1 & Hlo & _).
        assert (Hv : visible Σ γ1 k = Some (pid b)) by (unfold visible; rewrite Hb, Ho1, Hlo; reflexivity).
        pose proof (resolve_in γ1 _ w k (pid b) Hr1 Hk Hv) as Hkw.
        destruct (wf_view _ _ _ _ W x fx k (pid b) Hx ltac:(rewrite Hl; exact Hkw)) as (b' & Hb' & Ep & _).
        pose proof (r_po _ R k b b' Hb Hb' Ep) as Eo.
        destruct (wf_bind _ _ _ _ W k b' Hb') as (fo & Ho & _ & _ & Hin).
        destruct (wf_bind _ _ _ _ W1 k b Hb) as (fo1' & Ho1' & _ & _ & Hin1).
        rewrite Ho1 in Ho1'; injection Ho1' as <-.
        rewrite Eo in Ho; apply (end_intact γ (owner b) fo1 Ao wo fo R ST Ho1 Hlo Ho).
        exists (UProv Σ k (pid b)); split; [rewrite Hlo in Hin1; exact Hin1 | rewrite <- Ep; exact Hin].
    Qed.

    (** Survival, the other half: at a quiet end the child is there only if
        nothing hit the cone or the child. *)
    Theorem hit_loses (γ : State) ls :
      run_labels K_eq_dec Σ prog γ1 ls = Some γ -> quiet K_eq_dec Σ prog γ ->
      (exists fm, fibers γ (next γ0) = Some fm) -> forall ℓ, In ℓ ls -> ~ Hit ℓ.
    Proof.
      intros H Q Hm ℓ Hin Hh.
      apply in_split in Hin as (l1 & l2 & ->).
      destruct (run_app γ1 γ l1 (ℓ :: l2) H) as (γa & Ha & Hb); cbn in Hb.
      destruct (step γa ℓ) as [γb|] eqn:Hs; [|discriminate].
      pose proof (rinv_run γ1 γa l1 rinv_1 Ha) as Ra.
      pose proof (rinv_step γa γb ℓ Ra Hs) as R2.
      pose proof (rinv_run γb γ l2 R2 Hb) as R.
      pose proof (r_s _ R) as T.
      pose proof (quiet_settled K_eq_dec Σ prog HwfA γ
                    (tw_wf K_eq_dec Σ prog γ T) (tw_inv2 K_eq_dec Σ prog γ T) Q) as ST.
      pose proof (all_intact γ R ST Hm) as AI.
      destruct (hit_broken γa γb ℓ Hs Hh) as [(x & f1 & A & w & Hc & H1 & Hl1 & B)|D].
      - pose proof (broken_run γb γ l2 x f1 A w R2 Hb H1 Hl1 (cone_acc x f1 A w Hc H1 Hl1) B) as B'.
        destruct (AI x Hc) as (f1' & A' & w' & f & pre & H1' & Hl1' & Hx & _ & _ & Hd & Hl).
        rewrite H1 in H1'; injection H1' as <-; rewrite Hl1 in Hl1'; injection Hl1' as <- <-.
        destruct B' as [[D|(f0 & Hx0 & D)]|(f0 & Hx0 & [(u & Hu & Hn)|Hun])]; try congruence;
          rewrite Hx in Hx0; injection Hx0 as <-; try congruence.
        + apply Hn; rewrite Hl; apply in_or_app; right; exact Hu.
        + rewrite Hl in Hun; discriminate.
      - pose proof (dead_run γb γ l2 R2 Hb D) as [D'|(f & Hx & Hd)]; destruct Hm as (fm & Hm).
        + congruence.
        + rewrite Hm in Hx; injection Hx as <-; destruct (settled_nd γ _ fm ST Hm); congruence.
    Qed.

    (** ** Theorem B, for one execution

        After a reaction delivered upstream-settled, a run ending quiet
        keeps the reaction's child exactly when no label of the run
        restarts or disposes a member of the cone, or disposes the child. *)
    Theorem react_survival (γ : State) ls :
      run_labels K_eq_dec Σ prog γ1 ls = Some γ -> quiet K_eq_dec Σ prog γ ->
      (exists fm, fibers γ (next γ0) = Some fm) <-> (forall ℓ, In ℓ ls -> ~ Hit ℓ).
    Proof.
      intros H Q; split.
      - exact (hit_loses γ ls H Q).
      - intros NH; destruct (survive_no_hit γ ls H NH) as [(fm & Hm & _) _]; eauto.
    Qed.
  End Cone.
End ReactSurv.

(** Theorem B for one execution from any state reachable from [init] by any
    labels (orchestration, reactions, lifecycle), with no service or
    program hypothesis besides well-foundedness of [Above]. *)
Corollary react_survival_reach {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
  (Σ : Service) {C : Type} (prog : C -> @Component K Σ C)
  (HwfA : well_founded (fun c' c : C => Above Σ prog c c'))
  (pre : list (@Label C)) (γ0 γ1 : State Σ) n i :
  run_labels K_eq_dec Σ prog (@init K Σ C) pre = Some γ0 ->
  forall (HR : step K_eq_dec Σ prog γ0 (OReact n i) = Some γ1),
  (forall x, Cone Σ prog γ1 n x ->
     exists f acc w, fibers Σ γ1 x = Some f /\ life Σ f = Active Σ acc w /\ target Σ prog γ1 x = Some w) ->
  forall (γ : State Σ) ls,
  run_labels K_eq_dec Σ prog γ1 ls = Some γ -> quiet K_eq_dec Σ prog γ ->
  (exists fm, fibers Σ γ (next Σ γ0) = Some fm) <-> (forall ℓ, In ℓ ls -> ~ Hit Σ prog γ0 γ1 n ℓ).
Proof.
  intros Hpre HR Up γ ls H Q.
  exact (react_survival K_eq_dec Σ prog HwfA γ0 γ1 n i
           (tinvw_reachable K_eq_dec Σ prog pre γ0 Hpre) HR Up γ ls H Q).
Qed.
