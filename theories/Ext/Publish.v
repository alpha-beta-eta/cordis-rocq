(** * Contributions published on Active (docs/extensions/PUBLISH.md, stages P1 and P2)

    A provision is visible to others only while its owner is Active
    ([Calculus.visible]), but an operation writes the service state at once,
    so a table derived from the raw state shows loads that have not
    finished and may still fail. This file defines what a fiber has
    published: the operation items it holds while Active, nothing in any
    other state. The calculus is unchanged; [pub] is read off its states.

    - [pub_step]: a step changes what fiber [m] has published only if it is
      [m]'s commit ([LStep m] at [PDone]) or makes [m] leave ([LLeave m],
      [ORestart m]). Loading steps, undo steps and every step of another
      fiber leave it alone.
    - [commit_publishes], [leave_hides]: the commit publishes all the items
      the load holds, in one step; leaving hides all of them, in one step,
      before any is undone.
    - [commit_current]: at the commit the fiber's target is its view, so
      what is published was computed from current dependencies.
    - [pub_settled]: in a settled state every fiber has published all the
      operation items it holds. Failed fibers are allowed: they hold none.
    - [pub_ops]: the operations published on the provision [p] of key [k],
      over all fibers. [pub_ops_step]: the list is the same after any step
      that is no fiber's commit or leaving.

    - [published_settled]: in a settled state the published operations,
      replayed from the initial state ([PubState]), give the state of the
      binding up to ≃. The operations held but not published are [hid];
      [items_split] and [held_state] divide the held ones between the two.
    - [loading_invisible]: steps of fiber [n] itself that do not commit
      ([OwnRun]: loading, failing, diverting, undoing, unloading) change
      nothing published on any key [n] does not own. Children [n] spawns
      are other fibers and publish on their own.

    These hold for every service; none states a service hypothesis (the
    two that read the state take the invariant [SInvW] as a premise). That the
    published operations determine a table is a matter of the service; it
    does for contribution keys ([Services/Contrib.v]), whose operations never
    fail and commute. Examples/PublishEx.v computes three schedules on them.

    Local rewind is in [Ext/PublishRewind.v], the reading on [resolve] in
    [Ext/PublishContrib.v]. Not here: [Read] still reads the raw state. *)

From Stdlib Require Import List PeanoNat Bool Lia Permutation.
From Stdlib Require Import Sorting.Sorted.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Recovery Progress StateInv.
Import ListNotations.

Section Publish.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Label := (@Label C).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation next := (next Σ).
  Local Notation oplog := (oplog Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation uops := (StateInv.uops Σ).
  Local Notation Itm := (K * nat * nat * (St Σ -> St Σ))%type.

  (** ** What a fiber has published *)
  Definition pubf (f : Fiber) : list Itm :=
    match life f with Active _ acc _ => uops acc | _ => [] end.

  Definition pub (γ : State) (m : nat) : list Itm :=
    match fibers γ m with Some f => pubf f | None => [] end.

  Definition commits (γ : State) (ℓ : Label) (m : nat) : Prop :=
    ℓ = LStep m /\
    exists f acc w, fibers γ m = Some f /\ life f = Loading Σ PDone acc w.

  Definition leaves (ℓ : Label) (m : nat) : Prop := ℓ = LLeave m \/ ℓ = ORestart m.

  Local Ltac crush H :=
    cbn [Calculus.step] in H; unfold load_step, undo_step in H; cbv zeta in H;
    repeat match type of H with context [match ?e with _ => _ end] => destruct e eqn:? end;
    try discriminate; injection H as <-.

  Lemma pub_step_fresh (γ γ' : State) ℓ m :
    fibers γ (next γ) = None -> step γ ℓ = Some γ' ->
    pub γ' m = pub γ m \/ commits γ ℓ m \/ leaves ℓ m.
  Proof.
    intros Hf H; unfold commits, leaves.
    destruct ℓ; crush H; unfold pub, pubf; cbn; unfold fupd;
      repeat match goal with |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb_spec a b); subst end;
      cbn; try congruence;
      repeat match goal with E : Calculus.fibers _ _ _ = _ |- _ => rewrite E end; cbn;
      repeat match goal with E : Calculus.life _ _ = _ |- _ => rewrite E end; cbn; auto; try congruence;
      right; left; split; auto; do 3 eexists; split; eauto.
  Qed.

  Lemma wf_fresh (γ : State) : WF K_eq_dec Σ prog γ -> fibers γ (next γ) = None.
  Proof.
    intros W; destruct (fibers γ (next γ)) as [f|] eqn:E; [|reflexivity].
    pose proof (wf_names K_eq_dec Σ prog γ W _ f E); lia.
  Qed.

  Theorem pub_step (γ γ' : State) ℓ m :
    WF K_eq_dec Σ prog γ -> step γ ℓ = Some γ' ->
    pub γ' m = pub γ m \/ commits γ ℓ m \/ leaves ℓ m.
  Proof. intros W; exact (pub_step_fresh γ γ' ℓ m (wf_fresh γ W)). Qed.

  (** ** The two switches *)
  Theorem commit_current (γ γ' : State) m f acc w :
    fibers γ m = Some f -> life f = Loading Σ PDone acc w -> step γ (LStep m) = Some γ' ->
    target Σ prog γ m = Some w.
  Proof.
    intros Hm Hl; cbn; rewrite Hm, Hl; cbn; unfold target_is.
    destruct (target Σ prog γ m) as [w'|]; [|discriminate].
    destruct (view_eq_dec _ w w') as [<-|]; [reflexivity | discriminate].
  Qed.

  Theorem commit_publishes (γ γ' : State) m f acc w :
    fibers γ m = Some f -> life f = Loading Σ PDone acc w -> step γ (LStep m) = Some γ' ->
    pub γ m = [] /\ pub γ' m = uops acc.
  Proof.
    intros Hm Hl; cbn; rewrite Hm, Hl; cbn.
    destruct (target_is _ _ _ _ _ _); [|discriminate]; intros [= <-].
    unfold pub, pubf; rewrite Hm, Hl; cbn; unfold fupd; rewrite Nat.eqb_refl; split; reflexivity.
  Qed.

  Theorem leave_hides (γ γ' : State) ℓ m :
    leaves ℓ m -> step γ ℓ = Some γ' -> pub γ' m = [].
  Proof.
    intros [-> | ->] H; crush H; unfold pub, pubf; cbn; unfold fupd; rewrite Nat.eqb_refl; reflexivity.
  Qed.

  (** ** Settled states: everything held is published *)
  Theorem pub_settled (γ : State) m f :
    settled Σ prog γ -> fibers γ m = Some f -> pub γ m = uacc Σ f.
  Proof.
    intros H Hm; specialize (H m f Hm); unfold pub, pubf, uacc; rewrite Hm.
    unfold settled_fiber in H; destruct (life f); cbn; auto; contradiction.
  Qed.

  (** ** The operations published on one provision *)
  Definition itm_op (γ : State) (k : K) (p : nat) (x : Itm) : list (Op Σ) :=
    let '(k', p', t, _) := x in
    if keqb K_eq_dec k' k && Nat.eqb p' p
    then match oplog γ t with Some a => [a] | None => [] end
    else [].

  Definition pub_ops (γ : State) (k : K) (p : nat) : list (Op Σ) :=
    flat_map (fun m => flat_map (itm_op γ k p) (pub γ m)) (names Σ γ).

  Lemma step_oplog (γ γ' : State) ℓ t : step γ ℓ = Some γ' -> t < next γ -> oplog γ' t = oplog γ t.
  Proof.
    intros H Ht; destruct ℓ; crush H; cbn; try reflexivity;
      destruct (Nat.eqb_spec t (next γ)); try lia; reflexivity.
  Qed.

  Lemma step_next (γ γ' : State) ℓ : step γ ℓ = Some γ' -> next γ' = next γ \/ next γ' = S (next γ).
  Proof. intros H; destruct ℓ; crush H; cbn; auto. Qed.

  Lemma pub_token (γ : State) m k p t g : Prov Σ prog γ -> In (k, p, t, g) (pub γ m) -> t < next γ.
  Proof.
    intros PV; unfold pub, pubf; destruct (fibers γ m) as [f|] eqn:Hm; [|contradiction].
    destruct (life f) as [|P acc w|acc w|] eqn:Hl; try contradiction; intros Hin; apply in_uops in Hin.
    refine (proj1 (proj2 (proj2 (pv_fib Σ prog γ PV m f Hm) k p t g _))).
    rewrite Hl; exact Hin.
  Qed.

  Theorem pub_ops_step (γ γ' : State) ℓ k p :
    WF K_eq_dec Σ prog γ -> Prov Σ prog γ -> step γ ℓ = Some γ' ->
    (forall m, ~ commits γ ℓ m /\ ~ leaves ℓ m) ->
    pub_ops γ' k p = pub_ops γ k p.
  Proof.
    intros W PV H Hn.
    assert (E : forall m, pub γ' m = pub γ m).
    { intros m; destruct (Hn m) as [N1 N2].
      destruct (pub_step γ γ' ℓ m W H) as [E|[E|E]]; [exact E | contradiction | contradiction]. }
    assert (F : forall m, flat_map (itm_op γ' k p) (pub γ' m) = flat_map (itm_op γ k p) (pub γ m)).
    { intros m; rewrite E, !flat_map_concat_map; f_equal; apply map_ext_in.
      intros [[[k' p'] t] g] Hin; cbn.
      rewrite (step_oplog γ γ' ℓ t H (pub_token γ m k' p' t g PV Hin)); reflexivity. }
    unfold pub_ops, names.
    rewrite (flat_map_ext _ _ F).
    destruct (step_next γ γ' ℓ H) as [-> | ->]; [reflexivity|].
    rewrite seq_S, flat_map_app; cbn.
    unfold pub at 2; rewrite (wf_fresh γ W); cbn; apply app_nil_r.
  Qed.

  (** ** The state the published operations alone produce

      [items γ k p sel] lists the operations of the items [sel m], over all
      fibers, performed on provision [p] of [k], each with its token.
      [sel] is one of [pub γ] (published), [hid γ] (held but not
      published) and [hold γ] (held). *)
  Definition itm_opt (γ : State) (k : K) (p : nat) (x : Itm) : list (Op Σ * nat) :=
    map (fun a => (a, itok Σ x)) (itm_op γ k p x).

  Definition items (γ : State) (k : K) (p : nat) (sel : nat -> list Itm) : list (Op Σ * nat) :=
    flat_map (fun m => flat_map (itm_opt γ k p) (sel m)) (names Σ γ).

  Definition hold (γ : State) (m : nat) : list Itm :=
    match fibers γ m with Some f => uacc Σ f | None => [] end.

  Definition hid (γ : State) (m : nat) : list Itm :=
    match fibers γ m with Some f => if is_active Σ (life f) then [] else uacc Σ f | None => [] end.

  Lemma pub_items (γ : State) k p : map fst (items γ k p (pub γ)) = pub_ops γ k p.
  Proof.
    unfold items, pub_ops; induction (names Σ γ) as [|m l IH]; cbn; [reflexivity|].
    rewrite map_app, IH; f_equal.
    induction (pub γ m) as [|x xs IHx]; cbn; [reflexivity|].
    rewrite map_app, IHx; f_equal.
    unfold itm_opt; rewrite map_map; apply map_id.
  Qed.

  Lemma in_items (γ : State) k p sel a t :
    In (a, t) (items γ k p sel) <->
    exists m g, m < next γ /\ In (k, p, t, g) (sel m) /\ oplog γ t = Some a.
  Proof.
    unfold items; rewrite in_flat_map; split.
    - intros (m & Hm & H); apply in_seq in Hm.
      apply in_flat_map in H as ([[[k' p'] t'] g] & Hin & H).
      unfold itm_opt, itok in H; cbn in H; unfold keqb in H.
      destruct (K_eq_dec k' k) as [->|]; [|destruct H]; cbn in H.
      destruct (Nat.eqb_spec p' p) as [->|]; [|destruct H].
      destruct (oplog γ t') as [a'|] eqn:Ho; [|destruct H].
      destruct H as [[= <- <-]|[]]; exists m, g; split; [lia | auto].
    - intros (m & g & Hm & Hin & Ho); exists m; split; [apply in_seq; lia|].
      apply in_flat_map; exists (k, p, t, g); split; [exact Hin|].
      unfold itm_opt, itok; cbn; unfold keqb; destruct (K_eq_dec k k); [|contradiction].
      rewrite Nat.eqb_refl, Ho; left; reflexivity.
  Qed.

  Lemma hold_split (γ : State) m : hold γ m = pub γ m ++ hid γ m.
  Proof.
    unfold hold, pub, pubf, hid, uacc; destruct (fibers γ m) as [f|]; [|reflexivity].
    destruct (life f); cbn; auto using app_nil_r.
  Qed.

  Lemma items_split (γ : State) k p :
    Permutation (items γ k p (hold γ)) (items γ k p (pub γ) ++ items γ k p (hid γ)).
  Proof.
    unfold items; induction (names Σ γ) as [|m l IH]; cbn; [constructor|].
    rewrite hold_split, flat_map_app, IH, <- !app_assoc.
    apply Permutation_app_head; rewrite !app_assoc; apply Permutation_app_tail, Permutation_app_comm.
  Qed.

  Lemma nodup_flat_map {A B : Type} (f : A -> list B) l :
    NoDup l -> (forall x, In x l -> NoDup (f x)) ->
    (forall x y b, In x l -> In y l -> In b (f x) -> In b (f y) -> x = y) ->
    NoDup (flat_map f l).
  Proof.
    induction l as [|x l IH]; intros Hl H1 H2; cbn; [constructor|].
    apply NoDup_cons_iff in Hl as [Hx Hl].
    apply NoDup_app.
    - apply H1; left; reflexivity.
    - apply IH; [exact Hl | intros; apply H1; right; assumption|].
      intros y z b Hy Hz; apply H2; right; assumption.
    - intros b Hb Hc; apply in_flat_map in Hc as (y & Hy & Hby).
      apply Hx; rewrite (H2 x y b); auto; [left; reflexivity | right; exact Hy].
  Qed.

  Lemma items_nodup (γ : State) k p sel :
    SInvW K_eq_dec Σ prog γ -> (forall m, sel m = [] \/ sel m = hold γ m) -> NoDup (items γ k p sel).
  Proof.
    intros SI Hs; apply nodup_flat_map.
    - apply seq_NoDup.
    - intros m _; destruct (Hs m) as [-> | ->]; [constructor|].
      unfold hold; destruct (fibers γ m) as [f|] eqn:Hm; [|constructor].
      pose proof (proj1 (sw_gf _ _ _ _ SI m f Hm)) as So.
      apply nodup_flat_map.
      + clear - So; induction (uacc Σ f) as [|x l IH]; [constructor|].
        pose proof (sorted_head_max Σ x l) as Hh; constructor.
        * intros Hin; specialize (Hh x So Hin); lia.
        * apply IH; cbn in So; apply StronglySorted_inv in So as [So _]; exact So.
      + intros x _; unfold itm_opt, itm_op; destruct x as [[[k' p'] t'] g].
        destruct (keqb K_eq_dec k' k && Nat.eqb p' p); [|constructor].
        destruct (oplog γ t'); cbn; repeat constructor; auto.
      + intros x y b Hx Hy Bx By; apply (sorted_gt_unique Σ (uacc Σ f) x y So Hx Hy).
        unfold itm_opt in Bx, By; apply in_map_iff in Bx as (a1 & <- & _), By as (a2 & E & _).
        injection E as _ E; auto.
    - intros m1 m2 [a t] _ _ H1 H2.
      apply in_flat_map in H1 as ([[[k1 p1] t1] g1] & I1 & H1), H2 as ([[[k2 p2] t2] g2] & I2 & H2).
      unfold itm_opt in H1, H2; apply in_map_iff in H1 as (a1 & E1 & _), H2 as (a2 & E2 & _).
      cbn in E1, E2; injection E1 as _ E1; injection E2 as _ E2; subst t1 t2.
      destruct (Hs m1) as [E|E]; rewrite E in I1; [destruct I1|].
      destruct (Hs m2) as [E'|E']; rewrite E' in I2; [destruct I2|].
      unfold hold in I1, I2.
      destruct (fibers γ m1) as [f1|] eqn:M1; [|destruct I1].
      destruct (fibers γ m2) as [f2|] eqn:M2; [|destruct I2].
      exact (proj1 (item_unique_w K_eq_dec Σ prog γ m1 f1 m2 f2 k1 p1 g1 k2 p2 g2 t SI M1 M2 I1 I2)).
  Qed.

  Lemma pub_sel (γ : State) m : pub γ m = [] \/ pub γ m = hold γ m.
  Proof.
    unfold pub, pubf, hold, uacc; destruct (fibers γ m) as [f|]; auto; destruct (life f); cbn; auto.
  Qed.

  (** [PubState γ k b s]: [s] is the initial state of [b] with the
      published operations on it replayed in token order. *)
  Definition PubState (γ : State) (k : K) (b : Binding Σ) (s : St Σ) : Prop :=
    exists s0 L, inilog Σ γ (pid Σ b) = Some s0 /\ StronglySorted lt (map snd L) /\
      Permutation L (items γ k (pid Σ b) (pub γ)) /\ Replay L s0 s.

  (** The invariant [INV], read as a statement on the held items. *)
  Lemma held_state (γ : State) k b :
    SInvW K_eq_dec Σ prog γ -> binds Σ γ k = Some b ->
    exists s0 L s, inilog Σ γ (pid Σ b) = Some s0 /\ StronglySorted lt (map snd L) /\
      Permutation L (items γ k (pid Σ b) (hold γ)) /\ Replay L s0 s /\ st_eq (bst Σ b) s.
  Proof.
    intros SI Hb; destruct (sw_inv _ _ _ _ SI k b Hb) as (s0 & L & s & Hi & [So HL] & R & E).
    exists s0, L, s; do 2 (split; [assumption|]); split; [|auto].
    apply NoDup_Permutation.
    - exact (NoDup_map_inv _ _ (ss_lt_nodup _ So)).
    - apply items_nodup; auto.
    - intros [a t]; rewrite HL, in_items; unfold Item, hold; split.
      + intros [(m & fm & g & Hm & Hin) Ho]; exists m, g; rewrite Hm; split; [|auto].
        exact (wf_names K_eq_dec Σ prog γ (sinvw_wf K_eq_dec Σ prog γ SI) m fm Hm).
      + intros (m & g & _ & Hin & Ho); split; [|exact Ho].
        destruct (fibers γ m) as [fm|] eqn:Hm; [|destruct Hin]; exists m, fm, g; auto.
  Qed.

  (** In a settled state the published operations account for the whole
      state of every binding, for any service. *)
  Theorem published_settled (γ : State) k b :
    SInvW K_eq_dec Σ prog γ -> settled Σ prog γ -> binds Σ γ k = Some b ->
    exists s, PubState γ k b s /\ st_eq (bst Σ b) s.
  Proof.
    intros SI St Hb; destruct (held_state γ k b SI Hb) as (s0 & L & s & Hi & So & HP & R & E).
    exists s; split; [|exact E]; exists s0, L; do 2 (split; [assumption|]); split; [|exact R].
    assert (Eh : forall m, hold γ m = pub γ m).
    { intros m; unfold hold; destruct (fibers γ m) as [f|] eqn:Hm.
      - symmetry; exact (pub_settled γ m f St Hm).
      - unfold pub; rewrite Hm; reflexivity. }
    rewrite HP; unfold items; rewrite (flat_map_ext _ _ (fun m => f_equal (flat_map (itm_opt γ k (pid Σ b))) (Eh m))).
    reflexivity.
  Qed.

  (** ** A fiber's own steps short of a commit are invisible *)
  Lemma own_bind (γ γ' : State) n ℓ k :
    WF K_eq_dec Σ prog γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' ->
    (forall b, binds Σ γ k = Some b -> owner Σ b <> n ->
       exists b', binds Σ γ' k = Some b' /\ pid Σ b' = pid Σ b /\ owner Σ b' = owner Σ b) /\
    (forall b', binds Σ γ' k = Some b' -> owner Σ b' <> n ->
       exists b, binds Σ γ k = Some b /\ pid Σ b' = pid Σ b /\ owner Σ b' = owner Σ b).
  Proof.
    intros W Hin H; cbn in Hin.
    assert (Own : forall f u acc w z k1 p1 b, fibers γ n = Some f -> life f = Unloading Σ (u :: acc) w z ->
              u = UProv Σ k1 p1 -> binds Σ γ k1 = Some b -> owner Σ b = n).
    { intros f u acc w z k1 p1 b Hn Hl -> Hb.
      destruct (wf_uprov K_eq_dec Σ prog γ W n f k1 p1 Hn) as (b1 & H1 & _ & H2); [rewrite Hl; left; reflexivity|].
      rewrite Hb in H1; injection H1 as <-; exact H2. }
    repeat (destruct Hin as [<-|Hin]); [| | | | | | | | destruct Hin]; crush H; cbn;
      unfold bupd, keqb; try (split; eauto; fail);
      repeat match goal with |- context [K_eq_dec ?a ?b] => destruct (K_eq_dec a b); subst end;
      try (split; eauto; fail).
    all: split; intros b1 E Ho; cbn in E; try congruence.
    all: try (injection E as <-; cbn in *; eauto; congruence).
    all: try (exfalso; apply Ho; eapply Own; eauto; fail).
    all: match goal with E1 : Calculus.binds _ _ _ = Some ?b, E2 : Calculus.binds _ _ _ = Some ?c |- _ =>
           rewrite E1 in E2; injection E2 as <- end; eauto.
  Qed.

  Lemma step_inilog (γ γ' : State) ℓ p : step γ ℓ = Some γ' -> p < next γ -> inilog Σ γ' p = inilog Σ γ p.
  Proof.
    intros H Hp; destruct ℓ; crush H; cbn; try reflexivity;
      destruct (Nat.eqb_spec p (next γ)); try lia; reflexivity.
  Qed.

  (** Provision [p] of key [k] has the same published operations and the
      same initial state in both states. *)
  Definition SamePub (γ γ' : State) (k : K) (p : nat) : Prop :=
    items γ' k p (pub γ') = items γ k p (pub γ) /\ inilog Σ γ' p = inilog Σ γ p.

  Lemma samepub_state (γ γ' : State) k b b' s : pid Σ b' = pid Σ b -> SamePub γ γ' k (pid Σ b) ->
    PubState γ' k b' s <-> PubState γ k b s.
  Proof. intros Ep [E1 E2]; unfold PubState; rewrite Ep, E1, E2; reflexivity. Qed.

  Lemma samepub_step (γ γ' : State) ℓ k p :
    WF K_eq_dec Σ prog γ -> Prov Σ prog γ -> step γ ℓ = Some γ' ->
    (forall m, pub γ' m = pub γ m) -> p < next γ -> SamePub γ γ' k p.
  Proof.
    intros W PV H E Hp; split; [|exact (step_inilog γ γ' ℓ _ H Hp)].
    assert (F : forall m, flat_map (itm_opt γ' k p) (pub γ' m) = flat_map (itm_opt γ k p) (pub γ m)).
    { intros m; rewrite E, !flat_map_concat_map; f_equal; apply map_ext_in.
      intros [[[k' p'] t] g] Hin; unfold itm_opt; cbn.
      rewrite (step_oplog γ γ' ℓ t H (pub_token γ m k' p' t g PV Hin)); reflexivity. }
    unfold items, names; rewrite (flat_map_ext _ _ F).
    destruct (step_next γ γ' ℓ H) as [-> | ->]; [reflexivity|].
    rewrite seq_S, flat_map_app; cbn.
    unfold pub at 2; rewrite (wf_fresh γ W); cbn; apply app_nil_r.
  Qed.

  (** Steps of fiber [n] itself, none of them its commit: from [LBegin]
      to a failure and the last undo, or any part of that. The children it
      spawns are fibers of their own, whose steps are not in the run. *)
  Inductive OwnRun (n : nat) : State -> State -> Prop :=
  | or_nil γ : OwnRun n γ γ
  | or_cons γ ℓ γ1 γ2 : In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ1 -> ~ commits γ ℓ n ->
      OwnRun n γ1 γ2 -> OwnRun n γ γ2.

  Lemma own_pub (γ γ' : State) n ℓ :
    WF K_eq_dec Σ prog γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> ~ commits γ ℓ n ->
    (forall f, fibers γ n = Some f -> is_active Σ (life f) = false) ->
    (forall m, pub γ' m = pub γ m) /\ (forall f, fibers γ' n = Some f -> is_active Σ (life f) = false).
  Proof.
    intros W Hin H NC NA; split.
    - intros m; destruct (pub_step γ γ' ℓ m W H) as [E|[[-> Hc]|[->| ->]]]; [exact E| | |].
      + cbn in Hin; repeat (destruct Hin as [Hin|Hin]; [try discriminate Hin|]); [|destruct Hin].
        injection Hin as ->; exfalso; apply NC; split; [reflexivity | exact Hc].
      + cbn in Hin; repeat (destruct Hin as [Hin|Hin]; [try discriminate Hin|]); [|destruct Hin].
        injection Hin as ->; cbn in H; destruct (fibers γ m) as [f|] eqn:Hm; [|discriminate].
        specialize (NA f eq_refl); destruct (life f); discriminate.
      + cbn in Hin; repeat (destruct Hin as [Hin|Hin]; [discriminate Hin|]); destruct Hin.
    - cbn in Hin; unfold commits in NC.
      repeat (destruct Hin as [<-|Hin]); [| | | | | | | | destruct Hin]; crush H; intros f1; cbn; unfold fupd;
        rewrite ?Nat.eqb_refl; try (intros [= <-]; cbn; reflexivity); try discriminate;
        repeat match goal with |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb_spec a b); subst end;
        try (intros [= <-]; cbn; reflexivity); try (intros E; apply NA; congruence).
      all: try (exfalso; apply NC; split; [reflexivity|]; do 3 eexists; split; eauto; fail).
      all: intros [= <-]; cbn; try apply NA; auto; try congruence.
  Qed.

  Theorem loading_invisible (γ γ' : State) n :
    WF K_eq_dec Σ prog γ -> Prov Σ prog γ ->
    (forall f, fibers γ n = Some f -> is_active Σ (life f) = false) -> OwnRun n γ γ' ->
    (forall m, pub γ' m = pub γ m) /\
    (forall k b, binds Σ γ k = Some b -> owner Σ b <> n ->
       exists b', binds Σ γ' k = Some b' /\ pid Σ b' = pid Σ b /\ owner Σ b' = owner Σ b /\
         SamePub γ γ' k (pid Σ b)) /\
    (forall k b', binds Σ γ' k = Some b' -> owner Σ b' <> n -> exists b, binds Σ γ k = Some b /\ owner Σ b <> n).
  Proof.
    intros W PV NA R; induction R as [γ|γ ℓ γ1 γ2 Hin H NC R IH].
    - split; [reflexivity|]; split; [|eauto].
      intros k b Hb _; exists b; repeat split; auto.
    - destruct (own_pub γ γ1 n ℓ W Hin H NC NA) as [E NA1].
      destruct (IH (preservation K_eq_dec Σ prog γ γ1 ℓ W H) (prov_step K_eq_dec Σ prog γ γ1 ℓ W PV H) NA1)
        as (E2 & B2 & C2).
      split; [intros m; rewrite E2; apply E|]; split.
      + intros k b Hb Ho; destruct (proj1 (own_bind γ γ1 n ℓ k W Hin H) b Hb Ho) as (b1 & H1 & P1 & O1).
        destruct (B2 k b1 H1 ltac:(congruence)) as (b2 & H2 & P2 & O2 & S2).
        exists b2; split; [exact H2|]; do 2 (split; [congruence|]).
        destruct (samepub_step γ γ1 ℓ k (pid Σ b) W PV H E (wf_pids K_eq_dec Σ prog γ W k b Hb)) as [S3 S4].
        rewrite P1 in S2; destruct S2 as [S5 S6]; split; congruence.
      + intros k b2 H2 Ho; destruct (C2 k b2 H2 Ho) as (b1 & H1 & O1).
        destruct (proj2 (own_bind γ γ1 n ℓ k W Hin H) b1 H1 O1) as (b & Hb & _ & O2).
        exists b; split; [exact Hb | congruence].
  Qed.
End Publish.
