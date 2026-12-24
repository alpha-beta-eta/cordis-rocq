(** * Recovery exactness for a group of fibers

    [Recovery.v] fixes one fiber [n] and shows that, once [n] holds no
    pending operation, the real store agrees with a shadow store that
    skipped [n]'s operations and undos. Here a decidable group [inN] of
    fibers takes the place of [n]: once no fiber of the group holds a
    pending operation (for instance, the whole group has unloaded), the
    real store agrees with a shadow store that skipped every operation and
    undo of every fiber in the group. Unloading a group of plugins, one
    fiber at a time and interleaved with anything else, withdraws their
    contribution and nothing else.

    The invariant: for every key, the pending inverses of the group's
    fibers on that binding, in some interleaving that keeps each fiber's
    own order (last in, first out), take the real state to the shadow
    state. Interleavings are lists tagged with the fiber; a fiber's own
    order is the list filtered by its tag ([Tagged]). A fiber of the group
    adds its new inverse at the front; an undo of a fiber of the group
    removes that fiber's first inverse, which is moved to the front past
    inverses of other fibers. Moving past them is where independence is
    used, exactly as in [Recovery.v] (inverses of distinct fibers at one
    key commute, [pend_commute]). The hypotheses are those of
    [Recovery.v], with nothing added.

    As in [Recovery.v], the step lemma is stated with what it needs at the
    current state ([ShiftAtN], [CommAtN], [RN_step_at]); [Hind] gives both
    ([shift_atN_hind], [comm_atN_hind]), and [RecoveryAfterGroup.v] gets
    them from the confluence tier's invariant instead. [recoveryN_key] and
    [recoveryN_from_init_key] give the conclusion key by key, with nothing
    asked of the end state: at a key where no fiber of the group holds a
    pending inverse, the two stores agree (the counterpart of
    [Recovery.recovery_key]).

    The per-step argument is proved once, for the group together with a
    decidable key set [kn] ([RNL], [RNL_step_at]): the group's fibers
    operate only at keys of [kn] ([GOp]), operations are asked to be well
    behaved and independent only there, and outside [kn] the two stores
    are equal ([OutEq]). [RN_step_at] is the case where [kn] holds every
    key; [RecoveryLoc.RL_step_at] is the case of a single fiber. *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Summary.
Import ListNotations.

Section Group.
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
  Local Notation acc_of := (acc_of Σ).
  Local Notation pid := (pid Σ).
  Local Notation bst := (bst Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation Prov := (Prov Σ prog).
  Local Notation pacc := (pacc Σ).
  Local Notation pend_list := (pend_list K_eq_dec Σ).
  Local Notation apply_all := (apply_all Σ).
  Local Notation Store := (@Store K Σ).
  Local Notation supd := (supd K_eq_dec Σ).
  Local Notation Event := (@Event K Σ).

  (** ** Interleavings *)
  Definition tag (m : nat) (G : list (nat * (S -> S))) : list (S -> S) :=
    map snd (filter (fun e => Nat.eqb (fst e) m) G).

  Definition Tagged (B : nat -> list (S -> S)) (G : list (nat * (S -> S))) : Prop :=
    forall m, tag m G = B m.

  Lemma tagged_ext B B' G : (forall m, B m = B' m) -> Tagged B G -> Tagged B' G.
  Proof. intros E H m; rewrite <- E; exact (H m). Qed.

  Lemma tagged_in B G m g : Tagged B G -> In (m, g) G -> In g (B m).
  Proof.
    intros H Hin; rewrite <- (H m); unfold tag.
    apply in_map_iff; exists (m, g); split; [reflexivity|].
    apply filter_In; split; [exact Hin | apply Nat.eqb_refl].
  Qed.

  Lemma tagged_nil B G : (forall m, B m = []) -> Tagged B G -> G = [].
  Proof.
    intros E H; destruct G as [|[m g] G]; [reflexivity|].
    pose proof (tagged_in B _ m g H (or_introl eq_refl)) as Hin; rewrite E in Hin; destruct Hin.
  Qed.

  Lemma tagged_cons B G x g :
    Tagged B G -> Tagged (fun m => if Nat.eqb m x then g :: B m else B m) ((x, g) :: G).
  Proof.
    intros H m; unfold tag; cbn [filter fst].
    rewrite (Nat.eqb_sym x m).
    destruct (Nat.eqb m x); cbn [map snd]; f_equal; exact (H m).
  Qed.

  Lemma tagged_split B G x h B' :
    Tagged B G -> B x = h :: B' ->
    exists pre post, G = pre ++ (x, h) :: post /\ (forall e, In e pre -> fst e <> x) /\
      Tagged (fun m => if Nat.eqb m x then B' else B m) (pre ++ post).
  Proof.
    revert B; induction G as [|[y g] G IH]; intros B H E.
    - specialize (H x); unfold tag in H; cbn in H; rewrite E in H; discriminate.
    - destruct (Nat.eqb_spec y x) as [->|Hyx].
      + pose proof (H x) as Hx; unfold tag in Hx; cbn [filter fst] in Hx.
        rewrite Nat.eqb_refl in Hx; cbn [map snd] in Hx; rewrite E in Hx.
        injection Hx as -> Ht.
        exists [], G; split; [reflexivity|]; split; [intros _ []|].
        intros m; cbn [app].
        destruct (Nat.eqb_spec m x) as [->|Hmx]; [exact Ht|].
        rewrite <- (H m); unfold tag; cbn [filter fst].
        destruct (Nat.eqb_spec x m); [congruence | reflexivity].
      + set (B1 := fun m => if Nat.eqb m y then tl (B m) else B m).
        assert (H1 : Tagged B1 G).
        { intros m; unfold B1; rewrite <- (H m); unfold tag; cbn [filter fst].
          destruct (Nat.eqb_spec m y) as [->|Hmy]; [rewrite Nat.eqb_refl; reflexivity|].
          destruct (Nat.eqb_spec y m); [congruence | reflexivity]. }
        assert (E1 : B1 x = h :: B').
        { unfold B1; destruct (Nat.eqb_spec x y); [congruence | exact E]. }
        destruct (IH B1 H1 E1) as (pre & post & EG & Hpre & Ht).
        exists ((y, g) :: pre), post; split; [rewrite EG; reflexivity|]; split.
        * intros e [<-|Hin]; [exact Hyx | exact (Hpre e Hin)].
        * intros m; specialize (Ht m); unfold tag in Ht |- *; cbn [app filter fst].
          destruct (Nat.eqb_spec y m) as [<-|Hym].
          -- cbn [map snd]; rewrite Ht; unfold B1.
             destruct (Nat.eqb_spec y x); [congruence|]; rewrite Nat.eqb_refl.
             pose proof (H y) as Hy; unfold tag in Hy; cbn [filter fst] in Hy.
             rewrite Nat.eqb_refl in Hy; cbn [map snd] in Hy; rewrite <- Hy; reflexivity.
          -- rewrite Ht; unfold B1.
             destruct (Nat.eqb_spec m x); [reflexivity|].
             destruct (Nat.eqb_spec m y); [congruence | reflexivity].
  Qed.

  Lemma apply_all_app (l1 l2 : list (S -> S)) s :
    apply_all (l1 ++ l2) s = apply_all l2 (apply_all l1 s).
  Proof. revert s; induction l1 as [|g l1 IH]; intros s; cbn; [reflexivity | apply IH]. Qed.
  (** ** The shadow store and the invariant *)
  Local Notation owner := (owner Σ).

  (** Well behaved, asked only of operations some component body may
      perform (as in [Recovery.v]). *)
  Hypothesis Hwb : forall a t, OpUsed Σ prog a -> WellBehaved (Σ := Σ) a t.
  Hypothesis Hind : forall k a b ta tb, CoPair Σ prog k a b -> ta <> tb ->
    RevertIndep (Σ := Σ) a ta b tb.

  (** The group. *)
  Variable inN : nat -> bool.

  (** The shadow skips the group's operations and undos. *)
  Definition shadowN (e : Event) (σ : Store) : Store :=
    match e with
    | EvNone _ => σ
    | EvOp _ m k a t =>
        if inN m then σ
        else supd σ k (match σ k with
                       | Some s => match run a t s with
                                   | Some (s', _, _) => Some s'
                                   | None => Some s
                                   end
                       | None => None
                       end)
    | EvInv _ m k g => if inN m then σ else supd σ k (option_map g (σ k))
    | EvCreate _ k s => supd σ k (Some s)
    | EvRemove _ k => supd σ k None
    end.

  (** A group fiber's pending inverses on the binding [(k, p)]. *)
  Definition blk (γ : State) (k : K) (p : nat) (m : nat) : list (S -> S) :=
    if inN m then pend_list k p (pacc γ m) else [].

  Definition RN (γ : State) (σ : Store) : Prop :=
    forall k, match binds γ k, σ k with
              | None, None => True
              | Some b, Some s =>
                  exists G, Tagged (blk γ k (pid b)) G /\ apply_all (map snd G) (bst b) ≃ s
              | _, _ => False
              end.

  Lemma tagged_good (γ : State) k p G m g :
    Tagged (blk γ k p) G -> In (m, g) G -> inN m = true /\ In g (pend_list k p (pacc γ m)).
  Proof.
    intros HT Hin; pose proof (tagged_in _ G m g HT Hin) as H; unfold blk in H.
    destruct (inN m); [split; [reflexivity | exact H] | destruct H].
  Qed.

  Lemma RN_transfer (γ γ' : State) σ :
    (forall k, binds γ' k = binds γ k) ->
    (forall k b m, binds γ k = Some b ->
       pend_list k (pid b) (pacc γ' m) = pend_list k (pid b) (pacc γ m)) ->
    RN γ σ -> RN γ' σ.
  Proof.
    intros Hb Hp HR k; specialize (HR k); rewrite Hb.
    destruct (binds γ k) as [b|] eqn:Ek; [|exact HR].
    destruct (σ k); [|exact HR].
    destruct HR as (G & HT & HA); exists G; split; [|exact HA].
    eapply tagged_ext; [|exact HT]; intros m; unfold blk; rewrite (Hp k b m Ek); reflexivity.
  Qed.

  Lemma RN_transfer_all (γ γ' : State) σ :
    (forall k, binds γ' k = binds γ k) ->
    (forall m k p, pend_list k p (pacc γ' m) = pend_list k p (pacc γ m)) ->
    RN γ σ -> RN γ' σ.
  Proof. intros Hb Hp; apply RN_transfer; [exact Hb | intros k b m _; apply Hp]. Qed.

  Lemma RN_store_ext (γ : State) σ σ' : (forall k, σ' k = σ k) -> RN γ σ -> RN γ σ'.
  Proof. intros E HR k; rewrite E; exact (HR k). Qed.

  (** At a key other than [k], an operation item on [k] adds no pending
      inverse. *)
  Lemma blk_other (γ γ' : State) x k p t g acc' k' p' m :
    k' <> k -> pacc γ x = acc' ->
    (forall m, pacc γ' m = if Nat.eqb m x then UOp Σ k p t g :: acc' else pacc γ m) ->
    blk γ' k' p' m = blk γ k' p' m.
  Proof.
    intros Hne Hpx Hpc; unfold blk; rewrite Hpc.
    destruct (Nat.eqb_spec m x) as [->|_]; [|reflexivity].
    rewrite pend_list_uop_other by (left; exact (fun E => Hne (eq_sym E))).
    rewrite Hpx; reflexivity.
  Qed.

  (** ** What the invariant needs, at the states where it needs it

      As in [Recovery.v] ([Recovery.ShiftAt], [Recovery.CommAt]), the
      invariant uses independence at two places only, stated here at the
      current binding state and for every interleaving the invariant may
      carry: the group's pending inverses, applied together in that
      interleaving, move past an operation outside the group ([ShiftAtN]);
      and a fiber's undo commutes with a prefix of the interleaving that
      holds none of that fiber's inverses ([CommAtN]: for a fiber outside
      the group the prefix is the whole interleaving; for a fiber of the
      group it is what precedes the fiber's first inverse). [Hind] gives
      both at every state ([shift_atN_hind], [comm_atN_hind]);
      [RecoveryAfterGroup.v] gets them from the confluence tier's
      invariant instead. *)
  Definition ShiftAtN (γ : State) : Prop :=
    forall x f k a κ acc w b G,
      fibers γ x = Some f -> life f = Loading Σ (POp k a κ) acc w -> inN x = false ->
      op_binding K_eq_dec Σ prog γ x f k w = Some b -> Tagged (blk γ k (pid b)) G ->
      shifted (Σ := Σ) (apply_all (map snd G)) (run a (next γ) (bst b))
        (run a (next γ) (apply_all (map snd G) (bst b))).

  Definition CommAtN (γ : State) : Prop :=
    forall x f k t h acc w z b pre post,
      fibers γ x = Some f -> life f = Unloading Σ (UOp Σ k (pid b) t h :: acc) w z ->
      held Σ γ x (UOp Σ k (pid b) t h :: acc) = false -> binds γ k = Some b ->
      Tagged (blk γ k (pid b)) (pre ++ post) -> (forall e, In e pre -> fst e <> x) ->
      apply_all (map snd pre) (h (bst b)) ≃ h (apply_all (map snd pre) (bst b)).

  Lemma shift_atN_hind (γ : State) : WF γ -> Prov γ -> ShiftAtN γ.
  Proof.
    intros W PV x f k a κ acc w b G Hx Hl Hxn Hob HT.
    assert (Hsh_all : forall g, In g (map snd G) ->
              respects (Σ := Σ) g /\
              forall y, shifted (Σ := Σ) g (run a (next γ) y) (run a (next γ) (g y))).
    { intros g Hin; apply in_map_iff in Hin as [[m g0] [<- Hin]]; cbn [snd].
      destruct (tagged_good γ k (pid b) G m g0 HT Hin) as [Hm Hin'].
      assert (Hxm : x <> m) by (intros ->; congruence).
      exact (pend_shift K_eq_dec Σ prog Hwb m γ x f k a κ acc w b W PV
               (shift_ok_hind K_eq_dec Σ prog Hind m γ W PV) Hx Hl Hxm Hob g0 Hin'). }
    exact (shifted_all Σ a (next γ) (map snd G) Hsh_all (bst b)).
  Qed.

  Lemma comm_atN_hind (γ : State) : WF γ -> Prov γ -> CommAtN γ.
  Proof.
    intros W PV x f k t h acc w z b pre post Hx Hl Hh Hb HT Hpre.
    apply commute_all.
    intros g' Hin; apply in_map_iff in Hin as [[m g0] [<- Hin]]; cbn [snd].
    assert (Hxm : x <> m) by exact (fun E => Hpre (m, g0) Hin (eq_sym E)).
    assert (HinG : In (m, g0) (pre ++ post)) by (apply in_or_app; left; exact Hin).
    destruct (tagged_good γ k (pid b) _ m g0 HT HinG) as [_ Hin'].
    exact (pend_commute K_eq_dec Σ prog Hwb m γ x f k (pid b) t h acc w z W PV
             (comm_ok_hind K_eq_dec Σ prog Hind m γ W) Hx Hl Hxm Hh
             (ex_intro _ b (conj Hb eq_refl)) g0 Hin').
  Qed.

  (** ** The engine: a group and a key set

      The per-step argument is proved once, for a group [inN] together
      with a decidable key set [kn] that holds every key at which a
      fiber of the group may operate ([GOp]). Well behaved is asked only
      of operations at keys of [kn] ([HwbL]), and independence only there
      ([ShiftAtNL], [CommAtNL]). Outside [kn] the two stores are equal
      ([OutEq]): no fiber of the group operates there, so nothing withdrawn
      from the group can make them differ, and no operation there needs
      to respect ≃. [RN_step_at] below is the case where [kn] holds every
      key; [RecoveryLoc.RL_step_at] is the case of a single fiber. *)
  Section Local.
  Variable kn : K -> bool.
  Hypothesis HwbL : forall k a t c,
    kn k = true -> OpAt Σ k a (body Σ (prog c)) -> WellBehaved (Σ := Σ) a t.

  (** Every fiber of the group operates only at keys of [kn]. *)
  Definition GOp (γ : State) : Prop :=
    forall m fm k a, inN m = true -> fibers γ m = Some fm ->
      OpAt Σ k a (body Σ (prog (Calculus.comp Σ fm))) -> kn k = true.

  Definition OutEq (γ : State) (σ : Store) : Prop :=
    forall k, kn k = false -> σ k = Recovery.store Σ γ k.

  Definition RNL (γ : State) (σ : Store) : Prop := RN γ σ /\ OutEq γ σ.

  Definition ShiftAtNL (γ : State) : Prop :=
    forall x f k a κ acc w b G,
      fibers γ x = Some f -> life f = Loading Σ (POp k a κ) acc w -> inN x = false ->
      op_binding K_eq_dec Σ prog γ x f k w = Some b -> kn k = true ->
      Tagged (blk γ k (pid b)) G ->
      shifted (Σ := Σ) (apply_all (map snd G)) (run a (next γ) (bst b))
        (run a (next γ) (apply_all (map snd G) (bst b))).

  (** Only the prefixes the invariant uses: for a fiber outside the
      group the whole interleaving ([post = []]); for a fiber of the
      group what precedes its first inverse. *)
  Definition CommAtNL (γ : State) : Prop :=
    forall x f k t h acc w z b pre post,
      fibers γ x = Some f -> life f = Unloading Σ (UOp Σ k (pid b) t h :: acc) w z ->
      held Σ γ x (UOp Σ k (pid b) t h :: acc) = false -> binds γ k = Some b -> kn k = true ->
      Tagged (blk γ k (pid b)) (pre ++ post) -> (forall e, In e pre -> fst e <> x) ->
      (inN x = false -> post = []) ->
      apply_all (map snd pre) (h (bst b)) ≃ h (apply_all (map snd pre) (bst b)).

  Lemma blk_kn (γ : State) k p m g : Prov γ -> GOp γ -> In g (blk γ k p m) -> kn k = true.
  Proof.
    intros PV GO Hin; unfold blk in Hin; destruct (inN m) eqn:Hm; [|destruct Hin].
    destruct (pend_good K_eq_dec Σ prog m γ k p g PV Hin) as (fn & t & a & Hf & _ & _ & Ha & _).
    exact (GO m fn k a Hm Hf Ha).
  Qed.

  Lemma blk_out (γ : State) k p G :
    Prov γ -> GOp γ -> kn k = false -> Tagged (blk γ k p) G -> G = [].
  Proof.
    intros PV GO Hk HT; apply (tagged_nil (blk γ k p) G); [|exact HT].
    intros m; destruct (blk γ k p m) as [|g l] eqn:E; [reflexivity|].
    assert (Hin : In g (blk γ k p m)) by (rewrite E; left; reflexivity).
    rewrite (blk_kn γ k p m g PV GO Hin) in Hk; discriminate.
  Qed.

  Lemma tagged_respects_L (γ : State) k p G :
    Prov γ -> GOp γ -> Tagged (blk γ k p) G -> forall g, In g (map snd G) -> respects (Σ := Σ) g.
  Proof.
    intros PV GO HT g Hin; apply in_map_iff in Hin as [[m g0] [<- Hin]]; cbn [snd].
    destruct (tagged_good γ k p G m g0 HT Hin) as [Hm H].
    destruct (pend_good K_eq_dec Σ prog m γ k p g0 PV H)
      as (fn & t & a & Hf & _ & _ & Ha & s & s' & o & Hr).
    exact (wb_inv a t (HwbL k a t _ (GO m fn k a Hm Hf Ha) Ha) s s' g0 o Hr).
  Qed.

  Lemma undo_op_L (γ : State) x f k p t h acc w z :
    Prov γ -> fibers γ x = Some f -> life f = Unloading Σ (UOp Σ k p t h :: acc) w z ->
    exists b, OpAt Σ k b (body Σ (prog (Calculus.comp Σ f))) /\ yields (Σ := Σ) b t h.
  Proof.
    intros PV Hx Hl.
    assert (Hix : In (UOp Σ k p t h) (acc_of (life f))) by (rewrite Hl; left; reflexivity).
    destruct (proj2 (pv_fib _ _ _ PV x f Hx) k p t h Hix)
      as (_ & _ & b & s & s' & o & Hb & Hrun).
    exists b; split; [exact Hb | exists s, s', o; exact Hrun].
  Qed.

  Lemma undo_respects_L (γ : State) x f k p t h acc w z :
    Prov γ -> fibers γ x = Some f -> kn k = true ->
    life f = Unloading Σ (UOp Σ k p t h :: acc) w z -> respects (Σ := Σ) h.
  Proof.
    intros PV Hx Hk Hl.
    destruct (undo_op_L γ x f k p t h acc w z PV Hx Hl) as (b & Hb & s & s' & o & Hrun).
    exact (wb_inv b t (HwbL k b t _ Hk Hb) s s' h o Hrun).
  Qed.

  Lemma undo_kn (γ : State) x f k p t h acc w z :
    Prov γ -> GOp γ -> inN x = true -> fibers γ x = Some f ->
    life f = Unloading Σ (UOp Σ k p t h :: acc) w z -> kn k = true.
  Proof.
    intros PV GO Hxn Hx Hl.
    destruct (undo_op_L γ x f k p t h acc w z PV Hx Hl) as (b & Hb & _).
    exact (GO x f k b Hxn Hx Hb).
  Qed.

  Lemma shifted_nil r : shifted (Σ := Σ) (apply_all []) r r.
  Proof.
    destruct r as [[[x h] o]|]; cbn; [|exact I].
    split; [reflexivity | split; [intros y; reflexivity | reflexivity]].
  Qed.

  Lemma res_eq_refl r : res_eq (Σ := Σ) r r.
  Proof.
    destruct r as [[[x h] o]|]; cbn; [|exact I].
    split; [reflexivity | split; [intros y; reflexivity | reflexivity]].
  Qed.

  (** Outside [kn], the shadow holds the real state itself. *)
  Lemma out_at (γ : State) σ k b s :
    OutEq γ σ -> kn k = false -> binds γ k = Some b -> σ k = Some s -> s = bst b.
  Proof.
    intros O Hk Hb Hs; pose proof (O k Hk) as E.
    rewrite Hs in E; unfold Recovery.store in E; rewrite Hb in E; cbn in E.
    injection E as ->; reflexivity.
  Qed.

  Lemma supd_at (σ : Store) k o k' : supd σ k o k' = if keqb K_eq_dec k' k then o else σ k'.
  Proof. reflexivity. Qed.

  Lemma OutEq_transfer (γ γ' : State) σ :
    (forall k, binds γ' k = binds γ k) -> OutEq γ σ -> OutEq γ' σ.
  Proof.
    intros Hb O k Hk; rewrite (O k Hk); unfold Recovery.store; rewrite Hb; reflexivity.
  Qed.

  (** ** A Loading step *)
  Lemma RN_load_L (γ : State) x f P acc w σ :
    WF γ -> Prov γ -> GOp γ -> ShiftAtNL γ -> RN γ σ -> OutEq γ σ ->
    fibers γ x = Some f -> life f = Loading Σ P acc w ->
    RN (load_step K_eq_dec Σ prog γ x f P acc w) (shadowN (event_load K_eq_dec Σ prog γ x f P w) σ).
  Proof.
    intros W PV GO SA HR O Hx Hl.
    assert (Hpx : pacc γ x = acc) by (unfold Recovery.pacc; rewrite Hx, Hl; reflexivity).
    assert (Hkeep : forall γ1 (l : Life),
              (forall k, binds γ1 k = binds γ k) -> fibers γ1 = fibers γ ->
              (forall k p, pend_list k p (acc_of l) = pend_list k p acc) ->
              RN (set_life Σ γ1 x f l) σ).
    { intros γ1 l Hb Hf Hp; apply (RN_transfer_all γ); [exact Hb | | exact HR].
      intros m; apply (pend_list_keep K_eq_dec Σ m γ γ1 x f l Hx);
        [unfold Recovery.pacc; rewrite Hf; reflexivity|].
      intros k p; rewrite Hp, Hl; reflexivity. }
    destruct P as [| |k a κ|k s P'|c P'].
    - cbn [load_step event_load shadowN]; apply Hkeep; reflexivity.
    - cbn [load_step event_load shadowN]; apply Hkeep; reflexivity.
    - (* an operation *)
      rewrite load_step_op; cbn [event_load].
      destruct (op_binding K_eq_dec Σ prog γ x f k w) as [b|] eqn:Hob.
      2: { cbn [shadowN]; apply Hkeep; reflexivity. }
      pose proof (op_binding_spec K_eq_dec Σ prog γ x f k w b Hob) as Hb.
      pose proof (loading_op Σ prog γ x f k a κ acc w PV Hx Hl) as Ha.
      pose proof (HR k) as HRk; rewrite Hb in HRk.
      destruct (σ k) as [s0|] eqn:Hσk; [|contradiction].
      destruct HRk as (G & HT & HA).
      assert (Hres : respects (Σ := Σ) (apply_all (map snd G)))
        by exact (apply_all_respects Σ _ (tagged_respects_L γ k (pid b) G PV GO HT)).
      cbn [shadowN].
      destruct (inN x) eqn:Hxn.
      + (* a group fiber's operation: the shadow does not move *)
        destruct (run a (next γ) (bst b)) as [[[s' g] o]|] eqn:Hrun.
        2: { apply Hkeep; reflexivity. }
        match goal with |- RN ?γ' _ =>
          assert (Hbd : forall k0, binds γ' k0 = if keqb K_eq_dec k0 k
                    then Some (mkBinding Σ (pid b) (owner b) s') else binds γ k0) by reflexivity;
          assert (Hpc : forall m, pacc γ' m = if Nat.eqb m x
                    then UOp Σ k (pid b) (next γ) g :: acc else pacc γ m)
            by (intros m; rewrite pacc_set_life; reflexivity)
        end.
        intros k'; rewrite Hbd.
        destruct (keqb K_eq_dec k' k) eqn:Ek.
        * unfold keqb in Ek; destruct (K_eq_dec k' k) as [->|]; [|discriminate].
          rewrite Hσk; cbn [pid bst].
          exists ((x, g) :: G); split.
          -- eapply tagged_ext; [|exact (tagged_cons _ G x g HT)].
             intros m; unfold blk; rewrite Hpc.
             destruct (Nat.eqb_spec m x) as [->|_]; [|reflexivity].
             rewrite Hxn, pend_list_uop_same, Hpx; reflexivity.
          -- cbn [map snd fst apply_all].
             transitivity (apply_all (map snd G) (bst b)); [|exact HA].
             apply Hres; exact (wb_witness a (next γ) (HwbL k a (next γ) _ (GO x f k a Hxn Hx Ha) Ha) (bst b) s' g o Hrun).
        * unfold keqb in Ek; destruct (K_eq_dec k' k) as [|Hne]; [discriminate|].
          pose proof (HR k') as HRk'.
          destruct (binds γ k') as [b'|], (σ k'); try exact HRk'.
          destruct HRk' as (G' & HT' & HA'); exists G'; split; [|exact HA'].
          eapply tagged_ext; [|exact HT']; intros m.
          symmetry; exact (blk_other γ _ x k (pid b) (next γ) g acc k' (pid b') m Hne Hpx Hpc).
      + (* an operation outside the group *)
        assert (HshHr :
          shifted (Σ := Σ) (apply_all (map snd G)) (run a (next γ) (bst b))
            (run a (next γ) (apply_all (map snd G) (bst b))) /\
          res_eq (Σ := Σ) (run a (next γ) (apply_all (map snd G) (bst b))) (run a (next γ) s0)).
        { destruct (kn k) eqn:Hk.
          - split; [exact (SA x f k a κ acc w b G Hx Hl Hxn Hob Hk HT)|].
            exact (wb_respects a (next γ) (HwbL k a (next γ) _ Hk Ha) _ _ HA).
          - (* outside [kn]: nothing pending, and the shadow is the real state *)
            pose proof (blk_out γ k (pid b) G PV GO Hk HT) as ->.
            rewrite (out_at γ σ k b s0 O Hk Hb Hσk).
            exact (conj (shifted_nil _) (res_eq_refl _)). }
        destruct HshHr as [Hsh Hr].
        rewrite Hσk.
        assert (Hblk : forall γ1 (l : Life), fibers γ1 = fibers γ ->
                  forall k0 p0 m, blk (set_life Σ γ1 x f l) k0 p0 m = blk γ k0 p0 m).
        { intros γ1 l E k0 p0 m; unfold blk; rewrite pacc_set_life.
          destruct (Nat.eqb_spec m x) as [->|_]; [rewrite Hxn; reflexivity|].
          unfold Recovery.pacc; rewrite E; reflexivity. }
        destruct (run a (next γ) (bst b)) as [[[s' h] o]|] eqn:Hrun.
        * destruct (run a (next γ) (apply_all (map snd G) (bst b))) as [[[x2 h2] o2]|];
            cbn in Hsh; [|contradiction].
          destruct Hsh as [Ex2 _].
          destruct (run a (next γ) s0) as [[[y h3] o3]|] eqn:Hy0; cbn in Hr; [|contradiction].
          destruct Hr as [Ey _].
          match goal with |- RN ?γ' _ =>
            assert (Hbd : forall k0, binds γ' k0 = if keqb K_eq_dec k0 k
                      then Some (mkBinding Σ (pid b) (owner b) s') else binds γ k0) by reflexivity;
            assert (Hb' : forall k0 p0 m, blk γ' k0 p0 m = blk γ k0 p0 m)
              by (apply Hblk; reflexivity)
          end.
          intros k'; rewrite Hbd; unfold Recovery.supd.
          destruct (keqb K_eq_dec k' k) eqn:Ek.
          -- unfold keqb in Ek; destruct (K_eq_dec k' k) as [->|]; [|discriminate].
             cbn [pid bst]; exists G; split.
             ++ eapply tagged_ext; [|exact HT]; intros m; symmetry; apply Hb'.
             ++ transitivity x2; [symmetry; exact Ex2 | exact Ey].
          -- pose proof (HR k') as HRk'.
             destruct (binds γ k') as [b'|], (σ k'); try exact HRk'.
             destruct HRk' as (G' & HT' & HA'); exists G'; split; [|exact HA'].
             eapply tagged_ext; [|exact HT']; intros m; symmetry; apply Hb'.
        * destruct (run a (next γ) (apply_all (map snd G) (bst b))) as [[[x2 h2] o2]|];
            cbn in Hsh; [contradiction|].
          destruct (run a (next γ) s0) as [[[y h3] o3]|] eqn:Hy0; cbn in Hr; [contradiction|].
          apply (RN_store_ext _ σ).
          { intros k'; unfold Recovery.supd; destruct (keqb K_eq_dec k' k) eqn:Ek; [|reflexivity].
            unfold keqb in Ek; destruct (K_eq_dec k' k) as [->|]; [|discriminate]; symmetry; exact Hσk. }
          apply Hkeep; reflexivity.
    - (* a provision *)
      cbn [load_step event_load].
      destruct (kmem K_eq_dec k (provs Σ (prog (Calculus.comp Σ f)))) eqn:Hk.
      2: { cbn [shadowN]; apply Hkeep; reflexivity. }
      destruct (binds γ k) as [b|] eqn:Hb.
      { cbn [shadowN]; apply Hkeep; reflexivity. }
      cbn [shadowN].
      match goal with |- RN ?γ' _ =>
        assert (Hpl : forall m k0 p0, pend_list k0 p0 (pacc γ' m) = pend_list k0 p0 (pacc γ m))
          by (intros m k0 p0; rewrite pacc_set_life; cbn [Calculus.acc_of];
              destruct (Nat.eqb_spec m x) as [->|_]; [rewrite Hpx|]; reflexivity);
        assert (Hbd : forall k0, binds γ' k0 =
                  if keqb K_eq_dec k0 k then Some (mkBinding Σ (next γ) x s) else binds γ k0)
          by reflexivity
      end.
      intros k'; rewrite Hbd; unfold Recovery.supd.
      destruct (keqb K_eq_dec k' k) eqn:Ek; cbn [pid bst].
      + exists []; split; [|reflexivity].
        intros m; unfold blk, tag; cbn; rewrite Hpl.
        unfold keqb in Ek; destruct (K_eq_dec k' k) as [->|]; [|discriminate].
        rewrite (pend_fresh K_eq_dec Σ prog m γ k PV); destruct (inN m); reflexivity.
      + pose proof (HR k') as HRk'.
        destruct (binds γ k') as [b'|], (σ k'); try exact HRk'.
        destruct HRk' as (G' & HT' & HA'); exists G'; split; [|exact HA'].
        eapply tagged_ext; [|exact HT']; intros m; unfold blk; rewrite Hpl; reflexivity.
    - (* a spawn *)
      cbn [load_step event_load shadowN].
      destruct (conflict K_eq_dec Σ prog γ c); [apply Hkeep; reflexivity|].
      apply (RN_transfer_all γ); [intros; reflexivity | | exact HR].
      intros m k p; rewrite pacc_set_life.
      destruct (Nat.eqb_spec m x) as [->|Hmx]; [rewrite Hpx; reflexivity|].
      unfold Recovery.pacc; cbn; unfold fupd.
      destruct (Nat.eqb_spec m (next γ)) as [->|_]; [|reflexivity].
      rewrite (fresh_none K_eq_dec Σ prog γ W); reflexivity.
  Qed.

  Lemma OutEq_load (γ : State) x f P acc w σ :
    Prov γ -> GOp γ -> OutEq γ σ -> fibers γ x = Some f -> life f = Loading Σ P acc w ->
    OutEq (load_step K_eq_dec Σ prog γ x f P acc w) (shadowN (event_load K_eq_dec Σ prog γ x f P w) σ).
  Proof.
    intros PV GO O Hx Hl.
    destruct P as [| |k a κ|k s P'|c P'].
    - cbn [load_step event_load shadowN]; apply (OutEq_transfer γ); [intros; reflexivity | exact O].
    - cbn [load_step event_load shadowN]; apply (OutEq_transfer γ); [intros; reflexivity | exact O].
    - rewrite load_step_op; cbn [event_load].
      destruct (op_binding K_eq_dec Σ prog γ x f k w) as [b|] eqn:Hob.
      2: { cbn [shadowN]; apply (OutEq_transfer γ); [intros; reflexivity | exact O]. }
      pose proof (op_binding_spec K_eq_dec Σ prog γ x f k w b Hob) as Hb.
      pose proof (loading_op Σ prog γ x f k a κ acc w PV Hx Hl) as Ha.
      cbn [shadowN].
      destruct (inN x) eqn:Hxn.
      + pose proof (GO x f k a Hxn Hx Ha) as Hk.
        destruct (run a (next γ) (bst b)) as [[[s' g] o]|] eqn:Hrun.
        2: { apply (OutEq_transfer γ); [intros; reflexivity | exact O]. }
        match goal with |- OutEq ?γ' _ =>
          assert (Hbd : forall k0, binds γ' k0 = if keqb K_eq_dec k0 k
                    then Some (mkBinding Σ (pid b) (owner b) s') else binds γ k0) by reflexivity
        end.
        intros k' Hk'; rewrite (O k' Hk'); unfold Recovery.store; rewrite Hbd.
        destruct (keqb K_eq_dec k' k) eqn:Ek; [|reflexivity].
        unfold keqb in Ek; destruct (K_eq_dec k' k) as [->|]; [congruence | discriminate].
      + destruct (run a (next γ) (bst b)) as [[[s' g] o]|] eqn:Hrun.
        * match goal with |- OutEq ?γ' _ =>
            assert (Hbd : forall k0, binds γ' k0 = if keqb K_eq_dec k0 k
                      then Some (mkBinding Σ (pid b) (owner b) s') else binds γ k0) by reflexivity
          end.
          intros k' Hk'; unfold Recovery.store; rewrite Hbd, supd_at.
          destruct (keqb K_eq_dec k' k) eqn:Ek.
          -- unfold keqb in Ek; destruct (K_eq_dec k' k) as [->|]; [|discriminate].
             rewrite (O k Hk'); unfold Recovery.store; rewrite Hb; cbn [option_map]; rewrite Hrun.
             reflexivity.
          -- rewrite (O k' Hk'); reflexivity.
        * match goal with |- OutEq ?γ' _ =>
            assert (Hbd : forall k0, binds γ' k0 = binds γ k0) by reflexivity
          end.
          intros k' Hk'; unfold Recovery.store; rewrite Hbd, supd_at.
          destruct (keqb K_eq_dec k' k) eqn:Ek.
          -- unfold keqb in Ek; destruct (K_eq_dec k' k) as [->|]; [|discriminate].
             rewrite (O k Hk'); unfold Recovery.store; rewrite Hb; cbn [option_map]; rewrite Hrun.
             reflexivity.
          -- rewrite (O k' Hk'); reflexivity.
    - cbn [load_step event_load].
      destruct (kmem K_eq_dec k (provs Σ (prog (Calculus.comp Σ f)))) eqn:Hk.
      2: { cbn [shadowN]; apply (OutEq_transfer γ); [intros; reflexivity | exact O]. }
      destruct (binds γ k) as [b|] eqn:Hb.
      { cbn [shadowN]; apply (OutEq_transfer γ); [intros; reflexivity | exact O]. }
      cbn [shadowN].
      match goal with |- OutEq ?γ' _ =>
        assert (Hbd : forall k0, binds γ' k0 =
                  if keqb K_eq_dec k0 k then Some (mkBinding Σ (next γ) x s) else binds γ k0)
          by reflexivity
      end.
      intros k' Hk'; unfold Recovery.store; rewrite Hbd, supd_at.
      destruct (keqb K_eq_dec k' k); [reflexivity | rewrite (O k' Hk'); reflexivity].
    - cbn [load_step event_load shadowN].
      destruct (conflict K_eq_dec Σ prog γ c);
        (apply (OutEq_transfer γ); [intros; reflexivity | exact O]).
  Qed.

  (** ** An undo step *)
  Lemma RN_undo_L (γ γ' : State) x f u acc w z σ :
    WF γ -> Prov γ -> GOp γ -> CommAtNL γ -> RN γ σ -> OutEq γ σ -> fibers γ x = Some f ->
    life f = Unloading Σ (u :: acc) w z -> held Σ γ x (u :: acc) = false ->
    undo_step K_eq_dec Σ γ x f u acc w z = Some γ' ->
    RN γ' (shadowN (event_undo Σ γ x u) σ).
  Proof.
    intros W PV GO CA HR O Hx Hl Hh H.
    assert (Hpx : pacc γ x = u :: acc) by (unfold Recovery.pacc; rewrite Hx, Hl; reflexivity).
    assert (Hpc : forall γ1, fibers γ1 = fibers γ -> forall m,
              pacc (set_life Σ γ1 x f (Unloading Σ acc w z)) m
              = if Nat.eqb m x then acc else pacc γ m).
    { intros γ1 E m; rewrite pacc_set_life; destruct (Nat.eqb m x); [reflexivity|].
      unfold Recovery.pacc; rewrite E; reflexivity. }
    assert (Hpop : forall γ1, fibers γ1 = fibers γ -> (forall k, binds γ1 k = binds γ k) ->
              (forall k b, binds γ k = Some b ->
                 pend_list k (pid b) (u :: acc) = pend_list k (pid b) acc) ->
              RN (set_life Σ γ1 x f (Unloading Σ acc w z)) σ).
    { intros γ1 Ef Eb Hu; apply (RN_transfer γ); [exact Eb | | exact HR].
      intros k b m Hb; rewrite (Hpc γ1 Ef m).
      destruct (Nat.eqb_spec m x) as [->|_]; [|reflexivity].
      rewrite Hpx; symmetry; exact (Hu k b Hb). }
    destruct u as [k p t g|k p|m0]; cbn [undo_step event_undo] in *.
    - destruct (binds γ k) as [b|] eqn:Hb.
      2: { injection H as <-; cbn [shadowN].
           apply Hpop; [reflexivity | reflexivity|].
           intros k0 b0 Hb0; apply pend_list_uop_other; left; congruence. }
      destruct (Nat.eqb_spec (pid b) p) as [Hp|Hp].
      2: { injection H as <-; cbn [shadowN].
           apply Hpop; [reflexivity | reflexivity|].
           intros k0 b0 Hb0; apply pend_list_uop_other.
           destruct (K_eq_dec k k0) as [->|Hne]; [right; congruence | left; exact Hne]. }
      subst p; injection H as <-.
      pose proof (HR k) as HRk; rewrite Hb in HRk.
      destruct (σ k) as [s0|] eqn:Hσk; [|contradiction].
      destruct HRk as (G & HT & HA).
      match goal with |- RN ?γ' _ => set (γ1 := γ') end.
      match goal with |- RN ?γ' _ =>
        assert (Hbd : forall k0, binds γ' k0 = if keqb K_eq_dec k0 k
                  then Some (mkBinding Σ (pid b) (owner b) (g (bst b))) else binds γ k0)
          by reflexivity;
        assert (Hpc' : forall m, pacc γ' m = if Nat.eqb m x then acc else pacc γ m)
          by (apply Hpc; reflexivity)
      end.
      assert (Hother : forall k' p' m, k' <> k -> blk γ1 k' p' m = blk γ k' p' m)
        by (intros k' p' m Hne; symmetry; apply (blk_other _ γ x k (pid b) t g acc k' p' m Hne);
            [rewrite Hpc', Nat.eqb_refl; reflexivity
            | intros m'; rewrite Hpc'; destruct (Nat.eqb_spec m' x) as [->|_]; [exact Hpx | reflexivity]]).
      assert (Hrest : forall k', k' <> k ->
                match binds γ k', σ k' with
                | None, None => True
                | Some b0, Some s =>
                    exists G0, Tagged (blk γ1 k' (pid b0)) G0 /\ apply_all (map snd G0) (bst b0) ≃ s
                | _, _ => False
                end).
      { intros k' Hne; pose proof (HR k') as HRk'.
        destruct (binds γ k') as [b'|], (σ k'); try exact HRk'.
        destruct HRk' as (G' & HT' & HA'); exists G'; split; [|exact HA'].
        eapply tagged_ext; [|exact HT']; intros m; symmetry; exact (Hother k' (pid b') m Hne). }
      cbn [shadowN].
      destruct (inN x) eqn:Hxn.
      + (* a group fiber's undo: its first inverse is moved to the front *)
        pose proof (undo_kn γ x f k (pid b) t g acc w z PV GO Hxn Hx Hl) as Hk.
        assert (Ex : blk γ k (pid b) x = g :: pend_list k (pid b) acc)
          by (unfold blk; rewrite Hxn, Hpx, pend_list_uop_same; reflexivity).
        destruct (tagged_split _ G x g _ HT Ex) as (pre & post & EG & Hpre & Ht).
        intros k'; rewrite Hbd.
        destruct (keqb K_eq_dec k' k) eqn:Ek.
        * unfold keqb in Ek; destruct (K_eq_dec k' k) as [->|]; [|discriminate].
          rewrite Hσk; cbn [pid bst].
          exists (pre ++ post); split.
          -- eapply tagged_ext; [|exact Ht]; intros m; unfold blk; rewrite Hpc'.
             destruct (Nat.eqb_spec m x) as [->|_]; [rewrite Hxn|]; reflexivity.
          -- rewrite EG, map_app in HA; rewrite map_app.
             rewrite apply_all_app in HA |- *; cbn [map snd apply_all] in HA.
             transitivity (apply_all (map snd post) (g (apply_all (map snd pre) (bst b)))); [|exact HA].
             apply (apply_all_respects Σ).
             { intros g' Hin; apply (tagged_respects_L γ k (pid b) G PV GO HT).
               rewrite EG, map_app; apply in_or_app; right; right; exact Hin. }
             rewrite EG in HT.
             assert (Hpost : inN x = false -> (x, g) :: post = []) by (intros E; congruence).
             exact (CA x f k t g acc w z b pre ((x, g) :: post) Hx Hl Hh Hb Hk HT Hpre Hpost).
        * unfold keqb in Ek; destruct (K_eq_dec k' k) as [|Hne]; [discriminate|].
          exact (Hrest k' Hne).
      + (* an undo outside the group *)
        intros k'; rewrite Hbd; unfold Recovery.supd.
        destruct (keqb K_eq_dec k' k) eqn:Ek.
        * unfold keqb in Ek; destruct (K_eq_dec k' k) as [->|]; [|discriminate].
          rewrite Hσk; cbn [pid bst option_map].
          exists G; split.
          -- eapply tagged_ext; [|exact HT]; intros m; unfold blk; rewrite Hpc'.
             destruct (Nat.eqb_spec m x) as [->|_]; [rewrite Hxn|]; reflexivity.
          -- destruct (kn k) eqn:Hk.
             ++ pose proof (undo_respects_L γ x f k (pid b) t g acc w z PV Hx Hk Hl) as Hgr.
                transitivity (g (apply_all (map snd G) (bst b))); [|exact (Hgr _ _ HA)].
                apply (CA x f k t g acc w z b G [] Hx Hl Hh Hb Hk); [rewrite app_nil_r; exact HT| |reflexivity].
                intros [m g0] Hin E; cbn in E; subst m.
                destruct (tagged_good γ k (pid b) G x g0 HT Hin) as [Hm _]; congruence.
             ++ (* outside [kn]: nothing pending, and the shadow is the real state *)
                pose proof (blk_out γ k (pid b) G PV GO Hk HT) as ->.
                rewrite (out_at γ σ k b s0 O Hk Hb Hσk); reflexivity.
        * unfold keqb in Ek; destruct (K_eq_dec k' k) as [|Hne]; [discriminate|].
          exact (Hrest k' Hne).
    - destruct (relied Σ γ x p) eqn:Hr; [discriminate|].
      destruct (binds γ k) as [b|] eqn:Hb.
      2: { injection H as <-; cbn [shadowN].
           apply Hpop; [reflexivity | reflexivity | reflexivity]. }
      destruct (Nat.eqb_spec (pid b) p) as [Hp|Hp].
      2: { injection H as <-; cbn [shadowN].
           apply Hpop; [reflexivity | reflexivity | reflexivity]. }
      injection H as <-; cbn [shadowN].
      match goal with |- RN ?γ' _ =>
        assert (Hbd : forall k0, binds γ' k0 = if keqb K_eq_dec k0 k then None else binds γ k0)
          by reflexivity;
        assert (Hpc' : forall m, pacc γ' m = if Nat.eqb m x then acc else pacc γ m)
          by (apply Hpc; reflexivity)
      end.
      intros k'; rewrite Hbd; unfold Recovery.supd.
      destruct (keqb K_eq_dec k' k) eqn:Ek; [exact I|].
      pose proof (HR k') as HRk'.
      destruct (binds γ k') as [b'|], (σ k'); try exact HRk'.
      destruct HRk' as (G' & HT' & HA'); exists G'; split; [|exact HA'].
      eapply tagged_ext; [|exact HT']; intros m; unfold blk; rewrite Hpc'.
      destruct (Nat.eqb_spec m x) as [->|_]; [rewrite Hpx|]; reflexivity.
    - destruct (fibers γ m0); [discriminate|].
      injection H as <-; cbn [shadowN].
      apply Hpop; [reflexivity | reflexivity | reflexivity].
  Qed.

  Lemma OutEq_undo (γ γ' : State) x f u acc w z σ :
    Prov γ -> GOp γ -> OutEq γ σ -> fibers γ x = Some f ->
    life f = Unloading Σ (u :: acc) w z ->
    undo_step K_eq_dec Σ γ x f u acc w z = Some γ' ->
    OutEq γ' (shadowN (event_undo Σ γ x u) σ).
  Proof.
    intros PV GO O Hx Hl H.
    destruct u as [k p t g|k p|m0]; cbn [undo_step event_undo] in *.
    - destruct (binds γ k) as [b|] eqn:Hb.
      2: { injection H as <-; cbn [shadowN]; apply (OutEq_transfer γ); [intros; reflexivity | exact O]. }
      destruct (Nat.eqb_spec (pid b) p) as [Hp|Hp].
      2: { injection H as <-; cbn [shadowN]; apply (OutEq_transfer γ); [intros; reflexivity | exact O]. }
      subst p; injection H as <-.
      match goal with |- OutEq ?γ' _ =>
        assert (Hbd : forall k0, binds γ' k0 = if keqb K_eq_dec k0 k
                  then Some (mkBinding Σ (pid b) (owner b) (g (bst b))) else binds γ k0)
          by reflexivity
      end.
      cbn [shadowN].
      destruct (inN x) eqn:Hxn.
      + pose proof (undo_kn γ x f k (pid b) t g acc w z PV GO Hxn Hx Hl) as Hk.
        intros k' Hk'; rewrite (O k' Hk'); unfold Recovery.store; rewrite Hbd.
        destruct (keqb K_eq_dec k' k) eqn:Ek; [|reflexivity].
        unfold keqb in Ek; destruct (K_eq_dec k' k) as [->|]; [congruence | discriminate].
      + intros k' Hk'; unfold Recovery.store; rewrite Hbd, supd_at.
        destruct (keqb K_eq_dec k' k) eqn:Ek.
        * unfold keqb in Ek; destruct (K_eq_dec k' k) as [->|]; [|discriminate].
          rewrite (O k Hk'); unfold Recovery.store; rewrite Hb; reflexivity.
        * rewrite (O k' Hk'); reflexivity.
    - destruct (relied Σ γ x p) eqn:Hr; [discriminate|].
      destruct (binds γ k) as [b|] eqn:Hb.
      2: { injection H as <-; cbn [shadowN]; apply (OutEq_transfer γ); [intros; reflexivity | exact O]. }
      destruct (Nat.eqb_spec (pid b) p) as [Hp|Hp].
      2: { injection H as <-; cbn [shadowN]; apply (OutEq_transfer γ); [intros; reflexivity | exact O]. }
      injection H as <-; cbn [shadowN].
      match goal with |- OutEq ?γ' _ =>
        assert (Hbd : forall k0, binds γ' k0 = if keqb K_eq_dec k0 k then None else binds γ k0)
          by reflexivity
      end.
      intros k' Hk'; unfold Recovery.store; rewrite Hbd, supd_at.
      destruct (keqb K_eq_dec k' k); [reflexivity | rewrite (O k' Hk'); reflexivity].
    - destruct (fibers γ m0); [discriminate|].
      injection H as <-; cbn [shadowN]; apply (OutEq_transfer γ); [intros; reflexivity | exact O].
  Qed.

  (** ** Every step preserves the invariant *)
  Lemma RN_step_L (γ γ' : State) ℓ σ :
    WF γ -> Prov γ -> GOp γ -> ShiftAtNL γ -> CommAtNL γ -> RN γ σ -> OutEq γ σ ->
    step γ ℓ = Some γ' ->
    RN γ' (shadowN (event K_eq_dec Σ prog γ ℓ) σ).
  Proof.
    intros W PV GO SA CA HR O H.
    assert (Keep : forall γ1 x f (l : Life),
              fibers γ x = Some f -> fibers γ1 = fibers γ ->
              (forall k, binds γ1 k = binds γ k) -> acc_of l = acc_of (life f) ->
              RN (set_life Σ γ1 x f l) σ).
    { intros γ1 x f l Hx Ef Eb Ea; apply (RN_transfer_all γ); [exact Eb | | exact HR].
      intros m; apply (pend_list_keep K_eq_dec Σ m γ γ1 x f l Hx);
        [unfold Recovery.pacc; rewrite Ef; reflexivity|].
      intros; rewrite Ea; reflexivity. }
    destruct ℓ as [c|x|x|x|x|x|x|x|x|x|x|x i|x].
    - (* OInsert *)
      cbn [event shadowN]; cbn [step] in H.
      destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      apply (RN_transfer_all γ); [intros; reflexivity | | exact HR].
      intros m k p; unfold Recovery.pacc; cbn; unfold fupd.
      destruct (Nat.eqb_spec m (next γ)) as [->|_]; [|reflexivity].
      rewrite (fresh_none K_eq_dec Σ prog γ W); reflexivity.
    - (* ODispose *)
      cbn [event shadowN]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate]; injection H as <-.
      apply (RN_transfer_all γ); [intros; reflexivity | | exact HR].
      intros m k p; unfold Recovery.pacc; cbn; unfold fupd.
      destruct (Nat.eqb_spec m x) as [->|_]; [rewrite Hx|]; reflexivity.
    - (* OReset *)
      cbn [event shadowN]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [[z|]| | |] eqn:Hl; try discriminate; injection H as <-.
      apply Keep; auto; rewrite Hl; reflexivity.
    - (* LBegin *)
      cbn [event shadowN]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [[z|]| | |] eqn:Hl; try discriminate.
      destruct (target Σ prog γ x); [|discriminate]; injection H as <-.
      apply Keep; auto; rewrite Hl; reflexivity.
    - (* LStep *)
      cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (may_step K_eq_dec Σ prog γ x P w) eqn:Ht; [|discriminate].
      injection H as <-.
      rewrite (event_LStep K_eq_dec Σ prog γ x f P acc w Hx Hl Ht).
      apply RN_load_L; auto.
    - (* LDivert *)
      cbn [event shadowN]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ x w); [discriminate|]; injection H as <-.
      apply Keep; auto; rewrite Hl; reflexivity.
    - (* LLeave *)
      cbn [event shadowN]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| |acc w|] eqn:Hl; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ x w); [discriminate|]; injection H as <-.
      apply Keep; auto; rewrite Hl; reflexivity.
    - (* LUndo *)
      cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| | |[|u acc] w z] eqn:Hl; try discriminate.
      unheld H.
      rewrite (event_LUndo K_eq_dec Σ prog γ x f u acc w z Hx Hl).
      eapply RN_undo_L; eauto.
    - (* LRetireChild *)
      cbn [event shadowN]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| | |[|[k p t g|k p|m0] acc] w z]; try discriminate.
      destruct (fibers γ m0) as [g|] eqn:Hg; [|discriminate].
      unheld H; destruct (Calculus.disposed Σ g); [discriminate|]; injection H as <-.
      apply (RN_transfer_all γ); [intros; reflexivity | | exact HR].
      intros m k p; unfold Recovery.pacc; cbn; unfold fupd.
      destruct (Nat.eqb_spec m m0) as [->|_]; [rewrite Hg|]; reflexivity.
    - (* LUnloaded *)
      cbn [event shadowN]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| | |[|u acc] w z] eqn:Hl; try discriminate.
      injection H as <-; apply Keep; auto; rewrite Hl; reflexivity.
    - (* LRemove *)
      cbn [event shadowN]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z| | |] eqn:Hl; try discriminate.
      destruct (Calculus.disposed Σ f && negb (has_child Σ γ x)); [|discriminate].
      injection H as <-.
      apply (RN_transfer_all γ); [intros; reflexivity | | exact HR].
      intros m k p; unfold Recovery.pacc; cbn; unfold fupd.
      destruct (Nat.eqb_spec m x) as [->|_]; [rewrite Hx, Hl|]; reflexivity.
    - (* OReact *)
      cbn [event shadowN]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| |acc w|] eqn:Hl; try discriminate.
      destruct (nth_error (reacts Σ (prog (Calculus.comp Σ f))) i) as [c|]; [|discriminate].
      destruct (Calculus.disposed Σ f || conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      apply (RN_transfer_all γ); [intros; reflexivity | | exact HR].
      intros m k p; unfold Recovery.pacc; cbn; unfold fupd.
      destruct (Nat.eqb_spec m x) as [->|_]; [rewrite Hx, Hl; reflexivity|].
      destruct (Nat.eqb_spec m (next γ)) as [->|_]; [|reflexivity].
      rewrite (fresh_none K_eq_dec Σ prog γ W); reflexivity.
    - (* ORestart *)
      cbn [event shadowN]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (Calculus.disposed Σ f); [discriminate|].
      destruct (life f) as [|P acc w|acc w|] eqn:Hl; try discriminate; injection H as <-;
      (apply Keep; auto; rewrite Hl; reflexivity).
  Qed.

  Lemma OutEq_step (γ γ' : State) ℓ σ :
    Prov γ -> GOp γ -> OutEq γ σ -> step γ ℓ = Some γ' ->
    OutEq γ' (shadowN (event K_eq_dec Σ prog γ ℓ) σ).
  Proof.
    intros PV GO O H.
    assert (Keep : forall γ1, (forall k, binds γ1 k = binds γ k) -> OutEq γ1 σ)
      by (intros γ1 Eb; exact (OutEq_transfer γ γ1 σ Eb O)).
    destruct ℓ as [c|x|x|x|x|x|x|x|x|x|x|x i|x]; cbn [step] in H.
    - cbn [event shadowN].
      destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      apply Keep; reflexivity.
    - cbn [event shadowN].
      destruct (fibers γ x) as [f|]; [|discriminate]; injection H as <-.
      apply Keep; reflexivity.
    - cbn [event shadowN].
      destruct (fibers γ x) as [f|]; [|discriminate].
      destruct (life f) as [[z|]| | |]; try discriminate; injection H as <-.
      apply Keep; reflexivity.
    - cbn [event shadowN].
      destruct (fibers γ x) as [f|]; [|discriminate].
      destruct (life f) as [[z|]| | |]; try discriminate.
      destruct (target Σ prog γ x); [|discriminate]; injection H as <-.
      apply Keep; reflexivity.
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (may_step K_eq_dec Σ prog γ x P w) eqn:Ht; [|discriminate].
      injection H as <-.
      rewrite (event_LStep K_eq_dec Σ prog γ x f P acc w Hx Hl Ht).
      apply OutEq_load; auto.
    - cbn [event shadowN].
      destruct (fibers γ x) as [f|]; [|discriminate].
      destruct (life f) as [|P acc w| |]; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ x w); [discriminate|]; injection H as <-.
      apply Keep; reflexivity.
    - cbn [event shadowN].
      destruct (fibers γ x) as [f|]; [|discriminate].
      destruct (life f) as [| |acc w|]; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ x w); [discriminate|]; injection H as <-.
      apply Keep; reflexivity.
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| | |[|u acc] w z] eqn:Hl; try discriminate.
      unheld H.
      rewrite (event_LUndo K_eq_dec Σ prog γ x f u acc w z Hx Hl).
      eapply OutEq_undo; eauto.
    - cbn [event shadowN].
      destruct (fibers γ x) as [f|]; [|discriminate].
      destruct (life f) as [| | |[|[k p t g|k p|m0] acc] w z]; try discriminate.
      destruct (fibers γ m0) as [g|]; [|discriminate].
      unheld H; destruct (Calculus.disposed Σ g); [discriminate|]; injection H as <-.
      apply Keep; reflexivity.
    - cbn [event shadowN].
      destruct (fibers γ x) as [f|]; [|discriminate].
      destruct (life f) as [| | |[|u acc] w z]; try discriminate.
      injection H as <-; apply Keep; reflexivity.
    - cbn [event shadowN].
      destruct (fibers γ x) as [f|]; [|discriminate].
      destruct (life f) as [z| | |]; try discriminate.
      destruct (Calculus.disposed Σ f && negb (has_child Σ γ x)); [|discriminate].
      injection H as <-; apply Keep; reflexivity.
    - cbn [event shadowN].
      destruct (fibers γ x) as [f|]; [|discriminate].
      destruct (life f) as [| |acc w|]; try discriminate.
      destruct (nth_error (reacts Σ (prog (Calculus.comp Σ f))) i) as [c|]; [|discriminate].
      destruct (Calculus.disposed Σ f || conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      apply Keep; reflexivity.
    - cbn [event shadowN].
      destruct (fibers γ x) as [f|]; [|discriminate].
      destruct (Calculus.disposed Σ f); [discriminate|].
      destruct (life f) as [|P acc w|acc w|]; try discriminate; injection H as <-;
      (apply Keep; reflexivity).
  Qed.

  Theorem RNL_step_at (γ γ' : State) ℓ σ :
    WF γ -> Prov γ -> GOp γ -> ShiftAtNL γ -> CommAtNL γ -> RNL γ σ -> step γ ℓ = Some γ' ->
    RNL γ' (shadowN (event K_eq_dec Σ prog γ ℓ) σ).
  Proof.
    intros W PV GO SA CA [HR O] H; split.
    - exact (RN_step_L γ γ' ℓ σ W PV GO SA CA HR O H).
    - exact (OutEq_step γ γ' ℓ σ PV GO O H).
  Qed.
  End Local.

  (** ** Every key: the group alone *)
  Theorem RN_step_at (γ γ' : State) ℓ σ :
    WF γ -> Prov γ -> ShiftAtN γ -> CommAtN γ -> RN γ σ -> step γ ℓ = Some γ' ->
    RN γ' (shadowN (event K_eq_dec Σ prog γ ℓ) σ).
  Proof.
    intros W PV SA CA HR H.
    refine (proj1 (RNL_step_at (fun _ => true)
              (fun k a t c _ Ha => Hwb a t (ex_intro _ c (ex_intro _ k Ha)))
              γ γ' ℓ σ W PV _ _ _ (conj HR _) H)).
    - intros m fm k a _ _ _; reflexivity.
    - intros x f k a κ acc w b G Hx Hl Hxn Hob _ HT; exact (SA x f k a κ acc w b G Hx Hl Hxn Hob HT).
    - intros x f k t h acc w z b pre post Hx Hl Hh Hb _ HT Hpre _.
      exact (CA x f k t h acc w z b pre post Hx Hl Hh Hb HT Hpre).
    - intros k Hk; discriminate.
  Qed.

  Theorem RN_step (γ γ' : State) ℓ σ :
    WF γ -> Prov γ -> RN γ σ -> step γ ℓ = Some γ' ->
    RN γ' (shadowN (event K_eq_dec Σ prog γ ℓ) σ).
  Proof.
    intros W PV; exact (RN_step_at γ γ' ℓ σ W PV (shift_atN_hind γ W PV) (comm_atN_hind γ W PV)).
  Qed.

  (** ** Executions *)
  Fixpoint shadowN_run (γ : State) (ls : list (@Label C)) (σ : Store)
    : option (State * Store) :=
    match ls with
    | [] => Some (γ, σ)
    | ℓ :: ls' =>
        match step γ ℓ with
        | Some γ' => shadowN_run γ' ls' (shadowN (event K_eq_dec Σ prog γ ℓ) σ)
        | None => None
        end
    end.

  Theorem recoveryN (γ : State) ls σ γ' σ' :
    WF γ -> Prov γ -> RN γ σ -> shadowN_run γ ls σ = Some (γ', σ') ->
    WF γ' /\ Prov γ' /\ RN γ' σ'.
  Proof.
    revert γ σ; induction ls as [|ℓ ls IH]; cbn; intros γ σ W PV HR H.
    - injection H as <- <-; auto.
    - destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      apply (IH γ1 _ (preservation K_eq_dec Σ prog γ γ1 ℓ W Hs)
                (prov_step K_eq_dec Σ prog γ γ1 ℓ W PV Hs) (RN_step γ γ1 ℓ σ W PV HR Hs) H).
  Qed.

  (** ** Recovery exactness for the group

      Start where no fiber of the group holds a pending operation, run
      any execution, and end where again none does (for instance, every
      fiber of the group has unloaded, or never loaded). Then the real
      store agrees with the shadow store, which applied the operations
      and undos of every fiber outside the group and none of the
      group's. *)
  Definition no_pendingN (γ : State) : Prop :=
    forall m k p, inN m = true -> pend_list k p (pacc γ m) = [].

  Lemma RN_store (γ : State) : no_pendingN γ -> RN γ (store Σ γ).
  Proof.
    intros H k; unfold store; destruct (binds γ k) as [b|]; cbn; [|exact I].
    exists []; split; [|reflexivity].
    intros m; unfold tag, blk; cbn.
    destruct (inN m) eqn:Hm; [rewrite H by exact Hm|]; reflexivity.
  Qed.

  (** Key by key, with nothing asked of the end state: the two stores
      bind the same keys, and at a key where no fiber of the group holds a
      pending inverse they agree up to ≃ (the counterpart of
      [Recovery.recovery_key]). *)
  Lemma RN_key (γ : State) σ : RN γ σ ->
    forall k, match binds γ k, σ k with
              | Some b, Some s =>
                  (forall m, inN m = true -> pend_list k (pid b) (pacc γ m) = []) -> bst b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros HR k; specialize (HR k).
    destruct (binds γ k) as [b|], (σ k); try exact HR.
    intros H1; destruct HR as (G & HT & HA).
    rewrite (tagged_nil (blk γ k (pid b)) G) in HA; [exact HA | | exact HT].
    intros m; unfold blk; destruct (inN m) eqn:Hm; [apply H1; exact Hm | reflexivity].
  Qed.

  Theorem recoveryN_key (γ0 : State) ls γ σ :
    WF γ0 -> Prov γ0 -> no_pendingN γ0 ->
    shadowN_run γ0 ls (store Σ γ0) = Some (γ, σ) ->
    forall k, match binds γ k, σ k with
              | Some b, Some s =>
                  (forall m, inN m = true -> pend_list k (pid b) (pacc γ m) = []) -> bst b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros W PV H0 Hrun.
    destruct (recoveryN γ0 ls (store Σ γ0) γ σ W PV (RN_store γ0 H0) Hrun) as (_ & _ & HR).
    exact (RN_key γ σ HR).
  Qed.

  Theorem recoveryN_exact (γ0 : State) ls γ σ :
    WF γ0 -> Prov γ0 -> no_pendingN γ0 ->
    shadowN_run γ0 ls (store Σ γ0) = Some (γ, σ) -> no_pendingN γ ->
    forall k, match binds γ k, σ k with
              | Some b, Some s => bst b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros W PV H0 Hrun H1 k.
    destruct (recoveryN γ0 ls (store Σ γ0) γ σ W PV (RN_store γ0 H0) Hrun) as (_ & _ & HR).
    specialize (HR k).
    destruct (binds γ k) as [b|], (σ k); try exact HR.
    destruct HR as (G & HT & HA).
    rewrite (tagged_nil (blk γ k (pid b)) G) in HA; [exact HA | | exact HT].
    intros m; unfold blk; destruct (inN m) eqn:Hm; [apply H1; exact Hm | reflexivity].
  Qed.

  Lemma no_pendingN_inactive (γ : State) :
    (forall m, inN m = true ->
       match fibers γ m with Some f => is_installed Σ (life f) = false | None => True end) ->
    no_pendingN γ.
  Proof.
    intros H m k p Hm; specialize (H m Hm); unfold Recovery.pacc.
    destruct (fibers γ m) as [f|]; [|reflexivity].
    destruct (life f); cbn in H |- *; first [reflexivity | discriminate].
  Qed.

  (** From the initial state: whenever no fiber of the group is
      installed, the store is, up to ≃, what the fibers outside the group
      alone produce. *)
  Corollary recoveryN_from_init ls γ σ :
    shadowN_run (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
    (forall m, inN m = true ->
       match fibers γ m with Some f => is_installed Σ (life f) = false | None => True end) ->
    forall k, match binds γ k, σ k with
              | Some b, Some s => bst b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros Hrun Hn.
    apply (recoveryN_exact (@init K Σ C) ls); auto.
    - exact (wf_init K_eq_dec Σ prog).
    - exact (prov_init Σ prog).
    - intros m k p _; reflexivity.
    - apply no_pendingN_inactive; exact Hn.
  Qed.

  (** From the initial state, key by key, with nothing asked of the end
      state. *)
  Corollary recoveryN_from_init_key ls γ σ :
    shadowN_run (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
    forall k, match binds γ k, σ k with
              | Some b, Some s =>
                  (forall m, inN m = true -> pend_list k (pid b) (pacc γ m) = []) -> bst b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros Hrun.
    apply (recoveryN_key (@init K Σ C) ls); auto.
    - exact (wf_init K_eq_dec Σ prog).
    - exact (prov_init Σ prog).
    - intros m k p _; reflexivity.
  Qed.
End Group.

(** ** In the terms of the summary theorem

    The revertible tier and the covering condition of [Summary.v] suffice,
    as for one fiber ([summary_recovery]). *)
Section GroupSummary.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Theorem summary_recovery_group G (inN : nat -> bool) ls (γ : @State K Σ C) σ :
    RevertibleU Σ prog G -> Covers Σ prog G ->
    shadowN_run K_eq_dec Σ prog inN (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
    (forall m, inN m = true ->
       match fibers Σ γ m with Some f => is_installed Σ (life Σ f) = false | None => True end) ->
    forall k, match binds Σ γ k, σ k with
              | Some b, Some s => bst Σ b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros [Hwb Hri] HG.
    exact (recoveryN_from_init K_eq_dec Σ prog Hwb
             (fun k a b ta tb Cab Ht => Hri a b ta tb (HG k a b Cab) Ht) inN ls γ σ).
  Qed.
End GroupSummary.
