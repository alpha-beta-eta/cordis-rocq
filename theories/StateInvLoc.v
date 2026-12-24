(** * The confluence tier's state invariant, by key and without the dependent pairs

    [StateInv.SInvW] says every binding's state is, up to ≃, its initial
    state followed by the operations still pending on it ([StateInv.INV]),
    and [StateInv.sinvw_step] keeps it under [Hwb]/[HUI] for every
    operation some body may perform and [HRI] for every [CoPair] pair.
    Both can be narrowed.

    - By key. The invariant is a conjunction over keys, and keeping it at a
      key [k] uses only operations at [k] and pairs at [k]. Here it is kept
      on a decidable set of keys [kp] only ([INVL]); [HwbK] and [HUIK] are
      asked of the operations some body performs at a key of [kp], [HRIK]
      of pairs at keys of [kp]. Nothing is asked at the other keys.
    - Without the dependent pairs. An undo moves its item past the later
      items on the same binding. A later item is never the provider's when
      the undoing fiber declares the key: the provider operates on its
      provision only while Loading, when nobody resolves it
      ([RecoveryDep.LoadFree]), and every installed fiber declaring the key
      resolves its binding ([RecoveryDep.resolves_bound]). So [HRIK] is
      asked of [RecoveryDep.CoPairD] pairs only, relativized to
      [After (CoPairD k a)]. The invariant carries the ordering ([OrdInv]:
      on one binding a dependent's items come after the provider's), and
      [sinvl_step] takes [LoadFree] at the current state
      ([RecoveryDep.loadfree_step] keeps it).

    [SInvL] is [SInvW] with [INV] restricted to [kp] plus [OrdInv]
    ([sinvw_sinvl]). The proofs are [StateInv]'s, with the key case split
    on [kp], [pend_crossD] in place of [StateInv.pend_cross_w], and
    [ord_op] for a new item. Used by [RecoveryAfterLoc.v]. *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses Permutation Sorted Wf_nat.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv RecoveryDep.
Import ListNotations.

Section StateInvLoc.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Life := (@Life K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation Prog := (@Prog K Σ C).
  Local Notation S := (St Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation oplog := (oplog Σ).
  Local Notation inilog := (inilog Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation bst := (bst Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation CoPair := (Recovery.CoPair Σ prog).
  Local Notation CoPairD := (RecoveryDep.CoPairD Σ prog).
  Local Notation LoadFree := (RecoveryDep.LoadFree Σ).

  Local Notation Itm := (K * nat * nat * (S -> S))%type.
  Local Notation uops := (StateInv.uops Σ).
  Local Notation itok := (StateInv.itok Σ).
  Local Notation in_uops := (StateInv.in_uops Σ).
  Local Notation uacc := (StateInv.uacc Σ).
  Local Notation GF := (StateInv.GF Σ prog).
  Local Notation Item := (StateInv.Item Σ).
  Local Notation PendList := (StateInv.PendList Σ).
  Local Notation BindInv := (StateInv.BindInv Σ).
  Local Notation WP := (StateInv.WP K_eq_dec Σ prog).
  Local Notation FR := (StateInv.FR Σ).
  Local Notation FRB := (StateInv.FRB Σ).
  Local Notation tokOwner := (StateInv.tokOwner Σ).
  Local Notation sorted_gt_unique := (StateInv.sorted_gt_unique Σ).
  Local Notation sorted_head_max := (StateInv.sorted_head_max Σ).
  Local Notation sorted_suffix := (StateInv.sorted_suffix Σ).
  Local Notation item_split := (StateInv.item_split Σ).
  Local Notation item_relife := (StateInv.item_relife Σ).
  Local Notation item_back := (StateInv.item_back Σ).
  Local Notation item_fwd := (StateInv.item_fwd Σ).
  Local Notation gf_nil := (StateInv.gf_nil Σ prog).
  Local Notation fr_set := (StateInv.fr_set Σ).
  Local Notation frb_set := (StateInv.frb_set Σ).
  Local Notation fr_upd1 := (StateInv.fr_upd1 Σ).
  Local Notation frb_upd1 := (StateInv.frb_upd1 Σ).

  (** ** The keys, and the hypotheses asked at them *)
  Variable kp : K -> bool.

  (** Operations some body performs at [k]. *)
  Definition UsedAt (k : K) (a : Op Σ) : Prop := exists c, OpAt Σ k a (cbody c).

  Hypothesis HwbK : forall k a t c, kp k = true -> OpAt Σ k a (cbody c) -> WellBehaved (Σ := Σ) a t.
  Hypothesis HUIK : forall k (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ) c,
    kp k = true -> OpAt Σ k a (cbody c) ->
    run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HRIK : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : S -> S), kp k = true ->
    CoPairD k a b -> ta <> tb -> yields (Σ := Σ) a ta g ->
    forall x, After (CoPairD k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).

  Lemma hwb_at k : kp k = true -> forall a t, UsedAt k a -> WellBehaved (Σ := Σ) a t.
  Proof. intros Hk a t (c & H); exact (HwbK k a t c Hk H). Qed.

  Lemma hui_at k : kp k = true -> forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    UsedAt k a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Proof. intros Hk a t s1 s2 s1' s2' g1 g2 o1 o2 (c & H); exact (HUIK k a t s1 s2 s1' s2' g1 g2 o1 o2 c Hk H). Qed.

  (** ** The invariant *)
  Definition INVL (γ : State) : Prop :=
    forall k b, kp k = true -> binds γ k = Some b -> BindInv γ k b.

  (** On one binding, a dependent's items come after the provider's: the
      provider operates on its provision only while Loading, when nobody
      resolves it ([LoadFree]), and every installed fiber declaring the key
      resolves its binding ([RecoveryDep.resolves_bound]). *)
  Definition OrdInv (γ : State) : Prop :=
    forall x fx y fy k p ta ga tb gb,
      x <> y -> fibers γ x = Some fx -> fibers γ y = Some fy ->
      In (k, p, ta, ga) (uacc fx) -> In (k, p, tb, gb) (uacc fy) ->
      In k (cdeps (fcomp fx)) -> In k (cprovs (fcomp fy)) -> tb < ta.

  Record SInvL (γ : State) : Prop := {
    sl_c : WP γ;
    sl_gf : forall m f, fibers γ m = Some f -> GF γ f;
    sl_inv : INVL γ;
    sl_ord : OrdInv γ
  }.

  Lemma sinvw_sinvl (γ : State) : SInvW K_eq_dec Σ prog γ -> OrdInv γ -> SInvL γ.
  Proof.
    intros SI O; split; [exact (sw_c _ _ _ _ SI) | exact (sw_gf _ _ _ _ SI) | | exact O].
    intros k b _ Hb; exact (sw_inv _ _ _ _ SI k b Hb).
  Qed.

  Lemma ord_frame (γ γ' : State) : FR γ γ' -> OrdInv γ -> OrdInv γ'.
  Proof.
    intros F O x fx' y fy' k p ta ga tb gb Hxy Hx Hy Ix Iy Dx Py.
    destruct (F x fx' Hx) as [E|(fx & pre & Hx0 & Ex & E)]; [rewrite E in Ix; destruct Ix|].
    destruct (F y fy' Hy) as [E'|(fy & pre' & Hy0 & Ey & E')]; [rewrite E' in Iy; destruct Iy|].
    apply (O x fx y fy k p ta ga tb gb Hxy Hx0 Hy0).
    - rewrite E; apply in_or_app; right; exact Ix.
    - rewrite E'; apply in_or_app; right; exact Iy.
    - rewrite Ex; exact Dx.
    - rewrite Ey; exact Py.
  Qed.

  Lemma pend_used_l γ k p L : SInvL γ -> PendList γ k p L -> AllP (UsedAt k) L.
  Proof.
    intros SI [_ HL] [a t] I; cbn.
    apply HL in I as [(m & fm & g & Hm & I) O].
    destruct (proj2 (sl_gf _ SI m fm Hm) k p t g I) as (a1 & O1 & Hat & _).
    rewrite O in O1; injection O1 as <-.
    exists (fcomp fm); exact Hat.
  Qed.

  Lemma sinvl_init : SInvL (@init K Σ C).
  Proof.
    split; [split; [exact (wf_init K_eq_dec Σ prog) | exact (prov_init Σ prog)] | intros m f H; discriminate | |].
    - intros k b _ H; discriminate.
    - intros x fx; discriminate.
  Qed.

  Lemma sinvl_prov (γ : State) : SInvL γ -> Prov Σ prog γ.
  Proof. intros SI; exact (proj2 (sl_c _ SI)). Qed.

  Lemma sinvl_wf (γ : State) : SInvL γ -> WF γ.
  Proof. intros SI; exact (proj1 (sl_c _ SI)). Qed.

  Lemma uacc_bound_l (γ : State) m f k p t g :
    SInvL γ -> fibers γ m = Some f -> In (k, p, t, g) (uacc f) -> p < next γ /\ t < next γ.
  Proof.
    intros SI Hm I; unfold uacc in I; apply in_uops in I.
    destruct (proj2 (pv_fib Σ prog γ (sinvl_prov γ SI) m f Hm) k p t g I) as (Hp & Ht & _).
    auto.
  Qed.

  Lemma item_lt_l (γ : State) k p t : SInvL γ -> Item γ k p t -> t < next γ.
  Proof. intros SI (m & fm & g & Hm & Hin); exact (proj2 (uacc_bound_l γ m fm k p t g SI Hm Hin)). Qed.

  Lemma item_pid_lt_l (γ : State) k p t : SInvL γ -> Item γ k p t -> p < next γ.
  Proof. intros SI (m & fm & g & Hm & Hin); exact (proj1 (uacc_bound_l γ m fm k p t g SI Hm Hin)). Qed.

  Lemma item_op_l (γ : State) m fm k p t g : SInvL γ -> fibers γ m = Some fm -> In (k, p, t, g) (uacc fm) ->
    exists a, oplog γ t = Some a /\ OpAt Σ k a (cbody (fcomp fm)).
  Proof.
    intros SI Hm Hin.
    destruct (proj2 (sl_gf _ SI m fm Hm) k p t g Hin) as (a & Ha & Hop & _).
    exists a; split; [exact Ha | exact Hop].
  Qed.

  Lemma item_unique_l (γ : State) m1 fm1 m2 fm2 k1 p1 g1 k2 p2 g2 t :
    SInvL γ -> fibers γ m1 = Some fm1 -> fibers γ m2 = Some fm2 ->
    In (k1, p1, t, g1) (uacc fm1) -> In (k2, p2, t, g2) (uacc fm2) ->
    m1 = m2 /\ k1 = k2 /\ p1 = p2.
  Proof.
    intros SI H1 H2 I1 I2.
    destruct (Nat.eq_dec m1 m2) as [<-|Hne].
    - rewrite H1 in H2; injection H2 as <-.
      pose proof (sorted_gt_unique _ _ _ (proj1 (sl_gf _ SI m1 fm1 H1)) I1 I2 eq_refl) as E.
      injection E; auto.
    - exfalso; unfold uacc in I1, I2; apply in_uops in I1, I2.
      exact (pv_tok Σ prog γ (sinvl_prov γ SI) m1 m2 fm1 fm2 k1 p1 g1 k2 p2 g2 t Hne H1 H2 I1 I2).
  Qed.

  Lemma tok_owner_l (γ : State) n f k p t g k1 p1 :
    SInvL γ -> fibers γ n = Some f -> In (k, p, t, g) (uacc f) -> Item γ k1 p1 t ->
    k1 = k /\ p1 = p.
  Proof.
    intros SI Hn I (m & fm & g1 & Hm & I1).
    destruct (item_unique_l γ m fm n f k1 p1 g1 k p g t SI Hm Hn I1 I) as (_ & -> & ->); auto.
  Qed.

  Lemma tokOwner_spec_l (γ : State) m f k p t g :
    SInvL γ -> fibers γ m = Some f -> In (k, p, t, g) (uacc f) -> tokOwner γ t = Some m.
  Proof.
    intros SI Hm I.
    destruct (tokOwner γ t) as [m'|] eqn:E; unfold tokOwner in E.
    - apply find_some in E as [Hin Hp]; cbv beta in Hp.
      destruct (fibers γ m') as [f'|] eqn:Hm'; [|discriminate].
      apply existsb_exists in Hp as ([[[k' p'] t'] g'] & I' & Et); apply Nat.eqb_eq in Et; cbn in Et; subst t'.
      destruct (item_unique_l γ m' f' m f k' p' g' k p g t SI Hm' Hm I' I) as (-> & _); reflexivity.
    - exfalso.
      assert (Hs : In m (seq 0 (next γ))).
      { apply in_seq; pose proof (wf_names K_eq_dec Σ prog γ (sinvl_wf γ SI) m f Hm); lia. }
      pose proof (find_none _ _ E m Hs) as Hn; cbv beta in Hn; rewrite Hm in Hn.
      assert (Hx : existsb (fun x => Nat.eqb (itok x) t) (uacc f) = true).
      { apply existsb_exists; exists (k, p, t, g); split; [exact I | apply Nat.eqb_refl]. }
      congruence.
  Qed.

  Lemma copair_fibers_l (γ : State) m fm m' fm' k a b :
    SInvL γ -> m <> m' -> fibers γ m = Some fm -> fibers γ m' = Some fm' ->
    OpAt Σ k a (cbody (fcomp fm)) -> OpAt Σ k b (cbody (fcomp fm')) -> CoPair k a b.
  Proof. intros SI; exact (copair_wf K_eq_dec Σ prog γ m fm m' fm' k a b (sinvl_wf γ SI)). Qed.

  Lemma pend_cross_l (γ : State) k p L :
    SInvL γ -> PendList γ k p L -> Cross (CoPair k) (tokOwner γ) L.
  Proof.
    intros SI [Hs HL] [a t] [b u] Hx Hy Hne; cbn in Hne |- *.
    apply HL in Hx as [(m & fm & g & Hm & Ix) Ha]; apply HL in Hy as [(m' & fm' & g' & Hm' & Iy) Hb].
    rewrite (tokOwner_spec_l γ m fm k p t g SI Hm Ix), (tokOwner_spec_l γ m' fm' k p u g' SI Hm' Iy) in Hne.
    destruct (item_op_l γ m fm k p t g SI Hm Ix) as (a' & Ha' & Hopa).
    destruct (item_op_l γ m' fm' k p u g' SI Hm' Iy) as (b' & Hb' & Hopb).
    rewrite Ha in Ha'; injection Ha' as <-; rewrite Hb in Hb'; injection Hb' as <-.
    apply (copair_fibers_l γ m fm m' fm' k a b SI); auto; congruence.
  Qed.

  (** Two items of different fibers on one binding, the earlier first: a
      [CoPairD] pair. *)
  Lemma pend_crossD (γ : State) k p L :
    SInvL γ -> PendList γ k p L ->
    forall a t b u, In (a, t) L -> In (b, u) L -> t < u -> tokOwner γ t <> tokOwner γ u -> CoPairD k a b.
  Proof.
    intros SI [Hs HL] a t b u Hx Hy Hlt Hne.
    apply HL in Hx as [(m & fm & g & Hm & Ix) Ha]; apply HL in Hy as [(m' & fm' & g' & Hm' & Iy) Hb].
    rewrite (tokOwner_spec_l γ m fm k p t g SI Hm Ix), (tokOwner_spec_l γ m' fm' k p u g' SI Hm' Iy) in Hne.
    assert (Hmm : m <> m') by congruence.
    destruct (item_op_l γ m fm k p t g SI Hm Ix) as (a' & Ha' & Hopa).
    destruct (item_op_l γ m' fm' k p u g' SI Hm' Iy) as (b' & Hb' & Hopb).
    rewrite Ha in Ha'; injection Ha' as <-; rewrite Hb in Hb'; injection Hb' as <-.
    exists (fcomp fm), (fcomp fm'); split; [exact Hopa|]; split; [exact Hopb|]; split.
    - pose proof (wf_disjoint K_eq_dec Σ prog γ (sinvl_wf γ SI) m m' fm fm' Hmm Hm Hm') as D.
      exact (disjoint_overlaps K_eq_dec _ _ D).
    - intros [Dk Pk].
      pose proof (sl_ord _ SI m fm m' fm' k p t g u g' Hmm Hm Hm' Ix Iy Dk Pk); lia.
  Qed.

  Lemma gf_one_l (γ γ' : State) m f f' pre :
    SInvL γ -> fibers γ m = Some f -> fcomp f = fcomp f' -> uacc f = pre ++ uacc f' ->
    (forall t, t < next γ -> oplog γ' t = oplog γ t) -> GF γ' f'.
  Proof.
    intros SI Hm Hc E Ho.
    destruct (sl_gf _ SI m f Hm) as [Hs Hi]; split.
    - rewrite E in Hs; exact (sorted_suffix pre _ Hs).
    - intros k p t g I.
      assert (I0 : In (k, p, t, g) (uacc f)) by (rewrite E; apply in_or_app; right; exact I).
      destruct (Hi k p t g I0) as (a & Ha & Hop & Hr).
      exists a; split; [rewrite Ho; [exact Ha | exact (proj2 (uacc_bound_l γ m f k p t g SI Hm I0))]|].
      rewrite <- Hc; split; [exact Hop | exact Hr].
  Qed.

  Lemma gf_frame_l (γ γ' : State) :
    SInvL γ -> FR γ γ' -> (forall t, t < next γ -> oplog γ' t = oplog γ t) ->
    forall m f', fibers γ' m = Some f' -> GF γ' f'.
  Proof.
    intros SI F Ho m f' H.
    destruct (F m f' H) as [E|(f & pre & Hf & Hc & E)];
      [exact (gf_nil γ' f' E) | exact (gf_one_l γ γ' m f f' pre SI Hf Hc E Ho)].
  Qed.

  Lemma inv_keep_l (γ γ' : State) k b :
    SInvL γ -> kp k = true -> binds γ k = Some b ->
    (forall p, p < next γ -> inilog γ' p = inilog γ p) ->
    (forall t, t < next γ -> oplog γ' t = oplog γ t) ->
    (forall t, Item γ' k (pid b) t <-> Item γ k (pid b) t) ->
    BindInv γ' k b.
  Proof.
    intros SI Hk Hb Hil Hol HI.
    destruct (sl_inv _ SI k b Hk Hb) as (s0 & L & s & Hi & [Hs HL] & R & E).
    exists s0, L, s; split.
    { rewrite Hil; [exact Hi | exact (wf_pids K_eq_dec Σ prog γ (sinvl_wf γ SI) k b Hb)]. }
    split; [|split; [exact R | exact E]].
    split; [exact Hs|]; intros a t; rewrite HL, HI.
    split; intros [I O]; split; auto.
    - rewrite Hol; [exact O | exact (item_lt_l γ k (pid b) t SI I)].
    - rewrite Hol in O; [exact O | exact (item_lt_l γ k (pid b) t SI I)].
  Qed.

  Lemma inv_frame_l (γ γ' : State) :
    SInvL γ -> (forall k b, binds γ' k = Some b -> binds γ k = Some b) ->
    (forall p, p < next γ -> inilog γ' p = inilog γ p) ->
    (forall t, t < next γ -> oplog γ' t = oplog γ t) ->
    (forall k b t, binds γ' k = Some b -> (Item γ' k (pid b) t <-> Item γ k (pid b) t)) ->
    INVL γ'.
  Proof.
    intros SI HB Hil Hol HI k b Hk Hb.
    exact (inv_keep_l γ γ' k b SI Hk (HB k b Hb) Hil Hol (fun t => HI k b t Hb)).
  Qed.

  Lemma sinvl_frame (γ γ' : State) :
    SInvL γ -> WP γ' -> FR γ γ' -> FRB γ γ' ->
    (forall k b, binds γ' k = Some b -> binds γ k = Some b) ->
    inilog γ' = inilog γ -> oplog γ' = oplog γ -> SInvL γ'.
  Proof.
    intros SI CI F FB HB Hil Hol; split; [exact CI | | | exact (ord_frame γ γ' F (sl_ord _ SI))].
    - apply (gf_frame_l γ γ' SI F); intros t _; rewrite Hol; reflexivity.
    - apply (inv_frame_l γ γ' SI HB); [intros p _; rewrite Hil; reflexivity
                                     | intros t _; rewrite Hol; reflexivity|].
      intros k b t _; split; [apply item_back; exact F | apply item_fwd; exact FB].
  Qed.

  Lemma sinvl_relife (γ γ1 : State) n f (l : Life) :
    SInvL γ -> WP (set_life Σ γ1 n f l) ->
    fibers γ1 = fibers γ -> binds γ1 = binds γ -> inilog γ1 = inilog γ -> oplog γ1 = oplog γ ->
    fibers γ n = Some f ->
    (uops (acc_of l) = [] /\ uacc f = [] \/ uops (acc_of l) = uacc f) ->
    SInvL (set_life Σ γ1 n f l).
  Proof.
    intros SI CI Ef Eb Ei Eo Hn H.
    apply (sinvl_frame γ); [exact SI | exact CI | | | | exact Ei | exact Eo].
    - unfold set_life; apply (fr_set γ γ1 n f); [exact Ef | exact Hn | reflexivity|].
      destruct H as [[H _]|H]; [left; exact H | right; exists []; exact (eq_sym H)].
    - unfold set_life; apply (frb_set γ γ1 n f); [exact Ef | exact Hn|].
      destruct H as [[_ H]|H]; [left; exact H | right; exact H].
    - intros k b Hb; rewrite <- Eb; exact Hb.
  Qed.

  (** A new item keeps [OrdInv]: if it is the provider's, nobody else
      declaring the key is installed ([LoadFree]), so nobody holds an item
      on the binding. *)
  Lemma ord_op (γ : State) n f k a κ acc w b s' g o :
    SInvL γ -> LoadFree γ ->
    fibers γ n = Some f -> life f = Loading Σ (POp k a κ) acc w -> binds γ k = Some b ->
    OrdInv (set_life Σ (bump Σ (log_op Σ (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k
                (Some (mkBinding Σ (pid b) (owner b) s')))) (next γ) a)) n f
                (Loading Σ (κ o) (UOp Σ k (pid b) (next γ) g :: acc) w)).
  Proof.
    intros SI LF Hn Hl Hb x fx' y fy' k1 p1 ta ga tb gb Hxy Hx Hy Ix Iy Dx Py.
    pose proof (sinvl_wf γ SI) as W.
    assert (Hu : uacc f = uops acc) by (unfold uacc; rewrite Hl; reflexivity).
    assert (Hfib : forall m fm, fibers (set_life Σ (bump Σ (log_op Σ (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k
                (Some (mkBinding Σ (pid b) (owner b) s')))) (next γ) a)) n f
                (Loading Σ (κ o) (UOp Σ k (pid b) (next γ) g :: acc) w)) m = Some fm ->
              (m = n /\ fcomp fm = fcomp f /\ uacc fm = (k, pid b, next γ, g) :: uacc f) \/
              (m <> n /\ fibers γ m = Some fm)).
    { intros m fm Hm; unfold set_life, set_fiber, with_fibers, fupd in Hm; cbn in Hm.
      destruct (Nat.eqb_spec m n) as [->|Hne]; [left | right; auto].
      injection Hm as <-; split; [reflexivity|]; split; [reflexivity|].
      unfold uacc; cbn; rewrite <- Hu; reflexivity. }
    destruct (Hfib x fx' Hx) as [(-> & Ecx & Eux)|(Hxn & Hx0)];
      destruct (Hfib y fy' Hy) as [(-> & Ecy & Euy)|(Hyn & Hy0)].
    - contradiction.
    - rewrite Eux in Ix; rewrite Ecx in Dx; destruct Ix as [E|Ix].
      + injection E as <- <- <- <-.
        exact (proj2 (uacc_bound_l γ y fy' _ _ tb gb SI Hy0 Iy)).
      + exact (sl_ord _ SI n f y fy' k1 p1 ta ga tb gb Hxy Hn Hy0 Ix Iy Dx Py).
    - rewrite Euy in Iy; rewrite Ecy in Py; destruct Iy as [E|Iy].
      + injection E as <- <- <- <-; exfalso.
        destruct (RecoveryDep.owner_unique K_eq_dec Σ prog γ n f k b W Hn Py Hb) as [_ Hpu].
        rewrite Hl in Hpu.
        assert (Hi : is_installed Σ (life fx') = true).
        { apply (RecoveryDep.acc_installed Σ _ (UOp Σ k (pid b) ta ga)); apply in_uops; exact Ix. }
        exact (LF n f _ acc w k (pid b) x fx' Hn Hl Hpu Hxn Hx0
                 (RecoveryDep.resolves_bound K_eq_dec Σ prog γ x fx' k b W Hx0 Hi Dx Hb)).
      + exact (sl_ord _ SI x fx' n f k1 p1 ta ga tb gb Hxy Hx0 Hn Ix Iy Dx Py).
    - exact (sl_ord _ SI x fx' y fy' k1 p1 ta ga tb gb Hxy Hx0 Hy0 Ix Iy Dx Py).
  Qed.

  Lemma sinvl_op (γ : State) n f k a κ acc w b s' g o :
    SInvL γ -> LoadFree γ ->
    fibers γ n = Some f -> life f = Loading Σ (POp k a κ) acc w ->
    binds γ k = Some b -> run a (next γ) (bst b) = Some (s', g, o) ->
    let γ' := set_life Σ (bump Σ (log_op Σ (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k
                (Some (mkBinding Σ (pid b) (owner b) s')))) (next γ) a)) n f
                (Loading Σ (κ o) (UOp Σ k (pid b) (next γ) g :: acc) w) in
    WP γ' -> SInvL γ'.
  Proof.
    intros SI LF Hn Hl Hb Hr γ' CI.
    pose proof (ord_op γ n f k a κ acc w b s' g o SI LF Hn Hl Hb) as Hord.
    set (γ1 := bump Σ (log_op Σ (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k
                (Some (mkBinding Σ (pid b) (owner b) s')))) (next γ) a)) in γ'.
    assert (Hu : uacc f = uops acc) by (unfold uacc; rewrite Hl; reflexivity).
    assert (Hop : forall t, oplog γ' t = if Nat.eqb t (next γ) then Some a else oplog γ t)
      by (intros t; reflexivity).
    assert (Hol : forall t, t < next γ -> oplog γ' t = oplog γ t).
    { intros t Ht; rewrite Hop, (proj2 (Nat.eqb_neq t (next γ))); [reflexivity | lia]. }
    assert (Hit : forall k1 p1 t1, Item γ' k1 p1 t1 <->
              Item γ k1 p1 t1 \/ (k1 = k /\ p1 = pid b /\ t1 = next γ)).
    { intros k1 p1 t1; unfold γ'.
      rewrite (item_relife γ γ1 n f _ k1 p1 t1 eq_refl Hn), (item_split γ n f k1 p1 t1 Hn), Hu.
      cbn [acc_of uops]; split.
      - intros [(g' & [E|I])|R].
        + injection E as E1 E2 E3 _; right; auto.
        + left; left; exists g'; exact I.
        + left; right; exact R.
      - intros [[(g' & I)|R]|(-> & -> & ->)].
        + left; exists g'; right; exact I.
        + right; exact R.
        + left; exists g; left; reflexivity. }
    assert (Hsub : Sub Σ (POp k a κ) (cbody (fcomp f)))
      by exact (proj1 (pv_fib Σ prog γ (sinvl_prov γ SI) n f Hn) _ _ _ Hl).
    split; [exact CI | | | exact Hord].
    - (* per-fiber *)
      intros m fm Hm; unfold γ', set_life, set_fiber, with_fibers, fupd in Hm; cbn in Hm.
      destruct (Nat.eqb_spec m n) as [->|Hne].
      + injection Hm as <-.
        destruct (sl_gf _ SI n f Hn) as [Hs Hi]; rewrite Hu in Hs, Hi.
        unfold GF, uacc; cbn [life acc_of uops fcomp Calculus.comp]; split.
        * cbn [map]; constructor; [exact Hs|].
          rewrite Forall_forall; intros x Hx; apply in_map_iff in Hx as ((((k1, p1), t1), g1) & <- & Hx).
          assert (Hx' : In (k1, p1, t1, g1) (uacc f)) by (rewrite Hu; exact Hx).
          unfold itok; cbn; exact (proj2 (uacc_bound_l γ n f k1 p1 t1 g1 SI Hn Hx')).
        * intros k1 p1 t1 g1 [E|I].
          -- injection E as <- <- <- <-; exists a; split; [rewrite Hop, Nat.eqb_refl; reflexivity|].
             split; [exact (Sub_OpAt Σ k a _ _ Hsub (at_here Σ k a κ)) | exists (bst b), s', o; exact Hr].
          -- destruct (Hi k1 p1 t1 g1 I) as (a1 & Ha1 & Hr1).
             exists a1; split; [|exact Hr1].
             assert (I' : In (k1, p1, t1, g1) (uacc f)) by (rewrite Hu; exact I).
             rewrite Hol; [exact Ha1 | exact (proj2 (uacc_bound_l γ n f k1 p1 t1 g1 SI Hn I'))].
      + exact (gf_one_l γ γ' m fm fm [] SI Hm eq_refl eq_refl Hol).
    - (* bindings *)
      intros k' b' Hk' Hb'; unfold γ', γ1 in Hb'; cbn in Hb'; unfold bupd, keqb in Hb'.
      destruct (K_eq_dec k' k) as [->|Hne].
      + injection Hb' as <-.
        destruct (sl_inv _ SI k b Hk' Hb) as (s0 & L & s & Hi & [Hs HL] & R & Eq).
        pose proof (wb_respects a (next γ) (HwbK k a (next γ) _ Hk' (Sub_OpAt Σ k a _ _ Hsub (at_here Σ k a κ))) (bst b) s Eq) as Hres.
        rewrite Hr in Hres.
        destruct (run a (next γ) s) as [[[s2 g2] o2]|] eqn:Hr2; [|destruct Hres].
        destruct Hres as (Es & _ & _).
        exists s0, (L ++ [(a, next γ)]), s2; cbn [pid bst Calculus.pid Calculus.bst].
        split; [exact Hi|]; split; [split|split].
        * rewrite map_app; cbn; apply ss_snoc; [exact Hs|].
          intros y Hy; apply in_map_iff in Hy as ([a' t'] & <- & Hy); apply HL in Hy as [Hy _].
          exact (item_lt_l γ k (pid b) t' SI Hy).
        * intros a' t'; rewrite in_app_iff, Hit, Hop; cbn [In]; split.
          -- intros [I|[E|[]]].
             ++ apply HL in I as [I O]; split; [left; exact I|].
                rewrite (proj2 (Nat.eqb_neq t' (next γ))); [exact O|].
                pose proof (item_lt_l γ k (pid b) t' SI I); lia.
             ++ injection E as <- <-; split; [right; auto | rewrite Nat.eqb_refl; reflexivity].
          -- intros [[I|(_ & _ & ->)] O].
             ++ left; apply HL; split; [exact I|].
                rewrite (proj2 (Nat.eqb_neq t' (next γ))) in O; [exact O|].
                pose proof (item_lt_l γ k (pid b) t' SI I); lia.
             ++ right; left; rewrite Nat.eqb_refl in O; injection O as ->; reflexivity.
        * apply replay_app; exists s; split; [exact R|].
          econstructor; [exact Hr2 | constructor].
        * exact Es.
      + apply (inv_keep_l γ γ' k' b' SI Hk' Hb'); [intros p _; reflexivity | exact Hol|].
        intros t; rewrite Hit; split; [intros [I|(E & _)]; [exact I | congruence] | intros I; left; exact I].
  Qed.

  Lemma sinvl_provide (γ : State) n f k s P' P acc w :
    SInvL γ ->
    fibers γ n = Some f -> life f = Loading Σ P acc w -> binds γ k = None ->
    let γ' := set_life Σ (bump Σ (log_ini Σ (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k
                (Some (mkBinding Σ (next γ) n s)))) (next γ) s)) n f
                (Loading Σ P' (UProv Σ k (next γ) :: acc) w) in
    WP γ' -> SInvL γ'.
  Proof.
    intros SI Hn Hl Hb γ' CI.
    assert (Hu : uacc f = uops acc) by (unfold uacc; rewrite Hl; reflexivity).
    assert (F : FR γ γ').
    { unfold γ', set_life; apply (fr_set γ _ n f); [reflexivity | exact Hn | reflexivity|].
      right; exists []; rewrite Hu; reflexivity. }
    assert (FB : FRB γ γ').
    { unfold γ', set_life; apply (frb_set γ _ n f); [reflexivity | exact Hn|].
      right; rewrite Hu; reflexivity. }
    assert (HI : forall k1 p1 t1, Item γ' k1 p1 t1 <-> Item γ k1 p1 t1)
      by (intros; split; [apply item_back; exact F | apply item_fwd; exact FB]).
    split; [exact CI | apply (gf_frame_l γ γ' SI F); intros; reflexivity | | exact (ord_frame γ γ' F (sl_ord _ SI))].
    intros k' b' Hk' Hb'; unfold γ' in Hb'; cbn in Hb'; unfold bupd, keqb in Hb'.
    destruct (K_eq_dec k' k) as [->|Hne].
    - injection Hb' as <-; exists s, [], s; cbn [pid bst Calculus.pid Calculus.bst].
      split; [unfold γ'; cbn; rewrite Nat.eqb_refl; reflexivity|].
      split; [split; [constructor|]|split; [constructor | reflexivity]].
      intros a t; split; [intros []|]; intros [I _]; rewrite HI in I.
      pose proof (item_pid_lt_l γ k (next γ) t SI I); lia.
    - apply (inv_keep_l γ γ' k' b' SI Hk' Hb'); [|intros; reflexivity | intros; apply HI].
      intros p Hp; unfold γ'; cbn; rewrite (proj2 (Nat.eqb_neq p (next γ))); [reflexivity | lia].
  Qed.

  Lemma item_pop_l (γ γ1 : State) n f k p t g acc w z :
    SInvL γ -> fibers γ1 = fibers γ -> fibers γ n = Some f ->
    life f = Unloading Σ (UOp Σ k p t g :: acc) w z ->
    forall k1 p1 t1, Item (set_life Σ γ1 n f (Unloading Σ acc w z)) k1 p1 t1 <->
                     Item γ k1 p1 t1 /\ t1 <> t.
  Proof.
    intros SI E Hn Hl k1 p1 t1.
    assert (Hu : uacc f = (k, p, t, g) :: uops acc) by (unfold uacc; rewrite Hl; reflexivity).
    pose proof (proj1 (sl_gf _ SI n f Hn)) as Hs; rewrite Hu in Hs.
    rewrite (item_relife γ γ1 n f _ k1 p1 t1 E Hn), (item_split γ n f k1 p1 t1 Hn), Hu.
    cbn [acc_of]; split.
    - intros [(g' & I)|R].
      + split; [left; exists g'; right; exact I|].
        pose proof (sorted_head_max _ _ _ Hs I) as Ht; unfold itok in Ht; cbn in Ht; lia.
      + split; [right; exact R|]; intros ->.
        destruct R as (m & fm & g' & Hne & Hm & I).
        assert (Ix : In (k, p, t, g) (uacc f)) by (rewrite Hu; left; reflexivity).
        destruct (item_unique_l γ m fm n f k1 p1 g' k p g t SI Hm Hn I Ix) as (E1 & _); contradiction.
    - intros [[(g' & [Ex|I])|R] Hne].
      + injection Ex as _ _ E3 _; congruence.
      + left; exists g'; exact I.
      + right; exact R.
  Qed.

  Lemma gf_pop_l (γ γ1 : State) n f k p t g acc w z :
    SInvL γ -> fibers γ1 = fibers γ -> oplog γ1 = oplog γ -> fibers γ n = Some f ->
    life f = Unloading Σ (UOp Σ k p t g :: acc) w z ->
    forall m fm, fibers (set_life Σ γ1 n f (Unloading Σ acc w z)) m = Some fm ->
      GF (set_life Σ γ1 n f (Unloading Σ acc w z)) fm.
  Proof.
    intros SI E Eo Hn Hl.
    apply (gf_frame_l γ _ SI); [|intros t' _; cbn; rewrite Eo; reflexivity].
    unfold set_life; apply (fr_set γ γ1 n f); [exact E | exact Hn | reflexivity|].
    right; exists [(k, p, t, g)]; unfold uacc; rewrite Hl; reflexivity.
  Qed.

  Lemma sinvl_pop_hit (γ : State) n f k t g acc w z b :
    SInvL γ ->
    fibers γ n = Some f -> life f = Unloading Σ (UOp Σ k (pid b) t g :: acc) w z ->
    binds γ k = Some b ->
    let γ' := set_life Σ (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k
                (Some (mkBinding Σ (pid b) (owner b) (g (bst b)))))) n f (Unloading Σ acc w z) in
    WP γ' -> SInvL γ'.
  Proof.
    intros SI Hn Hl Hb γ' CI.
    pose proof (item_pop_l γ (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k
      (Some (mkBinding Σ (pid b) (owner b) (g (bst b)))))) n f k (pid b) t g acc w z SI eq_refl Hn Hl) as Hit.
    assert (Hu : uacc f = (k, pid b, t, g) :: uops acc) by (unfold uacc; rewrite Hl; reflexivity).
    assert (Ix : In (k, pid b, t, g) (uacc f)) by (rewrite Hu; left; reflexivity).
    assert (Fp : FR γ γ').
    { unfold γ', set_life; apply (fr_set γ _ n f); [reflexivity | exact Hn | reflexivity|].
      right; exists [(k, pid b, t, g)]; unfold uacc; rewrite Hl; reflexivity. }
    split; [exact CI | exact (gf_pop_l γ _ n f k (pid b) t g acc w z SI eq_refl eq_refl Hn Hl) | | exact (ord_frame γ γ' Fp (sl_ord _ SI))].
    intros k' b' Hk' Hb'; unfold γ' in Hb'; cbn in Hb'; unfold bupd, keqb in Hb'.
    destruct (K_eq_dec k' k) as [->|Hne].
    - injection Hb' as <-.
      destruct (sl_inv _ SI k b Hk' Hb) as (s0 & L & s & Hi & [Hs HL] & R & Eq).
      destruct (proj2 (sl_gf _ SI n f Hn) k (pid b) t g Ix) as (a & Ha & Hop & sx & sx' & ox & Hx).
      assert (IL : In (a, t) L) by (apply HL; split; [exists n, f, g; auto | exact Ha]).
      apply in_split in IL as (l1 & l2 & EL).
      pose proof (ss_lt_nodup _ Hs) as ND.
      pose proof (pend_cross_l γ k (pid b) L SI (conj Hs HL)) as CR.
      pose proof Hs as Hs'; rewrite EL, map_app in Hs'; cbn [map] in Hs'.
      rewrite EL, map_app in ND; cbn [map] in ND.
      pose proof (NoDup_remove_2 _ _ _ ND) as NT.
      pose proof (tokOwner_spec_l γ n f k (pid b) t g SI Hn Ix) as Htn.
      pose proof (proj1 (sl_gf _ SI n f Hn)) as Hsf; rewrite Hu in Hsf.
      assert (Hl2 : forall b0 tb, In (b0, tb) l2 -> CoPairD k a b0 /\ tb <> t).
      { intros b0 tb Hin.
        assert (Htb : tb <> t) by (intros ->; apply NT; apply in_or_app; right; exact (in_map snd _ _ Hin)).
        split; [|exact Htb].
        assert (InL : In (b0, tb) L) by (rewrite EL; apply in_or_app; right; right; exact Hin).
        assert (InA : In (a, t) L) by (rewrite EL; apply in_or_app; right; left; reflexivity).
        pose proof (ss_mid _ _ _ _ Hs' (in_map snd _ _ Hin)) as Hlt; cbn in Hlt.
        apply (pend_crossD γ k (pid b) L SI (conj Hs HL) a t b0 tb InA InL Hlt); rewrite Htn; intros Eo.
        apply HL in InL as [(m & fm & g' & Hm & I') _].
        rewrite (tokOwner_spec_l γ m fm k (pid b) tb g' SI Hm I') in Eo; injection Eo as Emn; subst m.
        rewrite Hn in Hm; injection Hm as <-.
        rewrite Hu in I'; destruct I' as [E'|I'].
        - injection E' as E3 _; exact (Htb (eq_sym E3)).
        - pose proof (sorted_head_max _ _ _ Hsf I') as Hlt'; unfold itok in Hlt'; cbn in Hlt'; lia. }
      rewrite EL in R.
      destruct (replay_remove_on (CoPairD k) (UsedAt k) (hwb_at k Hk') (hui_at k Hk') (fun a0 b0 ta tb g0 => HRIK k a0 b0 ta tb g0 Hk') a t g l1 l2 s0 s
                  (eq_ind L (AllP (UsedAt k)) (pend_used_l γ k (pid b) L SI (conj Hs HL)) _ EL) Hl2 (ex_intro _ sx (ex_intro _ sx' (ex_intro _ ox Hx))) R)
        as (s' & R' & Es').
      exists s0, (l1 ++ l2), s'; cbn [pid bst Calculus.pid Calculus.bst].
      split; [exact Hi|]; split; [split|split; [exact R'|]].
      + rewrite EL, map_app in Hs; cbn [map] in Hs; rewrite map_app; exact (ss_remove _ _ _ Hs).
      + intros a' t'; unfold γ'; rewrite Hit; split.
        * intros I12.
          assert (IL : In (a', t') L) by
            (rewrite EL; apply in_app_iff in I12 as [I|I]; apply in_or_app; [left | right; right]; exact I).
          apply HL in IL as [I O]; split; [split; [exact I|] | exact O].
          intros ->; apply NT; rewrite <- map_app; exact (in_map snd _ _ I12).
        * intros [[I Hne] O].
          assert (IL : In (a', t') L) by (apply HL; split; [exact I | exact O]).
          rewrite EL in IL; apply in_app_iff in IL as [IL|[E|IL]]; apply in_or_app;
            [left; exact IL | injection E as _ <-; contradiction | right; exact IL].
      + etransitivity; [exact (wb_inv a t (HwbK k a t _ Hk' Hop) sx sx' g ox Hx (bst b) s Eq) | exact Es'].
    - apply (inv_keep_l γ γ' k' b' SI Hk' Hb'); [intros; reflexivity | intros; reflexivity|].
      intros t'; unfold γ'; rewrite Hit; split; [intros [I _]; exact I|].
      intros I; split; [exact I|]; intros ->.
      destruct (tok_owner_l γ n f k (pid b) t g k' (pid b') SI Hn Ix I) as [E _]; contradiction.
  Qed.

  Lemma sinvl_pop_miss (γ : State) n f k p t g acc w z :
    SInvL γ ->
    fibers γ n = Some f -> life f = Unloading Σ (UOp Σ k p t g :: acc) w z ->
    (forall b, binds γ k = Some b -> pid b <> p) ->
    WP (set_life Σ γ n f (Unloading Σ acc w z)) ->
    SInvL (set_life Σ γ n f (Unloading Σ acc w z)).
  Proof.
    intros SI Hn Hl Hm CI.
    pose proof (item_pop_l γ γ n f k p t g acc w z SI eq_refl Hn Hl) as Hit.
    assert (Ix : In (k, p, t, g) (uacc f)) by (unfold uacc; rewrite Hl; left; reflexivity).
    assert (Fp : FR γ (set_life Σ γ n f (Unloading Σ acc w z))).
    { unfold set_life; apply (fr_set γ _ n f); [reflexivity | exact Hn | reflexivity|].
      right; exists [(k, p, t, g)]; unfold uacc; rewrite Hl; reflexivity. }
    split; [exact CI | exact (gf_pop_l γ γ n f k p t g acc w z SI eq_refl eq_refl Hn Hl) | | exact (ord_frame γ _ Fp (sl_ord _ SI))].
    apply (inv_frame_l γ _ SI); [intros k' b' H; exact H | intros; reflexivity | intros; reflexivity|].
    intros k' b' t' Hb'; rewrite Hit; split; [intros [I _]; exact I|].
    intros I; split; [exact I|]; intros ->.
    destruct (tok_owner_l γ n f k p t g k' (pid b') SI Hn Ix I) as [-> E].
    exact (Hm b' Hb' E).
  Qed.

  Local Ltac dif H := match type of H with context [if ?b then _ else _] => destruct b end.

  (** ** Preservation *)
  Theorem sinvl_step (γ γ' : State) ℓ : SInvL γ -> LoadFree γ -> step γ ℓ = Some γ' -> SInvL γ'.
  Proof.
    intros SI LF H.
    assert (CI : WP γ') by (split; [exact (preservation K_eq_dec Σ prog γ γ' ℓ (sinvl_wf γ SI) H)
      | exact (prov_step K_eq_dec Σ prog γ γ' ℓ (sinvl_wf γ SI) (sinvl_prov γ SI) H)]).
    pose proof (sinvl_wf γ SI) as W.
    destruct ℓ as [c|x|x|x|x|x|x|x|x|x|x|x i|x]; cbn [step] in H.
    - (* OInsert *)
      destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      apply (sinvl_frame γ); [exact SI | exact CI | | | intros k b Hb; exact Hb | reflexivity | reflexivity].
      + eapply fr_upd1; [reflexivity | intros f' [= <-]; reflexivity].
      + eapply frb_upd1; [reflexivity|].
        intros f Hf; exfalso; pose proof (wf_names K_eq_dec Σ prog γ W _ f Hf); lia.
    - (* ODispose *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate]; injection H as <-.
      apply (sinvl_frame γ); [exact SI | exact CI | | | intros k b Hb; exact Hb | reflexivity | reflexivity].
      + apply (fr_set γ γ x f); [reflexivity | exact Hx | reflexivity | right; exists []; reflexivity].
      + apply (frb_set γ γ x f); [reflexivity | exact Hx | right; reflexivity].
    - (* OReset *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [[z|]|P acc w|acc w|acc w z] eqn:Hl; try discriminate; injection H as <-.
      apply (sinvl_relife γ); try reflexivity; [exact SI | exact CI | exact Hx|].
      left; split; [reflexivity | unfold uacc; rewrite Hl; reflexivity].
    - (* LBegin *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [[z|]|P acc w|acc w|acc w z] eqn:Hl;
        repeat match type of H with context [match ?e with _ => _ end] => destruct e end;
        try discriminate; injection H as <-.
      apply (sinvl_relife γ); try reflexivity; [exact SI | exact CI | exact Hx|].
      left; split; [reflexivity | unfold uacc; rewrite Hl; reflexivity].
    - (* LStep *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      dif H; [injection H as <- | discriminate].
      assert (Hu : uacc f = uops acc) by (unfold uacc; rewrite Hl; reflexivity).
      revert CI; destruct P as [| |k a κ|k s P'|c P'].
      + cbn [load_step]; intros CI.
        apply (sinvl_relife γ); try reflexivity; [exact SI | exact CI | exact Hx | right; exact (eq_sym Hu)].
      + cbn [load_step]; intros CI.
        apply (sinvl_relife γ); try reflexivity; [exact SI | exact CI | exact Hx | right; exact (eq_sym Hu)].
      + rewrite (load_step_op K_eq_dec Σ prog γ x f k a κ acc w).
        destruct (op_binding K_eq_dec Σ prog γ x f k w) as [b|] eqn:Hob.
        * destruct (run a (next γ) (bst b)) as [[[s' g] o]|] eqn:Hr; intros CI.
          -- exact (sinvl_op γ x f k a κ acc w b s' g o SI LF Hx Hl
                      (op_binding_spec K_eq_dec Σ prog γ x f k w b Hob) Hr CI).
          -- apply (sinvl_relife γ); try reflexivity;
               [exact SI | exact CI | exact Hx | right; exact (eq_sym Hu)].
        * intros CI; apply (sinvl_relife γ); try reflexivity;
            [exact SI | exact CI | exact Hx | right; exact (eq_sym Hu)].
      + cbn [load_step].
        destruct (kmem K_eq_dec k (provs Σ (prog (fcomp f)))).
        * destruct (binds γ k) as [b0|] eqn:Hb; intros CI.
          -- apply (sinvl_relife γ); try reflexivity;
               [exact SI | exact CI | exact Hx | right; exact (eq_sym Hu)].
          -- exact (sinvl_provide γ x f k s P' _ acc w SI Hx Hl Hb CI).
        * intros CI; apply (sinvl_relife γ); try reflexivity;
            [exact SI | exact CI | exact Hx | right; exact (eq_sym Hu)].
      + cbn [load_step]; destruct (conflict K_eq_dec Σ prog γ c); intros CI.
        * apply (sinvl_relife γ); try reflexivity; [exact SI | exact CI | exact Hx | right; exact (eq_sym Hu)].
        * apply (sinvl_frame γ); [exact SI | exact CI | | | intros k b Hb; exact Hb | reflexivity | reflexivity].
          -- intros m fm Hm; unfold set_life, set_fiber, bump, with_fibers, fupd in Hm; cbn in Hm.
             destruct (Nat.eqb_spec m x) as [->|Hne].
             ++ injection Hm as <-; right; exists f, []; split; [exact Hx|]; split; [reflexivity|].
                unfold uacc; rewrite Hl; reflexivity.
             ++ destruct (Nat.eqb_spec m (next γ)) as [->|Hne'].
                ** injection Hm as <-; left; reflexivity.
                ** right; exists fm, []; auto.
          -- intros m f0 Hm; right; destruct (Nat.eq_dec m x) as [->|Hne].
             ++ rewrite Hx in Hm; injection Hm as <-.
                exists (mkFiber Σ (fcomp f) (parent f) (disposed f) (Loading Σ P' (USpawn Σ (next γ) :: acc) w)).
                split; [unfold set_life, set_fiber, bump, with_fibers, fupd; cbn; rewrite Nat.eqb_refl; reflexivity|].
                unfold uacc; rewrite Hl; reflexivity.
             ++ exists f0; split; [|reflexivity].
                pose proof (wf_names K_eq_dec Σ prog γ W m f0 Hm) as Hlt.
                unfold set_life, set_fiber, bump, with_fibers, fupd; cbn.
                rewrite (proj2 (Nat.eqb_neq m x) Hne), (proj2 (Nat.eqb_neq m (next γ)) ltac:(lia)); exact Hm.
    - (* LDivert *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      dif H; [discriminate | injection H as <-].
      apply (sinvl_relife γ); try reflexivity; [exact SI | exact CI | exact Hx|].
      right; unfold uacc; rewrite Hl; reflexivity.
    - (* LLeave *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      dif H; [discriminate | injection H as <-].
      apply (sinvl_relife γ); try reflexivity; [exact SI | exact CI | exact Hx|].
      right; unfold uacc; rewrite Hl; reflexivity.
    - (* LUndo *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|[|u acc] w z] eqn:Hl; try discriminate.
      unheld H.
      destruct u as [k p t g|k p|m]; cbn [undo_step] in H.
      + destruct (binds γ k) as [b|] eqn:Hb.
        * destruct (Nat.eqb_spec (pid b) p) as [<-|Hne]; injection H as <-.
          -- exact (sinvl_pop_hit γ x f k t g acc w z b SI Hx Hl Hb CI).
          -- apply (sinvl_pop_miss γ x f k p t g acc w z SI Hx Hl); [|exact CI].
             intros b' Hb'; rewrite Hb in Hb'; injection Hb' as <-; exact Hne.
        * injection H as <-; apply (sinvl_pop_miss γ x f k p t g acc w z SI Hx Hl); [|exact CI].
          intros b' Hb'; rewrite Hb in Hb'; discriminate.
      + dif H; [discriminate|].
        destruct (binds γ k) as [b|] eqn:Hb; [destruct (Nat.eqb_spec (pid b) p)|];
          injection H as <-.
        * apply (sinvl_frame γ); [exact SI | exact CI | | | | reflexivity | reflexivity].
          -- unfold set_life; apply (fr_set γ _ x f); [reflexivity | exact Hx | reflexivity|].
             right; exists []; unfold uacc; rewrite Hl; reflexivity.
          -- unfold set_life; apply (frb_set γ _ x f); [reflexivity | exact Hx|].
             right; unfold uacc; rewrite Hl; reflexivity.
          -- intros k' b' Hb'; cbn in Hb'; unfold bupd, keqb in Hb'.
             destruct (K_eq_dec k' k); [discriminate | exact Hb'].
        * apply (sinvl_relife γ); try reflexivity; [exact SI | exact CI | exact Hx|].
          right; unfold uacc; rewrite Hl; reflexivity.
        * apply (sinvl_relife γ); try reflexivity; [exact SI | exact CI | exact Hx|].
          right; unfold uacc; rewrite Hl; reflexivity.
      + destruct (fibers γ m); [discriminate | injection H as <-].
        apply (sinvl_relife γ); try reflexivity; [exact SI | exact CI | exact Hx|].
        right; unfold uacc; rewrite Hl; reflexivity.
    - (* LRetireChild *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|[|u acc] w z] eqn:Hl; try discriminate.
      destruct u as [k p t g|k p|m]; try discriminate.
      destruct (fibers γ m) as [g|] eqn:Hm; [|discriminate].
      dif H; [discriminate | injection H as <-].
      apply (sinvl_frame γ); [exact SI | exact CI | | | intros k b Hb; exact Hb | reflexivity | reflexivity].
      + apply (fr_set γ γ m g); [reflexivity | exact Hm | reflexivity | right; exists []; reflexivity].
      + apply (frb_set γ γ m g); [reflexivity | exact Hm | right; reflexivity].
    - (* LUnloaded *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|[|u acc] w z] eqn:Hl; try discriminate; injection H as <-.
      apply (sinvl_relife γ); try reflexivity; [exact SI | exact CI | exact Hx|].
      left; split; [reflexivity | unfold uacc; rewrite Hl; reflexivity].
    - (* LRemove *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      dif H; [injection H as <- | discriminate].
      apply (sinvl_frame γ); [exact SI | exact CI | | | intros k b Hb; exact Hb | reflexivity | reflexivity].
      + eapply fr_upd1; [reflexivity | intros f' [=]].
      + eapply frb_upd1; [reflexivity|].
        intros f0 Hf0; rewrite Hx in Hf0; injection Hf0 as <-; unfold uacc; rewrite Hl; reflexivity.
    - (* OReact *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      destruct (nth_error (reacts Σ (prog (fcomp f))) i) as [c|]; [|discriminate].
      destruct (disposed f || conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      apply (sinvl_frame γ); [exact SI | exact CI | | | intros k b Hb; exact Hb | reflexivity | reflexivity].
      + intros m fm Hm; unfold set_life, set_fiber, bump, with_fibers, fupd in Hm; cbn in Hm.
        destruct (Nat.eqb_spec m x) as [->|Hne].
        * injection Hm as <-; right; exists f, []; split; [exact Hx|]; split; [reflexivity|].
          unfold uacc; rewrite Hl; reflexivity.
        * destruct (Nat.eqb_spec m (next γ)) as [->|Hne'].
          -- injection Hm as <-; left; reflexivity.
          -- right; exists fm, []; auto.
      + intros m f0 Hm; right; destruct (Nat.eq_dec m x) as [->|Hne].
        * rewrite Hx in Hm; injection Hm as <-.
          exists (mkFiber Σ (fcomp f) (parent f) (disposed f) (Active Σ (USpawn Σ (next γ) :: acc) w)).
          split; [unfold set_life, set_fiber, bump, with_fibers, fupd; cbn; rewrite Nat.eqb_refl; reflexivity|].
          unfold uacc; rewrite Hl; reflexivity.
        * exists f0; split; [|reflexivity].
          pose proof (wf_names K_eq_dec Σ prog γ W m f0 Hm) as Hlt.
          unfold set_life, set_fiber, bump, with_fibers, fupd; cbn.
          rewrite (proj2 (Nat.eqb_neq m x) Hne), (proj2 (Nat.eqb_neq m (next γ)) ltac:(lia)); exact Hm.
    - (* ORestart *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (disposed f); [discriminate|].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate; injection H as <-;
      (apply (sinvl_relife γ); try reflexivity; [exact SI | exact CI | exact Hx|];
       right; unfold uacc; rewrite Hl; reflexivity).
  Qed.

  Lemma sinvl_run (γ0 γ : State) ls :
    SInvL γ0 -> LoadFree γ0 -> run_labels K_eq_dec Σ prog γ0 ls = Some γ -> SInvL γ /\ LoadFree γ.
  Proof.
    revert γ0; induction ls as [|ℓ ls IH]; cbn; intros γ0 S0 L0 H; [injection H as <-; auto|].
    destruct (step γ0 ℓ) as [γ1|] eqn:E; [|discriminate].
    exact (IH γ1 (sinvl_step γ0 γ1 ℓ S0 L0 E)
              (RecoveryDep.loadfree_step K_eq_dec Σ prog γ0 γ1 ℓ (sinvl_wf γ0 S0) L0 E) H).
  Qed.

  Lemma sinvl_reach (γ : State) ls :
    run_labels K_eq_dec Σ prog (@init K Σ C) ls = Some γ -> SInvL γ /\ LoadFree γ.
  Proof. exact (sinvl_run _ γ ls sinvl_init (RecoveryDep.loadfree_init Σ)). Qed.

End StateInvLoc.
