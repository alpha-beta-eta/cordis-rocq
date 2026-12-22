(** * The episode invariant, read on base components

    A generic copy of the core's episode invariant ([Episode.EPInv]) and
    of the parts of the confluence proof that use it ([StateConf],
    [SpawnConf]), with one change: the trace invariant [Corr] is read on a
    projected state ([proj]), in which each fiber's component is replaced
    by its base [bse c]. So a spawn event [TSpawn c'] is checked against
    the base of the child's component, not the component itself.

    This is what an extension needs when a fiber's component may change
    while it is Inactive without changing its base: the extension of
    optional dependencies re-chooses a child's presence set at [X-Begin],
    turning [(c, [])] into [(c, S)] ([OptSpawn.v]).

    The hypotheses on [bse]: spawn targets are their own base ([Hbse]),
    and [bse] keeps the rank ([Hbse_rank]). With [bse] the identity this
    file says what the core says.

    What changes, against the core:
    - [eplB], [EPInvB], [PInvB]: [Episode.epl], [EPInv], [PInv] with
      [Corr] read on [proj γ]; names keep their base component
      ([NamesFixedB]). Every step of the table keeps [PInvB]
      ([pinv_stepB]); the proofs are the core's.
    - [sl_stepS], [rk_stepS], [sl_insertS], [sl_disposeS]: the core's
      [SpawnConf.sl_step], [rk_step], [Dynamic.sl_insert], [sl_dispose],
      which ask [PInv] but use only [SInv].
    - Final states ([FinalB], [final_fiberB], [final_itemsB],
      [final_blocksB]) and the rank induction ([CorrespB], [corr_pairB],
      [corr_stepB], [final_agreeB]). Two corresponding fibers are first
      known to have the same base; that they have the same component is
      asked of the caller, at each rank, given the correspondence below
      it ([FillAt]). *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses Permutation Sorted Wf_nat.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode StateConf SpawnConf.
Import ListNotations.

Section ProjEpisode.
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

  (** ** Hypotheses *)
  Variable rank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Hypothesis Hbnd : forall c, rank c <= Rb.

  Local Notation CInv := (CInv K_eq_dec Σ prog).
  Local Notation CInv0 := (CInv0 K_eq_dec Σ prog).

  Local Notation OpUsed := (Recovery.OpUsed Σ prog).
  Hypothesis Hwb : forall a t, OpUsed a -> WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    OpUsed a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : S),
    OpUsed a ->
    match run a t s, run a t' s with
    | None, None => True
    | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ s1 s2 /\ o1 = o2
    | _, _ => False
    end.
  Hypothesis HRI : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : S -> S), (@CoPair K Σ C prog) k a b -> ta <> tb ->
    yields (Σ := Σ) a ta g ->
    forall x, After ((@CoPair K Σ C prog) k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Hypothesis HCom : forall (k : K) (a b : Op Σ) (ta tb : nat), (@CoPair K Σ C prog) k a b -> ta <> tb ->
    Commute (Σ := Σ) a ta b tb.

  Local Notation CoPair := (Recovery.CoPair Σ prog).
  Local Notation CoPair_sym := (Recovery.CoPair_sym Σ prog).
  (** Earlier parts, applied to this section's variables. *)
  Local Notation uops := (@uops K Σ) (only parsing).
  Local Notation itok := (@itok K Σ) (only parsing).
  Local Notation in_uops := (@in_uops K Σ) (only parsing).
  Local Notation uacc := (@uacc K Σ C) (only parsing).
  Local Notation GF := (@GF K Σ C prog) (only parsing).
  Local Notation Item := (@Item K Σ C) (only parsing).
  Local Notation PendList := (@PendList K Σ C) (only parsing).
  Local Notation BindInv := (@BindInv K Σ C) (only parsing).
  Local Notation INV := (@INV K Σ C) (only parsing).
  Local Notation SInv := (@SInv K K_eq_dec Σ C prog) (only parsing).
  Local Notation sinv_init := (@sinv_init K K_eq_dec Σ C prog) (only parsing).
  Local Notation sinv_prov := (@sinv_prov K K_eq_dec Σ C prog) (only parsing).
  Local Notation sinv_wf := (@sinv_wf K K_eq_dec Σ C prog) (only parsing).
  Local Notation sorted_gt_unique := (@sorted_gt_unique K Σ) (only parsing).
  Local Notation sorted_head_max := (@sorted_head_max K Σ) (only parsing).
  Local Notation sorted_suffix := (@sorted_suffix K Σ) (only parsing).
  Local Notation Sub_OpIn := (@Sub_OpIn K Σ C) (only parsing).
  Local Notation uacc_bound := (@uacc_bound K K_eq_dec Σ C prog) (only parsing).
  Local Notation item_lt := (@item_lt K K_eq_dec Σ C prog) (only parsing).
  Local Notation item_pid_lt := (@item_pid_lt K K_eq_dec Σ C prog) (only parsing).
  Local Notation item_op := (@item_op K K_eq_dec Σ C prog) (only parsing).
  Local Notation item_unique := (@item_unique K K_eq_dec Σ C prog) (only parsing).
  Local Notation tok_owner := (@tok_owner K K_eq_dec Σ C prog) (only parsing).
  Local Notation tokOwner := (@tokOwner K Σ C) (only parsing).
  Local Notation tokOwner_spec := (@tokOwner_spec K K_eq_dec Σ C prog) (only parsing).
  Local Notation copair_fibers := (@copair_fibers K K_eq_dec Σ C prog) (only parsing).
  Local Notation pend_cross := (@pend_cross K K_eq_dec Σ C prog) (only parsing).
  Local Notation item_split := (@item_split K Σ C) (only parsing).
  Local Notation item_relife := (@item_relife K Σ C) (only parsing).
  Local Notation FR := (@FR K Σ C) (only parsing).
  Local Notation FRB := (@FRB K Σ C) (only parsing).
  Local Notation item_back := (@item_back K Σ C) (only parsing).
  Local Notation item_fwd := (@item_fwd K Σ C) (only parsing).
  Local Notation gf_one := (@gf_one K K_eq_dec Σ C prog) (only parsing).
  Local Notation gf_nil := (@gf_nil K Σ C prog) (only parsing).
  Local Notation gf_frame := (@gf_frame K K_eq_dec Σ C prog) (only parsing).
  Local Notation inv_keep := (@inv_keep K K_eq_dec Σ C prog) (only parsing).
  Local Notation inv_frame := (@inv_frame K K_eq_dec Σ C prog) (only parsing).
  Local Notation sinv_frame := (@sinv_frame K K_eq_dec Σ C prog) (only parsing).
  Local Notation fr_set := (@fr_set K Σ C) (only parsing).
  Local Notation frb_set := (@frb_set K Σ C) (only parsing).
  Local Notation fr_upd := (@fr_upd K Σ C) (only parsing).
  Local Notation sinv_relife := (@sinv_relife K K_eq_dec Σ C prog) (only parsing).
  Local Notation sinv_op := (@sinv_op K K_eq_dec Σ C prog Hwb) (only parsing).
  Local Notation sinv_provide := (@sinv_provide K K_eq_dec Σ C prog) (only parsing).
  Local Notation item_pop := (@item_pop K K_eq_dec Σ C prog) (only parsing).
  Local Notation gf_pop := (@gf_pop K K_eq_dec Σ C prog) (only parsing).
  Local Notation sinv_pop_hit := (@sinv_pop_hit K K_eq_dec Σ C prog Hwb HUI HRI) (only parsing).
  Local Notation sinv_pop_miss := (@sinv_pop_miss K K_eq_dec Σ C prog) (only parsing).
  Local Notation fr_upd1 := (@fr_upd1 K Σ C) (only parsing).
  Local Notation frb_upd1 := (@frb_upd1 K Σ C) (only parsing).
  Local Notation Build_SInv := (@Build_SInv K K_eq_dec Σ C prog) (only parsing).
  Local Notation s_c := (@s_c K K_eq_dec Σ C prog) (only parsing).
  Local Notation s_gf := (@s_gf K K_eq_dec Σ C prog) (only parsing).
  Local Notation s_inv := (@s_inv K K_eq_dec Σ C prog) (only parsing).
  Local Notation itemsF := (@itemsF K K_eq_dec Σ C) (only parsing).
  Local Notation in_itemsF := (@in_itemsF K K_eq_dec Σ C) (only parsing).
  Local Notation itemsF_sorted := (@itemsF_sorted K K_eq_dec Σ C) (only parsing).
  Local Notation Ev := (@Ev K Σ C) (only parsing).
  Local Notation find_prov := (@find_prov K K_eq_dec Σ C) (only parsing).
  Local Notation evOps := (@evOps K K_eq_dec Σ C) (only parsing).
  Local Notation ownIt := (@ownIt K K_eq_dec Σ C) (only parsing).
  Local Notation resolveI := (@resolveI K K_eq_dec Σ C prog) (only parsing).
  Local Notation Tr := (@Tr K K_eq_dec Σ C prog) (only parsing).
  Local Notation tr_ext := (@tr_ext K K_eq_dec Σ C prog) (only parsing).
  Local Notation tr_det := (@tr_det K K_eq_dec Σ C prog Hwb) (only parsing).
  Local Notation tr_drop := (@tr_drop K K_eq_dec Σ C prog) (only parsing).
  Local Notation tr_done_len := (@tr_done_len K K_eq_dec Σ C prog Hwb) (only parsing).
  Local Notation tr_done_eq := (@tr_done_eq K K_eq_dec Σ C prog Hwb) (only parsing).
  Local Notation lv_In := (@lv_In K K_eq_dec) (only parsing).
  Local Notation rho := (@rho K K_eq_dec Σ C) (only parsing).
  Local Notation Corr := (@Corr K K_eq_dec Σ C prog) (only parsing).
  Local Notation NamesFixed := (@NamesFixed K Σ C) (only parsing).
  Local Notation corr_mono := (@corr_mono K K_eq_dec Σ C prog) (only parsing).
  Local Notation upu_tail := (@upu_tail K Σ) (only parsing).
  Local Notation corr_find := (@corr_find K K_eq_dec Σ C prog) (only parsing).
  Local Notation corr_item := (@corr_item K K_eq_dec Σ C prog) (only parsing).
  Local Notation corr_ops := (@corr_ops K K_eq_dec Σ C prog) (only parsing).
  Local Notation upu_unique := (@upu_unique K Σ) (only parsing).
  Local Notation epl := (@epl K K_eq_dec Σ C prog) (only parsing).
  Local Notation EPInv := (@EPInv K K_eq_dec Σ C prog) (only parsing).
  Local Notation ep_keep := (@ep_keep K K_eq_dec Σ C prog) (only parsing).
  Local Notation ep_relife := (@ep_relife K K_eq_dec Σ C prog) (only parsing).
  Local Notation ep_frame := (@ep_frame K K_eq_dec Σ C prog) (only parsing).
  Local Notation ep_op := (@ep_op K K_eq_dec Σ C prog Hwb HTI HCom) (only parsing).
  Local Notation ep_provide := (@ep_provide K K_eq_dec Σ C prog) (only parsing).
  Local Notation PInv := (@PInv K K_eq_dec Σ C prog) (only parsing).
  Local Notation pinv_init := (@pinv_init K K_eq_dec Σ C prog) (only parsing).
  Local Notation step_names := (@step_names K K_eq_dec Σ C prog rank Hrank) (only parsing).
  Local Notation ep_spawn := (@ep_spawn K K_eq_dec Σ C prog) (only parsing).
  Local Notation TOp := (@TOp K Σ C) (only parsing).
  Local Notation TProv := (@TProv K Σ C) (only parsing).
  Local Notation TSpawn := (@TSpawn K Σ C) (only parsing).
  Local Notation tr_nil := (@tr_nil K K_eq_dec Σ C prog) (only parsing).
  Local Notation tr_op := (@tr_op K K_eq_dec Σ C prog) (only parsing).
  Local Notation tr_prov := (@tr_prov K K_eq_dec Σ C prog) (only parsing).
  Local Notation tr_spawn := (@tr_spawn K K_eq_dec Σ C prog) (only parsing).
  Local Notation co_nil := (@co_nil K K_eq_dec Σ C prog) (only parsing).
  Local Notation co_op := (@co_op K K_eq_dec Σ C prog) (only parsing).
  Local Notation co_prov := (@co_prov K K_eq_dec Σ C prog) (only parsing).
  Local Notation co_spawn := (@co_spawn K K_eq_dec Σ C prog) (only parsing).
  Local Notation Build_PInv := (@Build_PInv K K_eq_dec Σ C prog) (only parsing).
  Local Notation p_s := (@p_s K K_eq_dec Σ C prog) (only parsing).
  Local Notation itemsAt := (@itemsAt K K_eq_dec Σ C) (only parsing).
  Local Notation blockAt := (@blockAt K K_eq_dec Σ C) (only parsing).
  Local Notation flab_concat := (@flab_concat Σ) (only parsing).
  Local Notation flab_const := (@flab_const Σ) (only parsing).
  Local Notation flab_empty := (@flab_empty Σ) (only parsing).
  Local Notation flab_block := (@flab_block K K_eq_dec Σ C prog) (only parsing).
  Local Notation tokOwner_some := (@tokOwner_some K Σ C) (only parsing).
  Local Notation Final := (@Final K K_eq_dec Σ C prog) (only parsing).
  Local Notation final_fiber := (@final_fiber K K_eq_dec Σ C prog) (only parsing).
  Local Notation final_items := (@final_items K K_eq_dec Σ C prog) (only parsing).
  Local Notation final_blocks := (@final_blocks K K_eq_dec Σ C prog Hwb HCom) (only parsing).
  Local Notation lv_some := (@lv_some K K_eq_dec) (only parsing).
  Local Notation final_evs := (@final_evs K K_eq_dec Σ C prog rank Hrank Hwb) (only parsing).
  Local Notation SInvW := (@SInvW K K_eq_dec Σ C prog) (only parsing).
  Local Notation sinvw_wf := (@sinvw_wf K K_eq_dec Σ C prog) (only parsing).
  Local Notation sinvw_prov := (@sinvw_prov K K_eq_dec Σ C prog) (only parsing).
  Local Notation sinv_sinvw := (@sinv_sinvw K K_eq_dec Σ C prog) (only parsing).
  Local Notation sw_gf := (@sw_gf K K_eq_dec Σ C prog) (only parsing).
  Local Notation sw_inv := (@sw_inv K K_eq_dec Σ C prog) (only parsing).
  Local Notation pend_cross_w := (@pend_cross_w K K_eq_dec Σ C prog) (only parsing).
  Local Notation pend_used_w := (@pend_used_w K K_eq_dec Σ C prog) (only parsing).
  Local Notation uacc_bound_w := (@uacc_bound_w K K_eq_dec Σ C prog) (only parsing).
  Local Notation item_op_w := (@item_op_w K K_eq_dec Σ C prog) (only parsing).
  Local Notation copair_fibers_w := (@copair_fibers_w K K_eq_dec Σ C prog) (only parsing).
  Local Notation tokOwner_spec_w := (@tokOwner_spec_w K K_eq_dec Σ C prog) (only parsing).
  Local Notation sinvw_step := (@sinvw_step K K_eq_dec Σ C prog Hwb HUI HRI) (only parsing).
  Local Notation flab_block_w := (@flab_block_w K K_eq_dec Σ C prog) (only parsing).
  Local Notation blocks_used_w := (@blocks_used_w K K_eq_dec Σ C prog) (only parsing).
  Local Notation active_iff_w := (@active_iff_w K K_eq_dec Σ C prog) (only parsing).
  Local Notation view_active := (@view_active K K_eq_dec Σ C prog) (only parsing).
  Local Notation corr_prov := (@corr_prov K K_eq_dec Σ C prog) (only parsing).

  Local Notation Itm := (K * nat * nat * (S -> S))%type.
  Local Ltac dif H := match type of H with context [if ?b then _ else _] => destruct b end.

  Local Notation spawns := (@spawns K Σ) (only parsing).
  Local Notation in_spawns := (@in_spawns K Σ) (only parsing).
  Local Notation Live := (@Live K Σ C) (only parsing).
  Local Notation HeadSpawn := (@HeadSpawn K Σ C) (only parsing).
  Local Notation SLInv := (@SLInv K Σ C) (only parsing).
  Local Notation sl_live := (@sl_live K Σ C) (only parsing).
  Local Notation sl_nodup := (@sl_nodup K Σ C) (only parsing).
  Local Notation sl_par := (@sl_par K Σ C) (only parsing).
  Local Notation live_kept := (@live_kept K Σ C) (only parsing).
  Local Notation sl_relife := (@sl_relife K Σ C) (only parsing).
  Local Notation sl_same := (@sl_same K Σ C) (only parsing).
  Local Notation sl_spawn := (@sl_spawn K K_eq_dec Σ C prog) (only parsing).
  Local Notation RootKeep := (@RootKeep K Σ C) (only parsing).
  Local Notation rk_relife := (@rk_relife K Σ C) (only parsing).
  Local Notation rk_trans := (@rk_trans K Σ C) (only parsing).
  Local Notation CN := (@CN K Σ C) (only parsing).
  Local Notation cn_root := (@cn_root K Σ C) (only parsing).
  Local Notation cn_child := (@cn_child K Σ C) (only parsing).
  Local Notation cn_total := (@cn_total K K_eq_dec Σ C prog) (only parsing).
  Local Notation cn_inj := (@cn_inj K Σ C) (only parsing).
  Local Notation cn_fun := (@cn_fun K Σ C) (only parsing).
  Local Notation cn_present := (@cn_present K Σ C) (only parsing).
  Local Notation SpawnAt := (@SpawnAt K Σ) (only parsing).
  Local Notation CompAt := (@CompAt K Σ C) (only parsing).
  Local Notation evsp := (@evsp K Σ C) (only parsing).
  Local Notation tr_spawnin := (@tr_spawnin K K_eq_dec Σ C prog) (only parsing).
  Local Notation view_bind := (@view_bind K K_eq_dec Σ C prog) (only parsing).
  Local Notation blocks_cross := (@blocks_cross K K_eq_dec Σ C prog) (only parsing).
  Local Notation AgreeL := (@AgreeL K Σ C) (only parsing).
  Local Notation RootInj := (@RootInj K Σ C) (only parsing).
  Local Notation sl_spawn_w := (@sl_spawn_w K K_eq_dec Σ C prog) (only parsing).
  Local Notation cn_total_w := (@cn_total_w K K_eq_dec Σ C prog) (only parsing).
  Local Notation blocks_cross_w := (@blocks_cross_w K K_eq_dec Σ C prog) (only parsing).

  (** ** The base of a component *)
  Variable bse : C -> C.
  Hypothesis Hbse : forall c c', SpawnIn Σ c' (cbody c) -> bse c' = c'.
  Hypothesis Hbse_rank : forall c, rank (bse c) = rank c.

  Definition pfib (f : Fiber) : Fiber := mkFiber Σ (bse (fcomp f)) (parent f) (disposed f) (life f).

  (** Every fiber's component replaced by its base. *)
  Definition proj (γ : State) : State := with_fibers Σ γ (fun m => option_map pfib (fibers γ m)).

  Lemma fibers_proj (γ : State) m : fibers (proj γ) m = option_map pfib (fibers γ m).
  Proof. reflexivity. Qed.

  (** [Corr] on the projected state says what [Corr] says, except that a
      spawn event names the child's base. *)
  Lemma corr_findB (γ : State) c w acc evs k p :
    Corr (proj γ) c w acc evs -> UPU Σ acc -> In (UProv Σ k p) acc ->
    exists s, inilog γ p = Some s /\ find_prov evs k = Some s.
  Proof. exact (corr_find (proj γ) c w acc evs k p). Qed.

  Lemma corr_itemB (γ : State) c w acc evs k p t g :
    Corr (proj γ) c w acc evs -> In (UOp Σ k p t g) acc ->
    if kmem K_eq_dec k (cdeps c) then lookup_view K_eq_dec k w = Some p else In (UProv Σ k p) acc.
  Proof. exact (corr_item (proj γ) c w acc evs k p t g). Qed.

  Lemma corr_opsB (γ : State) c w acc evs k :
    Corr (proj γ) c w acc evs -> map fst (itemsF γ k (uops acc)) = evOps k evs.
  Proof. exact (corr_ops (proj γ) c w acc evs k). Qed.

  Definition CompAtB (γ : State) (m : nat) (c' : C) : Prop :=
    forall fm, fibers γ m = Some fm -> bse (fcomp fm) = c'.

  Lemma corr_f2B (γ : State) c w acc evs :
    Corr (proj γ) c w acc evs -> Forall2 (CompAtB γ) (spawns acc) (evsp evs).
  Proof.
    intros H; generalize (corr_f2 K_eq_dec Σ prog (proj γ) c w acc evs H); apply Forall2_impl.
    intros m c' Hc fm Hm; apply (Hc (pfib fm)); rewrite fibers_proj, Hm; reflexivity.
  Qed.

  (** ** The invariant *)
  Definition eplB (γ : State) (c : C) (l : Life) : Prop :=
    match l with
    | Loading _ P acc w => exists evs, Tr c (rho γ w) evs P /\ Corr (proj γ) c w acc evs
    | Active _ acc w => exists evs, Tr c (rho γ w) evs PDone /\ Corr (proj γ) c w acc evs
    | _ => True
    end.

  Definition EPInvB (γ : State) : Prop :=
    forall m f, fibers γ m = Some f -> eplB γ (fcomp f) (life f).

  (** [TInvW] and [SInvW], with no provision invariant: no [Total]. *)
  Record PInvB (γ : State) : Prop := { pb_t : TInvW K_eq_dec Σ prog γ; pb_s : SInvW γ; pb_e : EPInvB γ }.

  Lemma pinvB_init : PInvB (@init K Σ C).
  Proof.
    split; [exact (tinvw_init K_eq_dec Σ prog) | exact (StateInv.sinvw_init K_eq_dec Σ prog)
           | intros m f H; discriminate].
  Qed.

  (** A name keeps its base component. *)
  Definition NamesFixedB (γ γ' : State) : Prop :=
    forall m fm', fibers γ' m = Some fm' -> m < next γ ->
      exists fm, fibers γ m = Some fm /\ bse (fcomp fm) = bse (fcomp fm').

  Lemma nfb_of (γ γ' : State) : NamesFixed γ γ' -> NamesFixedB γ γ'.
  Proof. intros N m fm' H L; destruct (N m fm' H L) as (fm & Hm & E); exists fm; rewrite E; auto. Qed.

  Lemma corr_keepB (γ γ' : State) c w acc evs :
    Corr (proj γ) c w acc evs ->
    (forall k p t g, In (UOp Σ k p t g) acc -> oplog γ' t = oplog γ t) ->
    (forall k p, In (UProv Σ k p) acc -> inilog γ' p = inilog γ p) ->
    (forall m, In (USpawn Σ m) acc -> forall fm', fibers γ' m = Some fm' ->
       exists fm, fibers γ m = Some fm /\ bse (fcomp fm) = bse (fcomp fm')) ->
    Corr (proj γ') c w acc evs.
  Proof.
    intros Co Eo Ei Ef; apply (corr_mono (proj γ) (proj γ') c w acc evs Co).
    - intros k p t g Hin; exact (Eo k p t g Hin).
    - intros k p Hin; exact (Ei k p Hin).
    - intros m Hin fm' Hm'; rewrite fibers_proj in Hm'.
      destruct (fibers γ' m) as [g'|] eqn:E; [|discriminate]; cbn in Hm'; injection Hm' as <-.
      destruct (Ef m Hin g' E) as (g & Hg & Eg).
      exists (pfib g); rewrite fibers_proj, Hg; split; [reflexivity|]; unfold pfib; cbn; exact Eg.
  Qed.

  (** ** Every step keeps the invariant: the core's proofs *)
  Lemma ep_keepB (γ γ' : State) m f :
    SInvW γ -> fibers γ m = Some f ->
    (forall p, p < next γ -> inilog γ' p = inilog γ p) ->
    (forall t, t < next γ -> oplog γ' t = oplog γ t) ->
    NamesFixedB γ γ' ->
    eplB γ (fcomp f) (life f) -> eplB γ' (fcomp f) (life f).
  Proof.
    intros SI Hm Ei Eo NFx.
    pose proof (sinvw_wf γ SI) as W.
    assert (Hrho : forall w, view_of Σ (life f) = w -> forall k, rho γ w k = rho γ' w k).
    { intros w Hw k; unfold rho; destruct (lookup_view K_eq_dec k w) as [p|] eqn:Hp; [|reflexivity].
      apply lv_In in Hp; rewrite <- Hw in Hp.
      destruct (wf_view K_eq_dec Σ prog γ W m f k p Hm Hp) as (b & Hb & <- & _).
      symmetry; apply Ei; exact (wf_pids K_eq_dec Σ prog γ W k b Hb). }
    assert (HC : forall c w evs, Corr (proj γ) c w (acc_of (life f)) evs -> Corr (proj γ') c w (acc_of (life f)) evs).
    { intros c w evs Co; apply (corr_keepB γ γ' c w _ evs Co).
      - intros k p t g Hin; apply Eo.
        exact (proj1 (proj2 (proj2 (pv_fib Σ prog γ (sinvw_prov γ SI) m f Hm) k p t g Hin))).
      - intros k p Hin; destruct (wf_uprov K_eq_dec Σ prog γ W m f k p Hm Hin) as (b & Hb & <- & _).
        apply Ei; exact (wf_pids K_eq_dec Σ prog γ W k b Hb).
      - intros m' Hin fm' Hm'; apply (NFx m' fm' Hm').
        exact (wf_spawn_lt K_eq_dec Σ prog γ W m f m' Hm Hin). }
    unfold eplB; destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; auto;
      intros (evs & T & Co); exists evs; split;
      [ apply (tr_ext _ (rho γ w)); [apply Hrho; reflexivity | exact T]
      | exact (HC (fcomp f) w evs Co)
      | apply (tr_ext _ (rho γ w)); [apply Hrho; reflexivity | exact T]
      | exact (HC (fcomp f) w evs Co) ].
  Qed.

  Lemma ep_relifeB (γ γ1 : State) n f (l : Life) :
    SInvW γ -> EPInvB γ -> fibers γ1 = fibers γ ->
    (forall p, p < next γ -> inilog γ1 p = inilog γ p) ->
    (forall t, t < next γ -> oplog γ1 t = oplog γ t) ->
    NamesFixedB γ (set_life Σ γ1 n f l) ->
    fibers γ n = Some f -> eplB (set_life Σ γ1 n f l) (fcomp f) l ->
    EPInvB (set_life Σ γ1 n f l).
  Proof.
    intros SI EP E Ei Eo NFx Hn Hl m fm Hm.
    unfold set_life, set_fiber, with_fibers, fupd in Hm; cbn in Hm.
    destruct (Nat.eqb_spec m n) as [->|Hne].
    - injection Hm as <-; exact Hl.
    - rewrite E in Hm; apply (ep_keepB γ _ m fm SI Hm); [exact Ei | exact Eo | exact NFx | exact (EP m fm Hm)].
  Qed.

  Lemma ep_frameB (γ γ' : State) :
    SInvW γ -> EPInvB γ ->
    (forall p, p < next γ -> inilog γ' p = inilog γ p) ->
    (forall t, t < next γ -> oplog γ' t = oplog γ t) ->
    NamesFixedB γ γ' ->
    (forall m f', fibers γ' m = Some f' -> (exists z, life f' = Inactive Σ z) \/
       exists f, fibers γ m = Some f /\ fcomp f = fcomp f' /\ life f = life f') ->
    EPInvB γ'.
  Proof.
    intros SI EP Ei Eo NFx H m f' Hm.
    destruct (H m f' Hm) as [[z Hz]|(f & Hf & Hc & Hl)]; [rewrite Hz; exact Logic.I|].
    rewrite <- Hc, <- Hl; exact (ep_keepB γ γ' m f SI Hf Ei Eo NFx (EP m f Hf)).
  Qed.

  (** An operation's outcome is its outcome at the provision's initial state. *)
  Lemma ep_opB (γ : State) n f k a κ acc w b s' g o :
    SInvW γ -> EPInvB γ ->
    fibers γ n = Some f -> life f = Loading Σ (POp k a κ) acc w ->
    op_binding K_eq_dec Σ prog γ n f k w = Some b -> run a (next γ) (bst b) = Some (s', g, o) ->
    NamesFixedB γ (set_life Σ (bump Σ (log_op Σ (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k
                (Some (mkBinding Σ (pid b) (owner b) s')))) (next γ) a)) n f
           (Loading Σ (κ o) (UOp Σ k (pid b) (next γ) g :: acc) w)) ->
    EPInvB (set_life Σ (bump Σ (log_op Σ (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k
                (Some (mkBinding Σ (pid b) (owner b) s')))) (next γ) a)) n f
           (Loading Σ (κ o) (UOp Σ k (pid b) (next γ) g :: acc) w)).
  Proof.
    intros SI EP Hn Hl Hob Hr NFx.
    pose proof (sinvw_wf γ SI) as W.
    set (γ1 := bump Σ (log_op Σ (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k
                (Some (mkBinding Σ (pid b) (owner b) s')))) (next γ) a)).
    assert (Eo : forall t, t < next γ -> oplog γ1 t = oplog γ t).
    { intros t Ht; unfold γ1; cbn; rewrite (proj2 (Nat.eqb_neq t (next γ))); [reflexivity | lia]. }
    apply (ep_relifeB γ γ1 n f); [exact SI | exact EP | reflexivity | intros; reflexivity | exact Eo | exact NFx | exact Hn |].
    pose proof (EP n f Hn) as Ef; rewrite Hl in Ef; destruct Ef as (evs & T & Co).
    pose proof (op_binding_spec K_eq_dec Σ prog γ n f k w b Hob) as Hb.
    destruct (sw_inv _ SI k b Hb) as (s0 & L & s & Hi & PL & R & Eq).
    assert (Hres : resolveI (fcomp f) (rho γ w) evs k = Some s0 /\
                   (if kmem K_eq_dec k (cdeps (fcomp f)) then lookup_view K_eq_dec k w = Some (pid b)
                    else In (UProv Σ k (pid b)) acc)).
    { unfold op_binding in Hob; unfold resolveI, rho.
      destruct (kmem K_eq_dec k (cdeps (fcomp f))) eqn:Hk.
      - destruct (lookup_view K_eq_dec k w) as [p|] eqn:Hp; [|try rewrite Hb in Hob; discriminate].
        rewrite Hb in Hob; destruct (Nat.eqb_spec (pid b) p) as [<-|]; [|discriminate].
        split; [exact Hi | reflexivity].
      - rewrite Hb in Hob.
        destruct (Nat.eqb_spec (owner b) n) as [Ho|]; [|discriminate].
        destruct (wf_bind K_eq_dec Σ prog γ W k b Hb) as (fo & Hfo & _ & _ & Hup).
        rewrite Ho, Hn in Hfo; injection Hfo as <-; rewrite Hl in Hup; cbn in Hup.
        split; [|exact Hup].
        pose proof (wf_uprov_unique K_eq_dec Σ prog γ W n f Hn) as U; rewrite Hl in U.
        destruct (corr_findB γ (fcomp f) w acc evs k (pid b) Co U Hup) as (s1 & Hi1 & Hf1).
        rewrite Hf1; congruence. }
    destruct Hres as [Hres Hif].
    pose proof (proj1 (pv_fib Σ prog γ (sinvw_prov γ SI) n f Hn) _ _ _ Hl) as Hsub.
    assert (Hopa : OpAt Σ k a (cbody (fcomp f))) by exact (Sub_OpAt Σ k a _ _ Hsub (at_here Σ k a κ)).
    destruct PL as [Hs HL].
    (* split the pending list into this fiber's operations and the others' *)
    set (own := flab onat_eq_dec (tokOwner γ) (Some n) L).
    set (oth := fnot onat_eq_dec (tokOwner γ) (Some n) L).
    pose proof (pend_cross_w γ k (pid b) L SI (conj Hs HL)) as CR.
    pose proof (pend_used_w γ k (pid b) L SI (conj Hs HL)) as UL.
    pose proof (opat_used Σ prog _ _ _ Hopa) as Ua.
    destruct (replay_shuffle_ex_on (CoPair k) OpUsed Hwb (HCom k) onat_eq_dec (tokOwner γ) L (own ++ oth) s0 s UL CR
                (flab_partition onat_eq_dec (tokOwner γ) (Some n) L) R) as (sL & R' & Es).
    apply replay_app in R' as (sO & Rown & Roth).
    pose proof (wb_respects a (next γ) (Hwb a (next γ) Ua) (bst b) sL (transitivity Eq Es)) as Hrs; rewrite Hr in Hrs.
    destruct (run a (next γ) sL) as [[[s2 g2] o2]|] eqn:Hr2; [|destruct Hrs].
    destruct Hrs as (_ & _ & <-).
    (* the others' operations do not change the outcome *)
    assert (Hoth : forall b0 u, In (b0, u) oth -> CoPair k b0 a /\ u <> next γ).
    { intros b0 u Hin; unfold oth, fnot in Hin; apply filter_In in Hin as [Hin Hlab]; cbn in Hlab.
      destruct (onat_eq_dec (tokOwner γ u) (Some n)) as [_|Nl]; [discriminate|].
      destruct (proj1 (HL b0 u) Hin) as [(m & fm & g' & Hm & I') Hb0].
      split; [|pose proof (uacc_bound_w γ m fm k (pid b) u g' SI Hm I'); lia].
      rewrite (tokOwner_spec_w γ m fm k (pid b) u g' SI Hm I') in Nl.
      destruct (item_op_w γ m fm k (pid b) u g' SI Hm I') as (b1 & Hb1 & Hop1).
      rewrite Hb0 in Hb1; injection Hb1 as <-.
      apply (copair_fibers_w γ m fm n f k b0 a SI); [congruence | exact Hm | exact Hn | exact Hop1 | exact Hopa]. }
    destruct (outcome_after (CoPair k) (HCom k) a (next γ) oth sO sL Hoth Roth s2 g2 o Hr2) as (sO' & gO & HrO).
    (* this fiber's operations at k are its trace's operations at k, in order *)
    assert (Eown : own = rev (itemsF γ k (uacc f))).
    { pose proof (wf_uprov_unique K_eq_dec Σ prog γ W n f Hn) as U; rewrite Hl in U.
      apply sorted_items_eq.
      - unfold own, flab; apply ss_filter; exact Hs.
      - rewrite map_rev; apply ss_rev_nat, itemsF_sorted; exact (proj1 (sw_gf _ SI n f Hn)).
      - intros [a' t]; rewrite <- in_rev, in_itemsF; unfold own; rewrite in_flab; cbn; split.
        + intros [Hin Hlab].
          apply HL in Hin as [(m & fm & g' & Hm & I') Ho].
          rewrite (tokOwner_spec_w γ m fm k (pid b) t g' SI Hm I') in Hlab; injection Hlab as ->.
          rewrite Hn in Hm; injection Hm as <-; exists (pid b), g'; auto.
        + intros (q & g' & I' & Ho).
          assert (Hq : q = pid b).
          { assert (Ia : In (UOp Σ k q t g') acc) by (unfold uacc in I'; rewrite Hl in I'; apply in_uops; exact I').
            pose proof (corr_itemB γ (fcomp f) w acc evs k q t g' Co Ia) as Hc.
            destruct (kmem K_eq_dec k (cdeps (fcomp f))); [congruence|].
            exact (upu_unique acc k q (pid b) U Hc Hif). }
          subst q; split; [apply HL; split; [exists n, f, g'; auto | exact Ho]|].
          exact (tokOwner_spec_w γ n f k (pid b) t g' SI Hn I'). }
    assert (Ef : map fst own = map fst (ownIt k evs)).
    { rewrite Eown, map_rev; unfold ownIt; rewrite map_map; cbn; rewrite map_id.
      unfold uacc; rewrite Hl; cbn [acc_of]; rewrite (corr_opsB γ _ _ _ _ k Co); reflexivity. }
    assert (Uown : AllP OpUsed own).
    { refine (allp_incl _ _ _ _ UL); intros x Hx; unfold own, flab in Hx; apply filter_In in Hx as [Hx _]; exact Hx. }
    destruct (replay_tokens_on OpUsed Hwb HTI own (ownIt k evs) s0 sO Uown Ef Rown s0 (reflexivity _)) as (s1i & Ri & Ei).
    pose proof (HTI a (next γ) 0 sO Ua) as Ht; rewrite HrO in Ht.
    destruct (run a 0 sO) as [[[s3 g3] o3]|] eqn:Hr3; [|destruct Ht].
    destruct Ht as [_ <-].
    pose proof (wb_respects a 0 (Hwb a 0 Ua) sO s1i Ei) as Hrs'; rewrite Hr3 in Hrs'.
    destruct (run a 0 s1i) as [[[s4 g4] o4]|] eqn:Hr4; [|destruct Hrs'].
    destruct Hrs' as (_ & _ & <-).
    unfold eplB; exists (TOp k a :: evs); split.
    - apply (tr_ext _ (rho γ w)); [intros; reflexivity|].
      eapply tr_op; [exact T | exact Hres | exact Ri | exact Hr4].
    - apply co_op; [| cbn; rewrite Nat.eqb_refl; reflexivity | exact Hif].
      apply (corr_keepB γ _ _ _ _ _ Co); [| intros; reflexivity |].
      { intros k1 p1 t1 g1 Hin; apply Eo.
        assert (Hin' : In (UOp Σ k1 p1 t1 g1) (acc_of (life f))) by (rewrite Hl; exact Hin).
        exact (proj1 (proj2 (proj2 (pv_fib Σ prog γ (sinvw_prov γ SI) n f Hn) k1 p1 t1 g1 Hin'))). }
      intros m Hin fm' Hm'; apply (NFx m fm' Hm').
      assert (Hin' : In (USpawn Σ m) (acc_of (life f))) by (rewrite Hl; exact Hin).
      exact (wf_spawn_lt K_eq_dec Σ prog γ W n f m Hn Hin').
  Qed.

  Lemma ep_provideB (γ : State) n f k s P' acc w :
    SInvW γ -> EPInvB γ -> fibers γ n = Some f -> life f = Loading Σ (PProvide k s P') acc w ->
    NamesFixedB γ (set_life Σ (bump Σ (log_ini Σ (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k
                (Some (mkBinding Σ (next γ) n s)))) (next γ) s)) n f
           (Loading Σ P' (UProv Σ k (next γ) :: acc) w)) ->
    EPInvB (set_life Σ (bump Σ (log_ini Σ (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k
                (Some (mkBinding Σ (next γ) n s)))) (next γ) s)) n f
           (Loading Σ P' (UProv Σ k (next γ) :: acc) w)).
  Proof.
    intros SI EP Hn Hl NFx.
    pose proof (sinvw_wf γ SI) as W.
    set (γ1 := bump Σ (log_ini Σ (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k
                (Some (mkBinding Σ (next γ) n s)))) (next γ) s)).
    assert (Ei : forall p, p < next γ -> inilog γ1 p = inilog γ p).
    { intros p Hp; unfold γ1; cbn; rewrite (proj2 (Nat.eqb_neq p (next γ))); [reflexivity | lia]. }
    apply (ep_relifeB γ γ1 n f); [exact SI | exact EP | reflexivity | exact Ei | intros; reflexivity | exact NFx | exact Hn |].
    pose proof (EP n f Hn) as Ef; rewrite Hl in Ef; destruct Ef as (evs & T & Co).
    unfold eplB; exists (TProv k s :: evs); split.
    - apply (tr_ext _ (rho γ w)); [|apply tr_prov; exact T].
      intros k1; unfold rho; destruct (lookup_view K_eq_dec k1 w) as [p|] eqn:Hp; [|reflexivity].
      apply lv_In in Hp.
      assert (Hp' : In (k1, p) (view_of Σ (life f))) by (rewrite Hl; exact Hp).
      destruct (wf_view K_eq_dec Σ prog γ W n f k1 p Hn Hp') as (b1 & Hb1 & <- & _).
      symmetry; apply Ei; exact (wf_pids K_eq_dec Σ prog γ W k1 b1 Hb1).
    - apply co_prov; [|cbn; rewrite Nat.eqb_refl; reflexivity].
      apply (corr_keepB γ _ _ _ _ _ Co); [intros; reflexivity | |].
      { intros k1 p1 Hin; apply Ei.
      assert (Hin' : In (UProv Σ k1 p1) (acc_of (life f))) by (rewrite Hl; exact Hin).
      destruct (wf_uprov K_eq_dec Σ prog γ W n f k1 p1 Hn Hin') as (b1 & Hb1 & <- & _).
      exact (wf_pids K_eq_dec Σ prog γ W k1 b1 Hb1). }
      intros m Hin fm' Hm'; apply (NFx m fm' Hm').
      assert (Hin' : In (USpawn Σ m) (acc_of (life f))) by (rewrite Hl; exact Hin).
      exact (wf_spawn_lt K_eq_dec Σ prog γ W n f m Hn Hin').
  Qed.


  Lemma ep_spawnB (γ : State) n f c' P' acc w :
    SInvW γ -> EPInvB γ -> fibers γ n = Some f -> life f = Loading Σ (PSpawn c' P') acc w ->
    let γ' := set_life Σ (bump Σ (with_fibers Σ γ (fupd Σ (fibers γ) (next γ)
                (Some (mkFiber Σ c' (Some n) false (Inactive Σ None)))))) n f
                (Loading Σ P' (USpawn Σ (next γ) :: acc) w) in
    NamesFixedB γ γ' -> EPInvB γ'.
  Proof.
    intros SI EP Hn Hl γ' NFx m fm Hm.
    pose proof (sinvw_wf γ SI) as W.
    pose proof (wf_names K_eq_dec Σ prog γ W n f Hn) as Hnlt.
    assert (Hm0 := Hm).
    unfold γ', set_life, set_fiber, bump, with_fibers, fupd in Hm; cbn in Hm.
    destruct (Nat.eqb_spec m n) as [->|Hne].
    - injection Hm as <-.
      pose proof (EP n f Hn) as Ef; rewrite Hl in Ef; destruct Ef as (evs & T & Co).
      change (eplB γ' (fcomp f) (Loading Σ P' (USpawn Σ (next γ) :: acc) w)).
      unfold eplB; exists (TSpawn c' :: evs); split.
      + apply (tr_ext _ (rho γ w)); [intros; reflexivity | apply tr_spawn; exact T].
      + apply co_spawn.
        * apply (corr_keepB γ _ _ _ _ _ Co); [intros; reflexivity | intros; reflexivity |].
          intros m' Hin fm' Hm'; apply (NFx m' fm' Hm').
          assert (Hin' : In (USpawn Σ m') (acc_of (life f))) by (rewrite Hl; exact Hin).
          exact (wf_spawn_lt K_eq_dec Σ prog γ W n f m' Hn Hin').
        * intros fm' Hm'; rewrite fibers_proj in Hm'.
          unfold γ', set_life, set_fiber, bump, with_fibers, fupd in Hm'; cbn in Hm'.
          rewrite (proj2 (Nat.eqb_neq (next γ) n) ltac:(lia)), Nat.eqb_refl in Hm'.
          injection Hm' as <-; cbn; apply (Hbse (fcomp f)).
          assert (Hsp : SpawnIn Σ c' (PSpawn c' P')) by constructor.
          exact (SpawnIn_Sub Σ c' _ _ (proj1 (pv_fib Σ prog γ (sinvw_prov γ SI) n f Hn) _ _ _ Hl) Hsp).
    - destruct (Nat.eqb_spec m (next γ)) as [->|Hne'].
      + injection Hm as <-; exact Logic.I.
      + apply (ep_keepB γ γ' m fm SI Hm); [intros; reflexivity | intros; reflexivity | exact NFx | exact (EP m fm Hm)].
  Qed.

  Local Ltac relife SI EP NFx Hx :=
    apply (ep_relifeB _ _ _ _ _ SI EP);
      [reflexivity | intros; reflexivity | intros; reflexivity | exact NFx | exact Hx |].

  (** A reaction adds a child the startup trace does not hold, so it is
      excluded: the episode invariant is about startup. *)
  Theorem pinv_stepB (γ γ' : State) ℓ : (forall n i, ℓ <> OReact n i) ->
    PInvB γ -> step γ ℓ = Some γ' -> PInvB γ'.
  Proof.
    intros Hnr [TI SI EP] H; split; [exact (tinvw_step K_eq_dec Σ prog γ γ' ℓ TI H) | exact (sinvw_step γ γ' ℓ SI H)|].
    pose proof (sinvw_wf γ SI) as W.
    pose proof (nfb_of _ _ (step_names γ γ' ℓ TI H)) as NFx.
    destruct ℓ as [c|x|x|x|x|x|x|x|x|x|x|x i|x]; cbn [step] in H.
    - (* OInsert *)
      destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      apply (ep_frameB γ); [exact SI | exact EP | intros; reflexivity | intros; reflexivity | exact NFx |].
      intros m f' Hm; unfold bump, with_fibers, fupd in Hm; cbn in Hm.
      destruct (Nat.eqb_spec m (next γ)); [injection Hm as <-; left; exists None; reflexivity|].
      right; exists f'; auto.
    - (* ODispose *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate]; injection H as <-.
      apply (ep_frameB γ); [exact SI | exact EP | intros; reflexivity | intros; reflexivity | exact NFx |].
      intros m f' Hm; unfold set_fiber, with_fibers, fupd in Hm; cbn in Hm.
      destruct (Nat.eqb_spec m x) as [->|]; [injection Hm as <-; right; exists f; auto | right; exists f'; auto].
    - (* OReset *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [[z|]|P acc w|acc w|acc w z] eqn:Hl; try discriminate; injection H as <-.
      relife SI EP NFx Hx; exact Logic.I.
    - (* LBegin *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [[z|]|P acc w|acc w|acc w z] eqn:Hl;
        repeat match type of H with context [match ?e with _ => _ end] => destruct e end;
        try discriminate; injection H as <-.
      relife SI EP NFx Hx; exists []; split; constructor.
    - (* LStep *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      dif H; [injection H as <- | discriminate].
      revert NFx; destruct P as [| |k a κ|k s P'|c P'].
      + cbn [load_step]; intros NFx; relife SI EP NFx Hx.
        pose proof (ep_keepB γ (set_life Σ γ x f (Active Σ acc w)) x f SI Hx
                      ltac:(intros; reflexivity) ltac:(intros; reflexivity) NFx (EP x f Hx)) as E.
        rewrite Hl in E; exact E.
      + cbn [load_step]; intros NFx; relife SI EP NFx Hx; exact Logic.I.
      + rewrite (load_step_op K_eq_dec Σ prog γ x f k a κ acc w).
        destruct (op_binding K_eq_dec Σ prog γ x f k w) as [b|] eqn:Hob.
        * destruct (run a (next γ) (bst b)) as [[[s' g] o]|] eqn:Hr; intros NFx.
          -- exact (ep_opB γ x f k a κ acc w b s' g o SI EP Hx Hl Hob Hr NFx).
          -- relife SI EP NFx Hx; exact Logic.I.
        * intros NFx; relife SI EP NFx Hx; exact Logic.I.
      + cbn [load_step].
        destruct (kmem K_eq_dec k (provs Σ (prog (fcomp f)))).
        * destruct (binds γ k) as [b0|] eqn:Hb; intros NFx.
          -- relife SI EP NFx Hx; exact Logic.I.
          -- exact (ep_provideB γ x f k s P' acc w SI EP Hx Hl NFx).
        * intros NFx; relife SI EP NFx Hx; exact Logic.I.
      + cbn [load_step]; destruct (conflict K_eq_dec Σ prog γ c); intros NFx.
        * relife SI EP NFx Hx; exact Logic.I.
        * exact (ep_spawnB γ x f c P' acc w SI EP Hx Hl NFx).
    - (* LDivert *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      dif H; [discriminate | injection H as <-].
      relife SI EP NFx Hx; exact Logic.I.
    - (* LLeave *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      dif H; [discriminate | injection H as <-].
      relife SI EP NFx Hx; exact Logic.I.
    - (* LUndo *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|[|u acc] w z] eqn:Hl; try discriminate.
      unheld H.
      destruct u as [k p t g|k p|m]; cbn [undo_step] in H.
      + destruct (binds γ k) as [b|] eqn:Hb; [destruct (Nat.eqb (pid b) p)|];
          injection H as <-; relife SI EP NFx Hx; exact Logic.I.
      + dif H; [discriminate|].
        destruct (binds γ k) as [b|] eqn:Hb; [destruct (Nat.eqb (pid b) p)|];
          injection H as <-; relife SI EP NFx Hx; exact Logic.I.
      + destruct (fibers γ m); [discriminate | injection H as <-].
        relife SI EP NFx Hx; exact Logic.I.
    - (* LRetireChild *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|[|u acc] w z] eqn:Hl; try discriminate.
      destruct u as [k p t g|k p|m]; try discriminate.
      destruct (fibers γ m) as [g|] eqn:Hm; [|discriminate].
      dif H; [discriminate | injection H as <-].
      apply (ep_frameB γ); [exact SI | exact EP | intros; reflexivity | intros; reflexivity | exact NFx |].
      intros m' f' Hm'; unfold set_fiber, with_fibers, fupd in Hm'; cbn in Hm'.
      destruct (Nat.eqb_spec m' m) as [->|]; [injection Hm' as <-; right; exists g; auto | right; exists f'; auto].
    - (* LUnloaded *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|[|u acc] w z] eqn:Hl; try discriminate; injection H as <-.
      relife SI EP NFx Hx; exact Logic.I.
    - (* LRemove *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      dif H; [injection H as <- | discriminate].
      apply (ep_frameB γ); [exact SI | exact EP | intros; reflexivity | intros; reflexivity | exact NFx |].
      intros m f' Hm; unfold with_fibers, fupd in Hm; cbn in Hm.
      destruct (Nat.eqb_spec m x); [discriminate | right; exists f'; auto].
    - exfalso; exact (Hnr x i eq_refl).
    - (* ORestart *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (disposed f); [discriminate|].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate; injection H as <-;
      (relife SI EP NFx Hx; exact Logic.I).
  Qed.

  (** ** Spawned children stay alive, roots stay: the core's proofs, from [SInv] *)
  Lemma sl_stepS_w (γ γ' : State) ℓ :
    TInvW K_eq_dec Σ prog γ -> SInvW γ -> SLInv γ -> is_lifecycle ℓ -> step γ ℓ = Some γ' -> SLInv γ'.
  Proof.
    intros TI SI SL (n0 & Hlab) H.
    pose proof (sinvw_wf γ SI) as W.
    pose proof (tw_so K_eq_dec Σ prog γ TI) as SO.
    assert (NotHead : forall f, (forall acc w z u, life f <> Unloading Σ (u :: acc) w z) ->
                        forall m, ~ HeadSpawn (life f) m).
    { intros f Hf m (acc & w & z & E); exact (Hf acc w z _ E). }
    destruct ℓ as [c|x|x|x|x|x|x|x|x|x|x|x i|x];
      try (exfalso; cbn in Hlab; intuition discriminate); cbn [step] in H.
    - (* LBegin *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [[z|]|P acc w|acc w|acc w z] eqn:Hl;
        repeat match type of H with context [match ?e with _ => _ end] => destruct e end;
        try discriminate; injection H as <-.
      apply (sl_relife γ γ x f); [exact SL | reflexivity | exact Hx | intros m [] | constructor].
    - (* LStep *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      dif H; [injection H as <- | discriminate].
      assert (Nh : forall m, ~ HeadSpawn (life f) m) by (apply NotHead; rewrite Hl; discriminate).
      assert (Same : forall γ1 (l : Life), fibers γ1 = fibers γ -> spawns (acc_of l) = spawns acc ->
                SLInv (set_life Σ γ1 x f l)).
      { intros γ1 l E Es; apply (sl_same γ γ1 x f l SL E Hx Nh); rewrite Hl; exact Es. }
      destruct P as [| |k a κ|k s P'|c P'].
      + apply Same; reflexivity.
      + apply Same; reflexivity.
      + rewrite (load_step_op K_eq_dec Σ prog γ x f k a κ acc w).
        destruct (op_binding K_eq_dec Σ prog γ x f k w) as [b|]; [|apply Same; reflexivity].
        destruct (run a (next γ) (bst b)) as [[[s' g] o]|]; apply Same; reflexivity.
      + cbn [load_step].
        destruct (kmem K_eq_dec k (provs Σ (prog (fcomp f)))); [|apply Same; reflexivity].
        destruct (binds γ k); apply Same; reflexivity.
      + cbn [load_step]; destruct (conflict K_eq_dec Σ prog γ c); [apply Same; reflexivity|].
        exact (sl_spawn_w γ x f c P' acc w SI SL Hx Hl).
    - (* LDivert *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      dif H; [discriminate | injection H as <-].
      apply (sl_same γ γ x f); [exact SL | reflexivity | exact Hx | apply NotHead; rewrite Hl; discriminate
                               | rewrite Hl; reflexivity].
    - (* LLeave *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      dif H; [discriminate | injection H as <-].
      apply (sl_same γ γ x f); [exact SL | reflexivity | exact Hx | apply NotHead; rewrite Hl; discriminate
                               | rewrite Hl; reflexivity].
    - (* LUndo *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|[|u acc] w z] eqn:Hl; try discriminate.
      unheld H.
      destruct (undo_step_shape K_eq_dec Σ γ γ' x f u acc w z H) as (γ1 & -> & E).
      pose proof (sl_nodup _ SL x f Hx) as N; rewrite Hl in N.
      assert (Nt : NoDup (spawns acc) /\ (forall m, u = USpawn Σ m -> ~ In m (spawns acc))).
      { destruct u as [k p t g|k p|m0]; cbn in N; [split; [exact N | discriminate] | split; [exact N | discriminate]|].
        apply NoDup_cons_iff in N as [N1 N2]; split; [exact N2 | intros m [= <-]; exact N1]. }
      apply (sl_relife γ γ1 x f); [exact SL | exact E | exact Hx | | exact (proj1 Nt)].
      intros m Hin; right; apply (live_kept γ x f m SL Hx).
      + rewrite Hl; destruct u as [k p t g|k p|m0]; cbn; [exact Hin | exact Hin | right; exact Hin].
      + rewrite Hl; intros (a1 & w1 & z1 & E1); injection E1 as Eu _ _ _.
        exact (proj2 Nt m Eu Hin).
    - (* LRetireChild *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|[|u acc] w z] eqn:Hl; try discriminate.
      destruct u as [k p t g|k p|m0]; try discriminate.
      destruct (fibers γ m0) as [g|] eqn:Hm0; [|discriminate].
      dif H; [discriminate | injection H as <-].
      assert (Hx0 : In (USpawn Σ m0) (acc_of (life f))) by (rewrite Hl; left; reflexivity).
      pose proof (SO x f m0 g Hx Hx0 Hm0) as Pg.
      assert (F : forall m, fibers (set_fiber Σ γ m0 (mkFiber Σ (fcomp g) (parent g) true (life g))) m =
                  if Nat.eqb m m0 then Some (mkFiber Σ (fcomp g) (parent g) true (life g)) else fibers γ m)
        by (intros; reflexivity).
      assert (LV : forall m, m <> m0 -> Live γ m ->
                 Live (set_fiber Σ γ m0 (mkFiber Σ (fcomp g) (parent g) true (life g))) m).
      { intros m Hne (fm & Hm & Hd); exists fm; rewrite F, (proj2 (Nat.eqb_neq m m0) Hne); auto. }
      split.
      + intros n fn m Hn Hin; rewrite F in Hn; destruct (Nat.eqb_spec n m0) as [->|Hne].
        * injection Hn as <-; cbn in Hin.
          destruct (sl_live _ SL m0 g m Hm0 Hin) as [Hh|Hlv]; [left; exact Hh | right].
          apply LV; [|exact Hlv]; intros ->.
          destruct Hlv as (fm & Hm & _); rewrite Hm0 in Hm; injection Hm as <-.
          apply in_spawns in Hin; pose proof (SO m0 g m0 g Hm0 Hin Hm0) as Pm.
          pose proof (sl_par _ SL m0 g m0 Hm0 Pm); lia.
        * destruct (sl_live _ SL n fn m Hn Hin) as [Hh|Hlv]; [left; exact Hh|].
          destruct (Nat.eq_dec m m0) as [->|Hne'].
          -- apply in_spawns in Hin; pose proof (SO n fn m0 g Hn Hin Hm0) as Pn.
             rewrite Pg in Pn; injection Pn as <-; rewrite Hx in Hn; injection Hn as <-.
             left; rewrite Hl; do 3 eexists; reflexivity.
          -- right; exact (LV m Hne' Hlv).
      + intros n fn Hn; rewrite F in Hn; destruct (Nat.eqb_spec n m0) as [->|];
          [injection Hn as <-; exact (sl_nodup _ SL m0 g Hm0) | exact (sl_nodup _ SL n fn Hn)].
      + intros m fm q Hm Hq; rewrite F in Hm; destruct (Nat.eqb_spec m m0) as [->|];
          [injection Hm as <-; exact (sl_par _ SL m0 g q Hm0 Hq) | exact (sl_par _ SL m fm q Hm Hq)].
    - (* LUnloaded *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|[|u acc] w z] eqn:Hl; try discriminate; injection H as <-.
      apply (sl_relife γ γ x f); [exact SL | reflexivity | exact Hx | intros m [] | constructor].
    - (* LRemove *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      destruct (disposed f) eqn:Hd; [|discriminate].
      dif H; [injection H as <- | discriminate].
      assert (F : forall m, fibers (with_fibers Σ γ (fupd Σ (fibers γ) x None)) m =
                  if Nat.eqb m x then None else fibers γ m) by (intros; reflexivity).
      split.
      + intros n fn m Hn Hin; rewrite F in Hn; destruct (Nat.eqb_spec n x); [discriminate|].
        destruct (sl_live _ SL n fn m Hn Hin) as [Hh|(fm & Hm & Hdm)]; [left; exact Hh | right].
        destruct (Nat.eqb_spec m x) as [->|Hne].
        * rewrite Hx in Hm; injection Hm as <-; congruence.
        * exists fm; rewrite F, (proj2 (Nat.eqb_neq m x) Hne); auto.
      + intros n fn Hn; rewrite F in Hn; destruct (Nat.eqb_spec n x); [discriminate | exact (sl_nodup _ SL n fn Hn)].
      + intros m fm q Hm Hq; rewrite F in Hm; destruct (Nat.eqb_spec m x); [discriminate | exact (sl_par _ SL m fm q Hm Hq)].
  Qed.

  Lemma sl_stepS (γ γ' : State) ℓ :
    SInv γ -> SLInv γ -> is_lifecycle ℓ -> step γ ℓ = Some γ' -> SLInv γ'.
  Proof. intros SI; exact (sl_stepS_w γ γ' ℓ (c0_t K_eq_dec Σ prog γ (s_c _ SI)) (sinv_sinvw γ SI)). Qed.

  Lemma rk_stepS_w (γ γ' : State) ℓ :
    TInvW K_eq_dec Σ prog γ -> SInvW γ -> is_lifecycle ℓ -> step γ ℓ = Some γ' -> RootKeep γ γ'.
  Proof.
    intros TI SI (n0 & Hlab) H.
    pose proof (sinvw_wf γ SI) as W.
    pose proof (tw_so K_eq_dec Σ prog γ TI) as SO.
    destruct ℓ as [c|x|x|x|x|x|x|x|x|x|x|x i|x];
      try (exfalso; cbn in Hlab; intuition discriminate); cbn [step] in H.
    - (* LBegin *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [[z|]|P acc w|acc w|acc w z] eqn:Hl;
        repeat match type of H with context [match ?e with _ => _ end] => destruct e end;
        try discriminate; injection H as <-.
      exact (rk_relife γ γ x f _ eq_refl Hx).
    - (* LStep *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      dif H; [injection H as <- | discriminate].
      destruct P as [| |k a κ|k s P'|c P'].
      + exact (rk_relife γ γ x f _ eq_refl Hx).
      + exact (rk_relife γ γ x f _ eq_refl Hx).
      + rewrite (load_step_op K_eq_dec Σ prog γ x f k a κ acc w).
        destruct (op_binding K_eq_dec Σ prog γ x f k w) as [b|]; [|exact (rk_relife γ γ x f _ eq_refl Hx)].
        destruct (run a (next γ) (bst b)) as [[[s' g] o]|]; apply (rk_relife γ); [reflexivity | exact Hx | reflexivity | exact Hx].
      + cbn [load_step].
        destruct (kmem K_eq_dec k (provs Σ (prog (fcomp f)))); [|exact (rk_relife γ γ x f _ eq_refl Hx)].
        destruct (binds γ k); apply (rk_relife γ); [reflexivity | exact Hx | reflexivity | exact Hx].
      + cbn [load_step]; destruct (conflict K_eq_dec Σ prog γ c); [exact (rk_relife γ γ x f _ eq_refl Hx)|].
        set (γ1 := bump Σ (with_fibers Σ γ (fupd Σ (fibers γ) (next γ)
                     (Some (mkFiber Σ c (Some x) false (Inactive Σ None)))))).
        pose proof (wf_names K_eq_dec Σ prog γ W x f Hx) as Hxlt.
        apply (rk_trans γ γ1).
        * split.
          -- intros m f' Hm Hp; unfold γ1, bump, with_fibers, fupd in Hm; cbn in Hm.
             destruct (Nat.eqb_spec m (next γ)); [injection Hm as <-; discriminate | exists f'; auto].
          -- intros m f0 Hm Hp Hd; exists f0; split; [|auto].
             pose proof (wf_names K_eq_dec Σ prog γ W m f0 Hm).
             unfold γ1, bump, with_fibers, fupd; cbn; rewrite (proj2 (Nat.eqb_neq m (next γ)) ltac:(lia)); exact Hm.
        * apply (rk_relife γ1 γ1); [reflexivity|].
          unfold γ1, bump, with_fibers, fupd; cbn; rewrite (proj2 (Nat.eqb_neq x (next γ)) ltac:(lia)); exact Hx.
    - (* LDivert *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      dif H; [discriminate | injection H as <-]; exact (rk_relife γ γ x f _ eq_refl Hx).
    - (* LLeave *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      dif H; [discriminate | injection H as <-]; exact (rk_relife γ γ x f _ eq_refl Hx).
    - (* LUndo *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|[|u acc] w z] eqn:Hl; try discriminate.
      unheld H.
      destruct (undo_step_shape K_eq_dec Σ γ γ' x f u acc w z H) as (γ1 & -> & E).
      exact (rk_relife γ γ1 x f _ E Hx).
    - (* LRetireChild *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|[|u acc] w z] eqn:Hl; try discriminate.
      destruct u as [k p t g|k p|m0]; try discriminate.
      destruct (fibers γ m0) as [g|] eqn:Hm0; [|discriminate].
      dif H; [discriminate | injection H as <-].
      assert (Hx0 : In (USpawn Σ m0) (acc_of (life f))) by (rewrite Hl; left; reflexivity).
      pose proof (SO x f m0 g Hx Hx0 Hm0) as Pg.
      split.
      + intros m f' Hm Hp; unfold set_fiber, with_fibers, fupd in Hm; cbn in Hm.
        destruct (Nat.eqb_spec m m0) as [->|]; [injection Hm as <-; cbn in Hp; congruence | exists f'; auto].
      + intros m f0 Hm Hp Hd; unfold set_fiber, with_fibers, fupd; cbn.
        destruct (Nat.eqb_spec m m0) as [->|]; [congruence | exists f0; auto].
    - (* LUnloaded *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|[|u acc] w z] eqn:Hl; try discriminate; injection H as <-.
      exact (rk_relife γ γ x f _ eq_refl Hx).
    - (* LRemove *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      destruct (disposed f) eqn:Hd; [|discriminate].
      dif H; [injection H as <- | discriminate].
      split.
      + intros m f' Hm Hp; unfold with_fibers, fupd in Hm; cbn in Hm.
        destruct (Nat.eqb_spec m x); [discriminate | exists f'; auto].
      + intros m f0 Hm Hp Hd0; unfold with_fibers, fupd; cbn.
        destruct (Nat.eqb_spec m x) as [->|]; [congruence | exists f0; auto].
  Qed.

  Lemma rk_stepS (γ γ' : State) ℓ : SInv γ -> is_lifecycle ℓ -> step γ ℓ = Some γ' -> RootKeep γ γ'.
  Proof. intros SI; exact (rk_stepS_w γ γ' ℓ (c0_t K_eq_dec Σ prog γ (s_c _ SI)) (sinv_sinvw γ SI)). Qed.

  Lemma sl_insertS_w (γ γ' : State) c :
    SInvW γ -> SLInv γ -> step γ (OInsert c) = Some γ' -> SLInv γ'.
  Proof.
    intros SI SL H; cbn [Calculus.step] in H.
    destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
    pose proof (sinvw_wf γ SI) as W.
    set (nf := mkFiber Σ c None false (Inactive Σ None)).
    assert (F : forall m, fibers (bump Σ (with_fibers Σ γ (fupd Σ (fibers γ) (next γ) (Some nf)))) m =
                          if Nat.eqb m (next γ) then Some nf else fibers γ m) by (intros; reflexivity).
    assert (LV : forall m, Live γ m -> Live (bump Σ (with_fibers Σ γ (fupd Σ (fibers γ) (next γ) (Some nf)))) m).
    { intros m (fm & Hm & Hd); exists fm; split; [|exact Hd]; rewrite F.
      pose proof (wf_names K_eq_dec Σ prog γ W m fm Hm).
      rewrite (proj2 (Nat.eqb_neq m (next γ)) ltac:(lia)); exact Hm. }
    split.
    - intros n fn m Hn Hin; rewrite F in Hn; destruct (Nat.eqb_spec n (next γ)).
      + injection Hn as <-; cbn in Hin; destruct Hin.
      + destruct (sl_live _ SL n fn m Hn Hin) as [A|A]; [left; exact A | right; exact (LV m A)].
    - intros n fn Hn; rewrite F in Hn; destruct (Nat.eqb_spec n (next γ));
        [injection Hn as <-; constructor | exact (sl_nodup _ SL n fn Hn)].
    - intros m fm q Hm Hq; rewrite F in Hm; destruct (Nat.eqb_spec m (next γ)).
      + injection Hm as <-; discriminate.
      + exact (sl_par _ SL m fm q Hm Hq).
  Qed.

  Lemma sl_insertS (γ γ' : State) c :
    SInv γ -> SLInv γ -> step γ (OInsert c) = Some γ' -> SLInv γ'.
  Proof. intros SI; exact (sl_insertS_w γ γ' c (sinv_sinvw γ SI)). Qed.

  Lemma sl_disposeS_w (γ γ' : State) n f :
    TInvW K_eq_dec Σ prog γ -> SLInv γ -> fibers γ n = Some f -> parent f = None ->
    step γ (ODispose n) = Some γ' -> SLInv γ'.
  Proof.
    intros TI SL Hf Pf H; cbn [Calculus.step] in H; rewrite Hf in H; injection H as <-.
    pose proof (tw_so K_eq_dec Σ prog γ TI) as SO.
    set (f' := mkFiber Σ (fcomp f) (parent f) true (life f)).
    assert (F : forall m, fibers (set_fiber Σ γ n f') m = if Nat.eqb m n then Some f' else fibers γ m)
      by (intros; reflexivity).
    assert (Lf : forall m fm, fibers (set_fiber Σ γ n f') m = Some fm ->
                   exists f0, fibers γ m = Some f0 /\ life fm = life f0 /\ parent fm = parent f0).
    { intros m fm Hm; rewrite F in Hm; destruct (Nat.eqb_spec m n) as [->|].
      - injection Hm as <-; exists f; auto.
      - exists fm; auto. }
    split.
    - intros x fx m Hx Hin; destruct (Lf x fx Hx) as (f0 & H0 & El & _); rewrite El in Hin |- *.
      destruct (sl_live _ SL x f0 m H0 Hin) as [A|(fm & Hm & Hd)]; [left; exact A | right].
      destruct (Nat.eqb_spec m n) as [->|Hne].
      + rewrite Hf in Hm; injection Hm as <-.
        pose proof (SO x f0 n f H0 (proj1 (in_spawns _ _) Hin) Hf); congruence.
      + exists fm; rewrite F, (proj2 (Nat.eqb_neq m n) Hne); auto.
    - intros x fx Hx; destruct (Lf x fx Hx) as (f0 & H0 & El & _); rewrite El; exact (sl_nodup _ SL x f0 H0).
    - intros m fm q Hm Hq; destruct (Lf m fm Hm) as (f0 & H0 & _ & Ep); rewrite Ep in Hq.
      exact (sl_par _ SL m f0 q H0 Hq).
  Qed.

  Lemma sl_disposeS (γ γ' : State) n f :
    SInv γ -> SLInv γ -> fibers γ n = Some f -> parent f = None ->
    step γ (ODispose n) = Some γ' -> SLInv γ'.
  Proof. intros SI; exact (sl_disposeS_w γ γ' n f (c0_t K_eq_dec Σ prog γ (s_c _ SI))). Qed.

  (** ** Final states *)
  Definition FinalB (γ : State) : Prop := PInvB γ /\ settled Σ prog γ /\ NoFailed Σ γ.

  Lemma final_fiberB (γ : State) n f : FinalB γ -> fibers γ n = Some f ->
    life f = Inactive Σ None \/ exists acc w evs, life f = Active Σ acc w /\
      Tr (fcomp f) (rho γ w) evs PDone /\ Corr (proj γ) (fcomp f) w acc evs.
  Proof.
    intros ([_ _ EP] & St & NF) Hn.
    destruct (settled_shape Σ prog γ n f St NF Hn) as [_ [[Hl _]|(acc & w & Hl & _)]].
    - left; exact Hl.
    - right; pose proof (EP n f Hn) as E; rewrite Hl in E; destruct E as (evs & T & Co).
      exists acc, w, evs; auto.
  Qed.

  (** At a final state every item on a bound key is pending on its binding. *)
  Lemma final_itemsB (γ : State) k b p t :
    FinalB γ -> binds γ k = Some b -> Item γ k p t -> p = pid b.
  Proof.
    intros Fi Hb (m & fm & g & Hm & I).
    pose proof (sinvw_wf γ (pb_s _ (proj1 Fi))) as W.
    destruct (final_fiberB γ m fm Fi Hm) as [E|(acc & w & evs & Hl & T & Co)];
      [unfold uacc in I; rewrite E in I; destruct I|].
    unfold uacc in I; rewrite Hl in I; cbn [acc_of] in I; apply in_uops in I.
    pose proof (corr_itemB γ _ w acc evs k p t g Co I) as Hc.
    destruct (kmem K_eq_dec k (cdeps (fcomp fm))).
    - apply lv_In in Hc.
      assert (Hc' : In (k, p) (view_of Σ (life fm))) by (rewrite Hl; exact Hc).
      destruct (wf_view K_eq_dec Σ prog γ W m fm k p Hm Hc') as (b' & Hb' & <- & _); congruence.
    - assert (Hc' : In (UProv Σ k p) (acc_of (life fm))) by (rewrite Hl; exact Hc).
      destruct (wf_uprov K_eq_dec Σ prog γ W m fm k p Hm Hc') as (b' & Hb' & <- & _); congruence.
  Qed.

  (** At a final state, a bound key's pending list replays like the
      fibers' operations at that key, fiber after fiber. *)
  Lemma final_blocksB (γ : State) k b L B s0 s :
    FinalB γ -> next γ <= B -> binds γ k = Some b -> PendList γ k (pid b) L -> Replay L s0 s ->
    exists s', Replay (concat (map (blockAt γ k) (seq 0 B))) s0 s' /\ s ≃ s'.
  Proof.
    intros Fi HB Hb [Hs HL] R.
    pose proof (pb_s _ (proj1 Fi)) as SI.
    apply (replay_shuffle_ex_on (CoPair k) OpUsed Hwb (HCom k) onat_eq_dec (tokOwner γ) L _ s0 s
             (pend_used_w γ k (pid b) L SI (conj Hs HL)) (pend_cross_w γ k (pid b) L SI (conj Hs HL))); [|exact R].
    assert (Own : forall a t, In (a, t) L -> exists m f, tokOwner γ t = Some m /\ fibers γ m = Some f).
    { intros a t Hin; apply HL in Hin as [(m & fm & g & Hm & I) _].
      exists m, fm; split; [exact (tokOwner_spec_w γ m fm k (pid b) t g SI Hm I) | exact Hm]. }
    intros μ; rewrite flab_concat.
    destruct μ as [m|].
    - destruct (fibers γ m) as [fm|] eqn:Hm.
      + rewrite (concat_single _ (seq 0 B) m (seq_NoDup _ _)); cbv beta.
        * rewrite flab_block_w by exact SI; destruct (onat_eq_dec (Some m) (Some m)) as [_|N]; [|contradiction].
          apply sorted_items_eq.
          -- apply ss_filter; exact Hs.
          -- unfold blockAt, itemsAt; rewrite Hm, map_rev; apply ss_rev_nat, itemsF_sorted.
             exact (proj1 (sw_gf _ SI m fm Hm)).
          -- intros [a t]; rewrite in_flab; unfold blockAt, itemsAt; rewrite Hm, <- in_rev, in_itemsF; cbn; split.
             ++ intros [Hin Hlab]; apply HL in Hin as [(m' & fm' & g & Hm' & I) Ho].
                rewrite (tokOwner_spec_w γ m' fm' k (pid b) t g SI Hm' I) in Hlab; injection Hlab as ->.
                rewrite Hm in Hm'; injection Hm' as <-; exists (pid b), g; auto.
             ++ intros (p & g & I & Ho).
                assert (It : Item γ k p t) by (exists m, fm, g; auto).
                pose proof (final_itemsB γ k b p t Fi Hb It) as Ep; subst p.
                split; [apply HL; auto | exact (tokOwner_spec_w γ m fm k (pid b) t g SI Hm I)].
        * apply in_seq; pose proof (wf_names K_eq_dec Σ prog γ (sinvw_wf γ SI) m fm Hm); lia.
        * intros n _ Hn; rewrite flab_block_w by exact SI.
          destruct (onat_eq_dec (Some m) (Some n)); [congruence | reflexivity].
      + rewrite concat_all_nil.
        * apply flab_empty; intros [a t] Hin; cbn; destruct (Own a t Hin) as (m' & f' & Ho & Hf').
          rewrite Ho; intros E; injection E as ->; congruence.
        * intros n _; rewrite flab_block_w by exact SI.
          destruct (onat_eq_dec (Some m) (Some n)) as [E|_]; [|reflexivity].
          injection E as <-; unfold blockAt, itemsAt; rewrite Hm; reflexivity.
    - rewrite concat_all_nil.
      + apply flab_empty; intros [a t] Hin; cbn; destruct (Own a t Hin) as (m' & f' & Ho & _).
        rewrite Ho; discriminate.
      + intros n _; rewrite flab_block_w by exact SI; destruct (onat_eq_dec None (Some n)); [discriminate | reflexivity].
  Qed.

  Definition FinalSB (γ : State) : Prop := FinalB γ /\ SLInv γ.

  Definition CorrespB (la lb : nat -> nat) (γa γb : State) (r : nat) : Prop :=
    forall x na fa, CN la γa na x -> fibers γa na = Some fa -> rank (fcomp fa) < r ->
      exists nb fb, CN lb γb nb x /\ fibers γb nb = Some fb /\ fcomp fb = fcomp fa /\
        is_active Σ (life fb) = is_active Σ (life fa) /\
        forall acca wa evsa accb wb evsb, life fa = Active Σ acca wa -> life fb = Active Σ accb wb ->
          Tr (fcomp fa) (rho γa wa) evsa PDone -> Corr (proj γa) (fcomp fa) wa acca evsa ->
          Tr (fcomp fb) (rho γb wb) evsb PDone -> Corr (proj γb) (fcomp fb) wb accb evsb -> evsa = evsb.

  (** Every root of [γa] has a root of [γb] with the same label and component. *)
  Definition RootsMatchB (la lb : nat -> nat) (γa γb : State) : Prop :=
    forall n fa, fibers γa n = Some fa -> parent fa = None ->
      exists nb fb, fibers γb nb = Some fb /\ parent fb = None /\ lb nb = la n /\ bse (fcomp fb) = bse (fcomp fa).

  (** Corresponding fibers of rank at most [r] with the same base have
      the same component: asked of the caller, given the correspondence
      below [r]. *)
  Definition FillAt (γa γb : State) (r : nat) : Prop :=
    forall na fa nb fb, fibers γa na = Some fa -> fibers γb nb = Some fb ->
      bse (fcomp fb) = bse (fcomp fa) -> rank (fcomp fa) <= r -> fcomp fb = fcomp fa.

  (** [StateConf.transfer], with [Corr] read on the projected states. *)
  Lemma transferB (γa γb : State) ma mb fa fb acca wa accb wb evs k ba :
    WF γa -> WF γb -> fibers γa ma = Some fa -> fibers γb mb = Some fb ->
    life fa = Active Σ acca wa -> life fb = Active Σ accb wb ->
    Corr (proj γa) (fcomp fa) wa acca evs -> Corr (proj γb) (fcomp fb) wb accb evs ->
    binds γa k = Some ba -> owner ba = ma ->
    exists bb, binds γb k = Some bb /\ owner bb = mb /\ inilog γa (pid ba) = inilog γb (pid bb).
  Proof.
    intros Wa Wb Ha Hb La Lb Ca Cb Hba Ho.
    destruct (wf_bind K_eq_dec Σ prog γa Wa k ba Hba) as (fo & Hfo & _ & _ & Hup).
    rewrite Ho, Ha in Hfo; injection Hfo as <-.
    rewrite La in Hup; cbn [acc_of] in Hup.
    pose proof (wf_uprov_unique K_eq_dec Σ prog γa Wa ma fa Ha) as U; rewrite La in U.
    destruct (corr_findB γa _ wa acca evs k (pid ba) Ca U Hup) as (s & Hi & Hf).
    destruct (corr_prov (proj γb) _ wb accb evs k s Cb Hf) as (p & Hin & Hi').
    assert (Hin' : In (UProv Σ k p) (acc_of (life fb))) by (rewrite Lb; exact Hin).
    destruct (wf_uprov K_eq_dec Σ prog γb Wb mb fb k p Hb Hin') as (bb & Hbb & Hp & Hob).
    exists bb; split; [exact Hbb|]; split; [exact Hob|]; rewrite Hi, Hp; symmetry; exact Hi'.
  Qed.

  (** [SpawnConf.bind_move]: a key bound by an Active fiber below rank
      [r] at [γx] is bound by an Active fiber at [γy], with the same
      initial state, once the fibers below [r] correspond. *)
  Lemma bind_moveB lx ly (γx γy : State) r k c bx fo :
    FinalSB γx -> FinalSB γy -> CorrespB lx ly γx γy r ->
    rank c <= r -> In k (cdeps c) -> binds γx k = Some bx ->
    fibers γx (owner bx) = Some fo -> is_active Σ (life fo) = true ->
    exists bb fo', binds γy k = Some bb /\ fibers γy (owner bb) = Some fo' /\
      is_active Σ (life fo') = true /\ inilog γx (pid bx) = inilog γy (pid bb).
  Proof.
    intros Fx Fy IH Hrc Hk Hbx Hfo Hao.
    pose proof (sinvw_wf γx (pb_s _ (proj1 (proj1 Fx)))) as Wx; pose proof (sinvw_wf γy (pb_s _ (proj1 (proj1 Fy)))) as Wy.
    destruct (wf_bind K_eq_dec Σ prog γx Wx k bx Hbx) as (fo0 & Hfo0 & _ & Hkp & _).
    rewrite Hfo in Hfo0; injection Hfo0 as <-.
    assert (Hrk : rank (fcomp fo) < r).
    { pose proof (Hrank (fcomp fo) c (or_introl (ex_intro _ k (conj (kmem_In K_eq_dec k _ Hkp) Hk)))); lia. }
    destruct (cn_total_w lx γx _ fo (pb_s _ (proj1 (proj1 Fx))) (proj2 Fx) Hfo) as [y Hy].
    destruct (IH y _ fo Hy Hfo Hrk) as (oy & foy & _ & Hfoy & _ & Hay & Hev).
    destruct (final_fiberB γx _ fo (proj1 Fx) Hfo) as [E|(accx & wx & evsx & Lx & Tx & Cx)];
      [rewrite E in Hao; discriminate|].
    rewrite Hao in Hay.
    destruct (final_fiberB γy oy foy (proj1 Fy) Hfoy) as [E|(accy & wy & evsy & Ly & Ty & Cy)];
      [rewrite E in Hay; discriminate|].
    pose proof (Hev accx wx evsx accy wy evsy Lx Ly Tx Cx Ty Cy) as <-.
    destruct (transferB γx γy (owner bx) oy fo foy accx wx accy wy evsx k bx Wx Wy Hfo Hfoy Lx Ly Cx Cy Hbx eq_refl)
      as (bb & Hbb & Hob & Hi).
    exists bb, foy; split; [exact Hbb|]; split; [rewrite Hob; exact Hfoy|].
    split; [rewrite Ly; reflexivity | exact Hi].
  Qed.

  (** Two fibers with the same component, whose lower-ranked fibers
      correspond, have the same activity and the same trace. *)
  Lemma corr_pairB la lb (γa γb : State) r na fa nb fb :
    FinalSB γa -> FinalSB γb -> CorrespB la lb γa γb r -> CorrespB lb la γb γa r ->
    fibers γa na = Some fa -> fibers γb nb = Some fb -> fcomp fb = fcomp fa -> rank (fcomp fa) <= r ->
    is_active Σ (life fb) = is_active Σ (life fa) /\
    forall acca wa evsa accb wb evsb, life fa = Active Σ acca wa -> life fb = Active Σ accb wb ->
      Tr (fcomp fa) (rho γa wa) evsa PDone -> Corr (proj γa) (fcomp fa) wa acca evsa ->
      Tr (fcomp fb) (rho γb wb) evsb PDone -> Corr (proj γb) (fcomp fb) wb accb evsb -> evsa = evsb.
  Proof.
    intros Fa Fb IHab IHba Ha Hb Hc Hr.
    pose proof (sinvw_wf γa (pb_s _ (proj1 (proj1 Fa)))) as Wa; pose proof (sinvw_wf γb (pb_s _ (proj1 (proj1 Fb)))) as Wb.
    pose proof (proj1 (proj2 (proj1 Fa))) as Sta; pose proof (proj1 (proj2 (proj1 Fb))) as Stb.
    pose proof (proj2 (proj2 (proj1 Fa))) as NFa; pose proof (proj2 (proj2 (proj1 Fb))) as NFb.
    pose proof (active_iff_w γa na fa Wa Sta NFa Ha) as Aa.
    pose proof (active_iff_w γb nb fb Wb Stb NFb Hb) as Ab.
    rewrite Hc in Ab.
    split.
    - destruct (is_active Σ (life fa)) eqn:Ea, (is_active Σ (life fb)) eqn:Eb; try reflexivity.
      + apply (proj2 Ab); intros k Hk.
        destruct (proj1 Aa eq_refl k Hk) as (b & fo & Hb' & Hfo & Hao).
        destruct (bind_moveB la lb γa γb r k (fcomp fa) b fo Fa Fb IHab Hr Hk Hb' Hfo Hao)
          as (bb & fo' & Hbb & Hfo' & Hao' & _).
        exists bb, fo'; auto.
      + symmetry; apply (proj2 Aa); intros k Hk.
        destruct (proj1 Ab eq_refl k Hk) as (b & fo & Hb' & Hfo & Hao).
        destruct (bind_moveB lb la γb γa r k (fcomp fa) b fo Fb Fa IHba Hr Hk Hb' Hfo Hao)
          as (bb & fo' & Hbb & Hfo' & Hao' & _).
        exists bb, fo'; auto.
    - intros acca wa evsa accb wb evsb La Lb Ta Coa Tb Cob.
      rewrite Hc in Tb.
      apply (tr_done_eq (fcomp fa) (rho γa wa) (rho γb wb)); [|exact Ta | exact Tb].
      intros k Hk.
      destruct (view_active γa na fa acca wa k Wa Sta NFa Ha La Hk) as (ba & foa & Hwa & Hba & Hfoa & Haoa).
      destruct (view_bind γb nb fb accb wb k Wb Hb Lb ltac:(rewrite Hc; exact Hk)) as (bb & Hvb & Hbb).
      destruct (bind_moveB la lb γa γb r k (fcomp fa) ba foa Fa Fb IHab Hr Hk Hba Hfoa Haoa)
        as (bb' & _ & Hbb' & _ & _ & Hi).
      rewrite Hbb in Hbb'; injection Hbb' as <-.
      unfold rho; rewrite Hwa, Hvb; exact Hi.
  Qed.

  (** Roots matched by a relation [Q] on their components, and the two
      ways the caller fills in a component: matched roots, and children of
      parents with the same component and with the same base. *)
  Definition RootsMatchG (Q : C -> C -> Prop) (la lb : nat -> nat) (γa γb : State) : Prop :=
    forall n fa, fibers γa n = Some fa -> parent fa = None ->
      exists nb fb, fibers γb nb = Some fb /\ parent fb = None /\ lb nb = la n /\ Q (fcomp fb) (fcomp fa).

  Definition FillRootAt (Q : C -> C -> Prop) (γa γb : State) (r : nat) : Prop :=
    forall na fa nb fb, fibers γa na = Some fa -> fibers γb nb = Some fb ->
      parent fa = None -> parent fb = None -> Q (fcomp fb) (fcomp fa) -> rank (fcomp fa) <= r -> fcomp fb = fcomp fa.

  Definition FillChildAt (γa γb : State) (r : nat) : Prop :=
    forall na fa pa fpa nb fb pb fpb,
      fibers γa na = Some fa -> parent fa = Some pa -> fibers γa pa = Some fpa ->
      fibers γb nb = Some fb -> parent fb = Some pb -> fibers γb pb = Some fpb -> fcomp fpb = fcomp fpa ->
      bse (fcomp fb) = bse (fcomp fa) -> rank (fcomp fa) <= r -> fcomp fb = fcomp fa.

  Lemma corr_stepG Q la lb (γa γb : State) r :
    FinalSB γa -> FinalSB γb -> RootsMatchG Q la lb γa γb -> FillRootAt Q γa γb r -> FillChildAt γa γb r ->
    CorrespB la lb γa γb r -> CorrespB lb la γb γa r -> CorrespB la lb γa γb (Datatypes.S r).
  Proof.
    intros Fa Fb RM FR FC IHab IHba x na fa CNa Ha Hr.
    assert (Hr' : rank (fcomp fa) <= r) by lia.
    pose proof (pb_t _ (proj1 (proj1 Fb))) as TIb.
    assert (Find : exists nb fb, CN lb γb nb x /\ fibers γb nb = Some fb /\ fcomp fb = fcomp fa).
    { inversion CNa as [n f Hn Hp|n f p fp y j Hn Hp Hfp Hy Hj]; subst; rewrite Ha in Hn; injection Hn as <-.
      - destruct (RM na fa Ha Hp) as (nb & fb & Hfb & Hpb & Hl & Hcb).
        exists nb, fb; split; [rewrite <- Hl; exact (cn_root lb γb nb fb Hfb Hpb)|].
        split; [exact Hfb | exact (FR na fa nb fb Ha Hfb Hp Hpb Hcb Hr')].
      - destruct (final_fiberB γa p fp (proj1 Fa) Hfp) as [E|(accp & wp & evp & Lp & Tp & Cp)].
        { unfold SpawnAt in Hj; rewrite E in Hj; cbn in Hj; destruct j; discriminate. }
        unfold SpawnAt in Hj; rewrite Lp in Hj; cbn [acc_of] in Hj.
        destruct (f2_nth _ _ _ j na (f2_rev _ _ _ (corr_f2B _ _ _ _ _ Cp)) Hj) as (c' & Hc' & Hca).
        pose proof (Hca fa Ha) as Ec.
        assert (Hsp : SpawnIn Σ c' (cbody (fcomp fp))).
        { apply (tr_spawnin _ _ _ _ c' Tp); apply (proj2 (in_rev _ _)); exact (nth_error_In _ _ Hc'). }
        assert (Hrp : rank (fcomp fp) < r).
        { pose proof (Hrank (fcomp fp) c' (or_intror (or_introl Hsp))) as Hlt.
          rewrite <- Ec, Hbse_rank in Hlt; lia. }
        destruct (IHab y p fp Hy Hfp Hrp) as (pb & fpb & CNpb & Hfpb & Hcpb & Hapb & Hevp).
        rewrite Lp in Hapb; cbn in Hapb.
        destruct (final_fiberB γb pb fpb (proj1 Fb) Hfpb) as [E|(accpb & wpb & evpb & Lpb & Tpb & Cpb)];
          [rewrite E in Hapb; discriminate|].
        pose proof (Hevp accp wp evp accpb wpb evpb Lp Lpb Tp Cp Tpb Cpb) as Eev.
        rewrite Eev in Hc'.
        destruct (f2_nth_r _ _ _ j c' (f2_rev _ _ _ (corr_f2B _ _ _ _ _ Cpb)) Hc') as (nb & Hnb & Hcb).
        assert (Inb : In nb (spawns (acc_of (life fpb)))).
        { rewrite Lpb; apply (proj2 (in_rev _ _)); exact (nth_error_In _ _ Hnb). }
        destruct (sl_live _ (proj2 Fb) pb fpb nb Hfpb Inb) as [(a1 & w1 & z1 & E)|(fb & Hfb & _)];
          [rewrite Lpb in E; discriminate|].
        pose proof (tw_so K_eq_dec Σ prog γb TIb pb fpb nb fb Hfpb
                      (proj1 (in_spawns _ _) Inb) Hfb) as Hpar.
        exists nb, fb; split; [|split; [exact Hfb | exact (FC na fa p fp nb fb pb fpb Ha Hp Hfp Hfb Hpar Hfpb Hcpb
                                                    (eq_trans (Hcb fb Hfb) (eq_sym Ec)) Hr')]].
        apply (cn_child lb γb nb fb pb fpb y j Hfb Hpar Hfpb CNpb); unfold SpawnAt; rewrite Lpb; exact Hnb. }
    destruct Find as (nb & fb & CNb & Hb & Hc).
    destruct (corr_pairB la lb γa γb r na fa nb fb Fa Fb IHab IHba Ha Hb Hc Hr') as [Hact Htr].
    exists nb, fb; auto.
  Qed.

  Lemma corr_stepB la lb (γa γb : State) r :
    FinalSB γa -> FinalSB γb -> RootsMatchB la lb γa γb -> FillAt γa γb r ->
    CorrespB la lb γa γb r -> CorrespB lb la γb γa r -> CorrespB la lb γa γb (Datatypes.S r).
  Proof.
    intros Fa Fb RM FL; apply (corr_stepG (fun x y => bse x = bse y)); [exact Fa | exact Fb | exact RM | |].
    - intros na fa nb fb Ha Hb _ _ E Hr; exact (FL na fa nb fb Ha Hb E Hr).
    - intros na fa _ _ nb fb _ _ Ha _ _ Hb _ _ _ E Hr; exact (FL na fa nb fb Ha Hb E Hr).
  Qed.

  Lemma corresp_allB l1 l2 (γ1 γ2 : State) :
    FinalSB γ1 -> FinalSB γ2 -> RootsMatchB l1 l2 γ1 γ2 -> RootsMatchB l2 l1 γ2 γ1 ->
    (forall r, CorrespB l1 l2 γ1 γ2 r -> CorrespB l2 l1 γ2 γ1 r -> FillAt γ1 γ2 r /\ FillAt γ2 γ1 r) ->
    forall r, CorrespB l1 l2 γ1 γ2 r /\ CorrespB l2 l1 γ2 γ1 r.
  Proof.
    intros F1 F2 R12 R21 FL r; induction r as [|r [IH12 IH21]].
    - split; intros x na fa _ _ Hr; lia.
    - destruct (FL r IH12 IH21) as [F12 F21].
      split; [exact (corr_stepB l1 l2 γ1 γ2 r F1 F2 R12 F12 IH12 IH21)
             | exact (corr_stepB l2 l1 γ2 γ1 r F2 F1 R21 F21 IH21 IH12)].
  Qed.

  Lemma corresp_allG Q l1 l2 (γ1 γ2 : State) :
    FinalSB γ1 -> FinalSB γ2 -> RootsMatchG Q l1 l2 γ1 γ2 -> RootsMatchG Q l2 l1 γ2 γ1 ->
    (forall r, CorrespB l1 l2 γ1 γ2 r -> CorrespB l2 l1 γ2 γ1 r ->
       FillRootAt Q γ1 γ2 r /\ FillRootAt Q γ2 γ1 r /\ FillChildAt γ1 γ2 r /\ FillChildAt γ2 γ1 r) ->
    forall r, CorrespB l1 l2 γ1 γ2 r /\ CorrespB l2 l1 γ2 γ1 r.
  Proof.
    intros F1 F2 R12 R21 FL r; induction r as [|r [IH12 IH21]].
    - split; intros x na fa _ _ Hr; lia.
    - destruct (FL r IH12 IH21) as (F12 & F21 & G12 & G21).
      split; [exact (corr_stepG Q l1 l2 γ1 γ2 r F1 F2 R12 F12 G12 IH12 IH21)
             | exact (corr_stepG Q l2 l1 γ2 γ1 r F2 F1 R21 F21 G21 IH21 IH12)].
  Qed.

  (** ** Two final states with matching roots agree up to renaming *)
  (** Correspondence at every rank gives agreement. *)
  (** Stated at any depth [R] above the ranks present in the two states;
      [final_agree_corr] below is the form with a global bound. *)
  Lemma final_agree_corr_r l1 l2 (γ1 γ2 : State) R :
    FinalSB γ1 -> FinalSB γ2 -> RootInj l1 γ1 -> RootInj l2 γ2 ->
    (forall n f, fibers γ1 n = Some f -> rank (fcomp f) < R) ->
    (forall n f, fibers γ2 n = Some f -> rank (fcomp f) < R) ->
    CorrespB l1 l2 γ1 γ2 R -> CorrespB l2 l1 γ2 γ1 R ->
    AgreeL l1 l2 γ1 γ2.
  Proof.
    intros F1 F2 RI1 RI2 Hr1 Hr2 C12 C21; unfold AgreeL.
    pose proof (proj2 F1) as S1; pose proof (proj2 F2) as S2.
    pose proof (proj1 (proj1 F1)) as P1; pose proof (proj1 (proj1 F2)) as P2.
    pose proof (pb_s _ P1) as SI1; pose proof (pb_s _ P2) as SI2.
    pose proof (sinvw_wf γ1 SI1) as W1; pose proof (sinvw_wf γ2 SI2) as W2.
    (* owners correspond *)
    assert (Own : forall la lb (γa γb : State) (Fa : FinalSB γa) (Fb : FinalSB γb),
              (forall n f, fibers γa n = Some f -> rank (fcomp f) < R) ->
              CorrespB la lb γa γb R ->
              forall k ba x, binds γa k = Some ba -> CN la γa (owner ba) x ->
              exists bb, binds γb k = Some bb /\ CN lb γb (owner bb) x).
    { intros la lb γa γb Fa Fb Hra Cab k ba x Hba Hx.
      pose proof (sinvw_wf γa (pb_s _ (proj1 (proj1 Fa)))) as Wa; pose proof (sinvw_wf γb (pb_s _ (proj1 (proj1 Fb)))) as Wb.
      destruct (wf_bind K_eq_dec Σ prog γa Wa k ba Hba) as (fo & Hfo & _ & _ & Hup).
      destruct (final_fiberB γa _ fo (proj1 Fa) Hfo) as [E|(acc & w & evs & Lo & To & Co)];
        [rewrite E in Hup; destruct Hup|].
      destruct (Cab x _ fo Hx Hfo (Hra _ _ Hfo)) as (ob & fob & CNb & Hfob & _ & Ha & Hev).
      rewrite Lo in Ha; cbn in Ha.
      destruct (final_fiberB γb ob fob (proj1 Fb) Hfob) as [E|(accb & wb & evsb & Lb & Tb & Cb)];
        [rewrite E in Ha; discriminate|].
      pose proof (Hev acc w evs accb wb evsb Lo Lb To Co Tb Cb) as <-.
      destruct (transferB γa γb (owner ba) ob fo fob acc w accb wb evs k ba Wa Wb Hfo Hfob Lo Lb Co Cb Hba eq_refl)
        as (bb & Hbb & Hob & _).
      exists bb; split; [exact Hbb | rewrite Hob; exact CNb]. }
    split; [intros n f H; exact (cn_total_w l1 γ1 n f SI1 S1 H)|].
    split; [intros n f H; exact (cn_total_w l2 γ2 n f SI2 S2 H)|].
    split; [intros n x x'; exact (cn_fun l1 γ1 n x x' S1)|].
    split; [intros n x x'; exact (cn_fun l2 γ2 n x x' S2)|].
    split.
    { intros x n1 f1 Hx H1; destruct (C12 x n1 f1 Hx H1 (Hr1 _ _ H1)) as (n2 & f2 & A & B & C' & D & _).
      exists n2, f2; auto. }
    split.
    { intros x n2 f2 Hx H2; destruct (C21 x n2 f2 Hx H2 (Hr2 _ _ H2)) as (n1 & f1 & A & B & C' & D & _).
      exists n1, f1; auto. }
    split; [exact (Own l1 l2 γ1 γ2 F1 F2 Hr1 C12)|].
    split; [exact (Own l2 l1 γ2 γ1 F2 F1 Hr2 C21)|].
    (* service states *)
    intros k b1 b2 Hb1 Hb2.
    destruct (sw_inv _ SI1 k b1 Hb1) as (s01 & L1 & s1 & Hi1 & PL1 & Rp1 & E1).
    destruct (sw_inv _ SI2 k b2 Hb2) as (s02 & L2 & s2 & Hi2 & PL2 & Rp2 & E2).
    (* the same initial state *)
    destruct (wf_bind K_eq_dec Σ prog γ1 W1 k b1 Hb1) as (fo1 & Hfo1 & _ & _ & Hup1).
    destruct (wf_bind K_eq_dec Σ prog γ2 W2 k b2 Hb2) as (fo2 & Hfo2 & _ & _ & Hup2).
    destruct (cn_total_w l1 γ1 _ fo1 SI1 S1 Hfo1) as [x Hx].
    destruct (Own l1 l2 γ1 γ2 F1 F2 Hr1 C12 k b1 x Hb1 Hx) as (b2' & Hb2' & Hx2).
    rewrite Hb2 in Hb2'; injection Hb2' as <-.
    destruct (C12 x _ fo1 Hx Hfo1 (Hr1 _ _ Hfo1)) as (o2 & fo2' & CN2 & Hfo2' & Hc0 & Ha0 & Htr).
    rewrite <- (cn_inj l2 γ2 _ _ x RI2 Hx2 CN2) in Hfo2'; rewrite Hfo2 in Hfo2'; injection Hfo2' as <-.
    destruct (final_fiberB γ1 _ fo1 (proj1 F1) Hfo1) as [E|(acc1 & w1 & evs1 & L1' & T1 & C1)];
      [rewrite E in Hup1; destruct Hup1|].
    destruct (final_fiberB γ2 _ fo2 (proj1 F2) Hfo2) as [E|(acc2 & w2 & evs2 & L2' & T2 & C2)];
      [rewrite E in Hup2; destruct Hup2|].
    pose proof (Htr acc1 w1 evs1 acc2 w2 evs2 L1' L2' T1 C1 T2 C2) as Eev.
    pose proof (wf_uprov_unique K_eq_dec Σ prog γ1 W1 _ fo1 Hfo1) as U1; rewrite L1' in U1, Hup1.
    pose proof (wf_uprov_unique K_eq_dec Σ prog γ2 W2 _ fo2 Hfo2) as U2; rewrite L2' in U2, Hup2.
    destruct (corr_findB γ1 _ w1 acc1 evs1 k (pid b1) C1 U1 Hup1) as (s1' & Hi1' & Hf1).
    destruct (corr_findB γ2 _ w2 acc2 evs2 k (pid b2) C2 U2 Hup2) as (s2' & Hi2' & Hf2).
    assert (s02 = s01) by (rewrite Eev in Hf1; congruence); subst s02.
    (* the same operations, along the renaming, fiber by fiber *)
    destruct (final_blocksB γ1 k b1 L1 (next γ1) s01 s1 (proj1 F1) (le_n _) Hb1 PL1 Rp1) as (x1 & X1 & Ex1).
    destruct (final_blocksB γ2 k b2 L2 (next γ2) s01 s2 (proj1 F2) (le_n _) Hb2 PL2 Rp2) as (x2 & X2 & Ex2).
    assert (EM : Permutation (filter nonnil (map (map fst) (map (blockAt γ1 k) (seq 0 (next γ1)))))
                             (filter nonnil (map (map fst) (map (blockAt γ2 k) (seq 0 (next γ2)))))).
    { rewrite !map_map.
      apply (perm_bij_blocks _ _ (fun a b => exists x, CN l1 γ1 a x /\ CN l2 γ2 b x));
        [apply seq_NoDup | apply seq_NoDup | | | | |].
      - intros a _; unfold blockAt, itemsAt; destruct (fibers γ1 a) as [fa|] eqn:Ha; [|left; reflexivity].
        right; destruct (cn_total_w l1 γ1 a fa SI1 S1 Ha) as [y Hy].
        destruct (C12 y a fa Hy Ha (Hr1 _ _ Ha)) as (b & fb & Hyb & Hb & _).
        exists b; split; [apply in_seq; pose proof (wf_names K_eq_dec Σ prog γ2 W2 b fb Hb); lia | exists y; auto].
      - intros b _; unfold blockAt, itemsAt; destruct (fibers γ2 b) as [fb|] eqn:Hb; [|left; reflexivity].
        right; destruct (cn_total_w l2 γ2 b fb SI2 S2 Hb) as [y Hy].
        destruct (C21 y b fb Hy Hb (Hr2 _ _ Hb)) as (a & fa & Hya & Ha & _).
        exists a; split; [apply in_seq; pose proof (wf_names K_eq_dec Σ prog γ1 W1 a fa Ha); lia | exists y; auto].
      - intros a b b' (y & Ha & Hb) (y' & Ha' & Hb').
        rewrite (cn_fun l1 γ1 a y y' S1 Ha Ha') in Hb; exact (cn_inj l2 γ2 b b' y' RI2 Hb Hb').
      - intros a a' b (y & Ha & Hb) (y' & Ha' & Hb').
        rewrite (cn_fun l2 γ2 b y y' S2 Hb Hb') in Ha; exact (cn_inj l1 γ1 a a' y' RI1 Ha Ha').
      - intros a b (y & Ha & Hb).
        destruct (cn_present l1 γ1 a y Ha) as [fa Hfa]; destruct (cn_present l2 γ2 b y Hb) as [fb Hfb].
        destruct (C12 y a fa Ha Hfa (Hr1 _ _ Hfa)) as (b' & fb' & Hb' & Hfb' & _ & Hact & Htr').
        rewrite <- (cn_inj l2 γ2 _ _ y RI2 Hb Hb') in Hfb'; rewrite Hfb in Hfb'; injection Hfb' as <-.
        unfold blockAt, itemsAt; rewrite Hfa, Hfb, !map_rev; f_equal.
        destruct (final_fiberB γ1 a fa (proj1 F1) Hfa) as [Ea|(acca & wa & evsa & La & Ta & Ca)];
          destruct (final_fiberB γ2 b fb (proj1 F2) Hfb) as [Eb|(accb & wb & evsb & Lb & Tb & Cb)].
        + unfold uacc; rewrite Ea, Eb; reflexivity.
        + rewrite Ea, Lb in Hact; discriminate.
        + rewrite La, Eb in Hact; discriminate.
        + unfold uacc; rewrite La, Lb; cbn [acc_of].
          rewrite (corr_opsB γ1 _ _ _ _ k Ca), (corr_opsB γ2 _ _ _ _ k Cb); f_equal.
          exact (Htr' acca wa evsa accb wb evsb La Lb Ta Ca Tb Cb). }
    pose proof (replay_blocks_on (CoPair k) OpUsed Hwb HTI (CoPair_sym k) (HCom k) _ _ s01 x1 x2
                  (blocks_used_w γ1 k _ SI1) (blocks_cross_w γ1 k _ SI1 (seq_NoDup _ _)) EM X1 X2) as Es.
    transitivity s1; [exact E1|]; transitivity x1; [exact Ex1|]; transitivity x2; [exact Es|].
    transitivity s2; symmetry; assumption.
  Qed.

  Lemma final_agree_corr l1 l2 (γ1 γ2 : State) :
    FinalSB γ1 -> FinalSB γ2 -> RootInj l1 γ1 -> RootInj l2 γ2 ->
    CorrespB l1 l2 γ1 γ2 (Datatypes.S Rb) -> CorrespB l2 l1 γ2 γ1 (Datatypes.S Rb) ->
    AgreeL l1 l2 γ1 γ2.
  Proof.
    intros F1 F2 RI1 RI2.
    assert (Hr : forall (γ : State) n f, fibers γ n = Some f -> rank (fcomp f) < Datatypes.S Rb)
      by (intros γ n f _; pose proof (Hbnd (fcomp f)); lia).
    exact (final_agree_corr_r l1 l2 γ1 γ2 _ F1 F2 RI1 RI2 (Hr γ1) (Hr γ2)).
  Qed.

  (** The depth of the rank induction: above every rank present in
      either state. No global bound on the rank is needed. *)
  Lemma depth_spec (γ1 γ2 : State) :
    FinalSB γ1 -> FinalSB γ2 ->
    (forall n f, fibers γ1 n = Some f ->
       rank (fcomp f) < Datatypes.S (max_rank Σ rank γ1 + max_rank Σ rank γ2)) /\
    (forall n f, fibers γ2 n = Some f ->
       rank (fcomp f) < Datatypes.S (max_rank Σ rank γ1 + max_rank Σ rank γ2)).
  Proof.
    intros F1 F2.
    pose proof (sinvw_wf γ1 (pb_s _ (proj1 (proj1 F1)))) as W1.
    pose proof (sinvw_wf γ2 (pb_s _ (proj1 (proj1 F2)))) as W2.
    split; intros n f H.
    - pose proof (max_rank_spec K_eq_dec Σ prog rank γ1 n f W1 H); lia.
    - pose proof (max_rank_spec K_eq_dec Σ prog rank γ2 n f W2 H); lia.
  Qed.

  Theorem final_agreeB l1 l2 (γ1 γ2 : State) :
    FinalSB γ1 -> FinalSB γ2 -> RootInj l1 γ1 -> RootInj l2 γ2 ->
    RootsMatchB l1 l2 γ1 γ2 -> RootsMatchB l2 l1 γ2 γ1 ->
    (forall r, CorrespB l1 l2 γ1 γ2 r -> CorrespB l2 l1 γ2 γ1 r -> FillAt γ1 γ2 r /\ FillAt γ2 γ1 r) ->
    AgreeL l1 l2 γ1 γ2.
  Proof.
    intros F1 F2 RI1 RI2 RM12 RM21 FL.
    destruct (depth_spec γ1 γ2 F1 F2) as [Hr1 Hr2].
    destruct (corresp_allB l1 l2 γ1 γ2 F1 F2 RM12 RM21 FL (Datatypes.S (max_rank Σ rank γ1 + max_rank Σ rank γ2))) as [C12 C21].
    exact (final_agree_corr_r l1 l2 γ1 γ2 _ F1 F2 RI1 RI2 Hr1 Hr2 C12 C21).
  Qed.

  (** Roots matched by [Q]; the caller fills in components. *)
  Theorem final_agreeG Q l1 l2 (γ1 γ2 : State) :
    FinalSB γ1 -> FinalSB γ2 -> RootInj l1 γ1 -> RootInj l2 γ2 ->
    RootsMatchG Q l1 l2 γ1 γ2 -> RootsMatchG Q l2 l1 γ2 γ1 ->
    (forall r, CorrespB l1 l2 γ1 γ2 r -> CorrespB l2 l1 γ2 γ1 r ->
       FillRootAt Q γ1 γ2 r /\ FillRootAt Q γ2 γ1 r /\ FillChildAt γ1 γ2 r /\ FillChildAt γ2 γ1 r) ->
    AgreeL l1 l2 γ1 γ2.
  Proof.
    intros F1 F2 RI1 RI2 RM12 RM21 FL.
    destruct (depth_spec γ1 γ2 F1 F2) as [Hr1 Hr2].
    destruct (corresp_allG Q l1 l2 γ1 γ2 F1 F2 RM12 RM21 FL (Datatypes.S (max_rank Σ rank γ1 + max_rank Σ rank γ2))) as [C12 C21].
    exact (final_agree_corr_r l1 l2 γ1 γ2 _ F1 F2 RI1 RI2 Hr1 Hr2 C12 C21).
  Qed.

End ProjEpisode.
