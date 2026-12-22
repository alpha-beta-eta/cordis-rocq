(** * Confluence with failures, with spawn (errors/DESIGN.md, section 3)

    The core's confluence with spawn ([SpawnConf.spawn_confluence]) asks
    that no fiber has failed at the end. This file gives it with failures
    allowed, under the spawn obligation B of [FailCrux.v]
    (a spawned component that provides keys provides nothing another
    component provides, is never inserted at the root, has one spawner,
    which provides keys, and is spawned at most once on a path), so a
    spawn never conflicts and spawning is never a source of failure.

    - What does not look at failures comes from the core: the spawn-list
      invariant ([SpawnConf.SLInv], [sl_step_w]), canonical names
      ([SpawnConf.CN]), root keeping ([SpawnConf.RootKeep], [rk_step_w],
      [roots_match_e]) and the block lemmas. [Final] is
      [StateConf.FinalE] (no [NoFailed]); a final fiber is Inactive with
      any mark, or Active with a complete ideal trace.
    - The induction along canonical names is the core's too
      ([SpawnConf.final_agree_g]), taken with the failure mark
      ([failmark]), so the correspondence ([Corresp]) also matches failed
      fibers. Only its step is proved here ([corr_pair]): a fiber is
      classified as in [FailConf.failed_same]: no target, Active (its ideal
      trace reaches [Done]), or failed (its ideal trace fails); the two
      runs give it the same initial states, hence the same class.
    - [final_agree]: two final states whose roots match agree up to
      renaming, failed fibers included ([AgreeL], the core's [AgreeLG]
      with the failure mark).
    - [vspawn_confluence]: two quiet runs, with [VClear], from the same
      reachable state agree up to renaming.

    Nothing in the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses Permutation Sorted Wf_nat.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode.
From Cordis Require StateConf SpawnConf.
From CordisErr Require Import IdealFail ViewFail Classify FailCrux StateConfF.
Import ListNotations.

Section SpawnConfF.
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

  Hypothesis Hwb : forall a t, WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : S),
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
  Local Notation tr_done_eq := (@tr_done_eq K K_eq_dec Σ C prog (wb_all _ Hwb)) (only parsing).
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
  Local Notation pinvw_step := (@pinvw_step K K_eq_dec Σ C prog rank Hrank (wb_all _ Hwb) (ui_all _ HUI) (ti_all _ HTI) HRI HCom) (only parsing).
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
  Local Notation SInvW := (@SInvW K K_eq_dec Σ C prog) (only parsing).
  Local Notation sinvw_wf := (@sinvw_wf K K_eq_dec Σ C prog) (only parsing).
  Local Notation sw_inv := (@sw_inv K K_eq_dec Σ C prog) (only parsing).
  Local Notation item_op_w := (@item_op_w K K_eq_dec Σ C prog) (only parsing).
  Local Notation item_unique_w := (@item_unique_w K K_eq_dec Σ C prog) (only parsing).
  Local Notation copair_fibers_w := (@copair_fibers_w K K_eq_dec Σ C prog) (only parsing).
  Local Notation PInvW := (@PInvW K K_eq_dec Σ C prog) (only parsing).
  Local Notation pw_s := (@pw_s K K_eq_dec Σ C prog) (only parsing).
  Local Notation pw_t := (@pw_t K K_eq_dec Σ C prog) (only parsing).
  Local Notation itemsAt := (@StateConf.itemsAt K K_eq_dec Σ C) (only parsing).
  Local Notation blockAt := (@StateConf.blockAt K K_eq_dec Σ C) (only parsing).
  Local Notation flab_concat := (@StateConf.flab_concat Σ) (only parsing).
  Local Notation flab_const := (@StateConf.flab_const Σ) (only parsing).
  Local Notation flab_empty := (@StateConf.flab_empty Σ) (only parsing).
  Local Notation flab_block := (@StateConf.flab_block_w K K_eq_dec Σ C prog) (only parsing).
  Local Notation tokOwner_some := (@StateConf.tokOwner_some K Σ C) (only parsing).
  Local Notation Final := (@StateConf.FinalE K K_eq_dec Σ C prog) (only parsing).
  Local Notation final_fiber := (@StateConf.final_fiber_e K K_eq_dec Σ C prog) (only parsing).
  Local Notation final_items := (@StateConf.final_items_e K K_eq_dec Σ C prog) (only parsing).
  Local Notation final_blocks := (@StateConf.final_blocks_e K K_eq_dec Σ C prog (fun a t _ => Hwb a t) HCom) (only parsing).
  Local Notation lv_some := (@StateConf.lv_some K K_eq_dec) (only parsing).
  Local Notation final_evs := (@StateConf.final_evs_e K K_eq_dec Σ C prog rank Hrank (fun a t _ => Hwb a t)) (only parsing).

  Local Notation Itm := (K * nat * nat * (S -> S))%type.
  Local Ltac dif H := match type of H with context [if ?b then _ else _] => destruct b end.

  (** From the core's [SpawnConf]: what does not look at failures. *)
  Local Notation spawns := (@SpawnConf.spawns K Σ) (only parsing).
  Local Notation in_spawns := (@SpawnConf.in_spawns K Σ) (only parsing).
  Local Notation Live := (@SpawnConf.Live K Σ C) (only parsing).
  Local Notation HeadSpawn := (@SpawnConf.HeadSpawn K Σ C) (only parsing).
  Local Notation SLInv := (@SpawnConf.SLInv K Σ C) (only parsing).
  Local Notation sl_live := (@SpawnConf.sl_live K Σ C) (only parsing).
  Local Notation sl_nodup := (@SpawnConf.sl_nodup K Σ C) (only parsing).
  Local Notation sl_par := (@SpawnConf.sl_par K Σ C) (only parsing).
  Local Notation Build_SLInv := (@SpawnConf.Build_SLInv K Σ C) (only parsing).
  Local Notation live_kept := (@SpawnConf.live_kept K Σ C) (only parsing).
  Local Notation sl_relife := (@SpawnConf.sl_relife K Σ C) (only parsing).
  Local Notation sl_same := (@SpawnConf.sl_same K Σ C) (only parsing).
  Local Notation SpawnAt := (@SpawnConf.SpawnAt K Σ) (only parsing).
  Local Notation CName := SpawnConf.CName (only parsing).
  Local Notation CRoot := SpawnConf.CRoot (only parsing).
  Local Notation CChild := SpawnConf.CChild (only parsing).
  Local Notation CN := (@SpawnConf.CN K Σ C) (only parsing).
  Local Notation cn_root := (@SpawnConf.cn_root K Σ C) (only parsing).
  Local Notation cn_child := (@SpawnConf.cn_child K Σ C) (only parsing).
  Local Notation RootInj := (@SpawnConf.RootInj K Σ C) (only parsing).
  Local Notation cn_present := (@SpawnConf.cn_present K Σ C) (only parsing).
  Local Notation cn_inj := (@SpawnConf.cn_inj K Σ C) (only parsing).
  Local Notation cn_fun := (@SpawnConf.cn_fun K Σ C) (only parsing).
  Local Notation evsp := (@SpawnConf.evsp K Σ C) (only parsing).
  Local Notation CompAt := (@SpawnConf.CompAt K Σ C) (only parsing).
  Local Notation corr_f2 := (@SpawnConf.corr_f2 K K_eq_dec Σ C prog) (only parsing).
  Local Notation f2_rev := SpawnConf.f2_rev (only parsing).
  Local Notation f2_nth := SpawnConf.f2_nth (only parsing).
  Local Notation f2_nth_r := SpawnConf.f2_nth_r (only parsing).
  Local Notation tr_sub := (@SpawnConf.tr_sub K K_eq_dec Σ C prog) (only parsing).
  Local Notation tr_spawnin := (@SpawnConf.tr_spawnin K K_eq_dec Σ C prog) (only parsing).
  Local Notation view_bind := (@SpawnConf.view_bind K K_eq_dec Σ C prog) (only parsing).
  Local Notation RootsMatch := (@SpawnConf.RootsMatch K Σ C) (only parsing).
  Local Notation RootKeep := (@SpawnConf.RootKeep K Σ C) (only parsing).
  Local Notation rk_refl := (@SpawnConf.rk_refl K Σ C) (only parsing).
  Local Notation rk_trans := (@SpawnConf.rk_trans K Σ C) (only parsing).
  Local Notation rk_relife := (@SpawnConf.rk_relife K Σ C) (only parsing).
  Local Notation filter_nonnil_nil := SpawnConf.filter_nonnil_nil (only parsing).
  Local Notation perm_bij_blocks := SpawnConf.perm_bij_blocks (only parsing).
  Local Notation sl_spawn := (@SpawnConf.sl_spawn_w K K_eq_dec Σ C prog) (only parsing).
  Local Notation sl_step := (@SpawnConf.sl_step_w K K_eq_dec Σ C prog) (only parsing).
  Local Notation lrun_sl := (@SpawnConf.lrun_sl_w K K_eq_dec Σ C prog rank Hrank (fun a t _ => Hwb a t) HUI (fun a t t' s _ => HTI a t t' s) HRI HCom) (only parsing).
  Local Notation cn_total := (@SpawnConf.cn_total_w K K_eq_dec Σ C prog) (only parsing).
  Local Notation rk_step := (@SpawnConf.rk_step_w K K_eq_dec Σ C prog) (only parsing).
  Local Notation lrun_rk := (@SpawnConf.lrun_rk_w K K_eq_dec Σ C prog rank Hrank (fun a t _ => Hwb a t) HUI (fun a t t' s _ => HTI a t t' s) HRI HCom) (only parsing).
  Local Notation blocks_cross := (@SpawnConf.blocks_cross_w K K_eq_dec Σ C prog) (only parsing).
  Local Notation roots_match := (@SpawnConf.roots_match_e K K_eq_dec Σ C prog) (only parsing).

  (** ** Corresponding final states *)
  Definition FinalS (γ : State) : Prop := Final γ /\ SLInv γ.

  Definition failedb (l : Life) : bool :=
    match l with Inactive _ (Some _) => true | _ => false end.

  (** The error mark of a failed fiber; [None] for every other life. *)
  Definition failmark (l : Life) : option Err :=
    match l with Inactive _ (Some e) => Some e | _ => None end.

  Lemma failmark_failedb l1 l2 : failmark l1 = failmark l2 -> failedb l1 = failedb l2.
  Proof. destruct l1 as [[|]| | |], l2 as [[|]| | |]; cbn; congruence. Qed.

  (** A failed fiber of a final state fails ideally under its target, with
      its mark ([FailCrux.quiet_failed_mark]). *)
  Definition FailChar (γ : State) : Prop :=
    forall n f e, fibers γ n = Some f -> life f = Inactive Σ (Some e) ->
      exists w, Calculus.target Σ prog γ n = Some w /\ IdealFailsAs K_eq_dec Σ prog (fcomp f) (rho γ w) e.

  (** The correspondence of the core, with the failure mark. *)
  Local Notation Corresp := (@SpawnConf.CorrespG K K_eq_dec Σ C prog rank _ failmark) (only parsing).
  Local Notation bind_move := (@SpawnConf.bind_move K K_eq_dec Σ C prog rank Hrank _ failmark) (only parsing).

  (** A target names Active providers. *)
  Lemma target_bind (γ : State) n f w k :
    WF γ -> fibers γ n = Some f -> Calculus.target Σ prog γ n = Some w -> In k (cdeps (fcomp f)) ->
    exists b fo, lookup_view K_eq_dec k w = Some (pid b) /\ binds γ k = Some b /\
      fibers γ (owner b) = Some fo /\ is_active Σ (life fo) = true /\ In k (cprovs (fcomp fo)).
  Proof.
    intros W Hn Ht Hk.
    pose proof (resolve_spec Σ γ _ w (target_spec Σ prog γ n f w Hn Ht)) as [Hkeys Hvis].
    assert (Hkw : In k (map fst w)) by (rewrite Hkeys; exact Hk).
    destruct (FailCrux.lookup_some K_eq_dec k w Hkw) as [p Hp].
    destruct (visible_spec Σ γ k p (Hvis k p (lv_In k w p Hp))) as (b & fo & Hb & Hpb & Ho & Ha).
    destruct (wf_bind K_eq_dec Σ prog γ W k b Hb) as (fo' & Ho' & _ & Hko & _).
    rewrite Ho in Ho'; injection Ho' as <-.
    exists b, fo; rewrite <- Hpb in Hp; repeat split; auto.
    exact (kmem_In K_eq_dec k _ Hko).
  Qed.

  Lemma provided_target (γ : State) n f :
    CInv0 γ -> fibers γ n = Some f -> disposed f = false ->
    (forall k, In k (cdeps (fcomp f)) ->
       exists m fm, fibers γ m = Some fm /\ is_active Σ (life fm) = true /\ In k (cprovs (fcomp fm))) ->
    exists w, Calculus.target Σ prog γ n = Some w.
  Proof.
    intros CI Hn Hd Hall.
    assert (Hv : forall k, In k (cdeps (fcomp f)) -> exists p, Calculus.visible Σ γ k = Some p).
    { intros k Hk; destruct (Hall k Hk) as (m & fm & Hm & Ha & Hp).
      destruct (active_binds K_eq_dec Σ prog γ m fm k CI Hm Ha Hp) as (b & Hb & Ho).
      exists (pid b); unfold Calculus.visible; rewrite Hb, Ho, Hm, Ha; reflexivity. }
    destruct (resolve_some Σ γ _ Hv) as [w Hw].
    exists w; unfold Calculus.target; rewrite Hn, Hd; exact Hw.
  Qed.

  (** [provided_target] with "bound by an Active fiber" for "declared
      by": no provision invariant. *)
  Lemma provided_target_w (γ : State) n f :
    fibers γ n = Some f -> disposed f = false ->
    (forall k, In k (cdeps (fcomp f)) ->
       exists b fo, binds γ k = Some b /\ fibers γ (owner b) = Some fo /\ is_active Σ (life fo) = true) ->
    exists w, Calculus.target Σ prog γ n = Some w.
  Proof.
    intros Hn Hd Hall.
    assert (Hv : forall k, In k (cdeps (fcomp f)) -> exists p, Calculus.visible Σ γ k = Some p).
    { intros k Hk; destruct (Hall k Hk) as (b & fo & Hb & Ho & Ha).
      exists (pid b); unfold Calculus.visible; rewrite Hb, Ho, Ha; reflexivity. }
    destruct (resolve_some Σ γ _ Hv) as [w Hw].
    exists w; unfold Calculus.target; rewrite Hn, Hd; exact Hw.
  Qed.

  (** Two fibers with the same component, whose lower-ranked fibers
      correspond, have the same activity, the same failure, and the same
      trace. *)
  Lemma corr_pair la lb (γa γb : State) r na fa nb fb :
    FinalS γa -> FinalS γb -> FailChar γa -> FailChar γb ->
    Corresp la lb γa γb r -> Corresp lb la γb γa r ->
    fibers γa na = Some fa -> fibers γb nb = Some fb -> fcomp fb = fcomp fa -> rank (fcomp fa) <= r ->
    is_active Σ (life fb) = is_active Σ (life fa) /\ failmark (life fb) = failmark (life fa) /\
    forall acca wa evsa accb wb evsb, life fa = Active Σ acca wa -> life fb = Active Σ accb wb ->
      Tr (fcomp fa) (rho γa wa) evsa PDone -> Corr γa (fcomp fa) wa acca evsa ->
      Tr (fcomp fb) (rho γb wb) evsb PDone -> Corr γb (fcomp fb) wb accb evsb -> evsa = evsb.
  Proof.
    intros Fa Fb FCa FCb IHab IHba Ha Hb Hc Hr.
    pose proof (pw_s _ (proj1 (proj1 Fa))) as SIa; pose proof (pw_s _ (proj1 (proj1 Fb))) as SIb.
    pose proof (proj2 (proj1 Fa)) as Sta; pose proof (proj2 (proj1 Fb)) as Stb.
    pose proof (sinvw_wf γa SIa) as Wa; pose proof (sinvw_wf γb SIb) as Wb.
    (* a target in one run means a target in the other *)
    assert (Tgt : forall lx ly (γx γy : State) nx fx ny fy, FinalS γx -> FinalS γy -> Corresp lx ly γx γy r ->
              fibers γx nx = Some fx -> fibers γy ny = Some fy -> fcomp fy = fcomp fx -> rank (fcomp fx) <= r ->
              (exists w, Calculus.target Σ prog γx nx = Some w) -> exists w, Calculus.target Σ prog γy ny = Some w).
    { intros lx ly γx γy nx fx ny fy Fx Fy IH Hx Hy Hcy Hrx [w Ht].
      pose proof (sinvw_wf _ (pw_s _ (proj1 (proj1 Fx)))) as Wx.
      apply (provided_target_w γy ny fy Hy (proj1 (vsettled_shape Σ prog γy ny fy (proj2 (proj1 Fy)) Hy))).
      intros k Hk; rewrite Hcy in Hk.
      destruct (target_bind γx nx fx w k Wx Hx Ht Hk) as (b & fo & _ & Hbx & Hfo & Hao & _).
      destruct (bind_move lx ly γx γy r k (fcomp fx) b fo Fx Fy IH Hrx Hk Hbx Hfo Hao)
        as (bb & fo' & Hbb & Hfo' & Hao' & _).
      exists bb, fo'; auto. }
    (* the same initial states *)
    assert (Rho : forall wa wb, Calculus.target Σ prog γa na = Some wa -> Calculus.target Σ prog γb nb = Some wb ->
              forall k, In k (cdeps (fcomp fa)) -> rho γa wa k = rho γb wb k).
    { intros wa wb Hta Htb k Hk.
      destruct (target_bind γa na fa wa k Wa Ha Hta Hk) as (ba & foa & Hwa & Hba & Hfoa & Haoa & _).
      destruct (target_bind γb nb fb wb k Wb Hb Htb ltac:(rewrite Hc; exact Hk)) as (bb & fob0 & Hlwb & Hbb & _ & _ & _).
      unfold Episode.rho; rewrite Hwa, Hlwb.
      destruct (bind_move la lb γa γb r k (fcomp fa) ba foa Fa Fb IHab Hr Hk Hba Hfoa Haoa)
        as (bb' & _ & Hbb' & _ & _ & Hi).
      rewrite Hbb in Hbb'; injection Hbb' as <-; exact Hi. }
    (* the three shapes of a final fiber *)
    assert (Shape : forall (γ : State) n f, FinalS γ -> FailChar γ -> fibers γ n = Some f ->
              (life f = Inactive Σ None /\ Calculus.target Σ prog γ n = None) \/
              (exists acc w evs, life f = Active Σ acc w /\ Calculus.target Σ prog γ n = Some w /\
                 Tr (fcomp f) (rho γ w) evs PDone) \/
              (exists e w, life f = Inactive Σ (Some e) /\ Calculus.target Σ prog γ n = Some w /\
                 IdealFailsAs K_eq_dec Σ prog (fcomp f) (rho γ w) e)).
    { intros γ n f F FC Hf.
      destruct (vsettled_shape Σ prog γ n f (proj2 (proj1 F)) Hf) as [_ [[Hl Ht]|[(acc & w & Hl & Ht)|(e & Hl)]]].
      - left; auto.
      - right; left.
        destruct (final_fiber γ n f (proj1 F) Hf) as [[z E]|(acc' & w' & evs & L' & T & _)];
          [rewrite E in Hl; discriminate|].
        rewrite Hl in L'; injection L' as <- <-; exists acc, w, evs; auto.
      - right; right; destruct (FC n f e Hf Hl) as (w & Ht & Hi); exists e, w; auto. }
    destruct (Shape γa na fa Fa FCa Ha) as [[La Hta]|[(acca & wa & evsa & La & Hta & Ta)|(ea & wa & La & Hta & Ia)]];
    destruct (Shape γb nb fb Fb FCb Hb) as [[Lb Htb]|[(accb & wb & evsb & Lb & Htb & Tb)|(eb & wb & Lb & Htb & Ib)]].
    all: try (destruct (Tgt lb la γb γa nb fb na fa Fb Fa IHba Hb Ha (eq_sym Hc) ltac:(rewrite Hc; exact Hr)
                         (ex_intro _ _ Htb)) as [w' Hw']; congruence).
    all: try (destruct (Tgt la lb γa γb na fa nb fb Fa Fb IHab Ha Hb Hc Hr (ex_intro _ _ Hta)) as [w' Hw'];
              congruence).
    all: try (pose proof (Rho _ _ Hta Htb) as E).
    - split; [rewrite La, Lb; reflexivity|]; split; [rewrite La, Lb; reflexivity|].
      intros a1 v1 e1 a2 v2 e2 X; rewrite La in X; discriminate.
    - split; [rewrite La, Lb; reflexivity|]; split; [rewrite La, Lb; reflexivity|].
      intros a1 v1 e1 a2 v2 e2 X Y T1 _ T2 _.
      rewrite La in X; injection X as <- <-; rewrite Lb in Y; injection Y as <- <-.
      rewrite Hc in T2.
      exact (tr_done_eq (fcomp fa) (rho γa wa) (rho γb wb) e1 e2 E T1 T2).
    - exfalso; rewrite Hc in Ib.
      exact (ideal_excl K_eq_dec Σ prog Hwb _ _
               (ideal_done_ext K_eq_dec Σ prog _ _ _ E (ex_intro _ evsa Ta))
               (ideal_fails_as K_eq_dec Σ prog _ _ _ Ib)).
    - exfalso; rewrite Hc in Tb.
      exact (ideal_excl K_eq_dec Σ prog Hwb _ _ (ex_intro _ evsb Tb)
               (ideal_fails_ext K_eq_dec Σ prog _ _ _ E (ideal_fails_as K_eq_dec Σ prog _ _ _ Ia))).
    - rewrite Hc in Ib.
      pose proof (ideal_mark_det K_eq_dec Σ prog Hwb _ _ _ _
                    (ideal_fails_as_ext K_eq_dec Σ prog _ _ _ _ E Ia) Ib) as <-.
      split; [rewrite La, Lb; reflexivity|]; split; [rewrite La, Lb; reflexivity|].
      intros a1 v1 e1 a2 v2 e2 X; rewrite La in X; discriminate.
  Qed.

  (** The final states of this file: [FinalE], [SLInv], and failed fibers
      characterised by their ideal trace. *)
  Definition FX (γ : State) : Prop := FinalS γ /\ FailChar γ.

  Lemma corr_pairX la lb (γa γb : State) r na fa nb fb :
    FX γa -> FX γb ->
    Corresp la lb γa γb r -> Corresp lb la γb γa r ->
    fibers γa na = Some fa -> fibers γb nb = Some fb -> fcomp fb = fcomp fa -> rank (fcomp fa) <= r ->
    is_active Σ (life fb) = is_active Σ (life fa) /\ failmark (life fb) = failmark (life fa) /\
    forall acca wa evsa accb wb evsb, life fa = Active Σ acca wa -> life fb = Active Σ accb wb ->
      Tr (fcomp fa) (rho γa wa) evsa PDone -> Corr γa (fcomp fa) wa acca evsa ->
      Tr (fcomp fb) (rho γb wb) evsb PDone -> Corr γb (fcomp fb) wb accb evsb -> evsa = evsb.
  Proof. intros [Fa FCa] [Fb FCb]; exact (corr_pair la lb γa γb r na fa nb fb Fa Fb FCa FCb). Qed.

  (** What two final states agree on, up to renaming, failure marks
      included; roots are named by the labels [l1] and [l2]. *)
  Definition AgreeL (l1 l2 : nat -> nat) (γ1 γ2 : State) : Prop :=
    @SpawnConf.AgreeLG K Σ C _ failmark l1 l2 γ1 γ2.

  (** Runs from one start state keep root names. *)
  Definition Agree (γ1 γ2 : State) : Prop := AgreeL (fun n => n) (fun n => n) γ1 γ2.

  (** ** Confluence at the level of states

      Two final states whose roots correspond, label for label and
      component for component, agree up to renaming, failed fibers
      included: the core's induction along canonical names
      ([SpawnConf.final_agree_g]) with the failure mark, and [corr_pair]
      for its step. Nothing here mentions how the two states were
      reached. *)
  Theorem final_agree l1 l2 (γ1 γ2 : State) :
    FinalS γ1 -> FinalS γ2 -> FailChar γ1 -> FailChar γ2 -> RootInj l1 γ1 -> RootInj l2 γ2 ->
    RootsMatch l1 l2 γ1 γ2 -> RootsMatch l2 l1 γ2 γ1 ->
    AgreeL l1 l2 γ1 γ2.
  Proof.
    intros F1 F2 FC1 FC2.
    exact (SpawnConf.final_agree_g K_eq_dec Σ prog rank Hrank (fun a t _ => Hwb a t) (fun a t t' s _ => HTI a t t' s)
             HCom failmark FX (fun γ H => proj1 H) corr_pairX l1 l2 γ1 γ2 (conj F1 FC1) (conj F2 FC2)).
  Qed.

  (** ** [VClear] keeps the spawn invariant and the roots *)
  Lemma sl_oreset (γ γ' : State) n : SLInv γ -> step γ (OReset n) = Some γ' -> SLInv γ'.
  Proof.
    intros SL H; cbn [Calculus.step] in H.
    destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
    destruct (life f) as [[e|]| | |] eqn:Hl; try discriminate; injection H as <-.
    assert (Lv : forall m, Live γ m -> Live (set_life Σ γ n f (Inactive Σ None)) m).
    { intros m (fm & Hm & Hd); unfold Live; rewrite fibers_set_life.
      destruct (Nat.eqb_spec m n) as [->|]; [rewrite Hn in Hm; injection Hm as <-; eexists; split; [reflexivity | exact Hd]|].
      eauto. }
    split.
    - intros n0 f0 m H0 Hin; rewrite fibers_set_life in H0.
      destruct (Nat.eqb_spec n0 n) as [->|]; [injection H0 as <-; cbn in Hin; destruct Hin|].
      destruct (sl_live _ SL n0 f0 m H0 Hin) as [Hh|Hv]; [left; exact Hh | right; exact (Lv m Hv)].
    - intros n0 f0 H0; rewrite fibers_set_life in H0.
      destruct (Nat.eqb_spec n0 n) as [->|]; [injection H0 as <-; cbn; constructor|].
      exact (sl_nodup _ SL n0 f0 H0).
    - intros m fm q H0 Hp; rewrite fibers_set_life in H0.
      destruct (Nat.eqb_spec m n) as [->|]; [injection H0 as <-; cbn in Hp; exact (sl_par _ SL n f q Hn Hp)|].
      exact (sl_par _ SL m fm q H0 Hp).
  Qed.

  Lemma rk_oreset (γ γ' : State) n : step γ (OReset n) = Some γ' -> RootKeep γ γ'.
  Proof.
    intros H; cbn [Calculus.step] in H.
    destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
    destruct (life f) as [[e|]| | |] eqn:Hl; try discriminate; injection H as <-.
    split.
    - intros m f' Hm Hp; rewrite fibers_set_life in Hm.
      destruct (Nat.eqb_spec m n) as [->|]; [injection Hm as <-; exists f; cbn in *; auto|].
      exists f'; auto.
    - intros m f0 Hm Hp Hd; rewrite fibers_set_life.
      destruct (Nat.eqb_spec m n) as [->|]; [rewrite Hn in Hm; injection Hm as <-; eexists; split; [reflexivity|]; cbn; auto|].
      exists f0; auto.
  Qed.

  Local Notation VLRun := (Classify.VLRun K_eq_dec Σ prog).

  Lemma vlrun_slrk (vs0 vs : ViewFail.VState Σ) :
    PInvW (ViewFail.vcore Σ vs0) -> SLInv (ViewFail.vcore Σ vs0) -> VLRun vs0 vs ->
    PInvW (ViewFail.vcore Σ vs) /\ SLInv (ViewFail.vcore Σ vs) /\
    RootKeep (ViewFail.vcore Σ vs0) (ViewFail.vcore Σ vs).
  Proof.
    intros P0 S0 R; induction R as [vs|vs ℓ vs1 vs2 Hl Hs R IH].
    - split; [exact P0|]; split; [exact S0 | exact (rk_refl _)].
    - pose proof (vstep_core K_eq_dec Σ prog vs vs1 ℓ Hs) as Hc.
      pose proof (pinvw_step _ _ _ (vlife_core_label ℓ Hl) P0 Hc) as P1.
      assert (SR : SLInv (ViewFail.vcore Σ vs1) /\ RootKeep (ViewFail.vcore Σ vs) (ViewFail.vcore Σ vs1)).
      { destruct Hl as [(n & ℓ0 & Hin & ->)|(n & ->)]; cbn [vlabel] in Hc.
        - split; [exact (sl_step _ _ ℓ0 P0 S0 (ex_intro _ n Hin) Hc)
                 | exact (rk_step _ _ ℓ0 P0 (ex_intro _ n Hin) Hc)].
        - split; [exact (sl_oreset _ _ n S0 Hc) | exact (rk_oreset _ _ n Hc)]. }
      destruct SR as [S1 K1].
      destruct (IH P1 S1) as (P2 & S2 & K2).
      split; [exact P2|]; split; [exact S2 | exact (rk_trans _ _ _ K1 K2)].
  Qed.

  (** ** Confluence with failures and spawn *)
  Hypothesis HNoRej : forall (k : K) (a b : Op Σ) (ta tb : nat), CoPair k a b -> ta <> tb ->
    forall x x' h ob, run a ta x = Some (x', h, ob) -> run b tb x <> None -> run b tb x' <> None.
  Hypothesis HProv : forall c ρ evs k s P, Tr c ρ evs (PProvide k s P) ->
    In k (cprovs c) /\ find_prov evs k = None.
  (** Obligation B on spawn ([FailCrux.v]). *)
  Variable rootb : C -> bool.
  Hypothesis HKidDisj : forall p c' d, SpawnIn Σ c' (cbody p) ->
    overlaps K_eq_dec (cprovs c') (cprovs d) = true -> d = c'.
  Hypothesis HKidRoot : forall p c', SpawnIn Σ c' (cbody p) -> rootb c' = true -> cprovs c' = [].
  Hypothesis HKidUnique : forall p p' c', SpawnIn Σ c' (cbody p) -> Spawns Σ prog p' c' ->
    cprovs c' <> [] -> p' = p.
  Hypothesis HKidParent : forall p c', SpawnIn Σ c' (cbody p) -> cprovs c' <> [] -> cprovs p <> [].
  Hypothesis HKidOnce : forall c ρ evs c' P, Tr c ρ evs (PSpawn c' P) -> cprovs c' <> [] ->
    ~ In (TSpawn c') evs.

  Theorem vspawn_confluence (vs0 vs1 vs2 : ViewFail.VState Σ) ls0 :
    vrun_labels K_eq_dec Σ prog (vinit Σ) ls0 = Some vs0 -> NoReact ls0 -> RootOK rootb ls0 ->
    SLInv (ViewFail.vcore Σ vs0) ->
    VLRun vs0 vs1 -> VLRun vs0 vs2 ->
    vquiet K_eq_dec Σ prog vs1 -> vquiet K_eq_dec Σ prog vs2 ->
    Agree (ViewFail.vcore Σ vs1) (ViewFail.vcore Σ vs2).
  Proof.
    intros H0 N0 O0 S0 R1 R2 Q1 Q2.
    destruct (finv_reachable K_eq_dec Σ prog rank Hrank Hwb HUI HTI HRI HCom
                HNoRej HProv rootb HKidDisj HKidRoot HKidUnique HKidParent HKidOnce vs0 ls0 H0 N0 O0)
      as [P0 _].
    assert (Fin : forall vs, VLRun vs0 vs -> vquiet K_eq_dec Σ prog vs ->
              FinalS (ViewFail.vcore Σ vs) /\ FailChar (ViewFail.vcore Σ vs) /\
              RootKeep (ViewFail.vcore Σ vs0) (ViewFail.vcore Σ vs)).
    { intros vs R Q.
      destruct (vlrun_reach K_eq_dec Σ prog rootb vs0 vs ls0 H0 N0 O0 R) as (ls & H & N & O).
      destruct (vlrun_slrk vs0 vs P0 S0 R) as (P & SL & RK).
      destruct (vquiet_current K_eq_dec Σ prog (Hwf Σ prog rank Rb Hrank Hbnd) vs ls H Q) as [St _].
      split; [split; [split; [exact P | exact St] | exact SL]|]; split; [|exact RK].
      intros n f e Hf Hl.
      destruct (quiet_failed_mark K_eq_dec Σ prog rank Rb Hrank Hbnd Hwb HUI HTI HRI HCom
                  HNoRej HProv rootb HKidDisj HKidRoot HKidUnique HKidParent HKidOnce vs ls H N O Q n f e Hf Hl)
        as (w & Ht & _ & Hi).
      exists w; split; [exact Ht | exact Hi]. }
    destruct (Fin vs1 R1 Q1) as (F1 & FC1 & K1).
    destruct (Fin vs2 R2 Q2) as (F2 & FC2 & K2).
    assert (RI : forall γ, RootInj (fun n => n) γ) by (intros γ n n' f f' _ _ _ _ E; exact E).
    exact (final_agree _ _ _ _ F1 F2 FC1 FC2 (RI _) (RI _)
             (roots_match _ _ _ K1 K2 (proj1 F1)) (roots_match _ _ _ K2 K1 (proj1 F2))).
  Qed.
End SpawnConfF.
