(** * Confluence with runtime reactions (docs/properties/REACT-CONFLUENCE.md, Theorem A)

    The core's confluence theorems exclude [O-React]: the episode invariant
    ([Episode.EPInv]) reads an Active accumulator as a startup trace run to
    completion, and a reaction pushes a spawn on top of it. Here the
    invariant allows reaction spawns above the trace ([eplR]); every step
    keeps it, reactions included ([pinv_stepR]).

    Theorem A ([react_agree]): two executions with reactions anywhere,
    ending quiet with no failed fiber, agree up to renaming when they leave
    the same surviving roots ([scomps], as in [Dynamic.dynamic_agree]) and
    the same surviving reactions under each canonical name ([RxMatch]). A
    reaction survives when its child is still on its parent's accumulator;
    one undone with its parent (a reload, a removal) leaves no trace.
    Nothing is asked of the schedule.

    Corollary A1 ([react_static]): when no reaction survives, the final
    state agrees with the static assembly of the surviving roots.

    The proofs are the core's (Episode, StateConf, SpawnConf, Dynamic)
    with the reaction prefix carried along: it holds spawn items only, so
    operations, provisions and initial states are read off the trace below
    it; a reaction child is named after its parent like a spawned child,
    after the startup children ([SpawnAt] counts the accumulator's spawns
    oldest first). Ranks rise along handlers already ([Progress.Spawns]).

    Out of scope: disposing a reaction child on its own ([O-Dispose] of a
    non-root breaks [SLInv]). Which reactions survive one execution is
    [ReactSurv.react_survival] (docs/properties/REACT-CONFLUENCE.md, Theorem B). *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses Permutation Sorted Wf_nat.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode StateConf SpawnConf Dynamic.
From Cordis Require Import ProjEpisode.
Import ListNotations.

Section ReactConf.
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

  (** ** Hypotheses

      A rank increasing along [Above]; no bound on it is needed (the
      induction depth in [final_agreeR] is taken above the ranks present
      in the two final states). *)
  Variable rank : C -> nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.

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
  Local Notation transfer := (@transfer K K_eq_dec Σ C prog) (only parsing).

  Local Notation Itm := (K * nat * nat * (S -> S))%type.
  Local Ltac dif H := match type of H with context [if ?b then _ else _] => destruct b end.

  Local Notation SLInv := (SpawnConf.SLInv Σ).
  Local Notation Live := (SpawnConf.Live Σ).
  Local Notation CN := (SpawnConf.CN Σ).
  Local Notation SpawnAt := (SpawnConf.SpawnAt Σ).
  Local Notation spawns := (SpawnConf.spawns Σ).
  Local Notation in_spawns := (SpawnConf.in_spawns Σ).
  Local Notation RootInj := (SpawnConf.RootInj Σ).
  Local Notation RootsMatch := (SpawnConf.RootsMatch Σ).
  Local Notation AgreeL := (SpawnConf.AgreeL Σ).
  Local Notation RootKeep := (SpawnConf.RootKeep Σ).
  Local Notation CompAt := (SpawnConf.CompAt Σ).
  Local Notation evsp := (SpawnConf.evsp Σ).
  Local Notation HeadSpawn := (SpawnConf.HeadSpawn Σ).

  (** * The episode invariant, with reactions

      An Active fiber's accumulator is an ideal trace of its program run
      to completion, under reaction spawns pushed on top of it: [rs] lists
      the reactions' components, newest first. Loading fibers are as in
      the core. *)
  Definition eplR (γ : State) (c : C) (l : Life) : Prop :=
    match l with
    | Loading _ P acc w => exists evs, Tr c (rho γ w) evs P /\ Corr γ c w acc evs
    | Active _ acc w => exists rs evs, Tr c (rho γ w) evs PDone /\
        Corr γ c w acc (map TSpawn rs ++ evs)
    | _ => True
    end.

  Definition EPInvR (γ : State) : Prop :=
    forall m f, fibers γ m = Some f -> eplR γ (fcomp f) (life f).

  (** [TInvW] and [SInvW], with no provision invariant: no [Total]. *)
  Record PInvR (γ : State) : Prop := { pr_t : TInvW K_eq_dec Σ prog γ; pr_s : SInvW γ; pr_e : EPInvR γ }.

  Lemma pinvR_init : PInvR (@init K Σ C).
  Proof.
    split; [exact (tinvw_init K_eq_dec Σ prog) | exact (StateInv.sinvw_init K_eq_dec Σ prog)
           | intros m f H; discriminate].
  Qed.

  (** The core invariant is the case with no reaction. *)
  Lemma pinvw_pinvR (γ : State) : PInvW K_eq_dec Σ prog γ -> PInvR γ.
  Proof.
    intros [TI SI EP]; split; [exact TI | exact SI|]; intros m f Hm; pose proof (EP m f Hm) as E.
    unfold epl in E; unfold eplR; destruct (life f); auto.
    destruct E as (evs & T & Co); exists [], evs; auto.
  Qed.

  Lemma pinv_pinvR (γ : State) : PInv γ -> PInvR γ.
  Proof.
    intros [SI EP]; split; [exact (c0_t K_eq_dec Σ prog γ (s_c _ SI)) | exact (sinv_sinvw γ SI)|].
    intros m f Hm; pose proof (EP m f Hm) as E.
    unfold epl in E; unfold eplR; destruct (life f); auto.
    destruct E as (evs & T & Co); exists [], evs; auto.
  Qed.

  Lemma ep_keepR (γ γ' : State) m f :
    SInvW γ -> fibers γ m = Some f ->
    (forall p, p < next γ -> inilog γ' p = inilog γ p) ->
    (forall t, t < next γ -> oplog γ' t = oplog γ t) ->
    NamesFixed γ γ' ->
    eplR γ (fcomp f) (life f) -> eplR γ' (fcomp f) (life f).
  Proof.
    intros SI Hm Ei Eo NFx.
    pose proof (sinvw_wf γ SI) as W.
    assert (Hrho : forall w, view_of Σ (life f) = w -> forall k, rho γ w k = rho γ' w k).
    { intros w Hw k; unfold rho; destruct (lookup_view K_eq_dec k w) as [p|] eqn:Hp; [|reflexivity].
      apply lv_In in Hp; rewrite <- Hw in Hp.
      destruct (wf_view K_eq_dec Σ prog γ W m f k p Hm Hp) as (b & Hb & <- & _).
      symmetry; apply Ei; exact (wf_pids K_eq_dec Σ prog γ W k b Hb). }
    assert (HC : forall c w evs, Corr γ c w (acc_of (life f)) evs -> Corr γ' c w (acc_of (life f)) evs).
    { intros c w evs Co; apply (corr_mono γ γ' c w _ evs Co).
      - intros k p t g Hin; apply Eo.
        exact (proj1 (proj2 (proj2 (pv_fib Σ prog γ (sinvw_prov γ SI) m f Hm) k p t g Hin))).
      - intros k p Hin; destruct (wf_uprov K_eq_dec Σ prog γ W m f k p Hm Hin) as (b & Hb & <- & _).
        apply Ei; exact (wf_pids K_eq_dec Σ prog γ W k b Hb).
      - intros m' Hin fm' Hm'; apply (NFx m' fm' Hm').
        exact (wf_spawn_lt K_eq_dec Σ prog γ W m f m' Hm Hin). }
    unfold eplR; destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; auto.
    - intros (evs & T & Co); exists evs; split;
        [ apply (tr_ext _ (rho γ w)); [apply Hrho; reflexivity | exact T]
        | exact (HC (fcomp f) w evs Co) ].
    - intros (rs & evs & T & Co); exists rs, evs; split;
        [ apply (tr_ext _ (rho γ w)); [apply Hrho; reflexivity | exact T]
        | exact (HC (fcomp f) w _ Co) ].
  Qed.

  Lemma ep_relifeR (γ γ1 : State) n f (l : Life) :
    SInvW γ -> EPInvR γ -> fibers γ1 = fibers γ ->
    (forall p, p < next γ -> inilog γ1 p = inilog γ p) ->
    (forall t, t < next γ -> oplog γ1 t = oplog γ t) ->
    NamesFixed γ (set_life Σ γ1 n f l) ->
    fibers γ n = Some f -> eplR (set_life Σ γ1 n f l) (fcomp f) l ->
    EPInvR (set_life Σ γ1 n f l).
  Proof.
    intros SI EP E Ei Eo NFx Hn Hl m fm Hm.
    unfold set_life, set_fiber, with_fibers, fupd in Hm; cbn in Hm.
    destruct (Nat.eqb_spec m n) as [->|Hne].
    - injection Hm as <-; exact Hl.
    - rewrite E in Hm; apply (ep_keepR γ _ m fm SI Hm); [exact Ei | exact Eo | exact NFx | exact (EP m fm Hm)].
  Qed.

  Lemma ep_frameR (γ γ' : State) :
    SInvW γ -> EPInvR γ ->
    (forall p, p < next γ -> inilog γ' p = inilog γ p) ->
    (forall t, t < next γ -> oplog γ' t = oplog γ t) ->
    NamesFixed γ γ' ->
    (forall m f', fibers γ' m = Some f' -> (exists z, life f' = Inactive Σ z) \/
       exists f, fibers γ m = Some f /\ fcomp f = fcomp f' /\ life f = life f') ->
    EPInvR γ'.
  Proof.
    intros SI EP Ei Eo NFx H m f' Hm.
    destruct (H m f' Hm) as [[z Hz]|(f & Hf & Hc & Hl)]; [rewrite Hz; exact Logic.I|].
    rewrite <- Hc, <- Hl; exact (ep_keepR γ γ' m f SI Hf Ei Eo NFx (EP m f Hf)).
  Qed.

  Lemma ep_opR (γ : State) n f k a κ acc w b s' g o :
    SInvW γ -> EPInvR γ ->
    fibers γ n = Some f -> life f = Loading Σ (POp k a κ) acc w ->
    op_binding K_eq_dec Σ prog γ n f k w = Some b -> run a (next γ) (bst b) = Some (s', g, o) ->
    NamesFixed γ (set_life Σ (bump Σ (log_op Σ (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k
                (Some (mkBinding Σ (pid b) (owner b) s')))) (next γ) a)) n f
           (Loading Σ (κ o) (UOp Σ k (pid b) (next γ) g :: acc) w)) ->
    EPInvR (set_life Σ (bump Σ (log_op Σ (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k
                (Some (mkBinding Σ (pid b) (owner b) s')))) (next γ) a)) n f
           (Loading Σ (κ o) (UOp Σ k (pid b) (next γ) g :: acc) w)).
  Proof.
    intros SI EP Hn Hl Hob Hr NFx.
    pose proof (sinvw_wf γ SI) as W.
    set (γ1 := bump Σ (log_op Σ (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k
                (Some (mkBinding Σ (pid b) (owner b) s')))) (next γ) a)).
    assert (Eo : forall t, t < next γ -> oplog γ1 t = oplog γ t).
    { intros t Ht; unfold γ1; cbn; rewrite (proj2 (Nat.eqb_neq t (next γ))); [reflexivity | lia]. }
    apply (ep_relifeR γ γ1 n f); [exact SI | exact EP | reflexivity | intros; reflexivity | exact Eo | exact NFx | exact Hn |].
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
        destruct (corr_find γ (fcomp f) w acc evs k (pid b) Co U Hup) as (s1 & Hi1 & Hf1).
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
            pose proof (corr_item γ (fcomp f) w acc evs k q t g' Co Ia) as Hc.
            destruct (kmem K_eq_dec k (cdeps (fcomp f))); [congruence|].
            exact (upu_unique acc k q (pid b) U Hc Hif). }
          subst q; split; [apply HL; split; [exists n, f, g'; auto | exact Ho]|].
          exact (tokOwner_spec_w γ n f k (pid b) t g' SI Hn I'). }
    assert (Ef : map fst own = map fst (ownIt k evs)).
    { rewrite Eown, map_rev; unfold ownIt; rewrite map_map; cbn; rewrite map_id.
      unfold uacc; rewrite Hl; cbn [acc_of]; rewrite (corr_ops γ _ _ _ _ k Co); reflexivity. }
    assert (Uown : AllP OpUsed own).
    { refine (allp_incl _ _ _ _ UL); intros x Hx; unfold own, flab in Hx; apply filter_In in Hx as [Hx _]; exact Hx. }
    destruct (replay_tokens_on OpUsed Hwb HTI own (ownIt k evs) s0 sO Uown Ef Rown s0 (reflexivity _)) as (s1i & Ri & Ei).
    pose proof (HTI a (next γ) 0 sO Ua) as Ht; rewrite HrO in Ht.
    destruct (run a 0 sO) as [[[s3 g3] o3]|] eqn:Hr3; [|destruct Ht].
    destruct Ht as [_ <-].
    pose proof (wb_respects a 0 (Hwb a 0 Ua) sO s1i Ei) as Hrs'; rewrite Hr3 in Hrs'.
    destruct (run a 0 s1i) as [[[s4 g4] o4]|] eqn:Hr4; [|destruct Hrs'].
    destruct Hrs' as (_ & _ & <-).
    unfold eplR; exists (TOp k a :: evs); split.
    - apply (tr_ext _ (rho γ w)); [intros; reflexivity|].
      eapply tr_op; [exact T | exact Hres | exact Ri | exact Hr4].
    - apply co_op; [| cbn; rewrite Nat.eqb_refl; reflexivity | exact Hif].
      apply (corr_mono γ _ _ _ _ _ Co); [| intros; reflexivity |].
      { intros k1 p1 t1 g1 Hin; apply Eo.
        assert (Hin' : In (UOp Σ k1 p1 t1 g1) (acc_of (life f))) by (rewrite Hl; exact Hin).
        exact (proj1 (proj2 (proj2 (pv_fib Σ prog γ (sinvw_prov γ SI) n f Hn) k1 p1 t1 g1 Hin'))). }
      intros m Hin fm' Hm'; apply (NFx m fm' Hm').
      assert (Hin' : In (USpawn Σ m) (acc_of (life f))) by (rewrite Hl; exact Hin).
      exact (wf_spawn_lt K_eq_dec Σ prog γ W n f m Hn Hin').
  Qed.


  Lemma ep_provideR (γ : State) n f k s P' acc w :
    SInvW γ -> EPInvR γ -> fibers γ n = Some f -> life f = Loading Σ (PProvide k s P') acc w ->
    NamesFixed γ (set_life Σ (bump Σ (log_ini Σ (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k
                (Some (mkBinding Σ (next γ) n s)))) (next γ) s)) n f
           (Loading Σ P' (UProv Σ k (next γ) :: acc) w)) ->
    EPInvR (set_life Σ (bump Σ (log_ini Σ (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k
                (Some (mkBinding Σ (next γ) n s)))) (next γ) s)) n f
           (Loading Σ P' (UProv Σ k (next γ) :: acc) w)).
  Proof.
    intros SI EP Hn Hl NFx.
    pose proof (sinvw_wf γ SI) as W.
    set (γ1 := bump Σ (log_ini Σ (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k
                (Some (mkBinding Σ (next γ) n s)))) (next γ) s)).
    assert (Ei : forall p, p < next γ -> inilog γ1 p = inilog γ p).
    { intros p Hp; unfold γ1; cbn; rewrite (proj2 (Nat.eqb_neq p (next γ))); [reflexivity | lia]. }
    apply (ep_relifeR γ γ1 n f); [exact SI | exact EP | reflexivity | exact Ei | intros; reflexivity | exact NFx | exact Hn |].
    pose proof (EP n f Hn) as Ef; rewrite Hl in Ef; destruct Ef as (evs & T & Co).
    unfold eplR; exists (TProv k s :: evs); split.
    - apply (tr_ext _ (rho γ w)); [|apply tr_prov; exact T].
      intros k1; unfold rho; destruct (lookup_view K_eq_dec k1 w) as [p|] eqn:Hp; [|reflexivity].
      apply lv_In in Hp.
      assert (Hp' : In (k1, p) (view_of Σ (life f))) by (rewrite Hl; exact Hp).
      destruct (wf_view K_eq_dec Σ prog γ W n f k1 p Hn Hp') as (b1 & Hb1 & <- & _).
      symmetry; apply Ei; exact (wf_pids K_eq_dec Σ prog γ W k1 b1 Hb1).
    - apply co_prov; [|cbn; rewrite Nat.eqb_refl; reflexivity].
      apply (corr_mono γ _ _ _ _ _ Co); [intros; reflexivity | |].
      { intros k1 p1 Hin; apply Ei.
      assert (Hin' : In (UProv Σ k1 p1) (acc_of (life f))) by (rewrite Hl; exact Hin).
      destruct (wf_uprov K_eq_dec Σ prog γ W n f k1 p1 Hn Hin') as (b1 & Hb1 & <- & _).
      exact (wf_pids K_eq_dec Σ prog γ W k1 b1 Hb1). }
      intros m Hin fm' Hm'; apply (NFx m fm' Hm').
      assert (Hin' : In (USpawn Σ m) (acc_of (life f))) by (rewrite Hl; exact Hin).
      exact (wf_spawn_lt K_eq_dec Σ prog γ W n f m Hn Hin').
  Qed.


  (** Spawning records the child's component. *)
  Lemma ep_spawnR (γ : State) n f c' P' acc w :
    SInvW γ -> EPInvR γ -> fibers γ n = Some f -> life f = Loading Σ (PSpawn c' P') acc w ->
    let γ' := set_life Σ (bump Σ (with_fibers Σ γ (fupd Σ (fibers γ) (next γ)
                (Some (mkFiber Σ c' (Some n) false (Inactive Σ None)))))) n f
                (Loading Σ P' (USpawn Σ (next γ) :: acc) w) in
    NamesFixed γ γ' -> EPInvR γ'.
  Proof.
    intros SI EP Hn Hl γ' NFx m fm Hm.
    pose proof (sinvw_wf γ SI) as W.
    pose proof (wf_names K_eq_dec Σ prog γ W n f Hn) as Hnlt.
    assert (Hm0 := Hm).
    unfold γ', set_life, set_fiber, bump, with_fibers, fupd in Hm; cbn in Hm.
    destruct (Nat.eqb_spec m n) as [->|Hne].
    - injection Hm as <-.
      pose proof (EP n f Hn) as Ef; rewrite Hl in Ef; destruct Ef as (evs & T & Co).
      change (eplR γ' (fcomp f) (Loading Σ P' (USpawn Σ (next γ) :: acc) w)).
      unfold eplR; exists (TSpawn c' :: evs); split.
      + apply (tr_ext _ (rho γ w)); [intros; reflexivity | apply tr_spawn; exact T].
      + apply co_spawn.
        * apply (corr_mono γ _ _ _ _ _ Co); [intros; reflexivity | intros; reflexivity |].
          intros m' Hin fm' Hm'; apply (NFx m' fm' Hm').
          assert (Hin' : In (USpawn Σ m') (acc_of (life f))) by (rewrite Hl; exact Hin).
          exact (wf_spawn_lt K_eq_dec Σ prog γ W n f m' Hn Hin').
        * intros fm' Hm'; unfold γ', set_life, set_fiber, bump, with_fibers, fupd in Hm'; cbn in Hm'.
          rewrite (proj2 (Nat.eqb_neq (next γ) n) ltac:(lia)), Nat.eqb_refl in Hm'.
          injection Hm' as <-; reflexivity.
    - destruct (Nat.eqb_spec m (next γ)) as [->|Hne'].
      + injection Hm as <-; exact Logic.I.
      + apply (ep_keepR γ γ' m fm SI Hm); [intros; reflexivity | intros; reflexivity | exact NFx | exact (EP m fm Hm)].
  Qed.
  (** A reaction pushes one spawn on an Active accumulator. *)
  Lemma ep_reactR (γ : State) n f c' acc w :
    SInvW γ -> EPInvR γ -> fibers γ n = Some f -> life f = Active Σ acc w ->
    let γ' := set_life Σ (bump Σ (with_fibers Σ γ (fupd Σ (fibers γ) (next γ)
                (Some (mkFiber Σ c' (Some n) false (Inactive Σ None)))))) n f
                (Active Σ (USpawn Σ (next γ) :: acc) w) in
    NamesFixed γ γ' -> EPInvR γ'.
  Proof.
    intros SI EP Hn Hl γ' NFx m fm Hm.
    pose proof (sinvw_wf γ SI) as W.
    pose proof (wf_names K_eq_dec Σ prog γ W n f Hn) as Hnlt.
    unfold γ', set_life, set_fiber, bump, with_fibers, fupd in Hm; cbn in Hm.
    destruct (Nat.eqb_spec m n) as [->|Hne].
    - injection Hm as <-.
      pose proof (EP n f Hn) as Ef; rewrite Hl in Ef; destruct Ef as (rs & evs & T & Co).
      change (eplR γ' (fcomp f) (Active Σ (USpawn Σ (next γ) :: acc) w)).
      unfold eplR; exists (c' :: rs), evs; split.
      + apply (tr_ext _ (rho γ w)); [intros; reflexivity | exact T].
      + cbn [map app]; apply co_spawn.
        * apply (corr_mono γ _ _ _ _ _ Co); [intros; reflexivity | intros; reflexivity |].
          intros m' Hin fm' Hm'; apply (NFx m' fm' Hm').
          assert (Hin' : In (USpawn Σ m') (acc_of (life f))) by (rewrite Hl; exact Hin).
          exact (wf_spawn_lt K_eq_dec Σ prog γ W n f m' Hn Hin').
        * intros fm' Hm'; unfold γ', set_life, set_fiber, bump, with_fibers, fupd in Hm'; cbn in Hm'.
          rewrite (proj2 (Nat.eqb_neq (next γ) n) ltac:(lia)), Nat.eqb_refl in Hm'.
          injection Hm' as <-; reflexivity.
    - destruct (Nat.eqb_spec m (next γ)) as [->|Hne'].
      + injection Hm as <-; exact Logic.I.
      + apply (ep_keepR γ γ' m fm SI Hm); [intros; reflexivity | intros; reflexivity | exact NFx | exact (EP m fm Hm)].
  Qed.

  Local Ltac relifeR SI EP NFx Hx :=
    apply (ep_relifeR _ _ _ _ _ SI EP);
      [reflexivity | intros; reflexivity | intros; reflexivity | exact NFx | exact Hx |].

  (** Every step keeps the invariant, reactions included. *)
  Theorem pinv_stepR (γ γ' : State) ℓ :
    PInvR γ -> step γ ℓ = Some γ' -> PInvR γ'.
  Proof.
    intros [TI SI EP] H; split; [exact (tinvw_step K_eq_dec Σ prog γ γ' ℓ TI H) | exact (sinvw_step γ γ' ℓ SI H)|].
    pose proof (sinvw_wf γ SI) as W.
    pose proof (step_names γ γ' ℓ TI H) as NFx.
    destruct ℓ as [c|x|x|x|x|x|x|x|x|x|x|x i|x]; cbn [step] in H.
    - (* OInsert *)
      destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      apply (ep_frameR γ); [exact SI | exact EP | intros; reflexivity | intros; reflexivity | exact NFx |].
      intros m f' Hm; unfold bump, with_fibers, fupd in Hm; cbn in Hm.
      destruct (Nat.eqb_spec m (next γ)); [injection Hm as <-; left; exists None; reflexivity|].
      right; exists f'; auto.
    - (* ODispose *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate]; injection H as <-.
      apply (ep_frameR γ); [exact SI | exact EP | intros; reflexivity | intros; reflexivity | exact NFx |].
      intros m f' Hm; unfold set_fiber, with_fibers, fupd in Hm; cbn in Hm.
      destruct (Nat.eqb_spec m x) as [->|]; [injection Hm as <-; right; exists f; auto | right; exists f'; auto].
    - (* OReset *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [[z|]|P acc w|acc w|acc w z] eqn:Hl; try discriminate; injection H as <-.
      relifeR SI EP NFx Hx; exact Logic.I.
    - (* LBegin *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [[z|]|P acc w|acc w|acc w z] eqn:Hl;
        repeat match type of H with context [match ?e with _ => _ end] => destruct e end;
        try discriminate; injection H as <-.
      relifeR SI EP NFx Hx; exists []; split; constructor.
    - (* LStep *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      dif H; [injection H as <- | discriminate].
      revert NFx; destruct P as [| |k a κ|k s P'|c P'].
      + cbn [load_step]; intros NFx; relifeR SI EP NFx Hx.
        pose proof (ep_keepR γ (set_life Σ γ x f (Active Σ acc w)) x f SI Hx
                      ltac:(intros; reflexivity) ltac:(intros; reflexivity) NFx (EP x f Hx)) as E.
        rewrite Hl in E; destruct E as (evs & T & Co); exists [], evs; split; [exact T | exact Co].
      + cbn [load_step]; intros NFx; relifeR SI EP NFx Hx; exact Logic.I.
      + rewrite (load_step_op K_eq_dec Σ prog γ x f k a κ acc w).
        destruct (op_binding K_eq_dec Σ prog γ x f k w) as [b|] eqn:Hob.
        * destruct (run a (next γ) (bst b)) as [[[s' g] o]|] eqn:Hr; intros NFx.
          -- exact (ep_opR γ x f k a κ acc w b s' g o SI EP Hx Hl Hob Hr NFx).
          -- relifeR SI EP NFx Hx; exact Logic.I.
        * intros NFx; relifeR SI EP NFx Hx; exact Logic.I.
      + cbn [load_step].
        destruct (kmem K_eq_dec k (provs Σ (prog (fcomp f)))).
        * destruct (binds γ k) as [b0|] eqn:Hb; intros NFx.
          -- relifeR SI EP NFx Hx; exact Logic.I.
          -- exact (ep_provideR γ x f k s P' acc w SI EP Hx Hl NFx).
        * intros NFx; relifeR SI EP NFx Hx; exact Logic.I.
      + cbn [load_step]; destruct (conflict K_eq_dec Σ prog γ c); intros NFx.
        * relifeR SI EP NFx Hx; exact Logic.I.
        * exact (ep_spawnR γ x f c P' acc w SI EP Hx Hl NFx).
    - (* LDivert *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      dif H; [discriminate | injection H as <-].
      relifeR SI EP NFx Hx; exact Logic.I.
    - (* LLeave *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      dif H; [discriminate | injection H as <-].
      relifeR SI EP NFx Hx; exact Logic.I.
    - (* LUndo *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|[|u acc] w z] eqn:Hl; try discriminate.
      unheld H.
      destruct u as [k p t g|k p|m]; cbn [undo_step] in H.
      + destruct (binds γ k) as [b|] eqn:Hb; [destruct (Nat.eqb (pid b) p)|];
          injection H as <-; relifeR SI EP NFx Hx; exact Logic.I.
      + dif H; [discriminate|].
        destruct (binds γ k) as [b|] eqn:Hb; [destruct (Nat.eqb (pid b) p)|];
          injection H as <-; relifeR SI EP NFx Hx; exact Logic.I.
      + destruct (fibers γ m); [discriminate | injection H as <-].
        relifeR SI EP NFx Hx; exact Logic.I.
    - (* LRetireChild *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|[|u acc] w z] eqn:Hl; try discriminate.
      destruct u as [k p t g|k p|m]; try discriminate.
      destruct (fibers γ m) as [g|] eqn:Hm; [|discriminate].
      dif H; [discriminate | injection H as <-].
      apply (ep_frameR γ); [exact SI | exact EP | intros; reflexivity | intros; reflexivity | exact NFx |].
      intros m' f' Hm'; unfold set_fiber, with_fibers, fupd in Hm'; cbn in Hm'.
      destruct (Nat.eqb_spec m' m) as [->|]; [injection Hm' as <-; right; exists g; auto | right; exists f'; auto].
    - (* LUnloaded *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|[|u acc] w z] eqn:Hl; try discriminate; injection H as <-.
      relifeR SI EP NFx Hx; exact Logic.I.
    - (* LRemove *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      dif H; [injection H as <- | discriminate].
      apply (ep_frameR γ); [exact SI | exact EP | intros; reflexivity | intros; reflexivity | exact NFx |].
      intros m f' Hm; unfold with_fibers, fupd in Hm; cbn in Hm.
      destruct (Nat.eqb_spec m x); [discriminate | right; exists f'; auto].
    - (* OReact *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      destruct (nth_error (reacts Σ (prog (fcomp f))) i) as [c|]; [|discriminate].
      destruct (disposed f || conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      exact (ep_reactR γ x f c acc w SI EP Hx Hl NFx).
    - (* ORestart *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (disposed f); [discriminate|].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate; injection H as <-;
      (relifeR SI EP NFx Hx; exact Logic.I).
  Qed.

  (** * [SLInv] and the root ledger under a reaction *)

  Lemma react_shape (γ γ' : State) n i :
    step γ (OReact n i) = Some γ' ->
    exists f acc w c, fibers γ n = Some f /\ life f = Active Σ acc w /\
      nth_error (reacts Σ (prog (fcomp f))) i = Some c /\ disposed f = false /\
      γ' = set_life Σ (bump Σ (with_fibers Σ γ (fupd Σ (fibers γ) (next γ)
             (Some (mkFiber Σ c (Some n) false (Inactive Σ None)))))) n f
             (Active Σ (USpawn Σ (next γ) :: acc) w).
  Proof.
    cbn [Calculus.step]; destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
    destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
    destruct (nth_error (reacts Σ (prog (fcomp f))) i) as [c|] eqn:Hc; [|discriminate].
    destruct (disposed f) eqn:Hd; [discriminate|].
    destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; intros [= <-].
    exists f, acc, w, c; auto.
  Qed.

  Lemma sl_react (γ γ' : State) n i :
    SInvW γ -> SLInv γ -> step γ (OReact n i) = Some γ' -> SLInv γ'.
  Proof.
    intros SI SL H.
    destruct (react_shape γ γ' n i H) as (f & acc & w & c' & Hx & Hl & _ & _ & ->).
    pose proof (sinvw_wf γ SI) as W.
    pose proof (wf_names K_eq_dec Σ prog γ W n f Hx) as Hxlt.
    set (ch := mkFiber Σ c' (Some n) false (Inactive Σ None)).
    set (γ1 := bump Σ (with_fibers Σ γ (fupd Σ (fibers γ) (next γ) (Some ch)))).
    assert (F1 : forall m, fibers γ1 m = if Nat.eqb m (next γ) then Some ch else fibers γ m)
      by (intros; reflexivity).
    assert (LV : forall m, Live γ m -> Live γ1 m).
    { intros m (fm & Hm & Hd); exists fm; split; [|exact Hd]; rewrite F1.
      pose proof (wf_names K_eq_dec Σ prog γ W m fm Hm).
      rewrite (proj2 (Nat.eqb_neq m (next γ)) ltac:(lia)); exact Hm. }
    assert (SL1 : SLInv γ1).
    { split.
      - intros n' fn m Hn Hin; rewrite F1 in Hn; destruct (Nat.eqb_spec n' (next γ)).
        + injection Hn as <-; cbn in Hin; destruct Hin.
        + destruct (sl_live _ _ SL n' fn m Hn Hin) as [A|A]; [left; exact A | right; exact (LV m A)].
      - intros n' fn Hn; rewrite F1 in Hn; destruct (Nat.eqb_spec n' (next γ));
          [injection Hn as <-; constructor | exact (sl_nodup _ _ SL n' fn Hn)].
      - intros m fm q Hm Hq; rewrite F1 in Hm; destruct (Nat.eqb_spec m (next γ)) as [->|].
        + injection Hm as <-; cbn in Hq; injection Hq as <-; exact Hxlt.
        + exact (sl_par _ _ SL m fm q Hm Hq). }
    apply (sl_relife Σ γ1 γ1 n f); [exact SL1 | reflexivity | | |].
    - rewrite F1, (proj2 (Nat.eqb_neq n (next γ)) ltac:(lia)); exact Hx.
    - intros m [<-|Hin]; right.
      + exists ch; split; [rewrite F1, Nat.eqb_refl; reflexivity | reflexivity].
      + apply LV; apply (live_kept Σ γ n f m SL Hx); [rewrite Hl; exact Hin|].
        rewrite Hl; intros (a1 & w1 & z1 & E); discriminate.
    - cbn [acc_of spawns]; constructor.
      + intros Hin; apply (in_spawns) in Hin.
        assert (Hin' : In (USpawn Σ (next γ)) (acc_of (life f))) by (rewrite Hl; exact Hin).
        pose proof (wf_spawn_lt K_eq_dec Σ prog γ W n f (next γ) Hx Hin'); lia.
      + pose proof (sl_nodup _ _ SL n f Hx) as N; rewrite Hl in N; exact N.
  Qed.

  (** A reaction's child is not a root. *)
  Lemma rk_react (γ γ' : State) n i :
    SInvW γ -> step γ (OReact n i) = Some γ' -> RootKeep γ γ'.
  Proof.
    intros SI H.
    destruct (react_shape γ γ' n i H) as (f & acc & w & c' & Hx & Hl & _ & _ & ->).
    pose proof (sinvw_wf γ SI) as W.
    pose proof (wf_names K_eq_dec Σ prog γ W n f Hx) as Hxlt.
    split.
    - intros m f' Hm Hp; unfold set_life, set_fiber, bump, with_fibers, fupd in Hm; cbn in Hm.
      destruct (Nat.eqb_spec m n) as [->|].
      + injection Hm as <-; exists f; auto.
      + destruct (Nat.eqb_spec m (next γ)); [injection Hm as <-; discriminate | exists f'; auto].
    - intros m f0 Hm Hp Hd; unfold set_life, set_fiber, bump, with_fibers, fupd; cbn.
      destruct (Nat.eqb_spec m n) as [->|].
      + rewrite Hx in Hm; injection Hm as <-; eexists; split; [reflexivity | auto].
      + pose proof (wf_names K_eq_dec Σ prog γ W m f0 Hm).
        rewrite (proj2 (Nat.eqb_neq m (next γ)) ltac:(lia)); exists f0; auto.
  Qed.

  (** [Dynamic.ledger_life], from any step that keeps the roots. *)
  Lemma ledger_rk (γ γ' : State) rs done ℓ :
    Ledger Σ γ rs done -> SInvW γ -> RootKeep γ γ' -> step γ ℓ = Some γ' -> Ledger Σ γ' rs done.
  Proof.
    intros L SI [RK1 RK2] H.
    pose proof (sinvw_wf γ SI) as W.
    pose proof (step_next K_eq_dec Σ prog γ γ' ℓ H) as Hnx.
    split; [exact (lg_len _ _ _ _ L) | exact (lg_nodup _ _ _ _ L) | | exact (lg_dis _ _ _ _ L) | |].
    - intros n Hn; pose proof (lg_lt _ _ _ _ L n Hn); lia.
    - intros i n Hn.
      pose proof (lg_lt _ _ _ _ L n (nth_error_In _ _ Hn)) as Hlt.
      destruct (lg_at _ _ _ _ L i n Hn) as [[N D]|(f & Hf & Pf & Cf & Df)].
      + left; split; [|exact D].
        destruct (fibers γ' n) as [f'|] eqn:E; [|reflexivity].
        destruct (new_fiber K_eq_dec Σ prog γ γ' ℓ n f' W H N E) as [-> _]; lia.
      + destruct (fibers γ' n) as [f'|] eqn:E.
        * right; exists f'.
          destruct (fiber_step K_eq_dec Σ prog γ γ' ℓ n f f' W H Hf E) as (Ec & Ep & _).
          assert (Pf' : parent f' = None) by congruence.
          destruct (RK1 n f' E Pf') as (f0 & H0 & _ & _ & D0).
          rewrite Hf in H0; injection H0 as <-.
          split; [reflexivity|]; split; [exact Pf'|]; split; [rewrite Ec; exact Cf|].
          rewrite <- D0; exact Df.
        * left; split; [reflexivity|]; apply Df.
          destruct (disposed f) eqn:Hd; [reflexivity|].
          destruct (RK2 n f Hf Pf Hd) as (f' & Hf' & _); congruence.
    - intros n f' Hn Hp; destruct (RK1 n f' Hn Hp) as (f & Hf & Pf & _); exact (lg_root _ _ _ _ L n f Hf Pf).
  Qed.

  (** * Final states *)

  Lemma find_prov_sp rs (evs : list Ev) k : find_prov (map TSpawn rs ++ evs) k = find_prov evs k.
  Proof. induction rs as [|c rs IH]; cbn; [reflexivity | exact IH]. Qed.

  Lemma evOps_sp rs (evs : list Ev) k : evOps k (map TSpawn rs ++ evs) = evOps k evs.
  Proof. induction rs as [|c rs IH]; cbn; [reflexivity | exact IH]. Qed.

  Lemma corr_len (γ : State) c w acc evs : Corr γ c w acc evs -> length acc = length evs.
  Proof. intros H; induction H; cbn; congruence. Qed.

  Definition FinalR (γ : State) : Prop := PInvR γ /\ settled Σ prog γ /\ NoFailed Σ γ.
  Definition FinalSR (γ : State) : Prop := FinalR γ /\ SLInv γ.

  Lemma final_fiberR (γ : State) n f : FinalR γ -> fibers γ n = Some f ->
    life f = Inactive Σ None \/ exists acc w rs evs, life f = Active Σ acc w /\
      Tr (fcomp f) (rho γ w) evs PDone /\ Corr γ (fcomp f) w acc (map TSpawn rs ++ evs).
  Proof.
    intros ([_ _ EP] & St & NF) Hn.
    destruct (settled_shape Σ prog γ n f St NF Hn) as [_ [[Hl _]|(acc & w & Hl & _)]].
    - left; exact Hl.
    - right; pose proof (EP n f Hn) as E; rewrite Hl in E; destruct E as (rs & evs & T & Co).
      exists acc, w, rs, evs; auto.
  Qed.

  Lemma final_itemsR (γ : State) k b p t :
    FinalR γ -> binds γ k = Some b -> Item γ k p t -> p = pid b.
  Proof.
    intros Fi Hb (m & fm & g & Hm & I).
    pose proof (sinvw_wf γ (pr_s _ (proj1 Fi))) as W.
    destruct (final_fiberR γ m fm Fi Hm) as [E|(acc & w & rs & evs & Hl & T & Co)];
      [unfold uacc in I; rewrite E in I; destruct I|].
    unfold uacc in I; rewrite Hl in I; cbn [acc_of] in I; apply in_uops in I.
    pose proof (corr_item γ _ w acc _ k p t g Co I) as Hc.
    destruct (kmem K_eq_dec k (cdeps (fcomp fm))).
    - apply lv_In in Hc.
      assert (Hc' : In (k, p) (view_of Σ (life fm))) by (rewrite Hl; exact Hc).
      destruct (wf_view K_eq_dec Σ prog γ W m fm k p Hm Hc') as (b' & Hb' & <- & _); congruence.
    - assert (Hc' : In (UProv Σ k p) (acc_of (life fm))) by (rewrite Hl; exact Hc).
      destruct (wf_uprov K_eq_dec Σ prog γ W m fm k p Hm Hc') as (b' & Hb' & <- & _); congruence.
  Qed.

  Lemma final_blocksR (γ : State) k b L B s0 s :
    FinalR γ -> next γ <= B -> binds γ k = Some b -> PendList γ k (pid b) L -> Replay L s0 s ->
    exists s', Replay (concat (map (blockAt γ k) (seq 0 B))) s0 s' /\ s ≃ s'.
  Proof.
    intros Fi HB Hb [Hs HL] R.
    pose proof (pr_s _ (proj1 Fi)) as SI.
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
                pose proof (final_itemsR γ k b p t Fi Hb It) as Ep; subst p.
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

  (** * Surviving reactions, and correspondence by rank *)

  (** [Rx γ n rs]: [n] is Active and [rs] lists the components of the
      reactions on top of its accumulator, newest first. *)
  Definition Rx (γ : State) (n : nat) (rs : list C) : Prop :=
    exists f acc w evs, fibers γ n = Some f /\ life f = Active Σ acc w /\
      Tr (fcomp f) (rho γ w) evs PDone /\ Corr γ (fcomp f) w acc (map TSpawn rs ++ evs).

  (** Fibers with the same canonical name carry the same reactions. *)
  Definition RxMatch (la lb : nat -> nat) (γa γb : State) : Prop :=
    forall x na nb rsa rsb, CN la γa na x -> CN lb γb nb x -> Rx γa na rsa -> Rx γb nb rsb -> rsa = rsb.

  Lemma rxm_sym la lb (γa γb : State) : RxMatch la lb γa γb -> RxMatch lb la γb γa.
  Proof. intros R x na nb rsa rsb A B Ra Rb2; symmetry; exact (R x nb na rsb rsa B A Rb2 Ra). Qed.

  Definition CorrespR (la lb : nat -> nat) (γa γb : State) (r : nat) : Prop :=
    forall x na fa, CN la γa na x -> fibers γa na = Some fa -> rank (fcomp fa) < r ->
      exists nb fb, CN lb γb nb x /\ fibers γb nb = Some fb /\ fcomp fb = fcomp fa /\
        is_active Σ (life fb) = is_active Σ (life fa) /\
        forall acca wa rsa evsa accb wb rsb evsb, life fa = Active Σ acca wa -> life fb = Active Σ accb wb ->
          Tr (fcomp fa) (rho γa wa) evsa PDone -> Corr γa (fcomp fa) wa acca (map TSpawn rsa ++ evsa) ->
          Tr (fcomp fb) (rho γb wb) evsb PDone -> Corr γb (fcomp fb) wb accb (map TSpawn rsb ++ evsb) ->
          rsa = rsb /\ evsa = evsb.

  (** [SpawnConf.bind_move], with reactions: a key bound by an Active
      fiber below rank [r] at [γx] is bound by an Active fiber at [γy],
      with the same initial state, once the fibers below [r] correspond.
      No provision invariant is used: the binding moves along equal
      traces ([StateConf.transfer]). *)
  Lemma bind_moveR lx ly (γx γy : State) r k c bx fo :
    FinalSR γx -> FinalSR γy -> CorrespR lx ly γx γy r ->
    rank c <= r -> In k (cdeps c) -> binds γx k = Some bx ->
    fibers γx (owner bx) = Some fo -> is_active Σ (life fo) = true ->
    exists bb fo', binds γy k = Some bb /\ fibers γy (owner bb) = Some fo' /\
      is_active Σ (life fo') = true /\ inilog γx (pid bx) = inilog γy (pid bb).
  Proof.
    intros Fx Fy IH Hrc Hk Hbx Hfo Hao.
    pose proof (sinvw_wf γx (pr_s _ (proj1 (proj1 Fx)))) as Wx; pose proof (sinvw_wf γy (pr_s _ (proj1 (proj1 Fy)))) as Wy.
    destruct (wf_bind K_eq_dec Σ prog γx Wx k bx Hbx) as (fo0 & Hfo0 & _ & Hkp & _).
    rewrite Hfo in Hfo0; injection Hfo0 as <-.
    assert (Hrk : rank (fcomp fo) < r).
    { pose proof (Hrank (fcomp fo) c (or_introl (ex_intro _ k (conj (kmem_In K_eq_dec k _ Hkp) Hk)))); lia. }
    destruct (cn_total_w K_eq_dec Σ prog lx γx _ fo (pr_s _ (proj1 (proj1 Fx))) (proj2 Fx) Hfo) as [y Hy].
    destruct (IH y _ fo Hy Hfo Hrk) as (oy & foy & _ & Hfoy & _ & Hay & Hev).
    destruct (final_fiberR γx _ fo (proj1 Fx) Hfo) as [E|(accx & wx & rsx & evsx & Lx & Tx & Cx)];
      [rewrite E in Hao; discriminate|].
    rewrite Hao in Hay.
    destruct (final_fiberR γy oy foy (proj1 Fy) Hfoy) as [E|(accy & wy & rsy & evsy & Ly & Ty & Cy)];
      [rewrite E in Hay; discriminate|].
    destruct (Hev accx wx rsx evsx accy wy rsy evsy Lx Ly Tx Cx Ty Cy) as [<- <-].
    destruct (transfer γx γy (owner bx) oy fo foy accx wx accy wy _ k bx Wx Wy Hfo Hfoy Lx Ly Cx Cy Hbx eq_refl)
      as (bb & Hbb & Hob & Hi).
    exists bb, foy; split; [exact Hbb|]; split; [rewrite Hob; exact Hfoy|].
    split; [rewrite Ly; reflexivity | exact Hi].
  Qed.

  Lemma corr_pairR la lb (γa γb : State) r x na fa nb fb :
    FinalSR γa -> FinalSR γb -> CorrespR la lb γa γb r -> CorrespR lb la γb γa r ->
    RxMatch la lb γa γb -> CN la γa na x -> CN lb γb nb x ->
    fibers γa na = Some fa -> fibers γb nb = Some fb -> fcomp fb = fcomp fa -> rank (fcomp fa) <= r ->
    is_active Σ (life fb) = is_active Σ (life fa) /\
    forall acca wa rsa evsa accb wb rsb evsb, life fa = Active Σ acca wa -> life fb = Active Σ accb wb ->
      Tr (fcomp fa) (rho γa wa) evsa PDone -> Corr γa (fcomp fa) wa acca (map TSpawn rsa ++ evsa) ->
      Tr (fcomp fb) (rho γb wb) evsb PDone -> Corr γb (fcomp fb) wb accb (map TSpawn rsb ++ evsb) ->
      rsa = rsb /\ evsa = evsb.
  Proof.
    intros Fa Fb IHab IHba RX CNa CNb Ha Hb Hc Hr.
    pose proof (sinvw_wf γa (pr_s _ (proj1 (proj1 Fa)))) as Wa; pose proof (sinvw_wf γb (pr_s _ (proj1 (proj1 Fb)))) as Wb.
    pose proof (proj1 (proj2 (proj1 Fa))) as Sta; pose proof (proj1 (proj2 (proj1 Fb))) as Stb.
    pose proof (proj2 (proj2 (proj1 Fa))) as NFa; pose proof (proj2 (proj2 (proj1 Fb))) as NFb.
    pose proof (active_iff_w γa na fa Wa Sta NFa Ha) as Aa.
    pose proof (active_iff_w γb nb fb Wb Stb NFb Hb) as Ab.
    rewrite Hc in Ab.
    split.
    - destruct (is_active Σ (life fa)) eqn:Ea, (is_active Σ (life fb)) eqn:Eb; try reflexivity.
      + apply (proj2 Ab); intros k Hk.
        destruct (proj1 Aa eq_refl k Hk) as (b & fo & Hb' & Hfo & Hao).
        destruct (bind_moveR la lb γa γb r k (fcomp fa) b fo Fa Fb IHab Hr Hk Hb' Hfo Hao)
          as (bb & fo' & Hbb & Hfo' & Hao' & _).
        exists bb, fo'; auto.
      + symmetry; apply (proj2 Aa); intros k Hk.
        destruct (proj1 Ab eq_refl k Hk) as (b & fo & Hb' & Hfo & Hao).
        destruct (bind_moveR lb la γb γa r k (fcomp fa) b fo Fb Fa IHba Hr Hk Hb' Hfo Hao)
          as (bb & fo' & Hbb & Hfo' & Hao' & _).
        exists bb, fo'; auto.
    - intros acca wa rsa evsa accb wb rsb evsb La Lb Ta Coa Tb Cob.
      split.
      { apply (RX x na nb rsa rsb CNa CNb).
        - exists fa, acca, wa, evsa; auto.
        - exists fb, accb, wb, evsb; auto. }
      rewrite Hc in Tb.
      apply (tr_done_eq (fcomp fa) (rho γa wa) (rho γb wb)); [|exact Ta | exact Tb].
      intros k Hk.
      destruct (view_active γa na fa acca wa k Wa Sta NFa Ha La Hk) as (ba & foa & Hwa & Hba & Hfoa & Haoa).
      destruct (view_bind K_eq_dec Σ prog γb nb fb accb wb k Wb Hb Lb ltac:(rewrite Hc; exact Hk)) as (bb & Hvb & Hbb).
      destruct (bind_moveR la lb γa γb r k (fcomp fa) ba foa Fa Fb IHab Hr Hk Hba Hfoa Haoa)
        as (bb' & _ & Hbb' & _ & _ & Hi).
      rewrite Hbb in Hbb'; injection Hbb' as <-.
      unfold rho; rewrite Hwa, Hvb; exact Hi.
  Qed.

  Lemma corr_stepR la lb (γa γb : State) r :
    FinalSR γa -> FinalSR γb -> RootsMatch la lb γa γb -> RxMatch la lb γa γb ->
    CorrespR la lb γa γb r -> CorrespR lb la γb γa r -> CorrespR la lb γa γb (Datatypes.S r).
  Proof.
    intros Fa Fb RM RX IHab IHba x na fa CNa Ha Hr.
    assert (Hr' : rank (fcomp fa) <= r) by lia.
    pose proof (pr_t _ (proj1 (proj1 Fa))) as TIa.
    pose proof (pr_t _ (proj1 (proj1 Fb))) as TIb.
    assert (Find : exists nb fb, CN lb γb nb x /\ fibers γb nb = Some fb /\ fcomp fb = fcomp fa).
    { inversion CNa as [n f Hn Hp|n f p fp y j Hn Hp Hfp Hy Hj]; subst; rewrite Ha in Hn; injection Hn as <-.
      - destruct (RM na fa Ha Hp) as (nb & fb & Hfb & Hpb & Hl & Hcb).
        exists nb, fb; split; [rewrite <- Hl; exact (cn_root Σ lb γb nb fb Hfb Hpb) | auto].
      - destruct (final_fiberR γa p fp (proj1 Fa) Hfp) as [E|(accp & wp & rsp & evp & Lp & Tp & Cp)].
        { unfold SpawnAt in Hj; rewrite E in Hj; cbn in Hj; destruct j; discriminate. }
        unfold SpawnAt in Hj; rewrite Lp in Hj; cbn [acc_of] in Hj.
        destruct (f2_nth _ _ _ j na (f2_rev _ _ _ (corr_f2 K_eq_dec Σ prog _ _ _ _ _ Cp)) Hj) as (c' & Hc' & Hca).
        pose proof (Hca fa Ha) as Ec.
        assert (Hin : In (USpawn Σ na) (acc_of (life fp))).
        { rewrite Lp; apply in_spawns, (proj2 (in_rev _ _)); exact (nth_error_In _ _ Hj). }
        pose proof (i2_spawn Σ prog γa (tw_inv2 K_eq_dec Σ prog γa TIa)
                      p fp na fa Hfp Hin Ha) as Hsp.
        assert (Hrp : rank (fcomp fp) < r).
        { pose proof (Hrank (fcomp fp) (fcomp fa) (or_intror Hsp)); lia. }
        destruct (IHab y p fp Hy Hfp Hrp) as (pb & fpb & CNpb & Hfpb & Hcpb & Hapb & Hevp).
        rewrite Lp in Hapb; cbn in Hapb.
        destruct (final_fiberR γb pb fpb (proj1 Fb) Hfpb) as [E|(accpb & wpb & rspb & evpb & Lpb & Tpb & Cpb)];
          [rewrite E in Hapb; discriminate|].
        destruct (Hevp accp wp rsp evp accpb wpb rspb evpb Lp Lpb Tp Cp Tpb Cpb) as [Ers Eev].
        rewrite Ers, Eev in Hc'.
        destruct (f2_nth_r _ _ _ j c' (f2_rev _ _ _ (corr_f2 K_eq_dec Σ prog _ _ _ _ _ Cpb)) Hc') as (nb & Hnb & Hcb).
        assert (Inb : In nb (spawns (acc_of (life fpb)))).
        { rewrite Lpb; apply (proj2 (in_rev _ _)); exact (nth_error_In _ _ Hnb). }
        destruct (sl_live _ _ (proj2 Fb) pb fpb nb Hfpb Inb) as [(a1 & w1 & z1 & E)|(fb & Hfb & _)];
          [rewrite Lpb in E; discriminate|].
        pose proof (tw_so K_eq_dec Σ prog γb TIb pb fpb nb fb Hfpb
                      (proj1 (in_spawns _ _) Inb) Hfb) as Hpar.
        exists nb, fb; split; [|split; [exact Hfb | rewrite (Hcb fb Hfb); exact (eq_sym Ec)]].
        apply (cn_child Σ lb γb nb fb pb fpb y j Hfb Hpar Hfpb CNpb); unfold SpawnAt; rewrite Lpb; exact Hnb. }
    destruct Find as (nb & fb & CNb & Hb & Hc).
    destruct (corr_pairR la lb γa γb r x na fa nb fb Fa Fb IHab IHba RX CNa CNb Ha Hb Hc Hr') as [Hact Htr].
    exists nb, fb; auto.
  Qed.

  Lemma corresp_allR l1 l2 (γ1 γ2 : State) :
    FinalSR γ1 -> FinalSR γ2 -> RootsMatch l1 l2 γ1 γ2 -> RootsMatch l2 l1 γ2 γ1 -> RxMatch l1 l2 γ1 γ2 ->
    forall r, CorrespR l1 l2 γ1 γ2 r /\ CorrespR l2 l1 γ2 γ1 r.
  Proof.
    intros F1 F2 R12 R21 RX r; induction r as [|r [IH12 IH21]].
    - split; intros x na fa _ _ Hr; lia.
    - split; [exact (corr_stepR l1 l2 γ1 γ2 r F1 F2 R12 RX IH12 IH21)
             | exact (corr_stepR l2 l1 γ2 γ1 r F2 F1 R21 (rxm_sym _ _ _ _ RX) IH21 IH12)].
  Qed.

  (** * Confluence at the level of states, with reactions *)
  Theorem final_agreeR l1 l2 (γ1 γ2 : State) :
    FinalSR γ1 -> FinalSR γ2 -> RootInj l1 γ1 -> RootInj l2 γ2 ->
    RootsMatch l1 l2 γ1 γ2 -> RootsMatch l2 l1 γ2 γ1 -> RxMatch l1 l2 γ1 γ2 ->
    AgreeL l1 l2 γ1 γ2.
  Proof.
    intros F1 F2 RI1 RI2 RM12 RM21 RX; unfold AgreeL.
    pose proof (proj2 F1) as S1; pose proof (proj2 F2) as S2.
    pose proof (proj1 (proj1 F1)) as P1; pose proof (proj1 (proj1 F2)) as P2.
    pose proof (pr_s _ P1) as SI1; pose proof (pr_s _ P2) as SI2.
    pose proof (sinvw_wf γ1 SI1) as W1; pose proof (sinvw_wf γ2 SI2) as W2.
    (* the induction depth: above every rank present in either state *)
    set (R := Datatypes.S (max_rank Σ rank γ1 + max_rank Σ rank γ2)).
    destruct (corresp_allR l1 l2 γ1 γ2 F1 F2 RM12 RM21 RX R) as [C12 C21].
    assert (Hr1 : forall n f, fibers γ1 n = Some f -> rank (fcomp f) < R)
      by (intros n f H; pose proof (max_rank_spec K_eq_dec Σ prog rank γ1 n f W1 H); unfold R; lia).
    assert (Hr2 : forall n f, fibers γ2 n = Some f -> rank (fcomp f) < R)
      by (intros n f H; pose proof (max_rank_spec K_eq_dec Σ prog rank γ2 n f W2 H); unfold R; lia).
    (* owners correspond *)
    assert (Own : forall la lb (γa γb : State) (Fa : FinalSR γa) (Fb : FinalSR γb),
              (forall n f, fibers γa n = Some f -> rank (fcomp f) < R) ->
              CorrespR la lb γa γb R ->
              forall k ba x, binds γa k = Some ba -> CN la γa (owner ba) x ->
              exists bb, binds γb k = Some bb /\ CN lb γb (owner bb) x).
    { intros la lb γa γb Fa Fb Hra Cab k ba x Hba Hx.
      pose proof (sinvw_wf γa (pr_s _ (proj1 (proj1 Fa)))) as Wa; pose proof (sinvw_wf γb (pr_s _ (proj1 (proj1 Fb)))) as Wb.
      destruct (wf_bind K_eq_dec Σ prog γa Wa k ba Hba) as (fo & Hfo & _ & _ & Hup).
      destruct (final_fiberR γa _ fo (proj1 Fa) Hfo) as [E|(acc & w & rs & evs & Lo & To & Co)];
        [rewrite E in Hup; destruct Hup|].
      destruct (Cab x _ fo Hx Hfo (Hra _ _ Hfo)) as (ob & fob & CNb & Hfob & _ & Ha & Hev).
      rewrite Lo in Ha; cbn in Ha.
      destruct (final_fiberR γb ob fob (proj1 Fb) Hfob) as [E|(accb & wb & rsb & evsb & Lb & Tb & Cb)];
        [rewrite E in Ha; discriminate|].
      destruct (Hev acc w rs evs accb wb rsb evsb Lo Lb To Co Tb Cb) as [<- <-].
      destruct (transfer γa γb (owner ba) ob fo fob acc w accb wb _ k ba Wa Wb Hfo Hfob Lo Lb Co Cb Hba eq_refl)
        as (bb & Hbb & Hob & _).
      exists bb; split; [exact Hbb | rewrite Hob; exact CNb]. }
    split; [intros n f H; exact (cn_total_w K_eq_dec Σ prog l1 γ1 n f SI1 S1 H)|].
    split; [intros n f H; exact (cn_total_w K_eq_dec Σ prog l2 γ2 n f SI2 S2 H)|].
    split; [intros n x x'; exact (cn_fun Σ l1 γ1 n x x' S1)|].
    split; [intros n x x'; exact (cn_fun Σ l2 γ2 n x x' S2)|].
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
    destruct (cn_total_w K_eq_dec Σ prog l1 γ1 _ fo1 SI1 S1 Hfo1) as [x Hx].
    destruct (Own l1 l2 γ1 γ2 F1 F2 Hr1 C12 k b1 x Hb1 Hx) as (b2' & Hb2' & Hx2).
    rewrite Hb2 in Hb2'; injection Hb2' as <-.
    destruct (C12 x _ fo1 Hx Hfo1 (Hr1 _ _ Hfo1)) as (o2 & fo2' & CN2 & Hfo2' & Hc0 & Ha0 & Htr).
    rewrite <- (cn_inj Σ l2 γ2 _ _ x RI2 Hx2 CN2) in Hfo2'; rewrite Hfo2 in Hfo2'; injection Hfo2' as <-.
    destruct (final_fiberR γ1 _ fo1 (proj1 F1) Hfo1) as [E|(acc1 & w1 & rs1 & evs1 & L1' & T1 & C1)];
      [rewrite E in Hup1; destruct Hup1|].
    destruct (final_fiberR γ2 _ fo2 (proj1 F2) Hfo2) as [E|(acc2 & w2 & rs2 & evs2 & L2' & T2 & C2)];
      [rewrite E in Hup2; destruct Hup2|].
    destruct (Htr acc1 w1 rs1 evs1 acc2 w2 rs2 evs2 L1' L2' T1 C1 T2 C2) as [_ Eev].
    pose proof (wf_uprov_unique K_eq_dec Σ prog γ1 W1 _ fo1 Hfo1) as U1; rewrite L1' in U1, Hup1.
    pose proof (wf_uprov_unique K_eq_dec Σ prog γ2 W2 _ fo2 Hfo2) as U2; rewrite L2' in U2, Hup2.
    destruct (corr_find γ1 _ w1 acc1 _ k (pid b1) C1 U1 Hup1) as (s1' & Hi1' & Hf1).
    destruct (corr_find γ2 _ w2 acc2 _ k (pid b2) C2 U2 Hup2) as (s2' & Hi2' & Hf2).
    rewrite find_prov_sp in Hf1, Hf2.
    assert (s02 = s01) by (rewrite Eev in Hf1; congruence); subst s02.
    (* the same operations, along the renaming, fiber by fiber *)
    destruct (final_blocksR γ1 k b1 L1 (next γ1) s01 s1 (proj1 F1) (le_n _) Hb1 PL1 Rp1) as (x1 & X1 & Ex1).
    destruct (final_blocksR γ2 k b2 L2 (next γ2) s01 s2 (proj1 F2) (le_n _) Hb2 PL2 Rp2) as (x2 & X2 & Ex2).
    assert (EM : Permutation (filter nonnil (map (map fst) (map (blockAt γ1 k) (seq 0 (next γ1)))))
                             (filter nonnil (map (map fst) (map (blockAt γ2 k) (seq 0 (next γ2)))))).
    { rewrite !map_map.
      apply (perm_bij_blocks _ _ (fun a b => exists x, CN l1 γ1 a x /\ CN l2 γ2 b x));
        [apply seq_NoDup | apply seq_NoDup | | | | |].
      - intros a _; unfold blockAt, itemsAt; destruct (fibers γ1 a) as [fa|] eqn:Ha; [|left; reflexivity].
        right; destruct (cn_total_w K_eq_dec Σ prog l1 γ1 a fa SI1 S1 Ha) as [y Hy].
        destruct (C12 y a fa Hy Ha (Hr1 _ _ Ha)) as (b & fb & Hyb & Hb & _).
        exists b; split; [apply in_seq; pose proof (wf_names K_eq_dec Σ prog γ2 W2 b fb Hb); lia | exists y; auto].
      - intros b _; unfold blockAt, itemsAt; destruct (fibers γ2 b) as [fb|] eqn:Hb; [|left; reflexivity].
        right; destruct (cn_total_w K_eq_dec Σ prog l2 γ2 b fb SI2 S2 Hb) as [y Hy].
        destruct (C21 y b fb Hy Hb (Hr2 _ _ Hb)) as (a & fa & Hya & Ha & _).
        exists a; split; [apply in_seq; pose proof (wf_names K_eq_dec Σ prog γ1 W1 a fa Ha); lia | exists y; auto].
      - intros a b b' (y & Ha & Hb) (y' & Ha' & Hb').
        rewrite (cn_fun Σ l1 γ1 a y y' S1 Ha Ha') in Hb; exact (cn_inj Σ l2 γ2 b b' y' RI2 Hb Hb').
      - intros a a' b (y & Ha & Hb) (y' & Ha' & Hb').
        rewrite (cn_fun Σ l2 γ2 b y y' S2 Hb Hb') in Ha; exact (cn_inj Σ l1 γ1 a a' y' RI1 Ha Ha').
      - intros a b (y & Ha & Hb).
        destruct (cn_present Σ l1 γ1 a y Ha) as [fa Hfa]; destruct (cn_present Σ l2 γ2 b y Hb) as [fb Hfb].
        destruct (C12 y a fa Ha Hfa (Hr1 _ _ Hfa)) as (b' & fb' & Hb' & Hfb' & _ & Hact & Htr').
        rewrite <- (cn_inj Σ l2 γ2 _ _ y RI2 Hb Hb') in Hfb'; rewrite Hfb in Hfb'; injection Hfb' as <-.
        unfold blockAt, itemsAt; rewrite Hfa, Hfb, !map_rev; f_equal.
        destruct (final_fiberR γ1 a fa (proj1 F1) Hfa) as [Ea|(acca & wa & rsa & evsa & La & Ta & Ca)];
          destruct (final_fiberR γ2 b fb (proj1 F2) Hfb) as [Eb|(accb & wb & rsb & evsb & Lb & Tb & Cb)].
        + unfold uacc; rewrite Ea, Eb; reflexivity.
        + rewrite Ea, Lb in Hact; discriminate.
        + rewrite La, Eb in Hact; discriminate.
        + unfold uacc; rewrite La, Lb; cbn [acc_of].
          rewrite (corr_ops γ1 _ _ _ _ k Ca), (corr_ops γ2 _ _ _ _ k Cb), !evOps_sp; f_equal.
          exact (proj2 (Htr' acca wa rsa evsa accb wb rsb evsb La Lb Ta Ca Tb Cb)). }
    pose proof (replay_blocks_on (CoPair k) OpUsed Hwb HTI (CoPair_sym k) (HCom k) _ _ s01 x1 x2
                  (blocks_used_w γ1 k _ SI1) (blocks_cross_w K_eq_dec Σ prog γ1 k _ SI1 (seq_NoDup _ _)) EM X1 X2) as Es.
    transitivity s1; [exact E1|]; transitivity x1; [exact Ex1|]; transitivity x2; [exact Es|].
    transitivity s2; symmetry; assumption.
  Qed.

  (** A quiet state that keeps the invariants and has no failed fiber is final. *)
  Lemma quiet_finalR (γ : State) :
    PInvR γ -> SLInv γ -> quiet K_eq_dec Σ prog γ -> NoFailed Σ γ -> FinalSR γ.
  Proof.
    intros P SL Q NF; split; [|exact SL]; split; [exact P|]; split; [|exact NF].
    pose proof (pr_t _ P) as T.
    exact (quiet_settled_r K_eq_dec Σ prog rank γ Hrank
             (tw_wf K_eq_dec Σ prog γ T) (tw_inv2 K_eq_dec Σ prog γ T) Q).
  Qed.

  (** * Executions with reactions

      As [Dynamic.DRun], with reactions ([O-React]) taken anywhere, as the
      environment pleases. Reactions are not inputs: Theorem A asks only
      which of them survive. *)
  Inductive DRunR : State -> list nat -> list (@Input C) -> State -> list nat -> Prop :=
  | drr_nil γ rs : DRunR γ rs [] γ rs
  | drr_life γ rs ins ℓ γ1 γ2 rs2 :
      is_lifecycle ℓ -> step γ ℓ = Some γ1 -> DRunR γ1 rs ins γ2 rs2 -> DRunR γ rs ins γ2 rs2
  | drr_react γ rs ins n i γ1 γ2 rs2 :
      step γ (OReact n i) = Some γ1 -> DRunR γ1 rs ins γ2 rs2 -> DRunR γ rs ins γ2 rs2
  | drr_orch γ rs x ins ℓ γ1 γ2 rs2 :
      olabel rs x = Some ℓ -> step γ ℓ = Some γ1 -> DRunR γ1 (radd Σ rs γ x) ins γ2 rs2 ->
      DRunR γ rs (x :: ins) γ2 rs2.

  Lemma drun_drunR (γ γ' : State) rs ins rs' :
    DRun K_eq_dec Σ prog γ rs ins γ' rs' -> DRunR γ rs ins γ' rs'.
  Proof.
    intros R; induction R.
    - apply drr_nil.
    - eapply drr_life; eassumption.
    - eapply drr_orch; eassumption.
  Qed.

  Lemma drun_invR (γ γ' : State) rs ins rs' done :
    DRunR γ rs ins γ' rs' -> Ledger Σ γ rs done -> PInvR γ -> SLInv γ ->
    Ledger Σ γ' rs' (done ++ ins) /\ PInvR γ' /\ SLInv γ'.
  Proof.
    intros R; revert done.
    induction R as [γ rs|γ rs ins ℓ γ1 γ2 rs2 Hl Hs R IH|γ rs ins n i γ1 γ2 rs2 Hs R IH
                   |γ rs x ins ℓ γ1 γ2 rs2 Ho Hs R IH];
      intros done L P SL.
    - rewrite app_nil_r; auto.
    - apply IH; [exact (ledger_rk γ γ1 rs done ℓ L (pr_s _ P) (rk_stepS_w K_eq_dec Σ prog γ γ1 ℓ (pr_t _ P) (pr_s _ P) Hl Hs) Hs)
                | exact (pinv_stepR γ γ1 ℓ P Hs)
                | exact (sl_stepS_w K_eq_dec Σ prog γ γ1 ℓ (pr_t _ P) (pr_s _ P) SL Hl Hs)].
    - apply IH; [exact (ledger_rk γ γ1 rs done (OReact n i) L (pr_s _ P) (rk_react γ γ1 n i (pr_s _ P) Hs) Hs)
                | exact (pinv_stepR γ γ1 _ P Hs)
                | exact (sl_react γ γ1 n i (pr_s _ P) SL Hs)].
    - replace (done ++ x :: ins) with ((done ++ [x]) ++ ins) by (rewrite <- app_assoc; reflexivity).
      apply IH; [exact (ledger_orch_w K_eq_dec Σ prog γ γ1 rs done x ℓ L (sinvw_wf γ (pr_s _ P)) Ho Hs)
                | exact (pinv_stepR γ γ1 ℓ P Hs) |].
      destruct x as [c|i|i|i]; cbn [olabel] in Ho.
      + injection Ho as <-; exact (sl_insertS_w K_eq_dec Σ prog γ γ1 c (pr_s _ P) SL Hs).
      + destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate]; injection Ho as <-.
        destruct (lg_at _ _ _ _ L i n Hn) as [[N _]|(f & Hf & Pf & _)].
        * cbn [Calculus.step] in Hs; rewrite N in Hs; discriminate.
        * exact (sl_disposeS_w K_eq_dec Σ prog γ γ1 n f (pr_t _ P) SL Hf Pf Hs).
      + destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate]; injection Ho as <-.
        exact (sl_restart K_eq_dec Σ prog γ γ1 n SL Hs).
      + destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate]; injection Ho as <-.
        exact (sl_reset K_eq_dec Σ prog γ γ1 n SL Hs).
  Qed.

  (** ** Theorem A: residual confluence

      Two executions from the initial state, with reactions anywhere, that
      end quiet with no failed fiber, leave the same surviving roots in the
      same order ([scomps]), and leave the same surviving reactions under
      every canonical name ([RxMatch]), agree up to renaming. Nothing is
      asked of the schedule, nor of the reactions that came and went. *)
  Theorem react_agree ins1 ins2 (γ1 γ2 : State) rs1 rs2 :
    DRunR (@init K Σ C) [] ins1 γ1 rs1 -> DRunR (@init K Σ C) [] ins2 γ2 rs2 ->
    scomps ins1 = scomps ins2 ->
    quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    RxMatch (slab rs1 ins1) (slab rs2 ins2) γ1 γ2 ->
    AgreeL (slab rs1 ins1) (slab rs2 ins2) γ1 γ2.
  Proof.
    intros R1 R2 Es Q1 Q2 NF1 NF2 RX.
    assert (SL0 : SLInv (@init K Σ C)) by (split; intros; discriminate).
    destruct (drun_invR _ _ _ _ _ [] R1 (ledger_init Σ) pinvR_init SL0) as (L1 & P1 & S1).
    destruct (drun_invR _ _ _ _ _ [] R2 (ledger_init Σ) pinvR_init SL0) as (L2 & P2 & S2).
    cbn [app] in L1, L2.
    pose proof (quiet_finalR γ1 P1 S1 Q1 NF1) as F1.
    pose proof (quiet_finalR γ2 P2 S2 Q2 NF2) as F2.
    pose proof (proj1 (proj2 (proj1 F1))) as St1; pose proof (proj1 (proj2 (proj1 F2))) as St2.
    apply (final_agreeR _ _ γ1 γ2 F1 F2); try assumption.
    - exact (ledger_rootinj Σ prog γ1 rs1 ins1 L1 St1 NF1).
    - exact (ledger_rootinj Σ prog γ2 rs2 ins2 L2 St2 NF2).
    - exact (ledger_match Σ prog γ1 γ2 rs1 rs2 ins1 ins2 L1 L2 Es St1 NF1).
    - exact (ledger_match Σ prog γ2 γ1 rs2 rs1 ins2 ins1 L2 L1 (eq_sym Es) St2 NF2).
  Qed.

  (** The same inputs, any schedule, any reactions in between. *)
  Corollary react_confluence ins (γ1 γ2 : State) rs1 rs2 :
    DRunR (@init K Σ C) [] ins γ1 rs1 -> DRunR (@init K Σ C) [] ins γ2 rs2 ->
    quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    RxMatch (slab rs1 ins) (slab rs2 ins) γ1 γ2 ->
    AgreeL (slab rs1 ins) (slab rs2 ins) γ1 γ2.
  Proof. intros R1 R2; exact (react_agree ins ins γ1 γ2 rs1 rs2 R1 R2 eq_refl). Qed.

  (** Without reactions, no fiber carries any. *)
  Lemma rx_core (γ : State) n rs : PInvW K_eq_dec Σ prog γ -> Rx γ n rs -> rs = [].
  Proof.
    intros [_ _ EP] (f & acc & w & evs & Hn & Hl & T & Co).
    pose proof (EP n f Hn) as E; rewrite Hl in E; destruct E as (evs0 & T0 & Co0).
    pose proof (tr_done_eq (fcomp f) (rho γ w) (rho γ w) evs0 evs (fun _ _ => eq_refl) T0 T) as ->.
    apply corr_len in Co, Co0; rewrite length_app, length_map in Co.
    destruct rs; [reflexivity | cbn in Co; lia].
  Qed.

  (** ** Corollary A1: reactions that come and go leave no trace

      An execution whose reactions are all gone by the end (undone with
      their parent, at a reload or a removal) agrees with the static
      assembly of its surviving roots. *)
  Theorem react_static ins (γ γs : State) rs rss :
    DRunR (@init K Σ C) [] ins γ rs ->
    DRun K_eq_dec Σ prog (@init K Σ C) [] (map IIns (scomps ins)) γs rss ->
    quiet K_eq_dec Σ prog γ -> quiet K_eq_dec Σ prog γs -> NoFailed Σ γ -> NoFailed Σ γs ->
    (forall n rs', Rx γ n rs' -> rs' = []) ->
    AgreeL (slab rs ins) (slab rss (map IIns (scomps ins))) γ γs.
  Proof.
    intros R Rs Q Qs NF NFs NoR.
    assert (SL0 : SLInv (@init K Σ C)) by (split; intros; discriminate).
    destruct (drun_inv_w K_eq_dec Σ prog rank Hrank Hwb HUI HTI HRI HCom
                _ _ _ _ _ [] Rs (ledger_init Σ) (pinvw_init K_eq_dec Σ prog) SL0) as (_ & Ps & _).
    apply (react_agree ins _ γ γs rs rss R (drun_drunR _ _ _ _ _ Rs) (eq_sym (scomps_static _)) Q Qs NF NFs).
    intros x na nb rsa rsb _ _ Ra Rb2; rewrite (NoR na rsa Ra), (rx_core γs nb rsb Ps Rb2); reflexivity.
  Qed.

End ReactConf.
