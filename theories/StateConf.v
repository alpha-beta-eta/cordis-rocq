(** * Confluence, part 3: service states, without spawn

    For components that spawn nothing: two lifecycle executions from a
    common state that end quiet with no fiber failed leave every bound key
    with service states related by ≃ ([state_confluence]).

    1. Final states: every fiber is Inactive or Active with a complete ideal
       trace ([final_fiber]); a key's pending operations are all its items
       ([final_items]), and replay fiber after fiber ([final_blocks]).
    2. Path determinism: by induction on rank, corresponding Active fibers
       have the same trace ([final_evs]).
    3. The two pending lists hold the same operations, each fiber's in
       the same order, so [replay_shuffle_ex] relates their states.

    None of this needs totality ([Total]). Final states are read through
    [FinalW] ([PInvW] for [PInv]: no provision invariant). Steps 1-2 are
    then done together with the control layer, by induction on the rank
    ([agree]): a fiber is Active iff each key it needs is bound by an
    Active fiber ([active_iff_w], where [Confluence.active_iff] reads
    "declared by"), and two Active fibers with one trace bind the same
    keys with the same initial states ([transfer]).
    [confluence_no_total] gives the conclusions of
    [Confluence.control_confluence] and of [state_confluence] at once,
    from [PInvW] and with no [Total]; [state_confluence] is its last part.
    Without the service hypotheses [Total] is needed
    ([ConfNoTotal.control_confluence_needs_total]). The [Final] forms
    ([final_evs], [state_confluence_st]) are kept. *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses Permutation Sorted Wf_nat.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode.
Import ListNotations.

Section StateConf.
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
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Hypothesis NoSpawn : forall c c', ~ SpawnIn Σ c' (cbody c).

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
  Local Notation pend_used := (@pend_used K K_eq_dec Σ C prog) (only parsing).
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
  Local Notation SInvW := (@SInvW K K_eq_dec Σ C prog) (only parsing).
  Local Notation sinvw_wf := (@sinvw_wf K K_eq_dec Σ C prog) (only parsing).
  Local Notation sw_gf := (@sw_gf K K_eq_dec Σ C prog) (only parsing).
  Local Notation sw_inv := (@sw_inv K K_eq_dec Σ C prog) (only parsing).
  Local Notation pend_cross_w := (@pend_cross_w K K_eq_dec Σ C prog) (only parsing).
  Local Notation pend_used_w := (@pend_used_w K K_eq_dec Σ C prog) (only parsing).
  Local Notation tokOwner_spec_w := (@tokOwner_spec_w K K_eq_dec Σ C prog) (only parsing).
  Local Notation PInvW := (@PInvW K K_eq_dec Σ C prog) (only parsing).
  Local Notation pw_t := (@pw_t K K_eq_dec Σ C prog) (only parsing).
  Local Notation pw_s := (@pw_s K K_eq_dec Σ C prog) (only parsing).
  Local Notation pw_e := (@pw_e K K_eq_dec Σ C prog) (only parsing).
  Local Notation pinvw_wf := (@pinvw_wf K K_eq_dec Σ C prog) (only parsing).
  Local Notation pinv_pinvw := (@pinv_pinvw K K_eq_dec Σ C prog) (only parsing).
  Local Notation pinvw_step := (@pinvw_step K K_eq_dec Σ C prog rank Hrank Hwb HUI HTI HRI HCom) (only parsing).

  Local Notation Itm := (K * nat * nat * (S -> S))%type.
  Local Ltac dif H := match type of H with context [if ?b then _ else _] => destruct b end.

  (** ** Final states *)
  Definition itemsAt (γ : State) (k : K) (n : nat) : list (Op Σ * nat) :=
    match fibers γ n with Some f => itemsF γ k (uacc f) | None => [] end.

  (** A fiber's operations at [k], oldest first. *)
  Definition blockAt (γ : State) (k : K) (n : nat) : list (Op Σ * nat) := rev (itemsAt γ k n).

  Lemma flab_concat (lab : nat -> option nat) λ (F : nat -> list (Op Σ * nat)) l :
    flab onat_eq_dec lab λ (concat (map F l)) = concat (map (fun n => flab onat_eq_dec lab λ (F n)) l).
  Proof. induction l as [|n l IH]; [reflexivity|]; cbn [map concat]; rewrite flab_app, IH; reflexivity. Qed.

  Lemma concat_all_nil {A} (F : nat -> list A) l : (forall n, In n l -> F n = []) -> concat (map F l) = [].
  Proof.
    induction l as [|n l IH]; intros H; cbn; [reflexivity|].
    rewrite (H n (or_introl eq_refl)), IH; [reflexivity|]; intros n' Hn'; exact (H n' (or_intror Hn')).
  Qed.

  Lemma concat_single {A} (F : nat -> list A) l m :
    NoDup l -> In m l -> (forall n, In n l -> n <> m -> F n = []) -> concat (map F l) = F m.
  Proof.
    induction l as [|n l IH]; intros N Hm Hz; [destruct Hm|].
    apply NoDup_cons_iff in N as [Nn N]; cbn.
    destruct Hm as [->|Hm].
    - rewrite concat_all_nil; [apply app_nil_r|].
      intros n' Hn'; apply Hz; [right; exact Hn' | intros ->; contradiction].
    - rewrite (Hz n (or_introl eq_refl)); [cbn; apply IH; auto|].
      + intros n' Hn' Ne; apply Hz; [right; exact Hn' | exact Ne].
      + intros ->; contradiction.
  Qed.

  Lemma flab_const (lab : nat -> option nat) λ0 μ (l : list (Op Σ * nat)) :
    (forall x, In x l -> lab (snd x) = λ0) ->
    flab onat_eq_dec lab μ l = if onat_eq_dec μ λ0 then l else [].
  Proof.
    induction l as [|x l IH]; intros H; [destruct (onat_eq_dec μ λ0); reflexivity|].
    unfold flab in *; cbn; rewrite (H x (or_introl eq_refl)), IH by (intros y Hy; exact (H y (or_intror Hy))).
    destruct (onat_eq_dec λ0 μ), (onat_eq_dec μ λ0); congruence.
  Qed.

  Lemma flab_empty (lab : nat -> option nat) μ (l : list (Op Σ * nat)) :
    (forall x, In x l -> lab (snd x) <> μ) -> flab onat_eq_dec lab μ l = [].
  Proof.
    induction l as [|x l IH]; intros H; [reflexivity|].
    unfold flab in *; cbn; destruct (onat_eq_dec (lab (snd x)) μ) as [E|_];
      [exfalso; exact (H x (or_introl eq_refl) E) | apply IH; intros y Hy; exact (H y (or_intror Hy))].
  Qed.

  (** The operations of the fibers' blocks are performed by some body. *)
  Lemma blocks_used_w (γ : State) k (ns : list nat) :
    SInvW γ -> AllP OpUsed (concat (map (blockAt γ k) ns)).
  Proof.
    intros SI [a t] Hx; cbn.
    apply in_concat in Hx as (Bl & HBl & Hx); apply in_map_iff in HBl as (n & <- & _).
    unfold blockAt, itemsAt in Hx; destruct (fibers γ n) as [f|] eqn:Hf; [|destruct Hx].
    apply in_rev, in_itemsF in Hx as (p & g & I & O).
    destruct (proj2 (sw_gf _ SI n f Hf) k p t g I) as (a1 & O1 & Hat & _).
    rewrite O in O1; injection O1 as <-.
    exact (opat_used Σ prog _ _ _ Hat).
  Qed.

  Lemma blocks_used (γ : State) k (ns : list nat) :
    SInv γ -> AllP OpUsed (concat (map (blockAt γ k) ns)).
  Proof. intros SI; exact (blocks_used_w γ k ns (sinv_sinvw K_eq_dec Σ prog γ SI)). Qed.

  Lemma flab_block_w (γ : State) k n μ :
    SInvW γ -> flab onat_eq_dec (tokOwner γ) μ (blockAt γ k n) =
              if onat_eq_dec μ (Some n) then blockAt γ k n else [].
  Proof.
    intros SI; unfold blockAt, itemsAt; destruct (fibers γ n) as [f|] eqn:Hf;
      [|destruct (onat_eq_dec μ (Some n)); reflexivity].
    apply flab_const; intros [a t] Hx; apply in_rev, in_itemsF in Hx as (p & g & I & _).
    exact (tokOwner_spec_w γ n f k p t g SI Hf I).
  Qed.

  Lemma flab_block (γ : State) k n μ :
    SInv γ -> flab onat_eq_dec (tokOwner γ) μ (blockAt γ k n) =
              if onat_eq_dec μ (Some n) then blockAt γ k n else [].
  Proof. intros SI; exact (flab_block_w γ k n μ (sinv_sinvw K_eq_dec Σ prog γ SI)). Qed.

  Lemma tokOwner_some (γ : State) t m : tokOwner γ t = Some m -> exists f, fibers γ m = Some f.
  Proof.
    unfold tokOwner; intros E; apply find_some in E as [_ E]; cbv beta in E.
    destruct (fibers γ m) as [f|]; [exists f; reflexivity | discriminate].
  Qed.

  (** At a final state every fiber is Inactive (no items) or Active, with
      an ideal trace run to completion. *)
  Definition Final (γ : State) : Prop :=
    PInv γ /\ settled Σ prog γ /\ NoFailed Σ γ.

  (** [Final] with [PInvW] for [PInv]: no provision invariant. *)
  Definition FinalW (γ : State) : Prop := PInvW γ /\ settled Σ prog γ /\ NoFailed Σ γ.

  Lemma final_w (γ : State) : Final γ -> FinalW γ.
  Proof. intros (P & St & NF); exact (conj (pinv_pinvw γ P) (conj St NF)). Qed.

  (** [FinalW] without [NoFailed]: a fiber may also be Inactive with an
      error mark (then its accumulator is empty). The service-state
      argument below ([final_items_e], [final_blocks_e], [final_evs_e],
      [state_agree_e]) needs no more; errors/ uses it with failures
      allowed. *)
  Definition FinalE (γ : State) : Prop := PInvW γ /\ settled Σ prog γ.

  Lemma finalw_e (γ : State) : FinalW γ -> FinalE γ.
  Proof. intros (P & St & _); exact (conj P St). Qed.

  Lemma final_e (γ : State) : Final γ -> FinalE γ.
  Proof. intros Fi; exact (finalw_e γ (final_w γ Fi)). Qed.

  Lemma final_fiber_e (γ : State) n f : FinalE γ -> fibers γ n = Some f ->
    (exists z, life f = Inactive Σ z) \/ exists acc w evs, life f = Active Σ acc w /\
      Tr (fcomp f) (rho γ w) evs PDone /\ Corr γ (fcomp f) w acc evs.
  Proof.
    intros ([_ _ EP] & St) Hn.
    pose proof (St n f Hn) as Sf; unfold settled_fiber in Sf.
    destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try contradiction.
    - left; eauto.
    - right; pose proof (EP n f Hn) as E; rewrite Hl in E; destruct E as (evs & T & Co).
      exists acc, w, evs; auto.
  Qed.

  Lemma final_fiber_w (γ : State) n f : FinalW γ -> fibers γ n = Some f ->
    life f = Inactive Σ None \/ exists acc w evs, life f = Active Σ acc w /\
      Tr (fcomp f) (rho γ w) evs PDone /\ Corr γ (fcomp f) w acc evs.
  Proof.
    intros ([_ _ EP] & St & NF) Hn.
    destruct (settled_shape Σ prog γ n f St NF Hn) as [_ [[Hl _]|(acc & w & Hl & _)]].
    - left; exact Hl.
    - right; pose proof (EP n f Hn) as E; rewrite Hl in E; destruct E as (evs & T & Co).
      exists acc, w, evs; auto.
  Qed.

  Lemma final_fiber (γ : State) n f : Final γ -> fibers γ n = Some f ->
    life f = Inactive Σ None \/ exists acc w evs, life f = Active Σ acc w /\
      Tr (fcomp f) (rho γ w) evs PDone /\ Corr γ (fcomp f) w acc evs.
  Proof. intros Fi; exact (final_fiber_w γ n f (final_w γ Fi)). Qed.

  (** At a final state every item on a bound key is pending on its binding. *)
  Lemma final_items_e (γ : State) k b p t :
    FinalE γ -> binds γ k = Some b -> Item γ k p t -> p = pid b.
  Proof.
    intros Fi Hb (m & fm & g & Hm & I).
    pose proof (sinvw_wf γ (pw_s _ (proj1 Fi))) as W.
    destruct (final_fiber_e γ m fm Fi Hm) as [[? E]|(acc & w & evs & Hl & T & Co)];
      [unfold uacc in I; rewrite E in I; destruct I|].
    unfold uacc in I; rewrite Hl in I; cbn [acc_of] in I; apply in_uops in I.
    pose proof (corr_item γ _ w acc evs k p t g Co I) as Hc.
    destruct (kmem K_eq_dec k (cdeps (fcomp fm))).
    - apply lv_In in Hc.
      assert (Hc' : In (k, p) (view_of Σ (life fm))) by (rewrite Hl; exact Hc).
      destruct (wf_view K_eq_dec Σ prog γ W m fm k p Hm Hc') as (b' & Hb' & <- & _); congruence.
    - assert (Hc' : In (UProv Σ k p) (acc_of (life fm))) by (rewrite Hl; exact Hc).
      destruct (wf_uprov K_eq_dec Σ prog γ W m fm k p Hm Hc') as (b' & Hb' & <- & _); congruence.
  Qed.

  Lemma final_items (γ : State) k b p t :
    Final γ -> binds γ k = Some b -> Item γ k p t -> p = pid b.
  Proof. intros Fi; exact (final_items_e γ k b p t (final_e γ Fi)). Qed.

  (** At a final state, a bound key's pending list replays like the
      fibers' operations at that key, fiber after fiber. *)
  Lemma final_blocks_e (γ : State) k b L B s0 s :
    FinalE γ -> next γ <= B -> binds γ k = Some b -> PendList γ k (pid b) L -> Replay L s0 s ->
    exists s', Replay (concat (map (blockAt γ k) (seq 0 B))) s0 s' /\ s ≃ s'.
  Proof.
    intros Fi HB Hb [Hs HL] R.
    pose proof (pw_s _ (proj1 Fi)) as SI.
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
                pose proof (final_items_e γ k b p t Fi Hb It) as Ep; subst p.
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

  Lemma final_blocks (γ : State) k b L B s0 s :
    Final γ -> next γ <= B -> binds γ k = Some b -> PendList γ k (pid b) L -> Replay L s0 s ->
    exists s', Replay (concat (map (blockAt γ k) (seq 0 B))) s0 s' /\ s ≃ s'.
  Proof. intros Fi; exact (final_blocks_e γ k b L B s0 s (final_e γ Fi)). Qed.

  Lemma final_blocks_w (γ : State) k b L B s0 s :
    FinalW γ -> next γ <= B -> binds γ k = Some b -> PendList γ k (pid b) L -> Replay L s0 s ->
    exists s', Replay (concat (map (blockAt γ k) (seq 0 B))) s0 s' /\ s ≃ s'.
  Proof. intros Fi; exact (final_blocks_e γ k b L B s0 s (finalw_e γ Fi)). Qed.

  Lemma lv_some k (w : @View K) : In k (map fst w) -> exists p, lookup_view K_eq_dec k w = Some p.
  Proof.
    induction w as [|[k' p'] w IH]; cbn; [intros []|].
    unfold keqb; destruct (K_eq_dec k k') as [->|Hne]; [eauto|].
    intros [E|Hin]; [symmetry in E; contradiction | exact (IH Hin)].
  Qed.

  (** ** Final traces coincide *)
  Lemma final_evs_e (γ1 γ2 : State) :
    FinalE γ1 -> FinalE γ2 ->
    (forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
       fcomp f1 = fcomp f2 /\ is_active Σ (life f1) = is_active Σ (life f2)) ->
    (forall k, option_map owner (binds γ1 k) = option_map owner (binds γ2 k)) ->
    forall n f1 f2 acc1 w1 acc2 w2 evs1 evs2,
      fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
      life f1 = Active Σ acc1 w1 -> life f2 = Active Σ acc2 w2 ->
      Tr (fcomp f1) (rho γ1 w1) evs1 PDone -> Corr γ1 (fcomp f1) w1 acc1 evs1 ->
      Tr (fcomp f2) (rho γ2 w2) evs2 PDone -> Corr γ2 (fcomp f2) w2 acc2 evs2 ->
      evs1 = evs2.
  Proof.
    intros F1 F2 Hcomp Hown.
    pose proof (sinvw_wf γ1 (pw_s _ (proj1 F1))) as W1.
    pose proof (sinvw_wf γ2 (pw_s _ (proj1 F2))) as W2.
    assert (G : forall r n f1 f2 acc1 w1 acc2 w2 evs1 evs2,
      rank (fcomp f1) < r ->
      fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
      life f1 = Active Σ acc1 w1 -> life f2 = Active Σ acc2 w2 ->
      Tr (fcomp f1) (rho γ1 w1) evs1 PDone -> Corr γ1 (fcomp f1) w1 acc1 evs1 ->
      Tr (fcomp f2) (rho γ2 w2) evs2 PDone -> Corr γ2 (fcomp f2) w2 acc2 evs2 ->
      evs1 = evs2).
    2: { intros n f1 f2 acc1 w1 acc2 w2 evs1 evs2; exact (G (Datatypes.S (rank (fcomp f1))) n f1 f2 acc1 w1 acc2 w2 evs1 evs2 (Nat.lt_succ_diag_r _)). }
    induction r as [|r IH]; intros n f1 f2 acc1 w1 acc2 w2 evs1 evs2 Hr H1 H2 L1 L2 T1 C1 T2 C2; [lia|].
    destruct (Hcomp n f1 f2 H1 H2) as [Hc _].
    rewrite <- Hc in T2.
    apply (tr_done_eq (fcomp f1) (rho γ1 w1) (rho γ2 w2)); [|exact T1 | exact T2].
    intros k Hk.
    (* the views name the current bindings *)
    assert (Hv : forall γ (W : WF γ) n f acc w, fibers γ n = Some f -> life f = Active Σ acc w ->
              In k (cdeps (fcomp f)) ->
              exists b, lookup_view K_eq_dec k w = Some (pid b) /\ binds γ k = Some b).
    { intros γ W n0 f acc w Hn Hl Hk0.
      pose proof (wf_view_keys K_eq_dec Σ prog γ W n0 f Hn ltac:(rewrite Hl; reflexivity)) as Hkeys.
      rewrite Hl in Hkeys; cbn [view_of] in Hkeys; unfold fdeps in Hkeys.
      rewrite <- Hkeys in Hk0; destruct (lv_some k w Hk0) as (p & Hp).
      assert (Hp' : In (k, p) (view_of Σ (life f))) by (rewrite Hl; exact (lv_In k w p Hp)).
      destruct (wf_view K_eq_dec Σ prog γ W n0 f k p Hn Hp') as (b & Hb & <- & _).
      exists b; auto. }
    destruct (Hv γ1 W1 n f1 acc1 w1 H1 L1 Hk) as (b1 & Hw1 & Hb1).
    destruct (Hv γ2 W2 n f2 acc2 w2 H2 L2 ltac:(rewrite <- Hc; exact Hk)) as (b2 & Hw2 & Hb2).
    unfold rho; rewrite Hw1, Hw2.
    assert (Ho : owner b1 = owner b2) by (pose proof (Hown k) as E; rewrite Hb1, Hb2 in E; injection E; auto).
    (* the owner is Active in both, below in rank *)
    destruct (wf_bind K_eq_dec Σ prog γ1 W1 k b1 Hb1) as (fo1 & Hfo1 & _ & Hkp1 & Hup1).
    destruct (wf_bind K_eq_dec Σ prog γ2 W2 k b2 Hb2) as (fo2 & Hfo2 & _ & _ & Hup2).
    rewrite <- Ho in Hfo2.
    destruct (final_fiber_e γ1 _ fo1 F1 Hfo1) as [[? E]|(acc1' & w1' & evs1' & L1' & T1' & C1')];
      [rewrite E in Hup1; destruct Hup1|].
    destruct (final_fiber_e γ2 _ fo2 F2 Hfo2) as [[? E]|(acc2' & w2' & evs2' & L2' & T2' & C2')];
      [rewrite E in Hup2; destruct Hup2|].
    assert (Hrk : rank (fcomp fo1) < rank (fcomp f1)).
    { apply Hrank; left; exists k; split; [exact (kmem_In K_eq_dec k _ Hkp1) | exact Hk]. }
    pose proof (IH (owner b1) fo1 fo2 acc1' w1' acc2' w2' evs1' evs2' ltac:(lia)
                  Hfo1 Hfo2 L1' L2' T1' C1' T2' C2') as Eev.
    pose proof (wf_uprov_unique K_eq_dec Σ prog γ1 W1 _ fo1 Hfo1) as U1; rewrite L1' in U1, Hup1.
    pose proof (wf_uprov_unique K_eq_dec Σ prog γ2 W2 _ fo2 Hfo2) as U2; rewrite L2' in U2, Hup2.
    destruct (corr_find γ1 _ w1' acc1' evs1' k (pid b1) C1' U1 Hup1) as (s1 & Hi1 & Hf1).
    destruct (corr_find γ2 _ w2' acc2' evs2' k (pid b2) C2' U2 Hup2) as (s2 & Hi2 & Hf2).
    rewrite Hi1, Hi2; rewrite Eev in Hf1; congruence.
  Qed.

  Lemma final_evs (γ1 γ2 : State) :
    Final γ1 -> Final γ2 ->
    (forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
       fcomp f1 = fcomp f2 /\ is_active Σ (life f1) = is_active Σ (life f2)) ->
    (forall k, option_map owner (binds γ1 k) = option_map owner (binds γ2 k)) ->
    forall n f1 f2 acc1 w1 acc2 w2 evs1 evs2,
      fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
      life f1 = Active Σ acc1 w1 -> life f2 = Active Σ acc2 w2 ->
      Tr (fcomp f1) (rho γ1 w1) evs1 PDone -> Corr γ1 (fcomp f1) w1 acc1 evs1 ->
      Tr (fcomp f2) (rho γ2 w2) evs2 PDone -> Corr γ2 (fcomp f2) w2 acc2 evs2 ->
      evs1 = evs2.
  Proof. intros F1 F2; exact (final_evs_e γ1 γ2 (final_e γ1 F1) (final_e γ2 F2)). Qed.

  (** ** State confluence *)
  (** Two final states, failures allowed, whose control states agree (the
      conclusion of [Confluence.control_confluence]) relate the service
      states of every key bound in both. *)
  Theorem state_agree_e (γ1 γ2 : State) :
    FinalE γ1 -> FinalE γ2 ->
    (forall n, (exists f, fibers γ1 n = Some f) <-> (exists f, fibers γ2 n = Some f)) ->
    (forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
       fcomp f1 = fcomp f2 /\ is_active Σ (life f1) = is_active Σ (life f2)) ->
    (forall k, option_map owner (binds γ1 k) = option_map owner (binds γ2 k)) ->
    forall k b1 b2, binds γ1 k = Some b1 -> binds γ2 k = Some b2 -> bst b1 ≃ bst b2.
  Proof.
    intros F1 F2 Hex Hcomp Hown k b1 b2 Hb1 Hb2.
    pose proof (proj1 F1) as P1; pose proof (proj1 F2) as P2.
    pose proof (final_evs_e γ1 γ2 F1 F2 Hcomp Hown) as Hev.
    pose proof (sinvw_wf γ1 (pw_s _ P1)) as W1.
    pose proof (sinvw_wf γ2 (pw_s _ P2)) as W2.
    destruct (sw_inv _ (pw_s _ P1) k b1 Hb1) as (s01 & L1 & s1 & Hi1 & PL1 & Rp1 & E1).
    destruct (sw_inv _ (pw_s _ P2) k b2 Hb2) as (s02 & L2 & s2 & Hi2 & PL2 & Rp2 & E2).
    assert (Ho : owner b1 = owner b2) by (pose proof (Hown k) as E; rewrite Hb1, Hb2 in E; injection E; auto).
    destruct (wf_bind K_eq_dec Σ prog γ1 W1 k b1 Hb1) as (fo1 & Hfo1 & _ & _ & Hup1).
    destruct (wf_bind K_eq_dec Σ prog γ2 W2 k b2 Hb2) as (fo2 & Hfo2 & _ & _ & Hup2).
    rewrite <- Ho in Hfo2.
    destruct (final_fiber_e γ1 _ fo1 F1 Hfo1) as [[z E]|(acc1' & w1' & evs1' & L1' & T1' & C1')];
      [rewrite E in Hup1; destruct Hup1|].
    destruct (final_fiber_e γ2 _ fo2 F2 Hfo2) as [[z E]|(acc2' & w2' & evs2' & L2' & T2' & C2')];
      [rewrite E in Hup2; destruct Hup2|].
    pose proof (Hev _ fo1 fo2 acc1' w1' acc2' w2' evs1' evs2' Hfo1 Hfo2 L1' L2' T1' C1' T2' C2') as Eev.
    pose proof (wf_uprov_unique K_eq_dec Σ prog γ1 W1 _ fo1 Hfo1) as U1; rewrite L1' in U1, Hup1.
    pose proof (wf_uprov_unique K_eq_dec Σ prog γ2 W2 _ fo2 Hfo2) as U2; rewrite L2' in U2, Hup2.
    destruct (corr_find γ1 _ w1' acc1' evs1' k (pid b1) C1' U1 Hup1) as (s1' & Hi1' & Hf1).
    destruct (corr_find γ2 _ w2' acc2' evs2' k (pid b2) C2' U2 Hup2) as (s2' & Hi2' & Hf2).
    assert (s02 = s01) by (rewrite Eev in Hf1; congruence); subst s02.
    set (B := next γ1 + next γ2).
    destruct (final_blocks_e γ1 k b1 L1 B s01 s1 F1 ltac:(unfold B; lia) Hb1 PL1 Rp1) as (x1 & X1 & Ex1).
    destruct (final_blocks_e γ2 k b2 L2 B s01 s2 F2 ltac:(unfold B; lia) Hb2 PL2 Rp2) as (x2 & X2 & Ex2).
    assert (EM : map fst (concat (map (blockAt γ1 k) (seq 0 B))) = map fst (concat (map (blockAt γ2 k) (seq 0 B)))).
    { rewrite !concat_map, !map_map; f_equal; apply map_ext_in; intros n _.
      unfold blockAt; rewrite !map_rev; f_equal; unfold itemsAt.
      destruct (fibers γ1 n) as [f1|] eqn:H1; destruct (fibers γ2 n) as [f2|] eqn:H2.
      - pose proof (Hcomp n f1 f2 H1 H2) as [_ Ha].
        destruct (final_fiber_e γ1 n f1 F1 H1) as [[z1 E1']|(acc1 & w1 & evs1 & L1'' & T1 & C1)];
          destruct (final_fiber_e γ2 n f2 F2 H2) as [[z2 E2']|(acc2 & w2 & evs2 & L2'' & T2 & C2)].
        + unfold uacc; rewrite E1', E2'; reflexivity.
        + rewrite E1', L2'' in Ha; discriminate.
        + rewrite L1'', E2' in Ha; discriminate.
        + unfold uacc; rewrite L1'', L2''; cbn [acc_of].
          rewrite (corr_ops γ1 _ _ _ _ k C1), (corr_ops γ2 _ _ _ _ k C2); f_equal.
          exact (Hev n f1 f2 acc1 w1 acc2 w2 evs1 evs2 H1 H2 L1'' L2'' T1 C1 T2 C2).
      - destruct (proj1 (Hex n) (ex_intro _ f1 H1)) as [f2 H2']; congruence.
      - destruct (proj2 (Hex n) (ex_intro _ f2 H2)) as [f1 H1']; congruence.
      - reflexivity. }
    destruct (replay_tokens_on OpUsed Hwb HTI _ _ s01 x1 (blocks_used_w γ1 k _ (pw_s _ P1)) EM X1 s01 (reflexivity _))
      as (x3 & X3 & E13).
    pose proof (replay_det _ s01 x3 x2 X3 X2) as E32.
    transitivity s1; [exact E1|]; transitivity x1; [exact Ex1|]; transitivity x3; [exact E13|].
    transitivity x2; [exact E32|]; transitivity s2; symmetry; assumption.
  Qed.

  (** The same for two quiet states with [PInv]; [state_confluence] below
      is the case of two [LRun]s. *)
  Theorem state_confluence_st (γ1 γ2 : State) :
    PInv γ1 -> PInv γ2 ->
    (forall n, (exists f, fibers γ1 n = Some f) <-> (exists f, fibers γ2 n = Some f)) ->
    (forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
       fcomp f1 = fcomp f2 /\ is_active Σ (life f1) = is_active Σ (life f2)) ->
    (forall k, option_map owner (binds γ1 k) = option_map owner (binds γ2 k)) ->
    quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 ->
    forall k b1 b2, binds γ1 k = Some b1 -> binds γ2 k = Some b2 -> bst b1 ≃ bst b2.
  Proof.
    intros P1 P2 Hex Hcomp Hown Q1 Q2.
    assert (F : forall γ, PInv γ -> quiet K_eq_dec Σ prog γ -> FinalE γ).
    { intros γ P Q; pose proof (c0_t K_eq_dec Σ prog γ (s_c _ (p_s _ P))) as T.
      exact (conj (pinv_pinvw γ P) (quiet_settled_r K_eq_dec Σ prog rank γ Hrank
               (tw_wf K_eq_dec Σ prog γ T) (tw_inv2 K_eq_dec Σ prog γ T) Q)). }
    exact (state_agree_e γ1 γ2 (F γ1 P1 Q1) (F γ2 P2 Q2) Hex Hcomp Hown).
  Qed.

  (** ** Confluence without [Total]

      The agreement of two final states is proved together for activity
      and traces, by induction on the rank. A fiber is Active iff each key
      it needs is bound by an Active fiber ([active_iff_w]); two Active
      fibers with one trace bind the same keys with the same initial
      states ([transfer]). Neither needs the provision invariant, so
      neither needs [Total]. *)
  (** [Confluence.lstep_static], from [TInvW] and [NoSpawnInv] only. *)
  Lemma lstep_static_w (γ γ' : State) ℓ :
    TInvW K_eq_dec Σ prog γ -> NoSpawnInv Σ γ -> is_lifecycle ℓ -> step γ ℓ = Some γ' -> Static Σ γ γ'.
  Proof.
    intros I NS (n & Hin) H.
    destruct (fibers γ n) as [fn|] eqn:Hn.
    2: { rewrite (step_absent K_eq_dec Σ prog γ n ℓ Hn Hin) in H; discriminate. }
    destruct (lstep_effects_w K_eq_dec Σ prog rank Hrank γ γ' n ℓ fn I Hin H Hn)
      as (E1 & E2 & E3 & E5 & _).
    split.
    - intros m fm' Hm'.
      destruct (Nat.eq_dec m n) as [->|Hmn].
      + exists fn; split; [exact Hn | exact (E3 fm' Hm')].
      + destruct (fibers γ m) as [fm|] eqn:Hm.
        * destruct (E1 m fm Hmn Hm) as [E|[_ Hsp]].
          -- rewrite E in Hm'; injection Hm' as <-; exists fm; auto.
          -- exfalso; exact (NS n fn m Hn Hsp).
        * exfalso; destruct (E2 m fm' Hm Hm') as [_ HS]; exact (NoSpawn _ _ HS).
    - intros m fm Hm Hd.
      destruct (Nat.eq_dec m n) as [->|Hmn].
      + rewrite Hn in Hm; injection Hm as <-.
        destruct (fibers γ' n) as [fn'|] eqn:Hn'; [eauto|].
        rewrite (E5 eq_refl) in Hd; discriminate.
      + destruct (E1 m fm Hmn Hm) as [E|[_ Hsp]]; [eauto | exfalso; exact (NS n fn m Hn Hsp)].
  Qed.

  Lemma lrun_static_w (γ0 γ : State) :
    PInvW γ0 -> NoSpawnInv Σ γ0 -> LRun K_eq_dec Σ prog γ0 γ ->
    PInvW γ /\ NoSpawnInv Σ γ /\ Static Σ γ0 γ.
  Proof.
    intros I0 N0 R; induction R as [γ|γ ℓ γ1 γ2 Hl Hs R IH].
    - split; [exact I0|]; split; [exact N0|]; split.
      + intros m fm H; exists fm; auto.
      + intros m f0 H _; eauto.
    - destruct (lstep_static_w γ γ1 ℓ (pw_t _ I0) N0 Hl Hs) as [S1 S2].
      destruct (IH (pinvw_step γ γ1 ℓ (lifecycle_not_react ℓ Hl) I0 Hs)
                   (ns_step K_eq_dec Σ prog NoSpawn γ γ1 ℓ (lifecycle_not_react ℓ Hl) (pw_t _ I0) N0 Hs))
        as (I2 & N2 & T1 & T2).
      split; [exact I2|]; split; [exact N2|]; split.
      + intros m fm H; destruct (T1 m fm H) as (f1 & H1 & Hc1 & Hd1).
        destruct (S1 m f1 H1) as (f0 & H0 & Hc0 & Hd0).
        exists f0; split; [exact H0 | split; congruence].
      + intros m f0 H0 Hd; destruct (S2 m f0 H0 Hd) as [f1 H1].
        destruct (S1 m f1 H1) as (f0' & H0' & _ & Hd1).
        rewrite H0 in H0'; injection H0' as <-.
        apply (T2 m f1 H1); congruence.
  Qed.

  (** *** Final states *)

  (** A provision of the trace is an item of the accumulator. *)
  Lemma corr_prov (γ : State) c w acc evs k s :
    Corr γ c w acc evs -> find_prov evs k = Some s ->
    exists p, In (UProv Σ k p) acc /\ inilog γ p = Some s.
  Proof.
    intros H; induction H as [|k' p' t g a acc evs H IH Ho Hr|k' p' s' acc evs H IH Hi|m c' acc evs H IH Hc];
      cbn; intros E.
    - discriminate.
    - destruct (IH E) as (p & Hin & Hi); exists p; auto.
    - destruct (K_eq_dec k k') as [->|Hne].
      + injection E as ->; exists p'; auto.
      + destruct (IH E) as (p & Hin & Hi'); exists p; auto.
    - destruct (IH E) as (p & Hin & Hi); exists p; auto.
  Qed.

  (** At a settled state, a fiber is Active iff each key it declares is
      bound by an Active fiber. This is [Confluence.active_iff] with
      "bound by" for "declared by"; it needs no provision invariant. *)
  Lemma active_iff_w (γ : State) n f :
    WF γ -> settled Σ prog γ -> NoFailed Σ γ -> fibers γ n = Some f ->
    (is_active Σ (life f) = true <->
     forall k, In k (cdeps (fcomp f)) ->
       exists b fo, binds γ k = Some b /\ fibers γ (owner b) = Some fo /\ is_active Σ (life fo) = true).
  Proof.
    intros W St NF Hn.
    destruct (settled_shape Σ prog γ n f St NF Hn) as [Hd [[Hl Ht]|(acc & w & Hl & Ht)]].
    - split; [rewrite Hl; discriminate|].
      intros Hall; exfalso.
      assert (Hv : forall k, In k (cdeps (fcomp f)) -> exists p, visible Σ γ k = Some p).
      { intros k Hk; destruct (Hall k Hk) as (b & fo & Hb & Ho & Ha).
        exists (pid b); unfold visible; rewrite Hb, Ho, Ha; reflexivity. }
      destruct (resolve_some Σ γ _ Hv) as [w Hw].
      unfold Calculus.target in Ht; rewrite Hn, Hd in Ht; congruence.
    - split; [intros _|rewrite Hl; reflexivity].
      intros k Hk.
      pose proof (resolve_spec Σ γ _ w (target_spec Σ prog γ n f w Hn Ht)) as [Hkeys Hvis].
      assert (Hin : exists p, In (k, p) w).
      { unfold fdeps in Hkeys; rewrite <- Hkeys in Hk.
        apply in_map_iff in Hk as ([k' p] & E & Hin); cbn in E; subst k'; eauto. }
      destruct Hin as [p Hin].
      destruct (visible_spec Σ γ k p (Hvis k p Hin)) as (b & fo & Hb & _ & Ho & Ha).
      exists b, fo; auto.
  Qed.

  (** An Active fiber's view names bindings whose owners are Active. *)
  Lemma view_active (γ : State) n f acc w k :
    WF γ -> settled Σ prog γ -> NoFailed Σ γ -> fibers γ n = Some f -> life f = Active Σ acc w ->
    In k (cdeps (fcomp f)) ->
    exists b fo, lookup_view K_eq_dec k w = Some (pid b) /\ binds γ k = Some b /\
      fibers γ (owner b) = Some fo /\ is_active Σ (life fo) = true.
  Proof.
    intros W St NF Hn L Hk.
    destruct (settled_shape Σ prog γ n f St NF Hn) as [_ [[Hl _]|(acc' & w' & Hl & Ht)]];
      rewrite L in Hl; [discriminate|]; injection Hl as <- <-.
    pose proof (resolve_spec Σ γ _ w (target_spec Σ prog γ n f w Hn Ht)) as [Hkeys Hvis].
    unfold fdeps in Hkeys; rewrite <- Hkeys in Hk.
    destruct (lv_some k w Hk) as (p & Hp).
    destruct (visible_spec Σ γ k p (Hvis k p (lv_In k w p Hp))) as (b & fo & Hb & <- & Ho & Ha).
    exists b, fo; auto.
  Qed.

  (** Two Active fibers with one trace bind the same keys, with the same
      initial states. Their names and states may differ. *)
  Lemma transfer (γa γb : State) ma mb fa fb acca wa accb wb evs k ba :
    WF γa -> WF γb ->
    fibers γa ma = Some fa -> fibers γb mb = Some fb ->
    life fa = Active Σ acca wa -> life fb = Active Σ accb wb ->
    Corr γa (fcomp fa) wa acca evs -> Corr γb (fcomp fb) wb accb evs ->
    binds γa k = Some ba -> owner ba = ma ->
    exists bb, binds γb k = Some bb /\ owner bb = mb /\ inilog γa (pid ba) = inilog γb (pid bb).
  Proof.
    intros Wa Wb Ha Hb La Lb Ca Cb Hba Ho.
    destruct (wf_bind K_eq_dec Σ prog γa Wa k ba Hba) as (fo & Hfo & _ & _ & Hup).
    rewrite Ho, Ha in Hfo; injection Hfo as <-.
    rewrite La in Hup; cbn [acc_of] in Hup.
    pose proof (wf_uprov_unique K_eq_dec Σ prog γa Wa ma fa Ha) as U; rewrite La in U.
    destruct (corr_find γa _ wa acca evs k (pid ba) Ca U Hup) as (s & Hi & Hf).
    destruct (corr_prov γb _ wb accb evs k s Cb Hf) as (p & Hin & Hi').
    assert (Hin' : In (UProv Σ k p) (acc_of (life fb))) by (rewrite Lb; exact Hin).
    destruct (wf_uprov K_eq_dec Σ prog γb Wb mb fb k p Hb Hin') as (bb & Hbb & Hp & Hob).
    exists bb; split; [exact Hbb|]; split; [exact Hob|]; rewrite Hi, Hp, Hi'; reflexivity.
  Qed.

  (** *** Agreement, by induction on the rank *)
  Definition AgreeAt (γa γb : State) (fa fb : Fiber) : Prop :=
    is_active Σ (life fa) = is_active Σ (life fb) /\
    forall acca wa accb wb evsa evsb,
      life fa = Active Σ acca wa -> life fb = Active Σ accb wb ->
      Tr (fcomp fa) (rho γa wa) evsa PDone -> Corr γa (fcomp fa) wa acca evsa ->
      Tr (fcomp fb) (rho γb wb) evsb PDone -> Corr γb (fcomp fb) wb accb evsb ->
      evsa = evsb.

  Lemma agree_sym γa γb fa fb : AgreeAt γa γb fa fb -> AgreeAt γb γa fb fa.
  Proof.
    intros [E H]; split; [symmetry; exact E|].
    intros acca wa accb wb evsa evsb La Lb Ta Ca Tb Cb; symmetry; eapply H; eauto.
  Qed.

  (** A key bound by an Active fiber of rank below [r] at [γa] is bound by
      the same name at [γb], with the same initial state, once fibers below
      [r] agree. *)
  Lemma dep_move (γa γb : State) r c k ba fo :
    FinalW γa -> FinalW γb ->
    (forall n fa, fibers γa n = Some fa -> exists fb, fibers γb n = Some fb) ->
    (forall n fa fb, fibers γa n = Some fa -> fibers γb n = Some fb -> rank (fcomp fa) < r ->
       AgreeAt γa γb fa fb) ->
    In k (cdeps c) -> rank c <= r -> binds γa k = Some ba ->
    fibers γa (owner ba) = Some fo -> is_active Σ (life fo) = true ->
    exists bb fo', binds γb k = Some bb /\ owner bb = owner ba /\
      fibers γb (owner bb) = Some fo' /\ is_active Σ (life fo') = true /\
      inilog γa (pid ba) = inilog γb (pid bb).
  Proof.
    intros Fa Fb Pab IH Hk Hr Hba Hfo Ha.
    pose proof (sinvw_wf γa (pw_s _ (proj1 Fa))) as Wa.
    destruct (wf_bind K_eq_dec Σ prog γa Wa k ba Hba) as (fo0 & Hfo0 & _ & Hkp & _).
    rewrite Hfo in Hfo0; injection Hfo0 as <-.
    assert (Hrk : rank (fcomp fo) < rank c).
    { apply Hrank; left; exists k; split; [exact (kmem_In K_eq_dec k _ Hkp) | exact Hk]. }
    destruct (Pab _ fo Hfo) as [fb Hfb].
    destruct (IH _ fo fb Hfo Hfb ltac:(lia)) as [Eact Eev].
    destruct (final_fiber_w γa _ fo Fa Hfo) as [E|(acca & wa & evsa & La & Ta & Ca)];
      [rewrite E in Ha; discriminate|].
    destruct (final_fiber_w γb _ fb Fb Hfb) as [E|(accb & wb & evsb & Lb & Tb & Cb)];
      [rewrite La, E in Eact; discriminate|].
    pose proof (Eev acca wa accb wb evsa evsb La Lb Ta Ca Tb Cb) as <-.
    destruct (transfer γa γb (owner ba) (owner ba) fo fb acca wa accb wb evsa k ba
                 (pinvw_wf γa (proj1 Fa)) (pinvw_wf γb (proj1 Fb)) Hfo Hfb La Lb Ca Cb Hba eq_refl)
      as (bb & Hbb & Hob & Hi).
    exists bb, fb; split; [exact Hbb|]; split; [exact Hob|]; split; [rewrite Hob; exact Hfb|].
    split; [rewrite Lb; reflexivity | exact Hi].
  Qed.

  Lemma agree (γ1 γ2 : State) :
    FinalW γ1 -> FinalW γ2 ->
    (forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 -> fcomp f1 = fcomp f2) ->
    (forall n f1, fibers γ1 n = Some f1 -> exists f2, fibers γ2 n = Some f2) ->
    (forall n f2, fibers γ2 n = Some f2 -> exists f1, fibers γ1 n = Some f1) ->
    forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 -> AgreeAt γ1 γ2 f1 f2.
  Proof.
    intros F1 F2 Hc P12 P21.
    pose proof (sinvw_wf γ1 (pw_s _ (proj1 F1))) as W1.
    pose proof (sinvw_wf γ2 (pw_s _ (proj1 F2))) as W2.
    destruct F1 as (I1 & St1 & NF1) eqn:EF1; destruct F2 as (I2 & St2 & NF2) eqn:EF2.
    assert (G : forall r n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
                  rank (fcomp f1) < r -> AgreeAt γ1 γ2 f1 f2).
    2: { intros n f1 f2 H1 H2; exact (G _ n f1 f2 H1 H2 (Nat.lt_succ_diag_r _)). }
    induction r as [|r IH]; intros n f1 f2 H1 H2 Hr; [lia|].
    pose proof (Hc n f1 f2 H1 H2) as Ec.
    assert (IH21 : forall m fa fb, fibers γ2 m = Some fa -> fibers γ1 m = Some fb ->
                     rank (fcomp fa) < r -> AgreeAt γ2 γ1 fa fb).
    { intros m fa fb Ha Hb Hra; apply agree_sym; apply (IH m fb fa Hb Ha).
      rewrite (Hc m fb fa Hb Ha); exact Hra. }
    split.
    - destruct (is_active Σ (life f1)) eqn:A1, (is_active Σ (life f2)) eqn:A2; try reflexivity; exfalso.
      + pose proof (proj1 (active_iff_w γ1 n f1 W1 St1 NF1 H1) A1) as All.
        assert (A2' : is_active Σ (life f2) = true).
        { apply (proj2 (active_iff_w γ2 n f2 W2 St2 NF2 H2)); intros k Hk; rewrite <- Ec in Hk.
          destruct (All k Hk) as (b & fo & Hb & Ho & Ha).
          destruct (dep_move γ1 γ2 r (fcomp f1) k b fo F1 F2 P12 IH Hk ltac:(lia) Hb Ho Ha)
            as (bb & fo' & Hbb & _ & Hfo' & Ha' & _).
          exists bb, fo'; auto. }
        congruence.
      + pose proof (proj1 (active_iff_w γ2 n f2 W2 St2 NF2 H2) A2) as All.
        assert (A1' : is_active Σ (life f1) = true).
        { apply (proj2 (active_iff_w γ1 n f1 W1 St1 NF1 H1)); intros k Hk; rewrite Ec in Hk.
          destruct (All k Hk) as (b & fo & Hb & Ho & Ha).
          destruct (dep_move γ2 γ1 r (fcomp f2) k b fo F2 F1 P21 IH21 Hk ltac:(rewrite <- Ec; lia) Hb Ho Ha)
            as (bb & fo' & Hbb & _ & Hfo' & Ha' & _).
          exists bb, fo'; auto. }
        congruence.
    - intros acc1 w1 acc2 w2 evs1 evs2 L1 L2 T1 C1 T2 C2.
      rewrite <- Ec in T2.
      apply (tr_done_eq (fcomp f1) (rho γ1 w1) (rho γ2 w2)); [|exact T1 | exact T2].
      intros k Hk.
      destruct (view_active γ1 n f1 acc1 w1 k W1 St1 NF1 H1 L1 Hk) as (b1 & fo1 & Hw1 & Hb1 & Ho1 & Ha1).
      destruct (view_active γ2 n f2 acc2 w2 k W2 St2 NF2 H2 L2 ltac:(rewrite <- Ec; exact Hk))
        as (b2 & fo2 & Hw2 & Hb2 & _ & _).
      destruct (dep_move γ1 γ2 r (fcomp f1) k b1 fo1 F1 F2 P12 IH Hk ltac:(lia) Hb1 Ho1 Ha1)
        as (bb & fo' & Hbb & _ & _ & _ & Hi).
      rewrite Hb2 in Hbb; injection Hbb as <-.
      unfold rho; rewrite Hw1, Hw2; exact Hi.
  Qed.

  (** A key bound at [γa] is bound by the same name at [γb]. *)
  Lemma own_move (γa γb : State) k ba :
    FinalW γa -> FinalW γb ->
    (forall n fa, fibers γa n = Some fa -> exists fb, fibers γb n = Some fb) ->
    (forall n fa fb, fibers γa n = Some fa -> fibers γb n = Some fb -> AgreeAt γa γb fa fb) ->
    binds γa k = Some ba -> exists bb, binds γb k = Some bb /\ owner bb = owner ba.
  Proof.
    intros Fa Fb Pab A Hba.
    pose proof (sinvw_wf γa (pw_s _ (proj1 Fa))) as Wa.
    destruct (wf_bind K_eq_dec Σ prog γa Wa k ba Hba) as (fo & Hfo & _ & _ & Hup).
    destruct (Pab _ fo Hfo) as [fb Hfb].
    destruct (A _ fo fb Hfo Hfb) as [Eact Eev].
    destruct (final_fiber_w γa _ fo Fa Hfo) as [E|(acca & wa & evsa & La & Ta & Ca)];
      [rewrite E in Hup; destruct Hup|].
    destruct (final_fiber_w γb _ fb Fb Hfb) as [E|(accb & wb & evsb & Lb & Tb & Cb)];
      [rewrite La, E in Eact; discriminate|].
    pose proof (Eev acca wa accb wb evsa evsb La Lb Ta Ca Tb Cb) as <-.
    destruct (transfer γa γb (owner ba) (owner ba) fo fb acca wa accb wb evsa k ba
                 (pinvw_wf γa (proj1 Fa)) (pinvw_wf γb (proj1 Fb)) Hfo Hfb La Lb Ca Cb Hba eq_refl)
      as (bb & Hbb & Hob & _).
    exists bb; auto.
  Qed.

  (** *** Service states

      [StateConf.state_confluence_st], with [SInvW] for [SInv] and the
      agreement of [agree] for [StateConf.final_evs]. *)
  Lemma state_agree (γ1 γ2 : State) :
    FinalW γ1 -> FinalW γ2 ->
    (forall n, (exists f, fibers γ1 n = Some f) <-> (exists f, fibers γ2 n = Some f)) ->
    (forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 -> AgreeAt γ1 γ2 f1 f2) ->
    (forall k, option_map owner (binds γ1 k) = option_map owner (binds γ2 k)) ->
    forall k b1 b2, binds γ1 k = Some b1 -> binds γ2 k = Some b2 -> bst b1 ≃ bst b2.
  Proof.
    intros F1 F2 Hex A Hown k b1 b2 Hb1 Hb2.
    pose proof (pw_s _ (proj1 F1)) as SI1; pose proof (pw_s _ (proj1 F2)) as SI2.
    assert (Hev : forall n f1 f2 acc1 w1 acc2 w2 evs1 evs2,
      fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
      life f1 = Active Σ acc1 w1 -> life f2 = Active Σ acc2 w2 ->
      Tr (fcomp f1) (rho γ1 w1) evs1 PDone -> Corr γ1 (fcomp f1) w1 acc1 evs1 ->
      Tr (fcomp f2) (rho γ2 w2) evs2 PDone -> Corr γ2 (fcomp f2) w2 acc2 evs2 ->
      evs1 = evs2).
    { intros n f1 f2 acc1 w1 acc2 w2 evs1 evs2 H1 H2; exact (proj2 (A n f1 f2 H1 H2) acc1 w1 acc2 w2 evs1 evs2). }
    pose proof (sinvw_wf γ1 SI1) as W1.
    pose proof (sinvw_wf γ2 SI2) as W2.
    destruct (sw_inv _ SI1 k b1 Hb1) as (s01 & L1 & s1 & Hi1 & PL1 & Rp1 & E1).
    destruct (sw_inv _ SI2 k b2 Hb2) as (s02 & L2 & s2 & Hi2 & PL2 & Rp2 & E2).
    assert (Ho : owner b1 = owner b2) by (pose proof (Hown k) as E; rewrite Hb1, Hb2 in E; injection E; auto).
    destruct (wf_bind K_eq_dec Σ prog γ1 W1 k b1 Hb1) as (fo1 & Hfo1 & _ & _ & Hup1).
    destruct (wf_bind K_eq_dec Σ prog γ2 W2 k b2 Hb2) as (fo2 & Hfo2 & _ & _ & Hup2).
    rewrite <- Ho in Hfo2.
    destruct (final_fiber_w γ1 _ fo1 F1 Hfo1) as [E|(acc1' & w1' & evs1' & L1' & T1' & C1')];
      [rewrite E in Hup1; destruct Hup1|].
    destruct (final_fiber_w γ2 _ fo2 F2 Hfo2) as [E|(acc2' & w2' & evs2' & L2' & T2' & C2')];
      [rewrite E in Hup2; destruct Hup2|].
    pose proof (Hev _ fo1 fo2 acc1' w1' acc2' w2' evs1' evs2' Hfo1 Hfo2 L1' L2' T1' C1' T2' C2') as Eev.
    pose proof (wf_uprov_unique K_eq_dec Σ prog γ1 W1 _ fo1 Hfo1) as U1; rewrite L1' in U1, Hup1.
    pose proof (wf_uprov_unique K_eq_dec Σ prog γ2 W2 _ fo2 Hfo2) as U2; rewrite L2' in U2, Hup2.
    destruct (corr_find γ1 _ w1' acc1' evs1' k (pid b1) C1' U1 Hup1) as (s1' & Hi1' & Hf1).
    destruct (corr_find γ2 _ w2' acc2' evs2' k (pid b2) C2' U2 Hup2) as (s2' & Hi2' & Hf2).
    assert (s02 = s01) by (rewrite Eev in Hf1; congruence); subst s02.
    set (B := next γ1 + next γ2).
    destruct (final_blocks_w γ1 k b1 L1 B s01 s1 F1 ltac:(unfold B; lia) Hb1 PL1 Rp1) as (x1 & X1 & Ex1).
    destruct (final_blocks_w γ2 k b2 L2 B s01 s2 F2 ltac:(unfold B; lia) Hb2 PL2 Rp2) as (x2 & X2 & Ex2).
    assert (EM : map fst (concat (map (blockAt γ1 k) (seq 0 B))) = map fst (concat (map (blockAt γ2 k) (seq 0 B)))).
    { rewrite !concat_map, !map_map; f_equal; apply map_ext_in; intros n _.
      unfold blockAt; rewrite !map_rev; f_equal; unfold itemsAt.
      destruct (fibers γ1 n) as [f1|] eqn:H1; destruct (fibers γ2 n) as [f2|] eqn:H2.
      - pose proof (proj1 (A n f1 f2 H1 H2)) as Ha.
        destruct (final_fiber_w γ1 n f1 F1 H1) as [E1'|(acc1 & w1 & evs1 & L1'' & T1 & C1)];
          destruct (final_fiber_w γ2 n f2 F2 H2) as [E2'|(acc2 & w2 & evs2 & L2'' & T2 & C2)].
        + unfold uacc; rewrite E1', E2'; reflexivity.
        + rewrite E1', L2'' in Ha; discriminate.
        + rewrite L1'', E2' in Ha; discriminate.
        + unfold uacc; rewrite L1'', L2''; cbn [acc_of].
          rewrite (corr_ops γ1 _ _ _ _ k C1), (corr_ops γ2 _ _ _ _ k C2); f_equal.
          exact (Hev n f1 f2 acc1 w1 acc2 w2 evs1 evs2 H1 H2 L1'' L2'' T1 C1 T2 C2).
      - destruct (proj1 (Hex n) (ex_intro _ f1 H1)) as [f2 H2']; congruence.
      - destruct (proj2 (Hex n) (ex_intro _ f2 H2)) as [f1 H1']; congruence.
      - reflexivity. }
    destruct (replay_tokens_on OpUsed Hwb HTI _ _ s01 x1 (blocks_used_w γ1 k _ SI1) EM X1 s01 (reflexivity _)) as (x3 & X3 & E13).
    pose proof (replay_det _ s01 x3 x2 X3 X2) as E32.
    transitivity s1; [exact E1|]; transitivity x1; [exact Ex1|]; transitivity x3; [exact E13|].
    transitivity x2; [exact E32|]; transitivity s2; symmetry; assumption.
  Qed.

  (** *** Confluence without [Total]

      From a start state with [PInvW] and no spawn item, two lifecycle runs
      that end quiet with no fiber failed leave the same fibers, the same
      of them Active, every key bound by the same fiber, and related
      service states: the conclusions of [Confluence.control_confluence]
      and [StateConf.state_confluence], with no [Total]. *)
  Theorem confluence_no_total (γ0 γ1 γ2 : State) :
    PInvW γ0 -> NoSpawnInv Σ γ0 ->
    LRun K_eq_dec Σ prog γ0 γ1 -> LRun K_eq_dec Σ prog γ0 γ2 ->
    quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 ->
    NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    (forall n, (exists f, fibers γ1 n = Some f) <-> (exists f, fibers γ2 n = Some f)) /\
    (forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
       fcomp f1 = fcomp f2 /\ is_active Σ (life f1) = is_active Σ (life f2)) /\
    (forall k, option_map owner (binds γ1 k) = option_map owner (binds γ2 k)) /\
    (forall k b1 b2, binds γ1 k = Some b1 -> binds γ2 k = Some b2 -> bst b1 ≃ bst b2).
  Proof.
    intros I0 N0 R1 R2 Q1 Q2 NF1 NF2.
    destruct (lrun_static_w γ0 γ1 I0 N0 R1) as (I1 & _ & T1 & U1).
    destruct (lrun_static_w γ0 γ2 I0 N0 R2) as (I2 & _ & T2 & U2).
    assert (St1 : settled Σ prog γ1).
    { pose proof (pw_t _ I1) as T; exact (quiet_settled_r K_eq_dec Σ prog rank γ1 Hrank
               (tw_wf K_eq_dec Σ prog γ1 T) (tw_inv2 K_eq_dec Σ prog γ1 T) Q1). }
    assert (St2 : settled Σ prog γ2).
    { pose proof (pw_t _ I2) as T; exact (quiet_settled_r K_eq_dec Σ prog rank γ2 Hrank
               (tw_wf K_eq_dec Σ prog γ2 T) (tw_inv2 K_eq_dec Σ prog γ2 T) Q2). }
    assert (F1 : FinalW γ1) by (split; [exact I1 | split; [exact St1 | exact NF1]]).
    assert (F2 : FinalW γ2) by (split; [exact I2 | split; [exact St2 | exact NF2]]).
    assert (Hc : forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 -> fcomp f1 = fcomp f2).
    { intros n f1 f2 H1 H2.
      destruct (T1 n f1 H1) as (f0 & H0 & Hc1 & _); destruct (T2 n f2 H2) as (f0' & H0' & Hc2 & _).
      rewrite H0 in H0'; injection H0' as <-; congruence. }
    assert (P12 : forall n f1, fibers γ1 n = Some f1 -> exists f2, fibers γ2 n = Some f2).
    { intros n f1 H1; destruct (T1 n f1 H1) as (f0 & H0 & _ & Hd); apply (U2 n f0 H0).
      rewrite <- Hd; exact (proj1 (settled_shape Σ prog γ1 n f1 St1 NF1 H1)). }
    assert (P21 : forall n f2, fibers γ2 n = Some f2 -> exists f1, fibers γ1 n = Some f1).
    { intros n f2 H2; destruct (T2 n f2 H2) as (f0 & H0 & _ & Hd); apply (U1 n f0 H0).
      rewrite <- Hd; exact (proj1 (settled_shape Σ prog γ2 n f2 St2 NF2 H2)). }
    pose proof (agree γ1 γ2 F1 F2 Hc P12 P21) as A.
    assert (A21 : forall n f2 f1, fibers γ2 n = Some f2 -> fibers γ1 n = Some f1 -> AgreeAt γ2 γ1 f2 f1).
    { intros n f2 f1 H2 H1; exact (agree_sym _ _ _ _ (A n f1 f2 H1 H2)). }
    assert (Hex : forall n, (exists f, fibers γ1 n = Some f) <-> (exists f, fibers γ2 n = Some f)).
    { intros n; split; intros [f Hf]; [exact (P12 n f Hf) | exact (P21 n f Hf)]. }
    assert (Hown : forall k, option_map owner (binds γ1 k) = option_map owner (binds γ2 k)).
    { intros k; destruct (binds γ1 k) as [b1|] eqn:Hb1, (binds γ2 k) as [b2|] eqn:Hb2; cbn.
      - destruct (own_move γ1 γ2 k b1 F1 F2 P12 A Hb1) as (bb & Hbb & Ho).
        rewrite Hb2 in Hbb; injection Hbb as <-; rewrite Ho; reflexivity.
      - destruct (own_move γ1 γ2 k b1 F1 F2 P12 A Hb1) as (bb & Hbb & _); congruence.
      - destruct (own_move γ2 γ1 k b2 F2 F1 P21 A21 Hb2) as (bb & Hbb & _); congruence.
      - reflexivity. }
    split; [exact Hex|]; split; [|split; [exact Hown|]].
    - intros n f1 f2 H1 H2; split; [exact (Hc n f1 f2 H1 H2) | exact (proj1 (A n f1 f2 H1 H2))].
    - exact (state_agree γ1 γ2 F1 F2 Hex A Hown).
  Qed.

  (** Service-state confluence, now with no [Total] and from [PInvW]. *)
  Theorem state_confluence (γ0 γ1 γ2 : State) :
    PInvW γ0 -> NoSpawnInv Σ γ0 -> LRun K_eq_dec Σ prog γ0 γ1 -> LRun K_eq_dec Σ prog γ0 γ2 ->
    quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 ->
    NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    forall k b1 b2, binds γ1 k = Some b1 -> binds γ2 k = Some b2 -> bst b1 ≃ bst b2.
  Proof.
    intros P0 NS0 R1 R2 Q1 Q2 NF1 NF2.
    exact (proj2 (proj2 (proj2 (confluence_no_total γ0 γ1 γ2 P0 NS0 R1 R2 Q1 Q2 NF1 NF2)))).
  Qed.
End StateConf.
