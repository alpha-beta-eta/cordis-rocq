(** * The summary theorem

    The shape announced in the principles: if the service meets its
    specification and the component table meets its obligations, the
    system has the lifecycle properties. The specification comes in two
    tiers, since recovery and confluence ask different things of the
    service; the obligations likewise come in two parts.

    - Service, revertible tier ([RevertibleU G]): every operation some
      component body may perform ([OpUsed]) is well behaved, and
      operations related by [G] are revert-independent under distinct
      tokens. [Revertible G] asks the first of every operation and implies
      it ([revertible_u]).
    - Service, confluent tier ([ConfHypsU Σ prog G], from [Compose.v]):
      well-behavedness, uniform inverses and token irrelevance asked only
      of the operations the bodies use; the service-wide [ConfHyps Σ G]
      implies it ([confhyps_u]).
    - [G] covers the pairs the programs allow ([Covers G]).
    - Component obligations ([Obligations]): a bounded rank increases
      along [Above]. Programs need not be bounded: termination holds
      without it (TermWF.v). Only termination needs all of it. That a
      quiet state is settled needs only [Above] to have no cycle
      ([summary_settled_a]; a well-founded [Above] or a rank with no
      bound implies it); confluence needs only a rank ([RankInc]).
      Totality ([TotalProv]: every path to [Done] provides every key the
      component may provide) is not asked: under the confluent tier the
      agreement of two final states is proved without it (StateConf.v,
      [confluence_no_total]; SpawnConf.v, [corr_pair_w]). Only the
      control layer alone, with no service hypothesis, needs it
      ([ConfNoTotal.control_confluence_needs_total]).

    Then, for every state reachable from the initial state:
    1. it is well formed (no hypothesis);
    2. lifecycle steps from it terminate (obligations), and where none
       applies the state is settled ([Above] acyclic, which a
       well-founded [Above] or a rank implies);
    3. a fiber that is not installed has left the store as the shadow
       execution without its operations would; key by key, so does an
       installed fiber at every key where it holds no pending inverse
       (revertible tier);
    4. two orchestrated executions with the same inputs that end quiet
       with no failed fiber agree up to renaming, and agree with static
       assembly (confluent tier and a rank); in particular,
       when every component inserted was disposed again, such a state
       holds no fiber and no binding ([summary_clean]). That last part
       needs only [Above] acyclic, failures allowed ([summary_clean0_a],
       section 6).

    Every part is a corollary of a theorem proved elsewhere; this file
    only bundles the hypotheses and checks that they fit together. *)

From Stdlib Require Import List PeanoNat Lia Wf_nat.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination TermWF Confluence SpawnConf Dynamic Compose.
Import ListNotations.

Section Summary.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).

  Definition Reachable (γ : State) : Prop :=
    exists ls, run_labels K_eq_dec Σ prog (@init K Σ C) ls = Some γ.

  (** ** The specification and the obligations *)
  Definition Revertible (G : Op Σ -> Op Σ -> Prop) : Prop :=
    (forall a t, WellBehaved (Σ := Σ) a t) /\
    (forall a b ta tb, G a b -> ta <> tb -> RevertIndep (Σ := Σ) a ta b tb).

  (** The same, with well-behavedness asked only of operations some
      component body may perform: what the recovery proof uses. *)
  Definition RevertibleU (G : Op Σ -> Op Σ -> Prop) : Prop :=
    (forall a t, OpUsed Σ prog a -> WellBehaved (Σ := Σ) a t) /\
    (forall a b ta tb, G a b -> ta <> tb -> RevertIndep (Σ := Σ) a ta b tb).

  Lemma revertible_u G : Revertible G -> RevertibleU G.
  Proof. intros [Hwb Hri]; split; [intros a t _; exact (Hwb a t) | exact Hri]. Qed.

  Definition Covers (G : Op Σ -> Op Σ -> Prop) : Prop :=
    forall k a b, CoPair Σ prog k a b -> G a b.

  (** A rank increasing along [Above], with a bound. No bound on the
      programs: termination does not need one (TermWF.v). *)
  Definition Obligations (rank : C -> nat) (Rb : nat) : Prop :=
    (forall c c', Above Σ prog c c' -> rank c < rank c') /\
    (forall c, rank c <= Rb).

  (** A rank increasing along [Above], with no bound: the first part of
      [Obligations]. *)
  Definition RankInc (rank : C -> nat) : Prop :=
    forall c c', Above Σ prog c c' -> rank c < rank c'.

  Lemma obligations_rank rank Rb : Obligations rank Rb -> RankInc rank.
  Proof. intros (Hr & _); exact Hr. Qed.

  (** A rank with a bound makes [Above] well-founded. *)
  Lemma obligations_wf rank Rb :
    Obligations rank Rb -> well_founded (fun c' c => Above Σ prog c c').
  Proof.
    intros (Hrank & Hbnd).
    apply (well_founded_lt_compat C (fun c => Rb - rank c)).
    intros c' c HA; pose proof (Hrank c c' HA); pose proof (Hbnd c'); lia.
  Qed.

  (** No longer a premise of the confluence results below; kept for the
      statements that still mention it. *)
  Definition TotalProv : Prop :=
    forall c k, In k (cprovs c) -> AllDoneProv Σ k (cbody c).

  (** ** 1. Safety: no hypothesis *)
  Theorem summary_wf (γ : State) : Reachable γ -> WF K_eq_dec Σ prog γ.
  Proof. intros [ls H]; exact (wf_reachable K_eq_dec Σ prog γ ls H). Qed.

  (** ** 2. Liveness: the obligations *)

  (** A quiet reachable state is settled: [Above] need only have no
      cycle ([Acyclic], the paper's assumption that ≺ is acyclic);
      neither bounded bodies nor a rank are needed. *)
  Theorem summary_settled_a (γ : State) :
    Acyclic Σ prog -> Reachable γ -> quiet K_eq_dec Σ prog γ -> settled Σ prog γ.
  Proof.
    intros Hac [ls H] Q.
    pose proof (tinvw_reachable K_eq_dec Σ prog ls γ H) as T.
    exact (quiet_settled_a K_eq_dec Σ prog γ Hac (tw_wf _ _ _ _ T) (tw_inv2 _ _ _ _ T) Q).
  Qed.

  (** Its two corollaries: [Above] well-founded, or a rank with no bound
      (these two premises do not imply each other; each implies
      [Acyclic]). *)
  Theorem summary_settled (γ : State) :
    well_founded (fun c' c => Above Σ prog c c') -> Reachable γ ->
    quiet K_eq_dec Σ prog γ -> settled Σ prog γ.
  Proof. intros Hwf; exact (summary_settled_a γ (acyclic_wf Σ prog Hwf)). Qed.

  Theorem summary_settled_r rank (γ : State) :
    RankInc rank -> Reachable γ -> quiet K_eq_dec Σ prog γ -> settled Σ prog γ.
  Proof. intros Hrank; exact (summary_settled_a γ (acyclic_rank Σ prog rank Hrank)). Qed.

  Theorem summary_live rank Rb (γ : State) :
    Obligations rank Rb -> Reachable γ ->
    NoInfiniteRun K_eq_dec Σ prog γ /\
    (quiet K_eq_dec Σ prog γ -> settled Σ prog γ).
  Proof.
    intros HO R; split.
    - destruct HO as (Hrank & Hbnd); destruct R as [ls H].
      exact (no_infinite_run_reachable_wf K_eq_dec Σ prog rank Rb Hrank Hbnd ls γ H).
    - exact (summary_settled γ (obligations_wf rank Rb HO) R).
  Qed.

  (** ** 3. Recovery: the revertible tier *)
  Theorem summary_recovery G n ls (γ : State) σ :
    RevertibleU G -> Covers G ->
    shadow_run K_eq_dec Σ prog n (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
    match fibers Σ γ n with Some f => is_installed Σ (life Σ f) = false | None => True end ->
    forall k, match binds Σ γ k, σ k with
              | Some b, Some s => bst Σ b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros [Hwb Hri] HG.
    exact (recovery_from_init K_eq_dec Σ prog Hwb
             (fun k a b ta tb Cab Ht => Hri a b ta tb (HG k a b Cab) Ht) n ls γ σ).
  Qed.

  (** The same key by key, with nothing asked of the end state: at every
      key where [n] holds no pending inverse, even while [n] is still
      installed, the store is what the other fibers alone produce. The
      theorem above is the case where [n] holds nothing at all. *)
  Theorem summary_recovery_key G n ls (γ : State) σ :
    RevertibleU G -> Covers G ->
    shadow_run K_eq_dec Σ prog n (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
    forall k, match binds Σ γ k, σ k with
              | Some b, Some s => pend_list K_eq_dec Σ k (pid Σ b) (pacc Σ γ n) = [] -> bst Σ b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros [Hwb Hri] HG.
    exact (recovery_from_init_key K_eq_dec Σ prog Hwb
             (fun k a b ta tb Cab Ht => Hri a b ta tb (HG k a b Cab) Ht) n ls γ σ).
  Qed.

  (** ** 4. Confluence: the confluent tier and a rank

      No bounded bodies and no bound on the rank: two runs that both end
      quiet need no termination argument. *)
  Theorem summary_confluence G rank ins (γ1 γ2 : State) rs1 rs2 :
    ConfHypsU Σ prog G -> Covers G -> RankInc rank ->
    DRun K_eq_dec Σ prog (@init K Σ C) [] ins γ1 rs1 ->
    DRun K_eq_dec Σ prog (@init K Σ C) [] ins γ2 rs2 ->
    quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    AgreeL Σ (slab rs1 ins) (slab rs2 ins) γ1 γ2.
  Proof.
    intros H HG Hrank.
    exact (dynamic_confluence K_eq_dec Σ prog rank Hrank
             (cu_wb H) (cu_ui H) (cu_ti H)
             (fun k a b ta tb g Cab Ht Hy x Hx =>
                cu_ri H a b ta tb g (HG k a b Cab) Ht Hy x
                  (after_mono _ _ (fun b' => HG k a b') a ta x Hx))
             (fun k a b ta tb Cab Ht => cu_com H a b ta tb (HG k a b Cab) Ht)
             ins γ1 γ2 rs1 rs2).
  Qed.

  Theorem summary_static G rank ins (γ γs : State) rs rss :
    ConfHypsU Σ prog G -> Covers G -> RankInc rank ->
    DRun K_eq_dec Σ prog (@init K Σ C) [] ins γ rs ->
    DRun K_eq_dec Σ prog (@init K Σ C) [] (map IIns (scomps ins)) γs rss ->
    quiet K_eq_dec Σ prog γ -> quiet K_eq_dec Σ prog γs -> NoFailed Σ γ -> NoFailed Σ γs ->
    AgreeL Σ (slab rs ins)
             (slab rss (map IIns (scomps ins))) γ γs.
  Proof.
    intros H HG Hrank.
    exact (static_assembly K_eq_dec Σ prog rank Hrank
             (cu_wb H) (cu_ui H) (cu_ti H)
             (fun k a b ta tb g Cab Ht Hy x Hx =>
                cu_ri H a b ta tb g (HG k a b Cab) Ht Hy x
                  (after_mono _ _ (fun b' => HG k a b') a ta x Hx))
             (fun k a b ta tb Cab Ht => cu_com H a b ta tb (HG k a b Cab) Ht)
             ins γ γs rs rss).
  Qed.
  Lemma drun_wf_init (γ0 γ : State) rs ins rs' :
    WF K_eq_dec Σ prog γ0 -> DRun K_eq_dec Σ prog γ0 rs ins γ rs' -> WF K_eq_dec Σ prog γ.
  Proof.
    intros W D; induction D; [exact W| |];
      match goal with Hs : step _ _ = Some _ |- _ => exact (IHD (preservation _ _ _ _ _ _ W Hs)) end.
  Qed.

  (** Uninstalling cleanly: when every component inserted was disposed
      again, a quiet end state without failures holds no fiber and no
      binding, as if nothing had ever been installed. The instance of
      [summary_static] with no survivors. *)
  Corollary summary_clean G rank ins (γ : State) rs :
    ConfHypsU Σ prog G -> Covers G -> RankInc rank ->
    DRun K_eq_dec Σ prog (@init K Σ C) [] ins γ rs -> scomps ins = [] ->
    quiet K_eq_dec Σ prog γ -> NoFailed Σ γ ->
    (forall n, fibers Σ γ n = None) /\ (forall k, binds Σ γ k = None).
  Proof.
    intros H HG HO D E Hq Hnf.
    assert (D0 : DRun K_eq_dec Σ prog (@init K Σ C) [] (map IIns (scomps ins)) (@init K Σ C) [])
      by (rewrite E; apply dr_nil).
    assert (Hq0 : quiet K_eq_dec Σ prog (@init K Σ C)).
    { intros n ℓ Hl; cbn in Hl;
        repeat (destruct Hl as [<-|Hl]; [reflexivity|]); destruct Hl. }
    assert (Hnf0 : NoFailed Σ (@init K Σ C)) by (intros n f e Hf; discriminate).
    destruct (summary_static G rank ins γ (@init K Σ C) rs [] H HG HO D D0 Hq Hq0 Hnf Hnf0)
      as (Hc1 & _ & _ & _ & Hm & _).
    assert (Hn : forall n, fibers Σ γ n = None).
    { intros n; destruct (fibers Σ γ n) as [f|] eqn:Hf; [|reflexivity].
      destruct (Hc1 n f Hf) as (x & Hx).
      destruct (Hm x n f Hx Hf) as (n2 & f2 & _ & Hf2 & _); discriminate. }
    split; [exact Hn|].
    intros k; destruct (binds Σ γ k) as [b|] eqn:Hb; [|reflexivity].
    destruct (wf_bind _ _ _ _ (drun_wf_init _ _ _ _ _ (wf_init K_eq_dec Σ prog) D) k b Hb) as (fo & Hfo & _).
    rewrite Hn in Hfo; discriminate.
  Qed.
  (** ** 6. Nothing left after every insertion was disposed

      [summary_clean] borrowed the hypotheses of [summary_static]. What
      the argument needs is less: well-formedness, the provision and
      [Inv2] invariants, spawn ownership, and that a parent is named
      below its child, all kept by every step with no hypothesis; the
      root ledger, kept with those; and that the end state be settled
      ([summary_clean_settled]). A quiet end is settled when [Above] is
      acyclic ([summary_clean0_a]); [summary_clean0] (well-founded) and
      [summary_clean0_r] (a rank) are its corollaries. *)
  Definition ParLt (γ : State) : Prop :=
    forall m fm q, fibers Σ γ m = Some fm -> parent Σ fm = Some q -> q < m.

  Lemma parlt_step (γ γ' : State) ℓ :
    WF K_eq_dec Σ prog γ -> ParLt γ -> step γ ℓ = Some γ' -> ParLt γ'.
  Proof.
    intros W P H m fm q Hm Hq.
    pose proof (preservation K_eq_dec Σ prog γ γ' ℓ W H) as W'.
    destruct (wf_parent _ _ _ _ W' m fm q Hm Hq) as (fq & Hfq & Iq & _).
    assert (Old : forall x f', fibers Σ γ' x = Some f' -> x <> next Σ γ ->
              exists f, fibers Σ γ x = Some f /\ parent Σ f' = parent Σ f).
    { intros x f' Hx Hne.
      destruct (fibers Σ γ x) as [f|] eqn:Hf.
      - destruct (fiber_step K_eq_dec Σ prog γ γ' ℓ x f f' W H Hf Hx) as (_ & Ep & _).
        exists f; split; [reflexivity | exact Ep].
      - destruct (new_fiber K_eq_dec Σ prog γ γ' ℓ x f' W H Hf Hx) as [E _]; contradiction. }
    assert (Hqn : q <> next Σ γ).
    { intros ->.
      destruct (fibers Σ γ (next Σ γ)) as [g|] eqn:Hg.
      { pose proof (wf_names _ _ _ _ W _ g Hg); lia. }
      destruct (new_fiber K_eq_dec Σ prog γ γ' ℓ (next Σ γ) fq W H Hg Hfq) as [_ Hl].
      rewrite Hl in Iq; discriminate. }
    destruct (Old q fq Hfq Hqn) as (gq & Hgq & _).
    pose proof (wf_names _ _ _ _ W q gq Hgq) as Hlt.
    destruct (Nat.eq_dec m (next Σ γ)) as [->|Hmn]; [exact Hlt|].
    destruct (Old m fm Hm Hmn) as (f & Hf & Ep).
    rewrite Ep in Hq; exact (P m f q Hf Hq).
  Qed.

  Record Inv0 (γ : State) : Prop := {
    i0_wf : WF K_eq_dec Σ prog γ;
    i0_prov : Prov Σ prog γ;
    i0_inv2 : Inv2 Σ prog γ;
    i0_so : SpawnOwn Σ γ;
    i0_par : ParLt γ }.

  Lemma inv0_init : Inv0 (@init K Σ C).
  Proof.
    pose proof (tinvw_init K_eq_dec Σ prog) as T.
    split; [exact (tw_wf _ _ _ _ T) | exact (tw_prov _ _ _ _ T) | exact (tw_inv2 _ _ _ _ T)
           | exact (tw_so _ _ _ _ T) | intros m fm q Hm; discriminate].
  Qed.

  Lemma inv0_step (γ γ' : State) ℓ : Inv0 γ -> step γ ℓ = Some γ' -> Inv0 γ'.
  Proof.
    intros [W PV I2 SO P] H; split.
    - exact (preservation K_eq_dec Σ prog γ γ' ℓ W H).
    - exact (prov_step K_eq_dec Σ prog γ γ' ℓ W PV H).
    - exact (inv2_step K_eq_dec Σ prog γ γ' ℓ W PV I2 H).
    - exact (so_step K_eq_dec Σ prog γ γ' ℓ W SO H).
    - exact (parlt_step γ γ' ℓ W P H).
  Qed.

  Lemma drun_inv0 (γ γ' : State) rs ins rs' done :
    DRun K_eq_dec Σ prog γ rs ins γ' rs' -> Ledger Σ γ rs done -> Inv0 γ ->
    Ledger Σ γ' rs' (done ++ ins) /\ Inv0 γ'.
  Proof.
    intros R; revert done; induction R as [γ rs|γ rs ins ℓ γ1 γ2 rs2 Hl Hs R IH|γ rs x ins ℓ γ1 γ2 rs2 Ho Hs R IH];
      intros done L I.
    - rewrite app_nil_r; auto.
    - apply IH; [exact (ledger_life_w K_eq_dec Σ prog γ γ1 rs done ℓ L (i0_wf _ I) (i0_so _ I) Hl Hs)
                | exact (inv0_step γ γ1 ℓ I Hs)].
    - replace (done ++ x :: ins) with ((done ++ [x]) ++ ins) by (rewrite <- app_assoc; reflexivity).
      apply IH; [exact (ledger_orch_w K_eq_dec Σ prog γ γ1 rs done x ℓ L (i0_wf _ I) Ho Hs)
                | exact (inv0_step γ γ1 ℓ I Hs)].
  Qed.

  Lemma keepi_nil {A} (f : nat -> bool) (l : list A) k :
    keepi f l k = [] -> forall j, j < length l -> f (k + j) = false.
  Proof.
    revert k; induction l as [|a l IH]; intros k E j Hj; [cbn in Hj; lia|].
    cbn in E; destruct (f k) eqn:Hf; [discriminate|].
    destruct j as [|j]; [rewrite Nat.add_0_r; exact Hf|].
    replace (k + S j) with (S k + j) by lia; apply (IH (S k) E); cbn in Hj; lia.
  Qed.

  Lemma scomps_nil (ins : list (@Input C)) i : scomps ins = [] -> i < length (icomps ins) -> In (IDis i) ins.
  Proof.
    intros E Hi; pose proof (keepi_nil _ _ 0 E i Hi) as F; cbn in F.
    unfold live_ix in F; apply Bool.negb_false_iff, existsb_exists in F as ([c|j|j|j] & Hx & Hd);
      cbn in Hd; try discriminate.
    apply Nat.eqb_eq in Hd as ->; exact Hx.
  Qed.

  Theorem summary_clean_settled ins (γ : State) rs :
    DRun K_eq_dec Σ prog (@init K Σ C) [] ins γ rs -> scomps ins = [] ->
    settled Σ prog γ ->
    (forall n, fibers Σ γ n = None) /\ (forall k, binds Σ γ k = None).
  Proof.
    intros D E S.
    destruct (drun_inv0 _ _ _ _ _ [] D (ledger_init Σ) inv0_init) as [L I]; cbn in L.
    assert (Hn : forall n, fibers Σ γ n = None).
    { intros n; induction n as [n IH] using (well_founded_induction lt_wf).
      destruct (fibers Σ γ n) as [f|] eqn:Hf; [|reflexivity].
      destruct (parent Σ f) as [q|] eqn:Hp.
      - destruct (wf_parent _ _ _ _ (i0_wf _ I) n f q Hf Hp) as (fq & Hfq & _).
        rewrite (IH q (i0_par _ I n f q Hf Hp)) in Hfq; discriminate.
      - pose proof (lg_root _ _ _ _ L n f Hf Hp) as Hin.
        pose proof (nth_pos rs n Hin) as Hpos.
        assert (Hlt : pos rs n < length (icomps ins)).
        { rewrite <- (lg_len _ _ _ _ L); apply nth_error_Some; congruence. }
        pose proof (scomps_nil ins _ E Hlt) as Hdis.
        destruct (lg_at _ _ _ _ L _ n Hpos) as [[N _]|(f0 & Hf0 & _ & _ & Df0)]; [congruence|].
        rewrite Hf in Hf0; injection Hf0 as <-.
        pose proof (proj2 Df0 Hdis) as Hd.
        pose proof (S n f Hf) as Sf; unfold settled_fiber in Sf.
        destruct (life Σ f) as [[e|]|P acc w|acc w|acc w z] eqn:Hl; try contradiction.
        + congruence.
        + destruct Sf as [Sf _]; congruence.
        + unfold target in Sf; rewrite Hf, Hd in Sf; discriminate. }
    split; [exact Hn|].
    intros k; destruct (binds Σ γ k) as [b|] eqn:Hb; [|reflexivity].
    destruct (wf_bind _ _ _ _ (i0_wf _ I) k b Hb) as (fo & Hfo & _).
    rewrite Hn in Hfo; discriminate.
  Qed.

  Lemma drun_inv0_init ins (γ : State) rs :
    DRun K_eq_dec Σ prog (@init K Σ C) [] ins γ rs -> Inv0 γ.
  Proof. intros D; exact (proj2 (drun_inv0 _ _ _ _ _ [] D (ledger_init Σ) inv0_init)). Qed.

  (** Only [Above] acyclic: no bounded bodies, no rank. *)
  Theorem summary_clean0_a ins (γ : State) rs :
    Acyclic Σ prog ->
    DRun K_eq_dec Σ prog (@init K Σ C) [] ins γ rs -> scomps ins = [] ->
    quiet K_eq_dec Σ prog γ ->
    (forall n, fibers Σ γ n = None) /\ (forall k, binds Σ γ k = None).
  Proof.
    intros Hac D E Hq; pose proof (drun_inv0_init ins γ rs D) as I.
    exact (summary_clean_settled ins γ rs D E
             (quiet_settled_a K_eq_dec Σ prog γ Hac (i0_wf _ I) (i0_inv2 _ I) Hq)).
  Qed.

  (** [Above] well-founded: a corollary. *)
  Theorem summary_clean0 ins (γ : State) rs :
    well_founded (fun c' c => Above Σ prog c c') ->
    DRun K_eq_dec Σ prog (@init K Σ C) [] ins γ rs -> scomps ins = [] ->
    quiet K_eq_dec Σ prog γ ->
    (forall n, fibers Σ γ n = None) /\ (forall k, binds Σ γ k = None).
  Proof.
    intros Hwf; exact (summary_clean0_a ins γ rs (acyclic_wf Σ prog Hwf)).
  Qed.

  (** A rank with no bound: a corollary. *)
  Theorem summary_clean0_r rank ins (γ : State) rs :
    RankInc rank ->
    DRun K_eq_dec Σ prog (@init K Σ C) [] ins γ rs -> scomps ins = [] ->
    quiet K_eq_dec Σ prog γ ->
    (forall n, fibers Σ γ n = None) /\ (forall k, binds Σ γ k = None).
  Proof.
    intros Hrank; exact (summary_clean0_a ins γ rs (acyclic_rank Σ prog rank Hrank)).
  Qed.

End Summary.
