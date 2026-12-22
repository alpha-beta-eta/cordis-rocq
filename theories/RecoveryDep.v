(** * Recovery without independence from a dependent towards its provider (research topic 8)

    [Recovery.recovery_exact] asks revert-independence ([Hind]) of every
    pair of operations two fibers may perform at one key ([CoPair]). The
    invariant uses it at two places only ([Recovery.ShiftOK],
    [Recovery.CommOK]): a pending inverse of the fiber [n] is moved past a
    foreign operation on the same binding, or past a foreign undo there.

    One kind of pair never meets there: [n] declares the key (its inverse
    undoes an operation on a provision it resolved) and the other fiber
    provides it. The provider operates on its provision only while
    Loading, before anyone resolves it ([LoadFree]); it undoes only once
    nobody resolves it (the guard [held]). So [CoPairD], [CoPair] without
    those pairs, is enough ([recovery_from_init_dep],
    [summary_recovery_dep]; from any start where [n] holds nothing
    pending, key by key, [recovery_key_dep] and [recovery_exact_dep]).

    In service terms: a dependent's operations on a provider's provision
    need not be revert-independent of the provider's own operations on it.
    For the registry, a plugin may register under a name its provider also
    registers at startup. The other direction (the provider's pending
    inverse past a dependent's operation) is still asked: the shadow store
    keeps the dependent's operations while it skips the provider's, so the
    provider's inverse must slide past them (docs/research/reversibility.md
    topic 2 expected both; only this one falls to nesting). Reactions
    (children of [n] spawned by [O-React]) are covered by the same
    argument, since they are fibers like any other.

    [RecoveryAfterLoc.recovery_dep_after] is the counterpart from the
    confluence tier: no commutation of inverses, the shift asked at
    [After] states, all of it only of [CoPairD] pairs. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence SpawnConf Dynamic Compose Summary ProvCheck.
Import ListNotations.

Section RecoveryDep.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation view_of := (view_of Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation is_installed := (is_installed Σ).
  Local Notation is_active := (is_active Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation target := (target Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).

  (** ** The narrower set of pairs *)
  Definition CoPairD (k : K) (a b : Op Σ) : Prop :=
    exists c c', OpAt Σ k a (cbody c) /\ OpAt Σ k b (cbody c') /\
                 (forall k', In k' (cprovs c) -> ~ In k' (cprovs c')) /\
                 ~ (In k (cdeps c) /\ In k (cprovs c')).

  Lemma copaird_copair k a b : CoPairD k a b -> CoPair Σ prog k a b.
  Proof. intros (c & c' & H1 & H2 & H3 & _); exists c, c'; auto. Qed.

  (** ** Nobody resolves the provisions of a Loading fiber *)
  Definition LoadFree (γ : State) : Prop :=
    forall x f P acc w k p m fm,
      fibers γ x = Some f -> life f = Loading Σ P acc w -> In (UProv Σ k p) acc ->
      m <> x -> fibers γ m = Some fm -> ~ In (k, p) (view_of (life fm)).

  Lemma loadfree_init : LoadFree (@init K Σ C).
  Proof. intros x f P acc w k p m fm H; discriminate. Qed.

  Lemma load_step_uprov (γ : State) x f P acc w f' P' acc' w' :
    fibers (load_step K_eq_dec Σ prog γ x f P acc w) x = Some f' ->
    life f' = Loading Σ P' acc' w' ->
    forall k p, In (UProv Σ k p) acc' -> In (UProv Σ k p) acc \/ p = next γ.
  Proof.
    intros H Hl k p Hin.
    destruct P as [| |k0 a κ|k0 s P0|c P0]; cbn [load_step] in H;
      repeat (match type of H with context [match ?x with _ => _ end] => destruct x end);
      apply (fibers_at Σ) in H; subst f'; cbn in Hl; try discriminate;
      injection Hl as <- <- <-; (destruct Hin as [E|Hin]; [|left; exact Hin]);
      try discriminate; injection E as -> ->; right; reflexivity.
  Qed.

  (** Where the view of a fiber at the next state comes from. *)
  Lemma view_origin (γ γ' : State) ℓ m fm' k p :
    WF γ -> step γ ℓ = Some γ' -> fibers γ' m = Some fm' -> In (k, p) (view_of (life fm')) ->
    (exists fm, fibers γ m = Some fm /\ In (k, p) (view_of (life fm))) \/
    target γ m = Some (view_of (life fm')).
  Proof.
    intros W H Hm' Hin.
    pose proof (view_installed Σ (life fm') k p Hin) as Hi'.
    destruct (fibers γ m) as [fm|] eqn:Hm.
    2: { destruct (new_fiber K_eq_dec Σ prog γ γ' ℓ m fm' W H Hm Hm') as [_ E].
         rewrite E in Hin; destruct Hin. }
    destruct (fiber_step K_eq_dec Σ prog γ γ' ℓ m fm fm' W H Hm Hm') as (_ & _ & He & Hv).
    destruct (is_installed (life fm)) eqn:Hi.
    { left; exists fm; split; [reflexivity|]; rewrite <- (Hv eq_refl Hi'); exact Hin. }
    destruct (life fm) as [z| | |] eqn:Hl; try discriminate.
    unfold Edge, tag in He; cbn in He.
    destruct (life fm') as [z'|P0 acc0 w0|acc0 w0|acc0 w0 z'] eqn:Hl'; cbn in Hi', He; try lia.
    destruct (loading_origin K_eq_dec Σ prog γ γ' ℓ m fm' P0 acc0 w0 W H Hm' Hl')
      as (fm0 & Hm0 & _ & [E|[(_ & _ & _ & Ht)|(P1 & acc1 & w1 & Hl1 & _)]]);
      rewrite Hm in Hm0; injection Hm0 as <-.
    - rewrite Hl, Hl' in E; discriminate.
    - right; exact Ht.
    - rewrite Hl in Hl1; discriminate.
  Qed.

  Theorem loadfree_step (γ γ' : State) ℓ :
    WF γ -> LoadFree γ -> step γ ℓ = Some γ' -> LoadFree γ'.
  Proof.
    intros W LF H x f' P' acc' w' k p m fm' Hx' Hl' Hu Hmx Hm' Hin.
    (* [m] cannot resolve a provision of a fiber that was Loading at [γ],
       nor one created by this step. *)
    assert (Gen : forall fx P acc w, fibers γ x = Some fx -> life fx = Loading Σ P acc w ->
              In (UProv Σ k p) acc \/ p = next γ -> False).
    { intros fx P acc w Hx Hl Hor.
      destruct (view_origin γ γ' ℓ m fm' k p W H Hm' Hin) as [(fm & Hm & Hin0)|Ht].
      - destruct Hor as [Hu0| ->].
        + exact (LF x fx P acc w k p m fm Hx Hl Hu0 Hmx Hm Hin0).
        + destruct (wf_view K_eq_dec Σ prog γ W m fm k (next γ) Hm Hin0) as (b & Hb & Hp & _).
          pose proof (wf_pids K_eq_dec Σ prog γ W k b Hb); lia.
      - destruct (fibers γ m) as [fm|] eqn:Hm; [|unfold target in Ht; rewrite Hm in Ht; discriminate].
        destruct (resolve_spec Σ γ _ _ (target_spec Σ prog γ m fm _ Hm Ht)) as [_ Hvis].
        destruct (visible_spec Σ γ k p (Hvis k p Hin)) as (b & fo & Hb & Hp & Ho & Ha).
        destruct Hor as [Hu0| ->].
        + destruct (wf_uprov K_eq_dec Σ prog γ W x fx k p Hx ltac:(rewrite Hl; exact Hu0))
            as (b' & Hb' & _ & Hob'); rewrite Hb in Hb'; injection Hb' as <-.
          rewrite Hob', Hx in Ho; injection Ho as <-; rewrite Hl in Ha; discriminate.
        + pose proof (wf_pids K_eq_dec Σ prog γ W k b Hb); lia. }
    destruct (loading_origin K_eq_dec Σ prog γ γ' ℓ x f' P' acc' w' W H Hx' Hl')
      as (fx & Hx & _ & [E|[(_ & -> & _ & _)|(P & acc & w & Hl & ->)]]).
    - rewrite Hl' in E; exact (Gen fx P' acc' w' Hx (eq_sym E) (or_introl Hu)).
    - destruct Hu.
    - exact (Gen fx P acc w Hx Hl (load_step_uprov γ x fx P acc w f' P' acc' w' Hx' Hl' k p Hu)).
  Qed.

  (** ** The two places the invariant needs independence *)
  Variable HindD : forall k a b ta tb, CoPairD k a b -> ta <> tb -> RevertIndep (Σ := Σ) a ta b tb.
  Variable n : nat.

  Lemma in_dec_K (k : K) (l : list K) : {In k l} + {~ In k l}.
  Proof. exact (in_dec K_eq_dec k l). Qed.

  (** An installed fiber declaring [k] resolves the binding at [k]. *)
  Lemma resolves_bound (γ : State) m fm k b :
    WF γ -> fibers γ m = Some fm -> is_installed (life fm) = true ->
    In k (cdeps (fcomp fm)) -> binds γ k = Some b -> In (k, pid b) (view_of (life fm)).
  Proof.
    intros W Hm Hi Hk Hb.
    pose proof (wf_view_keys K_eq_dec Σ prog γ W m fm Hm Hi) as Hkeys.
    unfold fdeps in Hkeys; rewrite <- Hkeys in Hk.
    apply in_map_iff in Hk as ([k' p'] & E & Hin); cbn in E; subst k'.
    destruct (wf_view K_eq_dec Σ prog γ W m fm k p' Hm Hin) as (b' & Hb' & Hp' & _).
    rewrite Hb in Hb'; injection Hb' as <-; subst p'; exact Hin.
  Qed.

  (** The owner of a binding at [k] is the one present fiber providing [k]. *)
  Lemma owner_unique (γ : State) x f k b :
    WF γ -> fibers γ x = Some f -> In k (cprovs (fcomp f)) -> binds γ k = Some b ->
    owner b = x /\ In (UProv Σ k (pid b)) (acc_of (life f)).
  Proof.
    intros W Hx Hk Hb.
    destruct (wf_bind K_eq_dec Σ prog γ W k b Hb) as (fo & Ho & _ & Hko & Hu).
    destruct (Nat.eq_dec (owner b) x) as [E|Hne].
    - rewrite E, Hx in Ho; injection Ho as <-; split; [exact E | exact Hu].
    - exfalso.
      pose proof (wf_disjoint K_eq_dec Σ prog γ W (owner b) x fo f Hne Ho Hx) as Hdj.
      unfold fprovs in Hdj, Hko.
      rewrite (overlaps_true K_eq_dec k _ _ (kmem_In K_eq_dec k _ Hko) Hk) in Hdj; discriminate.
  Qed.

  Lemma acc_installed (l : @Life K Σ C) u : In u (acc_of l) -> is_installed l = true.
  Proof. destruct l; cbn; auto; intros []. Qed.

  Lemma not_both_copaird (γ : State) x f fn k ai a :
    WF γ -> x <> n -> fibers γ n = Some fn -> fibers γ x = Some f ->
    OpAt Σ k ai (cbody (fcomp fn)) -> OpAt Σ k a (cbody (fcomp f)) ->
    ~ (In k (cdeps (fcomp fn)) /\ In k (cprovs (fcomp f))) -> CoPairD k ai a.
  Proof.
    intros W Hxn Hn Hx Hai Ha Hnot.
    exists (fcomp fn), (fcomp f); split; [exact Hai|]; split; [exact Ha|]; split; [|exact Hnot].
    pose proof (wf_disjoint K_eq_dec Σ prog γ W n x fn f (fun E' => Hxn (eq_sym E')) Hn Hx) as D.
    unfold fprovs in D; exact (disjoint_overlaps K_eq_dec _ _ D).
  Qed.

  Theorem shift_ok_dep (γ : State) :
    WF γ -> Prov Σ prog γ -> LoadFree γ -> ShiftOK K_eq_dec Σ prog n γ.
  Proof.
    intros W PV LF x f k a κ acc w b fn t ai Hx Hl Hxn Hob Hn (g & Hit) Hai Ht.
    pose proof (loading_op Σ prog γ x f k a κ acc w PV Hx Hl) as Ha.
    destruct (in_dec_K k (cdeps (fcomp fn))) as [Hd|Hd];
      [destruct (in_dec_K k (cprovs (fcomp f))) as [Hp|Hp]|].
    - exfalso.
      pose proof (op_binding_spec K_eq_dec Σ prog γ x f k w b Hob) as Hb.
      destruct (owner_unique γ x f k b W Hx Hp Hb) as [_ Hu]; rewrite Hl in Hu.
      pose proof (acc_installed _ _ Hit) as Hi.
      exact (LF x f _ acc w k (pid b) n fn Hx Hl Hu (fun E => Hxn (eq_sym E)) Hn
               (resolves_bound γ n fn k b W Hn Hi Hd Hb)).
    - apply (HindD k); [|lia]. apply (not_both_copaird γ x f fn k ai a W Hxn Hn Hx Hai Ha); tauto.
    - apply (HindD k); [|lia]. apply (not_both_copaird γ x f fn k ai a W Hxn Hn Hx Hai Ha); tauto.
  Qed.

  Theorem comm_ok_dep (γ : State) : WF γ -> CommOK Σ prog n γ.
  Proof.
    intros W x f k p t h acc w z fn ti ai bop Hx Hl Hxn Hh (bb & Hb & Hpb) Hn (g & Hit) Hai Hbop Hne.
    destruct (in_dec_K k (cdeps (fcomp fn))) as [Hd|Hd];
      [destruct (in_dec_K k (cprovs (fcomp f))) as [Hp|Hp]|].
    - exfalso.
      destruct (owner_unique γ x f k bb W Hx Hp Hb) as [_ Hu]; rewrite Hl, Hpb in Hu.
      pose proof (acc_installed _ _ Hit) as Hi.
      pose proof (resolves_bound γ n fn k bb W Hn Hi Hd Hb) as Hin; rewrite Hpb in Hin.
      assert (Hr : relied Σ γ x p = true).
      { unfold relied; apply existsb_exists; exists n; split; [exact (in_names K_eq_dec Σ prog γ n fn W Hn)|].
        apply andb_true_iff; split; [apply negb_true_iff, Nat.eqb_neq; exact (fun E => Hxn (eq_sym E))|].
        unfold resolves; rewrite Hn, Hi; cbn.
        apply existsb_exists; exists (k, p); split; [exact Hin | apply Nat.eqb_refl]. }
      assert (Hh' : held Σ γ x (UOp Σ k p t h :: acc) = true).
      { unfold held; apply existsb_exists; exists (UProv Σ k p); split; [exact Hu | exact Hr]. }
      congruence.
    - apply (HindD k); [|exact Hne]. apply (not_both_copaird γ x f fn k ai bop W Hxn Hn Hx Hai Hbop); tauto.
    - apply (HindD k); [|exact Hne]. apply (not_both_copaird γ x f fn k ai bop W Hxn Hn Hx Hai Hbop); tauto.
  Qed.

  (** ** Recovery under [CoPairD] *)
  (** Well behaved, asked only of operations some component body may
      perform (as in [Recovery.v]). *)
  Hypothesis Hwb : forall a t, OpUsed Σ prog a -> WellBehaved (Σ := Σ) a t.

  Theorem recovery_dep (γ : State) ls σ γ' σ' :
    WF γ -> Prov Σ prog γ -> LoadFree γ -> R K_eq_dec Σ n γ σ ->
    shadow_run K_eq_dec Σ prog n γ ls σ = Some (γ', σ') ->
    WF γ' /\ Prov Σ prog γ' /\ LoadFree γ' /\ R K_eq_dec Σ n γ' σ'.
  Proof.
    revert γ σ; induction ls as [|ℓ ls IH]; cbn; intros γ σ W PV LF HR H.
    - injection H as <- <-; auto.
    - destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      apply (IH γ1 _ (preservation K_eq_dec Σ prog γ γ1 ℓ W Hs)
                (prov_step K_eq_dec Σ prog γ γ1 ℓ W PV Hs) (loadfree_step γ γ1 ℓ W LF Hs)
                (R_step_ok K_eq_dec Σ prog Hwb n γ γ1 ℓ σ W PV
                   (shift_ok_dep γ W PV LF) (comm_ok_dep γ W) HR Hs) H).
  Qed.

  (** From any state where [n] holds nothing pending and no provision is
      resolved while its provider is Loading ([LoadFree]; every reachable
      state, [loadfree_init], [loadfree_step]), key by key: the two stores
      bind the same keys, and they agree up to ≃ wherever [n] holds nothing
      pending ([recovery_key_dep]); everywhere once [n] holds nothing
      pending at all ([recovery_exact_dep], the counterpart of
      [Recovery.recovery_exact]). *)
  Theorem recovery_key_dep (γ0 : State) ls γ σ :
    WF γ0 -> Prov Σ prog γ0 -> LoadFree γ0 -> no_pending K_eq_dec Σ n γ0 ->
    shadow_run K_eq_dec Σ prog n γ0 ls (store Σ γ0) = Some (γ, σ) ->
    forall k, match binds γ k, σ k with
              | Some b, Some s => pend_list K_eq_dec Σ k (pid b) (pacc Σ γ n) = [] -> bst Σ b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros W PV LF H0 Hrun.
    destruct (recovery_dep γ0 ls _ γ σ W PV LF (R_store K_eq_dec Σ n γ0 H0) Hrun) as (_ & _ & _ & HR).
    exact (R_key K_eq_dec Σ n γ σ HR).
  Qed.

  Theorem recovery_exact_dep (γ0 : State) ls γ σ :
    WF γ0 -> Prov Σ prog γ0 -> LoadFree γ0 -> no_pending K_eq_dec Σ n γ0 ->
    shadow_run K_eq_dec Σ prog n γ0 ls (store Σ γ0) = Some (γ, σ) -> no_pending K_eq_dec Σ n γ ->
    forall k, match binds γ k, σ k with
              | Some b, Some s => bst Σ b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros W PV LF H0 Hrun H1 k.
    pose proof (recovery_key_dep γ0 ls γ σ W PV LF H0 Hrun k) as Hk.
    destruct (binds γ k) as [b|], (σ k); try exact Hk.
    exact (Hk (H1 k (pid b))).
  Qed.

  Corollary recovery_from_init_dep ls (γ : State) σ :
    shadow_run K_eq_dec Σ prog n (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
    match fibers γ n with Some f => is_installed (life f) = false | None => True end ->
    forall k, match binds γ k, σ k with
              | Some b, Some s => bst Σ b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros Hrun Hn k.
    assert (R0 : R K_eq_dec Σ n (@init K Σ C) (fun _ => None))
      by (intros k'; cbn; exact I).
    destruct (recovery_dep _ ls _ γ σ (wf_init K_eq_dec Σ prog) (prov_init Σ prog) loadfree_init R0 Hrun)
      as (_ & _ & _ & HR).
    specialize (HR k); unfold Rk, pend in HR.
    destruct (binds γ k) as [b|]; [|exact HR].
    rewrite (no_pending_inactive K_eq_dec Σ n γ Hn) in HR; exact HR.
  Qed.
End RecoveryDep.

(** ** The summary theorem's recovery tier, under the narrower cover *)
Section SummaryDep.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Definition CoversD (G : Op Σ -> Op Σ -> Prop) : Prop :=
    forall k a b, CoPairD Σ prog k a b -> G a b.

  Theorem summary_recovery_dep G n ls (γ : @State K Σ C) σ :
    RevertibleU Σ prog G -> CoversD G ->
    shadow_run K_eq_dec Σ prog n (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
    match fibers Σ γ n with Some f => is_installed Σ (life Σ f) = false | None => True end ->
    forall k, match binds Σ γ k, σ k with
              | Some b, Some s => bst Σ b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros [Hwb Hri] HG.
    exact (recovery_from_init_dep K_eq_dec Σ prog
             (fun k a b ta tb Cab Ht => Hri a b ta tb (HG k a b Cab) Ht) n Hwb ls γ σ).
  Qed.

  (** [CoversD] is weaker than [Covers]. *)
  Lemma covers_coversd G : Covers Σ prog G -> CoversD G.
  Proof. intros H k a b Hab; exact (H k a b (copaird_copair Σ prog k a b Hab)). Qed.
End SummaryDep.
