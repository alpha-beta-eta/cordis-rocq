(** * Recovery by fiber (Rec-loc)

    [Recovery.recovery_from_init] fixes a fiber [n] and asks two things
    of the service: every operation is well behaved, and every pair of
    operations two fibers may perform at one key ([CoPair]) is
    revert-independent under distinct tokens. Both are global, though
    the theorem speaks of one fiber.

    Here both are asked only where [n] can reach. Let [cn] be [n]'s
    component and [kn] a decidable set of keys holding every key at which
    [cn] may operate. Then it is enough that
    - every operation any component may perform at a key of [kn] is well
      behaved ([HwbL]);
    - an operation of [cn] at a key is revert-independent of the
      operations at that key of every component whose provided keys are
      disjoint from [cn]'s ([HindL]), except when [cn] declares the key
      and the other component provides it. Those pairs never meet, as in
      [RecoveryDep.v]: [n] would resolve a provision of a Loading fiber
      ([LoadFree], carried along the execution) or of a held one.

    Outside [kn] the store and the shadow store are equal, not merely
    equivalent: [n] never operates there, so nothing withdrawn from it
    can make them differ, and no operation there needs to respect ≃.
    The invariant [RL] adds this equality to [Recovery.R].

    The component of [n] enters as an invariant of the execution ([CI]);
    [recovery_loc_seen] derives it when [n] was present with [cn] at some
    point of the execution, whether or not it is still present at the end
    (it may have been removed after unloading); [recovery_loc_present] is
    the case where it is present at the end. [recovery_key_loc] and
    [recovery_exact_loc] start from any state where [n] holds nothing
    pending, and read the conclusion key by key. [summary_recovery_loc]
    restates the summary theorem's recovery tier under the narrowed
    hypotheses.

    [HindL] enters the invariant at two places only, stated at the current
    binding state and at the keys of [kn] ([ShiftAtL], [CommAtL], as
    [Recovery.ShiftAt] and [Recovery.CommAt]); [RL_step_at] takes them as
    premises, and [RecoveryAfterLoc.v] supplies them from the confluence
    tier's invariant instead of [HindL]. [RL_step_at] is the one-fiber
    case of [RecoveryGroup.RNL_step_at]: [RL] is [RecoveryGroup.RNL] for
    the group [{n}] ([RL_RNL], [RNL_RL]). *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Summary.
From Cordis Require ReactSurv Dynamic RecoveryDep RecoveryGroup.
Import ListNotations.

Section RecoveryLoc.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Life := (@Life K Σ C).
  Local Notation S := (St Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation bst := (bst Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation Prov := (Prov Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation OpAt := (OpAt Σ).
  Local Notation LoadFree := (RecoveryDep.LoadFree Σ).
  Local Notation pacc := (pacc Σ).
  Local Notation pend_list := (pend_list K_eq_dec Σ).
  Local Notation apply_all := (apply_all Σ).
  Local Notation store := (store Σ).
  Local Notation Rk := (Rk Σ).

  Variable n : nat.
  Variable cn : C.
  Variable kn : K -> bool.

  Local Notation pend := (pend K_eq_dec Σ n).
  Local Notation shadow_apply := (shadow_apply K_eq_dec Σ n).

  (** [kn] holds every key at which [cn] may operate. *)
  Hypothesis Hkn : forall k a, OpAt k a (cbody cn) -> kn k = true.
  Hypothesis HwbL : forall k a t c, kn k = true -> OpAt k a (cbody c) -> WellBehaved (Σ := Σ) a t.
  Hypothesis HindL : forall k a b ta tb c',
    OpAt k a (cbody cn) -> OpAt k b (cbody c') ->
    (forall k', In k' (cprovs cn) -> ~ In k' (cprovs c')) ->
    ~ (In k (cdeps cn) /\ In k (cprovs c')) -> ta <> tb ->
    RevertIndep (Σ := Σ) a ta b tb.

  (** The fiber [n], when present, is of component [cn]. *)
  Definition CI (γ : State) : Prop := forall fn, fibers γ n = Some fn -> fcomp fn = cn.

  (** ** [n]'s pending inverses respect ≃ *)

  Lemma pend_respects_loc (γ : State) k p g :
    Prov γ -> CI γ -> In g (pend_list k p (pacc γ n)) -> respects (Σ := Σ) g.
  Proof.
    intros PV HC Hin.
    destruct (pend_good K_eq_dec Σ prog n γ k p g PV Hin)
      as (fn & t & a & Hn & _ & _ & Ha & s & s' & o & Hr).
    rewrite (HC fn Hn) in Ha.
    exact (wb_inv a t (HwbL k a t cn (Hkn k a Ha) Ha) s s' g o Hr).
  Qed.

  (** ** Where independence is used, from [HindL] *)
  Lemma disjoint_n (γ : State) x fn f :
    WF γ -> CI γ -> x <> n -> fibers γ n = Some fn -> fibers γ x = Some f ->
    forall k', In k' (cprovs cn) -> ~ In k' (cprovs (fcomp f)).
  Proof.
    intros W HC Hxn Hn Hx.
    pose proof (wf_disjoint K_eq_dec Σ prog γ W n x fn f (fun E => Hxn (eq_sym E)) Hn Hx) as D.
    unfold fprovs in D; rewrite (HC fn Hn) in D.
    exact (disjoint_overlaps K_eq_dec _ _ D).
  Qed.

  Lemma shift_ok_loc (γ : State) :
    WF γ -> Prov γ -> CI γ -> LoadFree γ -> ShiftOK K_eq_dec Σ prog n γ.
  Proof.
    intros W PV HC LF x f k a κ acc w b fn t ai Hx Hl Hxn Hob Hn (g & Hit) Hai Ht.
    pose proof (loading_op Σ prog γ x f k a κ acc w PV Hx Hl) as Ha.
    pose proof (disjoint_n γ x fn f W HC Hxn Hn Hx) as D.
    destruct (RecoveryDep.in_dec_K K_eq_dec k (cdeps (fcomp fn))) as [Hd|Hd];
      [destruct (RecoveryDep.in_dec_K K_eq_dec k (cprovs (fcomp f))) as [Hp|Hp]|].
    - (* [n] declares [k] and [x] provides it: [n] would resolve a
         provision of the Loading [x], which [LoadFree] rules out. *)
      exfalso.
      pose proof (op_binding_spec K_eq_dec Σ prog γ x f k w b Hob) as Hb.
      destruct (RecoveryDep.owner_unique K_eq_dec Σ prog γ x f k b W Hx Hp Hb) as [_ Hu].
      rewrite Hl in Hu.
      pose proof (RecoveryDep.acc_installed Σ _ _ Hit) as Hi.
      exact (LF x f _ acc w k (pid b) n fn Hx Hl Hu (fun E => Hxn (eq_sym E)) Hn
               (RecoveryDep.resolves_bound K_eq_dec Σ prog γ n fn k b W Hn Hi Hd Hb)).
    - rewrite (HC fn Hn) in Hai, Hd.
      apply (HindL k ai a t (next γ) (fcomp f) Hai Ha D); [tauto | lia].
    - rewrite (HC fn Hn) in Hai, Hd.
      apply (HindL k ai a t (next γ) (fcomp f) Hai Ha D); [tauto | lia].
  Qed.

  Lemma comm_ok_loc (γ : State) : WF γ -> CI γ -> CommOK Σ prog n γ.
  Proof.
    intros W HC x f k p t h acc w z fn ti ai bop Hx Hl Hxn Hh (bb & Hbb & Hpb) Hn (g & Hit) Hai Hb Hne.
    pose proof (disjoint_n γ x fn f W HC Hxn Hn Hx) as D.
    destruct (RecoveryDep.in_dec_K K_eq_dec k (cdeps (fcomp fn))) as [Hd|Hd];
      [destruct (RecoveryDep.in_dec_K K_eq_dec k (cprovs (fcomp f))) as [Hp|Hp]|].
    - (* [n] declares [k] and [x] provides it: [n] relies on [x]'s
         provision, so [x] is held and cannot undo. *)
      exfalso.
      destruct (RecoveryDep.owner_unique K_eq_dec Σ prog γ x f k bb W Hx Hp Hbb) as [_ Hu].
      rewrite Hl, Hpb in Hu.
      pose proof (RecoveryDep.acc_installed Σ _ _ Hit) as Hi.
      pose proof (RecoveryDep.resolves_bound K_eq_dec Σ prog γ n fn k bb W Hn Hi Hd Hbb) as Hin.
      rewrite Hpb in Hin.
      assert (Hr : relied Σ γ x p = true).
      { unfold relied; apply existsb_exists; exists n; split; [exact (in_names K_eq_dec Σ prog γ n fn W Hn)|].
        apply andb_true_iff; split; [apply negb_true_iff, Nat.eqb_neq; exact (fun E => Hxn (eq_sym E))|].
        unfold resolves; rewrite Hn, Hi; cbn.
        apply existsb_exists; exists (k, p); split; [exact Hin | apply Nat.eqb_refl]. }
      assert (Hh' : held Σ γ x (UOp Σ k p t h :: acc) = true).
      { unfold held; apply existsb_exists; exists (UProv Σ k p); split; [exact Hu | exact Hr]. }
      congruence.
    - rewrite (HC fn Hn) in Hai, Hd.
      exact (HindL k ai bop ti t (fcomp f) Hai Hb D ltac:(tauto) Hne).
    - rewrite (HC fn Hn) in Hai, Hd.
      exact (HindL k ai bop ti t (fcomp f) Hai Hb D ltac:(tauto) Hne).
  Qed.

  Lemma pend_shift_loc (γ : State) x f k a κ acc w b :
    WF γ -> Prov γ -> CI γ -> LoadFree γ -> fibers γ x = Some f -> life f = Loading Σ (POp k a κ) acc w ->
    x <> n -> op_binding K_eq_dec Σ prog γ x f k w = Some b ->
    forall g, In g (pend_list k (pid b) (pacc γ n)) ->
      respects (Σ := Σ) g /\
      forall y, shifted (Σ := Σ) g (run a (next γ) y) (run a (next γ) (g y)).
  Proof.
    intros W PV HC LF Hx Hl Hxn Hob g Hin.
    split; [exact (pend_respects_loc γ k (pid b) g PV HC Hin)|].
    destruct (pend_good K_eq_dec Σ prog n γ k (pid b) g PV Hin) as (fn & t & ai & Hn & Hit & Ht & Hai & Hy).
    pose proof (shift_ok_loc γ W PV HC LF x f k a κ acc w b fn t ai Hx Hl Hxn Hob Hn
                  (ex_intro _ g Hit) Hai Ht) as HRI.
    exact (proj1 (HRI g Hy)).
  Qed.

  Lemma pend_commute_loc (γ : State) x f k p t h acc w z :
    WF γ -> Prov γ -> CI γ -> fibers γ x = Some f ->
    life f = Unloading Σ (UOp Σ k p t h :: acc) w z -> x <> n ->
    held Σ γ x (UOp Σ k p t h :: acc) = false -> (exists b, binds γ k = Some b /\ pid b = p) ->
    forall g, In g (pend_list k p (pacc γ n)) ->
      respects (Σ := Σ) g /\ forall y, g (h y) ≃ h (g y).
  Proof.
    intros W PV HC Hx Hl Hxn Hh Hbd g Hin.
    split; [exact (pend_respects_loc γ k p g PV HC Hin)|].
    destruct (pend_good K_eq_dec Σ prog n γ k p g PV Hin) as (fn & ti & ai & Hn & Hit & Hti & Hai & Hy).
    assert (Hix : In (UOp Σ k p t h) (acc_of (life f))) by (rewrite Hl; left; reflexivity).
    destruct (proj2 (pv_fib _ _ _ PV x f Hx) k p t h Hix)
      as (_ & _ & b & s & s' & o & Hb & Hrun).
    assert (Hne : ti <> t).
    { intros ->; exact (pv_tok _ _ _ PV n x fn f k p g k p h t
                          (fun E => Hxn (eq_sym E)) Hn Hx Hit Hix). }
    pose proof (comm_ok_loc γ W HC x f k p t h acc w z fn ti ai b Hx Hl Hxn Hh Hbd Hn
                  (ex_intro _ g Hit) Hai Hb Hne) as HRI.
    intros y; exact (proj2 (HRI g Hy) h y (ex_intro _ s (ex_intro _ s' (ex_intro _ o Hrun)))).
  Qed.

  (** ** The invariant *)
  Definition RL (γ : State) (σ : Store Σ) : Prop :=
    forall k, Rk (binds γ k) (σ k) (pend γ k) /\ (kn k = false -> σ k = store γ k).

  Lemma RL_R γ σ : RL γ σ -> R K_eq_dec Σ n γ σ.
  Proof. intros H k; exact (proj1 (H k)). Qed.

  (** ** What the invariant needs, at the current state

      As [Recovery.ShiftAt] and [Recovery.CommAt], at the keys of [kn]
      only: [n]'s pending inverses, applied together, move past a foreign
      operation and commute with a foreign undo at the current binding
      state. [HindL] gives both ([shift_atL_loc], [comm_atL_loc]);
      [RecoveryAfterLoc.v] gets them from a state invariant instead. *)
  Definition ShiftAtL (γ : State) : Prop :=
    forall x f k a κ acc w b,
      fibers γ x = Some f -> life f = Loading Σ (POp k a κ) acc w -> x <> n ->
      op_binding K_eq_dec Σ prog γ x f k w = Some b -> kn k = true ->
      shifted (Σ := Σ) (apply_all (pend_list k (pid b) (pacc γ n))) (run a (next γ) (bst b))
        (run a (next γ) (apply_all (pend_list k (pid b) (pacc γ n)) (bst b))).

  Definition CommAtL (γ : State) : Prop :=
    forall x f k t h acc w z b,
      fibers γ x = Some f -> life f = Unloading Σ (UOp Σ k (pid b) t h :: acc) w z -> x <> n ->
      held Σ γ x (UOp Σ k (pid b) t h :: acc) = false -> binds γ k = Some b -> kn k = true ->
      apply_all (pend_list k (pid b) (pacc γ n)) (h (bst b))
        ≃ h (apply_all (pend_list k (pid b) (pacc γ n)) (bst b)).

  Lemma shift_atL_loc (γ : State) : WF γ -> Prov γ -> CI γ -> LoadFree γ -> ShiftAtL γ.
  Proof.
    intros W PV HC LF x f k a κ acc w b Hx Hl Hxn Hob _.
    exact (shifted_all Σ a (next γ) (pend_list k (pid b) (pacc γ n))
             (pend_shift_loc γ x f k a κ acc w b W PV HC LF Hx Hl Hxn Hob) (bst b)).
  Qed.

  Lemma comm_atL_loc (γ : State) : WF γ -> Prov γ -> CI γ -> CommAtL γ.
  Proof.
    intros W PV HC x f k t h acc w z b Hx Hl Hxn Hh Hb _.
    exact (commute_all Σ (pend_list k (pid b) (pacc γ n)) h
             (pend_commute_loc γ x f k (pid b) t h acc w z W PV HC Hx Hl Hxn Hh
                (ex_intro _ b (conj Hb eq_refl))) (bst b)).
  Qed.

  (** ** Every step preserves the invariant

      The case of [RecoveryGroup.RNL_step_at] where the group is [n]
      alone: [RL] is [RecoveryGroup.RNL] for that group ([RL_RNL],
      [RNL_RL]), [CI] gives [RecoveryGroup.GOp], and [ShiftAtL], [CommAtL]
      give their group counterparts. *)
  Local Notation inn := (fun m => Nat.eqb m n).
  Local Notation blk γ k p := (RecoveryGroup.blk K_eq_dec Σ inn γ k p).

  Lemma tagged_n (γ : State) k p G :
    RecoveryGroup.Tagged Σ (blk γ k p) G -> map snd G = pend_list k p (pacc γ n).
  Proof.
    intros HT.
    assert (E : forall e, In e G -> fst e = n).
    { intros [m g] Hin.
      destruct (RecoveryGroup.tagged_good K_eq_dec Σ inn γ k p G m g HT Hin) as [Hm _].
      apply Nat.eqb_eq; exact Hm. }
    transitivity (blk γ k p n); [|unfold RecoveryGroup.blk; rewrite Nat.eqb_refl; reflexivity].
    rewrite <- (HT n); unfold RecoveryGroup.tag; clear HT.
    induction G as [|[m g] G IH]; [reflexivity|].
    assert (Em : m = n) by exact (E _ (or_introl eq_refl)); subst m.
    cbn [filter fst]; rewrite Nat.eqb_refl; cbn [map snd].
    rewrite IH; [reflexivity|]; intros e He; exact (E e (or_intror He)).
  Qed.

  Lemma tag_single m (l : list (S -> S)) :
    RecoveryGroup.tag Σ m (map (fun g => (n, g)) l) = if Nat.eqb m n then l else [].
  Proof.
    unfold RecoveryGroup.tag; induction l as [|g l IH]; cbn [map filter fst];
      [destruct (Nat.eqb m n); reflexivity|].
    rewrite (Nat.eqb_sym n m); destruct (Nat.eqb m n); cbn [map snd]; rewrite IH; reflexivity.
  Qed.

  Lemma RL_RNL (γ : State) σ : RL γ σ -> RecoveryGroup.RNL K_eq_dec Σ inn kn γ σ.
  Proof.
    intros HR; split; [|intros k Hk; exact (proj2 (HR k) Hk)].
    intros k; destruct (HR k) as [H _]; unfold Rk, Recovery.pend in H.
    destruct (binds γ k) as [b|], (σ k) as [s|]; try exact H.
    exists (map (fun g => (n, g)) (pend_list k (pid b) (pacc γ n))); split.
    - intros m; rewrite tag_single; unfold RecoveryGroup.blk.
      destruct (Nat.eqb_spec m n) as [->|_]; reflexivity.
    - assert (Em : forall l : list (S -> S), map snd (map (fun g => (n, g)) l) = l)
        by (induction l as [|g l IH]; cbn; [reflexivity | rewrite IH; reflexivity]).
      rewrite Em; exact H.
  Qed.

  Lemma RNL_RL (γ : State) σ : RecoveryGroup.RNL K_eq_dec Σ inn kn γ σ -> RL γ σ.
  Proof.
    intros [HR O] k; split; [|exact (O k)].
    specialize (HR k); unfold Rk, Recovery.pend.
    destruct (binds γ k) as [b|], (σ k) as [s|]; try exact HR.
    destruct HR as (G & HT & HA); rewrite <- (tagged_n γ k (pid b) G HT); exact HA.
  Qed.

  Lemma gop_n (γ : State) : CI γ -> RecoveryGroup.GOp Σ prog inn kn γ.
  Proof.
    intros HC m fm k a Hm Hf Ha; apply Nat.eqb_eq in Hm; subst m.
    rewrite (HC fm Hf) in Ha; exact (Hkn k a Ha).
  Qed.

  Lemma shift_atNL_n (γ : State) : ShiftAtL γ -> RecoveryGroup.ShiftAtNL K_eq_dec Σ prog inn kn γ.
  Proof.
    intros SA x f k a κ acc w b G Hx Hl Hxn Hob Hk HT.
    rewrite (tagged_n γ k (pid b) G HT).
    apply Nat.eqb_neq in Hxn.
    exact (SA x f k a κ acc w b Hx Hl Hxn Hob Hk).
  Qed.

  Lemma comm_atNL_n (γ : State) : CommAtL γ -> RecoveryGroup.CommAtNL K_eq_dec Σ inn kn γ.
  Proof.
    intros CA x f k t h acc w z b pre post Hx Hl Hh Hb Hk HT Hpre Hpost.
    destruct (Nat.eqb_spec x n) as [->|Hxn].
    - (* [n]'s own undo: nothing of [n] precedes its first inverse *)
      destruct pre as [|[m g] pre]; [reflexivity|].
      assert (Hin : In (m, g) (((m, g) :: pre) ++ post)) by (left; reflexivity).
      destruct (RecoveryGroup.tagged_good K_eq_dec Σ inn γ k (pid b) _ m g HT Hin) as [Hm _].
      apply Nat.eqb_eq in Hm; exfalso; exact (Hpre (m, g) (or_introl eq_refl) Hm).
    - assert (Hp : post = []) by (apply Hpost; reflexivity).
      subst post; rewrite app_nil_r in HT; rewrite (tagged_n γ k (pid b) pre HT).
      exact (CA x f k t h acc w z b Hx Hl Hxn Hh Hb Hk).
  Qed.

  Theorem RL_step_at (γ γ' : State) ℓ σ :
    WF γ -> Prov γ -> CI γ -> ShiftAtL γ -> CommAtL γ -> RL γ σ -> step γ ℓ = Some γ' ->
    RL γ' (shadow_apply (event K_eq_dec Σ prog γ ℓ) σ).
  Proof.
    intros W PV HC SA CA HR H.
    exact (RNL_RL γ' _ (RecoveryGroup.RNL_step_at K_eq_dec Σ prog inn kn HwbL γ γ' ℓ σ W PV
             (gop_n γ HC) (shift_atNL_n γ SA) (comm_atNL_n γ CA) (RL_RNL γ σ HR) H)).
  Qed.

  Theorem RL_step (γ γ' : State) ℓ σ :
    WF γ -> Prov γ -> CI γ -> LoadFree γ -> RL γ σ -> step γ ℓ = Some γ' ->
    RL γ' (shadow_apply (event K_eq_dec Σ prog γ ℓ) σ).
  Proof.
    intros W PV HC LF; exact (RL_step_at γ γ' ℓ σ W PV HC (shift_atL_loc γ W PV HC LF) (comm_atL_loc γ W PV HC)).
  Qed.

  (** ** Executions *)

  (** [P] holds at every state an execution passes through. *)
  Fixpoint Along (P : State -> Prop) (γ : State) (ls : list (@Label C)) : Prop :=
    P γ /\ match ls with
           | [] => True
           | ℓ :: ls' => match step γ ℓ with Some γ' => Along P γ' ls' | None => True end
           end.

  Theorem recovery_loc (γ : State) ls σ γ' σ' :
    WF γ -> Prov γ -> LoadFree γ -> RL γ σ -> Along CI γ ls ->
    shadow_run K_eq_dec Σ prog n γ ls σ = Some (γ', σ') ->
    WF γ' /\ Prov γ' /\ LoadFree γ' /\ RL γ' σ'.
  Proof.
    revert γ σ; induction ls as [|ℓ ls IH]; cbn; intros γ σ W PV LF HR [HC HA] H.
    - injection H as <- <-; auto.
    - destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      apply (IH γ1 _ (preservation K_eq_dec Σ prog γ γ1 ℓ W Hs)
                (prov_step K_eq_dec Σ prog γ γ1 ℓ W PV Hs)
                (RecoveryDep.loadfree_step K_eq_dec Σ prog γ γ1 ℓ W LF Hs)
                (RL_step γ γ1 ℓ σ W PV HC LF HR Hs) HA H).
  Qed.

  (** From the initial state: whenever [n] is not installed, the store
      agrees up to ≃ with the shadow, and equals it outside [kn]. *)
  Corollary recovery_loc_from_init ls (γ : State) σ :
    shadow_run K_eq_dec Σ prog n (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
    Along CI (@init K Σ C) ls ->
    match fibers γ n with Some f => is_installed Σ (life f) = false | None => True end ->
    forall k, match binds γ k, σ k with
              | Some b, Some s => bst b ≃ s
              | None, None => True
              | _, _ => False
              end /\
              (kn k = false -> σ k = store γ k).
  Proof.
    intros Hrun HA Hn k.
    assert (R0 : RL (@init K Σ C) (fun _ => None)).
    { intros k'; split; [cbn; exact I | intros _; reflexivity]. }
    destruct (recovery_loc _ ls _ γ σ (wf_init K_eq_dec Σ prog) (prov_init Σ prog)
               (RecoveryDep.loadfree_init Σ) R0 HA Hrun)
      as (_ & _ & _ & HR).
    destruct (HR k) as [H1 H2]; split; [|exact H2].
    unfold Rk, Recovery.pend in H1.
    destruct (binds γ k) as [b|]; [|exact H1].
    rewrite (no_pending_inactive K_eq_dec Σ n γ Hn) in H1; exact H1.
  Qed.

  (** From any state where [n] holds nothing pending, along an execution
      on which [n] keeps component [cn]: key by key, the two stores bind
      the same keys, agree up to ≃ wherever [n] holds nothing pending
      ([recovery_key_loc]), and are equal outside [kn]; everywhere once [n]
      holds nothing pending at all ([recovery_exact_loc], the counterpart
      of [Recovery.recovery_exact]). [LoadFree] holds on every reachable
      state ([RecoveryDep.loadfree_init], [RecoveryDep.loadfree_step]). *)
  Theorem recovery_key_loc (γ0 γ : State) ls (σ : Store Σ) :
    WF γ0 -> Prov γ0 -> LoadFree γ0 -> no_pending K_eq_dec Σ n γ0 -> Along CI γ0 ls ->
    shadow_run K_eq_dec Σ prog n γ0 ls (store γ0) = Some (γ, σ) ->
    forall k, match binds γ k, σ k with
              | Some b, Some s => pend_list k (pid b) (pacc γ n) = [] -> bst b ≃ s
              | None, None => True
              | _, _ => False
              end /\
              (kn k = false -> σ k = store γ k).
  Proof.
    intros W PV LF H0 HA Hrun k.
    assert (R0 : RL γ0 (store γ0)).
    { intros k'; split; [exact (R_store K_eq_dec Σ n γ0 H0 k') | intros _; reflexivity]. }
    destruct (recovery_loc γ0 ls _ γ σ W PV LF R0 HA Hrun) as (_ & _ & _ & HR).
    split; [exact (R_key K_eq_dec Σ n γ σ (RL_R γ σ HR) k) | exact (proj2 (HR k))].
  Qed.

  Theorem recovery_exact_loc (γ0 γ : State) ls (σ : Store Σ) :
    WF γ0 -> Prov γ0 -> LoadFree γ0 -> no_pending K_eq_dec Σ n γ0 -> Along CI γ0 ls ->
    shadow_run K_eq_dec Σ prog n γ0 ls (store γ0) = Some (γ, σ) -> no_pending K_eq_dec Σ n γ ->
    forall k, match binds γ k, σ k with
              | Some b, Some s => bst b ≃ s
              | None, None => True
              | _, _ => False
              end /\
              (kn k = false -> σ k = store γ k).
  Proof.
    intros W PV LF H0 HA Hrun H1 k.
    destruct (recovery_key_loc γ0 γ ls σ W PV LF H0 HA Hrun k) as [Hk E]; split; [|exact E].
    destruct (binds γ k) as [b|], (σ k); try exact Hk.
    exact (Hk (H1 k (pid b))).
  Qed.

  (** ** [n]'s component along an execution *)
  Lemma gone_stays (γ γe : State) ls :
    run_labels K_eq_dec Σ prog γ ls = Some γe -> n < next γ -> fibers γ n = None ->
    fibers γe n = None.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; cbn; intros γ H Hlt Hn.
    - injection H as <-; exact Hn.
    - destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      apply (IH γ1 H); [pose proof (ReactSurv.step_next' K_eq_dec Σ prog γ γ1 ℓ Hs); lia|].
      destruct (fibers γ1 n) as [f1|] eqn:Hf1; [|reflexivity].
      destruct (ReactSurv.fiber_step K_eq_dec Σ prog γ γ1 ℓ n f1 Hs Hf1 ltac:(lia)) as (f & Hf & _).
      congruence.
  Qed.

  Lemma comp_persists (γ γe : State) ls fn fe :
    run_labels K_eq_dec Σ prog γ ls = Some γe -> WF γ ->
    fibers γ n = Some fn -> fibers γe n = Some fe -> fcomp fe = fcomp fn.
  Proof.
    revert γ fn; induction ls as [|ℓ ls IH]; cbn; intros γ fn H W Hn He.
    - injection H as <-; congruence.
    - destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      pose proof (wf_names K_eq_dec Σ prog γ W n fn Hn) as Hlt.
      destruct (fibers γ1 n) as [f1|] eqn:Hf1.
      + destruct (ReactSurv.fiber_step K_eq_dec Σ prog γ γ1 ℓ n f1 Hs Hf1 ltac:(lia)) as (f & Hf & Ec & _).
        rewrite Hn in Hf; injection Hf as <-; rewrite <- Ec.
        exact (IH γ1 f1 H (preservation K_eq_dec Σ prog γ γ1 ℓ W Hs) Hf1 He).
      + pose proof (ReactSurv.step_next' K_eq_dec Σ prog γ γ1 ℓ Hs).
        rewrite (gone_stays γ1 γe ls H ltac:(lia) Hf1) in He; discriminate.
  Qed.

  (** Once [n] is gone it stays gone, so [CI] holds trivially. *)
  Lemma along_absent ls : forall (γ : State), n < next γ -> fibers γ n = None -> Along CI γ ls.
  Proof.
    induction ls as [|ℓ ls IH]; intros γ Hlt Hn; cbn; split; try (intros fn E; congruence).
    - exact I.
    - destruct (step γ ℓ) as [γ1|] eqn:Hs; [|exact I].
      pose proof (ReactSurv.step_next' K_eq_dec Σ prog γ γ1 ℓ Hs).
      apply IH; [lia|].
      destruct (fibers γ1 n) as [f1|] eqn:Hf1; [|reflexivity].
      destruct (ReactSurv.fiber_step K_eq_dec Σ prog γ γ1 ℓ n f1 Hs Hf1 ltac:(lia)) as (f & Hf & _); congruence.
  Qed.

  (** From a state where [n] is present with [cn], forward. *)
  Lemma along_forward ls : forall (γ : State) f,
    WF γ -> fibers γ n = Some f -> fcomp f = cn -> Along CI γ ls.
  Proof.
    induction ls as [|ℓ ls IH]; intros γ f W Hn Ec; cbn; split; try (intros fn E; congruence).
    - exact I.
    - destruct (step γ ℓ) as [γ1|] eqn:Hs; [|exact I].
      pose proof (wf_names K_eq_dec Σ prog γ W n f Hn) as Hlt.
      pose proof (ReactSurv.step_next' K_eq_dec Σ prog γ γ1 ℓ Hs).
      destruct (fibers γ1 n) as [f1|] eqn:Hf1.
      + destruct (ReactSurv.fiber_step K_eq_dec Σ prog γ γ1 ℓ n f1 Hs Hf1 ltac:(lia)) as (f0 & Hf0 & Ec' & _).
        rewrite Hn in Hf0; injection Hf0 as <-.
        exact (IH γ1 f1 (preservation K_eq_dec Σ prog γ γ1 ℓ W Hs) Hf1 ltac:(congruence)).
      + apply along_absent; [lia | exact Hf1].
  Qed.

  (** [n] is present with [cn] at some state the execution passes
      through: [CI] holds along all of it (before, by [comp_persists];
      after, by [along_forward]). *)
  Lemma along_seen ls1 ls2 : forall (γ γ1 : State) f1,
    WF γ -> run_labels K_eq_dec Σ prog γ ls1 = Some γ1 ->
    fibers γ1 n = Some f1 -> fcomp f1 = cn -> Along CI γ (ls1 ++ ls2).
  Proof.
    induction ls1 as [|ℓ ls1 IH]; intros γ γ1 f1 W H Hn1 Ec.
    - cbn in H; injection H as <-; exact (along_forward ls2 γ f1 W Hn1 Ec).
    - split.
      + intros fn Hn; rewrite <- Ec; symmetry.
        exact (comp_persists γ γ1 (ℓ :: ls1) fn f1 H W Hn Hn1).
      + cbn in H |- *; destruct (step γ ℓ) as [γ' |] eqn:Hs; [|exact I].
        exact (IH γ' γ1 f1 (preservation K_eq_dec Σ prog γ γ' ℓ W Hs) H Hn1 Ec).
  Qed.

  (** [n] was present with component [cn] at some point of the execution
      (after [ls1]); at the end it is not installed, or gone (removed after
      unloading): its component is known, and only what that component can
      reach is asked of the service. *)
  Corollary recovery_loc_seen ls1 ls2 (γ1 γ : State) f1 σ :
    run_labels K_eq_dec Σ prog (@init K Σ C) ls1 = Some γ1 -> fibers γ1 n = Some f1 -> fcomp f1 = cn ->
    shadow_run K_eq_dec Σ prog n (@init K Σ C) (ls1 ++ ls2) (fun _ => None) = Some (γ, σ) ->
    match fibers γ n with Some f => is_installed Σ (life f) = false | None => True end ->
    forall k, match binds γ k, σ k with
              | Some b, Some s => bst b ≃ s
              | None, None => True
              | _, _ => False
              end /\
              (kn k = false -> σ k = store γ k).
  Proof.
    intros H1 Hn1 Ec Hrun Hn.
    apply (recovery_loc_from_init (ls1 ++ ls2) γ σ Hrun); [|exact Hn].
    exact (along_seen ls1 ls2 _ γ1 f1 (wf_init K_eq_dec Σ prog) H1 Hn1 Ec).
  Qed.

  (** The special case: [n] is present at the end, not installed (it
      failed, was reset or unloaded and waits for removal). *)
  Corollary recovery_loc_present ls (γ : State) σ fn :
    shadow_run K_eq_dec Σ prog n (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
    fibers γ n = Some fn -> fcomp fn = cn -> is_installed Σ (life fn) = false ->
    forall k, match binds γ k, σ k with
              | Some b, Some s => bst b ≃ s
              | None, None => True
              | _, _ => False
              end /\
              (kn k = false -> σ k = store γ k).
  Proof.
    intros Hrun Hn Ec Hi.
    apply (recovery_loc_seen ls [] γ γ fn σ); [| exact Hn | exact Ec | rewrite app_nil_r; exact Hrun | rewrite Hn; exact Hi].
    exact (shadow_run_sound K_eq_dec Σ prog n _ ls _ γ σ Hrun).
  Qed.
End RecoveryLoc.

(** ** The summary theorem's recovery tier, by fiber

    [Revertible G] with [Covers G] asks every operation to be well
    behaved and every pair that two components may perform to be
    independent. By fiber, for [n] of component [cn]: only operations at
    the keys [cn] may operate on ([kn]) need be well behaved, and only
    pairs with an operation of [cn] need be covered ([CoversN]). The
    global hypotheses give the local ones for every [cn]
    ([revertible_loc], [covers_coversn]). *)
Section SummaryLoc.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation cdeps c := (deps Σ (prog c)).

  Definition RevertibleN (cn : C) (kn : K -> bool) (G : Op Σ -> Op Σ -> Prop) : Prop :=
    (forall k a, OpAt Σ k a (cbody cn) -> kn k = true) /\
    (forall k a t c, kn k = true -> OpAt Σ k a (cbody c) -> WellBehaved (Σ := Σ) a t) /\
    (forall a b ta tb, G a b -> ta <> tb -> RevertIndep (Σ := Σ) a ta b tb).

  Definition CoversN (cn : C) (G : Op Σ -> Op Σ -> Prop) : Prop :=
    forall k a b c', OpAt Σ k a (cbody cn) -> OpAt Σ k b (cbody c') ->
      (forall k', In k' (cprovs cn) -> ~ In k' (cprovs c')) ->
      ~ (In k (cdeps cn) /\ In k (cprovs c')) -> G a b.

  Lemma revertible_loc G cn :
    Revertible Σ G -> RevertibleN cn (fun _ => true) G.
  Proof.
    intros [Hwb Hri]; split; [intros; reflexivity|]; split; [intros; apply Hwb | exact Hri].
  Qed.

  Lemma covers_coversn G cn : Covers Σ prog G -> CoversN cn G.
  Proof. intros H k a b c' Ha Hb D _; apply (H k a b); exists cn, c'; auto. Qed.

  (** The narrower global cover of [RecoveryDep] gives it too. *)
  Lemma coversd_coversn G cn : RecoveryDep.CoversD Σ prog G -> CoversN cn G.
  Proof. intros H k a b c' Ha Hb D Hd; apply (H k a b); exists cn, c'; auto. Qed.

  Theorem summary_recovery_loc G cn kn n ls1 ls2 (γ1 γ : @State K Σ C) f1 σ :
    RevertibleN cn kn G -> CoversN cn G ->
    run_labels K_eq_dec Σ prog (@init K Σ C) ls1 = Some γ1 ->
    fibers Σ γ1 n = Some f1 -> Calculus.comp Σ f1 = cn ->
    shadow_run K_eq_dec Σ prog n (@init K Σ C) (ls1 ++ ls2) (fun _ => None) = Some (γ, σ) ->
    match fibers Σ γ n with Some f => is_installed Σ (life Σ f) = false | None => True end ->
    forall k, match binds Σ γ k, σ k with
              | Some b, Some s => bst Σ b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros (Hkn & Hwb & Hri) HG H1 Hn1 Ec Hrun Hn k.
    exact (proj1 (recovery_loc_seen K_eq_dec Σ prog n cn kn Hkn Hwb
                    (fun k a b ta tb c' Ha Hb D Hd Ht => Hri a b ta tb (HG k a b c' Ha Hb D Hd) Ht)
                    ls1 ls2 γ1 γ f1 σ H1 Hn1 Ec Hrun Hn k)).
  Qed.
End SummaryLoc.
