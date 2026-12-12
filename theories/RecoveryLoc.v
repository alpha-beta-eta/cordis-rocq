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
    [recovery_loc_present] derives it when [n] is still present at the
    end, and [summary_recovery_loc] restates the summary theorem's
    recovery tier under the narrowed hypotheses. *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Summary.
From Cordis Require ReactSurv Dynamic RecoveryDep.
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

  (** ** [n]'s pending inverses lie in [kn] *)
  Lemma pend_kn (γ : State) k p g :
    Prov γ -> CI γ -> In g (pend_list k p (pacc γ n)) -> kn k = true.
  Proof.
    intros PV HC Hin.
    destruct (pend_good K_eq_dec Σ prog n γ k p g PV Hin) as (fn & t & a & Hn & _ & _ & Ha & _).
    rewrite (HC fn Hn) in Ha; exact (Hkn k a Ha).
  Qed.

  Lemma pend_list_nil (γ : State) k p :
    Prov γ -> CI γ -> kn k = false -> pend_list k p (pacc γ n) = [].
  Proof.
    intros PV HC Hk.
    destruct (pend_list k p (pacc γ n)) as [|g l] eqn:E; [reflexivity|].
    assert (Hin : In g (pend_list k p (pacc γ n))) by (rewrite E; left; reflexivity).
    rewrite (pend_kn γ k p g PV HC Hin) in Hk; discriminate.
  Qed.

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

  Lemma undo_inv_respects_loc (γ : State) x f k p t h acc w z :
    Prov γ -> fibers γ x = Some f -> kn k = true ->
    life f = Unloading Σ (UOp Σ k p t h :: acc) w z -> respects (Σ := Σ) h.
  Proof.
    intros PV Hx Hk Hl.
    assert (Hix : In (UOp Σ k p t h) (acc_of (life f))) by (rewrite Hl; left; reflexivity).
    destruct (proj2 (pv_fib _ _ _ PV x f Hx) k p t h Hix)
      as (_ & _ & b & s & s' & o & Hb & Hrun).
    exact (wb_inv b t (HwbL k b t (fcomp f) Hk Hb) s s' h o Hrun).
  Qed.

  (** ** The invariant *)
  Definition RL (γ : State) (σ : Store Σ) : Prop :=
    forall k, Rk (binds γ k) (σ k) (pend γ k) /\ (kn k = false -> σ k = store γ k).

  Lemma RL_R γ σ : RL γ σ -> R K_eq_dec Σ n γ σ.
  Proof. intros H k; exact (proj1 (H k)). Qed.

  Lemma RL_transfer (γ γ' : State) σ :
    (forall k, binds γ' k = binds γ k) ->
    (forall k p, pend_list k p (pacc γ' n) = pend_list k p (pacc γ n)) ->
    RL γ σ -> RL γ' σ.
  Proof.
    intros Hb Hp HR k; destruct (HR k) as [H1 H2]; split.
    - unfold pend in *; rewrite Hb; destruct (binds γ k); [rewrite Hp|]; exact H1.
    - intros E; rewrite (H2 E); unfold store; rewrite Hb; reflexivity.
  Qed.

  Lemma RL_transfer' (γ γ' : State) σ :
    (forall k, binds γ' k = binds γ k) -> (forall k, pend γ' k = pend γ k) ->
    RL γ σ -> RL γ' σ.
  Proof.
    intros Hb Hp HR k; destruct (HR k) as [H1 H2]; split.
    - rewrite Hb, Hp; exact H1.
    - intros E; rewrite (H2 E); unfold store; rewrite Hb; reflexivity.
  Qed.

  (** Only key [k] changed. *)
  Lemma RL_at (γ γ' : State) σ σ' k :
    RL γ σ ->
    (forall k', k' <> k -> binds γ' k' = binds γ k' /\ σ' k' = σ k' /\ pend γ' k' = pend γ k') ->
    Rk (binds γ' k) (σ' k) (pend γ' k) -> (kn k = false -> σ' k = store γ' k) ->
    RL γ' σ'.
  Proof.
    intros HR Ho H1 H2 k'.
    destruct (K_eq_dec k' k) as [->|Hne]; [split; assumption|].
    destruct (Ho k' Hne) as (Eb & Es & Ep); destruct (HR k') as [A B]; split.
    - rewrite Eb, Es, Ep; exact A.
    - intros E; rewrite Es, (B E); unfold store; rewrite Eb; reflexivity.
  Qed.

  Lemma bupd_other (β : K -> option (Binding Σ)) k o k' :
    k' <> k -> bupd K_eq_dec Σ β k o k' = β k'.
  Proof. intros H; unfold bupd, keqb; destruct (K_eq_dec k' k); [contradiction|reflexivity]. Qed.

  Lemma bupd_same (β : K -> option (Binding Σ)) k o : bupd K_eq_dec Σ β k o k = o.
  Proof. unfold bupd, keqb; destruct (K_eq_dec k k); [reflexivity|contradiction]. Qed.

  Lemma supd_other (σ : Store Σ) k o k' : k' <> k -> supd K_eq_dec Σ σ k o k' = σ k'.
  Proof. intros H; unfold supd, keqb; destruct (K_eq_dec k' k); [contradiction|reflexivity]. Qed.

  Lemma supd_same (σ : Store Σ) k o : supd K_eq_dec Σ σ k o k = o.
  Proof. unfold supd, keqb; destruct (K_eq_dec k k); [reflexivity|contradiction]. Qed.
  Lemma frame_other (γ γ1 : State) x f (l : Life) σ k os :
    x <> n -> (forall k', k' <> k -> binds γ1 k' = binds γ k') -> pacc γ1 n = pacc γ n ->
    forall k', k' <> k ->
      binds (set_life Σ γ1 x f l) k' = binds γ k' /\ supd K_eq_dec Σ σ k os k' = σ k' /\
      pend (set_life Σ γ1 x f l) k' = pend γ k'.
  Proof.
    intros Hxn Hb Hp k' Hne.
    assert (Eb : binds (set_life Σ γ1 x f l) k' = binds γ k') by exact (Hb k' Hne).
    split; [exact Eb | split; [apply supd_other; exact Hne|]].
    unfold Recovery.pend; rewrite Eb, pacc_set_life.
    destruct (Nat.eqb_spec n x); [congruence|]; rewrite Hp; reflexivity.
  Qed.

  (** ** A Loading step *)
  Lemma RL_load (γ : State) x f P acc w σ :
    WF γ -> Prov γ -> CI γ -> LoadFree γ -> RL γ σ -> fibers γ x = Some f -> life f = Loading Σ P acc w ->
    RL (load_step K_eq_dec Σ prog γ x f P acc w) (shadow_apply (event_load K_eq_dec Σ prog γ x f P w) σ).
  Proof.
    intros W PV HC LF HR Hx Hl.
    assert (Hpx : pacc γ x = acc) by (unfold Recovery.pacc; rewrite Hx, Hl; reflexivity).
    assert (Hkeep : forall γ1 (l : Life),
              (forall k, binds γ1 k = binds γ k) -> fibers γ1 = fibers γ ->
              (forall k p, pend_list k p (acc_of l) = pend_list k p acc) ->
              RL (set_life Σ γ1 x f l) σ).
    { intros γ1 l Hb Hf Hp; apply (RL_transfer γ); [exact Hb | | exact HR].
      apply (pend_list_keep K_eq_dec Σ n γ γ1 x f l Hx); [unfold Recovery.pacc; rewrite Hf; reflexivity|].
      intros k p; rewrite Hp, Hl; reflexivity. }
    destruct P as [| |k a κ|k s P'|c P'].
    - cbn [load_step event_load Recovery.shadow_apply]; apply Hkeep; reflexivity.
    - cbn [load_step event_load Recovery.shadow_apply]; apply Hkeep; reflexivity.
    - (* an operation *)
      rewrite load_step_op; cbn [event_load].
      destruct (op_binding K_eq_dec Σ prog γ x f k w) as [b|] eqn:Hob.
      2: { cbn [Recovery.shadow_apply]; apply Hkeep; reflexivity. }
      pose proof (op_binding_spec K_eq_dec Σ prog γ x f k w b Hob) as Hb.
      pose proof (loading_op Σ prog γ x f k a κ acc w PV Hx Hl) as Ha.
      destruct (HR k) as [HRk HEk]; unfold Rk, Recovery.pend in HRk; rewrite Hb in HRk.
      destruct (σ k) as [s0|] eqn:Hσk; [|contradiction].
      cbn [Recovery.shadow_apply].
      destruct (Nat.eqb_spec x n) as [->|Hxn].
      + (* [n]'s own operation: the shadow does not move *)
        assert (Hkk : kn k = true) by (rewrite (HC f Hx) in Ha; exact (Hkn k a Ha)).
        destruct (run a (next γ) (bst b)) as [[[s' g] o]|] eqn:Hrun.
        2: { apply Hkeep; reflexivity. }
        apply (RL_at γ _ σ σ k HR).
        * intros k' Hne; split; [|split; [reflexivity|]].
          -- exact (bupd_other (binds γ) k _ k' Hne).
          -- unfold Recovery.pend; rewrite pacc_set_life, Nat.eqb_refl.
             cbn [set_life set_fiber with_fibers with_binds bump log_op log_ini binds acc_of].
             rewrite bupd_other by exact Hne.
             destruct (binds γ k') as [b'|]; [|reflexivity].
             rewrite pend_list_uop_other by (left; exact (fun E => Hne (eq_sym E))).
             rewrite Hpx; reflexivity.
        * unfold Rk, Recovery.pend; rewrite pacc_set_life, Nat.eqb_refl.
          cbn [set_life set_fiber with_fibers with_binds bump log_op log_ini binds acc_of].
          rewrite bupd_same, Hσk; cbn [pid bst].
          rewrite pend_list_uop_same; cbn [Recovery.apply_all].
          rewrite Hpx in HRk.
          transitivity (apply_all (pend_list k (pid b) acc) (bst b)); [|exact HRk].
          apply apply_all_respects.
          -- intros g' Hin; rewrite <- Hpx in Hin; exact (pend_respects_loc γ k _ g' PV HC Hin).
          -- exact (wb_witness a (next γ) (HwbL k a (next γ) (fcomp f) Hkk Ha) (bst b) s' g o Hrun).
        * intros E; rewrite Hkk in E; discriminate.
      + (* a foreign operation *)
        destruct (kn k) eqn:Ek.
        * (* where [n] may operate: as in [Recovery] *)
          pose proof (shifted_all Σ a (next γ) (pend_list k (pid b) (pacc γ n))
                        (pend_shift_loc γ x f k a κ acc w b W PV HC LF Hx Hl Hxn Hob) (bst b)) as Hsh.
          pose proof (wb_respects a (next γ) (HwbL k a (next γ) (fcomp f) Ek Ha) _ _ HRk) as Hres.
          destruct (run a (next γ) (bst b)) as [[[s' h] o]|] eqn:Hrun.
          -- destruct (run a (next γ) (apply_all (pend_list k (pid b) (pacc γ n)) (bst b)))
               as [[[x2 h2] o2]|]; cbn in Hsh; [|contradiction].
             destruct Hsh as [Ex2 _].
             destruct (run a (next γ) s0) as [[[y h3] o3]|] eqn:Hy0; cbn in Hres; [|contradiction].
             destruct Hres as [Ey _].
             apply (RL_at γ _ σ _ k HR).
             ++ apply frame_other; [exact Hxn | intros k' Hne; exact (bupd_other (binds γ) k _ k' Hne) | reflexivity].
             ++ unfold Rk, Recovery.pend; rewrite pacc_set_life.
                destruct (Nat.eqb_spec n x) as [E|_]; [congruence|].
                cbn [set_life set_fiber with_fibers with_binds bump log_op log_ini binds].
                rewrite bupd_same, supd_same, Hσk, Hy0; cbn [pid bst].
                transitivity x2; [symmetry; exact Ex2 | exact Ey].
             ++ intros E; congruence.
          -- destruct (run a (next γ) (apply_all (pend_list k (pid b) (pacc γ n)) (bst b)))
               as [[[x2 h2] o2]|]; cbn in Hsh; [contradiction|].
             destruct (run a (next γ) s0) as [[[y h3] o3]|] eqn:Hy0; cbn in Hres; [contradiction|].
             apply (RL_at γ _ σ _ k HR).
             ++ apply frame_other; [exact Hxn | intros; reflexivity | reflexivity].
             ++ unfold Rk, Recovery.pend; rewrite pacc_set_life.
                destruct (Nat.eqb_spec n x) as [E|_]; [congruence|].
                cbn [set_life set_fiber with_fibers with_binds bump binds].
                rewrite Hb, supd_same, Hσk, Hy0; exact HRk.
             ++ intros E; congruence.
        * (* elsewhere the two stores are equal *)
          assert (Es0 : s0 = bst b).
          { pose proof (HEk eq_refl) as E; unfold Recovery.store in E; rewrite Hb in E.
            injection E as E; exact E. }
          subst s0.
          pose proof (pend_list_nil γ k (pid b) PV HC Ek) as Hnil.
          destruct (run a (next γ) (bst b)) as [[[s' h] o]|] eqn:Hrun.
          -- apply (RL_at γ _ σ _ k HR).
             ++ apply frame_other; [exact Hxn | intros k' Hne; exact (bupd_other (binds γ) k _ k' Hne) | reflexivity].
             ++ unfold Rk, Recovery.pend; rewrite pacc_set_life.
                destruct (Nat.eqb_spec n x) as [E|_]; [congruence|].
                cbn [set_life set_fiber with_fibers with_binds bump log_op log_ini binds].
                rewrite bupd_same, supd_same, Hσk, Hrun; cbn [pid bst].
                unfold Recovery.pacc in Hnil |- *; cbn [bump log_op with_binds fibers]; rewrite Hnil; cbn; reflexivity.
             ++ intros _; unfold Recovery.store.
                cbn [set_life set_fiber with_fibers with_binds bump log_op log_ini binds].
                rewrite bupd_same, supd_same, Hσk, Hrun; reflexivity.
          -- apply (RL_at γ _ σ _ k HR).
             ++ apply frame_other; [exact Hxn | intros; reflexivity | reflexivity].
             ++ unfold Rk, Recovery.pend; rewrite pacc_set_life.
                destruct (Nat.eqb_spec n x) as [E|_]; [congruence|].
                cbn [set_life set_fiber with_fibers with_binds bump binds].
                rewrite Hb, supd_same, Hσk, Hrun; exact HRk.
             ++ intros _; unfold Recovery.store.
                cbn [set_life set_fiber with_fibers with_binds bump binds].
                rewrite Hb, supd_same, Hσk, Hrun; reflexivity.
    - (* a provision *)
      cbn [load_step event_load].
      destruct (kmem K_eq_dec k (provs Σ (prog (fcomp f)))) eqn:Hk.
      2: { cbn [Recovery.shadow_apply]; apply Hkeep; reflexivity. }
      destruct (binds γ k) as [b|] eqn:Hb.
      { cbn [Recovery.shadow_apply]; apply Hkeep; reflexivity. }
      cbn [Recovery.shadow_apply].
      match goal with |- RL ?γ' _ =>
        assert (Hpl : forall k0 p0, pend_list k0 p0 (pacc γ' n) = pend_list k0 p0 (pacc γ n))
      end.
      { intros k0 p0; rewrite pacc_set_life; cbn [acc_of].
        destruct (Nat.eqb_spec n x) as [->|_]; [rewrite Hpx|]; reflexivity. }
      match goal with |- RL ?γ' _ =>
        assert (Hbd : forall k0, binds γ' k0 =
                  if keqb K_eq_dec k0 k then Some (mkBinding Σ (next γ) x s) else binds γ k0)
          by reflexivity
      end.
      apply (RL_at γ _ σ _ k HR).
      + intros k' Hne.
        assert (Eb : keqb K_eq_dec k' k = false) by (unfold keqb; destruct (K_eq_dec k' k); [contradiction|reflexivity]).
        split; [rewrite Hbd, Eb; reflexivity | split; [apply supd_other; exact Hne|]].
        unfold Recovery.pend; rewrite Hbd, Eb.
        destruct (binds γ k'); [apply Hpl | reflexivity].
      + unfold Rk, Recovery.pend; rewrite Hbd, keqb_refl, supd_same, Hpl; cbn [pid bst].
        rewrite (pend_fresh K_eq_dec Σ prog n γ k PV); cbn; reflexivity.
      + intros _; unfold Recovery.store; rewrite Hbd, keqb_refl, supd_same; reflexivity.
    - (* a spawn *)
      cbn [load_step event_load Recovery.shadow_apply].
      destruct (conflict K_eq_dec Σ prog γ c); [apply Hkeep; reflexivity|].
      apply (RL_transfer γ); [intros; reflexivity | | exact HR].
      intros k p; rewrite pacc_set_life.
      destruct (Nat.eqb_spec n x) as [->|Hnx]; [rewrite Hpx; reflexivity|].
      unfold Recovery.pacc; cbn; unfold fupd.
      destruct (Nat.eqb_spec n (next γ)) as [->|_]; [|reflexivity].
      rewrite (fresh_none K_eq_dec Σ prog γ W); reflexivity.
  Qed.
  (** ** An undo step *)
  Lemma RL_undo (γ γ' : State) x f u acc w z σ :
    WF γ -> Prov γ -> CI γ -> RL γ σ -> fibers γ x = Some f ->
    life f = Unloading Σ (u :: acc) w z -> held Σ γ x (u :: acc) = false ->
    undo_step K_eq_dec Σ γ x f u acc w z = Some γ' ->
    RL γ' (shadow_apply (event_undo Σ γ x u) σ).
  Proof.
    intros W PV HC HR Hx Hl Hh H.
    assert (Hpx : pacc γ x = u :: acc) by (unfold Recovery.pacc; rewrite Hx, Hl; reflexivity).
    assert (Hpn : forall γ1, fibers γ1 = fibers γ ->
              pacc (set_life Σ γ1 x f (Unloading Σ acc w z)) n
              = if Nat.eqb n x then acc else pacc γ n).
    { intros γ1 E; rewrite pacc_set_life; destruct (Nat.eqb n x); [reflexivity|].
      unfold Recovery.pacc; rewrite E; reflexivity. }
    assert (Hpop : forall γ1, fibers γ1 = fibers γ -> (forall k, binds γ1 k = binds γ k) ->
              (forall k b, binds γ k = Some b ->
                 pend_list k (pid b) (u :: acc) = pend_list k (pid b) acc) ->
              RL (set_life Σ γ1 x f (Unloading Σ acc w z)) σ).
    { intros γ1 Ef Eb Hu; apply (RL_transfer' γ); [exact Eb | | exact HR].
      intros k; unfold Recovery.pend; cbn [set_life set_fiber with_fibers binds]; rewrite Eb.
      destruct (binds γ k) as [b|] eqn:Hb; [|reflexivity].
      rewrite Hpn by exact Ef.
      destruct (Nat.eqb_spec n x) as [->|_]; [|reflexivity].
      rewrite Hpx; symmetry; exact (Hu k b Hb). }
    destruct u as [k p t g|k p|m]; cbn [undo_step event_undo] in *.
    - destruct (binds γ k) as [b|] eqn:Hb.
      2: { injection H as <-; cbn [Recovery.shadow_apply].
           apply Hpop; [reflexivity | reflexivity|].
           intros k0 b0 Hb0; apply pend_list_uop_other; left; congruence. }
      destruct (Nat.eqb_spec (pid b) p) as [Hp|Hp].
      2: { injection H as <-; cbn [Recovery.shadow_apply].
           apply Hpop; [reflexivity | reflexivity|].
           intros k0 b0 Hb0; apply pend_list_uop_other.
           destruct (K_eq_dec k k0) as [->|Hne]; [right; congruence | left; exact Hne]. }
      subst p; injection H as <-.
      destruct (HR k) as [HRk HEk]; unfold Rk, Recovery.pend in HRk; rewrite Hb in HRk.
      destruct (σ k) as [s0|] eqn:Hσk; [|contradiction].
      cbn [Recovery.shadow_apply].
      destruct (Nat.eqb_spec x n) as [->|Hxn].
      + (* [n]'s own undo *)
        assert (Hkk : kn k = true).
        { apply (pend_kn γ k (pid b) g PV HC); rewrite Hpx, pend_list_uop_same; left; reflexivity. }
        apply (RL_at γ _ σ σ k HR).
        * intros k' Hne; split; [exact (bupd_other (binds γ) k _ k' Hne) | split; [reflexivity|]].
          unfold Recovery.pend; rewrite Hpn by reflexivity; rewrite Nat.eqb_refl.
          cbn [set_life set_fiber with_fibers with_binds binds]; rewrite bupd_other by exact Hne.
          destruct (binds γ k') as [b'|]; [|reflexivity].
          rewrite Hpx, pend_list_uop_other by (left; exact (fun E => Hne (eq_sym E))); reflexivity.
        * unfold Rk, Recovery.pend; rewrite Hpn by reflexivity; rewrite Nat.eqb_refl.
          cbn [set_life set_fiber with_fibers with_binds binds]; rewrite bupd_same, Hσk; cbn [pid bst].
          rewrite Hpx, pend_list_uop_same in HRk; exact HRk.
        * intros E; congruence.
      + (* a foreign undo *)
        destruct (kn k) eqn:Ek.
        * pose proof (commute_all Σ (pend_list k (pid b) (pacc γ n)) g
                        (pend_commute_loc γ x f k (pid b) t g acc w z W PV HC Hx Hl Hxn Hh
                           (ex_intro _ b (conj Hb eq_refl))) (bst b)) as Hc.
          pose proof (undo_inv_respects_loc γ x f k (pid b) t g acc w z PV Hx Ek Hl _ _ HRk) as Hg.
          apply (RL_at γ _ σ _ k HR).
          -- apply frame_other; [exact Hxn | intros k' Hne; exact (bupd_other (binds γ) k _ k' Hne) | reflexivity].
          -- unfold Rk, Recovery.pend; rewrite pacc_set_life.
             destruct (Nat.eqb_spec n x) as [E|_]; [congruence|].
             cbn [set_life set_fiber with_fibers with_binds binds].
             rewrite bupd_same, supd_same, Hσk; cbn [pid bst option_map].
             transitivity (g (apply_all (pend_list k (pid b) (pacc γ n)) (bst b))); [exact Hc | exact Hg].
          -- intros E; congruence.
        * assert (Es0 : s0 = bst b).
          { pose proof (HEk eq_refl) as E; unfold Recovery.store in E; rewrite Hb in E.
            injection E as E; exact E. }
          subst s0.
          pose proof (pend_list_nil γ k (pid b) PV HC Ek) as Hnil.
          apply (RL_at γ _ σ _ k HR).
          -- apply frame_other; [exact Hxn | intros k' Hne; exact (bupd_other (binds γ) k _ k' Hne) | reflexivity].
          -- unfold Rk, Recovery.pend; rewrite pacc_set_life.
             destruct (Nat.eqb_spec n x) as [E|_]; [congruence|].
             cbn [set_life set_fiber with_fibers with_binds binds].
             rewrite bupd_same, supd_same, Hσk; cbn [pid bst option_map].
             unfold Recovery.pacc in Hnil |- *; cbn [with_binds fibers]; rewrite Hnil; cbn; reflexivity.
          -- intros _; unfold Recovery.store.
             cbn [set_life set_fiber with_fibers with_binds binds].
             rewrite bupd_same, supd_same, Hσk; reflexivity.
    - destruct (relied Σ γ x p) eqn:Hr; [discriminate|].
      destruct (binds γ k) as [b|] eqn:Hb.
      2: { injection H as <-; cbn [Recovery.shadow_apply].
           apply Hpop; [reflexivity | reflexivity | reflexivity]. }
      destruct (Nat.eqb_spec (pid b) p) as [Hp|Hp].
      2: { injection H as <-; cbn [Recovery.shadow_apply].
           apply Hpop; [reflexivity | reflexivity | reflexivity]. }
      injection H as <-; cbn [Recovery.shadow_apply].
      apply (RL_at γ _ σ _ k HR).
      + intros k' Hne; split; [exact (bupd_other (binds γ) k _ k' Hne) | split; [apply supd_other; exact Hne|]].
        unfold Recovery.pend; rewrite Hpn by reflexivity.
        cbn [set_life set_fiber with_fibers with_binds binds]; rewrite bupd_other by exact Hne.
        destruct (binds γ k') as [b'|]; [|reflexivity].
        destruct (Nat.eqb_spec n x) as [->|_]; [rewrite Hpx|]; reflexivity.
      + unfold Rk, Recovery.pend.
        cbn [set_life set_fiber with_fibers with_binds binds]; rewrite bupd_same, supd_same; exact I.
      + intros _; unfold Recovery.store.
        cbn [set_life set_fiber with_fibers with_binds binds]; rewrite bupd_same, supd_same; reflexivity.
    - destruct (fibers γ m); [discriminate|].
      injection H as <-; cbn [Recovery.shadow_apply].
      apply Hpop; [reflexivity | reflexivity | reflexivity].
  Qed.

  (** ** Every step preserves the invariant *)
  Theorem RL_step (γ γ' : State) ℓ σ :
    WF γ -> Prov γ -> CI γ -> LoadFree γ -> RL γ σ -> step γ ℓ = Some γ' ->
    RL γ' (shadow_apply (event K_eq_dec Σ prog γ ℓ) σ).
  Proof.
    intros W PV HC LF HR H.
    assert (Keep : forall γ1 x f (l : Life),
              fibers γ x = Some f -> fibers γ1 = fibers γ ->
              (forall k, binds γ1 k = binds γ k) -> acc_of l = acc_of (life f) ->
              RL (set_life Σ γ1 x f l) σ).
    { intros γ1 x f l Hx Ef Eb Ea; apply (RL_transfer γ); [exact Eb | | exact HR].
      apply (pend_list_keep K_eq_dec Σ n γ γ1 x f l Hx); [unfold Recovery.pacc; rewrite Ef; reflexivity|].
      intros; rewrite Ea; reflexivity. }
    destruct ℓ as [c|x|x|x|x|x|x|x|x|x|x|x i|x].
    - (* OInsert *)
      cbn [Recovery.event Recovery.shadow_apply]; cbn [step] in H.
      destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      apply (RL_transfer γ); [intros; reflexivity | | exact HR].
      intros k p; unfold Recovery.pacc; cbn; unfold fupd.
      destruct (Nat.eqb_spec n (next γ)) as [->|_]; [|reflexivity].
      rewrite (fresh_none K_eq_dec Σ prog γ W); reflexivity.
    - (* ODispose *)
      cbn [Recovery.event Recovery.shadow_apply]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate]; injection H as <-.
      apply (RL_transfer γ); [intros; reflexivity | | exact HR].
      intros k p; unfold Recovery.pacc; cbn; unfold fupd.
      destruct (Nat.eqb_spec n x) as [->|_]; [rewrite Hx|]; reflexivity.
    - (* OReset *)
      cbn [Recovery.event Recovery.shadow_apply]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [[z|]| | |] eqn:Hl; try discriminate; injection H as <-.
      apply Keep; auto; rewrite Hl; reflexivity.
    - (* LBegin *)
      cbn [Recovery.event Recovery.shadow_apply]; cbn [step] in H.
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
      apply RL_load; auto.
    - (* LDivert *)
      cbn [Recovery.event Recovery.shadow_apply]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ x w); [discriminate|]; injection H as <-.
      apply Keep; auto; rewrite Hl; reflexivity.
    - (* LLeave *)
      cbn [Recovery.event Recovery.shadow_apply]; cbn [step] in H.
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
      eapply RL_undo; eauto.
    - (* LRetireChild *)
      cbn [Recovery.event Recovery.shadow_apply]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| | |[|[k p t g|k p|m0] acc] w z]; try discriminate.
      destruct (fibers γ m0) as [g|] eqn:Hg; [|discriminate].
      unheld H; destruct (Calculus.disposed Σ g); [discriminate|]; injection H as <-.
      apply (RL_transfer γ); [intros; reflexivity | | exact HR].
      intros k p; unfold Recovery.pacc; cbn; unfold fupd.
      destruct (Nat.eqb_spec n m0) as [->|_]; [rewrite Hg|]; reflexivity.
    - (* LUnloaded *)
      cbn [Recovery.event Recovery.shadow_apply]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| | |[|u acc] w z] eqn:Hl; try discriminate.
      injection H as <-; apply Keep; auto; rewrite Hl; reflexivity.
    - (* LRemove *)
      cbn [Recovery.event Recovery.shadow_apply]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z| | |] eqn:Hl; try discriminate.
      destruct (Calculus.disposed Σ f && negb (has_child Σ γ x)); [|discriminate].
      injection H as <-.
      apply (RL_transfer γ); [intros; reflexivity | | exact HR].
      intros k p; unfold Recovery.pacc; cbn; unfold fupd.
      destruct (Nat.eqb_spec n x) as [->|_]; [rewrite Hx, Hl|]; reflexivity.
    - (* OReact *)
      cbn [Recovery.event Recovery.shadow_apply]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| |acc w|] eqn:Hl; try discriminate.
      destruct (nth_error (reacts Σ (prog (fcomp f))) i) as [c|]; [|discriminate].
      destruct (Calculus.disposed Σ f || conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      apply (RL_transfer γ); [intros; reflexivity | | exact HR].
      intros k p; unfold Recovery.pacc; cbn; unfold fupd.
      destruct (Nat.eqb_spec n x) as [->|_]; [rewrite Hx, Hl; reflexivity|].
      destruct (Nat.eqb_spec n (next γ)) as [->|_]; [|reflexivity].
      rewrite (fresh_none K_eq_dec Σ prog γ W); reflexivity.
    - (* ORestart *)
      cbn [Recovery.event Recovery.shadow_apply]; cbn [step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (Calculus.disposed Σ f); [discriminate|].
      destruct (life f) as [|P acc w|acc w|] eqn:Hl; try discriminate; injection H as <-;
      (apply Keep; auto; rewrite Hl; reflexivity).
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

  (** ** [n]'s component along an execution where [n] survives *)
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

  Lemma along_present (γ γe : State) ls fe :
    run_labels K_eq_dec Σ prog γ ls = Some γe -> WF γ ->
    fibers γe n = Some fe -> fcomp fe = cn -> Along CI γ ls.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ H W He Ec.
    - cbn in H |- *; injection H as <-; split; [|exact I].
      intros fn Hn; congruence.
    - split.
      + intros fn Hn; rewrite <- Ec; symmetry; exact (comp_persists γ γe (ℓ :: ls) fn fe H W Hn He).
      + cbn in H |- *; destruct (step γ ℓ) as [γ1|] eqn:Hs; [|exact I].
        exact (IH γ1 H (preservation K_eq_dec Σ prog γ γ1 ℓ W Hs) He Ec).
  Qed.

  (** [n] is present at the end, not installed (it failed, was reset or
      unloaded and waits for removal): its component is known, and only
      what that component can reach is asked of the service. *)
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
    apply (recovery_loc_from_init ls γ σ Hrun).
    - exact (along_present _ γ ls fn (shadow_run_sound K_eq_dec Σ prog n _ ls _ γ σ Hrun)
               (wf_init K_eq_dec Σ prog) Hn Ec).
    - rewrite Hn; exact Hi.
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

  Theorem summary_recovery_loc G cn kn n ls (γ : @State K Σ C) σ fn :
    RevertibleN cn kn G -> CoversN cn G ->
    shadow_run K_eq_dec Σ prog n (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
    fibers Σ γ n = Some fn -> Calculus.comp Σ fn = cn -> is_installed Σ (life Σ fn) = false ->
    forall k, match binds Σ γ k, σ k with
              | Some b, Some s => bst Σ b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros (Hkn & Hwb & Hri) HG Hrun Hn Ec Hi k.
    exact (proj1 (recovery_loc_present K_eq_dec Σ prog n cn kn Hkn Hwb
                    (fun k a b ta tb c' Ha Hb D Hd Ht => Hri a b ta tb (HG k a b c' Ha Hb D Hd) Ht)
                    ls γ σ fn Hrun Hn Ec Hi k)).
  Qed.
End SummaryLoc.
