(** * Survival when the cone is only Active

    [ReactSurv.react_survival] assumes the reaction is delivered
    upstream-settled ([Up]): every member of the cone is Active under its
    target. Here only Activity is assumed ([UpA]). Then:

    - A member that is Active and not disposed is Active under its target
      ([target_active]). Its view lists its declared keys in order
      ([wf_view_keys]), each under the pid of the key's binding
      ([wf_view]); the binding's owner is a member, so Active, and the key
      is visible under that pid. So a view can be stale only through
      disposal: [Up] is [UpA] with no member disposed ([up_iff]).
    - At a quiet end the child is there exactly when [Up] holds and no
      label hits the cone ([react_survival_active]). If the child is
      there, following its spawn item and the spawn and provision items
      upwards, as in [ReactSurv.all_intact], every member is intact at the
      end; an intact member was not disposed when the reaction was
      delivered, since disposal is never undone. That gives [Up], and
      [ReactSurv.hit_loses] does the rest.
    - In particular, when some member was already disposed at delivery
      (still Active, but its target gone), the child is gone at every
      quiet end, whatever the schedule ([disposed_loses]).

    The in-flight reload of docs/properties/REACT-CONFLUENCE.md (section 1, point 3)
    is not covered: there the restarted provider is Unloading when the
    reaction is delivered, so the cone is not all Active. Nor can a
    member be Active under an old pid once its provider is Active again:
    the provider has to withdraw the old binding first, and [wf_view]
    then forbids the member's view from naming it.

    No hypothesis beyond those of [react_survival]: [TInvW] at the start
    and well-foundedness of [Above]; from [init], only the latter
    ([react_survival_active_reach]). *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv ReactSurv.
Import ListNotations.

Section ReactActive.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).
  Hypothesis HwfA : well_founded (fun c' c : C => Above Σ prog c c').

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation view_of := (view_of Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation run := (run_labels K_eq_dec Σ prog).
  Local Notation target := (target Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation TInvW := (TInvW K_eq_dec Σ prog).

  (** A view whose keys are [ks], each visible under its pid, is what
      [ks] resolves to. *)
  Lemma resolve_of (γ : State) ks (w : View) :
    map fst w = ks -> (forall k p, In (k, p) w -> visible Σ γ k = Some p) -> resolve Σ γ ks = Some w.
  Proof.
    revert ks; induction w as [|[k p] w IH]; intros ks Hk Hv; cbn in Hk; subst ks; cbn; [reflexivity|].
    rewrite (Hv k p (or_introl eq_refl)).
    rewrite (IH (map fst w) eq_refl (fun k' p' H => Hv k' p' (or_intror H))); reflexivity.
  Qed.

  Section Cone.
    Variables (γ0 γ1 : State) (n i : nat).
    Hypothesis SI0 : TInvW γ0.
    Hypothesis HR : step γ0 (OReact n i) = Some γ1.

    Local Notation Cone := (Cone Σ prog γ1 n).
    Local Notation Hit := (Hit Σ prog γ0 γ1 n).
    Local Notation RInv := (RInv K_eq_dec Σ prog γ1).
    Local Notation Intact := (Intact Σ γ1).
    Local Notation Dead := (Dead Σ).

    (** Upstream-settled, as [ReactSurv] asks it. *)
    Definition Up : Prop := forall x, Cone x ->
      exists f acc w, fibers γ1 x = Some f /\ life f = Active Σ acc w /\ target γ1 x = Some w.

    (** Only Active: the views may be stale. *)
    Hypothesis UpA : forall x, Cone x ->
      exists f acc w, fibers γ1 x = Some f /\ life f = Active Σ acc w.

    Lemma W1' : WF γ1.
    Proof. exact (tw_wf K_eq_dec Σ prog γ1 (tinvw_step K_eq_dec Σ prog γ0 γ1 _ SI0 HR)). Qed.

    (** The reaction's facts, as in [ReactSurv.react_facts]. *)
    Lemma react_facts' : exists (f : Fiber) acc w (c : C),
      fibers γ1 n = Some (mkFiber Σ (fcomp f) (parent f) (disposed f) (Active Σ (USpawn Σ (next γ0) :: acc) w)) /\
      fibers γ1 (next γ0) = Some (mkFiber Σ c (Some n) false (Inactive Σ None)).
    Proof.
      pose proof HR as H; cbn [Calculus.step] in H.
      destruct (fibers γ0 n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      destruct (nth_error (reacts Σ (prog (fcomp f))) i) as [c|] eqn:Hc; [|discriminate].
      destruct (disposed f || conflict K_eq_dec Σ prog γ0 c); [discriminate|]; injection H as <-.
      pose proof (wf_names _ _ _ _ (tw_wf K_eq_dec Σ prog γ0 SI0) n f Hn) as Hlt.
      exists f, acc, w, c; cbn; unfold fupd; rewrite ?Nat.eqb_refl.
      repeat match goal with |- context [Nat.eqb ?a ?b] =>
        destruct (Nat.eqb_spec a b); [lia|] end; split; reflexivity.
    Qed.

    (** An Active member not disposed is Active under its target. *)
    Lemma target_active x f A w : Cone x -> fibers γ1 x = Some f -> life f = Active Σ A w ->
      disposed f = false -> target γ1 x = Some w.
    Proof.
      intros Hc Hx Hl Hd; pose proof W1' as W.
      unfold Calculus.target; rewrite Hx, Hd; apply resolve_of.
      - pose proof (wf_view_keys _ _ _ _ W x f Hx ltac:(rewrite Hl; reflexivity)) as E.
        rewrite Hl in E; exact E.
      - intros k p Hin.
        destruct (wf_view _ _ _ _ W x f k p Hx ltac:(rewrite Hl; exact Hin)) as (b & Hb & <- & _).
        assert (Hk : In k (cdeps (fcomp f))).
        { pose proof (wf_view_keys _ _ _ _ W x f Hx ltac:(rewrite Hl; reflexivity)) as E.
          rewrite Hl in E; cbn in E; unfold fdeps in E; rewrite <- E.
          apply (in_map fst _ (k, pid b)); exact Hin. }
        destruct (UpA _ (cone_prov Σ prog γ1 n x f k b Hc Hx Hk Hb)) as (fo & Ao & wo & Ho & Hlo).
        unfold visible; rewrite Hb, Ho, Hlo; reflexivity.
    Qed.

    (** Stale views come only from disposal. *)
    Theorem up_iff : Up <-> forall x, Cone x -> exists f, fibers γ1 x = Some f /\ disposed f = false.
    Proof.
      split.
      - intros Up x Hc; destruct (Up x Hc) as (f & acc & w & Hx & _ & Ht).
        destruct (target_some Σ prog γ1 x w Ht) as (f' & Hx' & Hd & _); rewrite Hx in Hx'.
        injection Hx' as <-; eauto.
      - intros Hd x Hc; destruct (UpA x Hc) as (f & acc & w & Hx & Hl).
        destruct (Hd x Hc) as (f' & Hx' & Hd'); rewrite Hx in Hx'; injection Hx' as <-.
        exists f, acc, w; repeat split; auto; exact (target_active x f acc w Hc Hx Hl Hd').
    Qed.

    (** Disposal is never undone. *)
    Lemma dead_run_x (γ γ' : State) ls x f1 : RInv γ -> run γ ls = Some γ' ->
      fibers γ1 x = Some f1 -> Dead γ x -> Dead γ' x.
    Proof.
      revert γ; induction ls as [|ℓ ls IH]; intros γ R H H1 D; cbn in H; [injection H as <-; exact D|].
      destruct (step γ ℓ) as [γm|] eqn:Hs; [|discriminate].
      exact (IH γm (rinv_step K_eq_dec Σ prog γ0 γ1 n i SI0 HR γ γm ℓ R Hs) H H1
               (dead_step K_eq_dec Σ prog γ γm ℓ x Hs (old_name K_eq_dec Σ prog γ0 γ1 n i SI0 HR γ x f1 R H1) D)).
    Qed.

    (** A member intact at the end of a run was not disposed at its start. *)
    Lemma intact_nd (γ : State) ls x : run γ1 ls = Some γ -> Intact γ x ->
      exists f1, fibers γ1 x = Some f1 /\ disposed f1 = false.
    Proof.
      intros H (f1 & A & w & f & pre & H1 & _ & Hx & _ & _ & Hd & _).
      exists f1; split; [exact H1|]; destruct (disposed f1) eqn:D1; [|reflexivity]; exfalso.
      destruct (dead_run_x γ1 γ ls x f1 (rinv_1 K_eq_dec Σ prog γ0 γ1 n i SI0 HR) H H1
                  (or_intror (ex_intro _ f1 (conj H1 D1)))) as [D|(f' & Hx' & D)]; congruence.
    Qed.

    (** [ReactSurv.all_intact] under [UpA]: with the child there at a
        settled end, every member is intact. In the provision case the
        member is intact, so it was not disposed, so its view was its
        target. *)
    Lemma all_intact_A (γ : State) ls : run γ1 ls = Some γ -> settled Σ prog γ ->
      (exists fm, fibers γ (next γ0) = Some fm) -> forall x, Cone x -> Intact γ x.
    Proof.
      intros Hrun ST (fm & Hm) x Hc.
      pose proof (rinv_run K_eq_dec Σ prog γ0 γ1 n i SI0 HR γ1 γ ls (rinv_1 K_eq_dec Σ prog γ0 γ1 n i SI0 HR) Hrun) as R.
      pose proof (tw_wf K_eq_dec Σ prog γ (r_s _ _ _ _ _ R)) as W.
      pose proof W1' as W1.
      induction Hc as [|x f q Hc IH H1 Hp|x f k b Hc IH H1 Hk Hb].
      - destruct react_facts' as (f0 & acc & w & c & Hn1 & Hm1).
        destruct (r_same _ _ _ _ _ R _ _ _ Hm1 Hm) as [_ Ep].
        destruct (wf_parent _ _ _ _ W _ fm n Hm Ep) as (fn & Hn & _ & Hin).
        apply (end_intact K_eq_dec Σ prog γ1 γ n _ _ w fn R ST Hn1 eq_refl Hn).
        exists (USpawn Σ (next γ0)); split; [left; reflexivity | exact Hin].
      - destruct IH as (f1 & A & w & fx & pre & H1' & _ & Hx & _ & Ep & _ & _).
        rewrite H1 in H1'; injection H1' as <-.
        destruct (wf_parent _ _ _ _ W x fx q Hx ltac:(congruence)) as (fq & Hq & _ & Hin).
        destruct (wf_parent _ _ _ _ W1 x f q H1 Hp) as (fq1 & Hq1 & _ & Hin1).
        destruct (UpA q (cone_parent Σ prog γ1 n x f q Hc H1 Hp)) as (fq1' & Aq & wq & Hq1' & Hlq).
        rewrite Hq1 in Hq1'; injection Hq1' as <-.
        apply (end_intact K_eq_dec Σ prog γ1 γ q fq1 Aq wq fq R ST Hq1 Hlq Hq).
        exists (USpawn Σ x); split; [rewrite Hlq in Hin1; exact Hin1 | exact Hin].
      - pose proof IH as IHx.
        destruct IH as (f1 & A & w & fx & pre & H1' & Hl1 & Hx & _ & _ & _ & Hl).
        rewrite H1 in H1'; injection H1' as <-.
        destruct (intact_nd γ ls x Hrun IHx) as (f' & H1' & Hd1); rewrite H1 in H1'; injection H1' as <-.
        pose proof (target_active x f A w Hc H1 Hl1 Hd1) as Ht1.
        destruct (target_some Σ prog γ1 x w Ht1) as (f' & H1' & _ & Hr1); rewrite H1 in H1'; injection H1' as <-.
        pose proof (cone_prov Σ prog γ1 n x f k b Hc H1 Hk Hb) as Hco.
        destruct (UpA _ Hco) as (fo1 & Ao & wo & Ho1 & Hlo).
        assert (Hv : visible Σ γ1 k = Some (pid b)) by (unfold visible; rewrite Hb, Ho1, Hlo; reflexivity).
        pose proof (resolve_in Σ γ1 _ w k (pid b) Hr1 Hk Hv) as Hkw.
        destruct (wf_view _ _ _ _ W x fx k (pid b) Hx ltac:(rewrite Hl; exact Hkw)) as (b' & Hb' & Ep & _).
        pose proof (r_po _ _ _ _ _ R k b b' Hb Hb' Ep) as Eo.
        destruct (wf_bind _ _ _ _ W k b' Hb') as (fo & Ho & _ & _ & Hin).
        destruct (wf_bind _ _ _ _ W1 k b Hb) as (fo1' & Ho1' & _ & _ & Hin1).
        rewrite Ho1 in Ho1'; injection Ho1' as <-.
        rewrite Eo in Ho; apply (end_intact K_eq_dec Σ prog γ1 γ (owner b) fo1 Ao wo fo R ST Ho1 Hlo Ho).
        exists (UProv Σ k (pid b)); split; [rewrite Hlo in Hin1; exact Hin1 | rewrite <- Ep; exact Hin].
    Qed.

    (** The child there at a quiet end: the delivery was upstream-settled. *)
    Lemma up_of_end (γ : State) ls : run γ1 ls = Some γ -> quiet K_eq_dec Σ prog γ ->
      (exists fm, fibers γ (next γ0) = Some fm) -> Up.
    Proof.
      intros H Q Hm.
      pose proof (rinv_run K_eq_dec Σ prog γ0 γ1 n i SI0 HR γ1 γ ls (rinv_1 K_eq_dec Σ prog γ0 γ1 n i SI0 HR) H) as R.
      pose proof (r_s _ _ _ _ _ R) as T.
      pose proof (quiet_settled K_eq_dec Σ prog HwfA γ
                    (tw_wf K_eq_dec Σ prog γ T) (tw_inv2 K_eq_dec Σ prog γ T) Q) as ST.
      apply (proj2 up_iff); intros x Hc.
      exact (intact_nd γ ls x H (all_intact_A γ ls H ST Hm x Hc)).
    Qed.

    (** ** Theorem B with the cone only Active

        At a quiet end the child is there exactly when the delivery was
        upstream-settled and no label hit the cone or the child. *)
    Theorem react_survival_active (γ : State) ls :
      run γ1 ls = Some γ -> quiet K_eq_dec Σ prog γ ->
      (exists fm, fibers γ (next γ0) = Some fm) <-> Up /\ (forall ℓ, In ℓ ls -> ~ Hit ℓ).
    Proof.
      intros H Q; split.
      - intros Hm; pose proof (up_of_end γ ls H Q Hm) as Up.
        split; [exact Up | exact (hit_loses K_eq_dec Σ prog HwfA γ0 γ1 n i SI0 HR Up γ ls H Q Hm)].
      - intros [Up NH]; destruct (survive_no_hit K_eq_dec Σ prog γ0 γ1 n i SI0 HR Up γ ls H NH)
          as [(fm & Hm & _) _]; eauto.
    Qed.

    (** A member disposed at delivery: the child is gone at every quiet
        end, whatever the labels. *)
    Corollary disposed_loses x f (γ : State) ls :
      Cone x -> fibers γ1 x = Some f -> disposed f = true ->
      run γ1 ls = Some γ -> quiet K_eq_dec Σ prog γ -> fibers γ (next γ0) = None.
    Proof.
      intros Hc Hx Hd H Q; destruct (fibers γ (next γ0)) as [fm|] eqn:Hm; [|reflexivity]; exfalso.
      destruct (proj1 (react_survival_active γ ls H Q) (ex_intro _ fm Hm)) as [Up _].
      destruct (proj1 up_iff Up x Hc) as (f' & Hx' & Hd'); congruence.
    Qed.
  End Cone.
End ReactActive.

(** From any state reachable from [init], by any labels. *)
Corollary react_survival_active_reach {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
  (Σ : Service) {C : Type} (prog : C -> @Component K Σ C)
  (HwfA : well_founded (fun c' c : C => Above Σ prog c c'))
  (pre : list (@Label C)) (γ0 γ1 : State Σ) n i :
  run_labels K_eq_dec Σ prog (@init K Σ C) pre = Some γ0 ->
  forall (HR : step K_eq_dec Σ prog γ0 (OReact n i) = Some γ1),
  (forall x, Cone Σ prog γ1 n x -> exists f acc w, fibers Σ γ1 x = Some f /\ life Σ f = Active Σ acc w) ->
  forall (γ : State Σ) ls,
  run_labels K_eq_dec Σ prog γ1 ls = Some γ -> quiet K_eq_dec Σ prog γ ->
  (exists fm, fibers Σ γ (next Σ γ0) = Some fm) <->
  Up Σ prog γ1 n /\ (forall ℓ, In ℓ ls -> ~ Hit Σ prog γ0 γ1 n ℓ).
Proof.
  intros Hpre HR UpA γ ls H Q.
  exact (react_survival_active K_eq_dec Σ prog HwfA γ0 γ1 n i
           (tinvw_reachable K_eq_dec Σ prog pre γ0 Hpre) HR UpA γ ls H Q).
Qed.
