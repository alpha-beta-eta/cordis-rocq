(** * Publication under local rewind (docs/extensions/PUBLISH.md, stage P2)

    What a fiber has published ([Ext/Publish.v]) depends on the core state
    only, not on the phases of [Ext/Rewind.v].

    - [pub_estep]: an extended step changes what [m] has published only if
      it is a core commit of [m] or [m] was Active and leaves. Stopping a
      rewind, resuming, going deeper and giving up change nothing; the
      contributions a rewind keeps are hidden until the fiber commits again.
    - [Stalled]: nothing is left to do but voluntary give-ups. A waiting
      fiber may always give up, so "no step applies" would never hold with
      a fiber waiting. [stalled_wait] reads it off: a waiting fiber's view
      is current and its full set of dependencies does not resolve;
      [stalled_intro] is the converse, used on concrete states.
    - [rewind_published]: [Rewind.rewind_confluence] without its premise
      [AllRun]. An extended run that ends stalled, with fibers perhaps
      still waiting, and a run of full reloads that ends quiet have the
      same fibers, components, activity and key owners, and on each key the
      published operations of the first give the state the second ends
      with, up to ≃. The raw states may differ: the waiting fibers still
      hold what they kept (Examples/RewindGoneEx.v).

    Proof. Every waiting fiber is made to give up, undo and unload
    ([wind_all]). That changes only its own record and the binding states,
    never a provision, an owner or a log ([Wound]), and no such fiber was
    Active, so nobody's target and nothing published changes ([wd_visible],
    [wd_pub]). A stalled state wound up this way is quiet
    ([stalled_quiet]): the one thing that could wake a fiber is an undo a
    waiting fiber was holding back, and a waiting fiber with a current view
    relies on Active owners only ([st_held]). Then [rewind_confluence]
    applies to the wound-up state. *)

From Stdlib Require Import List PeanoNat Bool Lia Permutation.
From Stdlib Require Import Sorting.Sorted.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Recovery
  Progress Termination Confluence StateInv Episode Compose.
From Cordis Require Import Ext.Rewind Ext.Publish.
Import ListNotations.

Section PublishRewind.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation Ph := (@Ph K C).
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
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation target := (target Σ prog).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation pub := (pub Σ).

  Variable drop : C -> list K -> C.
  Hypothesis Hdeps : forall c ks, cdeps (drop c ks) = kdrop K_eq_dec ks (cdeps c).
  Hypothesis Hprovs : forall c ks, cprovs (drop c ks) = cprovs c.
  Hypothesis Hbody : forall c ks, cbody (drop c ks) = cbody c.
  Local Notation EStep := (EStep K_eq_dec Σ prog drop).
  Local Notation ERun := (ERun K_eq_dec Σ prog drop).
  Local Notation PhI := (PhI Σ prog drop).

  (** ** Rewinding never changes what is published, except by leaving *)
  Lemma pub_set_fiber (γ : State) n f f' m :
    fibers γ n = Some f -> pubf Σ f' = pubf Σ f -> pub (set_fiber Σ γ n f') m = pub γ m.
  Proof.
    intros Hn E; unfold Publish.pub; cbn; unfold fupd; destruct (Nat.eqb_spec m n) as [->|]; [|reflexivity].
    rewrite Hn; exact E.
  Qed.

  (** What an extended step does to the publication of [m]: nothing, unless
      it is the core commit of [m], or [m] was Active and leaves (as a
      rewind that starts from an Active fiber does). *)
  Theorem pub_estep b (γ γ' : State) (ph ph' : Ph) m :
    WF γ -> EStep b γ ph γ' ph' ->
    pub γ' m = pub γ m \/
    (exists ℓ, step γ ℓ = Some γ' /\ (commits Σ γ ℓ m \/ (exists f, fibers γ m = Some f /\ is_active Σ (life f) = true) /\ pub γ' m = [])).
  Proof.
    intros W H.
    assert (Core : forall ℓ, step γ ℓ = Some γ' -> pub γ' m = pub γ m \/
      (exists ℓ, step γ ℓ = Some γ' /\ (commits Σ γ ℓ m \/ (exists f, fibers γ m = Some f /\ is_active Σ (life f) = true) /\ pub γ' m = []))).
    { intros ℓ Hs; destruct (pub_step K_eq_dec Σ prog γ γ' ℓ m W Hs) as [E|[Hc|Hl]]; [left; exact E | right; eauto|].
      pose proof (leave_hides K_eq_dec Σ prog γ γ' ℓ m Hl Hs) as E0.
      destruct (fibers γ m) as [f|] eqn:Hm.
      - destruct (is_active Σ (life f)) eqn:Ha; [right; exists ℓ; split; [exact Hs|]; right; split; [eauto|exact E0]|].
        left; rewrite E0; unfold Publish.pub, pubf; rewrite Hm; destruct (life f); try reflexivity; discriminate.
      - left; rewrite E0; unfold Publish.pub; rewrite Hm; reflexivity. }
    destruct H as [γ ph n ℓ γ' Hp Hin H|γ ph ℓ γ' _ Ho H|γ ph n f ks γ' Hn Hp Hpar Hpv [H|H]
                  |γ ph n γ' Hp H|γ ph n ks γ' Hp H|γ ph n f ks acc w P Hn Hp Hl HKp Htr
                  |γ ph n f c ks P acc w t Hn Hp Hl Hd Hr Hw|γ ph n c ks γ' Hp [H|H]
                  |γ ph n f c ks ks' acc w P Hn Hp Hc Hl HKp Hne Hnew Htr|γ ph n c γ1 f1 Hp H H1|γ ph n ks γ' Hp H];
      try (exact (Core _ H)).
    - left; apply (pub_set_fiber γ n f); [exact Hn|]; unfold pubf; rewrite Hl; reflexivity.
    - left; apply (pub_set_fiber γ n f); [exact Hn|]; unfold pubf; rewrite Hl; reflexivity.
    - left; apply (pub_set_fiber γ n f); [exact Hn|]; unfold pubf; rewrite Hl; reflexivity.
    - left; etransitivity; [apply (pub_set_fiber γ1 n f1); [exact H1 | reflexivity]|].
      destruct (pub_step K_eq_dec Σ prog γ γ1 _ m W H) as [E|[[Hc _]|[Hc|Hc]]]; [exact E|discriminate..].
  Qed.

  (** ** Stalled states: only voluntary give-ups are left

      A waiting fiber can always give up, so an extended run with a waiting
      fiber is never stuck. [Stalled]: the only extended steps left are
      [es_give]s of waiting fibers, and each waiting fiber's target is
      still its view ([LDivert] is off), so nothing makes it give up. *)
  Definition Stalled (γ : State) (ph : Ph) : Prop :=
    (forall γ' ph', EStep false γ ph γ' ph' ->
       exists n c ks, ph n = PWait c ks /\ ph' n = PGive c) /\
    (forall n c ks, ph n = PWait c ks -> step γ (LDivert n) = None).

  (** Reading it off a state: every fiber is running with no core step
      enabled, or waits on a current view while its full set of
      dependencies does not resolve. *)
  Lemma stalled_intro (γ : State) ph :
    (forall n, (ph n = PRun /\ forall ℓ, In ℓ (lifecycle_labels n) -> step γ ℓ = None) \/
       (exists c ks, ph n = PWait c ks /\ step γ (LDivert n) = None /\ resolve Σ γ (cdeps c) = None)) ->
    Stalled γ ph.
  Proof.
    intros H; split.
    - intros γ' ph' HE.
      destruct HE as [γ ph n ℓ γ' Hp Hin Hs|γ ph ℓ γ' Hf Ho Hs|γ ph n f ks γ' Hn Hp Hpar Hpv Hs
                    |γ ph n γ' Hp Hs|γ ph n ks γ' Hp Hs|γ ph n f ks acc w P Hn Hp Hl HKp Htr
                    |γ ph n f c ks P acc w t Hn Hp Hl Hd Hr Hw|γ ph n c ks γ' Hp Hs
                    |γ ph n f c ks ks' acc w P Hn Hp Hc Hl HKp Hne Hnew Htr|γ ph n c γ1 f1 Hp Hs H1|γ ph n ks γ' Hp Hs];
        try discriminate.
      7: { exists n, c, ks; split; [exact Hp | apply phset_eq]. }
      all: exfalso; destruct (H n) as [[Hq Hx]|(c1 & ks1 & Hq & Hx & Hy)]; try congruence.
      + rewrite (Hx ℓ Hin) in Hs; discriminate.
      + rewrite (Hx (LDivert n)), (Hx (LLeave n)) in Hs by (cbn; tauto); destruct Hs; discriminate.
      + destruct Hp as [[? Hp]|[? Hp]]; congruence.
      + destruct Hp as [[? Hp]|[? Hp]]; congruence.
    - intros n c ks Hp; destruct (H n) as [[Hq _]|(c1 & ks1 & _ & Hx & _)]; [congruence | exact Hx].
  Qed.

  Definition Waits (x : @Phase K C) : bool := match x with PWait _ _ => true | _ => false end.

  Lemma visible_meta (γ γ' : State) k :
    option_map (fun b => (pid b, owner b)) (binds γ' k) = option_map (fun b => (pid b, owner b)) (binds γ k) ->
    (forall b, binds γ k = Some b ->
       option_map (fun f => is_active Σ (life f)) (fibers γ' (owner b)) =
       option_map (fun f => is_active Σ (life f)) (fibers γ (owner b))) ->
    visible Σ γ' k = visible Σ γ k.
  Proof.
    unfold visible; destruct (binds γ k) as [b|], (binds γ' k) as [b'|]; cbn; try discriminate; auto.
    intros [= E1 E2] H; specialize (H b eq_refl); rewrite E1, E2.
    destruct (fibers γ (owner b)), (fibers γ' (owner b)); cbn in H; try discriminate; auto.
    injection H as ->; reflexivity.
  Qed.

  Lemma resolve_ext (γ γ' : State) ks : (forall k, visible Σ γ' k = visible Σ γ k) -> resolve Σ γ' ks = resolve Σ γ ks.
  Proof. intros E; induction ks as [|k ks IH]; cbn; [reflexivity|]; rewrite E, IH; reflexivity. Qed.

  Lemma resolve_kdrop (γ : State) ks l t :
    resolve Σ γ l = Some t -> resolve Σ γ (kdrop K_eq_dec ks l) = Some (wdrop K_eq_dec ks t).
  Proof.
    revert t; induction l as [|k l IH]; intros t; cbn; [intros [= <-]; reflexivity|].
    destruct (visible Σ γ k) as [p|] eqn:Hv; [|discriminate].
    destruct (resolve Σ γ l) as [w|]; [|discriminate]; intros [= <-]; cbn.
    specialize (IH w eq_refl); unfold kdrop, wdrop in *.
    destruct (kmem K_eq_dec k ks); cbn; [exact IH|]; rewrite Hv, IH; reflexivity.
  Qed.

  (** What is left of a waiting fiber's dependencies in a stalled state. *)
  Lemma stalled_wait (γ : State) ph n c ks :
    PhI γ ph -> Stalled γ ph -> ph n = PWait c ks ->
    exists f, fibers γ n = Some f /\ disposed f = false /\ parent f = None /\
      target γ n = Some (view_of Σ (life f)) /\ resolve Σ γ (cdeps c) = None.
  Proof.
    intros PI [S1 S2] Hp; pose proof (ph_f _ _ _ _ _ PI n) as F; rewrite Hp in F.
    destruct F as (f & P & acc & w & Hn & Hpar & _ & Hc & Hl & _).
    pose proof (S2 n c ks Hp) as Hd; cbn in Hd; rewrite Hn, Hl in Hd; unfold target_is in Hd.
    destruct (target γ n) as [w'|] eqn:Ht; [|discriminate].
    destruct (view_eq_dec _ w w') as [<-|]; [|discriminate].
    assert (Hdf : disposed f = false).
    { unfold Calculus.target in Ht; rewrite Hn in Ht; destruct (disposed f); [discriminate|reflexivity]. }
    exists f; rewrite Hl; do 4 (split; [assumption || reflexivity|]).
    destruct (resolve Σ γ (cdeps c)) as [t|] eqn:Hr; [exfalso|reflexivity].
    assert (Hw : wdrop K_eq_dec ks t = w).
    { unfold Calculus.target in Ht; rewrite Hn, Hdf, Hc, Hdeps, (resolve_kdrop γ ks _ t Hr) in Ht.
      injection Ht as Ht; exact Ht. }
    destruct (S1 _ _ (es_resume K_eq_dec Σ prog drop false γ ph n f c ks P acc w t Hn Hp Hl Hdf Hr Hw))
      as (n' & c' & ks' & Hp' & Hq); unfold phset in Hq.
    destruct (Nat.eqb n' n); congruence.
  Qed.

  (** ** Winding up: every waiting fiber gives up, undoes and unloads *)

  (** Same logs, and each binding keeps its provision and owner. *)
  Definition Meta (γ γ' : State) : Prop :=
    next γ' = next γ /\ oplog γ' = oplog γ /\ inilog γ' = inilog γ /\
    forall k, option_map (fun b => (pid b, owner b)) (binds γ' k) = option_map (fun b => (pid b, owner b)) (binds γ k).

  Lemma meta_refl γ : Meta γ γ.
  Proof. repeat split. Qed.
  Lemma meta_trans γ1 γ2 γ3 : Meta γ1 γ2 -> Meta γ2 γ3 -> Meta γ1 γ3.
  Proof. intros (A & B & D & E) (A' & B' & D' & E'); repeat split; try congruence; intros k; rewrite E'; apply E. Qed.

  Lemma wind_undo (ph : Ph) n c acc w z : forall (γ : State) f,
    ph n = PGive c -> fibers γ n = Some f -> life f = Unloading Σ acc w z -> NoSp Σ acc -> NoUP Σ acc ->
    exists γ', ERun false γ ph γ' ph /\ Meta γ γ' /\ (forall m, m <> n -> fibers γ' m = fibers γ m) /\
      fibers γ' n = Some (mkFiber Σ (fcomp f) (parent f) (disposed f) (Unloading Σ [] w z)).
  Proof.
    induction acc as [|u acc IH]; intros γ f Hp Hn Hl NS NP.
    - exists γ; split; [constructor|]; split; [apply meta_refl|]; split; [reflexivity|].
      rewrite Hn; destruct f as [c1 p1 d1 l1]; cbn in Hl; subst l1; reflexivity.
    - destruct u as [k p t g|k p|m];
        [| exfalso; exact (NP k p (or_introl eq_refl)) | exfalso; exact (NS m (or_introl eq_refl))].
      assert (H1 : exists γ1, step γ (LUndo n) = Some γ1 /\ Meta γ γ1 /\ (forall m, m <> n -> fibers γ1 m = fibers γ m) /\
        fibers γ1 n = Some (mkFiber Σ (fcomp f) (parent f) (disposed f) (Unloading Σ acc w z))).
      { cbn [Calculus.step]; rewrite Hn, Hl, (held_noprov Σ γ n _ NP); unfold undo_step.
        assert (Fr : forall γ0, fibers γ0 = fibers γ -> Meta γ γ0 ->
          exists γ1, Some (set_life Σ γ0 n f (Unloading Σ acc w z)) = Some γ1 /\ Meta γ γ1 /\
            (forall m, m <> n -> fibers γ1 m = fibers γ m) /\
            fibers γ1 n = Some (mkFiber Σ (fcomp f) (parent f) (disposed f) (Unloading Σ acc w z))).
        { intros γ0 E M; eexists; split; [reflexivity|]; split; [exact M|]; split.
          - intros m Hm; rewrite fibers_set_life, E; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity.
          - rewrite fibers_set_life, Nat.eqb_refl; reflexivity. }
        destruct (binds γ k) as [b|] eqn:Hb; [destruct (Nat.eqb (pid b) p)|]; apply Fr; try reflexivity; try apply meta_refl.
        repeat split; intros k'; cbn; unfold bupd, keqb; destruct (K_eq_dec k' k) as [->|]; [rewrite Hb|]; reflexivity. }
      destruct H1 as (γ1 & Hs & M1 & F1 & N1).
      destruct (IH γ1 _ Hp N1 eq_refl (fun m Hm => NS m (or_intror Hm)) (fun k' p' Hm => NP k' p' (or_intror Hm)))
        as (γ' & R & M & F & N').
      exists γ'; split; [|split; [exact (meta_trans _ _ _ M1 M)|split; [|exact N']]].
      + eapply er_cons; [|exact R]; apply (es_undo _ _ _ _ _ γ ph n); [right; eauto | exact Hs].
      + intros m Hm; rewrite (F m Hm); exact (F1 m Hm).
  Qed.

  (** The fiber a wound-up waiter ends as. *)
  Definition idle (c : C) (f : Fiber) : Fiber := mkFiber Σ c None (disposed f) (Inactive Σ None).

  Lemma wind_one (γ : State) ph n c ks :
    PhI γ ph -> ph n = PWait c ks ->
    exists γ' ph' f, ERun false γ ph γ' ph' /\ Meta γ γ' /\ fibers γ n = Some f /\
      fibers γ' n = Some (idle c f) /\ ph' n = PRun /\
      (forall m, m <> n -> fibers γ' m = fibers γ m /\ ph' m = ph m).
  Proof.
    intros PI Hp; pose proof (ph_f _ _ _ _ _ PI n) as F; rewrite Hp in F.
    destruct F as (f & P & acc & w & Hn & Hpar & (_ & NU & _) & Hc & Hl & Hns).
    assert (Hs : step γ (ORestart n) = Some (set_life Σ γ n f (Unloading Σ acc w None)) \/
                 step γ (LDivert n) = Some (set_life Σ γ n f (Unloading Σ acc w None))).
    { destruct (disposed f) eqn:Hd; [right|left]; cbn [Calculus.step]; rewrite Hn; [|rewrite Hd]; rewrite Hl;
        [|reflexivity].
      unfold Calculus.target_is, Calculus.target; rewrite Hn, Hd; reflexivity. }
    pose proof (es_give K_eq_dec Σ prog drop false γ ph n c ks _ Hp Hs) as S1.
    set (γ1 := set_life Σ γ n f (Unloading Σ acc w None)) in *.
    set (ph1 := phset ph n (PGive c)) in *.
    assert (Hp1 : ph1 n = PGive c) by apply phset_eq.
    destruct (wind_undo ph1 n c acc w None γ1 (mkFiber Σ (fcomp f) (parent f) (disposed f) (Unloading Σ acc w None)) Hp1)
      as (γ2 & R & M & F & N2); auto.
    { unfold γ1; rewrite fibers_set_life, Nat.eqb_refl; reflexivity. }
    cbn in N2.
    assert (Hu : step γ2 (LUnloaded n) = Some (set_life Σ γ2 n (mkFiber Σ (fcomp f) (parent f) (disposed f) (Unloading Σ [] w None)) (Inactive Σ None))).
    { cbn [Calculus.step]; rewrite N2; reflexivity. }
    eexists _, (phset ph1 n PRun), f; split; [|split; [|split; [exact Hn|split; [|split; [apply phset_eq|]]]]].
    - eapply er_cons; [exact S1|]; eapply erun_app; [exact R|]; eapply er_cons; [|apply er_nil].
      eapply es_unloaded; [exact Hp1 | exact Hu | rewrite fibers_set_life, Nat.eqb_refl; reflexivity].
    - exact M.
    - cbn; unfold fupd; rewrite Nat.eqb_refl; unfold idle; rewrite Hpar; reflexivity.
    - intros m Hm; split.
      + cbn; unfold fupd; pose proof (proj2 (Nat.eqb_neq m n) Hm) as E; rewrite !E, (F m Hm).
        unfold γ1; rewrite fibers_set_life, E; reflexivity.
      + unfold ph1; rewrite !phset_ne by exact Hm; reflexivity.
  Qed.

  Definition Wound (γ : State) (ph : Ph) (γ' : State) (ph' : Ph) : Prop :=
    Meta γ γ' /\ forall m,
      (fibers γ' m = fibers γ m /\ ph' m = ph m) \/
      (exists c ks f, ph m = PWait c ks /\ fibers γ m = Some f /\ fibers γ' m = Some (idle c f) /\ ph' m = PRun).

  Lemma wind_list L : forall (γ : State) ph, WF γ -> PhI γ ph ->
    exists γ' ph', ERun false γ ph γ' ph' /\ Wound γ ph γ' ph' /\ forall m, In m L -> Waits (ph' m) = false.
  Proof.
    induction L as [|n L IH]; intros γ ph W PI.
    - exists γ, ph; split; [constructor|]; split; [split; [apply meta_refl | auto] | intros m []].
    - destruct (IH γ ph W PI) as (γ1 & ph1 & R1 & [M1 W1] & A1).
      destruct (ext_wf_run K_eq_dec Σ prog drop Hdeps Hprovs Hbody false γ ph γ1 ph1 W PI R1) as [WF1 PI1].
      destruct (ph1 n) as [|ks|c ks|c] eqn:Hp.
      3: { destruct (wind_one γ1 ph1 n c ks PI1 Hp) as (γ2 & ph2 & f & R2 & M2 & N1 & N2 & P2 & F2).
           exists γ2, ph2; split; [eapply erun_app; eassumption|]; split; [split; [exact (meta_trans _ _ _ M1 M2)|]|].
           - intros m; destruct (Nat.eq_dec m n) as [->|Hm].
             + right; destruct (W1 n) as [[E1 E2]|(c' & ks' & f' & _ & _ & _ & E)]; [|congruence].
               exists c, ks, f; repeat split; congruence.
             + destruct (F2 m Hm) as [E1 E2]; rewrite E1, E2; apply W1.
           - intros m [<-|Hm]; [rewrite P2; reflexivity|].
             destruct (Nat.eq_dec m n) as [->|Hne]; [rewrite P2; reflexivity|].
             rewrite (proj2 (F2 m Hne)); exact (A1 m Hm). }
      all: exists γ1, ph1; split; [exact R1|]; split; [split; [exact M1|exact W1]|];
        intros m [<-|Hm]; [rewrite Hp; reflexivity | exact (A1 m Hm)].
  Qed.

  Lemma wind_all (γ : State) ph : WF γ -> PhI γ ph ->
    exists γ' ph', ERun false γ ph γ' ph' /\ Wound γ ph γ' ph' /\ forall m, Waits (ph' m) = false.
  Proof.
    intros W PI; destruct (wind_list (seq 0 (next γ)) γ ph W PI) as (γ' & ph' & R & [M Wd] & A).
    exists γ', ph'; split; [exact R|]; split; [split; assumption|].
    intros m; destruct (fibers γ m) as [f|] eqn:Hm.
    - apply A, in_seq; pose proof (wf_names _ _ _ _ W m f Hm); lia.
    - destruct (Wd m) as [[_ ->]|(c & ks & f & _ & E & _)]; [|congruence].
      rewrite (ph_none _ _ _ _ _ PI m Hm); reflexivity.
  Qed.

  (** ** Winding up publishes nothing and wakes nobody *)
  Section WoundFacts.
    Variables (γ γ' : State) (ph ph' : Ph).
    Hypothesis PI : PhI γ ph.
    Hypothesis Wd : Wound γ ph γ' ph'.

    Lemma wd_fiber m : (fibers γ' m = fibers γ m) \/
      (exists c ks f, ph m = PWait c ks /\ fibers γ m = Some f /\ fibers γ' m = Some (idle c f) /\
         parent f = None /\ is_active Σ (life f) = false).
    Proof.
      destruct (proj2 Wd m) as [[E _]|(c & ks & f & Hp & Hm & Hm' & _)]; [left; exact E|right].
      pose proof (ph_f _ _ _ _ _ PI m) as F; rewrite Hp in F.
      destruct F as (f1 & P & acc & w & E & Hpar & _ & _ & Hl & _); rewrite Hm in E; injection E as <-.
      exists c, ks, f; rewrite Hl; auto 6.
    Qed.

    Lemma wd_pub m : pub γ' m = pub γ m.
    Proof.
      unfold Publish.pub; destruct (wd_fiber m) as [->|(c & ks & f & _ & -> & -> & _ & Ha)]; [reflexivity|].
      unfold pubf; cbn; destruct (life f); try reflexivity; discriminate.
    Qed.

    Lemma wd_visible k : visible Σ γ' k = visible Σ γ k.
    Proof.
      apply visible_meta; [apply (proj2 (proj2 (proj2 (proj1 Wd))))|]; intros b _.
      destruct (wd_fiber (owner b)) as [->|(c & ks & f & _ & -> & -> & _ & Ha)]; [reflexivity|].
      cbn; rewrite Ha; reflexivity.
    Qed.

    Lemma wd_pubstate k b b' s : pid b' = pid b -> PubState K_eq_dec Σ γ' k b' s <-> PubState K_eq_dec Σ γ k b s.
    Proof.
      intros Ep; destruct Wd as [(E1 & E2 & E3 & _) _].
      assert (EI : items K_eq_dec Σ γ' k (pid b) (pub γ') = items K_eq_dec Σ γ k (pid b) (pub γ)).
      { unfold items, names; rewrite E1; apply flat_map_ext; intros m; rewrite wd_pub.
        apply flat_map_ext; intros x; unfold itm_opt, itm_op; rewrite E2; reflexivity. }
      unfold PubState; rewrite Ep, E3, EI; reflexivity.
    Qed.
  End WoundFacts.

  (** ** A stalled state, wound up, is quiet *)
  Lemma resolve_in (γ : State) l w k p : resolve Σ γ l = Some w -> In (k, p) w -> visible Σ γ k = Some p.
  Proof.
    revert w; induction l as [|k0 l IH]; intros w; cbn; [intros [= <-] []|].
    destruct (visible Σ γ k0) as [p0|] eqn:Hv; [|discriminate].
    destruct (resolve Σ γ l) as [w0|]; [|discriminate]; intros [= <-] [[= <- <-]|Hin]; [exact Hv|eauto].
  Qed.

  Section Quiet.
    Variables (γ γ' : State) (ph ph' : Ph).
    Hypothesis W : WF γ.
    Hypothesis PU : PidUnique Σ γ.
    Hypothesis PI : PhI γ ph.
    Hypothesis St : Stalled γ ph.
    Hypothesis Wd : Wound γ ph γ' ph'.
    Hypothesis NW : forall m, Waits (ph' m) = false.

    Lemma st_target m : fibers γ' m = fibers γ m -> target γ' m = target γ m.
    Proof.
      intros E; unfold Calculus.target; rewrite E; destruct (fibers γ m) as [f|]; [|reflexivity].
      destruct (disposed f); [reflexivity|]; apply resolve_ext, (wd_visible γ γ' ph ph' PI Wd).
    Qed.

    (** A fiber that does not wait has no core step in [γ]. *)
    Lemma st_none m ℓ : Waits (ph m) = false -> In ℓ (lifecycle_labels m) -> step γ ℓ = None.
    Proof.
      intros Hw Hin; destruct (step γ ℓ) as [γ1|] eqn:Hs; [exfalso|reflexivity].
      assert (No : forall γ1 ph1, EStep false γ ph γ1 ph1 -> (forall n c, ph1 n = PGive c -> ph n = PGive c) -> False).
      { intros γa pha HE Hg; destruct (proj1 St γa pha HE) as (n & c & ks & E1 & E2).
        rewrite (Hg n c E2) in E1; discriminate. }
      assert (Rn : forall x n c, x = PRun -> phset ph m x n = PGive c -> ph n = PGive c).
      { intros x n c ->; unfold phset; destruct (Nat.eqb n m); [discriminate|auto]. }
      pose proof (ph_f _ _ _ _ _ PI m) as F.
      destruct (ph m) as [|ks|c ks|c] eqn:Hp; cbn in F, Hw; try discriminate Hw.
      - exact (No γ1 ph (es_run K_eq_dec Σ prog drop false γ ph m ℓ γ1 Hp Hin Hs) (fun _ _ H => H)).
      - destruct F as (f & acc & w & Hm & _ & _ & Hl).
        cbn in Hin; repeat (destruct Hin as [<-|Hin]); [| | | | | | | | destruct Hin];
          try (cbn [Calculus.step] in Hs; rewrite Hm, Hl in Hs; discriminate).
        + apply (No γ1 ph); [apply (es_undo _ _ _ _ _ γ ph m γ1); [left; eauto | exact Hs] | auto].
        + apply (No γ1 ph); [exact (es_retire K_eq_dec Σ prog drop false γ ph m ks γ1 Hp Hs) | auto].
        + apply (No _ _ (es_rew_unloaded K_eq_dec Σ prog drop false γ ph m ks γ1 Hp Hs)); eauto.
      - destruct F as (f & ks & acc & w & z & Hm & _ & Hc & Hl & Hns & _ & NU).
        destruct acc as [|u acc].
        + assert (Hu : step γ (LUnloaded m) = Some (set_life Σ γ m f (Inactive Σ z)))
            by (cbn [Calculus.step]; rewrite Hm, Hl; reflexivity).
          eapply No; [eapply (es_unloaded K_eq_dec Σ prog drop false γ ph m c); [exact Hp | exact Hu|]|].
          * rewrite fibers_set_life, Nat.eqb_refl; reflexivity.
          * eauto.
        + assert (Hu : exists γ2, step γ (LUndo m) = Some γ2).
          { cbn [Calculus.step]; rewrite Hm, Hl, (held_noprov Σ γ m _ NU); unfold undo_step.
            destruct u as [k p t g|k p|x].
            - destruct (binds γ k) as [b|]; [destruct (Nat.eqb (pid b) p)|]; eauto.
            - exfalso; exact (NU k p (or_introl eq_refl)).
            - exfalso; exact (Hns x (or_introl eq_refl)). }
          destruct Hu as [γ2 Hu]; apply (No γ2 ph); [|auto].
          apply (es_undo _ _ _ _ _ γ ph m γ2); [right; eauto | exact Hu].
    Qed.

    (** A waiting fiber's view is current, so it relies on no fiber that is
        unloading: winding it up releases no undo. *)
    Lemma st_held m f acc w z : fibers γ m = Some f -> life f = Unloading Σ acc w z ->
      held Σ γ' m acc = held Σ γ m acc.
    Proof.
      intros Hm Hl; unfold held.
      assert (G : forall l, (forall u, In u l -> In u acc) ->
        existsb (fun u => match u with UProv _ _ p => relied Σ γ' m p | _ => false end) l =
        existsb (fun u => match u with UProv _ _ p => relied Σ γ m p | _ => false end) l).
      { induction l as [|u l IH]; intros Hs; [reflexivity|]; cbn; rewrite IH by (intros; apply Hs; right; assumption).
        f_equal; destruct u as [| k p |]; try reflexivity.
        assert (Hu : In (UProv Σ k p) acc) by (apply Hs; left; reflexivity).
        destruct (wf_uprov _ _ _ _ W m f k p Hm) as (b & Hb & Epb & Eo); [rewrite Hl; exact Hu|].
        unfold relied, names; rewrite (proj1 (proj1 Wd)).
        induction (seq 0 (next γ)) as [|x xs IHx]; [reflexivity|]; cbn; rewrite IHx; f_equal; f_equal.
        unfold resolves; destruct (wd_fiber γ γ' ph ph' PI Wd x) as [->|(c & ks & fx & Hp & Hx & Hx' & _)]; [reflexivity|].
        destruct (stalled_wait γ ph x c ks PI St Hp) as (fx' & Hx1 & Hd & _ & Ht & _).
        rewrite Hx in Hx1; injection Hx1 as <-.
        rewrite Hx, Hx'; cbn; symmetry; destruct (is_installed Σ (life fx)); [cbn|reflexivity].
        destruct (existsb _ (view_of Σ (life fx))) eqn:E; [exfalso|reflexivity].
        apply existsb_exists in E as ([k1 p1] & Hin & E1); apply Nat.eqb_eq in E1; cbn in E1; subst p1.
        unfold Calculus.target in Ht; rewrite Hx, Hd in Ht.
        pose proof (resolve_in γ _ _ k1 p Ht Hin) as Hv; unfold visible in Hv.
        destruct (binds γ k1) as [b1|] eqn:Hb1; [|discriminate].
        destruct (fibers γ (owner b1)) as [fo|] eqn:Ho; [|discriminate].
        destruct (is_active Σ (life fo)) eqn:Ha; [|discriminate]; injection Hv as Hv.
        assert (Ek : k1 = k) by (apply (PU k1 k b1 b Hb1 Hb); congruence); subst k1.
        rewrite Hb in Hb1; injection Hb1 as <-; rewrite Eo, Hm in Ho; injection Ho as <-.
        rewrite Hl in Ha; discriminate. }
      apply G; auto.
    Qed.

    Lemma st_child m : has_child Σ γ' m = has_child Σ γ m.
    Proof.
      unfold has_child, names; rewrite (proj1 (proj1 Wd)).
      induction (seq 0 (next γ)) as [|x xs IH]; [reflexivity|]; cbn; rewrite IH; f_equal.
      destruct (wd_fiber γ γ' ph ph' PI Wd x) as [->|(c & ks & f & _ & -> & -> & Hpar & _)]; [reflexivity|].
      rewrite Hpar; reflexivity.
    Qed.

    Theorem stalled_quiet : quiet K_eq_dec Σ prog γ'.
    Proof.
      intros m ℓ Hin.
      destruct (proj2 Wd m) as [[E Ep]|(c & ks & f & Hp & Hm & Hm' & _)].
      - pose proof (NW m) as Hw; rewrite Ep in Hw.
        pose proof (st_none m ℓ Hw Hin) as H; pose proof (st_target m E) as Et.
        cbn in Hin; repeat (destruct Hin as [<-|Hin]); [| | | | | | | | destruct Hin];
          cbn [Calculus.step] in H |- *; rewrite E;
          (destruct (fibers γ m) as [f|] eqn:Hm; [|reflexivity]);
          (destruct (life f) as [[e|]|P acc w|acc w|[|u acc] w z] eqn:Hl; try reflexivity; try discriminate H).
        + rewrite Et; destruct (target γ m); [discriminate | reflexivity].
        + assert (Em : may_step K_eq_dec Σ prog γ' m P w = may_step K_eq_dec Σ prog γ m P w).
          { unfold may_step, target_is; rewrite Et; reflexivity. }
          rewrite Em; destruct (may_step K_eq_dec Σ prog γ m P w); [discriminate | reflexivity].
        + unfold target_is in *; rewrite Et; destruct (target γ m); [destruct (view_eq_dec _ _ _)|]; auto; discriminate.
        + unfold target_is in *; rewrite Et; destruct (target γ m); [destruct (view_eq_dec _ _ _)|]; auto; discriminate.
        + rewrite (st_held m f (u :: acc) w z Hm Hl).
          destruct (held Σ γ m (u :: acc)) eqn:Hh; [reflexivity|].
          unfold undo_step in *; destruct u as [k p t g|k p|x].
          * exfalso; destruct (binds γ k) as [b|]; [destruct (Nat.eqb (pid b) p)|]; discriminate.
          * exfalso; unfold held in Hh; cbn in Hh; apply orb_false_iff in Hh as [Hh _]; rewrite Hh in H.
            destruct (binds γ k) as [b|]; [destruct (Nat.eqb (pid b) p)|]; discriminate.
          * destruct (fibers γ x) as [g|] eqn:Hx; [|discriminate].
            destruct (wd_fiber γ γ' ph ph' PI Wd x) as [->|(c & ks & g' & _ & _ & -> & _)]; [rewrite Hx|]; reflexivity.
        + destruct u as [k p t g|k p|x]; try reflexivity.
          rewrite (st_held m f _ w z Hm Hl).
          destruct (wd_fiber γ γ' ph ph' PI Wd x) as [->|(c & ks & g & _ & Hx & -> & _)].
          * destruct (fibers γ x) as [g|]; [|reflexivity]; destruct (_ || _); [reflexivity|discriminate].
          * rewrite Hx in H; cbn; destruct (_ || _); [reflexivity|discriminate].
        + rewrite st_child; destruct (disposed f && _); [discriminate|reflexivity].
        + rewrite st_child; destruct (disposed f && _); [discriminate|reflexivity].
      - destruct (stalled_wait γ ph m c ks PI St Hp) as (f1 & Hm1 & Hd & _ & _ & Hr).
        rewrite Hm in Hm1; injection Hm1 as <-.
        cbn in Hin; repeat (destruct Hin as [<-|Hin]); [| | | | | | | | destruct Hin];
          cbn [Calculus.step]; rewrite Hm'; try reflexivity; cbn.
        + unfold Calculus.target; rewrite Hm'; cbn; rewrite Hd.
          rewrite (resolve_ext γ γ' _ (wd_visible γ γ' ph ph' PI Wd)), Hr; reflexivity.
        + rewrite Hd; reflexivity.
    Qed.
  End Quiet.

  (** ** The published state after rewinds is that of full reloads *)
  Lemma wound_nofail γ ph γ' ph' : Wound γ ph γ' ph' -> NoFailed Σ γ -> NoFailed Σ γ'.
  Proof.
    intros [_ Wd] NF m f e Hm Hl; destruct (Wd m) as [[E _]|(c & ks & f0 & _ & _ & E & _)].
    - rewrite E in Hm; exact (NF m f e Hm Hl).
    - rewrite E in Hm; injection Hm as <-; discriminate.
  Qed.

  Section Main.
    Context (G : Op Σ -> Op Σ -> Prop) (HG0 : ConfHyps Σ G).
    Variable rank : C -> nat.
    Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
    Hypothesis NoSpawn : forall c c', ~ SpawnIn Σ c' (cbody c).
    Hypothesis Total : forall c k, In k (cprovs c) -> AllDoneProv Σ k (cbody c).
    Hypothesis HG : forall k a b, Recovery.CoPair Σ prog k a b -> G a b.

    (** An extended run that stops in a stalled state, some fibers perhaps
        still waiting for a dependency that never comes back, and a core
        run (full reloads only) that ends quiet, from the same start and
        both without failures: the same fibers with the same original
        components, the same ones Active, the same key owners, and on every
        key the published operations of the first run produce the state
        the second run ends with. *)
    Theorem rewind_published (γ0 γ1 γ2 : State) ph1 :
      PInv K_eq_dec Σ prog γ0 -> NoSpawnInv Σ γ0 ->
      ERun false γ0 (fun _ => PRun) γ1 ph1 -> Stalled γ1 ph1 ->
      LRun K_eq_dec Σ prog γ0 γ2 -> quiet K_eq_dec Σ prog γ2 ->
      NoFailed Σ γ1 -> NoFailed Σ γ2 ->
      (forall n, (exists f, fibers γ1 n = Some f) <-> (exists f, fibers γ2 n = Some f)) /\
      (forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
         orig Σ ph1 n f1 = fcomp f2 /\ is_active Σ (life f1) = is_active Σ (life f2)) /\
      (forall k, option_map owner (binds γ1 k) = option_map owner (binds γ2 k)) /\
      (forall k b1 b2, binds γ1 k = Some b1 -> binds γ2 k = Some b2 ->
         exists s1 s2, PubState K_eq_dec Σ γ1 k b1 s1 /\ PubState K_eq_dec Σ γ2 k b2 s2 /\
           st_eq s1 s2 /\ st_eq (bst Σ b2) s2).
    Proof.
      intros P0 NS0 R1 St R2 Q2 NF1 NF2.
      assert (C0 : CInv K_eq_dec Σ prog γ0)
        by exact (Build_CInv K_eq_dec Σ prog γ0 (c0_t _ _ _ _ (s_c _ _ _ _ (p_s _ _ _ _ P0)))
                    (c0_pi _ _ _ _ (s_c _ _ _ _ (p_s _ _ _ _ P0))) NS0).
      assert (Inv : forall γ ph, ERun false γ0 (fun _ => PRun) γ ph -> PInv K_eq_dec Σ prog γ /\ PhI γ ph).
      { intros γ ph R.
        destruct (ext_run K_eq_dec Σ prog drop Hdeps Hprovs Hbody rank Hrank NoSpawn Total
                    (wb_all _ (ch_wb _ _ HG0)) (ui_all _ (ch_ui _ _ HG0)) (ti_all _ (ch_ti _ _ HG0))
                    (fun k a b ta tb g Cab Ht Hy x Hx =>
                       ch_ri _ _ HG0 a b ta tb g (HG k a b Cab) Ht Hy x
                         (ServiceSeq.after_mono _ _ (fun b' => HG k a b') a ta x Hx))
                    (fun k a b ta tb Cab Ht => ch_com _ _ HG0 a b ta tb (HG k a b Cab) Ht)
                    γ0 γ ph C0 P0 R) as (_ & P & PI & _); auto. }
      assert (P2 : PInv K_eq_dec Σ prog γ2)
        by exact (proj1 (Inv γ2 _ (lrun_erun_ph K_eq_dec Σ prog drop γ0 γ2 (fun _ => PRun) (fun _ => eq_refl) R2))).
      destruct (Inv γ1 ph1 R1) as [P1 PI1].
      pose proof (c0_t _ _ _ _ (s_c _ _ _ _ (p_s _ _ _ _ P1))) as T1.
      destruct (wind_all γ1 ph1 (tw_wf _ _ _ _ T1) PI1) as (γw & phw & Rw & Wd & NW).
      pose proof (erun_app K_eq_dec Σ prog drop false _ _ _ _ _ _ R1 Rw) as R1w.
      destruct (Inv γw phw R1w) as [Pw PIw].
      pose proof (c0_t _ _ _ _ (s_c _ _ _ _ (p_s _ _ _ _ Pw))) as Tw.
      pose proof (stalled_quiet γ1 γw ph1 phw (tw_wf _ _ _ _ T1) (i2_pid _ _ _ (tw_inv2 _ _ _ _ T1)) PI1 St Wd NW) as Qw.
      pose proof (quiet_settled_r K_eq_dec Σ prog rank γw Hrank (tw_wf _ _ _ _ Tw) (tw_inv2 _ _ _ _ Tw) Qw) as Sw.
      assert (AR : AllRun phw).
      { intros m; pose proof (ph_f _ _ _ _ _ PIw m) as F; pose proof (NW m) as Hw.
        destruct (phw m) as [|ks|c ks|c]; [reflexivity| |discriminate|]; exfalso; cbn in F.
        - destruct F as (f & acc & w & Hm & _ & _ & Hl).
          pose proof (Sw m f Hm) as Sf; unfold settled_fiber in Sf; rewrite Hl in Sf; exact Sf.
        - destruct F as (f & ks & acc & w & z & Hm & _ & _ & Hl & _).
          pose proof (Sw m f Hm) as Sf; unfold settled_fiber in Sf; rewrite Hl in Sf; exact Sf. }
      destruct (rewind_confluence_hyps K_eq_dec Σ prog drop Hdeps Hprovs Hbody G HG0 rank Hrank NoSpawn Total HG
                  γ0 γw γ2 phw P0 NS0 R1w AR R2 Qw Q2 (wound_nofail _ _ _ _ Wd NF1) NF2) as (A & B & D & E).
      split; [|split; [|split]].
      - intros n; rewrite <- A; destruct (proj2 Wd n) as [[-> _]|(c & ks & f & _ & -> & -> & _)];
          [reflexivity | split; eauto].
      - intros n f1 f2 H1 H2; unfold orig.
        destruct (proj2 Wd n) as [[E1 E2]|(c & ks & f & Hp & Hf & Hw & _)].
        + rewrite <- E2, (AR n); cbn; apply (B n f1 f2); [rewrite E1; exact H1 | exact H2].
        + rewrite Hp; cbn; rewrite H1 in Hf; injection Hf as <-.
          destruct (B n _ f2 Hw H2) as [Ec Ea]; split; [exact Ec|].
          rewrite <- Ea; cbn.
          destruct (wd_fiber γ1 γw ph1 phw PI1 Wd n) as [Eq|(_ & _ & f' & _ & Hf' & _ & _ & Ha)].
          * rewrite Hw, H1 in Eq; injection Eq as Eq; rewrite <- Eq; reflexivity.
          * rewrite H1 in Hf'; injection Hf' as <-; exact Ha.
      - intros k; rewrite <- D; pose proof (proj2 (proj2 (proj2 (proj1 Wd))) k) as Ek.
        destruct (binds γ1 k), (binds γw k); cbn in *; try discriminate; [injection Ek as _ ->|]; reflexivity.
      - intros k b1 b2 H1 H2; pose proof (proj2 (proj2 (proj2 (proj1 Wd))) k) as Ek.
        rewrite H1 in Ek; destruct (binds γw k) as [bw|] eqn:Hbw; [|discriminate]; injection Ek as Ep _.
        destruct (published_settled K_eq_dec Σ prog γw k bw (sinv_sinvw _ _ _ _ (p_s _ _ _ _ Pw)) Sw Hbw) as (s1 & HP1 & E1).
        pose proof (c0_t _ _ _ _ (s_c _ _ _ _ (p_s _ _ _ _ P2))) as T2.
        pose proof (quiet_settled_r K_eq_dec Σ prog rank γ2 Hrank (tw_wf _ _ _ _ T2) (tw_inv2 _ _ _ _ T2) Q2) as S2.
        destruct (published_settled K_eq_dec Σ prog γ2 k b2 (sinv_sinvw _ _ _ _ (p_s _ _ _ _ P2)) S2 H2) as (s2 & HP2 & E2).
        exists s1, s2; split; [exact (proj1 (wd_pubstate γ1 γw ph1 phw PI1 Wd k b1 bw s1 Ep) HP1)|].
        split; [exact HP2|]; split; [|exact E2].
        pose proof (@st_eq_equiv Σ) as Eqv.
        transitivity (bst Σ bw); [symmetry; exact E1|].
        transitivity (bst Σ b2); [exact (E k bw b2 Hbw H2) | exact E2].
    Qed.
  End Main.
End PublishRewind.
