(** * Contribution keys under the recovery and confluence theorems
      (docs/extensions/CONTRIB.md, stage E6b)

    - Confluent tier: contribution keys meet [ConfHyps] for the relation
      [contrib_meet], which allows any two contributions and any two reads
      but not a contribution beside a read ([contrib_hyps]). The excluded
      pair is exactly the one [contribute_read_not_commute] rules out. A
      startup program that never reads a contribution key covers the
      relation ([covers_no_read]), whatever names it contributes: two
      fibers contributing the same name is no longer an obstacle.
    - The wider relation [vmeet] also lets a read [Read q x] meet a
      contribution it cannot see ([visible_to q x e = false]: another
      name, or a private name under another tag): resolution filters by
      visibility, so adding or withdrawing an invisible entry does not move
      the read ([vmeet_hyps]). It contains [contrib_meet] ([meet_vmeet])
      and the hygienic relation of [Ext/Hygiene.v]. [covers_vis] is the
      static check: at each key, no startup read sees an entry some
      component contributes there.
    - Revertible tier: [Recovery.v] asks revert-independence at every
      state, not only after the operation ran. Removing one copy of [e]
      from a state without [e] is not undone by adding it, so two equal
      contributions are not revert-independent at such states; the
      relation [contrib_rev] asks distinct entries ([contrib_revertible]).
      The recovery corollary does not go through it: contributions never
      fail, and [RecoveryAfter.summary_recovery_after] asks
      revert-independence only after the operation ran ([RevAfter], which
      [vmeet] has). So recovery holds under [Covers vmeet], equal entries
      from two fibers allowed ([contrib_recovery_perm]).
    - The corollaries read the summary theorems through [resolve]: two
      orchestrated runs that end quiet with no failure resolve every name
      alike on every key bound in both ([contrib_confluence]), and so does
      static assembly ([contrib_static]); after a fiber is gone, every
      name resolves as in the shadow execution without it
      ([contrib_recovery]). All three ask only [Covers vmeet]. *)

From Stdlib Require Import RelationClasses List PeanoNat Bool Permutation.
From Cordis Require Import Prelude Service ServiceSeq Calculus Recovery Compose
  Confluence SpawnConf Dynamic Summary RecoveryAfter Listeners Contrib.
Import ListNotations.

Section ContribConf.
  Context (Tag Name V : Type).
  Context (tag_eq_dec : forall x y : Tag, {x = y} + {x <> y}).
  Context (name_eq_dec : forall x y : Name, {x = y} + {x <> y}).
  Context (v_eq_dec : forall x y : V, {x = y} + {x <> y}).
  Context (public : Name -> bool) (prio : V -> nat).

  Local Notation CS := (Contrib Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).
  Local Notation Entry := (Entry Tag Name V).
  Local Notation edec := (entry_eq_dec Tag Name V tag_eq_dec name_eq_dec v_eq_dec).
  Local Notation rf := (remove_first Entry edec).
  Local Notation resolve := (resolve Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).

  (** ** The meeting relations *)
  Definition contrib_meet (a b : Op CS) : Prop :=
    match a, b with
    | Contribute _, Read _ _ | Read _ _, Contribute _ => False
    | _, _ => True
    end.

  Definition contrib_rev (a b : Op CS) : Prop :=
    match a, b with
    | Contribute e, Contribute e' => e <> e'
    | Contribute _, Read _ _ | Read _ _, Contribute _ => False
    | _, _ => True
    end.

  Lemma rev_meet a b : contrib_rev a b -> contrib_meet a b.
  Proof. destruct a, b; cbn; tauto. Qed.

  (** ** Confluent tier *)

  (** Operations only add entries: after [Contribute e], [e] stays. *)
  Lemma after_in (Good : Op CS -> Prop) e ta x :
    After (Σ := CS) Good (Contribute e) ta x -> In e x.
  Proof.
    intros H; induction H as [x x' g o Hr|w b tb w' h o Hw IH Gb Ht Hr].
    - cbn in Hr; injection Hr as <- _ _; left; reflexivity.
    - destruct b as [e'|q y]; cbn in Hr; injection Hr as <- _ _; [right|]; exact IH.
  Qed.

  Lemma inv_of_contribute e t g : yields (Σ := CS) (Contribute e) t g -> g = rf e.
  Proof. intros (s & s' & o & H); cbn in H; injection H as _ <- _; reflexivity. Qed.

  Lemma inv_of_read q x t g : yields (Σ := CS) (Read q x) t g -> g = fun s => s.
  Proof. intros (s & s' & o & H); cbn in H; injection H as _ <- _; reflexivity. Qed.

  Lemma contrib_revert_after : RevAfter CS contrib_meet.
  Proof.
    intros a b ta tb g Hab _ Hy x Hx.
    destruct a as [e|q y].
    - rewrite (inv_of_contribute e ta g Hy).
      destruct b as [e'|q y]; cbn in Hab; [|contradiction].
      pose proof (after_in _ e ta x Hx) as Hin; cbn.
      split; [symmetry; exact (rf_cons_in _ edec e e' x Hin) | split; [intros z; reflexivity | reflexivity]].
    - rewrite (inv_of_read q y ta g Hy).
      destruct b as [e'|q' y']; cbn; (split; [reflexivity | split; [intros z; reflexivity | reflexivity]]).
  Qed.

  Lemma contrib_com : ComG CS contrib_meet.
  Proof.
    intros a b ta tb Hab _.
    destruct a as [e|q x], b as [e'|q' x']; cbn in Hab; try contradiction.
    - apply contribute_commute.
    - apply read_commute.
  Qed.

  Theorem contrib_hyps : ConfHyps CS contrib_meet.
  Proof.
    split.
    - exact (contrib_well_behaved Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).
    - exact (contrib_inverse_uniform Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).
    - exact (contrib_token_irrelevant Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).
    - exact contrib_revert_after.
    - exact contrib_com.
  Qed.

  (** ** A read beside a contribution it cannot see *)
  Local Notation vis := (visible_to Tag Name V tag_eq_dec name_eq_dec public).

  Definition vmeet (a b : Op CS) : Prop :=
    match a, b with
    | Contribute e, Read q x | Read q x, Contribute e => vis q x e = false
    | _, _ => True
    end.

  Lemma meet_vmeet a b : contrib_meet a b -> vmeet a b.
  Proof. destruct a, b; cbn; tauto. Qed.

  Lemma filter_rf_invisible f e s : f e = false -> filter f (rf e s) = filter f s.
  Proof.
    intros He; induction s as [|y s IH]; cbn; [reflexivity|].
    destruct (edec y e) as [->|Hne]; cbn.
    - rewrite He; reflexivity.
    - destruct (f y); [f_equal|]; exact IH.
  Qed.

  Lemma resolve_rf q x e s : vis q x e = false -> resolve (rf e s) q x = resolve s q x.
  Proof. intros H; unfold Contrib.resolve; rewrite filter_rf_invisible by exact H; reflexivity. Qed.

  Lemma resolve_cons q x e s : vis q x e = false -> resolve (e :: s) q x = resolve s q x.
  Proof. intros H; unfold Contrib.resolve; cbn; rewrite H; reflexivity. Qed.

  Lemma vmeet_revert_after : RevAfter CS vmeet.
  Proof.
    intros a b ta tb g Hab _ Hy x Hx.
    destruct a as [e|q y].
    - rewrite (inv_of_contribute e ta g Hy).
      destruct b as [e'|q y]; cbn in Hab |- *.
      + pose proof (after_in _ e ta x Hx) as Hin.
        split; [symmetry; exact (rf_cons_in _ edec e e' x Hin) | split; [intros z; reflexivity | reflexivity]].
      + split; [reflexivity | split; [intros z; reflexivity|]].
        rewrite resolve_rf by exact Hab; reflexivity.
    - rewrite (inv_of_read q y ta g Hy).
      destruct b as [e'|q' y']; cbn; (split; [reflexivity | split; [intros z; reflexivity | reflexivity]]).
  Qed.

  Lemma vmeet_com : ComG CS vmeet.
  Proof.
    intros a b ta tb Hab _ s.
    destruct a as [e|q x], b as [e'|q' x']; cbn in Hab |- *.
    - split; [apply perm_swap | split; reflexivity].
    - repeat split; try reflexivity; rewrite ?resolve_cons by exact Hab; reflexivity.
    - repeat split; try reflexivity; rewrite ?resolve_cons by exact Hab; reflexivity.
    - split; [reflexivity | split; reflexivity].
  Qed.

  Theorem vmeet_hyps : ConfHyps CS vmeet.
  Proof.
    split.
    - exact (contrib_well_behaved Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).
    - exact (contrib_inverse_uniform Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).
    - exact (contrib_token_irrelevant Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).
    - exact vmeet_revert_after.
    - exact vmeet_com.
  Qed.

  (** Operations never fail, so [RevAfter] gives the failure half too. *)
  Lemma vmeet_revafter_full : RevAfterFull CS vmeet.
  Proof.
    apply revafter_full_total; [exact vmeet_revert_after|].
    intros [e|q x] t s; discriminate.
  Qed.

  (** ** Revertible tier (not needed by the corollaries below) *)
  Lemma rf_skip y e x : y <> e -> rf e (y :: x) = y :: rf e x.
  Proof. intros H; cbn; destruct (edec y e); [contradiction | reflexivity]. Qed.

  Lemma rf_comm e e' x : rf e (rf e' x) = rf e' (rf e x).
  Proof.
    induction x as [|y x IH]; [reflexivity|].
    destruct (edec y e') as [Ey'|Ny'], (edec y e) as [Ey|Ny].
    - subst y e'; reflexivity.
    - subst y; rewrite (rf_skip e' e x Ny), !rf_head; reflexivity.
    - subst y; rewrite (rf_skip e e' x Ny'), !rf_head; reflexivity.
    - rewrite (rf_skip y e' x Ny'), (rf_skip y e (rf e' x) Ny),
        (rf_skip y e x Ny), (rf_skip y e' (rf e x) Ny'), IH; reflexivity.
  Qed.

  Lemma contrib_revert_indep a b ta tb :
    contrib_rev a b -> RevertIndep (Σ := CS) a ta b tb.
  Proof.
    intros Hab g Hy.
    destruct a as [e|q y].
    - rewrite (inv_of_contribute e ta g Hy).
      destruct b as [e'|q y]; cbn in Hab; [|contradiction].
      split.
      + intros x; cbn [run Contrib crun shifted].
        rewrite (rf_skip e' e x (fun E => Hab (eq_sym E))).
        split; [reflexivity | split; [intros z; reflexivity | reflexivity]].
      + intros h x Hh; rewrite (inv_of_contribute e' tb h Hh); cbn.
        rewrite rf_comm; reflexivity.
    - rewrite (inv_of_read q y ta g Hy); split.
      + intros x; destruct b as [e'|q' y']; cbn;
          (split; [reflexivity | split; [intros z; reflexivity | reflexivity]]).
      + intros h x _; reflexivity.
  Qed.

  Theorem contrib_revertible : Revertible CS contrib_rev.
  Proof.
    split.
    - exact (contrib_well_behaved Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).
    - intros a b ta tb Hab _; exact (contrib_revert_indep a b ta tb Hab).
  Qed.

  (** ** Coverage: startup programs that never read *)
  Section Cover.
    Context {K : Type} {C : Type} (prog : C -> @Component K CS C).

    Lemma covers_meet_vmeet : Covers CS prog contrib_meet -> Covers CS prog vmeet.
    Proof. intros H k a b Hab; apply meet_vmeet, (H k a b Hab). Qed.

    Lemma covers_rev_vmeet : Covers CS prog contrib_rev -> Covers CS prog vmeet.
    Proof. intros H k a b Hab; apply meet_vmeet, rev_meet, (H k a b Hab). Qed.

    (** The static check for [vmeet]: at each key, no read sees an entry
        some component contributes there (read [x], others contribute
        only [y]; or read a private name, others contribute under another
        tag). *)
    Lemma covers_vis :
      (forall c c' k e q x, OpAt CS k (Contribute e) (body CS (prog c)) ->
         OpAt CS k (Read q x) (body CS (prog c')) -> vis q x e = false) ->
      Covers CS prog vmeet.
    Proof.
      intros NV k a b (c & c' & Ha & Hb & _).
      destruct a as [e|q x], b as [e'|q' x']; cbn; try exact I.
      - exact (NV c c' k e q' x' Ha Hb).
      - exact (NV c' c k e' q x Hb Ha).
    Qed.

    Lemma covers_no_read :
      (forall c k q x, ~ OpAt CS k (Read q x) (body CS (prog c))) ->
      Covers CS prog contrib_meet.
    Proof.
      intros NR k a b (c & c' & Ha & Hb & _).
      destruct a as [e|q x]; [|exfalso; exact (NR c k q x Ha)].
      destruct b as [e'|q x]; [exact I | exfalso; exact (NR c' k q x Hb)].
    Qed.

    (** Coverage of [contrib_rev] (for [Recovery.v]'s tier): two fibers
        must not contribute the same entry. The recovery corollary below
        does not need it. *)
    Lemma covers_rev_no_read :
      (forall c k q x, ~ OpAt CS k (Read q x) (body CS (prog c))) ->
      (forall k e, ~ CoPair CS prog k (Contribute e) (Contribute e)) ->
      Covers CS prog contrib_rev.
    Proof.
      intros NR ND k a b Hab.
      destruct Hab as (c & c' & Ha & Hb & Hp) eqn:Hcp.
      destruct a as [e|q x]; [|exfalso; exact (NR c k q x Ha)].
      destruct b as [e'|q x]; [|exfalso; exact (NR c' k q x Hb)].
      cbn; intros ->; exact (ND k e' (ex_intro _ c (ex_intro _ c' (conj Ha (conj Hb Hp))))).
    Qed.
  End Cover.

  (** ** Corollaries of the summary theorem *)
  Section Summaries.
    Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
    Context {C : Type} (prog : C -> @Component K CS C).

    Lemma agree_resolve l1 l2 (γ1 γ2 : @State K CS C) :
      AgreeL CS l1 l2 γ1 γ2 ->
      forall k b1 b2, binds CS γ1 k = Some b1 -> binds CS γ2 k = Some b2 ->
        forall q x, resolve (bst CS b1) q x = resolve (bst CS b2) q x.
    Proof.
      intros A k b1 b2 H1 H2 q x.
      apply resolve_perm.
      destruct A as (_ & _ & _ & _ & _ & _ & _ & _ & St); exact (St k b1 b2 H1 H2).
    Qed.

    Theorem contrib_confluence rank ins (γ1 γ2 : @State K CS C) rs1 rs2 :
      Covers CS prog vmeet -> RankInc CS prog rank ->
      DRun K_eq_dec CS prog (@init K CS C) [] ins γ1 rs1 ->
      DRun K_eq_dec CS prog (@init K CS C) [] ins γ2 rs2 ->
      quiet K_eq_dec CS prog γ1 -> quiet K_eq_dec CS prog γ2 -> NoFailed CS γ1 -> NoFailed CS γ2 ->
      forall k b1 b2, binds CS γ1 k = Some b1 -> binds CS γ2 k = Some b2 ->
        forall q x, resolve (bst CS b1) q x = resolve (bst CS b2) q x.
    Proof.
      intros HG HO R1 R2 Q1 Q2 N1 N2.
      exact (agree_resolve _ _ γ1 γ2
               (summary_confluence K_eq_dec CS prog vmeet rank ins γ1 γ2 rs1 rs2
                  (confhyps_u CS prog _ vmeet_hyps) HG HO R1 R2 Q1 Q2 N1 N2)).
    Qed.

    Theorem contrib_static rank ins (γ γs : @State K CS C) rs rss :
      Covers CS prog vmeet -> RankInc CS prog rank ->
      DRun K_eq_dec CS prog (@init K CS C) [] ins γ rs ->
      DRun K_eq_dec CS prog (@init K CS C) [] (map IIns (scomps ins)) γs rss ->
      quiet K_eq_dec CS prog γ -> quiet K_eq_dec CS prog γs -> NoFailed CS γ -> NoFailed CS γs ->
      forall k b bs, binds CS γ k = Some b -> binds CS γs k = Some bs ->
        forall q x, resolve (bst CS b) q x = resolve (bst CS bs) q x.
    Proof.
      intros HG HO R1 R2 Q1 Q2 N1 N2.
      exact (agree_resolve _ _ γ γs
               (summary_static K_eq_dec CS prog vmeet rank ins γ γs rs rss
                  (confhyps_u CS prog _ vmeet_hyps) HG HO R1 R2 Q1 Q2 N1 N2)).
    Qed.

    (** Recovery on the multisets themselves, for any program covered by
        [vmeet]: two fibers may contribute the same entry, and nothing is
        asked of the provisions' initial bags. *)
    Theorem contrib_recovery_perm n ls (γ : @State K CS C) σ :
      Covers CS prog vmeet ->
      shadow_run K_eq_dec CS prog n (@init K CS C) ls (fun _ => None) = Some (γ, σ) ->
      match fibers CS γ n with Some f => is_installed CS (life CS f) = false | None => True end ->
      forall k, match binds CS γ k, σ k with
                | Some b, Some s => Permutation (bst CS b) s
                | None, None => True
                | _, _ => False
                end.
    Proof.
      intros HG.
      apply (summary_recovery_after K_eq_dec CS prog vmeet).
      - intros a t _; exact (contrib_well_behaved Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio a t).
      - intros a t s1 s2 s1' s2' g1 g2 o1 o2 _;
          exact (contrib_inverse_uniform Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio a t s1 s2 s1' s2' g1 g2 o1 o2).
      - exact vmeet_revafter_full.
      - exact HG.
    Qed.

    Theorem contrib_recovery n ls (γ : @State K CS C) σ :
      Covers CS prog vmeet ->
      shadow_run K_eq_dec CS prog n (@init K CS C) ls (fun _ => None) = Some (γ, σ) ->
      match fibers CS γ n with Some f => is_installed CS (life CS f) = false | None => True end ->
      forall k, match binds CS γ k, σ k with
                | Some b, Some s => forall q x, resolve (bst CS b) q x = resolve s q x
                | None, None => True
                | _, _ => False
                end.
    Proof.
      intros HG HS Hn k.
      pose proof (contrib_recovery_perm n ls γ σ HG HS Hn k) as H.
      destruct (binds CS γ k), (σ k); try exact H.
      intros q x; apply resolve_perm; exact H.
    Qed.
  End Summaries.
End ContribConf.
