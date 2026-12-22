(** * Recovery for a group of fibers from the confluence tier (review 4, item RE7)

    [RecoveryGroup.v] proves recovery exactness for a decidable group
    [inN] of fibers under [Recovery.Hind] (revert-independence at every
    state, for every [CoPair] pair). [RecoveryAfter.v] replaces [Hind], for
    one fiber, by the confluence tier's conditions: [HRA] (the shift, asked
    only at states after the operation, with its failure half) and uniform
    inverses [HUI], both read off [StateInv.SInvW]. This file does the same
    for a group.

    [RecoveryGroup.RN_step_at] states what the group invariant [RN] needs
    at the current state ([RecoveryGroup.ShiftAtN],
    [RecoveryGroup.CommAtN]); both quantify over any interleaving of the
    group's pending inverses that keeps each fiber's own order, because
    [RN] carries such an interleaving rather than the token order. So the
    removal argument of [RecoveryAfter.v] ([RecoveryAfter.remove_owned]:
    undo one fiber's items, most recent first) is generalized here to
    undoing any list of items that is sorted within each fiber and closed
    upward within each fiber ([OwnedC]; [remove_closed], [shift_closed],
    [comm_closed]): when an item is undone, every later item of the
    history belongs to another fiber, so [HRA] moves the inverse past it.
    An interleaving carried by [RN] is annotated with the tokens of its
    items ([annotate]); it and each of its prefixes not holding a given
    fiber's inverses is such a list ([group_owned]).

    - [shift_atN_sinv], [comm_atN_sinv]: [SInvW] gives the two conditions;
    - [recoveryN_after]: [SInvW] and [RN] are kept along any execution;
    - [recoveryN_key_after], [recoveryN_exact_after]: from any reachable
      state where no fiber of the group holds a pending inverse, key by
      key (agreement where the group holds nothing pending at that key),
      and on every key when the group holds nothing pending at the end;
    - [recoveryN_from_init_after], [recoveryN_from_init_key_after]: from
      the initial state;
    - [summary_recovery_group_after]: with the service hypotheses given by
      a relation covering [CoPair];
    - [recovery_key_after], [recovery_from_init_key_after]: the per-key
      form ([Recovery.recovery_key]) for one fiber under
      [RecoveryAfter]'s hypotheses.

    Hypotheses, against [RecoveryGroup.recoveryN_from_init]: [Hwb] as
    there (only for [OpUsed]), [HUI] (only for [OpUsed]) and [HRA] in place
    of [Hind]; as in [RecoveryAfter.v], no program hypothesis. *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses Sorted.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Recovery
  StateInv Compose Summary RecoveryAfter RecoveryGroup.
Import ListNotations.

(** ** Undoing a fiber-wise sorted, upward closed set of items *)
Section RemoveClosed.
  Context {Σ : Service}.
  Local Notation S := (St Σ).
  Local Notation Item := (Op Σ * nat)%type.

  Variable M : Op Σ -> Op Σ -> Prop.
  Variable Ok : Op Σ -> Prop.
  Hypothesis Hwb : forall a t, Ok a -> WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    Ok a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HRA : forall (a b : Op Σ) (ta tb : nat) (g : S -> S), M a b -> ta <> tb ->
    yields (Σ := Σ) a ta g ->
    forall x, After (M a) a ta x -> shifted (Σ := Σ) g (run b tb x) (run b tb (g x)).

  Variable lab : nat -> option nat.

  (** The history without the items whose token is in [A]. *)
  Definition dropT (A : list (nat * (S -> S))) (l : list Item) : list Item :=
    filter (fun x => negb (existsb (Nat.eqb (snd x)) (map fst A))) l.

  Lemma dropT_nil l : dropT [] l = l.
  Proof. induction l as [|x l IH]; cbn; [reflexivity | f_equal; exact IH]. Qed.

  Lemma dropT_app A l1 l2 : dropT A (l1 ++ l2) = dropT A l1 ++ dropT A l2.
  Proof. apply filter_app. Qed.

  Lemma in_dropT A x l : In x (dropT A l) -> In x l.
  Proof. unfold dropT; rewrite filter_In; tauto. Qed.

  Lemma existsb_tok_false (A : list (nat * (S -> S))) t :
    ~ In t (map fst A) -> existsb (Nat.eqb t) (map fst A) = false.
  Proof.
    intros H; destruct (existsb (Nat.eqb t) (map fst A)) eqn:E; [|reflexivity].
    apply existsb_exists in E as (t' & I & Et); apply Nat.eqb_eq in Et; subst t'; contradiction.
  Qed.

  Lemma dropT_cons_out A b t l : ~ In t (map fst A) -> dropT A ((b, t) :: l) = (b, t) :: dropT A l.
  Proof. intros H; unfold dropT; cbn [filter snd]; rewrite (existsb_tok_false A t H); reflexivity. Qed.

  Lemma dropT_split t1 g1 A l1 a1 l2 :
    ~ In t1 (map snd (l1 ++ l2)) ->
    dropT ((t1, g1) :: A) (l1 ++ (a1, t1) :: l2) = dropT A (l1 ++ l2).
  Proof.
    intros NT; unfold dropT; rewrite !filter_app; cbn [filter map fst snd existsb].
    rewrite Nat.eqb_refl; cbn [orb negb].
    assert (E : forall l, (forall x, In x l -> In x (l1 ++ l2)) ->
              filter (fun x => negb (Nat.eqb (snd x) t1 || existsb (Nat.eqb (snd x)) (map fst A))) l
              = filter (fun x => negb (existsb (Nat.eqb (snd x)) (map fst A))) l).
    { intros l Hl; apply filter_ext_in; intros [a t] I; cbn [snd].
      destruct (Nat.eqb_spec t t1) as [->|]; [|reflexivity].
      exfalso; apply NT, in_map_iff; exists (a, t1); split; [reflexivity | exact (Hl _ I)]. }
    rewrite (E l1), (E l2); [reflexivity| |]; intros x I; apply in_or_app; auto.
  Qed.

  (** Within each fiber (label), the items come most recent first. *)
  Definition LabSorted (A : list (nat * (S -> S))) : Prop :=
    forall A1 t g A2 t' g', A = A1 ++ (t, g) :: A2 -> In (t', g') A2 -> lab t' = lab t -> t' < t.

  Lemma labsorted_tail x A : LabSorted (x :: A) -> LabSorted A.
  Proof.
    intros H A1 t g A2 t' g' E I El.
    apply (H (x :: A1) t g A2 t' g'); [rewrite E; reflexivity | exact I | exact El].
  Qed.

  Lemma labsorted_head t1 g1 A t g : LabSorted ((t1, g1) :: A) -> In (t, g) A -> lab t = lab t1 -> t < t1.
  Proof. intros H I E; exact (H [] t1 g1 A t g eq_refl I E). Qed.

  Lemma labsorted_notin t1 g1 A : LabSorted ((t1, g1) :: A) -> ~ In t1 (map fst A).
  Proof.
    intros H I; apply in_map_iff in I as ([t g] & E & I); cbn in E; subst t.
    pose proof (labsorted_head t1 g1 A t1 g H I eq_refl); lia.
  Qed.

  (** [A] lists items of the history [L], sorted within each fiber, and
      with each of its items every later item of the same fiber. *)
  Definition OwnedC (L : list Item) (A : list (nat * (S -> S))) : Prop :=
    StronglySorted lt (map snd L) /\ LabSorted A /\
    (forall t g, In (t, g) A -> exists a, In (a, t) L /\ yields (Σ := Σ) a t g) /\
    (forall a t' t g, In (a, t') L -> In (t, g) A -> lab t' = lab t -> t < t' ->
       exists g', In (t', g') A).

  Lemma ownedC_split L t1 g1 A :
    OwnedC L ((t1, g1) :: A) ->
    exists a1 l1 l2, L = l1 ++ (a1, t1) :: l2 /\ yields (Σ := Σ) a1 t1 g1 /\
      (forall b tb, In (b, tb) l2 -> lab tb <> lab t1 /\ t1 < tb) /\
      ~ In t1 (map snd (l1 ++ l2)) /\
      OwnedC (l1 ++ l2) A.
  Proof.
    intros (HsL & HLS & Hin & Hcl).
    destruct (Hin t1 g1 (or_introl eq_refl)) as (a1 & IL & Hy).
    apply in_split in IL as (l1 & l2 & EL).
    pose proof HsL as Hs'; rewrite EL, map_app in Hs'; cbn [map] in Hs'.
    pose proof (ss_lt_nodup' _ Hs') as ND.
    pose proof (NoDup_remove_2 _ _ _ ND) as NT; rewrite <- map_app in NT.
    assert (Hl2 : forall b tb, In (b, tb) l2 -> lab tb <> lab t1 /\ t1 < tb).
    { intros b tb I; pose proof (ss_mid' _ _ _ _ Hs' (in_map snd _ _ I)) as Hlt; cbn in Hlt.
      split; [|exact Hlt]; intros El.
      assert (IL : In (b, tb) L) by (rewrite EL; apply in_or_app; right; right; exact I).
      destruct (Hcl b tb t1 g1 IL (or_introl eq_refl) El Hlt) as (g & [E|IA]).
      - injection E as -> _; lia.
      - pose proof (labsorted_head t1 g1 A tb g HLS IA El); lia. }
    exists a1, l1, l2; split; [exact EL|]; split; [exact Hy|]; split; [exact Hl2|]; split; [exact NT|].
    split; [rewrite map_app; exact (ss_drop_mid _ _ _ Hs')|]; split; [exact (labsorted_tail _ _ HLS)|]; split.
    - intros t g IA; destruct (Hin t g (or_intror IA)) as (a & I & Hy').
      exists a; split; [|exact Hy'].
      assert (Ht : t <> t1) by (intros ->; exact (labsorted_notin t1 g1 A HLS (in_map fst _ _ IA))).
      rewrite EL in I; apply in_app_iff in I as [I|[E|I]]; apply in_or_app;
        [left; exact I | injection E as _ E; congruence | right; exact I].
    - intros a t' t g I IA El Hlt.
      assert (IL : In (a, t') L) by
        (rewrite EL; apply in_app_iff in I as [I|I]; apply in_or_app; [left | right; right]; exact I).
      destruct (Hcl a t' t g IL (or_intror IA) El Hlt) as (g' & [E|IA']); [|eauto].
      injection E as -> _; exfalso; apply NT; exact (in_map snd _ _ I).
  Qed.

  Lemma ownedC_respects L A : AllP Ok L -> OwnedC L A -> forall g, In g (map snd A) -> respects (Σ := Σ) g.
  Proof.
    intros HP (_ & _ & Hin & _) g I; apply in_map_iff in I as ([t g'] & <- & I); cbn.
    destruct (Hin t g' I) as (a & IL & Hy); exact (yields_respects Ok Hwb a t g' (HP _ IL) Hy).
  Qed.

  Lemma ownedC_remove_other l1 bb t l2 A :
    OwnedC (l1 ++ (bb, t) :: l2) A -> ~ In t (map fst A) -> OwnedC (l1 ++ l2) A.
  Proof.
    intros (HsL & HLS & Hin & Hcl) Ht.
    split; [rewrite map_app in HsL |- *; cbn [map] in HsL; exact (ss_drop_mid _ _ _ HsL)|].
    split; [exact HLS|]; split.
    - intros t' g I; destruct (Hin t' g I) as (a & IL & Hy); exists a; split; [|exact Hy].
      apply in_app_iff in IL as [IL|[E|IL]]; apply in_or_app; [left; exact IL| |right; exact IL].
      injection E as _ <-; exfalso; exact (Ht (in_map fst _ _ I)).
    - intros a t' t0 g I IA El Hlt; apply (Hcl a t' t0 g); [|exact IA|exact El|exact Hlt].
      apply in_app_iff in I as [I|I]; apply in_or_app; [left | right; right]; exact I.
  Qed.

  Lemma crossl_mid l1 x l2 : CrossL M lab (l1 ++ x :: l2) -> CrossL M lab (l1 ++ l2).
  Proof.
    apply crossl_incl; intros y I; apply in_app_iff in I as [I|I]; apply in_or_app; [left | right; right]; exact I.
  Qed.

  Theorem remove_closed L A s0 s :
    AllP Ok L -> CrossL M lab L -> OwnedC L A -> Replay L s0 s ->
    exists s', Replay (dropT A L) s0 s' /\ apply_all Σ (map snd A) s ≃ s'.
  Proof.
    revert L s; induction A as [|[t1 g1] A IH]; intros L s HP HC HO H.
    - rewrite dropT_nil; exists s; split; [exact H | reflexivity].
    - destruct (ownedC_split L t1 g1 A HO) as (a1 & l1 & l2 & EL & Hy & Hl2 & NT & HO').
      subst L.
      assert (Hm : forall b tb, In (b, tb) l2 -> M a1 b /\ tb <> t1).
      { intros b tb I; destruct (Hl2 b tb I) as [Hn Hlt]; split; [|lia].
        apply (HC (a1, t1) (b, tb)); [apply in_or_app; right; left; reflexivity
                                     | apply in_or_app; right; right; exact I | cbn; congruence]. }
      destruct (replay_remove_on M Ok Hwb HUI (HRA_ok M HRA) a1 t1 g1 l1 l2 s0 s HP Hm Hy H)
        as (s1 & R1 & E1).
      destruct (IH (l1 ++ l2) s1 (allp_mid Ok _ _ _ HP) (crossl_mid _ _ _ HC) HO' R1) as (s' & R' & E').
      exists s'; split; [rewrite (dropT_split t1 g1 A l1 a1 l2 NT); exact R'|].
      cbn [map apply_all].
      transitivity (apply_all Σ (map snd A) s1); [|exact E'].
      apply (respects_apply_all _ (ownedC_respects _ A (allp_mid Ok _ _ _ HP) HO')); exact E1.
  Qed.

  Theorem shift_closed L A s0 s b T :
    AllP Ok L -> Ok b -> CrossL M lab L -> OwnedC L A -> Replay L s0 s ->
    (forall t g a, In (t, g) A -> In (a, t) L -> M a b) ->
    (forall t g, In (t, g) A -> t <> T) ->
    shifted (Σ := Σ) (apply_all Σ (map snd A)) (run b T s) (run b T (apply_all Σ (map snd A) s)).
  Proof.
    revert L s; induction A as [|[t1 g1] A IH]; intros L s HP Okb HC HO H Hb HT.
    - cbn [map apply_all]; apply shifted_id.
    - destruct (ownedC_split L t1 g1 A HO) as (a1 & l1 & l2 & EL & Hy & Hl2 & NT & HO').
      subst L.
      assert (Hm : forall b' tb, In (b', tb) l2 -> M a1 b' /\ tb <> t1).
      { intros b' tb I; destruct (Hl2 b' tb I) as [Hn Hlt]; split; [|lia].
        apply (HC (a1, t1) (b', tb)); [apply in_or_app; right; left; reflexivity
                                      | apply in_or_app; right; right; exact I | cbn; congruence]. }
      apply replay_app in H as H'; destruct H' as (y & Hy1 & H2).
      inversion H2 as [|a' t' l' y' y1 g' o s2' Hr Hl]; subst.
      assert (Haft : After (M a1) a1 t1 s)
        by exact (replay_after M a1 t1 l2 y1 s (af_run (M a1) a1 t1 y y1 g' o Hr) Hl Hm).
      assert (Mb : M a1 b) by (apply (Hb t1 g1 a1 (or_introl eq_refl)); apply in_or_app; right; left; reflexivity).
      pose proof (HRA a1 b t1 T g1 Mb (HT t1 g1 (or_introl eq_refl)) Hy s Haft) as Sh1.
      destruct (replay_remove_on M Ok Hwb HUI (HRA_ok M HRA) a1 t1 g1 l1 l2 s0 s HP Hm Hy H)
        as (s1 & R1 & E1).
      assert (Hb' : forall t g a, In (t, g) A -> In (a, t) (l1 ++ l2) -> M a b).
      { intros t g a IA I; apply (Hb t g a (or_intror IA)).
        apply in_app_iff in I as [I|I]; apply in_or_app; [left | right; right]; exact I. }
      pose proof (IH (l1 ++ l2) s1 (allp_mid Ok _ _ _ HP) Okb (crossl_mid _ _ _ HC) HO' R1 Hb'
                    (fun t g IA => HT t g (or_intror IA))) as Sh2.
      pose proof (respects_apply_all _ (ownedC_respects _ A (allp_mid Ok _ _ _ HP) HO')) as Hres.
      cbn [map apply_all].
      apply (shifted_comp g1 (apply_all Σ (map snd A)) _ _ (run b T s1)
               (run b T (apply_all Σ (map snd A) s1)) _ Hres Sh1).
      + apply (wb_respects b T (Hwb b T Okb)); exact E1.
      + exact Sh2.
      + apply (wb_respects b T (Hwb b T Okb)); apply Hres; symmetry; exact E1.
  Qed.

  (** Undoing an item none of whose later items is of its fiber commutes
      with undoing [A], when the item is not in [A]. *)
  Theorem comm_closed L A s0 s l1 bb t h l2 :
    AllP Ok L -> CrossL M lab L -> OwnedC L A -> Replay L s0 s -> L = l1 ++ (bb, t) :: l2 ->
    (forall c tc, In (c, tc) l2 -> M bb c /\ tc <> t) -> yields (Σ := Σ) bb t h ->
    ~ In t (map fst A) ->
    apply_all Σ (map snd A) (h s) ≃ h (apply_all Σ (map snd A) s).
  Proof.
    intros HP HC HO Rp EL Hm Hyh Ht; subst L.
    assert (Ub : Ok bb) by (apply (HP (bb, t)); apply in_or_app; right; left; reflexivity).
    destruct (replay_remove_on M Ok Hwb HUI (HRA_ok M HRA) bb t h l1 l2 s0 s HP Hm Hyh Rp)
      as (s1 & R1 & E1).
    pose proof (ownedC_remove_other l1 bb t l2 A HO Ht) as HO'.
    destruct (remove_closed (l1 ++ l2) A s0 s1 (allp_mid Ok _ _ _ HP) (crossl_mid _ _ _ HC) HO' R1)
      as (s2 & R2 & E2).
    destruct (remove_closed _ A s0 s HP HC HO Rp) as (s3 & R3 & E3).
    rewrite dropT_app, (dropT_cons_out A bb t l2 Ht) in R3.
    assert (Hm' : forall c tc, In (c, tc) (dropT A l2) -> M bb c /\ tc <> t).
    { intros c tc I; exact (Hm c tc (in_dropT A _ l2 I)). }
    assert (HP3 : AllP Ok (dropT A l1 ++ (bb, t) :: dropT A l2)).
    { refine (allp_incl Ok _ _ _ HP); intros y I.
      apply in_app_iff in I as [I|[<-|I]]; apply in_or_app;
        [left; exact (in_dropT A _ _ I) | right; left; reflexivity
        | right; right; exact (in_dropT A _ _ I)]. }
    destruct (replay_remove_on M Ok Hwb HUI (HRA_ok M HRA) bb t h _ _ s0 s3 HP3 Hm' Hyh R3)
      as (s4 & R4 & E4).
    rewrite dropT_app in R2.
    pose proof (replay_det _ _ _ _ R2 R4) as E24.
    pose proof (respects_apply_all _ (ownedC_respects _ _ HP HO)) as Hres.
    pose proof (yields_respects Ok Hwb bb t h Ub Hyh) as Hhr.
    transitivity s2; [transitivity (apply_all Σ (map snd A) s1); [apply Hres; exact E1 | exact E2]|].
    transitivity s4; [exact E24|].
    symmetry; transitivity (h s3); [apply Hhr; exact E3 | exact E4].
  Qed.
End RemoveClosed.

(** ** Annotating an interleaving with tokens *)
Section Annotate.
  Context {X : Type}.

  Definition proj12 (e : nat * nat * X) : nat * X := (fst (fst e), snd e).
  Definition proj23 (e : nat * nat * X) : nat * X := (snd (fst e), snd e).
  Definition onfib (m : nat) (e : nat * nat * X) : bool := Nat.eqb (fst (fst e)) m.

  Lemma annotate (G : list (nat * X)) (B : nat -> list (nat * X)) :
    (forall m, map snd (filter (fun e => Nat.eqb (fst e) m) G) = map snd (B m)) ->
    exists A3, map proj12 A3 = G /\ forall m, map proj23 (filter (onfib m) A3) = B m.
  Proof.
    revert B; induction G as [|[m0 g] G IH]; intros B H.
    - exists []; split; [reflexivity|]; intros m.
      specialize (H m); cbn in H; symmetry in H; apply map_eq_nil in H; rewrite H; reflexivity.
    - pose proof (H m0) as H0; cbn [filter fst] in H0; rewrite Nat.eqb_refl in H0; cbn [map snd] in H0.
      destruct (B m0) as [|[t g'] rest] eqn:EB; [discriminate|]; cbn [map snd] in H0.
      injection H0 as <- H0.
      set (B' := fun m => if Nat.eqb m m0 then rest else B m).
      destruct (IH B') as (A3 & E1 & E2).
      { intros m; unfold B'; destruct (Nat.eqb_spec m m0) as [->|Hne]; [exact H0|].
        specialize (H m); cbn [filter fst] in H.
        destruct (Nat.eqb_spec m0 m); [congruence | exact H]. }
      exists ((m0, t, g) :: A3); split; [cbn; rewrite E1; reflexivity|].
      intros m; specialize (E2 m); unfold B' in E2; cbn [filter onfib fst].
      unfold onfib at 1; cbn [fst].
      destruct (Nat.eqb_spec m0 m) as [<-|Hne].
      + rewrite Nat.eqb_refl in E2; cbn [map]; rewrite E2, EB; reflexivity.
      + destruct (Nat.eqb_spec m m0); [congruence|]; exact E2.
  Qed.

  Lemma ss_gt_app (l1 l2 : list nat) x y : StronglySorted gt (l1 ++ l2) -> In x l1 -> In y l2 -> y < x.
  Proof.
    induction l1 as [|z l1 IH]; cbn; intros H Hx Hy; [destruct Hx|].
    apply StronglySorted_inv in H as [H Hf]; destruct Hx as [<-|Hx].
    - rewrite Forall_forall in Hf; specialize (Hf y (in_or_app _ _ _ (or_intror Hy))); lia.
    - exact (IH H Hx Hy).
  Qed.

  Variable B : nat -> list (nat * X).
  Hypothesis Bs : forall m, StronglySorted gt (map fst (B m)).
  Variable A3 : list (nat * nat * X).
  Hypothesis Hann : forall m, map proj23 (filter (onfib m) A3) = B m.

  Lemma ann_in m t g : In (m, t, g) A3 <-> In (t, g) (B m).
  Proof.
    rewrite <- Hann; split.
    - intros I; apply in_map_iff; exists (m, t, g); split; [reflexivity|].
      apply filter_In; split; [exact I | unfold onfib; apply Nat.eqb_refl].
    - intros I; apply in_map_iff in I as ([[m' t'] g'] & E & I); unfold proj23 in E; cbn in E.
      injection E as -> ->; apply filter_In in I as [I Ef]; unfold onfib in Ef; cbn in Ef.
      apply Nat.eqb_eq in Ef; subst m'; exact I.
  Qed.

  Lemma ann_order X1 Y1 m t g t' g' : A3 = X1 ++ Y1 -> In (m, t, g) X1 -> In (m, t', g') Y1 -> t' < t.
  Proof.
    intros E I1 I2; pose proof (Bs m) as S; rewrite <- (Hann m), E, filter_app, map_app, map_app in S.
    apply (ss_gt_app _ _ t t' S).
    - apply in_map_iff; exists (t, g); split; [reflexivity|].
      apply in_map_iff; exists (m, t, g); split; [reflexivity|].
      apply filter_In; split; [exact I1 | unfold onfib; apply Nat.eqb_refl].
    - apply in_map_iff; exists (t', g'); split; [reflexivity|].
      apply in_map_iff; exists (m, t', g'); split; [reflexivity|].
      apply filter_In; split; [exact I2 | unfold onfib; apply Nat.eqb_refl].
  Qed.
End Annotate.

Lemma map_snd_proj12 {X : Type} (l : list (nat * nat * X)) : map snd (map proj12 l) = map snd l.
Proof. rewrite map_map; reflexivity. Qed.
Lemma map_snd_proj23 {X : Type} (l : list (nat * nat * X)) : map snd (map proj23 l) = map snd l.
Proof. rewrite map_map; reflexivity. Qed.

(** ** In the calculus *)
Section GroupAfter.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation S := (St Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation oplog := (oplog Σ).
  Local Notation life := (life Σ).
  Local Notation pid := (pid Σ).
  Local Notation bst := (bst Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation CoPair := (CoPair Σ prog).
  Local Notation OpUsed := (OpUsed Σ prog).
  Local Notation SInvW := (SInvW K_eq_dec Σ prog).

  Hypothesis Hwb : forall a t, OpUsed a -> WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    OpUsed a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HRA : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : S -> S), CoPair k a b -> ta <> tb ->
    yields (Σ := Σ) a ta g ->
    forall x, After (CoPair k a) a ta x -> shifted (Σ := Σ) g (run b tb x) (run b tb (g x)).

  Variable inN : nat -> bool.

  (** The group's items on a binding, fiber by fiber, with their tokens. *)
  Definition gitems (γ : State) (k : K) (p : nat) (m : nat) : list (nat * (S -> S)) :=
    if inN m then pitems K_eq_dec Σ k p (pacc Σ γ m) else [].

  Lemma blk_gitems γ k p m : blk K_eq_dec Σ inN γ k p m = map snd (gitems γ k p m).
  Proof. unfold blk, gitems; destruct (inN m); [symmetry; apply pitems_snd | reflexivity]. Qed.

  Lemma gitems_sorted γ k p m : SInvW γ -> StronglySorted gt (map fst (gitems γ k p m)).
  Proof.
    intros SI; unfold gitems; destruct (inN m); [|constructor].
    unfold pacc; destruct (fibers γ m) as [fm|] eqn:Hm; [|constructor].
    apply pitems_sorted; exact (proj1 (sw_gf _ _ _ _ SI m fm Hm)).
  Qed.

  Lemma gitems_spec γ k p m t g : SInvW γ -> In (t, g) (gitems γ k p m) ->
    inN m = true /\ tokOwner Σ γ t = Some m /\
    exists fm, fibers γ m = Some fm /\ In (k, p, t, g) (uacc Σ fm).
  Proof.
    intros SI I; unfold gitems in I; destruct (inN m) eqn:Em; [|destruct I].
    unfold pacc in I; destruct (fibers γ m) as [fm|] eqn:Hm; [|destruct I].
    apply in_pitems in I.
    assert (Iu : In (k, p, t, g) (uacc Σ fm)) by (apply in_uops; exact I).
    split; [reflexivity|]; split; [exact (tokOwner_spec_w K_eq_dec Σ prog γ m fm k p t g SI Hm Iu)|].
    exists fm; split; [first [exact Hm | reflexivity] | exact Iu].
  Qed.

  Lemma tagged_annotate γ k p G : Tagged Σ (blk K_eq_dec Σ inN γ k p) G ->
    exists A3, map proj12 A3 = G /\ forall m, map proj23 (filter (onfib m) A3) = gitems γ k p m.
  Proof.
    intros HT; apply annotate; intros m; rewrite <- blk_gitems; exact (HT m).
  Qed.

  (** An annotated interleaving, and each of its prefixes, is upward closed
      in the binding's history. *)
  Lemma group_owned (γ : State) k b L A3 X1 Y1 :
    SInvW γ -> binds γ k = Some b -> PendList Σ γ k (pid b) L ->
    (forall m, map proj23 (filter (onfib m) A3) = gitems γ k (pid b) m) ->
    A3 = X1 ++ Y1 ->
    OwnedC (Σ := Σ) (tokOwner Σ γ) L (map proj23 X1).
  Proof.
    intros SI Hb [HsL HL] Hann EA.
    pose proof (fun m => gitems_sorted γ k (pid b) m SI) as Bs.
    assert (HX : forall m t g, In (m, t, g) X1 -> inN m = true /\ tokOwner Σ γ t = Some m /\
                  exists fm, fibers γ m = Some fm /\ In (k, pid b, t, g) (uacc Σ fm)).
    { intros m t g I; apply (gitems_spec γ k (pid b) m t g SI).
      apply (ann_in _ A3 Hann); rewrite EA; apply in_or_app; left; exact I. }
    assert (Hp23 : forall t g, In (t, g) (map proj23 X1) -> exists m, In (m, t, g) X1).
    { intros t g I; apply in_map_iff in I as ([[m t'] g'] & E & I); unfold proj23 in E; cbn in E.
      injection E as -> ->; exists m; exact I. }
    split; [exact HsL|]; split; [|split].
    - intros A1 t g A2 t' g' E I El.
      apply map_eq_app in E as (X2 & X3 & -> & _ & E3).
      apply map_eq_cons in E3 as ([[m t0] g0] & X4 & -> & E4 & E5).
      unfold proj23 in E4; cbn in E4; injection E4 as -> ->.
      rewrite <- E5 in I; apply in_map_iff in I as ([[m' t1] g1] & E6 & I).
      unfold proj23 in E6; cbn in E6; injection E6 as -> ->.
      destruct (HX m t g ltac:(apply in_or_app; right; left; reflexivity)) as (_ & Ht & _).
      destruct (HX m' t' g' ltac:(apply in_or_app; right; right; exact I)) as (_ & Ht' & _).
      rewrite Ht, Ht' in El; injection El as ->.
      apply (ann_order _ Bs A3 Hann (X2 ++ [(m, t, g)]) (X4 ++ Y1) m t g t' g').
      + rewrite EA, <- !app_assoc; reflexivity.
      + apply in_or_app; right; left; reflexivity.
      + apply in_or_app; left; exact I.
    - intros t g I; destruct (Hp23 t g I) as (m & IX).
      destruct (HX m t g IX) as (_ & _ & fm & Hm & Iu).
      destruct (proj2 (sw_gf _ _ _ _ SI m fm Hm) k (pid b) t g Iu) as (a & Ha & _ & sx & sx' & ox & Hx).
      exists a; split; [apply HL; split; [exists m, fm, g; auto | exact Ha]|].
      exists sx, sx', ox; exact Hx.
    - intros a t' t g I IA El Hlt.
      destruct (Hp23 t g IA) as (m & IX).
      destruct (HX m t g IX) as (Hin & Ht & _).
      apply HL in I as [(m' & fm' & g' & Hm' & Iu') _].
      rewrite Ht, (tokOwner_spec_w K_eq_dec Σ prog γ m' fm' k (pid b) t' g' SI Hm' Iu') in El.
      injection El as <-.
      assert (IA3 : In (m', t', g') A3).
      { apply (ann_in _ A3 Hann); unfold gitems; rewrite Hin.
        unfold pacc; rewrite Hm'; apply in_pitems, in_uops; exact Iu'. }
      rewrite EA in IA3; apply in_app_iff in IA3 as [IA3|IA3].
      + exists g'; apply in_map_iff; exists (m', t', g'); split; [reflexivity | exact IA3].
      + exfalso; pose proof (ann_order _ Bs A3 Hann X1 Y1 m' t g t' g' EA IX IA3); lia.
  Qed.

  Lemma group_labels (γ : State) k b A3 m t g :
    SInvW γ -> (forall m, map proj23 (filter (onfib m) A3) = gitems γ k (pid b) m) ->
    In (m, t, g) A3 -> inN m = true /\ tokOwner Σ γ t = Some m.
  Proof.
    intros SI Hann I; apply (ann_in _ A3 Hann) in I.
    destruct (gitems_spec γ k (pid b) m t g SI I) as (H1 & H2 & _); auto.
  Qed.

  (** *** The two places, from the invariant *)
  Theorem shift_atN_sinv (γ : State) : SInvW γ -> ShiftAtN K_eq_dec Σ prog inN γ.
  Proof.
    intros SI x f k a κ acc w b G Hx Hl Hxn Hob HT.
    pose proof (op_binding_spec K_eq_dec Σ prog γ x f k w b Hob) as Hb.
    destruct (sw_inv _ _ _ _ SI k b Hb) as (s0 & L & s & _ & HPL & Rp & Eq).
    destruct (tagged_annotate γ k (pid b) G HT) as (A3 & EG & Hann).
    pose proof (group_owned γ k b L A3 A3 [] SI Hb HPL Hann (eq_sym (app_nil_r A3))) as HO.
    pose proof (pend_cross_w K_eq_dec Σ prog γ k (pid b) L SI HPL) as HC.
    pose proof (loading_op Σ prog γ x f k a κ acc w (sinvw_prov K_eq_dec Σ prog γ SI) Hx Hl) as Ha.
    set (A := map proj23 A3) in *.
    assert (HA3 : forall t g, In (t, g) A -> exists m, In (m, t, g) A3).
    { intros t g I; apply in_map_iff in I as ([[m t'] g'] & E & I); unfold proj23 in E; cbn in E.
      injection E as -> ->; exists m; exact I. }
    assert (Hb' : forall t g a', In (t, g) A -> In (a', t) L -> CoPair k a' a).
    { intros t g a' IA IL; destruct (HA3 t g IA) as (m & I3).
      apply (ann_in _ A3 Hann) in I3.
      destruct (gitems_spec γ k (pid b) m t g SI I3) as (Hm & _ & fm & Hfm & Iu).
      destruct (proj2 (sw_gf _ _ _ _ SI m fm Hfm) k (pid b) t g Iu) as (a1 & Ha1 & Hop & _).
      apply (proj2 HPL) in IL as [_ Ha'].
      rewrite Ha1 in Ha'; injection Ha' as <-.
      apply (copair_fibers_w K_eq_dec Σ prog γ m fm x f k a1 a SI); [congruence | exact Hfm | exact Hx | exact Hop | exact Ha]. }
    assert (HT' : forall t g, In (t, g) A -> t <> next γ).
    { intros t g IA; destruct (HA3 t g IA) as (m & I3).
      apply (ann_in _ A3 Hann) in I3.
      destruct (gitems_spec γ k (pid b) m t g SI I3) as (_ & _ & fm & Hfm & Iu).
      pose proof (proj2 (uacc_bound_w K_eq_dec Σ prog γ m fm k (pid b) t g SI Hfm Iu)); lia. }
    pose proof (pend_used_w K_eq_dec Σ prog γ k (pid b) L SI HPL) as HP.
    pose proof (opat_used Σ prog _ _ _ Ha) as Ua.
    pose proof (shift_closed (CoPair k) OpUsed Hwb HUI (HRA k) (tokOwner Σ γ) L A s0 s
                  a (next γ) HP Ua HC HO Rp Hb' HT') as Sh.
    assert (EA : map snd A = map snd G) by (unfold A; rewrite map_snd_proj23, <- EG, map_snd_proj12; reflexivity).
    rewrite EA in Sh.
    assert (Hres : respects (Σ := Σ) (apply_all Σ (map snd G))).
    { apply respects_apply_all; rewrite <- EA; exact (ownedC_respects OpUsed Hwb _ _ _ HP HO). }
    apply (shifted_transfer _ _ (run a (next γ) s) (run a (next γ) (apply_all Σ (map snd G) s)) _ Hres);
      [| exact Sh |].
    - apply (wb_respects a (next γ) (Hwb a (next γ) Ua)); exact Eq.
    - apply (wb_respects a (next γ) (Hwb a (next γ) Ua)); apply Hres; symmetry; exact Eq.
  Qed.

  Theorem comm_atN_sinv (γ : State) : SInvW γ -> CommAtN K_eq_dec Σ inN γ.
  Proof.
    intros SI x f k t h acc w z b pre post Hx Hl Hh Hb HT Hpre.
    destruct (sw_inv _ _ _ _ SI k b Hb) as (s0 & L & s & _ & HPL & Rp & Eq).
    destruct (tagged_annotate γ k (pid b) _ HT) as (A3 & EG & Hann).
    apply map_eq_app in EG as (X1 & Y1 & EA3 & EX & _).
    pose proof (group_owned γ k b L A3 X1 Y1 SI Hb HPL Hann EA3) as HO.
    pose proof (pend_cross_w K_eq_dec Σ prog γ k (pid b) L SI HPL) as HC.
    pose proof (pend_used_w K_eq_dec Σ prog γ k (pid b) L SI HPL) as HP.
    set (lab := tokOwner Σ γ) in *.
    assert (Hu : uacc Σ f = (k, pid b, t, h) :: uops Σ acc) by (unfold uacc; rewrite Hl; reflexivity).
    assert (Ix : In (k, pid b, t, h) (uacc Σ f)) by (rewrite Hu; left; reflexivity).
    destruct (proj2 (sw_gf _ _ _ _ SI x f Hx) k (pid b) t h Ix) as (bb & Hbb & Hopb & sx & sx' & ox & Hrx).
    assert (Hyh : yields (Σ := Σ) bb t h) by (exists sx, sx', ox; exact Hrx).
    assert (Hlt : lab t = Some x) by exact (tokOwner_spec_w K_eq_dec Σ prog γ x f k (pid b) t h SI Hx Ix).
    assert (IL : In (bb, t) L) by (apply (proj2 HPL); split; [exists x, f, h; auto | exact Hbb]).
    apply in_split in IL as (l1 & l2 & EL).
    pose proof (proj1 HPL) as HsL; rewrite EL, map_app in HsL; cbn [map] in HsL.
    pose proof (proj1 (sw_gf _ _ _ _ SI x f Hx)) as Hsf; rewrite Hu in Hsf.
    assert (Hm : forall c tc, In (c, tc) l2 -> CoPair k bb c /\ tc <> t).
    { intros c tc I.
      pose proof (ss_mid' _ _ _ _ HsL (in_map snd _ _ I)) as Hlt2; cbn in Hlt2.
      split; [|lia].
      assert (I2 : In (c, tc) L) by (rewrite EL; apply in_or_app; right; right; exact I).
      apply (HC (bb, t) (c, tc)); [rewrite EL; apply in_or_app; right; left; reflexivity | exact I2 |].
      cbn; rewrite Hlt; intros E.
      apply (proj2 HPL) in I2 as [(m & fm & g' & Hm & I') _].
      unfold lab in E; rewrite (tokOwner_spec_w K_eq_dec Σ prog γ m fm k (pid b) tc g' SI Hm I') in E.
      injection E as ->; rewrite Hx in Hm; injection Hm as <-.
      rewrite Hu in I'; destruct I' as [E'|I'].
      - injection E' as E3 _; lia.
      - pose proof (sorted_head_max Σ _ _ _ Hsf I') as Hlt'; unfold itok in Hlt'; cbn in Hlt'; lia. }
    assert (Ht : ~ In t (map fst (map proj23 X1))).
    { intros I; apply in_map_iff in I as ([t' g'] & E & I); cbn in E; subst t'.
      apply in_map_iff in I as ([[m t1] g1] & E & I); unfold proj23 in E; cbn in E.
      injection E as -> ->.
      destruct (group_labels γ k b A3 m t g' SI Hann (eq_ind_r (fun l => In _ l) (in_or_app _ _ _ (or_introl I)) EA3))
        as (_ & Hm').
      fold lab in Hm'; rewrite Hlt in Hm'; injection Hm' as <-.
      apply (Hpre (x, g')); [rewrite <- EX; apply in_map_iff; exists (x, t, g'); split; [reflexivity | exact I]
                            | reflexivity]. }
    pose proof (comm_closed (CoPair k) OpUsed Hwb HUI (HRA k) lab L (map proj23 X1) s0 s l1 bb t h l2
                  HP HC HO Rp EL Hm Hyh Ht) as Hc.
    assert (EA : map snd (map proj23 X1) = map snd pre) by (rewrite map_snd_proj23, <- EX, map_snd_proj12; reflexivity).
    rewrite EA in Hc.
    assert (Hres : respects (Σ := Σ) (apply_all Σ (map snd pre))).
    { apply respects_apply_all; rewrite <- EA; exact (ownedC_respects OpUsed Hwb _ _ _ HP HO). }
    pose proof (yields_respects OpUsed Hwb bb t h (opat_used Σ prog _ _ _ Hopb) Hyh) as Hhr.
    transitivity (apply_all Σ (map snd pre) (h s)); [apply Hres, Hhr; exact Eq|].
    transitivity (h (apply_all Σ (map snd pre) s)); [exact Hc|].
    apply Hhr, Hres; symmetry; exact Eq.
  Qed.

  (** *** Recovery exactness for the group *)
  Theorem recoveryN_after (γ : State) ls σ γ' σ' :
    SInvW γ -> RN K_eq_dec Σ inN γ σ ->
    shadowN_run K_eq_dec Σ prog inN γ ls σ = Some (γ', σ') ->
    SInvW γ' /\ RN K_eq_dec Σ inN γ' σ'.
  Proof.
    revert γ σ; induction ls as [|ℓ ls IH]; cbn; intros γ σ SI HR H.
    - injection H as <- <-; auto.
    - destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      apply (IH γ1 _ (sinv_step_after K_eq_dec Σ prog Hwb HUI HRA γ γ1 ℓ SI Hs)
                (RN_step_at K_eq_dec Σ prog Hwb inN γ γ1 ℓ σ (sinvw_wf K_eq_dec Σ prog γ SI)
                   (sinvw_prov K_eq_dec Σ prog γ SI) (shift_atN_sinv γ SI) (comm_atN_sinv γ SI) HR Hs) H).
  Qed.

  (** From any reachable state where no fiber of the group holds a pending
      inverse, key by key. *)
  Theorem recoveryN_key_after ls0 (γ0 : State) ls γ σ :
    run_labels K_eq_dec Σ prog (@init K Σ C) ls0 = Some γ0 ->
    no_pendingN K_eq_dec Σ inN γ0 ->
    shadowN_run K_eq_dec Σ prog inN γ0 ls (store Σ γ0) = Some (γ, σ) ->
    forall k, match binds γ k, σ k with
              | Some b, Some s =>
                  (forall m, inN m = true -> pend_list K_eq_dec Σ k (pid b) (pacc Σ γ m) = []) -> bst b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros H0 P0 Hrun.
    destruct (recoveryN_after γ0 ls _ γ σ (sinvw_reach_after K_eq_dec Σ prog Hwb HUI HRA ls0 γ0 H0)
                (RN_store K_eq_dec Σ inN γ0 P0) Hrun) as (_ & HR).
    exact (RN_key K_eq_dec Σ inN γ σ HR).
  Qed.

  Theorem recoveryN_exact_after ls0 (γ0 : State) ls γ σ :
    run_labels K_eq_dec Σ prog (@init K Σ C) ls0 = Some γ0 ->
    no_pendingN K_eq_dec Σ inN γ0 ->
    shadowN_run K_eq_dec Σ prog inN γ0 ls (store Σ γ0) = Some (γ, σ) ->
    no_pendingN K_eq_dec Σ inN γ ->
    forall k, match binds γ k, σ k with
              | Some b, Some s => bst b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros H0 P0 Hrun P1 k.
    pose proof (recoveryN_key_after ls0 γ0 ls γ σ H0 P0 Hrun k) as Hk.
    destruct (binds γ k) as [b|], (σ k); try exact Hk.
    apply Hk; intros m Hm; exact (P1 m k (pid b) Hm).
  Qed.

  Corollary recoveryN_from_init_key_after ls γ σ :
    shadowN_run K_eq_dec Σ prog inN (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
    forall k, match binds γ k, σ k with
              | Some b, Some s =>
                  (forall m, inN m = true -> pend_list K_eq_dec Σ k (pid b) (pacc Σ γ m) = []) -> bst b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros Hrun.
    destruct (recoveryN_after _ ls _ γ σ (sinvw_init K_eq_dec Σ prog)
                (RN_store K_eq_dec Σ inN (@init K Σ C) (fun m k p _ => eq_refl)) Hrun) as (_ & HR).
    exact (RN_key K_eq_dec Σ inN γ σ HR).
  Qed.

  Corollary recoveryN_from_init_after ls γ σ :
    shadowN_run K_eq_dec Σ prog inN (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
    (forall m, inN m = true ->
       match fibers γ m with Some f => is_installed Σ (life f) = false | None => True end) ->
    forall k, match binds γ k, σ k with
              | Some b, Some s => bst b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros Hrun Hn k.
    pose proof (recoveryN_from_init_key_after ls γ σ Hrun k) as Hk.
    destruct (binds γ k) as [b|], (σ k); try exact Hk.
    apply Hk; intros m Hm; exact (no_pendingN_inactive K_eq_dec Σ inN γ Hn m k (pid b) Hm).
  Qed.
End GroupAfter.

(** ** The service hypothesis, by a relation on operations *)
Section GroupSummaryAfter.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Theorem summary_recovery_group_after G (inN : nat -> bool) ls (γ : @State K Σ C) σ :
    (forall a t, OpUsed Σ prog a -> WellBehaved (Σ := Σ) a t) ->
    (forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : St Σ) (g1 g2 : St Σ -> St Σ) (o1 o2 : Out Σ),
      OpUsed Σ prog a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) ->
      fun_eq (Σ := Σ) g1 g2) ->
    RevAfterFull Σ G -> Covers Σ prog G ->
    shadowN_run K_eq_dec Σ prog inN (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
    (forall m, inN m = true ->
       match fibers Σ γ m with Some f => is_installed Σ (life Σ f) = false | None => True end) ->
    forall k, match binds Σ γ k, σ k with
              | Some b, Some s => bst Σ b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros Hwb HUI HRF HG.
    apply (recoveryN_from_init_after K_eq_dec Σ prog Hwb HUI).
    intros k a b ta tb g Cab Ht Hy x Hx.
    apply (HRF a b ta tb g (HG k a b Cab) Ht Hy x).
    exact (after_mono _ _ (fun b' Cb' => HG k a b' Cb') a ta x Hx).
  Qed.
End GroupSummaryAfter.

(** ** One fiber, key by key, under [RecoveryAfter]'s hypotheses *)
Section KeyAfter.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).
  Local Notation S := (St Σ).

  Hypothesis Hwb : forall a t, OpUsed Σ prog a -> WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    OpUsed Σ prog a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HRA : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : S -> S), CoPair Σ prog k a b -> ta <> tb ->
    yields (Σ := Σ) a ta g ->
    forall x, After (CoPair Σ prog k a) a ta x -> shifted (Σ := Σ) g (run b tb x) (run b tb (g x)).

  Variable n : nat.

  Theorem recovery_key_after ls0 (γ0 : @State K Σ C) ls γ σ :
    run_labels K_eq_dec Σ prog (@init K Σ C) ls0 = Some γ0 ->
    no_pending K_eq_dec Σ n γ0 ->
    shadow_run K_eq_dec Σ prog n γ0 ls (store Σ γ0) = Some (γ, σ) ->
    forall k, match binds Σ γ k, σ k with
              | Some b, Some s => pend_list K_eq_dec Σ k (pid Σ b) (pacc Σ γ n) = [] -> bst Σ b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros H0 P0 Hrun.
    destruct (recovery_after K_eq_dec Σ prog Hwb HUI HRA n γ0 ls _ γ σ
                (sinvw_reach_after K_eq_dec Σ prog Hwb HUI HRA ls0 γ0 H0)
                (R_store K_eq_dec Σ n γ0 P0) Hrun) as (_ & HR).
    exact (R_key K_eq_dec Σ n γ σ HR).
  Qed.

  Corollary recovery_from_init_key_after ls γ σ :
    shadow_run K_eq_dec Σ prog n (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
    forall k, match binds Σ γ k, σ k with
              | Some b, Some s => pend_list K_eq_dec Σ k (pid Σ b) (pacc Σ γ n) = [] -> bst Σ b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros Hrun.
    assert (R0 : R K_eq_dec Σ n (@init K Σ C) (fun _ => None)) by (intros k'; cbn; exact I).
    destruct (recovery_after K_eq_dec Σ prog Hwb HUI HRA n _ ls _ γ σ (sinvw_init K_eq_dec Σ prog)
                R0 Hrun) as (_ & HR).
    exact (R_key K_eq_dec Σ n γ σ HR).
  Qed.
End KeyAfter.
