(** * Recovery from the confluence tier: revert-independence only after the operation (research topic 8)

    [Recovery.recovery_exact] asks revert-independence ([Recovery.Hind],
    [Service.RevertIndep]) of every pair of operations two fibers may
    perform at one key ([CoPair]): a pending inverse g of [a] must move
    past [b], and commute with [b]'s inverses, at every state. Services
    whose inverse removes a value rather than a token fail this: on
    [FrozenContrib] two equal [Put]s are not revert-independent
    ([equal_puts_not_revert_independent]); listener registration relating
    every pair is not revertible ([Tiers.listeners_not_revertible]). At an
    empty bag, [a]'s inverse would remove [b]'s entry; but that state never
    occurs while [a]'s entry is pending.

    The relativized route (docs/research/recheck.md section 3, route 1): ask the
    shift only at states reached after [a] ran, [After (CoPair k a) a t]
    ([ServiceSeq.After]), the condition the confluence tier already asks
    ([Compose.RevAfter], [StateInv]'s [HRI]), plus its failure half: where
    [b] fails, it still fails once [a] is undone ([HRA] asks [shifted]
    where [RevAfter] asks [shifted_ok]; [RevAfterFull], and
    [revafter_full_total] for services whose operations never fail).
    Nothing is asked of the commutation of inverses.

    Why that is enough. [Recovery.v] uses independence at two places only,
    now stated at the current binding state ([Recovery.ShiftAt],
    [Recovery.CommAt], with [Recovery.R_step_at]): [n]'s pending inverses,
    applied together, move past a foreign operation, and commute with a
    foreign undo. The confluence tier's invariant [StateInv.SInv] says each
    binding state is, up to ≃, its initial state followed by its pending
    operations in token order ([StateInv.INV]); the state so reached is an
    [After] state for each of them. So undoing [n]'s operations, most recent
    first, removes them from that history ([remove_owned]); moving them past
    a new operation is [HRA] at each removal ([shift_owned]); and a foreign
    undo commutes with them because both orders remove the same items from
    the same history ([comm_at_sinv]). Of [SInv] only its weak form
    [StateInv.SInvW] is used: well-formedness and provider bookkeeping in
    place of the configuration invariant [CInv0], kept by every step with no
    program hypothesis ([StateInv.sinvw_step]).

    - [recovery_after]: [SInvW] and the invariant [R] of [Recovery.v] are
      kept along any execution;
    - [recovery_from_init_after]: from the initial state, whenever [n] is
      not installed, the store is, up to ≃, what every other fiber's
      operations alone produce (the conclusion of
      [Recovery.recovery_from_init]);
    - [recovery_exact_after]: the same from any reachable state where [n]
      holds nothing pending, the shadow starting from that state's store
      (the counterpart of [Recovery.recovery_exact], whose start need only
      be well-formed);
    - [summary_recovery_after]: the same with the service hypotheses given
      by a relation [G] covering [CoPair] ([Summary.Covers]), as the summary
      theorem's tiers are;
    - [frozen_recovery], [listeners_recovery]: the two services above,
      relating every pair, get recovery exactness for any program;
    - [ex_prog]: a provider and two plugins putting the same entry. Neither
      [Hind] nor [RecoveryDep]'s narrower [HindD] holds there
      ([ex_not_hind], [ex_not_hind_dep]); [ex_recovery] does.

    [RecoveryAfterGroup.v] carries this over to a group of fibers
    ([RecoveryGroup.v]) and gives the per-key form
    ([recovery_key_after], as [Recovery.recovery_key]).

    Hypotheses, against [Recovery.recovery_from_init]: well-behaved
    operations ([Hwb], as there), uniform inverses ([HUI],
    [Compose.UniformInv]: an operation's inverse does not depend on the
    state it ran at), both asked only of operations some component body
    may perform ([OpUsed]), and [HRA] for [CoPair] pairs, in place of
    [Hind]. No
    program hypothesis (bounded bodies, complete provision, rank) is asked,
    as in [Recovery.recovery_from_init].
    [Hind] gives [HRA] ([hind_hra]: [HRA] is the shift half of
    [RevertIndep], asked at fewer states), so on services with uniform
    inverses [recovery_from_init_after] covers [Recovery.recovery_from_init];
    the only premise it adds is [HUI]. Neither theorem implies the other in
    general: [HRA] does not give [Hind] ([ex_not_hind]), and [Hind] does not
    give [HUI] (the variable store of [Tiers.v] is revertible, and its
    inverse restores the old value, so it depends on the state:
    [Tiers.store_not_confluent]).

    Relation to [RecoveryDep.v]. There the pairs (a dependent's operation,
    its provider's operation) are dropped from [Hind] ([CoPairD]); the
    other direction, the provider's pending inverse past a dependent's
    operation, stays under [Hind]. Here every [CoPair] pair, in both
    directions, is asked only [HRA]. The two are stacked in
    [RecoveryAfterLoc.v] ([recovery_dep_after]: [HRA] of [CoPairD] pairs
    only), with [StateInvLoc.v] redoing [StateInv]'s removal argument under
    [LoadFree] (the provider's operations on its provision come before any
    dependent's); the same file gives the by-fiber form of [RecoveryLoc.v]
    ([recovery_loc_after]). *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses Permutation Sorted.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Recovery
  Termination Confluence StateInv Compose Summary RecoveryDep.
From Cordis Require Import Services.Listeners Services.FrozenContrib.
Import ListNotations.

(** ** Removing one fiber's operations from a history *)
Section Remove.
  Context {Σ : Service}.
  Local Notation S := (St Σ).
  Local Notation Item := (Op Σ * nat)%type.

  Variable M : Op Σ -> Op Σ -> Prop.
  (** The operations the history may hold: well-behavedness and uniform
      inverses are asked of these only. *)
  Variable Ok : Op Σ -> Prop.
  Hypothesis Hwb : forall a t, Ok a -> WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    Ok a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  (** The shift, at states after [a], with its failure half. *)
  Hypothesis HRA : forall (a b : Op Σ) (ta tb : nat) (g : S -> S), M a b -> ta <> tb ->
    yields (Σ := Σ) a ta g ->
    forall x, After (M a) a ta x -> shifted (Σ := Σ) g (run b tb x) (run b tb (g x)).

  Lemma HRA_ok (a b : Op Σ) ta tb g : M a b -> ta <> tb -> yields (Σ := Σ) a ta g ->
    forall x, After (M a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Proof. intros Mab Ht Hy x Hx; apply shifted_ok_of, (HRA a b ta tb g Mab Ht Hy x Hx). Qed.

  (** Labels: the fiber holding the item under a token. *)
  Variable lab : nat -> option nat.
  Definition lde (x y : option nat) : {x = y} + {x <> y}.
  Proof. decide equality; apply Nat.eq_dec. Defined.

  (** The items not labelled λ. *)
  Definition drop (λ : option nat) (l : list Item) : list Item :=
    filter (fun x => if lde (lab (snd x)) λ then false else true) l.

  Lemma drop_app λ l1 l2 : drop λ (l1 ++ l2) = drop λ l1 ++ drop λ l2.
  Proof. apply filter_app. Qed.

  Lemma in_drop λ x l : In x (drop λ l) <-> In x l /\ lab (snd x) <> λ.
  Proof.
    unfold drop; rewrite filter_In.
    destruct (lde (lab (snd x)) λ); split; intros [H1 H2]; auto; try discriminate; contradiction.
  Qed.

  Lemma drop_cons_in λ x l : lab (snd x) = λ -> drop λ (x :: l) = drop λ l.
  Proof. intros E; cbn; destruct (lde (lab (snd x)) λ); [reflexivity | contradiction]. Qed.

  Lemma drop_cons_out λ x l : lab (snd x) <> λ -> drop λ (x :: l) = x :: drop λ l.
  Proof. intros E; cbn; destruct (lde (lab (snd x)) λ); [contradiction | reflexivity]. Qed.

  (** A replay that starts after [a] and runs operations [a] may meet stays
      after [a]. *)
  Lemma replay_after a t l y s :
    After (M a) a t y -> Replay l y s -> (forall b tb, In (b, tb) l -> M a b /\ tb <> t) ->
    After (M a) a t s.
  Proof.
    intros Hy H; induction H as [y|b tb l y y1 h o y2 Hr Hl IH]; intros Hm; [exact Hy|].
    destruct (Hm b tb (or_introl eq_refl)) as [Mb Ht].
    apply IH; [exact (af_step (M a) a t y b tb y1 h o Hy Mb Ht Hr)|].
    intros b' tb' Hin; exact (Hm b' tb' (or_intror Hin)).
  Qed.

  Lemma respects_apply_all (gs : list (S -> S)) :
    (forall g, In g gs -> respects (Σ := Σ) g) -> respects (Σ := Σ) (apply_all Σ gs).
  Proof.
    induction gs as [|g gs IH]; intros H x y Hxy; cbn; [exact Hxy|].
    apply IH; [intros; apply H; right; auto | apply H; [left; reflexivity | exact Hxy]].
  Qed.

  Lemma yields_respects a t g : Ok a -> yields (Σ := Σ) a t g -> respects (Σ := Σ) g.
  Proof. intros Ha (s & s' & o & Hr); exact (wb_inv a t (Hwb a t Ha) s s' g o Hr). Qed.

  (** Two shifts in a row, the second one past ≃. *)
  Lemma shifted_comp (f f' : S -> S) r0 r1 r1' r2' r2 :
    respects (Σ := Σ) f' ->
    shifted (Σ := Σ) f r0 r1 -> res_eq (Σ := Σ) r1 r1' -> shifted (Σ := Σ) f' r1' r2' ->
    res_eq (Σ := Σ) r2' r2 -> shifted (Σ := Σ) (fun x => f' (f x)) r0 r2.
  Proof.
    intros Hf' H1 E1 H2 E2.
    destruct r0 as [[[x0 h0] o0]|], r1 as [[[x1 h1] o1]|]; cbn in H1; try contradiction;
      destruct r1' as [[[x1' h1'] o1']|]; cbn in E1; try contradiction;
      destruct r2' as [[[x2' h2'] o2']|]; cbn in H2; try contradiction;
      destruct r2 as [[[x2 h2] o2]|]; cbn in E2 |- *; try contradiction; auto.
    destruct H1 as (A1 & B1 & C1), E1 as (A2 & B2 & C2), H2 as (A3 & B3 & C3), E2 as (A4 & B4 & C4).
    split; [|split].
    - transitivity x2'; [symmetry; exact A4|].
      transitivity (f' x1'); [exact A3|].
      apply Hf'; transitivity x1; [symmetry; exact A2 | exact A1].
    - intros y; transitivity (h2' y); [symmetry; apply B4|].
      transitivity (h1' y); [apply B3|]. transitivity (h1 y); [symmetry; apply B2 | apply B1].
    - congruence.
  Qed.

  Lemma shifted_transfer (f : S -> S) r0' r0 r1 r1' :
    respects (Σ := Σ) f ->
    res_eq (Σ := Σ) r0' r0 -> shifted (Σ := Σ) f r0 r1 -> res_eq (Σ := Σ) r1 r1' ->
    shifted (Σ := Σ) f r0' r1'.
  Proof.
    intros Hf E0 H E1.
    destruct r0' as [[[x0' h0'] o0']|], r0 as [[[x0 h0] o0]|]; cbn in E0; try contradiction;
      destruct r1 as [[[x1 h1] o1]|]; cbn in H; try contradiction;
      destruct r1' as [[[x1' h1'] o1']|]; cbn in E1 |- *; try contradiction; auto.
    destruct E0 as (A0 & B0 & C0), H as (A & B & Cc), E1 as (A1 & B1 & C1).
    split; [|split].
    - transitivity x1; [symmetry; exact A1|]. transitivity (f x0); [exact A|].
      apply Hf; symmetry; exact A0.
    - intros y; transitivity (h1 y); [symmetry; apply B1|].
      transitivity (h0 y); [apply B|]. symmetry; apply B0.
    - congruence.
  Qed.

  Lemma shifted_id r : shifted (Σ := Σ) (fun x => x) r r.
  Proof.
    destruct r as [[[x h] o]|]; cbn; [|exact I].
    split; [reflexivity | split; [intros y; reflexivity | reflexivity]].
  Qed.

  (** The owned items: [A] lists, most recent first, the token and inverse
      of each item of [L] labelled λ. *)
  Definition Owned (λ : option nat) (L : list Item) (A : list (nat * (S -> S))) : Prop :=
    StronglySorted lt (map snd L) /\
    StronglySorted gt (map fst A) /\
    (forall t g, In (t, g) A -> lab t = λ /\ exists a, In (a, t) L /\ yields (Σ := Σ) a t g) /\
    (forall a t, In (a, t) L -> lab t = λ -> exists g, In (t, g) A).

  Definition CrossL (L : list Item) : Prop :=
    forall x y, In x L -> In y L -> lab (snd x) <> lab (snd y) -> M (fst x) (fst y).

  Lemma crossl_incl L L' : (forall x, In x L' -> In x L) -> CrossL L -> CrossL L'.
  Proof. intros I H x y Hx Hy; apply H; auto. Qed.

  Lemma ss_lt_nodup' (l : list nat) : StronglySorted lt l -> NoDup l.
  Proof.
    induction 1 as [|x l Hs IH Hf]; constructor; [|exact IH].
    intros Hin; rewrite Forall_forall in Hf; specialize (Hf x Hin); lia.
  Qed.

  Lemma ss_mid' (l1 l2 : list nat) x y : StronglySorted lt (l1 ++ x :: l2) -> In y l2 -> x < y.
  Proof.
    induction l1 as [|z l1 IH]; cbn; intros H Hy; apply StronglySorted_inv in H as [H Hf].
    - rewrite Forall_forall in Hf; exact (Hf y Hy).
    - exact (IH H Hy).
  Qed.

  Lemma ss_drop_mid (l1 l2 : list nat) x : StronglySorted lt (l1 ++ x :: l2) -> StronglySorted lt (l1 ++ l2).
  Proof.
    induction l1 as [|z l1 IH]; cbn; intros H; apply StronglySorted_inv in H as [H Hf].
    - exact H.
    - constructor; [exact (IH H)|].
      rewrite Forall_forall in Hf |- *; intros y Hy; apply Hf, in_app_iff.
      apply in_app_iff in Hy as [Hy|Hy]; [left | right; right]; exact Hy.
  Qed.

  (** The most recent owned item splits the history: nothing after it is
      owned. *)
  Lemma owned_split λ L t1 g1 A :
    Owned λ L ((t1, g1) :: A) ->
    exists a1 l1 l2, L = l1 ++ (a1, t1) :: l2 /\ yields (Σ := Σ) a1 t1 g1 /\ lab t1 = λ /\
      (forall b tb, In (b, tb) l2 -> lab tb <> λ /\ t1 < tb) /\
      Owned λ (l1 ++ l2) A.
  Proof.
    intros (HsL & HsA & Hin & Hcomp).
    destruct (Hin t1 g1 (or_introl eq_refl)) as (Hl1 & a1 & IL & Hy).
    apply in_split in IL as (l1 & l2 & EL).
    pose proof HsL as Hs'; rewrite EL, map_app in Hs'; cbn [map] in Hs'.
    pose proof (ss_lt_nodup' _ Hs') as ND.
    pose proof (NoDup_remove_2 _ _ _ ND) as NT; rewrite <- map_app in NT.
    cbn [map] in HsA; apply StronglySorted_inv in HsA as [HsA HfA].
    rewrite Forall_forall in HfA.
    assert (Hl2 : forall b tb, In (b, tb) l2 -> lab tb <> λ /\ t1 < tb).
    { intros b tb I; pose proof (ss_mid' _ _ _ _ Hs' (in_map snd _ _ I)) as Hlt; cbn in Hlt.
      split; [|exact Hlt]; intros El.
      assert (IL : In (b, tb) L) by (rewrite EL; apply in_or_app; right; right; exact I).
      destruct (Hcomp b tb IL El) as (g & [E|IA]).
      - injection E as -> _; lia.
      - pose proof (HfA tb (in_map fst _ _ IA)) as X; cbn in X; lia. }
    exists a1, l1, l2; split; [exact EL|]; split; [exact Hy|]; split; [exact Hl1|]; split; [exact Hl2|].
    split; [rewrite map_app; exact (ss_drop_mid _ _ _ Hs')|]; split; [exact HsA|]; split.
    - intros t g IA; destruct (Hin t g (or_intror IA)) as (El & a & I & Hy').
      split; [exact El|]; exists a; split; [|exact Hy'].
      assert (Ht : t <> t1) by (pose proof (HfA t (in_map fst _ _ IA)) as X; cbn in X; lia).
      rewrite EL in I; apply in_app_iff in I as [I|[E|I]]; apply in_or_app;
        [left; exact I | injection E as _ E; congruence | right; exact I].
    - intros a t I El.
      assert (IL : In (a, t) L) by
        (rewrite EL; apply in_app_iff in I as [I|I]; apply in_or_app; [left | right; right]; exact I).
      destruct (Hcomp a t IL El) as (g & [E|IA]); [|eauto].
      injection E as -> _; exfalso; apply NT; exact (in_map snd _ _ I).
  Qed.

  Lemma owned_respects λ L A : AllP Ok L -> Owned λ L A -> forall g, In g (map snd A) -> respects (Σ := Σ) g.
  Proof.
    intros HP (_ & _ & Hin & _) g I; apply in_map_iff in I as ([t g'] & <- & I); cbn.
    destruct (Hin t g' I) as (_ & a & IL & Hy); exact (yields_respects a t g' (HP _ IL) Hy).
  Qed.

  Lemma allp_mid (l1 l2 : list Item) x : AllP Ok (l1 ++ x :: l2) -> AllP Ok (l1 ++ l2).
  Proof.
    apply allp_incl; intros y I; apply in_app_iff in I as [I|I]; apply in_or_app; [left | right; right]; exact I.
  Qed.

  Lemma drop_owned_split λ (l1 l2 : list Item) a1 t1 :
    lab t1 = λ -> (forall b tb, In (b, tb) l2 -> lab tb <> λ /\ t1 < tb) ->
    drop λ (l1 ++ (a1, t1) :: l2) = drop λ (l1 ++ l2).
  Proof.
    intros El _; rewrite !drop_app, (drop_cons_in λ (a1, t1) l2 El); reflexivity.
  Qed.

  (** Undoing the owned items, most recent first, removes them from the
      history. *)
  Theorem remove_owned λ L A s0 s :
    AllP Ok L -> CrossL L -> Owned λ L A -> Replay L s0 s ->
    exists s', Replay (drop λ L) s0 s' /\ apply_all Σ (map snd A) s ≃ s'.
  Proof.
    revert L s; induction A as [|[t1 g1] A IH]; intros L s HP HC HO H.
    - (* nothing owned: dropping changes nothing *)
      assert (E : drop λ L = L).
      { destruct HO as (_ & _ & _ & Hcomp).
        unfold drop; apply forallb_filter_id, forallb_forall; intros [a t] I; cbn.
        destruct (lde (lab t) λ) as [El|]; [|reflexivity].
        destruct (Hcomp a t I El) as (g & []). }
      rewrite E; exists s; split; [exact H | reflexivity].
    - destruct (owned_split λ L t1 g1 A HO) as (a1 & l1 & l2 & EL & Hy & El & Hl2 & HO').
      subst L.
      assert (Hm : forall b tb, In (b, tb) l2 -> M a1 b /\ tb <> t1).
      { intros b tb I; destruct (Hl2 b tb I) as [Hn Hlt]; split; [|lia].
        apply (HC (a1, t1) (b, tb)); [apply in_or_app; right; left; reflexivity
                                     | apply in_or_app; right; right; exact I | cbn; congruence]. }
      destruct (replay_remove_on M Ok Hwb HUI
                  HRA_ok a1 t1 g1 l1 l2 s0 s HP Hm Hy H) as (s1 & R1 & E1).
      assert (HC' : CrossL (l1 ++ l2)).
      { apply (crossl_incl (l1 ++ (a1, t1) :: l2)); [|exact HC].
        intros y I; apply in_app_iff in I as [I|I]; apply in_or_app; [left | right; right]; exact I. }
      destruct (IH (l1 ++ l2) s1 (allp_mid _ _ _ HP) HC' HO' R1) as (s' & R' & E').
      exists s'; split; [rewrite (drop_owned_split λ l1 l2 a1 t1 El Hl2); exact R'|].
      cbn [map apply_all].
      transitivity (apply_all Σ (map snd A) s1); [|exact E'].
      apply (respects_apply_all _ (owned_respects λ _ A (allp_mid _ _ _ HP) HO')); exact E1.
  Qed.

  (** Undoing the owned items moves past an operation that every owned
      operation may meet. *)
  Theorem shift_owned λ L A s0 s b T :
    AllP Ok L -> Ok b -> CrossL L -> Owned λ L A -> Replay L s0 s ->
    (forall t g a, In (t, g) A -> In (a, t) L -> M a b) ->
    (forall t g, In (t, g) A -> t <> T) ->
    shifted (Σ := Σ) (apply_all Σ (map snd A)) (run b T s) (run b T (apply_all Σ (map snd A) s)).
  Proof.
    revert L s; induction A as [|[t1 g1] A IH]; intros L s HP Okb HC HO H Hb HT.
    - cbn [map apply_all]; apply shifted_id.
    - destruct (owned_split λ L t1 g1 A HO) as (a1 & l1 & l2 & EL & Hy & El & Hl2 & HO').
      subst L.
      assert (Hm : forall b' tb, In (b', tb) l2 -> M a1 b' /\ tb <> t1).
      { intros b' tb I; destruct (Hl2 b' tb I) as [Hn Hlt]; split; [|lia].
        apply (HC (a1, t1) (b', tb)); [apply in_or_app; right; left; reflexivity
                                      | apply in_or_app; right; right; exact I | cbn; congruence]. }
      apply replay_app in H as H'; destruct H' as (y & Hy1 & H2).
      inversion H2 as [|a' t' l' y' y1 g' o s2' Hr Hl]; subst.
      assert (Haft : After (M a1) a1 t1 s)
        by exact (replay_after a1 t1 l2 y1 s (af_run (M a1) a1 t1 y y1 g' o Hr) Hl Hm).
      assert (Mb : M a1 b) by (apply (Hb t1 g1 a1 (or_introl eq_refl)); apply in_or_app; right; left; reflexivity).
      pose proof (HRA a1 b t1 T g1 Mb (HT t1 g1 (or_introl eq_refl)) Hy s Haft) as Sh1.
      destruct (replay_remove_on M Ok Hwb HUI
                  HRA_ok a1 t1 g1 l1 l2 s0 s HP Hm Hy H) as (s1 & R1 & E1).
      assert (HC' : CrossL (l1 ++ l2)).
      { apply (crossl_incl (l1 ++ (a1, t1) :: l2)); [|exact HC].
        intros y0 I; apply in_app_iff in I as [I|I]; apply in_or_app; [left | right; right]; exact I. }
      assert (Hb' : forall t g a, In (t, g) A -> In (a, t) (l1 ++ l2) -> M a b).
      { intros t g a IA I; apply (Hb t g a (or_intror IA)).
        apply in_app_iff in I as [I|I]; apply in_or_app; [left | right; right]; exact I. }
      pose proof (IH (l1 ++ l2) s1 (allp_mid _ _ _ HP) Okb HC' HO' R1 Hb' (fun t g IA => HT t g (or_intror IA))) as Sh2.
      pose proof (respects_apply_all _ (owned_respects _ _ A (allp_mid _ _ _ HP) HO')) as Hres.
      cbn [map apply_all].
      apply (shifted_comp g1 (apply_all Σ (map snd A)) _ _ (run b T s1)
               (run b T (apply_all Σ (map snd A) s1)) _ Hres Sh1).
      + apply (wb_respects b T (Hwb b T Okb)); exact E1.
      + exact Sh2.
      + apply (wb_respects b T (Hwb b T Okb)); apply Hres; symmetry; exact E1.
  Qed.
End Remove.

(** ** In the calculus *)
Section RecoveryAfter.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation S := (St Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation oplog := (oplog Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation pid := (pid Σ).
  Local Notation bst := (bst Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation CoPair := (CoPair Σ prog).

  Local Notation OpUsed := (OpUsed Σ prog).
  (** Well behaved, uniform inverses: asked only of operations some
      component body may perform. *)
  Hypothesis Hwb : forall a t, OpUsed a -> WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    OpUsed a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HRA : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : S -> S), CoPair k a b -> ta <> tb ->
    yields (Σ := Σ) a ta g ->
    forall x, After (CoPair k a) a ta x -> shifted (Σ := Σ) g (run b tb x) (run b tb (g x)).

  Local Notation SInvW := (SInvW K_eq_dec Σ prog).

  Lemma sinv_step_after (γ γ' : State) ℓ : SInvW γ -> step γ ℓ = Some γ' -> SInvW γ'.
  Proof.
    exact (sinvw_step K_eq_dec Σ prog Hwb HUI
             (fun k a b ta tb g Hc Ht Hy x Hx => shifted_ok_of g _ _ (HRA k a b ta tb g Hc Ht Hy x Hx))
             γ γ' ℓ).
  Qed.

  (** *** A fiber's items on one binding, with their tokens *)
  Fixpoint pitems (k : K) (p : nat) (l : list (Undo Σ)) : list (nat * (S -> S)) :=
    match l with
    | [] => []
    | UOp _ k' p' t g :: l' =>
        if keqb K_eq_dec k' k && Nat.eqb p' p then (t, g) :: pitems k p l' else pitems k p l'
    | _ :: l' => pitems k p l'
    end.

  Lemma pitems_snd k p l : map snd (pitems k p l) = pend_list K_eq_dec Σ k p l.
  Proof.
    induction l as [|[k' p' t g|k' p'|m] l IH]; cbn; [reflexivity| |exact IH|exact IH].
    destruct (keqb K_eq_dec k' k && Nat.eqb p' p); cbn; [f_equal|]; exact IH.
  Qed.

  Lemma in_pitems k p l t g : In (t, g) (pitems k p l) <-> In (UOp Σ k p t g) l.
  Proof.
    induction l as [|[k' p' t' g'|k' p'|m] l IH]; cbn; [tauto| | |].
    - destruct (keqb K_eq_dec k' k && Nat.eqb p' p) eqn:E; cbn; rewrite IH.
      + apply andb_true_iff in E as [E1 E2]; unfold keqb in E1.
        destruct (K_eq_dec k' k) as [->|]; [|discriminate]; apply Nat.eqb_eq in E2; subst p'.
        split; intros [H|H]; auto; injection H as -> ->; left; reflexivity.
      + split; [intros H; right; exact H|]; intros [H|H]; [|exact H].
        injection H as -> -> -> ->; rewrite keqb_refl, Nat.eqb_refl in E; discriminate.
    - rewrite IH; split; [intros H; right; exact H | intros [H|H]; [discriminate | exact H]].
    - rewrite IH; split; [intros H; right; exact H | intros [H|H]; [discriminate | exact H]].
  Qed.

  Lemma pitems_sorted k p l :
    StronglySorted gt (map (itok Σ) (uops Σ l)) -> StronglySorted gt (map fst (pitems k p l)).
  Proof.
    induction l as [|[k' p' t g|k' p'|m] l IH]; cbn; intros H; [constructor| |exact (IH H)|exact (IH H)].
    apply StronglySorted_inv in H as [H Hf].
    destruct (keqb K_eq_dec k' k && Nat.eqb p' p); cbn; [|exact (IH H)].
    constructor; [exact (IH H)|].
    rewrite Forall_forall in Hf |- *; intros t' It.
    apply in_map_iff in It as ([t1 g1] & <- & I); cbn.
    apply in_pitems in I.
    apply (Hf (itok Σ (k, p, t1, g1))), in_map, in_uops; exact I.
  Qed.

  (** *** The owned items of a fiber on a binding *)
  Lemma owned_at (γ : State) k b L m :
    SInvW γ -> binds γ k = Some b -> PendList Σ γ k (pid b) L ->
    Owned (tokOwner Σ γ) (Some m) L (pitems k (pid b) (pacc Σ γ m)).
  Proof.
    intros SI Hb [HsL HL].
    split; [exact HsL|]; split; [|split].
    - unfold pacc; destruct (fibers γ m) as [fm|] eqn:Hm; [|constructor].
      apply pitems_sorted; exact (proj1 (sw_gf _ _ _ _ SI m fm Hm)).
    - intros t g I; unfold pacc in I; destruct (fibers γ m) as [fm|] eqn:Hm; [|destruct I].
      apply in_pitems in I.
      assert (Iu : In (k, pid b, t, g) (uacc Σ fm)) by (apply in_uops; exact I).
      split; [exact (tokOwner_spec_w K_eq_dec Σ prog γ m fm k (pid b) t g SI Hm Iu)|].
      destruct (proj2 (sw_gf _ _ _ _ SI m fm Hm) k (pid b) t g Iu) as (a & Ha & _ & sx & sx' & ox & Hx).
      exists a; split; [apply HL; split; [exists m, fm, g; auto | exact Ha]|].
      exists sx, sx', ox; exact Hx.
    - intros a t I El.
      apply HL in I as [(m' & fm & g & Hm & Iu) _].
      rewrite (tokOwner_spec_w K_eq_dec Σ prog γ m' fm k (pid b) t g SI Hm Iu) in El.
      injection El as ->.
      exists g; unfold pacc; rewrite Hm; apply in_pitems, in_uops; exact Iu.
  Qed.

  Lemma owned_remove_other (lab : nat -> option nat) λ l1 bb t l2 (A : list (nat * (S -> S))) :
    Owned (Σ := Σ) lab λ (l1 ++ (bb, t) :: l2) A -> lab t <> λ -> Owned lab λ (l1 ++ l2) A.
  Proof.
    intros (HsL & HsA & Hin & Hcomp) Hl.
    split; [rewrite map_app in HsL |- *; cbn [map] in HsL; exact (ss_drop_mid _ _ _ HsL)|].
    split; [exact HsA|]; split.
    - intros t' g I; destruct (Hin t' g I) as (El & a & IL & Hy); split; [exact El|].
      exists a; split; [|exact Hy].
      apply in_app_iff in IL as [IL|[E|IL]]; apply in_or_app;
        [left; exact IL | injection E as _ <-; contradiction | right; exact IL].
    - intros a t' I El; apply (Hcomp a t'); [|exact El].
      apply in_app_iff in I as [I|I]; apply in_or_app; [left | right; right]; exact I.
  Qed.

  Variable n : nat.

  (** *** The two places, from the invariant *)
  Theorem shift_at_sinv (γ : State) : SInvW γ -> ShiftAt K_eq_dec Σ prog n γ.
  Proof.
    intros SI x f k a κ acc w b Hx Hl Hxn Hob.
    pose proof (op_binding_spec K_eq_dec Σ prog γ x f k w b Hob) as Hb.
    destruct (sw_inv _ _ _ _ SI k b Hb) as (s0 & L & s & _ & HPL & Rp & Eq).
    pose proof (owned_at γ k b L n SI Hb HPL) as HO.
    pose proof (pend_cross_w K_eq_dec Σ prog γ k (pid b) L SI HPL) as HC.
    pose proof (loading_op Σ prog γ x f k a κ acc w (sinvw_prov K_eq_dec Σ prog γ SI) Hx Hl) as Ha.
    set (A := pitems k (pid b) (pacc Σ γ n)) in *.
    assert (Hb' : forall t g a', In (t, g) A -> In (a', t) L -> CoPair k a' a).
    { intros t g a' IA IL; unfold A, pacc in IA.
      destruct (fibers γ n) as [fn|] eqn:Hn; [|destruct IA].
      apply in_pitems in IA.
      assert (Iu : In (k, pid b, t, g) (uacc Σ fn)) by (apply in_uops; exact IA).
      destruct (proj2 (sw_gf _ _ _ _ SI n fn Hn) k (pid b) t g Iu) as (a1 & Ha1 & Hop & _).
      apply (proj2 HPL) in IL as [_ Ha'].
      rewrite Ha1 in Ha'; injection Ha' as <-.
      exact (copair_fibers_w K_eq_dec Σ prog γ n fn x f k a1 a SI (fun E => Hxn (eq_sym E)) Hn Hx Hop Ha). }
    assert (HT : forall t g, In (t, g) A -> t <> next γ).
    { intros t g IA; unfold A, pacc in IA.
      destruct (fibers γ n) as [fn|] eqn:Hn; [|destruct IA].
      apply in_pitems in IA.
      assert (Iu : In (k, pid b, t, g) (uacc Σ fn)) by (apply in_uops; exact IA).
      pose proof (proj2 (uacc_bound_w K_eq_dec Σ prog γ n fn k (pid b) t g SI Hn Iu)); lia. }
    pose proof (pend_used_w K_eq_dec Σ prog γ k (pid b) L SI HPL) as HP.
    pose proof (opat_used Σ prog _ _ _ Ha) as Ua.
    pose proof (shift_owned (CoPair k) OpUsed Hwb HUI (HRA k) (tokOwner Σ γ) (Some n) L A s0 s
                  a (next γ) HP Ua HC HO Rp Hb' HT) as Sh.
    unfold A in Sh; rewrite pitems_snd in Sh.
    pose proof (respects_apply_all (pend_list K_eq_dec Σ k (pid b) (pacc Σ γ n))) as Hres.
    assert (Hres' : respects (Σ := Σ) (apply_all Σ (pend_list K_eq_dec Σ k (pid b) (pacc Σ γ n)))).
    { apply Hres; rewrite <- pitems_snd; exact (owned_respects OpUsed Hwb _ _ _ _ HP HO). }
    apply (shifted_transfer _ _ (run a (next γ) s) (run a (next γ) (apply_all Σ (pend_list K_eq_dec Σ k (pid b) (pacc Σ γ n)) s)) _ Hres');
      [| exact Sh |].
    - apply (wb_respects a (next γ) (Hwb a (next γ) Ua)); exact Eq.
    - apply (wb_respects a (next γ) (Hwb a (next γ) Ua)); apply Hres'; symmetry; exact Eq.
  Qed.

  Theorem comm_at_sinv (γ : State) : SInvW γ -> CommAt K_eq_dec Σ n γ.
  Proof.
    intros SI x f k t h acc w z b Hx Hl Hxn Hh Hb.
    destruct (sw_inv _ _ _ _ SI k b Hb) as (s0 & L & s & _ & HPL & Rp & Eq).
    pose proof (owned_at γ k b L n SI Hb HPL) as HO.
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
    rewrite EL in Rp, HP.
    pose proof (opat_used Σ prog _ _ _ Hopb) as Ub.
    destruct (replay_remove_on (CoPair k) OpUsed Hwb HUI
                (HRA_ok (CoPair k) (HRA k)) bb t h l1 l2 s0 s HP Hm Hyh Rp) as (s1 & R1 & E1).
    assert (Hn : lab t <> Some n) by (rewrite Hlt; intros E; injection E as E; exact (Hxn E)).
    rewrite EL in HO, HC.
    pose proof (owned_remove_other lab (Some n) l1 bb t l2 _ HO Hn) as HO'.
    assert (HC' : CrossL (CoPair k) lab (l1 ++ l2)).
    { apply (crossl_incl (CoPair k) lab (l1 ++ (bb, t) :: l2)); [|exact HC].
      intros y I; apply in_app_iff in I as [I|I]; apply in_or_app; [left | right; right]; exact I. }
    destruct (remove_owned (CoPair k) OpUsed Hwb HUI (HRA k) lab (Some n) _ _ s0 s1
                (allp_mid OpUsed _ _ _ HP) HC' HO' R1) as (s2 & R2 & E2).
    destruct (remove_owned (CoPair k) OpUsed Hwb HUI (HRA k) lab (Some n) _ _ s0 s HP HC HO Rp) as (s3 & R3 & E3).
    rewrite drop_app, (drop_cons_out lab (Some n) (bb, t) l2 Hn) in R3.
    assert (Hm' : forall c tc, In (c, tc) (drop lab (Some n) l2) -> CoPair k bb c /\ tc <> t).
    { intros c tc I; apply in_drop in I as [I _]; exact (Hm c tc I). }
    assert (HP3 : AllP OpUsed (drop lab (Some n) l1 ++ (bb, t) :: drop lab (Some n) l2)).
    { refine (allp_incl OpUsed _ _ _ HP); intros y I.
      apply in_app_iff in I as [I|[<-|I]]; apply in_or_app;
        [left; exact (proj1 (proj1 (in_drop lab _ _ _) I)) | right; left; reflexivity
        | right; right; exact (proj1 (proj1 (in_drop lab _ _ _) I))]. }
    destruct (replay_remove_on (CoPair k) OpUsed Hwb HUI
                (HRA_ok (CoPair k) (HRA k)) bb t h _ _ s0 s3 HP3 Hm' Hyh R3) as (s4 & R4 & E4).
    rewrite drop_app in R2.
    pose proof (replay_det _ _ _ _ R2 R4) as E24.
    pose proof (owned_respects OpUsed Hwb _ _ _ _ HP HO) as HG.
    rewrite pitems_snd in HG, E2, E3.
    pose proof (respects_apply_all _ HG) as Hres.
    pose proof (yields_respects OpUsed Hwb bb t h Ub Hyh) as Hhr.
    transitivity s2.
    - transitivity (apply_all Σ (pend_list K_eq_dec Σ k (pid b) (pacc Σ γ n)) (h s)).
      + apply Hres, Hhr; exact Eq.
      + transitivity (apply_all Σ (pend_list K_eq_dec Σ k (pid b) (pacc Σ γ n)) s1); [apply Hres; exact E1 | exact E2].
    - transitivity s4; [exact E24|].
      symmetry; transitivity (h s3); [|exact E4].
      apply Hhr; transitivity (apply_all Σ (pend_list K_eq_dec Σ k (pid b) (pacc Σ γ n)) s); [apply Hres; exact Eq | exact E3].
  Qed.

  (** *** Recovery exactness *)
  Theorem recovery_after (γ : State) ls σ γ' σ' :
    SInvW γ -> R K_eq_dec Σ n γ σ ->
    shadow_run K_eq_dec Σ prog n γ ls σ = Some (γ', σ') ->
    SInvW γ' /\ R K_eq_dec Σ n γ' σ'.
  Proof.
    revert γ σ; induction ls as [|ℓ ls IH]; cbn; intros γ σ SI HR H.
    - injection H as <- <-; auto.
    - destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      apply (IH γ1 _ (sinv_step_after γ γ1 ℓ SI Hs)
                (R_step_at K_eq_dec Σ prog Hwb n γ γ1 ℓ σ (sinvw_wf K_eq_dec Σ prog γ SI)
                   (sinvw_prov K_eq_dec Σ prog γ SI) (shift_at_sinv γ SI) (comm_at_sinv γ SI) HR Hs) H).
  Qed.

  Corollary recovery_from_init_after ls (γ : State) σ :
    shadow_run K_eq_dec Σ prog n (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
    match fibers γ n with Some f => is_installed Σ (life f) = false | None => True end ->
    forall k, match binds γ k, σ k with
              | Some b, Some s => bst b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros Hrun Hn k.
    assert (R0 : R K_eq_dec Σ n (@init K Σ C) (fun _ => None)) by (intros k'; cbn; exact I).
    destruct (recovery_after _ ls _ γ σ (sinvw_init K_eq_dec Σ prog) R0 Hrun) as (_ & HR).
    specialize (HR k); unfold Rk, pend in HR.
    destruct (binds γ k) as [b|]; [|exact HR].
    rewrite (no_pending_inactive K_eq_dec Σ n γ Hn) in HR; exact HR.
  Qed.

  (** From any reachable state where [n] holds nothing pending, not only
      from the initial state: the counterpart of [Recovery.recovery_exact],
      whose start is any [WF] and [Prov] state. Here the start must be
      reachable, so that [SInvW] holds there. *)
  Lemma sinvw_reach_after ls (γ : State) :
    run_labels K_eq_dec Σ prog (@init K Σ C) ls = Some γ -> SInvW γ.
  Proof.
    assert (G : forall ls γ0 γ, SInvW γ0 -> run_labels K_eq_dec Σ prog γ0 ls = Some γ -> SInvW γ).
    { induction ls0 as [|l ls0 IH]; cbn; intros γ0 γ1 S0 H; [congruence|].
      destruct (step γ0 l) as [γ'|] eqn:E; [|discriminate].
      exact (IH γ' γ1 (sinv_step_after γ0 γ' l S0 E) H). }
    intros H; exact (G ls _ γ (sinvw_init K_eq_dec Σ prog) H).
  Qed.

  Theorem recovery_exact_after ls0 (γ0 : State) ls γ σ :
    run_labels K_eq_dec Σ prog (@init K Σ C) ls0 = Some γ0 ->
    no_pending K_eq_dec Σ n γ0 ->
    shadow_run K_eq_dec Σ prog n γ0 ls (store Σ γ0) = Some (γ, σ) ->
    no_pending K_eq_dec Σ n γ ->
    forall k, match binds γ k, σ k with
              | Some b, Some s => bst b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros H0 P0 Hrun P1 k.
    destruct (recovery_after γ0 ls _ γ σ (sinvw_reach_after ls0 γ0 H0)
                (R_store K_eq_dec Σ n γ0 P0) Hrun) as (_ & HR).
    specialize (HR k); unfold Rk, pend in HR.
    destruct (binds γ k) as [b|]; [rewrite P1 in HR|]; exact HR.
  Qed.
End RecoveryAfter.

(** ** [Hind] gives [HRA]

    The hypothesis of [Recovery.recovery_from_init] gives the shift asked
    here: [HRA] is the shift half of [Service.RevertIndep], asked only at
    [After] states. So on services with uniform inverses ([HUI]),
    [recovery_from_init_after] covers [Recovery.recovery_from_init]. *)
Section HindHRA.
  Context {K : Type} (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Lemma hind_hra :
    (forall k a b ta tb, CoPair Σ prog k a b -> ta <> tb -> RevertIndep (Σ := Σ) a ta b tb) ->
    forall (k : K) (a b : Op Σ) (ta tb : nat) (g : St Σ -> St Σ), CoPair Σ prog k a b -> ta <> tb ->
      yields (Σ := Σ) a ta g ->
      forall x, After (CoPair Σ prog k a) a ta x -> shifted (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Proof. intros H k a b ta tb g Hc Ht Hy x _; exact (proj1 (H k a b ta tb Hc Ht g Hy) x). Qed.
End HindHRA.

(** ** The service hypothesis, by a relation on operations *)

(** [Compose.RevAfter] with the failure half: where [b] fails after [a], it
    still fails once [a] is undone. *)
Definition RevAfterFull (Σ : Service) (G : Op Σ -> Op Σ -> Prop) : Prop :=
  forall (a b : Op Σ) (ta tb : nat) (g : St Σ -> St Σ), G a b -> ta <> tb ->
    yields (Σ := Σ) a ta g ->
    forall x, After (G a) a ta x -> shifted (Σ := Σ) g (run b tb x) (run b tb (g x)).

(** For a service whose operations never fail, it is [RevAfter]. *)
Lemma revafter_full_total (Σ : Service) G :
  RevAfter Σ G -> (forall a t s, @run Σ a t s <> None) -> RevAfterFull Σ G.
Proof.
  intros H T a b ta tb g Gab Ht Hy x Hx.
  pose proof (H a b ta tb g Gab Ht Hy x Hx) as Hs.
  destruct (run b tb x) as [[[x1 h] o]|] eqn:E1; [|exfalso; exact (T b tb x E1)].
  destruct (run b tb (g x)) as [[[x2 h'] o']|] eqn:E2; [exact Hs|exfalso; exact (T b tb (g x) E2)].
Qed.

Section SummaryAfter.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  (** The recovery tier from the confluence tier's service hypotheses (with
      the failure half, and without commutation or token irrelevance), for
      any program. *)
  Theorem summary_recovery_after G n ls (γ : @State K Σ C) σ :
    (forall a t, OpUsed Σ prog a -> WellBehaved (Σ := Σ) a t) ->
    (forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : St Σ) (g1 g2 : St Σ -> St Σ) (o1 o2 : Out Σ),
      OpUsed Σ prog a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) ->
      fun_eq (Σ := Σ) g1 g2) ->
    RevAfterFull Σ G -> Covers Σ prog G ->
    shadow_run K_eq_dec Σ prog n (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
    match fibers Σ γ n with Some f => is_installed Σ (life Σ f) = false | None => True end ->
    forall k, match binds Σ γ k, σ k with
              | Some b, Some s => bst Σ b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros Hwb HUI HRF HG.
    apply (recovery_from_init_after K_eq_dec Σ prog Hwb HUI); clear n ls γ σ.
    intros k a b ta tb g Cab Ht Hy x Hx.
    apply (HRF a b ta tb g (HG k a b Cab) Ht Hy x).
    exact (after_mono _ _ (fun b' Cb' => HG k a b' Cb') a ta x Hx).
  Qed.
End SummaryAfter.

(** ** Two services that are not revertible relating every pair *)
Section Instances.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context {Cn : Type}.

  (** Frozen data and a bag of contributions: any program, however its
      components put equal entries. *)
  Theorem frozen_recovery (F Cc : Type) (c_eq_dec : forall x y : Cc, {x = y} + {x <> y})
      (prog : Cn -> @Component K (FrozenContrib F Cc c_eq_dec) Cn) n ls γ σ :
    shadow_run K_eq_dec _ prog n (@init K _ Cn) ls (fun _ => None) = Some (γ, σ) ->
    match fibers _ γ n with Some f => is_installed _ (life _ f) = false | None => True end ->
    forall k, match binds _ γ k, σ k with
              | Some b, Some s => bst _ b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    apply (summary_recovery_after K_eq_dec _ prog (fun _ _ => True)).
    - intros a t _; exact (frozen_well_behaved F Cc c_eq_dec a t).
    - intros a t s1 s2 s1' s2' g1 g2 o1 o2 _; exact (frozen_inverse_uniform F Cc c_eq_dec a t s1 s2 s1' s2' g1 g2 o1 o2).
    - apply revafter_full_total; [exact (frozen_revert_after F Cc c_eq_dec)|].
      intros [|c] t s'; discriminate.
    - intros k a b _; exact I.
  Qed.

  (** Listener registration, relating every pair: two plugins may register
      the same callback. *)
  Theorem listeners_recovery (Cb : Type) (cb_eq_dec : forall x y : Cb, {x = y} + {x <> y})
      (prog : Cn -> @Component K (Listeners Cb cb_eq_dec) Cn) n ls γ σ :
    shadow_run K_eq_dec _ prog n (@init K _ Cn) ls (fun _ => None) = Some (γ, σ) ->
    match fibers _ γ n with Some f => is_installed _ (life _ f) = false | None => True end ->
    forall k, match binds _ γ k, σ k with
              | Some b, Some s => bst _ b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    apply (summary_recovery_after K_eq_dec _ prog (fun _ _ => True)).
    - intros a t _; exact (listeners_well_behaved Cb cb_eq_dec a t).
    - intros a t s1 s2 s1' s2' g1 g2 o1 o2 _; exact (listeners_inverse_uniform Cb cb_eq_dec a t s1 s2 s1' s2' g1 g2 o1 o2).
    - intros a b ta tb g _ _ Hy x Hx; exact (listeners_revert_after Cb cb_eq_dec _ a b ta tb g Hy x Hx).
    - intros k a b _; exact I.
  Qed.
End Instances.

(** ** A program the old theorem does not cover

    A provider supplies frozen data [f0] and an empty bag at one key; two
    plugins depend on it and each puts the same entry [c]. The pair (put c,
    put c) meets at the key, and it is not revert-independent, so no
    hypothesis of [Recovery.recovery_from_init] (or of
    [RecoveryDep.recovery_from_init_dep], where neither plugin provides the
    key) holds; [frozen_recovery] applies. *)
Section Example.
  Context (F Cc : Type) (c_eq_dec : forall x y : Cc, {x = y} + {x <> y}) (f0 : F) (c : Cc).
  Local Notation FC := (FrozenContrib F Cc c_eq_dec).

  Definition ex_prog (i : nat) : @Component unit FC nat :=
    match i with
    | 0 => mkComponent [] [tt] (PProvide tt ((f0, []) : St FC) PDone) []
    | _ => mkComponent [tt] [] (POp tt (FrozenPut Cc c : Op FC) (fun _ => PDone)) []
    end.

  Lemma unit_eq_dec (x y : unit) : {x = y} + {x <> y}.
  Proof. left; destruct x, y; reflexivity. Qed.

  Lemma ex_copair : CoPair FC ex_prog tt (FrozenPut Cc c) (FrozenPut Cc c).
  Proof.
    exists 1, 2; cbn; split; [apply at_here|]; split; [apply at_here|].
    intros k' [].
  Qed.

  Theorem ex_not_hind :
    ~ (forall k a b ta tb, CoPair FC ex_prog k a b -> ta <> tb -> RevertIndep (Σ := FC) a ta b tb).
  Proof.
    intros H.
    exact (equal_puts_not_revert_independent F Cc c_eq_dec f0 c 0 1 (H tt _ _ 0 1 ex_copair ltac:(discriminate))).
  Qed.

  Theorem ex_not_hind_dep :
    ~ (forall k a b ta tb, RecoveryDep.CoPairD FC ex_prog k a b -> ta <> tb -> RevertIndep (Σ := FC) a ta b tb).
  Proof.
    intros H; apply (equal_puts_not_revert_independent F Cc c_eq_dec f0 c 0 1).
    apply (H tt); [|discriminate].
    exists 1, 2; cbn; split; [apply at_here|]; split; [apply at_here|]; split.
    - intros k' [].
    - intros [_ []].
  Qed.

  Theorem ex_recovery n ls γ σ :
    shadow_run unit_eq_dec FC ex_prog n (@init unit FC nat) ls (fun _ => None) = Some (γ, σ) ->
    match fibers FC γ n with Some f => is_installed FC (life FC f) = false | None => True end ->
    forall k, match binds FC γ k, σ k with
              | Some b, Some s => bst FC b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof. exact (frozen_recovery unit_eq_dec F Cc c_eq_dec ex_prog n ls γ σ). Qed.
End Example.

Print Assumptions recovery_after.
Print Assumptions recovery_from_init_after.
Print Assumptions recovery_exact_after.
Print Assumptions hind_hra.
Print Assumptions summary_recovery_after.
Print Assumptions frozen_recovery.
Print Assumptions listeners_recovery.
Print Assumptions ex_not_hind.
Print Assumptions ex_not_hind_dep.
Print Assumptions ex_recovery.
