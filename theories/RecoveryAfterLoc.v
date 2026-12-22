(** * Recovery from the confluence tier, by fiber and without the dependent pairs

    [RecoveryAfter.v] replaces [Recovery]'s [Hind] by [HRA]: the shift of
    an inverse past an operation, with its failure half, asked only at
    states after the operation ([ServiceSeq.After]), for every [CoPair]
    pair. Its argument has two parts.

    1. The state invariant [StateInv.SInvW]: each binding state is its
       initial state followed by its pending operations. Any fiber's undo
       removes its item from the middle of that history, past later items
       of every other fiber, so keeping the invariant asks [HRI] (the shift
       without the failure half) of the pairs of all fibers, not only of
       those where [n] takes part.
    2. [n]'s pending inverses move past a foreign operation
       ([RecoveryAfter.shift_owned]) and commute with a foreign undo
       ([RecoveryAfter.comm_at_sinv]). The failure half is used only in
       the first, and only for pairs ([n]'s operation, the foreign one).

    [StateInvLoc.SInvL] narrows the first part by key and to
    [RecoveryDep.CoPairD] pairs; [remove_owned_ok] and [shift_owned_full]
    redo the second with the failure half asked of the pairs it is used
    at, and with crossing pairs taken in token order ([CrossLT]), as
    [CoPairD] is not symmetric. Two theorems follow.

    - By fiber, the After counterpart of [RecoveryLoc.v]
      ([recovery_loc_after], [recovery_loc_from_init_after],
      [recovery_loc_seen_after], [recovery_key_loc_after],
      [recovery_exact_loc_after]). For [n] of component [cn] and keys [kn]
      holding every key [cn] may operate at: [Hwb], [HUI] at keys of [kn]
      ([HwbL], [HUIL]); [HRI] for [CoPairD] pairs at keys of [kn]
      ([HRIL]); the failure half only for pairs with an operation of [cn],
      and not where [cn] declares the key and the other component provides
      it ([HRAL], the shape of [RecoveryLoc.HindL]). Outside [kn] the two
      stores are equal, as in [RecoveryLoc].
    - Without the dependent pairs, the After counterpart of
      [RecoveryDep.v] ([recovery_dep_after], [recovery_from_init_dep_after],
      [recovery_exact_dep_after]): [Hwb], [HUI] for [OpUsed], [HRI] and the
      failure half ([HRD]) for [CoPairD] pairs. [RecoveryAfter]'s [HRA]
      gives both ([hra_hri]), so these cover
      [RecoveryAfter.recovery_from_init_after].

    What does not go through is narrowing [HRIL] to [cn]'s pairs, as
    [RecoveryLoc.HindL] is: [RecoveryLocPair.loc_pairs_not_enough] has two
    other components whose pair breaks [HRI] at a key of [kn] (a [CoPairD]
    pair), leaving the binding state off every history, where [n]'s
    inverse no longer recovers the shadow, though every pair with an
    operation of [cn] meets the full shift in both directions at every
    state. [RecoveryLoc] needs no such pair because [HindL] also asks the
    inverses of [cn]'s pairs to commute, which fails there.

    The shared core is section [Core]: from [SInvL] on the keys of [kp],
    [n]'s inverses move past a foreign operation wherever the pairs ([n]'s
    operation, the foreign one) meet the full shift ([ShiftOKA],
    [shift_atK]), and commute with a foreign undo with no further
    hypothesis ([comm_atK]). *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses Permutation Sorted.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Recovery
  Termination Confluence StateInv StateInvLoc RecoveryAfter RecoveryDep RecoveryLoc.
Import ListNotations.

(** ** Removing owned items with [shifted_ok] only *)
Section RemoveOk.
  Context {Σ : Service}.
  Local Notation S := (St Σ).
  Local Notation Item := (Op Σ * nat)%type.

  Variable M : Op Σ -> Op Σ -> Prop.
  Variable Ok : Op Σ -> Prop.
  Hypothesis Hwb : forall a t, Ok a -> WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    Ok a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HRI : forall (a b : Op Σ) (ta tb : nat) (g : S -> S), M a b -> ta <> tb ->
    yields (Σ := Σ) a ta g ->
    forall x, After (M a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).

  (** The full shift of one pair, with its failure half, at states after
      the first operation. *)
  Definition FullAfter (a : Op Σ) (ta : nat) (b : Op Σ) (tb : nat) : Prop :=
    forall g, yields (Σ := Σ) a ta g ->
      forall x, After (M a) a ta x -> shifted (Σ := Σ) g (run b tb x) (run b tb (g x)).

  Variable lab : nat -> option nat.
  Local Notation Owned := (RecoveryAfter.Owned lab).
  (** Items of different fibers, the earlier first, are [M] pairs. *)
  Definition CrossLT (L : list Item) : Prop :=
    forall x y, In x L -> In y L -> snd x < snd y -> lab (snd x) <> lab (snd y) -> M (fst x) (fst y).

  Lemma crosslt_incl L L' : (forall x, In x L' -> In x L) -> CrossLT L -> CrossLT L'.
  Proof. intros I H x y Hx Hy; apply H; auto. Qed.
  Local Notation drop := (RecoveryAfter.drop lab).
  Local Notation owned_split := (RecoveryAfter.owned_split lab).
  Local Notation allp_mid := (RecoveryAfter.allp_mid Ok).
  Local Notation owned_respects := (RecoveryAfter.owned_respects Ok Hwb lab).
  Local Notation drop_owned_split := (RecoveryAfter.drop_owned_split lab).
  Local Notation replay_after := (RecoveryAfter.replay_after M).

  (** [RecoveryAfter.remove_owned], which uses only the success half. *)
  Theorem remove_owned_ok λ L A s0 s :
    AllP Ok L -> CrossLT L -> Owned λ L A -> Replay L s0 s ->
    exists s', Replay (drop λ L) s0 s' /\ apply_all Σ (map snd A) s ≃ s'.
  Proof.
    revert L s; induction A as [|[t1 g1] A IH]; intros L s HP HC HO H.
    - assert (E : drop λ L = L).
      { destruct HO as (_ & _ & _ & Hcomp).
        unfold RecoveryAfter.drop; apply forallb_filter_id, forallb_forall; intros [a t] I; cbn.
        destruct (lde (lab t) λ) as [El|]; [|reflexivity].
        destruct (Hcomp a t I El) as (g & []). }
      rewrite E; exists s; split; [exact H | reflexivity].
    - destruct (owned_split λ L t1 g1 A HO) as (a1 & l1 & l2 & EL & Hy & El & Hl2 & HO').
      subst L.
      assert (Hm : forall b tb, In (b, tb) l2 -> M a1 b /\ tb <> t1).
      { intros b tb I; destruct (Hl2 b tb I) as [Hn Hlt]; split; [|lia].
        apply (HC (a1, t1) (b, tb)); [apply in_or_app; right; left; reflexivity
                                     | apply in_or_app; right; right; exact I | cbn; exact Hlt | cbn; congruence]. }
      destruct (replay_remove_on M Ok Hwb HUI HRI a1 t1 g1 l1 l2 s0 s HP Hm Hy H) as (s1 & R1 & E1).
      assert (HC' : CrossLT (l1 ++ l2)).
      { apply (crosslt_incl (l1 ++ (a1, t1) :: l2)); [|exact HC].
        intros y I; apply in_app_iff in I as [I|I]; apply in_or_app; [left | right; right]; exact I. }
      destruct (IH (l1 ++ l2) s1 (allp_mid _ _ _ HP) HC' HO' R1) as (s' & R' & E').
      exists s'; split; [rewrite (drop_owned_split λ l1 l2 a1 t1 El Hl2); exact R'|].
      cbn [map apply_all].
      transitivity (apply_all Σ (map snd A) s1); [|exact E'].
      apply (respects_apply_all _ (owned_respects λ _ A (allp_mid _ _ _ HP) HO')); exact E1.
  Qed.

  (** [RecoveryAfter.shift_owned], with the failure half asked only of the
      pairs (owned operation, [b]). *)
  Theorem shift_owned_full λ L A s0 s b T :
    AllP Ok L -> Ok b -> CrossLT L -> Owned λ L A -> Replay L s0 s ->
    (forall t g a, In (t, g) A -> In (a, t) L -> FullAfter a t b T) ->
    shifted (Σ := Σ) (apply_all Σ (map snd A)) (run b T s) (run b T (apply_all Σ (map snd A) s)).
  Proof.
    revert L s; induction A as [|[t1 g1] A IH]; intros L s HP Okb HC HO H Hb.
    - cbn [map apply_all]; apply shifted_id.
    - destruct (owned_split λ L t1 g1 A HO) as (a1 & l1 & l2 & EL & Hy & El & Hl2 & HO').
      subst L.
      assert (Hm : forall b' tb, In (b', tb) l2 -> M a1 b' /\ tb <> t1).
      { intros b' tb I; destruct (Hl2 b' tb I) as [Hn Hlt]; split; [|lia].
        apply (HC (a1, t1) (b', tb)); [apply in_or_app; right; left; reflexivity
                                      | apply in_or_app; right; right; exact I | cbn; exact Hlt | cbn; congruence]. }
      apply replay_app in H as H'; destruct H' as (y & Hy1 & H2).
      inversion H2 as [|a' t' l' y' y1 g' o s2' Hr Hl]; subst.
      assert (Haft : After (M a1) a1 t1 s)
        by exact (replay_after a1 t1 l2 y1 s (af_run (M a1) a1 t1 y y1 g' o Hr) Hl Hm).
      pose proof (Hb t1 g1 a1 (or_introl eq_refl) ltac:(apply in_or_app; right; left; reflexivity)
                    g1 Hy s Haft) as Sh1.
      destruct (replay_remove_on M Ok Hwb HUI HRI a1 t1 g1 l1 l2 s0 s HP Hm Hy H) as (s1 & R1 & E1).
      assert (HC' : CrossLT (l1 ++ l2)).
      { apply (crosslt_incl (l1 ++ (a1, t1) :: l2)); [|exact HC].
        intros y0 I; apply in_app_iff in I as [I|I]; apply in_or_app; [left | right; right]; exact I. }
      assert (Hb' : forall t g a, In (t, g) A -> In (a, t) (l1 ++ l2) -> FullAfter a t b T).
      { intros t g a IA I; apply (Hb t g a (or_intror IA)).
        apply in_app_iff in I as [I|I]; apply in_or_app; [left | right; right]; exact I. }
      pose proof (IH (l1 ++ l2) s1 (allp_mid _ _ _ HP) Okb HC' HO' R1 Hb') as Sh2.
      pose proof (respects_apply_all _ (owned_respects _ _ A (allp_mid _ _ _ HP) HO')) as Hres.
      cbn [map apply_all].
      apply (shifted_comp g1 (apply_all Σ (map snd A)) _ _ (run b T s1)
               (run b T (apply_all Σ (map snd A) s1)) _ Hres Sh1).
      + apply (wb_respects b T (Hwb b T Okb)); exact E1.
      + exact Sh2.
      + apply (wb_respects b T (Hwb b T Okb)); apply Hres; symmetry; exact E1.
  Qed.
End RemoveOk.

(** ** The core: [n]'s inverses at the keys of [kp], from [SInvL] *)
Section Core.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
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
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation CoPair := (CoPair Σ prog).
  Local Notation CoPairD := (CoPairD Σ prog).
  Local Notation pitems := (pitems K_eq_dec Σ).
  Local Notation pacc := (pacc Σ).
  Local Notation pend_list := (pend_list K_eq_dec Σ).
  Local Notation apply_all := (apply_all Σ).

  Variable kp : K -> bool.
  Hypothesis HwbK : forall k a t c, kp k = true -> OpAt Σ k a (cbody c) -> WellBehaved (Σ := Σ) a t.
  Hypothesis HUIK : forall k (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ) c,
    kp k = true -> OpAt Σ k a (cbody c) ->
    run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HRIK : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : S -> S), kp k = true ->
    CoPairD k a b -> ta <> tb -> yields (Σ := Σ) a ta g ->
    forall x, After (CoPairD k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).

  Local Notation SInvL := (SInvL K_eq_dec Σ prog kp).
  Local Notation UsedAt := (UsedAt Σ prog).

  Lemma hwb_k k : kp k = true -> forall a t, UsedAt k a -> WellBehaved (Σ := Σ) a t.
  Proof. intros Hk a t (c & H); exact (HwbK k a t c Hk H). Qed.

  Lemma hui_k k : kp k = true -> forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    UsedAt k a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Proof. intros Hk a t s1 s2 s1' s2' g1 g2 o1 o2 (c & H); exact (HUIK k a t s1 s2 s1' s2' g1 g2 o1 o2 c Hk H). Qed.

  Lemma hri_k k : kp k = true -> forall (a b : Op Σ) (ta tb : nat) (g : S -> S),
    CoPairD k a b -> ta <> tb -> yields (Σ := Σ) a ta g ->
    forall x, After (CoPairD k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Proof. intros Hk a b ta tb g; exact (HRIK k a b ta tb g Hk). Qed.

  (** [RecoveryAfter.owned_at], from [SInvL]. *)
  Lemma owned_at_l (γ : State) k b L m :
    SInvL γ -> binds γ k = Some b -> PendList Σ γ k (pid b) L ->
    Owned (tokOwner Σ γ) (Some m) L (pitems k (pid b) (pacc γ m)).
  Proof.
    intros SI Hb [HsL HL].
    split; [exact HsL|]; split; [|split].
    - unfold pacc; destruct (fibers γ m) as [fm|] eqn:Hm; [|constructor].
      apply pitems_sorted; exact (proj1 (sl_gf _ _ _ _ _ SI m fm Hm)).
    - intros t g I; unfold pacc in I; destruct (fibers γ m) as [fm|] eqn:Hm; [|destruct I].
      apply in_pitems in I.
      assert (Iu : In (k, pid b, t, g) (uacc Σ fm)) by (apply in_uops; exact I).
      split; [exact (tokOwner_spec_l K_eq_dec Σ prog kp γ m fm k (pid b) t g SI Hm Iu)|].
      destruct (proj2 (sl_gf _ _ _ _ _ SI m fm Hm) k (pid b) t g Iu) as (a & Ha & _ & sx & sx' & ox & Hx).
      exists a; split; [apply HL; split; [exists m, fm, g; auto | exact Ha]|].
      exists sx, sx', ox; exact Hx.
    - intros a t I El.
      apply HL in I as [(m' & fm & g & Hm & Iu) _].
      rewrite (tokOwner_spec_l K_eq_dec Σ prog kp γ m' fm k (pid b) t g SI Hm Iu) in El.
      injection El as ->.
      exists g; unfold pacc; rewrite Hm; apply in_pitems, in_uops; exact Iu.
  Qed.

  Variable n : nat.

  (** Where the failure half is asked: [n]'s operation [ai], pending on the
      binding a foreign operation [a] acts on (as [Recovery.ShiftOK], with
      [FullAfter] in place of [RevertIndep]). *)
  Definition ShiftOKA (γ : State) : Prop :=
    forall x f k a κ acc w b fn t ai,
      kp k = true ->
      fibers γ x = Some f -> life f = Loading Σ (POp k a κ) acc w -> x <> n ->
      op_binding K_eq_dec Σ prog γ x f k w = Some b ->
      fibers γ n = Some fn -> (exists g, In (UOp Σ k (pid b) t g) (acc_of (life fn))) ->
      OpAt Σ k ai (cbody (fcomp fn)) ->
      FullAfter (CoPairD k) ai t a (next γ).

  Theorem shift_atK (γ : State) : SInvL γ -> ShiftOKA γ -> ShiftAtL K_eq_dec Σ prog n kp γ.
  Proof.
    intros SI SO x f k a κ acc w b Hx Hl Hxn Hob Hk.
    pose proof (op_binding_spec K_eq_dec Σ prog γ x f k w b Hob) as Hb.
    destruct (sl_inv _ _ _ _ _ SI k b Hk Hb) as (s0 & L & s & _ & HPL & Rp & Eq).
    pose proof (owned_at_l γ k b L n SI Hb HPL) as HO.
    assert (HC : CrossLT (CoPairD k) (tokOwner Σ γ) L).
    { intros [a1 t1] [b1 u1] I1 I2 Hlt Hne;
        exact (pend_crossD K_eq_dec Σ prog kp γ k (pid b) L SI HPL a1 t1 b1 u1 I1 I2 Hlt Hne). }
    pose proof (loading_op Σ prog γ x f k a κ acc w (sinvl_prov K_eq_dec Σ prog kp γ SI) Hx Hl) as Ha.
    set (A := pitems k (pid b) (pacc γ n)) in *.
    assert (Hb' : forall t g a', In (t, g) A -> In (a', t) L -> FullAfter (CoPairD k) a' t a (next γ)).
    { intros t g a' IA IL; unfold A, pacc in IA.
      destruct (fibers γ n) as [fn|] eqn:Hn; [|destruct IA].
      apply in_pitems in IA.
      assert (Iu : In (k, pid b, t, g) (uacc Σ fn)) by (apply in_uops; exact IA).
      destruct (proj2 (sl_gf _ _ _ _ _ SI n fn Hn) k (pid b) t g Iu) as (a1 & Ha1 & Hop & _).
      apply (proj2 HPL) in IL as [_ Ha'].
      rewrite Ha1 in Ha'; injection Ha' as <-.
      exact (SO x f k a κ acc w b fn t a1 Hk Hx Hl Hxn Hob Hn (ex_intro _ g IA) Hop). }
    pose proof (pend_used_l K_eq_dec Σ prog kp γ k (pid b) L SI HPL) as HP.
    assert (Ua : UsedAt k a) by (exists (fcomp f); exact Ha).
    pose proof (shift_owned_full (CoPairD k) (UsedAt k) (hwb_k k Hk) (hui_k k Hk) (hri_k k Hk)
                  (tokOwner Σ γ) (Some n) L A s0 s a (next γ) HP Ua HC HO Rp Hb') as Sh.
    unfold A in Sh; rewrite pitems_snd in Sh.
    assert (Hres' : respects (Σ := Σ) (apply_all (pend_list k (pid b) (pacc γ n)))).
    { apply respects_apply_all; rewrite <- pitems_snd.
      exact (owned_respects (UsedAt k) (hwb_k k Hk) _ _ _ _ HP HO). }
    apply (shifted_transfer _ _ (run a (next γ) s) (run a (next γ) (apply_all (pend_list k (pid b) (pacc γ n)) s)) _ Hres');
      [| exact Sh |].
    - apply (wb_respects a (next γ) (hwb_k k Hk a (next γ) Ua)); exact Eq.
    - apply (wb_respects a (next γ) (hwb_k k Hk a (next γ) Ua)); apply Hres'; symmetry; exact Eq.
  Qed.

  (** [RecoveryAfter.comm_at_sinv], from [SInvL]: no failure half. *)
  Theorem comm_atK (γ : State) : SInvL γ -> CommAtL K_eq_dec Σ n kp γ.
  Proof.
    intros SI x f k t h acc w z b Hx Hl Hxn Hh Hb Hk.
    destruct (sl_inv _ _ _ _ _ SI k b Hk Hb) as (s0 & L & s & _ & HPL & Rp & Eq).
    pose proof (owned_at_l γ k b L n SI Hb HPL) as HO.
    assert (HC : CrossLT (CoPairD k) (tokOwner Σ γ) L).
    { intros [a1 t1] [b1 u1] I1 I2 Hlt Hne;
        exact (pend_crossD K_eq_dec Σ prog kp γ k (pid b) L SI HPL a1 t1 b1 u1 I1 I2 Hlt Hne). }
    pose proof (pend_used_l K_eq_dec Σ prog kp γ k (pid b) L SI HPL) as HP.
    set (lab := tokOwner Σ γ) in *.
    assert (Hu : uacc Σ f = (k, pid b, t, h) :: uops Σ acc) by (unfold uacc; rewrite Hl; reflexivity).
    assert (Ix : In (k, pid b, t, h) (uacc Σ f)) by (rewrite Hu; left; reflexivity).
    destruct (proj2 (sl_gf _ _ _ _ _ SI x f Hx) k (pid b) t h Ix) as (bb & Hbb & Hopb & sx & sx' & ox & Hrx).
    assert (Hyh : yields (Σ := Σ) bb t h) by (exists sx, sx', ox; exact Hrx).
    assert (Hlt : lab t = Some x) by exact (tokOwner_spec_l K_eq_dec Σ prog kp γ x f k (pid b) t h SI Hx Ix).
    assert (IL : In (bb, t) L) by (apply (proj2 HPL); split; [exists x, f, h; auto | exact Hbb]).
    apply in_split in IL as (l1 & l2 & EL).
    pose proof (proj1 HPL) as HsL; rewrite EL, map_app in HsL; cbn [map] in HsL.
    pose proof (proj1 (sl_gf _ _ _ _ _ SI x f Hx)) as Hsf; rewrite Hu in Hsf.
    assert (Hm : forall c tc, In (c, tc) l2 -> CoPairD k bb c /\ tc <> t).
    { intros c tc I.
      pose proof (ss_mid' _ _ _ _ HsL (in_map snd _ _ I)) as Hlt2; cbn in Hlt2.
      split; [|lia].
      assert (I2 : In (c, tc) L) by (rewrite EL; apply in_or_app; right; right; exact I).
      apply (HC (bb, t) (c, tc)); [rewrite EL; apply in_or_app; right; left; reflexivity | exact I2 | exact Hlt2 |].
      cbn; rewrite Hlt; intros E.
      apply (proj2 HPL) in I2 as [(m & fm & g' & Hm & I') _].
      unfold lab in E; rewrite (tokOwner_spec_l K_eq_dec Σ prog kp γ m fm k (pid b) tc g' SI Hm I') in E.
      injection E as ->; rewrite Hx in Hm; injection Hm as <-.
      rewrite Hu in I'; destruct I' as [E'|I'].
      - injection E' as E3 _; lia.
      - pose proof (sorted_head_max Σ _ _ _ Hsf I') as Hlt'; unfold itok in Hlt'; cbn in Hlt'; lia. }
    rewrite EL in Rp, HP.
    assert (Ub : UsedAt k bb) by (exists (fcomp f); exact Hopb).
    destruct (replay_remove_on (CoPairD k) (UsedAt k) (hwb_k k Hk) (hui_k k Hk)
                (hri_k k Hk) bb t h l1 l2 s0 s HP Hm Hyh Rp) as (s1 & R1 & E1).
    assert (Hn : lab t <> Some n) by (rewrite Hlt; intros E; injection E as E; exact (Hxn E)).
    rewrite EL in HO, HC.
    pose proof (owned_remove_other Σ lab (Some n) l1 bb t l2 _ HO Hn) as HO'.
    assert (HC' : CrossLT (CoPairD k) lab (l1 ++ l2)).
    { apply (crosslt_incl (CoPairD k) lab (l1 ++ (bb, t) :: l2)); [|exact HC].
      intros y I; apply in_app_iff in I as [I|I]; apply in_or_app; [left | right; right]; exact I. }
    destruct (remove_owned_ok (CoPairD k) (UsedAt k) (hwb_k k Hk) (hui_k k Hk) (hri_k k Hk) lab (Some n) _ _ s0 s1
                (allp_mid (UsedAt k) _ _ _ HP) HC' HO' R1) as (s2 & R2 & E2).
    destruct (remove_owned_ok (CoPairD k) (UsedAt k) (hwb_k k Hk) (hui_k k Hk) (hri_k k Hk) lab (Some n) _ _ s0 s
                HP HC HO Rp) as (s3 & R3 & E3).
    rewrite drop_app, (drop_cons_out lab (Some n) (bb, t) l2 Hn) in R3.
    assert (Hm' : forall c tc, In (c, tc) (drop lab (Some n) l2) -> CoPairD k bb c /\ tc <> t).
    { intros c tc I; apply in_drop in I as [I _]; exact (Hm c tc I). }
    assert (HP3 : AllP (UsedAt k) (drop lab (Some n) l1 ++ (bb, t) :: drop lab (Some n) l2)).
    { refine (allp_incl (UsedAt k) _ _ _ HP); intros y I.
      apply in_app_iff in I as [I|[<-|I]]; apply in_or_app;
        [left; exact (proj1 (proj1 (in_drop lab _ _ _) I)) | right; left; reflexivity
        | right; right; exact (proj1 (proj1 (in_drop lab _ _ _) I))]. }
    destruct (replay_remove_on (CoPairD k) (UsedAt k) (hwb_k k Hk) (hui_k k Hk)
                (hri_k k Hk) bb t h _ _ s0 s3 HP3 Hm' Hyh R3) as (s4 & R4 & E4).
    rewrite drop_app in R2.
    pose proof (replay_det _ _ _ _ R2 R4) as E24.
    pose proof (owned_respects (UsedAt k) (hwb_k k Hk) _ _ _ _ HP HO) as HG.
    rewrite pitems_snd in HG, E2, E3.
    pose proof (respects_apply_all _ HG) as Hres.
    pose proof (yields_respects (UsedAt k) (hwb_k k Hk) bb t h Ub Hyh) as Hhr.
    transitivity s2.
    - transitivity (apply_all (pend_list k (pid b) (pacc γ n)) (h s)).
      + apply Hres, Hhr; exact Eq.
      + transitivity (apply_all (pend_list k (pid b) (pacc γ n)) s1); [apply Hres; exact E1 | exact E2].
    - transitivity s4; [exact E24|].
      symmetry; transitivity (h s3); [|exact E4].
      apply Hhr; transitivity (apply_all (pend_list k (pid b) (pacc γ n)) s); [apply Hres; exact Eq | exact E3].
  Qed.
End Core.

(** [LoadFree] at every reachable state. *)
Lemma loadfree_reach {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
    (Σ : Service) {C : Type} (prog : C -> @Component K Σ C) ls (γ : @State K Σ C) :
  run_labels K_eq_dec Σ prog (@init K Σ C) ls = Some γ -> LoadFree Σ γ.
Proof.
  assert (G : forall ls (γ0 γ : @State K Σ C), WF K_eq_dec Σ prog γ0 -> LoadFree Σ γ0 ->
            run_labels K_eq_dec Σ prog γ0 ls = Some γ -> LoadFree Σ γ).
  { induction ls0 as [|l ls0 IH]; cbn; intros γ0 γ1 W LF H; [injection H as <-; exact LF|].
    destruct (step K_eq_dec Σ prog γ0 l) as [γ'|] eqn:E; [|discriminate].
    exact (IH γ' γ1 (preservation K_eq_dec Σ prog γ0 γ' l W E) (loadfree_step K_eq_dec Σ prog γ0 γ' l W LF E) H). }
  intros H; exact (G ls _ γ (wf_init K_eq_dec Σ prog) (loadfree_init Σ) H).
Qed.

(** ** By fiber: the After counterpart of [RecoveryLoc] *)
Section LocAfter.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation S := (St Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation pid := (pid Σ).
  Local Notation bst := (bst Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation Prov := (Prov Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation CoPair := (CoPair Σ prog).
  Local Notation CoPairD := (CoPairD Σ prog).
  Local Notation LoadFree := (LoadFree Σ).
  Local Notation pacc := (pacc Σ).
  Local Notation pend_list := (pend_list K_eq_dec Σ).
  Local Notation store := (store Σ).

  Variable n : nat.
  Variable cn : C.
  Variable kn : K -> bool.

  (** [kn] holds every key at which [cn] may operate. *)
  Hypothesis Hkn : forall k a, OpAt Σ k a (cbody cn) -> kn k = true.
  (** The confluence tier's hypotheses, at the keys of [kn] only. *)
  Hypothesis HwbL : forall k a t c, kn k = true -> OpAt Σ k a (cbody c) -> WellBehaved (Σ := Σ) a t.
  Hypothesis HUIL : forall k (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ) c,
    kn k = true -> OpAt Σ k a (cbody c) ->
    run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HRIL : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : S -> S), kn k = true ->
    CoPairD k a b -> ta <> tb -> yields (Σ := Σ) a ta g ->
    forall x, After (CoPairD k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  (** The failure half, for an operation of [cn] only, as [RecoveryLoc.HindL]. *)
  Hypothesis HRAL : forall k a b ta tb c',
    OpAt Σ k a (cbody cn) -> OpAt Σ k b (cbody c') ->
    (forall k', In k' (cprovs cn) -> ~ In k' (cprovs c')) ->
    ~ (In k (cdeps cn) /\ In k (cprovs c')) -> ta <> tb ->
    FullAfter (CoPairD k) a ta b tb.

  Local Notation CI := (CI Σ n cn).
  Local Notation RL := (RL K_eq_dec Σ n kn).
  Local Notation Along := (Along K_eq_dec Σ prog).
  Local Notation SInvL := (SInvL K_eq_dec Σ prog kn).

  Lemma shift_okA_loc (γ : State) :
    WF γ -> Prov γ -> CI γ -> LoadFree γ -> ShiftOKA K_eq_dec Σ prog kn n γ.
  Proof.
    intros W PV HC LF x f k a κ acc w b fn t ai _ Hx Hl Hxn Hob Hn (g & Hit) Hai.
    pose proof (loading_op Σ prog γ x f k a κ acc w PV Hx Hl) as Ha.
    pose proof (wf_disjoint K_eq_dec Σ prog γ W n x fn f (fun E => Hxn (eq_sym E)) Hn Hx) as D.
    unfold fprovs in D; rewrite (HC fn Hn) in D.
    pose proof (disjoint_overlaps K_eq_dec _ _ D) as D'.
    destruct (proj2 (pv_fib Σ prog γ PV n fn Hn) k (pid b) t g Hit) as (_ & Ht & _).
    destruct (in_dec_K K_eq_dec k (cdeps (fcomp fn))) as [Hd|Hd];
      [destruct (in_dec_K K_eq_dec k (cprovs (fcomp f))) as [Hp|Hp]|].
    - (* [n] declares [k] and [x] provides it: ruled out by [LoadFree] *)
      exfalso.
      pose proof (op_binding_spec K_eq_dec Σ prog γ x f k w b Hob) as Hb.
      destruct (owner_unique K_eq_dec Σ prog γ x f k b W Hx Hp Hb) as [_ Hu].
      rewrite Hl in Hu.
      pose proof (acc_installed Σ _ _ Hit) as Hi.
      exact (LF x f _ acc w k (pid b) n fn Hx Hl Hu (fun E => Hxn (eq_sym E)) Hn
               (resolves_bound K_eq_dec Σ prog γ n fn k b W Hn Hi Hd Hb)).
    - rewrite (HC fn Hn) in Hai, Hd.
      apply (HRAL k ai a t (next γ) (fcomp f) Hai Ha D'); [tauto | lia].
    - rewrite (HC fn Hn) in Hai, Hd.
      apply (HRAL k ai a t (next γ) (fcomp f) Hai Ha D'); [tauto | lia].
  Qed.

  Theorem recovery_loc_after (γ : State) ls σ γ' σ' :
    SInvL γ -> LoadFree γ -> RL γ σ -> Along CI γ ls ->
    shadow_run K_eq_dec Σ prog n γ ls σ = Some (γ', σ') ->
    SInvL γ' /\ LoadFree γ' /\ RL γ' σ'.
  Proof.
    revert γ σ; induction ls as [|ℓ ls IH]; cbn; intros γ σ SI LF HR [HC HA] H.
    - injection H as <- <-; auto.
    - destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      pose proof (sinvl_wf K_eq_dec Σ prog kn γ SI) as W.
      pose proof (sinvl_prov K_eq_dec Σ prog kn γ SI) as PV.
      apply (IH γ1 _ (sinvl_step K_eq_dec Σ prog kn HwbL HUIL HRIL γ γ1 ℓ SI LF Hs)
                (loadfree_step K_eq_dec Σ prog γ γ1 ℓ W LF Hs)
                (RL_step_at K_eq_dec Σ prog n cn kn Hkn HwbL γ γ1 ℓ σ W PV HC
                   (shift_atK K_eq_dec Σ prog kn HwbL HUIL HRIL n γ SI (shift_okA_loc γ W PV HC LF))
                   (comm_atK K_eq_dec Σ prog kn HwbL HUIL HRIL n γ SI) HR Hs) HA H).
  Qed.

  (** From the initial state (the After counterpart of
      [RecoveryLoc.recovery_loc_from_init]). *)
  Corollary recovery_loc_from_init_after ls (γ : State) σ :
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
    destruct (recovery_loc_after _ ls _ γ σ (sinvl_init K_eq_dec Σ prog kn) (loadfree_init Σ) R0 HA Hrun)
      as (_ & _ & HR).
    destruct (HR k) as [H1 H2]; split; [|exact H2].
    unfold Rk, Recovery.pend in H1.
    destruct (binds γ k) as [b|]; [|exact H1].
    rewrite (no_pending_inactive K_eq_dec Σ n γ Hn) in H1; exact H1.
  Qed.

  (** [n] was present with component [cn] at some point (the After
      counterpart of [RecoveryLoc.recovery_loc_seen]). *)
  Corollary recovery_loc_seen_after ls1 ls2 (γ1 γ : State) f1 σ :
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
    apply (recovery_loc_from_init_after (ls1 ++ ls2) γ σ Hrun); [|exact Hn].
    exact (along_seen K_eq_dec Σ prog n cn ls1 ls2 _ γ1 f1 (wf_init K_eq_dec Σ prog) H1 Hn1 Ec).
  Qed.

  (** From any reachable state where [n] holds nothing pending, key by
      key (the After counterparts of [RecoveryLoc.recovery_key_loc] and
      [RecoveryLoc.recovery_exact_loc]). *)
  Theorem recovery_key_loc_after ls0 (γ0 γ : State) ls (σ : Store Σ) :
    run_labels K_eq_dec Σ prog (@init K Σ C) ls0 = Some γ0 ->
    no_pending K_eq_dec Σ n γ0 -> Along CI γ0 ls ->
    shadow_run K_eq_dec Σ prog n γ0 ls (store γ0) = Some (γ, σ) ->
    forall k, match binds γ k, σ k with
              | Some b, Some s => pend_list k (pid b) (pacc γ n) = [] -> bst b ≃ s
              | None, None => True
              | _, _ => False
              end /\
              (kn k = false -> σ k = store γ k).
  Proof.
    intros H0 P0 HA Hrun k.
    assert (R0 : RL γ0 (store γ0)).
    { intros k'; split; [exact (R_store K_eq_dec Σ n γ0 P0 k') | intros _; reflexivity]. }
    destruct (sinvl_reach K_eq_dec Σ prog kn HwbL HUIL HRIL γ0 ls0 H0) as [SI0 LF0].
    destruct (recovery_loc_after γ0 ls _ γ σ SI0 LF0 R0 HA Hrun) as (_ & _ & HR).
    split; [exact (R_key K_eq_dec Σ n γ σ (RL_R K_eq_dec Σ n kn γ σ HR) k) | exact (proj2 (HR k))].
  Qed.

  Theorem recovery_exact_loc_after ls0 (γ0 γ : State) ls (σ : Store Σ) :
    run_labels K_eq_dec Σ prog (@init K Σ C) ls0 = Some γ0 ->
    no_pending K_eq_dec Σ n γ0 -> Along CI γ0 ls ->
    shadow_run K_eq_dec Σ prog n γ0 ls (store γ0) = Some (γ, σ) -> no_pending K_eq_dec Σ n γ ->
    forall k, match binds γ k, σ k with
              | Some b, Some s => bst b ≃ s
              | None, None => True
              | _, _ => False
              end /\
              (kn k = false -> σ k = store γ k).
  Proof.
    intros H0 P0 HA Hrun H1 k.
    destruct (recovery_key_loc_after ls0 γ0 γ ls σ H0 P0 HA Hrun k) as [Hk E]; split; [|exact E].
    destruct (binds γ k) as [b|], (σ k); try exact Hk.
    exact (Hk (H1 k (pid b))).
  Qed.
End LocAfter.

(** ** Without the dependent pairs' failure half *)
Section DepAfter.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation S := (St Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation pid := (pid Σ).
  Local Notation bst := (bst Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation Prov := (Prov Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation CoPair := (CoPair Σ prog).
  Local Notation CoPairD := (CoPairD Σ prog).
  Local Notation OpUsed := (OpUsed Σ prog).
  Local Notation LoadFree := (LoadFree Σ).
  Local Notation SInvL := (SInvL K_eq_dec Σ prog (fun _ => true)).

  (** [StateInv]'s hypotheses. *)
  Hypothesis Hwb : forall a t, OpUsed a -> WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    OpUsed a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HRI : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : S -> S), CoPairD k a b -> ta <> tb ->
    yields (Σ := Σ) a ta g ->
    forall x, After (CoPairD k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  (** The failure half, for [CoPairD] pairs only. *)
  Hypothesis HRD : forall k a b ta tb, CoPairD k a b -> ta <> tb -> FullAfter (CoPairD k) a ta b tb.

  Lemma hwb_all : forall k a t c, (fun _ : K => true) k = true -> OpAt Σ k a (cbody c) -> WellBehaved (Σ := Σ) a t.
  Proof. intros k a t c _ H; exact (Hwb a t (opat_used Σ prog c k a H)). Qed.

  Lemma hui_all : forall k (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ) c,
    (fun _ : K => true) k = true -> OpAt Σ k a (cbody c) ->
    run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Proof. intros k a t s1 s2 s1' s2' g1 g2 o1 o2 c _ H; exact (HUI a t s1 s2 s1' s2' g1 g2 o1 o2 (opat_used Σ prog c k a H)). Qed.

  Lemma hri_all : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : S -> S), (fun _ : K => true) k = true ->
    CoPairD k a b -> ta <> tb -> yields (Σ := Σ) a ta g ->
    forall x, After (CoPairD k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Proof. intros k a b ta tb g _; exact (HRI k a b ta tb g). Qed.

  Variable n : nat.

  (** As [RecoveryDep.shift_ok_dep]. *)
  Lemma shift_okA_dep (γ : State) :
    WF γ -> Prov γ -> LoadFree γ -> ShiftOKA K_eq_dec Σ prog (fun _ => true) n γ.
  Proof.
    intros W PV LF x f k a κ acc w b fn t ai _ Hx Hl Hxn Hob Hn (g & Hit) Hai.
    pose proof (loading_op Σ prog γ x f k a κ acc w PV Hx Hl) as Ha.
    destruct (proj2 (pv_fib Σ prog γ PV n fn Hn) k (pid b) t g Hit) as (_ & Ht & _).
    destruct (in_dec_K K_eq_dec k (cdeps (fcomp fn))) as [Hd|Hd];
      [destruct (in_dec_K K_eq_dec k (cprovs (fcomp f))) as [Hp|Hp]|].
    - exfalso.
      pose proof (op_binding_spec K_eq_dec Σ prog γ x f k w b Hob) as Hb.
      destruct (owner_unique K_eq_dec Σ prog γ x f k b W Hx Hp Hb) as [_ Hu]; rewrite Hl in Hu.
      pose proof (acc_installed Σ _ _ Hit) as Hi.
      exact (LF x f _ acc w k (pid b) n fn Hx Hl Hu (fun E => Hxn (eq_sym E)) Hn
               (resolves_bound K_eq_dec Σ prog γ n fn k b W Hn Hi Hd Hb)).
    - apply (HRD k); [|lia]. apply (not_both_copaird K_eq_dec Σ prog n γ x f fn k ai a W Hxn Hn Hx Hai Ha); tauto.
    - apply (HRD k); [|lia]. apply (not_both_copaird K_eq_dec Σ prog n γ x f fn k ai a W Hxn Hn Hx Hai Ha); tauto.
  Qed.

  Theorem recovery_dep_after (γ : State) ls σ γ' σ' :
    SInvL γ -> LoadFree γ -> R K_eq_dec Σ n γ σ ->
    shadow_run K_eq_dec Σ prog n γ ls σ = Some (γ', σ') ->
    SInvL γ' /\ LoadFree γ' /\ R K_eq_dec Σ n γ' σ'.
  Proof.
    revert γ σ; induction ls as [|ℓ ls IH]; cbn; intros γ σ SI LF HR H.
    - injection H as <- <-; auto.
    - destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      pose proof (sinvl_wf K_eq_dec Σ prog (fun _ => true) γ SI) as W.
      pose proof (sinvl_prov K_eq_dec Σ prog (fun _ => true) γ SI) as PV.
      pose proof SI as SL.
      assert (SA : ShiftAt K_eq_dec Σ prog n γ).
      { intros x f k a κ acc w b Hx Hl Hxn Hob.
        exact (shift_atK K_eq_dec Σ prog (fun _ => true) hwb_all hui_all hri_all n γ SL
                 (shift_okA_dep γ W PV LF) x f k a κ acc w b Hx Hl Hxn Hob eq_refl). }
      assert (CA : CommAt K_eq_dec Σ n γ).
      { intros x f k t h acc w z b Hx Hl Hxn Hh Hb.
        exact (comm_atK K_eq_dec Σ prog (fun _ => true) hwb_all hui_all hri_all n γ SL
                 x f k t h acc w z b Hx Hl Hxn Hh Hb eq_refl). }
      apply (IH γ1 _ (sinvl_step K_eq_dec Σ prog (fun _ => true) hwb_all hui_all hri_all γ γ1 ℓ SI LF Hs)
                (loadfree_step K_eq_dec Σ prog γ γ1 ℓ W LF Hs)
                (R_step_at K_eq_dec Σ prog Hwb n γ γ1 ℓ σ W PV SA CA HR Hs) H).
  Qed.

  Corollary recovery_from_init_dep_after ls (γ : State) σ :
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
    destruct (recovery_dep_after _ ls _ γ σ (sinvl_init K_eq_dec Σ prog (fun _ => true)) (loadfree_init Σ) R0 Hrun)
      as (_ & _ & HR).
    specialize (HR k); unfold Rk, pend in HR.
    destruct (binds γ k) as [b|]; [|exact HR].
    rewrite (no_pending_inactive K_eq_dec Σ n γ Hn) in HR; exact HR.
  Qed.

  Theorem recovery_exact_dep_after ls0 (γ0 : State) ls γ σ :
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
    destruct (sinvl_reach K_eq_dec Σ prog (fun _ => true) hwb_all hui_all hri_all γ0 ls0 H0) as [SI0 LF0].
    destruct (recovery_dep_after γ0 ls _ γ σ SI0 LF0 (R_store K_eq_dec Σ n γ0 P0) Hrun) as (_ & _ & HR).
    specialize (HR k); unfold Rk, pend in HR.
    destruct (binds γ k) as [b|]; [rewrite P1 in HR|]; exact HR.
  Qed.
End DepAfter.

(** [RecoveryAfter]'s [HRA] gives both [HRI] and [HRD]: [recovery_from_init_dep_after]
    covers [RecoveryAfter.recovery_from_init_after]. *)
Lemma hra_hri {K : Type} (Σ : Service) {C : Type} (prog : C -> @Component K Σ C) :
  (forall (k : K) (a b : Op Σ) (ta tb : nat) (g : St Σ -> St Σ), CoPair Σ prog k a b -> ta <> tb ->
     yields (Σ := Σ) a ta g ->
     forall x, After (CoPair Σ prog k a) a ta x -> shifted (Σ := Σ) g (run b tb x) (run b tb (g x))) ->
  (forall (k : K) (a b : Op Σ) (ta tb : nat) (g : St Σ -> St Σ), CoPairD Σ prog k a b -> ta <> tb ->
     yields (Σ := Σ) a ta g ->
     forall x, After (CoPairD Σ prog k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x))) /\
  (forall k a b ta tb, CoPairD Σ prog k a b -> ta <> tb -> FullAfter (CoPairD Σ prog k) a ta b tb).
Proof.
  intros HRA.
  assert (Ha : forall k a ta x, After (CoPairD Σ prog k a) a ta x -> After (CoPair Σ prog k a) a ta x).
  { intros k a ta x H; induction H as [x x' g o Hr|w b tb w' h o Hw IH Hb Ht Hr].
    - exact (af_run _ a ta x x' g o Hr).
    - exact (af_step _ a ta w b tb w' h o IH (copaird_copair Σ prog k a b Hb) Ht Hr). }
  split.
  - intros k a b ta tb g Hc Ht Hy x Hx.
    exact (shifted_ok_of g _ _ (HRA k a b ta tb g (copaird_copair Σ prog k a b Hc) Ht Hy x (Ha k a ta x Hx))).
  - intros k a b ta tb Hc Ht g Hy x Hx.
    exact (HRA k a b ta tb g (copaird_copair Σ prog k a b Hc) Ht Hy x (Ha k a ta x Hx)).
Qed.
