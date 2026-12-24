(** * Recovery by fiber from the confluence tier: the other fibers' pairs are needed

    [RecoveryLoc.recovery_loc] asks independence ([HindL],
    [Service.RevertIndep]) only of the pairs with an operation of [n]'s
    component [cn]. [RecoveryAfterLoc.recovery_loc_after] asks the shift
    without the commutation of inverses, at [After] states only, but then
    asks [HRI] of every [RecoveryDep.CoPairD] pair at a key of [kn], the
    pairs of two other components included. This file shows that the
    second cannot be narrowed to [cn]'s pairs as the first is: with the
    commutation gone, the other fibers' pairs carry the argument.

    The example ([loc_pairs_not_enough]). One key, 0, holds a list and a
    flag. [n]'s component appends 0 and undoes by deleting the last 0; two
    other components append 1 and 2, and undo by deleting the last element
    that is not 0 if it is theirs, and otherwise only raise the flag. They
    fail once the flag is up. Every operation is well behaved and has a
    uniform inverse; every pair with [n]'s operation, in either direction,
    meets the shift with its failure half at every state, not only after
    the operation. The pair (append 1, append 2), a [CoPairD] pair, breaks
    [HRI]: undoing the 1 after the 2 raises the flag instead. On the execution
    [0 by n; 1 by x; 2 by y; undo x; undo n], [x]'s undo leaves
    [([0;1;2], true)], a state off every history, and [n]'s inverse leaves
    it there, while the shadow ends at [([1;2], true)].

    What fails on [n]'s pairs is only the commutation of inverses
    ([loc_pair_not_revert_independent]); with it, [RecoveryLoc] would
    apply. *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Recovery
  RecoveryDep RecoveryLoc.
Import ListNotations.

Module LocPair.

  (** ** The service *)
  Fixpoint rem0 (r : list nat) : list nat :=
    match r with
    | [] => []
    | x :: r' => if Nat.eqb x 0 then r' else x :: rem0 r'
    end.

  (** Delete the last 0. *)
  Definition dellast0 (L : list nat) : list nat := rev (rem0 (rev L)).

  (** The last element that is not 0, and the rest, on a reversed list. *)
  Fixpoint pick (r : list nat) : option (nat * list nat) :=
    match r with
    | [] => None
    | x :: r' =>
        if Nat.eqb x 0 then
          match pick r' with Some (y, r'') => Some (y, x :: r'') | None => None end
        else Some (x, r')
    end.

  Definition St' : Type := (list nat * bool)%type.

  (** [n]'s inverse: delete the last 0 (with the flag up, only a final one). *)
  Definition ga (s : St') : St' :=
    let (L, f) := s in
    if f then match rev L with 0 :: r => (rev r, true) | _ => (L, true) end
    else (dellast0 L, false).

  (** The others' inverse: delete the last element that is not 0 if it is
      [v]; otherwise raise the flag. *)
  Definition hv (v : nat) (s : St') : St' :=
    let (L, f) := s in
    match pick (rev L) with
    | Some (y, r) => if Nat.eqb y v then (rev r, f) else (L, true)
    | None => (L, true)
    end.

  Definition runP (a : nat) (_ : nat) (s : St') : option (St' * (St' -> St') * unit) :=
    match a with
    | 0 => Some ((fst s ++ [0], snd s), ga, tt)
    | v => if snd s then None else Some ((fst s ++ [v], false), hv v, tt)
    end.

  Definition ΣP : Service :=
    {| St := St'; st_eq := eq; st_eq_equiv := eq_equivalence;
       Op := nat; Out := unit; run := runP |}.

  (** ** The program: a provider of key 0, [n]'s component 1, and two
      others; each of 1, 2, 3 declares a key of its own, so that no two of
      its fibers are present at once and it pairs only with the others. *)
  Definition s0 : St' := ([], false).

  Definition progP (c : nat) : @Component nat ΣP nat :=
    match c with
    | 0 => mkComponent [] [0] (PProvide (Σ := ΣP) 0 s0 PDone) []
    | 1 => mkComponent [0] [1] (POp (Σ := ΣP) 0 0 (fun _ => PDone)) []
    | 2 => mkComponent [0] [2] (POp (Σ := ΣP) 0 1 (fun _ => PDone)) []
    | 3 => mkComponent [0] [3] (POp (Σ := ΣP) 0 2 (fun _ => PDone)) []
    | _ => mkComponent [] [] PDone []
    end.

  Lemma opat_inv k a c : OpAt ΣP k a (body ΣP (progP c)) ->
    k = 0 /\ ((c = 1 /\ a = 0) \/ (c = 2 /\ a = 1) \/ (c = 3 /\ a = 2)).
  Proof.
    intros H; destruct c as [|[|[|[|c]]]]; cbn in H;
      inversion H; subst;
      repeat match goal with H : OpAt _ _ _ PDone |- _ => inversion H end;
      repeat match goal with H : OpAt _ _ _ (PProvide _ _ _) |- _ => inversion H; subst; clear H end;
      repeat match goal with H : OpAt _ _ _ PDone |- _ => inversion H end;
      auto.
  Qed.

  Lemma copair_inv k a b : CoPair ΣP progP k a b ->
    k = 0 /\ a <> b /\ (a = 0 \/ a = 1 \/ a = 2) /\ (b = 0 \/ b = 1 \/ b = 2).
  Proof.
    intros (c & c' & Ha & Hb & D).
    apply opat_inv in Ha as [-> Ha]; apply opat_inv in Hb as [_ Hb].
    split; [reflexivity|].
    destruct Ha as [[-> ->]|[[-> ->]|[-> ->]]], Hb as [[-> ->]|[[-> ->]|[-> ->]]];
      try (exfalso; refine (D _ (or_introl eq_refl) (or_introl eq_refl)));
      repeat split; auto.
  Qed.

  (** ** Service facts *)
  Lemma dellast0_app v L : v <> 0 -> dellast0 (L ++ [v]) = dellast0 L ++ [v].
  Proof.
    intros Hv; unfold dellast0; rewrite rev_app_distr; cbn.
    destruct (Nat.eqb_spec v 0) as [E|_]; [contradiction|]; cbn; reflexivity.
  Qed.

  Lemma dellast0_snoc L : dellast0 (L ++ [0]) = L.
  Proof. unfold dellast0; rewrite rev_app_distr; cbn; apply rev_involutive. Qed.

  Lemma hv_snoc0 v L f : hv v (L ++ [0], f) = (fst (hv v (L, f)) ++ [0], snd (hv v (L, f))).
  Proof.
    unfold hv; rewrite rev_app_distr; cbn.
    destruct (pick (rev L)) as [[y r]|]; [|reflexivity].
    destruct (Nat.eqb y v); cbn; reflexivity.
  Qed.

  Lemma wb a t : WellBehaved (Σ := ΣP) a t.
  Proof.
    split.
    - intros [L f] s' g o H; destruct a as [|v]; cbn in H.
      + injection H as <- <- _; cbn; destruct f.
        * rewrite rev_app_distr; cbn; rewrite rev_involutive; reflexivity.
        * rewrite dellast0_snoc; reflexivity.
      + destruct f; [discriminate|]; injection H as <- <- _; cbn.
        rewrite rev_app_distr; cbn; rewrite Nat.eqb_refl, rev_involutive; reflexivity.
    - intros s1 s2 E; cbn in E; subst s2.
      destruct (@run ΣP a t s1) as [[[s' g] o]|]; cbn; [|exact I].
      split; [reflexivity | split; [intros x; reflexivity | reflexivity]].
    - intros s s' g o _ x y E; cbn in E |- *; subst; reflexivity.
  Qed.

  Lemma hui (a : nat) (t : nat) (s1 s2 s1' s2' : St') (g1 g2 : St' -> St') (o1 o2 : unit) :
    @run ΣP a t s1 = Some (s1', g1, o1) -> @run ΣP a t s2 = Some (s2', g2, o2) ->
    fun_eq (Σ := ΣP) g1 g2.
  Proof.
    intros H1 H2 x; destruct a as [|v]; cbn in H1, H2.
    - injection H1 as _ <- _; injection H2 as _ <- _; reflexivity.
    - destruct (snd s1); [discriminate|]; destruct (snd s2); [discriminate|].
      injection H1 as _ <- _; injection H2 as _ <- _; reflexivity.
  Qed.

  Lemma yields_inv a t g : yields (Σ := ΣP) a t g -> g = (match a with 0 => ga | v => hv v end).
  Proof.
    intros (s & s' & o & H); destruct a as [|v]; cbn in H.
    - injection H as _ <- _; reflexivity.
    - destruct (snd s); [discriminate|]; injection H as _ <- _; reflexivity.
  Qed.

  (** The full shift of [n]'s operation 0 and another operation, in either
      direction, at every state. *)
  Lemma shift_cn a b ta tb g :
    CoPair ΣP progP 0 a b -> (a = 0 \/ b = 0) -> yields (Σ := ΣP) a ta g ->
    forall x, shifted (Σ := ΣP) g (@run ΣP b tb x) (@run ΣP b tb (g x)).
  Proof.
    intros Hc Hab Hy [L f]; apply yields_inv in Hy; subst g.
    destruct (copair_inv 0 a b Hc) as (_ & Hne & Ha & Hb).
    destruct Hab as [ -> | -> ].
    - assert (Hv : b <> 0) by congruence.
      destruct b as [|v]; [contradiction|]; cbn.
      destruct f; cbn; [destruct (rev L) as [|[|?] ?]; cbn; exact I|].
      split; [rewrite dellast0_app by exact Hv; reflexivity | split; [intros y; reflexivity | reflexivity]].
    - assert (Hv : a <> 0) by congruence.
      destruct a as [|v]; [contradiction|]; cbn [run ΣP runP].
      split; [|split; [intros y; reflexivity | reflexivity]].
      cbn [fst snd]; rewrite hv_snoc0; reflexivity.
  Qed.

  (** [n]'s pairs are not revert-independent: their inverses do not
      commute, which is what [RecoveryLoc] asks of them. *)
  Lemma loc_pair_not_revert_independent : ~ RevertIndep (Σ := ΣP) 0 0 1 1.
  Proof.
    intros H; destruct (H ga (ex_intro _ s0 (ex_intro _ ([0], false) (ex_intro _ tt eq_refl)))) as [_ Hc].
    specialize (Hc (hv 1) ([0; 1; 2], false) (ex_intro _ s0 (ex_intro _ ([1], false) (ex_intro _ tt eq_refl)))).
    vm_compute in Hc; discriminate.
  Qed.

  (** The pair of the two other components breaks [HRI], even narrowed to
      [CoPairD] (neither provides key 0). *)
  Lemma others_not_hri :
    ~ (forall (k : nat) (a b : nat) (ta tb : nat) (g : St' -> St'), CoPairD ΣP progP k a b -> ta <> tb ->
         yields (Σ := ΣP) a ta g ->
         forall x, After (CoPairD ΣP progP k a) a ta x -> shifted_ok (Σ := ΣP) g (@run ΣP b tb x) (@run ΣP b tb (g x))).
  Proof.
    intros H.
    assert (Hc : CoPairD ΣP progP 0 1 2).
    { exists 2, 3; split; [cbn; apply at_here|]; split; [cbn; apply at_here|]; split.
      - intros k' [<-|[]] [E|[]]; discriminate.
      - cbn; intros [_ [E|[]]]; discriminate. }
    assert (Hy : yields (Σ := ΣP) 1 0 (hv 1)) by (exists s0, ([1], false), tt; reflexivity).
    assert (Ha : @After ΣP (CoPairD ΣP progP 0 1) 1 0 ([1], false)) by
      exact (@af_run ΣP _ 1 0 s0 ([1], false) (hv 1) tt eq_refl).
    pose proof (H 0 1 2 0 1 (hv 1) Hc ltac:(discriminate) Hy ([1], false) Ha) as Sh.
    vm_compute in Sh; destruct Sh as [E _]; discriminate.
  Qed.

  (** ** The execution *)
  Local Notation runL := (run_labels Nat.eq_dec ΣP progP).
  Local Notation shadowL := (shadow_run Nat.eq_dec ΣP progP 1).

  Definition ls1 : list (@Label nat) := [OInsert 0; OInsert 1].
  Definition ls2 : list (@Label nat) :=
    [OInsert 2; OInsert 3;
     LBegin 0; LStep 0; LStep 0;
     LBegin 1; LStep 1; LStep 1;
     LBegin 2; LStep 2; LStep 2;
     LBegin 3; LStep 3; LStep 3;
     ODispose 2; LLeave 2; LUndo 2; LUnloaded 2;
     ODispose 1; LLeave 1; LUndo 1; LUnloaded 1].

  Theorem loc_pairs_not_enough :
    let n := 1 in let cn := 1 in let kn := fun k => Nat.eqb k 0 in
    (** [kn] holds [cn]'s keys *)
    (forall k a, OpAt ΣP k a (body ΣP (progP cn)) -> kn k = true) /\
    (** every operation is well behaved, with a uniform inverse *)
    (forall a t, WellBehaved (Σ := ΣP) a t) /\
    (forall (a : nat) (t : nat) (s1 s2 s1' s2' : St') (g1 g2 : St' -> St') (o1 o2 : unit),
       @run ΣP a t s1 = Some (s1', g1, o1) -> @run ΣP a t s2 = Some (s2', g2, o2) ->
       fun_eq (Σ := ΣP) g1 g2) /\
    (** every pair with an operation of [cn], in either direction, meets
        the shift with its failure half at every state *)
    (forall k a b ta tb g, CoPair ΣP progP k a b ->
       (OpAt ΣP k a (body ΣP (progP cn)) \/ OpAt ΣP k b (body ΣP (progP cn))) ->
       yields (Σ := ΣP) a ta g ->
       forall x, shifted (Σ := ΣP) g (@run ΣP b tb x) (@run ΣP b tb (g x))) /\
    (** the pair of the two other components breaks [HRI] at key 0 *)
    ~ (forall (k : nat) (a b : nat) (ta tb : nat) (g : St' -> St'), CoPairD ΣP progP k a b -> ta <> tb ->
         yields (Σ := ΣP) a ta g ->
         forall x, After (CoPairD ΣP progP k a) a ta x -> shifted_ok (Σ := ΣP) g (@run ΣP b tb x) (@run ΣP b tb (g x))) /\
    (** and recovery fails on an execution where [n] keeps [cn] *)
    exists ls γ σ,
      shadowL (@init nat ΣP nat) ls (fun _ => None) = Some (γ, σ) /\
      Along Nat.eq_dec ΣP progP (CI ΣP n cn) (@init nat ΣP nat) ls /\
      match fibers ΣP γ n with Some f => is_installed ΣP (life ΣP f) = false | None => True end /\
      ~ (forall k, match binds ΣP γ k, σ k with
                   | Some b, Some s => bst ΣP b ≃ s
                   | None, None => True
                   | _, _ => False
                   end).
  Proof.
    intros n cn kn.
    split; [intros k a H; apply opat_inv in H as [-> _]; reflexivity|].
    split; [exact wb|]; split; [exact hui|].
    split.
    { intros k a b ta tb g Hc Hn Hy x.
      destruct (copair_inv k a b Hc) as (-> & _).
      apply (shift_cn a b ta tb g Hc); [|exact Hy].
      destruct Hn as [H|H]; apply opat_inv in H as (_ & [[_ ->]|[[E _]|[E _]]]); auto; discriminate. }
    split; [exact others_not_hri|].
    destruct (shadowL (@init nat ΣP nat) (ls1 ++ ls2) (fun _ => None)) as [[γ σ]|] eqn:E.
    2: { vm_compute in E; discriminate. }
    exists (ls1 ++ ls2), γ, σ; split; [exact E|].
    split.
    { destruct (runL (@init nat ΣP nat) ls1) as [γ1|] eqn:E1; [|vm_compute in E1; discriminate].
      destruct (fibers ΣP γ1 1) as [f1|] eqn:Hf1.
      2: { vm_compute in E1; injection E1 as <-; vm_compute in Hf1; discriminate. }
      assert (Ec : Calculus.comp ΣP f1 = 1).
      { vm_compute in E1; injection E1 as <-; vm_compute in Hf1; injection Hf1 as <-; reflexivity. }
      exact (along_seen Nat.eq_dec ΣP progP 1 1 ls1 ls2 _ γ1 f1 (wf_init Nat.eq_dec ΣP progP) E1 Hf1 Ec). }
    vm_compute in E; injection E as <- <-.
    split; [vm_compute; reflexivity|].
    intros H; specialize (H 0); vm_compute in H; discriminate.
  Qed.
End LocPair.
