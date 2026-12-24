(** * Canonical order for contributions (docs/extensions/CONTRIB.md, stage E6c)

    A middleware chain is the list of contributions under one name, and
    its order is meaning: each handler sees what the one before it passed
    on. [Listeners.v] proves confluence only up to [Permutation], so the
    order there is whatever the schedule left. Here the chain is the
    contributions sorted by a total order the host fixes ([ele]), so it is
    a function of the multiset alone:

    - [sort_unique]: two sorted permutations of one another are equal;
    - [chain_perm]: the chain for a name depends on the multiset alone, so
      any dispatch that folds over it does too;
    - [parties_perm]: the entries in a conflict, listed in the same order,
      depend on the multiset alone (E6a returned [RConflict] bare);
    - [prio_order]: ordering by priority first, then by any total order to
      break ties, meets the hypotheses, so a plugin that must run earlier
      raises its priority instead of loading first;
    - [chain_confluence], [chain_static]: through the summary theorem, two
      schedules (and static assembly) build the same chain for every name,
      under [ContribConf.vmeet] (a read may meet a contribution it cannot
      see).

    The order says which handler runs first; it does not make two handlers
    that do not commute agree. It makes the result depend on the set of
    contributions, which is what confluence asks. *)

From Stdlib Require Import RelationClasses List PeanoNat Bool Permutation Sorting.
From Cordis Require Import Prelude Service ServiceSeq Calculus Recovery Compose
  Confluence SpawnConf Dynamic Summary Listeners Contrib ContribConf.
Import ListNotations.

(** ** Sorting by a total order, and its uniqueness *)
Section Sort.
  Context {A : Type} (le : A -> A -> bool).
  Hypothesis le_total : forall a b, le a b = true \/ le b a = true.
  Hypothesis le_trans : forall a b c, le a b = true -> le b c = true -> le a c = true.
  Hypothesis le_antisym : forall a b, le a b = true -> le b a = true -> a = b.

  Definition R (a b : A) : Prop := le a b = true.

  Fixpoint insert (e : A) (l : list A) : list A :=
    match l with
    | [] => [e]
    | x :: r => if le e x then e :: x :: r else x :: insert e r
    end.

  Fixpoint isort (l : list A) : list A :=
    match l with
    | [] => []
    | x :: r => insert x (isort r)
    end.

  Lemma insert_perm e l : Permutation (insert e l) (e :: l).
  Proof.
    induction l as [|x r IH]; cbn; [reflexivity|].
    destruct (le e x); [reflexivity|].
    transitivity (x :: e :: r); [apply perm_skip, IH | apply perm_swap].
  Qed.

  Lemma isort_perm l : Permutation (isort l) l.
  Proof.
    induction l as [|x r IH]; cbn; [reflexivity|].
    transitivity (x :: isort r); [apply insert_perm | apply perm_skip, IH].
  Qed.

  Lemma not_le e x : le e x = false -> le x e = true.
  Proof. intros H; destruct (le_total e x) as [E|E]; [congruence | exact E]. Qed.

  Lemma insert_hd x e r : HdRel R x r -> R x e -> HdRel R x (insert e r).
  Proof.
    intros Hr Hxe; destruct r as [|y r']; cbn; [constructor; exact Hxe|].
    destruct (le e y); constructor; [exact Hxe | exact (HdRel_inv Hr)].
  Qed.

  Lemma insert_sorted e l : Sorted R l -> Sorted R (insert e l).
  Proof.
    induction l as [|x r IH]; intros S; cbn; [repeat constructor|].
    destruct (le e x) eqn:E.
    - constructor; [exact S | constructor; exact E].
    - destruct (Sorted_inv S) as [Sr Hr].
      constructor; [exact (IH Sr) | exact (insert_hd x e r Hr (not_le e x E))].
  Qed.

  Lemma isort_sorted l : Sorted R (isort l).
  Proof. induction l as [|x r IH]; cbn; [constructor | apply insert_sorted, IH]. Qed.

  Lemma R_trans : Relations_1.Transitive R.
  Proof. intros a b c; exact (le_trans a b c). Qed.

  Theorem sort_unique l1 l2 :
    StronglySorted R l1 -> StronglySorted R l2 -> Permutation l1 l2 -> l1 = l2.
  Proof.
    revert l2; induction l1 as [|a r1 IH]; intros l2 S1 S2 P.
    - exact (eq_sym (Permutation_nil P)).
    - destruct l2 as [|b r2]; [exfalso; exact (Permutation_nil_cons (Permutation_sym P))|].
      destruct (StronglySorted_inv S1) as [S1' F1].
      destruct (StronglySorted_inv S2) as [S2' F2].
      assert (Eab : a = b).
      { pose proof (Permutation_in a P (or_introl eq_refl)) as Ha.
        pose proof (Permutation_in b (Permutation_sym P) (or_introl eq_refl)) as Hb.
        destruct Ha as [Ha|Ha]; [exact (eq_sym Ha)|].
        destruct Hb as [Hb|Hb]; [exact Hb|].
        apply le_antisym; [exact (proj1 (Forall_forall _ _) F1 b Hb)
                          | exact (proj1 (Forall_forall _ _) F2 a Ha)]. }
      subst b; f_equal; apply IH; [exact S1' | exact S2' | exact (Permutation_cons_inv P)].
  Qed.

  Corollary isort_perm_eq l l' : Permutation l l' -> isort l = isort l'.
  Proof.
    intros P; apply sort_unique;
      [apply Sorted_StronglySorted; [exact R_trans | apply isort_sorted]
      |apply Sorted_StronglySorted; [exact R_trans | apply isort_sorted]|].
    transitivity l; [apply isort_perm|].
    transitivity l'; [exact P | symmetry; apply isort_perm].
  Qed.
End Sort.

(** ** Sorting under relative constraints (docs/extensions/LAYERS.md 2.6)

    [before a b] asks [a] to come before [b]. [csort] repeatedly takes,
    among the elements left that nothing left asks to come before, the
    least in the total order [le]; when every element left is asked to
    wait (a cycle), it takes the least of all and records the break.
    Results: [csort_perm] (the multiset alone decides the order and
    whether a cycle was broken), [csort_permutation], [csort_plain]
    (without constraints it is [isort]), [csort_respects] (with no cycle
    broken, every constraint holds), [csort_free] (elements nothing asks
    to wait for keep the total order among themselves, cycle or not). *)
Section CSort.
  Context {A : Type} (le : A -> A -> bool) (eq_dec : forall x y : A, {x = y} + {x <> y}).
  Hypothesis le_total : forall a b, le a b = true \/ le b a = true.
  Hypothesis le_trans : forall a b c, le a b = true -> le b c = true -> le a c = true.
  Hypothesis le_antisym : forall a b, le a b = true -> le b a = true -> a = b.
  Context (before : A -> A -> bool).

  Fixpoint rm (e : A) (l : list A) : list A :=
    match l with
    | [] => []
    | x :: r => if eq_dec x e then r else x :: rm e r
    end.

  Lemma rm_perm e l : In e l -> Permutation l (e :: rm e l).
  Proof.
    induction l as [|x r IH]; intros H; [destruct H|]; cbn.
    destruct (eq_dec x e) as [->|N]; [reflexivity|].
    destruct H as [E|H]; [exfalso; exact (N E)|].
    transitivity (x :: e :: rm e r); [apply perm_skip, IH, H | apply perm_swap].
  Qed.

  Lemma rm_notin e l : ~ In e l -> rm e l = l.
  Proof.
    induction l as [|x r IH]; intros H; [reflexivity|]; cbn.
    destruct (eq_dec x e) as [->|N]; [exfalso; apply H; left; reflexivity|].
    rewrite IH; [reflexivity | intros I; apply H; right; exact I].
  Qed.

  Lemma rm_perm2 e l l' : Permutation l l' -> Permutation (rm e l) (rm e l').
  Proof.
    intros P; destruct (in_dec eq_dec e l) as [I|N].
    - apply (Permutation_cons_inv (a := e)).
      transitivity l; [symmetry; apply rm_perm, I|].
      transitivity l'; [exact P | apply rm_perm, (Permutation_in _ P I)].
    - rewrite (rm_notin e l N), (rm_notin e l'); [exact P|].
      intros I; apply N, (Permutation_in _ (Permutation_sym P) I).
  Qed.

  Lemma rm_in x e l : x <> e -> In x l -> In x (rm e l).
  Proof.
    induction l as [|y r IH]; intros Hn H; [destruct H|]; cbn.
    destruct (eq_dec y e) as [->|N].
    - destruct H as [E|H]; [exfalso; exact (Hn (eq_sym E)) | exact H].
    - destruct H as [E|H]; [left; exact E | right; exact (IH Hn H)].
  Qed.

  Lemma in_rm x e l : In x (rm e l) -> In x l.
  Proof.
    induction l as [|y r IH]; intros H; [destruct H|]; cbn in H.
    destruct (eq_dec y e); [right; exact H|].
    destruct H as [E|H]; [left; exact E | right; exact (IH H)].
  Qed.

  Lemma rm_length e l : In e l -> length l = S (length (rm e l)).
  Proof. intros I; exact (Permutation_length (rm_perm e l I)). Qed.

  (** The least element *)
  Definition minb (x y : A) : A := if le x y then x else y.

  Definition pick (l : list A) : option A :=
    match l with [] => None | x :: r => Some (fold_left minb r x) end.

  Lemma le_refl x : le x x = true.
  Proof. destruct (le_total x x); assumption. Qed.

  Lemma fold_min r x :
    (fold_left minb r x = x \/ In (fold_left minb r x) r) /\
    le (fold_left minb r x) x = true /\ forall y, In y r -> le (fold_left minb r x) y = true.
  Proof.
    revert x; induction r as [|a r IH]; intros x; cbn.
    - split; [left; reflexivity | split; [apply le_refl | intros y []]].
    - destruct (IH (minb x a)) as (Hin & Hle & Hall).
      unfold minb in *; destruct (le x a) eqn:E.
      + split; [destruct Hin as [H|H]; [left; exact H | right; right; exact H]|].
        split; [exact Hle|].
        intros y [<-|Hy]; [exact (le_trans _ _ _ Hle E) | exact (Hall y Hy)].
      + assert (Eax : le a x = true) by (destruct (le_total x a); [congruence | assumption]).
        split; [destruct Hin as [H|H]; [right; left; exact (eq_sym H) | right; right; exact H]|].
        split; [exact (le_trans _ _ _ Hle Eax)|].
        intros y [<-|Hy]; [exact Hle | exact (Hall y Hy)].
  Qed.

  Lemma pick_spec l m : pick l = Some m -> In m l /\ forall y, In y l -> le m y = true.
  Proof.
    destruct l as [|x r]; intros H; [discriminate|]; injection H as <-.
    destruct (fold_min r x) as (Hin & Hle & Hall).
    split; [destruct Hin as [H|H]; [left; exact (eq_sym H) | right; exact H]|].
    intros y [<-|Hy]; [exact Hle | exact (Hall y Hy)].
  Qed.

  Lemma pick_nil l : pick l = None -> l = [].
  Proof. destruct l; [reflexivity | discriminate]. Qed.

  Lemma pick_perm l l' : Permutation l l' -> pick l = pick l'.
  Proof.
    intros P; destruct l as [|x r].
    - rewrite (Permutation_nil P); reflexivity.
    - destruct l' as [|x' r']; [exfalso; exact (Permutation_nil_cons (Permutation_sym P))|].
      destruct (pick_spec (x :: r) _ eq_refl) as (I1 & H1).
      destruct (pick_spec (x' :: r') _ eq_refl) as (I2 & H2).
      cbn; f_equal; apply le_antisym.
      + apply H1, (Permutation_in _ (Permutation_sym P)); exact I2.
      + apply H2, (Permutation_in _ P); exact I1.
  Qed.

  (** The candidates: nothing left asks to come before them. *)
  Definition blocked (rs : list A) (e : A) : bool := existsb (fun e' => before e' e) rs.
  Definition cands (rs : list A) : list A := filter (fun e => negb (blocked rs e)) rs.

  Lemma blocked_perm rs rs' e : Permutation rs rs' -> blocked rs e = blocked rs' e.
  Proof.
    intros P; unfold blocked.
    destruct (existsb (fun e' => before e' e) rs) eqn:E1, (existsb (fun e' => before e' e) rs') eqn:E2;
      try reflexivity.
    - apply existsb_exists in E1; destruct E1 as (y & Hy & Hb).
      assert (C : existsb (fun e' => before e' e) rs' = true)
        by (apply existsb_exists; exists y; split; [exact (Permutation_in _ P Hy) | exact Hb]).
      congruence.
    - apply existsb_exists in E2; destruct E2 as (y & Hy & Hb).
      assert (C : existsb (fun e' => before e' e) rs = true)
        by (apply existsb_exists; exists y; split; [exact (Permutation_in _ (Permutation_sym P) Hy) | exact Hb]).
      congruence.
  Qed.

  Lemma filter_perm_any (f : A -> bool) l l' : Permutation l l' -> Permutation (filter f l) (filter f l').
  Proof.
    induction 1 as [|x l l' _ IH|x y l|l l' l'' _ IH1 _ IH2]; cbn.
    - constructor.
    - destruct (f x); [apply perm_skip|]; exact IH.
    - destruct (f x), (f y); try reflexivity; apply perm_swap.
    - transitivity (filter f l'); assumption.
  Qed.

  Lemma cands_perm rs rs' : Permutation rs rs' -> Permutation (cands rs) (cands rs').
  Proof.
    intros P; unfold cands.
    rewrite (filter_ext (fun e => negb (blocked rs e)) (fun e => negb (blocked rs' e))
               (fun e => f_equal negb (blocked_perm rs rs' e P))).
    apply filter_perm_any, P.
  Qed.

  Fixpoint go (n : nat) (rs : list A) : list A * bool :=
    match n with
    | 0 => ([], false)
    | S n' =>
        match pick (cands rs) with
        | Some e => let r := go n' (rm e rs) in (e :: fst r, snd r)
        | None =>
            match pick rs with
            | Some e => let r := go n' (rm e rs) in (e :: fst r, true)
            | None => ([], false)
            end
        end
    end.

  Definition csort (l : list A) : list A := fst (go (length l) l).
  Definition cbroken (l : list A) : bool := snd (go (length l) l).

  Lemma go_perm n rs rs' : Permutation rs rs' -> go n rs = go n rs'.
  Proof.
    revert rs rs'; induction n as [|n IH]; intros rs rs' P; [reflexivity|]; cbn.
    rewrite (pick_perm _ _ (cands_perm _ _ P)).
    destruct (pick (cands rs')) as [e|].
    - rewrite (IH (rm e rs) (rm e rs') (rm_perm2 e _ _ P)); reflexivity.
    - rewrite (pick_perm _ _ P).
      destruct (pick rs') as [e|]; [|reflexivity].
      rewrite (IH (rm e rs) (rm e rs') (rm_perm2 e _ _ P)); reflexivity.
  Qed.

  Theorem csort_perm l l' : Permutation l l' -> csort l = csort l' /\ cbroken l = cbroken l'.
  Proof.
    intros P; unfold csort, cbroken.
    rewrite (Permutation_length P), (go_perm _ _ _ P); split; reflexivity.
  Qed.

  Lemma cands_in rs e : In e (cands rs) -> In e rs.
  Proof. unfold cands; rewrite filter_In; intros [H _]; exact H. Qed.

  Lemma go_permutation n rs : length rs <= n -> Permutation (fst (go n rs)) rs.
  Proof.
    revert rs; induction n as [|n IH]; intros rs Hl; cbn.
    - destruct rs; [reflexivity | cbn in Hl; exfalso; apply (Nat.nle_succ_0 _ Hl)].
    - destruct (pick (cands rs)) as [e|] eqn:E.
      + pose proof (cands_in _ _ (proj1 (pick_spec _ _ E))) as I.
        cbn [fst]; transitivity (e :: rm e rs); [|symmetry; apply rm_perm, I].
        apply perm_skip, IH; rewrite (rm_length e rs I) in Hl; apply le_S_n, Hl.
      + destruct (pick rs) as [e|] eqn:E2.
        * pose proof (proj1 (pick_spec _ _ E2)) as I.
          cbn [fst]; transitivity (e :: rm e rs); [|symmetry; apply rm_perm, I].
          apply perm_skip, IH; rewrite (rm_length e rs I) in Hl; apply le_S_n, Hl.
        * rewrite (pick_nil _ E2); reflexivity.
  Qed.

  Theorem csort_permutation l : Permutation (csort l) l.
  Proof. apply go_permutation; reflexivity. Qed.

  (** Without constraints: the selection sort, which is [isort]. *)
  Lemma cands_plain rs : (forall x y, before x y = false) -> cands rs = rs.
  Proof.
    intros H; unfold cands, blocked.
    assert (Z : forall l e, existsb (fun e' => before e' e) l = false)
      by (intros l e; induction l as [|y l IHl]; [reflexivity | cbn; rewrite H, IHl; reflexivity]).
    rewrite (filter_ext _ (fun _ => true)); [|intros e; rewrite Z; reflexivity].
    induction rs as [|x r IH]; [reflexivity | cbn; rewrite IH; reflexivity].
  Qed.

  Lemma go_sorted n rs :
    (forall x y, before x y = false) -> length rs <= n ->
    StronglySorted (R le) (fst (go n rs)).
  Proof.
    intros H; revert rs; induction n as [|n IH]; intros rs Hl; cbn; [constructor|].
    rewrite (cands_plain rs H).
    destruct (pick rs) as [e|] eqn:E; [|constructor].
    destruct (pick_spec _ _ E) as (I & Hmin).
    rewrite (rm_length e rs I) in Hl; apply le_S_n in Hl.
    cbn [fst]; constructor; [apply IH, Hl|].
    apply Forall_forall; intros y Hy.
    apply Hmin, (in_rm y e), (Permutation_in _ (go_permutation n _ Hl)), Hy.
  Qed.

  Theorem csort_plain l : (forall x y, before x y = false) -> csort l = isort le l.
  Proof.
    intros H; apply (sort_unique le le_antisym).
    - apply go_sorted; [exact H | reflexivity].
    - apply Sorted_StronglySorted; [exact (R_trans le le_trans) | apply isort_sorted, le_total].
    - transitivity l; [apply csort_permutation | symmetry; apply isort_perm].
  Qed.

  (** No cycle broken: every constraint holds. *)
  Lemma go_respects n rs :
    length rs <= n -> snd (go n rs) = false ->
    forall e1 e2 pre post,
      before e1 e2 = true -> e1 <> e2 -> In e1 rs ->
      fst (go n rs) = pre ++ e2 :: post -> In e1 pre.
  Proof.
    revert rs; induction n as [|n IH]; intros rs Hl Hb e1 e2 pre post Hbe Hne Hin Ho; cbn in *.
    - destruct pre; discriminate.
    - destruct (pick (cands rs)) as [e|] eqn:E.
      + destruct (pick_spec _ _ E) as (Ic & _).
        pose proof (cands_in _ _ Ic) as I.
        rewrite (rm_length e rs I) in Hl; apply le_S_n in Hl.
        cbn [fst snd] in Ho, Hb.
        destruct pre as [|p pre'].
        * injection Ho as Ee _; subst e2.
          unfold cands in Ic; apply filter_In in Ic; destruct Ic as (_ & Nb).
          unfold blocked in Nb; apply negb_true_iff in Nb.
          assert (C : existsb (fun e' => before e' e) rs = true)
            by (apply existsb_exists; exists e1; split; [exact Hin | exact Hbe]).
          congruence.
        * injection Ho as Ep Ho; subst p.
          destruct (eq_dec e1 e) as [->|N]; [left; reflexivity|].
          right; exact (IH (rm e rs) Hl Hb e1 e2 pre' post Hbe Hne (rm_in e1 e rs N Hin) Ho).
      + destruct (pick rs) as [e|]; cbn [snd fst] in Hb, Ho; [discriminate | destruct pre; discriminate].
  Qed.

  Theorem csort_respects l e1 e2 pre post :
    cbroken l = false -> before e1 e2 = true -> e1 <> e2 -> In e1 l ->
    csort l = pre ++ e2 :: post -> In e1 pre.
  Proof. intros Hb; apply (go_respects (length l) l (le_n _) Hb). Qed.

  (** Elements nothing asks to wait for keep the total order among
      themselves, cycle or not: while one of them is left it is a
      candidate, so no cycle is broken and the least candidate is taken. *)
  Definition free (e : A) : Prop := forall e', before e' e = false.

  Lemma free_cand rs e : free e -> In e rs -> In e (cands rs).
  Proof.
    intros F I; unfold cands; apply filter_In; split; [exact I|].
    unfold blocked; apply negb_true_iff.
    induction rs as [|y rs IH]; [reflexivity|]; cbn; rewrite F; cbn.
    destruct (existsb (fun e' => before e' e) rs) eqn:E; [|reflexivity].
    apply existsb_exists in E as (y' & Hy' & Hb); rewrite F in Hb; discriminate.
  Qed.

  Lemma go_free n rs a b P Q :
    length rs <= n -> free a -> free b -> le a b = true -> a <> b -> In b rs ->
    fst (go n rs) = P ++ a :: Q -> In b Q.
  Proof.
    revert rs P; induction n as [|n IH]; intros rs P Hl Fa Fb Hab Ne Ib Ho.
    - cbn in Ho; destruct P; discriminate.
    - assert (Ia : In a rs).
      { apply (Permutation_in _ (go_permutation (S n) rs Hl)); rewrite Ho.
        apply in_or_app; right; left; reflexivity. }
      cbn in Ho.
      destruct (pick (cands rs)) as [e|] eqn:E.
      2: { exfalso; pose proof (pick_nil _ E) as Z.
           pose proof (free_cand rs b Fb Ib) as Ic; rewrite Z in Ic; exact Ic. }
      destruct (pick_spec _ _ E) as (Ic & Hmin).
      pose proof (cands_in _ _ Ic) as Ie.
      assert (Hl' : length (rm e rs) <= n) by (rewrite (rm_length e rs Ie) in Hl; apply le_S_n, Hl).
      cbn [fst] in Ho; destruct P as [|p P'].
      + injection Ho as Ee Eq; subst e Q.
        apply (Permutation_in _ (Permutation_sym (go_permutation n _ Hl'))).
        apply rm_in; [intros E'; exact (Ne (eq_sym E')) | exact Ib].
      + injection Ho as Ep Ho; subst p.
        destruct (eq_dec b e) as [->|Nb].
        * exfalso; apply Ne, le_antisym; [exact Hab | apply Hmin, free_cand; assumption].
        * exact (IH (rm e rs) P' Hl' Fa Fb Hab Ne (rm_in b e rs Nb Ib) Ho).
  Qed.

  Theorem csort_free l a b P Q :
    free a -> free b -> le a b = true -> a <> b -> In b l ->
    csort l = P ++ a :: Q -> In b Q.
  Proof. apply go_free; reflexivity. Qed.
End CSort.

(** ** Priority first, then a tie-break *)
Section Prio.
  Context {A : Type} (key : A -> nat) (tie : A -> A -> bool).
  Hypothesis tie_total : forall a b, tie a b = true \/ tie b a = true.
  Hypothesis tie_trans : forall a b c, tie a b = true -> tie b c = true -> tie a c = true.
  Hypothesis tie_antisym : forall a b, tie a b = true -> tie b a = true -> a = b.

  (** Greater priority runs first. *)
  Definition prio_le (a b : A) : bool :=
    Nat.ltb (key b) (key a) || (Nat.eqb (key a) (key b) && tie a b).

  Lemma prio_order :
    (forall a b, prio_le a b = true \/ prio_le b a = true) /\
    (forall a b c, prio_le a b = true -> prio_le b c = true -> prio_le a c = true) /\
    (forall a b, prio_le a b = true -> prio_le b a = true -> a = b).
  Proof.
    unfold prio_le; repeat split.
    - intros a b.
      destruct (Nat.lt_trichotomy (key a) (key b)) as [H|[H|H]].
      + right; apply orb_true_iff; left; apply Nat.ltb_lt; exact H.
      + rewrite H, Nat.eqb_refl, Nat.ltb_irrefl; cbn.
        destruct (tie_total a b) as [T|T]; [left|right]; exact T.
      + left; apply orb_true_iff; left; apply Nat.ltb_lt; exact H.
    - intros a b c H1 H2.
      apply orb_true_iff in H1, H2; apply orb_true_iff.
      destruct H1 as [H1|H1], H2 as [H2|H2];
        try apply andb_true_iff in H1; try apply andb_true_iff in H2.
      + left; apply Nat.ltb_lt; apply Nat.ltb_lt in H1, H2; eapply Nat.lt_trans; eassumption.
      + left; destruct H2 as [H2 _]; apply Nat.eqb_eq in H2; apply Nat.ltb_lt in H1;
          apply Nat.ltb_lt; rewrite <- H2; exact H1.
      + left; destruct H1 as [H1 _]; apply Nat.eqb_eq in H1; apply Nat.ltb_lt in H2;
          apply Nat.ltb_lt; rewrite H1; exact H2.
      + right; destruct H1 as [E1 T1], H2 as [E2 T2]; apply Nat.eqb_eq in E1, E2.
        apply andb_true_iff; split; [apply Nat.eqb_eq; congruence | exact (tie_trans a b c T1 T2)].
    - intros a b H1 H2.
      apply orb_true_iff in H1, H2.
      destruct H1 as [H1|H1], H2 as [H2|H2].
      + apply Nat.ltb_lt in H1, H2; exfalso; exact (Nat.lt_asymm _ _ H1 H2).
      + apply andb_true_iff in H2; destruct H2 as [E _]; apply Nat.eqb_eq in E;
          apply Nat.ltb_lt in H1; exfalso; rewrite E in H1; exact (Nat.lt_irrefl _ H1).
      + apply andb_true_iff in H1; destruct H1 as [E _]; apply Nat.eqb_eq in E;
          apply Nat.ltb_lt in H2; exfalso; rewrite E in H2; exact (Nat.lt_irrefl _ H2).
      + apply andb_true_iff in H1, H2; exact (tie_antisym a b (proj2 H1) (proj2 H2)).
  Qed.
End Prio.

(** ** Chains and conflict parties on contribution keys *)
Section Chains.
  Context (Tag Name V : Type).
  Context (tag_eq_dec : forall x y : Tag, {x = y} + {x <> y}).
  Context (name_eq_dec : forall x y : Name, {x = y} + {x <> y}).
  Context (v_eq_dec : forall x y : V, {x = y} + {x <> y}).
  Context (public : Name -> bool) (prio : V -> nat).
  Context (ele : Entry Tag Name V -> Entry Tag Name V -> bool).
  Hypothesis ele_total : forall a b, ele a b = true \/ ele b a = true.
  Hypothesis ele_trans : forall a b c, ele a b = true -> ele b c = true -> ele a c = true.
  Hypothesis ele_antisym : forall a b, ele a b = true -> ele b a = true -> a = b.

  Local Notation CS := (Contrib Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).
  Local Notation Entry := (Entry Tag Name V).
  Local Notation visible_to := (visible_to Tag Name V tag_eq_dec name_eq_dec public).
  Local Notation top := (top Tag Name V tag_eq_dec name_eq_dec v_eq_dec prio).

  (** The chain under name [x]: every contribution to it, in order. *)
  Definition chain (s : list Entry) (x : Name) : list Entry :=
    isort ele (filter (fun e => neqb Name name_eq_dec (ename Tag Name V e) x) s).

  (** The entries a read of [x] by [q] finds in conflict, in order. *)
  Definition parties (s : list Entry) (q : Tag) (x : Name) : list Entry :=
    isort ele (top (filter (visible_to q x) s)).

  Theorem chain_perm s s' x : Permutation s s' -> chain s x = chain s' x.
  Proof.
    intros P; apply (isort_perm_eq ele ele_total ele_trans ele_antisym).
    exact (filter_perm Tag Name V _ s s' P).
  Qed.

  Theorem parties_perm s s' q x : Permutation s s' -> parties s q x = parties s' q x.
  Proof.
    intros P; apply (isort_perm_eq ele ele_total ele_trans ele_antisym).
    apply top_perm, filter_perm, P.
  Qed.

  (** Every party is a live contribution visible to [q]. *)
  Lemma parties_in s q x e :
    In e (parties s q x) -> In e s /\ visible_to q x e = true.
  Proof.
    intros H; unfold parties in H.
    apply (Permutation_in _ (isort_perm ele _)) in H.
    unfold top in H; apply nodup_In, filter_In in H; destruct H as [H _].
    apply filter_In in H; exact H.
  Qed.

  (** ** Through the summary theorem *)
  Section Summaries.
    Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
    Context {C : Type} (prog : C -> @Component K CS C).

    Lemma agree_chain l1 l2 (γ1 γ2 : @State K CS C) :
      AgreeL CS l1 l2 γ1 γ2 ->
      forall k b1 b2, binds CS γ1 k = Some b1 -> binds CS γ2 k = Some b2 ->
        (forall x, chain (bst CS b1) x = chain (bst CS b2) x) /\
        (forall q x, parties (bst CS b1) q x = parties (bst CS b2) q x).
    Proof.
      intros A k b1 b2 H1 H2.
      destruct A as (_ & _ & _ & _ & _ & _ & _ & _ & St).
      pose proof (St k b1 b2 H1 H2) as P.
      split; [intros x; exact (chain_perm _ _ x P) | intros q x; exact (parties_perm _ _ q x P)].
    Qed.

    Theorem chain_confluence rank ins (γ1 γ2 : @State K CS C) rs1 rs2 :
      Covers CS prog (vmeet Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio) ->
      RankInc CS prog rank ->
      DRun K_eq_dec CS prog (@init K CS C) [] ins γ1 rs1 ->
      DRun K_eq_dec CS prog (@init K CS C) [] ins γ2 rs2 ->
      quiet K_eq_dec CS prog γ1 -> quiet K_eq_dec CS prog γ2 -> NoFailed CS γ1 -> NoFailed CS γ2 ->
      forall k b1 b2, binds CS γ1 k = Some b1 -> binds CS γ2 k = Some b2 ->
        (forall x, chain (bst CS b1) x = chain (bst CS b2) x) /\
        (forall q x, parties (bst CS b1) q x = parties (bst CS b2) q x).
    Proof.
      intros HG HO R1 R2 Q1 Q2 N1 N2.
      exact (agree_chain _ _ γ1 γ2
               (summary_confluence K_eq_dec CS prog _ rank ins γ1 γ2 rs1 rs2
                  (confhyps_u CS prog _ (vmeet_hyps Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio))
                  HG HO R1 R2 Q1 Q2 N1 N2)).
    Qed.

    Theorem chain_static rank ins (γ γs : @State K CS C) rs rss :
      Covers CS prog (vmeet Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio) ->
      RankInc CS prog rank ->
      DRun K_eq_dec CS prog (@init K CS C) [] ins γ rs ->
      DRun K_eq_dec CS prog (@init K CS C) [] (map IIns (scomps ins)) γs rss ->
      quiet K_eq_dec CS prog γ -> quiet K_eq_dec CS prog γs -> NoFailed CS γ -> NoFailed CS γs ->
      forall k b bs, binds CS γ k = Some b -> binds CS γs k = Some bs ->
        (forall x, chain (bst CS b) x = chain (bst CS bs) x) /\
        (forall q x, parties (bst CS b) q x = parties (bst CS bs) q x).
    Proof.
      intros HG HO R1 R2 Q1 Q2 N1 N2.
      exact (agree_chain _ _ γ γs
               (summary_static K_eq_dec CS prog _ rank ins γ γs rs rss
                  (confhyps_u CS prog _ (vmeet_hyps Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio))
                  HG HO R1 R2 Q1 Q2 N1 N2)).
    Qed.
  End Summaries.
End Chains.
