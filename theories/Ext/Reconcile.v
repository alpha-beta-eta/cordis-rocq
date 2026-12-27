(** * A group that reconciles its members (docs/extensions/EXTENSIONS.md, section 2.6)

    The flat reading of a group: its members are roots, inserted and
    disposed through the record, and the group is an emitting fiber
    ([Ext/Emit.v]) that, given a new member list [L], writes the inputs
    that take the record to [L]. This is close to the keyed diff of a
    group's update in upstream Cordis (8dece7f packages/group/src/index.ts:82-106):
    children are keyed by their declaration's id; an id no longer declared
    is disposed, a new id is created, and a kept id whose declaration
    changed receives [fiber.update(decl)]. Here a member is keyed by its
    component, which carries its spec, so a changed config is a dispose
    and an insert.

    - [mem c]: [c] is one of the group's member components. A member
      component carries its spec, so a changed config is another component.
    - [reconcile R L]: walk the live members of the record [R] in
      insertion order; keep the first live root of each component of [L],
      dispose the rest; then insert the components of [L] not kept.

    Results:
    - [reconcile_outcome]: after the reconciliation, the survivors are
      those of [R] that are not members, followed by [L], up to a
      permutation. So a group meets O3 by construction.
    - [reconcile_fix]: reconciling again to the same list writes nothing.
      A group that receives the configuration it already realizes does not
      orchestrate, which is O2's "no loop" for this emitter
      (cf. dsh-free-search's write-back loop, docs/audit/PLUGIN-AUDIT.md).
    - [reconcile_complete]: an execution whose record ends with the
      reconciliation, once the state is quiet with no failed fiber
      (whatever is left in the event queue), agrees up to renaming with loading the non-member
      survivors and [L] from scratch. This is the paper's claim (§5.2.1,
      after Theorem 80) for the group's keyed diff, in the flat reading.

    The nested reading by a key ([member_within_group], [group_scope]):
    the group provides a key every member declares, so members stop with
    the group and come back with it, while staying roots.

    Members as spawned children of the group's fiber, where the keyed
    diff removes [USpawn] items from the middle of an accumulator, are in
    [Ext/Nested.v]. *)

From Stdlib Require Import List PeanoNat Bool Lia Permutation.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode StateConf SpawnConf Dynamic Compose Summary
  Structured.
From Cordis Require Import Ext.Orchestrator Ext.Emit.
Import ListNotations.

(** ** List lemmas *)
Section Lists.
  Lemma perm_split {A} (h : A -> bool) (l : list A) :
    Permutation l (filter h l ++ filter (fun x => negb (h x)) l).
  Proof.
    induction l as [|a l IH]; cbn; [constructor|].
    destruct (h a); cbn.
    - constructor; exact IH.
    - eapply perm_trans; [apply perm_skip; exact IH|]; apply Permutation_middle.
  Qed.

  Lemma filter_filter' {A} (f g : A -> bool) (l : list A) :
    filter f (filter g l) = filter (fun x => g x && f x) l.
  Proof.
    induction l as [|a l IH]; cbn; [reflexivity|].
    destruct (g a); cbn; [destruct (f a); cbn|]; rewrite IH; reflexivity.
  Qed.

  Lemma filter_map_snd {A B} (h : B -> bool) (l : list (A * B)) :
    filter h (map snd l) = map snd (filter (fun p => h (snd p)) l).
  Proof. induction l as [|[a b] l IH]; cbn; [reflexivity|]; destruct (h b); cbn; rewrite IH; reflexivity. Qed.

  Lemma filter_all {A} (f : A -> bool) (l : list A) : (forall x, In x l -> f x = true) -> filter f l = l.
  Proof.
    induction l as [|a l IH]; intros H; cbn; [reflexivity|].
    rewrite (H a (or_introl eq_refl)), IH; [reflexivity|]; intros x Hx; exact (H x (or_intror Hx)).
  Qed.

  Lemma filter_none {A} (f : A -> bool) (l : list A) : (forall x, In x l -> f x = false) -> filter f l = [].
  Proof.
    induction l as [|a l IH]; intros H; cbn; [reflexivity|].
    rewrite (H a (or_introl eq_refl)); apply IH; intros x Hx; exact (H x (or_intror Hx)).
  Qed.

  (** Keep the elements at indices [f] accepts, from [k], as a filter over slots. *)
  Definition slots {A} (l : list A) (k : nat) : list (nat * A) := combine (seq k (length l)) l.

  Lemma keepi_slots {A} f (l : list A) k :
    keepi f l k = map snd (filter (fun p => f (fst p)) (slots l k)).
  Proof.
    unfold slots; revert k; induction l as [|a l IH]; intros k; [reflexivity|].
    cbn [keepi length seq combine filter fst]; destruct (f k); cbn [map snd]; rewrite IH; reflexivity.
  Qed.

  Lemma slots_fst {A} (l : list A) k : map fst (slots l k) = seq k (length l).
  Proof.
    unfold slots; revert k; induction l as [|a l IH]; intros k; [reflexivity|].
    cbn; f_equal; exact (IH _).
  Qed.

  Lemma slots_snd {A} (l : list A) k : map snd (slots l k) = l.
  Proof.
    unfold slots; revert k; induction l as [|a l IH]; intros k; [reflexivity|].
    cbn; f_equal; exact (IH _).
  Qed.

  Lemma slots_app {A} (l1 l2 : list A) k : slots (l1 ++ l2) k = slots l1 k ++ slots l2 (k + length l1).
  Proof.
    unfold slots; revert k; induction l1 as [|a l1 IH]; intros k; cbn.
    - rewrite Nat.add_0_r; reflexivity.
    - f_equal; rewrite IH, Nat.add_succ_r; reflexivity.
  Qed.

  Lemma slots_ix {A} (l : list A) k p : In p (slots l k) -> k <= fst p < k + length l.
  Proof.
    intros H; assert (Hf : In (fst p) (map fst (slots l k))) by (apply in_map; exact H).
    rewrite slots_fst in Hf; apply in_seq in Hf; exact Hf.
  Qed.

  Lemma slots_nodup {A} (l : list A) k : NoDup (map fst (slots l k)).
  Proof. rewrite slots_fst; apply seq_NoDup. Qed.

  Lemma fst_inj {A B} (l : list (A * B)) p q :
    NoDup (map fst l) -> In p l -> In q l -> fst p = fst q -> p = q.
  Proof.
    induction l as [|r l IH]; intros N Hp Hq E; [destruct Hp|].
    cbn in N; apply NoDup_cons_iff in N as [Nr N].
    destruct Hp as [<-|Hp], Hq as [<-|Hq]; [reflexivity| | |exact (IH N Hp Hq E)].
    - exfalso; apply Nr; rewrite E; apply in_map; exact Hq.
    - exfalso; apply Nr; rewrite <- E; apply in_map; exact Hp.
  Qed.

  Lemma keepi_app {A} f (l1 l2 : list A) k :
    keepi f (l1 ++ l2) k = keepi f l1 k ++ keepi f l2 (k + length l1).
  Proof.
    revert k; induction l1 as [|a l1 IH]; intros k; cbn.
    - rewrite Nat.add_0_r; reflexivity.
    - rewrite IH, Nat.add_succ_r; destruct (f k); reflexivity.
  Qed.

  Lemma keepi_from {A} f (l : list A) k : (forall i, k <= i -> f i = true) -> keepi f l k = l.
  Proof.
    revert k; induction l as [|a l IH]; intros k H; cbn; [reflexivity|].
    rewrite (H k (le_n k)), IH; [reflexivity|]; intros i Hi; apply H; lia.
  Qed.
End Lists.

(** ** Reconciliation *)
Section Reconcile.
  Context {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Variable mem : C -> bool.
  Local Notation Input := (@Input C).
  Local Notation nonmem := (fun c => negb (mem c)).

  Definition inC (c : C) (l : list C) : bool := if in_dec C_eq_dec c l then true else false.
  Definition inN (i : nat) (l : list nat) : bool := if in_dec Nat.eq_dec i l then true else false.

  Lemma inC_spec c l : inC c l = true <-> In c l.
  Proof. unfold inC; destruct (in_dec C_eq_dec c l); split; congruence || tauto. Qed.

  Lemma inN_spec i l : inN i l = true <-> In i l.
  Proof. unfold inN; destruct (in_dec Nat.eq_dec i l); split; congruence || tauto. Qed.

  Lemma inN_false i l : ~ In i l -> inN i l = false.
  Proof. intros H; destruct (inN i l) eqn:E; [apply inN_spec in E; contradiction | reflexivity]. Qed.

  (** The live members of a record, with their insertion index. *)
  Definition lmem (R : list Input) : list (nat * C) :=
    filter (fun p => live_ix R (fst p) && mem (snd p)) (slots (icomps R) 0).

  (** Keep the first live root of each wanted component; the indices of the
      others are disposed. *)
  Fixpoint pick (L kept : list C) (lm : list (nat * C)) : list C * list nat :=
    match lm with
    | [] => (kept, [])
    | (i, c) :: r =>
        if inC c L && negb (inC c kept) then pick L (kept ++ [c]) r
        else let '(k, d) := pick L kept r in (k, i :: d)
    end.

  Definition reconcile (R : list Input) (L : list C) : list Input :=
    let '(kept, D) := pick L [] (lmem R) in
    map IDis D ++ map IIns (filter (fun c => negb (inC c kept)) L).

  Lemma pick_spec L lm k0 :
    NoDup (map fst lm) -> NoDup k0 -> incl k0 L ->
    exists K' D, pick L k0 lm = (k0 ++ K', D) /\
      map snd (filter (fun p => negb (inN (fst p) D)) lm) = K' /\
      incl D (map fst lm) /\ NoDup (k0 ++ K') /\ incl (k0 ++ K') L.
  Proof.
    revert k0; induction lm as [|[i c] r IH]; intros k0 N Nk Ik.
    - exists [], []; rewrite app_nil_r; cbn; repeat split; auto; intros x [].
    - cbn in N; apply NoDup_cons_iff in N as [Ni N]; cbn [pick].
      destruct (inC c L && negb (inC c k0)) eqn:B.
      + apply andb_true_iff in B as [BL Bk]; apply negb_true_iff in Bk.
        apply inC_spec in BL.
        assert (Nk' : NoDup (k0 ++ [c])).
        { apply NoDup_app; [exact Nk | constructor; [intros []|constructor] |].
          intros x Hx [<-|[]]; apply inC_spec in Hx; congruence. }
        assert (Ik' : incl (k0 ++ [c]) L) by (intros x Hx; apply in_app_iff in Hx as [Hx|[<-|[]]]; auto).
        destruct (IH (k0 ++ [c]) N Nk' Ik') as (K'' & D & Hp & Hf & Hd & Hn & Hi).
        exists (c :: K''), D; rewrite Hp, <- app_assoc; cbn [app].
        split; [reflexivity|]; split.
        * cbn [filter fst]; rewrite (inN_false i D (fun H => Ni (Hd i H))); cbn; rewrite Hf; reflexivity.
        * split; [intros x Hx; right; exact (Hd x Hx)|].
          rewrite <- app_assoc in Hn, Hi; split; assumption.
      + destruct (IH k0 N Nk Ik) as (K' & D & Hp & Hf & Hd & Hn & Hi).
        rewrite Hp; exists K', (i :: D); split; [reflexivity|]; split.
        * cbn [filter fst].
          assert (Hii : inN i (i :: D) = true) by (apply inN_spec; left; reflexivity).
          rewrite Hii; cbn [negb]; rewrite <- Hf; f_equal; apply filter_ext_in.
          intros [j c'] Hj; cbn [fst].
          assert (Hne : j <> i) by (intros ->; apply Ni; exact (in_map fst _ _ Hj)).
          destruct (inN j D) eqn:E1, (inN j (i :: D)) eqn:E2; try reflexivity.
          -- apply inN_spec in E1; rewrite (proj2 (inN_spec j (i :: D)) (or_intror E1)) in E2; discriminate.
          -- apply inN_spec in E2; destruct E2 as [<-|E2]; [congruence|].
             rewrite (proj2 (inN_spec j D) E2) in E1; discriminate.
        * split; [intros x [<-|Hx]; [left; reflexivity | right; exact (Hd x Hx)]|].
          split; assumption.
  Qed.

  (** Every disposal in the record names an index already inserted. *)
  Definition Bdis (R : list Input) : Prop := forall i, In (IDis i) R -> i < length (icomps R).

  Lemma icomps_rec D (N : list C) : icomps (map IDis D ++ map IIns N) = N.
  Proof. induction D as [|d D IH]; cbn; [induction N as [|c N IH]; cbn; [reflexivity | f_equal; exact IH] | exact IH]. Qed.

  Lemma existsb_dis i D : existsb (isdis i) (map (@IDis C) D) = inN i D.
  Proof.
    apply eq_true_iff_eq; rewrite existsb_exists, inN_spec; split.
    - intros (x & Hx & Hd); apply in_map_iff in Hx as (j & <- & Hj); cbn in Hd.
      apply Nat.eqb_eq in Hd as ->; exact Hj.
    - intros H; exists (IDis i); split; [apply in_map; exact H | cbn; apply Nat.eqb_refl].
  Qed.

  Lemma live_rec (R : list Input) D (N : list C) i :
    live_ix (R ++ map IDis D ++ map IIns N) i = live_ix R i && negb (inN i D).
  Proof.
    unfold live_ix; rewrite !existsb_app, existsb_dis.
    replace (existsb (isdis i) (map IIns N)) with false
      by (induction N as [|c N IH]; cbn; [reflexivity | exact IH]).
    rewrite orb_false_r, negb_orb; reflexivity.
  Qed.

  (** The survivors of [R ++ map IDis D ++ map IIns N], when [D] names only
      live members of [R]. *)
  Lemma scomps_rec (R : list Input) D (N : list C) :
    Bdis R -> incl D (map fst (lmem R)) ->
    scomps (R ++ map IDis D ++ map IIns N) =
      map snd (filter (fun p => live_ix R (fst p) && negb (inN (fst p) D)) (slots (icomps R) 0)) ++ N.
  Proof.
    intros Bd Hd; unfold scomps; rewrite icomps_app, icomps_rec, keepi_app; cbn [Nat.add].
    f_equal.
    - rewrite keepi_slots; f_equal; apply filter_ext; intros p; apply live_rec.
    - apply keepi_from; intros i Hi; rewrite live_rec.
      assert (L1 : live_ix R i = true).
      { apply live_ix_spec; intros A; specialize (Bd i A); lia. }
      assert (L2 : inN i D = false).
      { apply inN_false; intros A; apply Hd in A; apply in_map_iff in A as (p & <- & Hp).
        unfold lmem in Hp; apply filter_In in Hp as (Hp & _); apply slots_ix in Hp; lia. }
      rewrite L1, L2; reflexivity.
  Qed.

  Section Outcome.
    Variables (R : list Input) (L : list C).
    Hypothesis Bd : Bdis R.
    Hypothesis NL : NoDup L.
    Hypothesis ML : forall c, In c L -> mem c = true.

    Local Notation P := (slots (icomps R) 0).

    Lemma lmem_nodup : NoDup (map fst (lmem R)).
    Proof.
      unfold lmem; pose proof (slots_nodup (icomps R) 0) as N; revert N.
      generalize P; intros l; induction l as [|q l IH]; intros N; cbn; [constructor|].
      cbn in N; apply NoDup_cons_iff in N as [Nq N].
      destruct (live_ix R (fst q) && mem (snd q)); cbn; [|exact (IH N)].
      constructor; [|exact (IH N)].
      intros A; apply Nq; apply in_map_iff in A as (p & E & Hp); apply filter_In in Hp as (Hp & _).
      rewrite <- E; apply in_map; exact Hp.
    Qed.

    (** The kept members, and the survivors that are not members. *)
    Lemma rec_parts K' D :
      pick L [] (lmem R) = (K', D) -> incl D (map fst (lmem R)) ->
      map snd (filter (fun p => negb (inN (fst p) D)) (lmem R)) = K' ->
      Permutation (map snd (filter (fun p => live_ix R (fst p) && negb (inN (fst p) D)) P))
                  (filter nonmem (scomps R) ++ K').
    Proof.
      intros _ Hd Hf.
      set (g := fun p : nat * C => live_ix R (fst p) && negb (inN (fst p) D)).
      eapply perm_trans; [apply Permutation_map; apply (perm_split (fun p => nonmem (snd p)))|].
      rewrite map_app; apply Permutation_app.
      - (* the non-members: none is disposed *)
        unfold scomps; rewrite keepi_slots, filter_map_snd, !filter_filter'.
        apply Permutation_refl'; f_equal; apply filter_ext_in; intros p Hp; unfold g.
        destruct (mem (snd p)) eqn:M; cbn; [rewrite !andb_false_r; reflexivity|].
        rewrite !andb_true_r.
        destruct (inN (fst p) D) eqn:I; cbn; [|rewrite andb_true_r; reflexivity].
        exfalso; apply inN_spec, Hd in I; apply in_map_iff in I as (q & Eq & Hq).
        pose proof Hq as Hq'; unfold lmem in Hq'; apply filter_In in Hq' as (Hq' & Bq).
        rewrite (fst_inj _ _ _ (slots_nodup (icomps R) 0) Hq' Hp Eq) in Bq.
        rewrite M, andb_false_r in Bq; discriminate.
      - (* the members: those kept *)
        rewrite <- Hf; apply Permutation_refl'; unfold lmem; rewrite filter_filter', filter_filter'.
        f_equal; apply filter_ext; intros p; unfold g; cbn.
        destruct (live_ix R (fst p)), (inN (fst p) D), (mem (snd p)); reflexivity.
    Qed.

    Theorem reconcile_outcome :
      Permutation (scomps (R ++ reconcile R L)) (filter nonmem (scomps R) ++ L).
    Proof.
      unfold reconcile.
      destruct (pick_spec L (lmem R) [] lmem_nodup (NoDup_nil _) (fun x (H : In x []) => match H with end))
        as (K' & D & Hp & Hf & Hd & Hn & Hi).
      cbn [app] in Hp, Hn, Hi; rewrite Hp.
      rewrite (scomps_rec R D _ Bd Hd).
      eapply perm_trans; [apply Permutation_app_tail; exact (rec_parts K' D Hp Hd Hf)|].
      rewrite <- app_assoc; apply Permutation_app_head.
      (* K' ++ (L minus K') is L *)
      eapply perm_trans; [|apply Permutation_sym; apply (perm_split (fun c => inC c K') L)].
      apply Permutation_app_tail.
      apply NoDup_Permutation; [exact Hn | apply NoDup_filter; exact NL|].
      intros x; rewrite filter_In, inC_spec; split; [intros Hx; split; [exact (Hi x Hx) | exact Hx] | tauto].
    Qed.
  End Outcome.

  (** ** Reconciling again to the same list writes nothing *)
  Lemma pick_all L lm k0 :
    NoDup (k0 ++ map snd lm) -> (forall c, In c (map snd lm) -> In c L) ->
    pick L k0 lm = (k0 ++ map snd lm, []).
  Proof.
    revert k0; induction lm as [|[i c] r IH]; intros k0 N H; cbn [pick map snd].
    - rewrite app_nil_r; reflexivity.
    - assert (BL : inC c L = true) by (apply inC_spec, H; left; reflexivity).
      assert (Bk : inC c k0 = false).
      { destruct (inC c k0) eqn:E; [|reflexivity]; apply inC_spec in E.
        cbn in N; apply NoDup_remove_2 in N; exfalso; apply N; apply in_app_iff; left; exact E. }
      rewrite BL, Bk; cbn [andb negb].
      replace (k0 ++ c :: map snd r) with ((k0 ++ [c]) ++ map snd r) by (rewrite <- app_assoc; reflexivity).
      apply IH; [rewrite <- app_assoc; exact N|].
      intros x Hx; apply H; right; exact Hx.
  Qed.

  Theorem reconcile_fix R L :
    Bdis R -> NoDup L -> (forall c, In c L -> mem c = true) ->
    reconcile (R ++ reconcile R L) L = [].
  Proof.
    intros Bd NL ML.
    unfold reconcile at 2.
    destruct (pick_spec L (lmem R) [] (lmem_nodup R) (NoDup_nil _) (fun x (H : In x []) => match H with end))
      as (K' & D & Hp & Hf & Hd & Hn & Hi).
    cbn [app] in Hp, Hn, Hi; rewrite Hp.
    set (N := filter (fun c => negb (inC c K')) L).
    (* the live members after the first reconciliation: those kept, then N *)
    assert (LM : map snd (lmem (R ++ map IDis D ++ map IIns N)) = K' ++ N).
    { unfold lmem; rewrite icomps_app, icomps_rec, slots_app, filter_app, map_app; cbn [Nat.add].
      f_equal.
      - rewrite <- Hf; unfold lmem; rewrite filter_filter'; f_equal; apply filter_ext; intros p.
        rewrite live_rec; destruct (live_ix R (fst p)), (inN (fst p) D), (mem (snd p)); reflexivity.
      - rewrite filter_all; [apply slots_snd|].
        intros p Hs0; pose proof (slots_ix _ _ _ Hs0) as Ix; rewrite live_rec.
        assert (L1 : live_ix R (fst p) = true) by (apply live_ix_spec; intros A; specialize (Bd _ A); lia).
        assert (L2 : inN (fst p) D = false).
        { apply inN_false; intros A; apply Hd in A; apply in_map_iff in A as (q & Eq & Hq).
          unfold lmem in Hq; apply filter_In in Hq as (Hq & _); apply slots_ix in Hq; lia. }
        assert (M : mem (snd p) = true).
        { apply ML; assert (Hs : In (snd p) (map snd (slots N (length (icomps R))))) by (apply in_map; exact Hs0).
          rewrite slots_snd in Hs; unfold N in Hs; apply filter_In in Hs as (Hs & _); exact Hs. }
        rewrite L1, L2, M; reflexivity. }
    assert (ND : NoDup (K' ++ N)).
    { apply NoDup_app; [exact Hn | apply NoDup_filter; exact NL|].
      intros x Hx Hy; unfold N in Hy; apply filter_In in Hy as (_ & Hy).
      apply inC_spec in Hx; rewrite Hx in Hy; discriminate. }
    unfold reconcile.
    rewrite (pick_all L _ [] ltac:(cbn; rewrite LM; exact ND)
               ltac:(intros c Hc; rewrite LM in Hc; apply in_app_iff in Hc as [Hc|Hc];
                     [exact (Hi c Hc) | unfold N in Hc; apply filter_In in Hc as (Hc & _); exact Hc])).
    cbn [app map]; rewrite LM.
    rewrite filter_none; [reflexivity|].
    intros c Hc; destruct (inC c (K' ++ N)) eqn:E; [reflexivity|]; exfalso.
    assert (A : ~ In c (K' ++ N)) by (intros A; apply inC_spec in A; congruence).
    apply A, in_app_iff; destruct (inC c K') eqn:E'.
    - left; apply inC_spec; exact E'.
    - right; unfold N; apply filter_In; split; [exact Hc | rewrite E'; reflexivity].
  Qed.
End Reconcile.

(** ** The group as an emitting fiber: a reconciliation is complete once issued *)
Section Complete.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).
  Context (C_eq_dec : forall x y : C, {x = y} + {x <> y}) (mem : C -> bool).

  Local Notation State := (@State K Σ C).
  Local Notation Input := (@Input C).
  Local Notation S := (St Σ).
  Local Notation DRun := (DRun K_eq_dec Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation reconcile := (reconcile C_eq_dec mem).

  (** In an orchestrated execution every disposal names an earlier insertion. *)
  Lemma drun_bdis (γ : State) rs ins γ' rs' :
    DRun γ rs ins γ' rs' ->
    forall pre i suf, ins = pre ++ IDis i :: suf -> i < length rs + length (icomps pre).
  Proof.
    induction 1 as [γ rs|γ rs ins ℓ γ1 γ2 rs2 _ _ _ IH|γ rs x ins ℓ γ1 γ2 rs2 Ho _ _ IH];
      intros pre i suf E.
    - destruct pre; discriminate.
    - exact (IH pre i suf E).
    - destruct pre as [|y pre]; cbn in E; injection E as Ex Er.
      + subst x; cbn in Ho; destruct (nth_error rs i) eqn:N; [|discriminate].
        assert (i < length rs) by (apply nth_error_Some; congruence); cbn; lia.
      + subst y; specialize (IH pre i suf Er).
        destruct x; cbn in IH |- *; rewrite ?length_app in IH; cbn in IH; lia.
  Qed.

  Lemma bdis_prefix R rest (γ' : State) rs' :
    DRun (@init K Σ C) [] (R ++ rest) γ' rs' -> Bdis R.
  Proof.
    intros D i Hi; apply in_split in Hi as (pre & suf & ->).
    pose proof (drun_bdis _ _ _ _ _ D pre i (suf ++ rest) ltac:(rewrite <- app_assoc; reflexivity)) as H.
    cbn in H; rewrite icomps_app; cbn; rewrite length_app; lia.
  Qed.

  Variable rank : C -> nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Hypothesis Hwb : forall a t, WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : S),
    match run a t s, run a t' s with
    | None, None => True
    | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ s1 s2 /\ o1 = o2
    | _, _ => False
    end.
  Hypothesis HRI : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : S -> S), CoPair Σ prog k a b -> ta <> tb ->
    yields (Σ := Σ) a ta g ->
    forall x, After (CoPair Σ prog k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Hypothesis HCom : forall (k : K) (a b : Op Σ) (ta tb : nat), CoPair Σ prog k a b -> ta <> tb ->
    Commute (Σ := Σ) a ta b tb.

  Variable E : Type.
  Variable emit : C -> E -> list Input -> list Input.

  (** The non-member survivors of [R], then [L]: what loading the
      reconciled configuration from scratch inserts. *)
  Definition scratch (R : list Input) (L : list C) : list Input :=
    map IIns (filter (fun c => negb (mem c)) (scomps R) ++ L).

  Theorem reconcile_complete (γ γs : State) rs rss R L p :
    ERun K_eq_dec Σ prog E emit (@init K Σ C) [] [] [] γ rs (R ++ reconcile R L) p ->
    NoDup L ->
    DRun (@init K Σ C) [] (scratch R L) γs rss ->
    quiet K_eq_dec Σ prog γ -> quiet K_eq_dec Σ prog γs -> NoFailed Σ γ -> NoFailed Σ γs ->
    exists π : nat -> nat, (forall x y, π x = π y -> x = y) /\
      AgreeL Σ (slab rs (R ++ reconcile R L)) (fun n => π (slab rss (scratch R L) n)) γ γs.
  Proof.
    intros Er NL Ds Q Qs NF NFs.
    pose proof (erun_init K_eq_dec Σ prog E emit _ _ _ _ Er) as D.
    apply (dynamic_agree_perm K_eq_dec Σ prog rank Hrank (fun a t _ => Hwb a t)
             (fun a t s1 s2 s1' s2' g1 g2 o1 o2 _ => HUI a t s1 s2 s1' s2' g1 g2 o1 o2)
             (fun a t t' s _ => HTI a t t' s) HRI HCom
             _ _ γ γs rs rss D Ds); try assumption.
    unfold SameOutcome, scratch; rewrite scomps_static.
    exact (reconcile_outcome C_eq_dec mem R L (bdis_prefix R _ γ rs D) NL).
  Qed.
End Complete.

(** ** Members nested in the group by a key

    The nested reading by dependency: the group provides a key [gk] and
    every member declares it. Members stay roots, so everything above
    holds unchanged, and their lifetimes nest in the group's along the
    dependency edge:
    - [member_within_group]: at every well-formed state (so every state an
      emitting execution reaches, [emit_wf]), an installed member resolves
      [gk] to a binding whose owner, the group, is installed and still
      holds the item that withdraws it. The core's [unload_waits] then
      keeps the group from undoing anything while a member still resolves
      it: members tear down against all of the group's effects.
    - [group_scope]: at a final state of an emitting execution, a member
      is Active exactly when an Active fiber provides [gk] and its other
      declared keys are provided by Active fibers. A group that stops
      stops its members; when it is back, they are back, with no input
      naming them.
    The teardown order differs from spawned children: every member stops
    before the group undoes anything, instead of one by one in LIFO
    order. *)
Section GroupKey.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Input := (@Input C).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).

  Variable gk : K.
  Variable mem : C -> bool.
  Hypothesis Hmem : forall c, mem c = true -> In gk (cdeps c).

  Theorem member_within_group (γ : State) m fm :
    WF K_eq_dec Σ prog γ -> fibers γ m = Some fm -> mem (fcomp fm) = true ->
    is_installed Σ (life fm) = true ->
    exists b fo, binds Σ γ gk = Some b /\ In (gk, pid Σ b) (view_of Σ (life fm)) /\
      owner Σ b <> m /\ fibers γ (owner Σ b) = Some fo /\ is_installed Σ (life fo) = true /\
      In (UProv Σ gk (pid Σ b)) (acc_of Σ (life fo)).
  Proof.
    intros W Hm Mm Ii.
    pose proof (wf_view_keys K_eq_dec Σ prog γ W m fm Hm Ii) as Hk.
    assert (Hin : In gk (map fst (view_of Σ (life fm))))
      by (rewrite Hk; unfold fdeps; exact (Hmem _ Mm)).
    apply in_map_iff in Hin as ([k p] & Ek & Hkp); cbn in Ek; subst k.
    destruct (proj2 (installed_closed K_eq_dec Σ prog γ m fm W Hm Ii) gk p Hkp)
      as (b & fo & Hb & Hp & Ho & Hfo & Hio & Hu).
    subst p; exists b, fo; repeat split; assumption.
  Qed.

  Theorem group_scope E (emit : C -> E -> list Input -> list Input) rank
      (γ : State) rs h p n f :
    RankInc Σ prog rank -> TotalProv Σ prog ->
    ERun K_eq_dec Σ prog E emit (@init K Σ C) [] [] [] γ rs h p ->
    quiet K_eq_dec Σ prog γ -> NoFailed Σ γ -> fibers γ n = Some f -> mem (fcomp f) = true ->
    (is_active Σ (life f) = true <->
     (exists g fg, fibers γ g = Some fg /\ is_active Σ (life fg) = true /\ In gk (cprovs (fcomp fg))) /\
     (forall k, In k (cdeps (fcomp f)) -> k <> gk ->
        exists m fm, fibers γ m = Some fm /\ is_active Σ (life fm) = true /\ In k (cprovs (fcomp fm)))).
  Proof.
    intros O Tot R Q NF Hn Mf.
    destruct (drun_labels K_eq_dec Σ prog _ _ _ _ _ (erun_init K_eq_dec Σ prog E emit _ _ _ _ R)) as (ls & Hls).
    pose proof (cinv0_reachable K_eq_dec Σ prog ls γ Tot Hls) as CI.
    pose proof (summary_settled_r K_eq_dec Σ prog rank γ O (ex_intro _ ls Hls) Q) as St.
    rewrite (active_iff K_eq_dec Σ prog γ n f CI St NF Hn); split.
    - intros H; split; [exact (H gk (Hmem _ Mf))|]; intros k Hk _; exact (H k Hk).
    - intros [Hg Ho] k Hk; destruct (K_eq_dec k gk) as [->|Hne]; [exact Hg | exact (Ho k Hk Hne)].
  Qed.
End GroupKey.
