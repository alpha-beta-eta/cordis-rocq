(** * Reload keeps persistent data, R1 (docs/RELOAD.md, P4)

    A plugin's persistent data is part of its component name: the table
    is [prog : C0 * D -> Component], and [(c, d)] is component [c] having
    read data [d]. A restart keeps the name, so the new life reads the
    same data. Updating plugin [p]'s data to [d'] ([UUpd p d']) disposes
    its current root and inserts [(c, d')]; the user's inputs name plugins
    by the order they were inserted, and [compile] turns them into
    [Dynamic] inputs, keeping a table of each plugin's current root.
    Inputs that name no live plugin are dropped. The core is unchanged.

    [update_static]: whatever interleaving of inserts, disposals,
    restarts, resets, updates and lifecycle steps, a quiet end with no
    failure agrees up to renaming with a plain installation of the
    surviving plugins, each with its last data ([survivors]).
    [update_agree]: two histories with the same survivors agree;
    [update_revert]: updating a plugin and changing it back is as if it
    had not been updated. The proof is [Orchestrator.dynamic_agree_perm]
    once [scomps_compile] shows the compiled survivors are a permutation
    of [survivors] (an updated plugin's root moves to the end). *)

From Stdlib Require Import List PeanoNat Bool Lia Permutation.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Recovery
  Termination Progress Confluence SpawnConf Dynamic.
From Cordis Require Import Ext.Orchestrator.
Import ListNotations.

Section Table.
  Context {C0 D : Type}.
  Local Notation C := (C0 * D)%type.
  Local Notation Input := (@Input C).

  (** User inputs: plugins named by the order they were inserted. *)
  Inductive UInput : Type :=
  | UIns (c : C0) (d : D)
  | UDis (p : nat)
  | URestart (p : nat)
  | UReset (p : nat)
  | UUpd (p : nat) (d : D).

  (** A plugin's entry: its current root index, component and data, or
      [None] once disposed. *)
  Definition Entry : Type := option (nat * C0 * D).

  Fixpoint upd {A} (l : list A) (p : nat) (x : A) : list A :=
    match l, p with
    | [], _ => []
    | _ :: l', 0 => x :: l'
    | a :: l', Datatypes.S p' => a :: upd l' p' x
    end.

  Lemma upd_eq {A} (l : list A) p x : p < length l -> nth_error (upd l p x) p = Some x.
  Proof. revert p; induction l as [|a l IH]; intros [|p] H; cbn in *; try lia; [reflexivity|apply IH; lia]. Qed.

  Lemma upd_ne {A} (l : list A) p q x : p <> q -> nth_error (upd l p x) q = nth_error l q.
  Proof.
    revert p q; induction l as [|a l IH]; intros [|p] [|q] H; cbn; try reflexivity; [contradiction|].
    apply IH; congruence.
  Qed.

  (** The compiler's state: the table, the number of roots inserted so
      far, and the inputs emitted. *)
  Definition CSt : Type := (list Entry * nat * list Input)%type.

  Definition cstep (s : CSt) (x : UInput) : CSt :=
    let '(tab, m, out) := s in
    match x with
    | UIns c d => (tab ++ [Some (m, c, d)], Datatypes.S m, out ++ [IIns (c, d)])
    | UDis p =>
        match nth_error tab p with
        | Some (Some (j, _, _)) => (upd tab p None, m, out ++ [IDis j])
        | _ => s
        end
    | URestart p =>
        match nth_error tab p with Some (Some (j, _, _)) => (tab, m, out ++ [IRestart j]) | _ => s end
    | UReset p =>
        match nth_error tab p with Some (Some (j, _, _)) => (tab, m, out ++ [IReset j]) | _ => s end
    | UUpd p d' =>
        match nth_error tab p with
        | Some (Some (j, c, _)) => (upd tab p (Some (m, c, d')), Datatypes.S m, out ++ [IDis j; IIns (c, d')])
        | _ => s
        end
    end.

  Definition cfold (ins : list UInput) : CSt := fold_left cstep ins ([], 0, []).
  Definition compile (ins : list UInput) : list Input := snd (cfold ins).
  Definition utab (ins : list UInput) : list Entry := fst (fst (cfold ins)).

  Definition pick (tab : list Entry) : list (nat * C) :=
    flat_map (fun e => match e with Some (j, c, d) => [(j, (c, d))] | None => [] end) tab.

  (** The surviving plugins, each with its last data, in insertion order. *)
  Definition survivors (ins : list UInput) : list C := map snd (pick (utab ins)).

  (** ** The table invariant *)
  Definition TInv (s : CSt) : Prop :=
    let '(tab, m, out) := s in
    length (icomps out) = m /\
    (forall p j c d, nth_error tab p = Some (Some (j, c, d)) ->
       nth_error (icomps out) j = Some (c, d) /\ ~ In (IDis j) out) /\
    (forall p p' j c d c' d', nth_error tab p = Some (Some (j, c, d)) ->
       nth_error tab p' = Some (Some (j, c', d')) -> p = p') /\
    (forall j, j < m -> ~ In (IDis j) out -> exists p c d, nth_error tab p = Some (Some (j, c, d))) /\
    (forall j, In (IDis j) out -> j < m).

  Lemma tinv_init : TInv ([], 0, []).
  Proof.
    cbn; refine (conj eq_refl (conj _ (conj _ (conj _ _)))).
    - intros [|p]; discriminate.
    - intros [|p]; discriminate.
    - intros j H; lia.
    - intros j [].
  Qed.

  Lemma icomps_one (x : Input) : icomps [x] = match x with IIns c => [c] | _ => [] end.
  Proof. destruct x; reflexivity. Qed.

  Lemma nth_some_lt {A} (l : list A) j a : nth_error l j = Some a -> j < length l.
  Proof. intros E; apply nth_error_Some; congruence. Qed.

  Lemma tinv_step s x : TInv s -> TInv (cstep s x).
  Proof.
    destruct s as [[tab m] out]; intros (I1 & I2 & I3 & I4 & I5).
    destruct x as [c0 d0|p|p|p|p d0]; cbn [cstep].
    - (* insert *)
      refine (conj _ (conj _ (conj _ (conj _ _)))).
      + rewrite icomps_app, length_app, I1; cbn; lia.
      + intros p j c d E; rewrite icomps_app; destruct (Nat.lt_ge_cases p (length tab)) as [Hp|Hp].
        * rewrite nth_error_app1 in E by exact Hp; destruct (I2 p j c d E) as (A & B).
          rewrite nth_error_app1 by exact (nth_some_lt _ _ _ A); split; [exact A|].
          rewrite in_app_iff; intros [H|[H|[]]]; [exact (B H)|discriminate].
        * rewrite nth_error_app2 in E by exact Hp.
          destruct (p - length tab) as [|q]; cbn in E; [|destruct q; discriminate].
          injection E as <- <- <-; rewrite nth_error_app2 by lia; rewrite I1, Nat.sub_diag; split; [reflexivity|].
          rewrite in_app_iff; intros [H|[H|[]]]; [pose proof (I5 _ H); lia|discriminate].
      + intros p p' j c d c' d' E E'.
        destruct (Nat.lt_ge_cases p (length tab)) as [Hp|Hp], (Nat.lt_ge_cases p' (length tab)) as [Hp'|Hp'].
        * rewrite nth_error_app1 in E, E' by assumption; exact (I3 p p' j c d c' d' E E').
        * rewrite nth_error_app1 in E by exact Hp; rewrite nth_error_app2 in E' by exact Hp'.
          destruct (p' - length tab) as [|q]; cbn in E'; [|destruct q; discriminate]; injection E' as -> _ _.
          destruct (I2 p j c d E) as (A & _); pose proof (nth_some_lt _ _ _ A); lia.
        * rewrite nth_error_app1 in E' by exact Hp'; rewrite nth_error_app2 in E by exact Hp.
          destruct (p - length tab) as [|q]; cbn in E; [|destruct q; discriminate]; injection E as -> _ _.
          destruct (I2 p' j c' d' E') as (A & _); pose proof (nth_some_lt _ _ _ A); lia.
        * rewrite nth_error_app2 in E, E' by assumption.
          destruct (p - length tab) as [|q] eqn:Eq; cbn in E; [|destruct q; discriminate].
          destruct (p' - length tab) as [|q] eqn:Eq'; cbn in E'; [|destruct q; discriminate]; lia.
      + intros j Hj Hn; rewrite in_app_iff in Hn.
        destruct (Nat.eq_dec j m) as [->|Hne].
        * exists (length tab), c0, d0; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity.
        * destruct (I4 j ltac:(lia) ltac:(intros H; apply Hn; left; exact H)) as (p & c & d & E).
          exists p, c, d; rewrite nth_error_app1 by exact (nth_some_lt _ _ _ E); exact E.
      + intros j H; rewrite in_app_iff in H; destruct H as [H|[H|[]]]; [pose proof (I5 _ H); lia|discriminate].
    - (* dispose *)
      destruct (nth_error tab p) as [[[[j c] d]|]|] eqn:Ep; [|exact (conj I1 (conj I2 (conj I3 (conj I4 I5))))..].
      assert (Hp : p < length tab) by exact (nth_some_lt _ _ _ Ep).
      refine (conj _ (conj _ (conj _ (conj _ _)))).
      + rewrite icomps_app; cbn; rewrite app_nil_r; exact I1.
      + intros q j' c' d' E; destruct (Nat.eq_dec p q) as [<-|Hne]; [rewrite upd_eq in E by exact Hp; discriminate|].
        rewrite upd_ne in E by exact Hne; destruct (I2 q j' c' d' E) as (A & B).
        rewrite icomps_app; cbn; rewrite app_nil_r; split; [exact A|].
        rewrite in_app_iff; intros [H|[H|[]]]; [exact (B H)|injection H as <-; exact (Hne (I3 p q j c d c' d' Ep E))].
      + intros q q' j' c' d' c'' d'' E E'.
        destruct (Nat.eq_dec p q) as [<-|Hne]; [rewrite upd_eq in E by exact Hp; discriminate|].
        destruct (Nat.eq_dec p q') as [<-|Hne']; [rewrite upd_eq in E' by exact Hp; discriminate|].
        rewrite upd_ne in E, E' by assumption; exact (I3 q q' j' c' d' c'' d'' E E').
      + intros j' Hj Hn; rewrite in_app_iff in Hn.
        destruct (I4 j' Hj ltac:(intros H; apply Hn; left; exact H)) as (q & c' & d' & E).
        destruct (Nat.eq_dec p q) as [<-|Hne].
        * rewrite Ep in E; injection E as -> _ _; exfalso; apply Hn; right; left; reflexivity.
        * exists q, c', d'; rewrite upd_ne by exact Hne; exact E.
      + intros j' H; rewrite in_app_iff in H; destruct H as [H|[H|[]]]; [exact (I5 _ H)|].
        injection H as <-; destruct (I2 p j c d Ep) as (A & _); rewrite <- I1; exact (nth_some_lt _ _ _ A).
    - (* restart *)
      destruct (nth_error tab p) as [[[[j c] d]|]|] eqn:Ep; [|exact (conj I1 (conj I2 (conj I3 (conj I4 I5))))..].
      refine (conj _ (conj _ (conj I3 (conj _ _)))).
      + rewrite icomps_app; cbn; rewrite app_nil_r; exact I1.
      + intros q j' c' d' E; destruct (I2 q j' c' d' E) as (A & B); rewrite icomps_app; cbn; rewrite app_nil_r.
        split; [exact A|]; rewrite in_app_iff; intros [H|[H|[]]]; [exact (B H)|discriminate].
      + intros j' Hj Hn; apply I4; [exact Hj|]; intros H; apply Hn, in_app_iff; left; exact H.
      + intros j' H; rewrite in_app_iff in H; destruct H as [H|[H|[]]]; [exact (I5 _ H)|discriminate].
    - (* reset *)
      destruct (nth_error tab p) as [[[[j c] d]|]|] eqn:Ep; [|exact (conj I1 (conj I2 (conj I3 (conj I4 I5))))..].
      refine (conj _ (conj _ (conj I3 (conj _ _)))).
      + rewrite icomps_app; cbn; rewrite app_nil_r; exact I1.
      + intros q j' c' d' E; destruct (I2 q j' c' d' E) as (A & B); rewrite icomps_app; cbn; rewrite app_nil_r.
        split; [exact A|]; rewrite in_app_iff; intros [H|[H|[]]]; [exact (B H)|discriminate].
      + intros j' Hj Hn; apply I4; [exact Hj|]; intros H; apply Hn, in_app_iff; left; exact H.
      + intros j' H; rewrite in_app_iff in H; destruct H as [H|[H|[]]]; [exact (I5 _ H)|discriminate].
    - (* update *)
      destruct (nth_error tab p) as [[[[j c] d]|]|] eqn:Ep; [|exact (conj I1 (conj I2 (conj I3 (conj I4 I5))))..].
      assert (Hp : p < length tab) by exact (nth_some_lt _ _ _ Ep).
      assert (Hjm : j < m) by (destruct (I2 p j c d Ep) as (A & _); rewrite <- I1; exact (nth_some_lt _ _ _ A)).
      assert (Ic : icomps (out ++ [IDis j; IIns (c, d0)]) = icomps out ++ [(c, d0)])
        by (rewrite icomps_app; reflexivity).
      assert (Hin : forall y, In y (out ++ [IDis j; IIns (c, d0)]) <-> In y out \/ y = IDis j \/ y = IIns (c, d0)).
      { intros y; rewrite in_app_iff; cbn; split; [intros [H|[H|[H|[]]]]; auto|intros [H|[H|H]]; auto]. }
      refine (conj _ (conj _ (conj _ (conj _ _)))).
      + rewrite Ic, length_app, I1; cbn; lia.
      + intros q j' c' d' E; rewrite Ic; destruct (Nat.eq_dec p q) as [<-|Hne].
        * rewrite upd_eq in E by exact Hp; injection E as <- <- <-.
          rewrite nth_error_app2, I1, Nat.sub_diag by lia; split; [reflexivity|].
          rewrite Hin; intros [H|[H|H]]; [pose proof (I5 _ H); lia|injection H; lia|discriminate].
        * rewrite upd_ne in E by exact Hne; destruct (I2 q j' c' d' E) as (A & B).
          rewrite nth_error_app1 by exact (nth_some_lt _ _ _ A); split; [exact A|].
          rewrite Hin; intros [H|[H|H]]; [exact (B H)|injection H as ->; exact (Hne (I3 p q j c d c' d' Ep E))|discriminate].
      + intros q q' j' c' d' c'' d'' E E'.
        assert (Old : forall r j1 c1 d1, r <> p -> nth_error (upd tab p (Some (m, c, d0))) r = Some (Some (j1, c1, d1)) -> j1 < m).
        { intros r j1 c1 d1 Hr E1; rewrite upd_ne in E1 by congruence.
          destruct (I2 r j1 c1 d1 E1) as (A & _); rewrite <- I1; exact (nth_some_lt _ _ _ A). }
        destruct (Nat.eq_dec q p) as [->|Hq], (Nat.eq_dec q' p) as [->|Hq']; [reflexivity| | |].
        * rewrite upd_eq in E by exact Hp; injection E as <- _ _; pose proof (Old q' m c'' d'' Hq' E'); lia.
        * rewrite upd_eq in E' by exact Hp; injection E' as <- _ _; pose proof (Old q m c' d' Hq E); lia.
        * rewrite upd_ne in E, E' by congruence; exact (I3 q q' j' c' d' c'' d'' E E').
      + intros j' Hj Hn; rewrite Hin in Hn.
        destruct (Nat.eq_dec j' m) as [->|Hne].
        * exists p, c, d0; apply upd_eq, Hp.
        * destruct (I4 j' ltac:(lia) ltac:(intros H; apply Hn; left; exact H)) as (q & c' & d' & E).
          destruct (Nat.eq_dec p q) as [<-|Hpq].
          -- rewrite Ep in E; injection E as -> _ _; exfalso; apply Hn; right; left; reflexivity.
          -- exists q, c', d'; rewrite upd_ne by exact Hpq; exact E.
      + intros j' H; rewrite Hin in H; destruct H as [H|[H|H]]; [pose proof (I5 _ H); lia|injection H as <-; lia|discriminate].
  Qed.

  Lemma tinv_fold ins s : TInv s -> TInv (fold_left cstep ins s).
  Proof. revert s; induction ins as [|x ins IH]; intros s I; cbn; [exact I|apply IH, tinv_step, I]. Qed.
  (** ** Compiled survivors and the table *)
  Lemma keepi_combine {A} (f : nat -> bool) (l : list A) k :
    keepi f l k = map snd (filter (fun q => f (fst q)) (combine (seq k (length l)) l)).
  Proof.
    revert k; induction l as [|a l IH]; intros k; cbn; [reflexivity|].
    destruct (f k); cbn; rewrite IH; reflexivity.
  Qed.

  Lemma in_combine_seq {A} (l : list A) k j x :
    In (j, x) (combine (seq k (length l)) l) <-> k <= j /\ nth_error l (j - k) = Some x.
  Proof.
    revert k; induction l as [|a l IH]; intros k; cbn.
    - split; [intros []|]; intros (_ & E); destruct (j - k); discriminate.
    - rewrite IH; split.
      + intros [E|(H & E)]; [injection E as -> ->; rewrite Nat.sub_diag; auto|].
        split; [lia|]; replace (j - k) with (Datatypes.S (j - Datatypes.S k)) by lia; exact E.
      + intros (H & E); destruct (Nat.eq_dec j k) as [->|Hne].
        * rewrite Nat.sub_diag in E; injection E as ->; left; reflexivity.
        * right; split; [lia|]; replace (j - k) with (Datatypes.S (j - Datatypes.S k)) in E by lia; exact E.
  Qed.

  Lemma nodup_combine_seq {A} (l : list A) k : NoDup (combine (seq k (length l)) l).
  Proof.
    revert k; induction l as [|a l IH]; intros k; cbn; constructor; [|apply IH].
    intros H; apply in_combine_seq in H as (H & _); lia.
  Qed.

  Lemma pick_in (tab : list Entry) j x :
    In (j, x) (pick tab) <-> exists p c d, nth_error tab p = Some (Some (j, c, d)) /\ x = (c, d).
  Proof.
    induction tab as [|e tab IH]; cbn.
    - split; [intros []|intros (p & c & d & E & _); destruct p; discriminate].
    - rewrite in_app_iff, IH; split.
      + intros [H|(p & c & d & E & ->)].
        * destruct e as [[[j' c] d]|]; cbn in H; [|destruct H].
          destruct H as [H|[]]; injection H as -> <-; exists 0, c, d; auto.
        * exists (Datatypes.S p), c, d; auto.
      + intros ([|p] & c & d & E & ->); cbn in E.
        * injection E as ->; left; left; reflexivity.
        * right; exists p, c, d; auto.
  Qed.

  Lemma pick_nodup (tab : list Entry) :
    (forall p p' j c d c' d', nth_error tab p = Some (Some (j, c, d)) ->
       nth_error tab p' = Some (Some (j, c', d')) -> p = p') ->
    NoDup (map fst (pick tab)).
  Proof.
    induction tab as [|e tab IH]; intros U; cbn; [constructor|].
    rewrite map_app; apply NoDup_app.
    - destruct e as [[[j c] d]|]; cbn; repeat constructor; intros [].
    - apply IH; intros p p' j c d c' d' E E'; exact (Nat.succ_inj _ _ (U (Datatypes.S p) (Datatypes.S p') j c d c' d' E E')).
    - intros j H1 H2; destruct e as [[[j0 c] d]|]; cbn in H1; [|destruct H1].
      destruct H1 as [<-|[]].
      apply in_map_iff in H2 as ((j' & x) & Ej & Hin); cbn in Ej; subst j'.
      apply pick_in in Hin as (p & c' & d' & E & _).
      discriminate (U 0 (Datatypes.S p) j0 c d c' d' eq_refl E).
  Qed.

  Lemma scomps_tab (tab : list Entry) m out :
    TInv (tab, m, out) -> Permutation (scomps out) (map snd (pick tab)).
  Proof.
    intros (I1 & I2 & I3 & I4 & I5).
    unfold scomps; rewrite keepi_combine.
    apply Permutation_map, NoDup_Permutation.
    - apply NoDup_filter, nodup_combine_seq.
    - exact (NoDup_map_inv _ _ (pick_nodup tab I3)).
    - intros (j, x); rewrite filter_In, in_combine_seq, pick_in; cbn [fst]; split.
      + intros ((_ & E) & L); rewrite Nat.sub_0_r in E.
        apply live_ix_spec in L.
        destruct (I4 j ltac:(rewrite <- I1; exact (nth_some_lt _ _ _ E)) L) as (p & c & d & Ep).
        exists p, c, d; split; [exact Ep|]; destruct (I2 p j c d Ep) as (A & _); congruence.
      + intros (p & c & d & Ep & ->); destruct (I2 p j c d Ep) as (A & B).
        split; [split; [lia|rewrite Nat.sub_0_r; exact A]|apply live_ix_spec; exact B].
  Qed.

  (** The compiled inputs leave the survivors, up to order. *)
  Theorem scomps_compile ins : Permutation (scomps (compile ins)) (survivors ins).
  Proof.
    unfold compile, survivors, utab.
    pose proof (tinv_fold ins _ tinv_init) as I; fold (cfold ins) in I.
    destruct (cfold ins) as [[tab m] out]; exact (scomps_tab tab m out I).
  Qed.
  (** ** Updating and changing back *)
  Lemma upd_upd {A} (l : list A) p x y : upd (upd l p x) p y = upd l p y.
  Proof. revert p; induction l as [|a l IH]; intros [|p]; cbn; [reflexivity..|f_equal; apply IH]. Qed.

  Lemma pick_upd_same (tab : list Entry) p j j' c d :
    nth_error tab p = Some (Some (j, c, d)) ->
    map snd (pick (upd tab p (Some (j', c, d)))) = map snd (pick tab).
  Proof.
    revert p; induction tab as [|e tab IH]; intros [|p] E; cbn in E |- *; try discriminate.
    - injection E as ->; reflexivity.
    - rewrite !map_app; f_equal; exact (IH p E).
  Qed.

  Lemma survivors_revert ins p j c d d' :
    nth_error (utab ins) p = Some (Some (j, c, d)) ->
    survivors (ins ++ [UUpd p d'; UUpd p d]) = survivors ins.
  Proof.
    unfold survivors, utab, cfold; rewrite fold_left_app.
    destruct (fold_left cstep ins ([], 0, [])) as [[tab m] out]; cbn [fst]; intros E.
    assert (H1 : cstep (tab, m, out) (UUpd p d') =
                 (upd tab p (Some (m, c, d')), Datatypes.S m, out ++ [IDis j; IIns (c, d')]))
      by (cbn [cstep]; rewrite E; reflexivity).
    assert (H2 : cstep (upd tab p (Some (m, c, d')), Datatypes.S m, out ++ [IDis j; IIns (c, d')]) (UUpd p d) =
                 (upd (upd tab p (Some (m, c, d'))) p (Some (Datatypes.S m, c, d)), Datatypes.S (Datatypes.S m),
                  (out ++ [IDis j; IIns (c, d')]) ++ [IDis m; IIns (c, d)]))
      by (cbn [cstep]; rewrite upd_eq by exact (nth_some_lt _ _ _ E); reflexivity).
    cbn [fold_left]; rewrite H1, H2; cbn [fst].
    rewrite upd_upd; exact (pick_upd_same tab p j (Datatypes.S m) c d E).
  Qed.
End Table.

Section Reload.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C0 D : Type} (prog : C0 * D -> @Component K Σ (C0 * D)).
  Local Notation C := (C0 * D)%type.
  Local Notation State := (@State K Σ C).
  Local Notation S := (St Σ).

  Variable Kb : nat.
  Hypothesis HK : forall c, Bounded Σ Kb (body Σ (prog c)).
  Variable rank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Hypothesis Hbnd : forall c, rank c <= Rb.
  Hypothesis Total : forall c k, In k (provs Σ (prog c)) -> AllDoneProv Σ k (body Σ (prog c)).
  Hypothesis Hwb : forall a t, WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : S),
    match run a t s, run a t' s with
    | None, None => True
    | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ s1 s2 /\ o1 = o2
    | _, _ => False
    end.
  Hypothesis HRI : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : S -> S), (@CoPair K Σ C prog) k a b -> ta <> tb ->
    yields (Σ := Σ) a ta g ->
    forall x, After ((@CoPair K Σ C prog) k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Hypothesis HCom : forall (k : K) (a b : Op Σ) (ta tb : nat), (@CoPair K Σ C prog) k a b -> ta <> tb ->
    Commute (Σ := Σ) a ta b tb.

  Local Notation DRun := (DRun K_eq_dec Σ prog (@init K Σ C) []).
  Local Notation quiet := (quiet K_eq_dec Σ prog).

  Local Notation agree_perm :=
    (dynamic_agree_perm K_eq_dec Σ prog Kb HK rank Rb Hrank Hbnd Total Hwb HUI HTI HRI HCom).

  (** Two histories leaving the same surviving plugins with the same last
      data, in any order, agree up to renaming. *)
  Theorem update_agree ins1 ins2 (γ1 γ2 : State) rs1 rs2 :
    Permutation (survivors ins1) (survivors ins2) ->
    DRun (compile ins1) γ1 rs1 -> DRun (compile ins2) γ2 rs2 ->
    quiet γ1 -> quiet γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    exists π : nat -> nat, (forall x y, π x = π y -> x = y) /\
      AgreeL Σ (slab rs1 (compile ins1)) (fun n => π (slab rs2 (compile ins2) n)) γ1 γ2.
  Proof.
    intros Pm R1 R2; apply (agree_perm _ _ γ1 γ2 rs1 rs2 R1 R2).
    unfold SameOutcome.
    exact (perm_trans (scomps_compile ins1) (perm_trans Pm (Permutation_sym (scomps_compile ins2)))).
  Qed.

  (** R1. Whatever interleaving of inserts, disposals, restarts, resets,
      updates and lifecycle steps, a quiet end with no failure agrees up
      to renaming with a plain installation of the surviving plugins, each
      with its last data. *)
  Theorem update_static ins (γ γs : State) rs rss :
    DRun (compile ins) γ rs -> DRun (map IIns (survivors ins)) γs rss ->
    quiet γ -> quiet γs -> NoFailed Σ γ -> NoFailed Σ γs ->
    exists π : nat -> nat, (forall x y, π x = π y -> x = y) /\
      AgreeL Σ (slab rs (compile ins)) (fun n => π (slab rss (map IIns (survivors ins)) n)) γ γs.
  Proof.
    intros R Rs; apply (agree_perm _ _ γ γs rs rss R Rs).
    unfold SameOutcome; rewrite scomps_static; exact (scomps_compile ins).
  Qed.

  (** Updating a plugin and changing it back is as if it had not been
      updated. *)
  Corollary update_revert ins p j c d d' (γ1 γ2 : State) rs1 rs2 :
    nth_error (utab ins) p = Some (Some (j, c, d)) ->
    DRun (compile (ins ++ [UUpd p d'; UUpd p d])) γ1 rs1 -> DRun (compile ins) γ2 rs2 ->
    quiet γ1 -> quiet γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    exists π : nat -> nat, (forall x y, π x = π y -> x = y) /\
      AgreeL Σ (slab rs1 (compile (ins ++ [UUpd p d'; UUpd p d]))) (fun n => π (slab rs2 (compile ins) n)) γ1 γ2.
  Proof.
    intros E; apply update_agree; rewrite (survivors_revert ins p j c d d' E); apply Permutation_refl.
  Qed.
End Reload.
