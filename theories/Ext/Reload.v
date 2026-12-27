(** * Reload keeps persistent data, R1, R2 and R4 (docs/properties/PROPERTIES.md, P4)

    A plugin's persistent data is part of its component name: the table
    is [prog : C0 * D -> Component], and [(c, d)] is component [c] having
    read data [d]. A restart keeps the name, so the new life reads the
    same data. Updating plugin [p]'s data to [d'] ([UUpd p d']) disposes
    its current root and inserts [(c, d')]; the user's inputs name plugins
    by the order they were inserted, and [compile] turns them into
    [Dynamic] inputs, keeping a table of each plugin's current root.
    Inputs that name no live plugin are dropped, and so are inserts,
    updates and upgrades whose data fails the version's check [ok] (Cordis
    rejects an update its schema refuses and leaves the fiber as it was:
    upstream 8dece7f packages/core/src/fiber.ts:867-882 drops it from the
    queue, dsh 9e7a095 vendor/cordis/src/fiber.ts:808-811 throws before
    storing it. A fiber created with such a config is not dropped but fails
    at once with no effects: upstream fiber.ts:855-865 and :729-732, dsh
    fiber.ts:276 and :712-722. The model drops such an insert.)
    The core is unchanged.

    [update_static]: whatever interleaving of inserts, disposals,
    restarts, resets, updates and lifecycle steps, a quiet end with no
    failure agrees up to renaming with a plain installation of the
    surviving plugins, each with its last data ([survivors]).
    [update_agree]: two histories with the same survivors agree;
    [update_revert]: updating a plugin and changing it back is as if it
    had not been updated. The proof is [Orchestrator.dynamic_agree_perm]
    once [scomps_compile] shows the compiled survivors are a permutation
    of [survivors] (an updated plugin's root moves to the end).

    R2. [UUpg p c' τ] replaces plugin [p]'s component [(c, d)] with
    [(c', τ d)]. [upgrade_static]: as above, and every survivor's data
    passes its version's check ([survivors_ok]), so the end is a cold
    start the new versions accept. [Valid c c' τ] (validity in the sense
    of Gupta, Jalote and Barua, on data) is τ carrying what [c] accepts to
    what [c'] accepts; with it an upgrade always takes effect
    ([upgrade_valid]). Without it an upgrade whose transformed data is
    refused is rejected, and the end is as if it had not been attempted
    ([upgrade_rollback]).

    R4. [reload_wf], [reload_recovery]: these runs are orchestrations,
    so well-formedness and recovery exactness hold for them as they are;
    restarts and resets leave the data as it was ([restart_keeps]). *)

From Stdlib Require Import List PeanoNat Bool Lia Permutation.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Recovery
  Termination Progress Confluence SpawnConf Dynamic Summary.
From Cordis Require Import Ext.Orchestrator.
Import ListNotations.

Section Table.
  Context {C0 D : Type}.
  Local Notation C := (C0 * D)%type.
  Local Notation Input := (@Input C).

  (** The check a version applies to its data before it runs (Cordis
      validates a config against the component's schema and rejects an
      update that fails, leaving the fiber unchanged: upstream 8dece7f
      packages/core/src/fiber.ts:867-882; dsh 9e7a095
      vendor/cordis/src/fiber.ts:808-811). *)
  Context (ok : C0 -> D -> bool).

  (** User inputs: plugins named by the order they were inserted. *)
  Inductive UInput : Type :=
  | UIns (c : C0) (d : D)
  | UDis (p : nat)
  | URestart (p : nat)
  | UReset (p : nat)
  | UUpd (p : nat) (d : D)
  | UUpg (p : nat) (c : C0) (τ : D -> D).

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
    | UIns c d => if ok c d then (tab ++ [Some (m, c, d)], Datatypes.S m, out ++ [IIns (c, d)]) else s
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
        | Some (Some (j, c, _)) =>
            if ok c d' then (upd tab p (Some (m, c, d')), Datatypes.S m, out ++ [IDis j; IIns (c, d')]) else s
        | _ => s
        end
    | UUpg p c' τ =>
        match nth_error tab p with
        | Some (Some (j, _, d)) =>
            if ok c' (τ d) then (upd tab p (Some (m, c', τ d)), Datatypes.S m, out ++ [IDis j; IIns (c', τ d)]) else s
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

  Lemma nth_some_lt {A} (l : list A) j a : nth_error l j = Some a -> j < length l.
  Proof. intros E; apply nth_error_Some; congruence. Qed.

  Lemma tinv_replace tab m out p j c d c1 d1 :
    TInv (tab, m, out) -> nth_error tab p = Some (Some (j, c, d)) ->
    TInv (upd tab p (Some (m, c1, d1)), Datatypes.S m, out ++ [IDis j; IIns (c1, d1)]).
  Proof.
    intros (I1 & I2 & I3 & I4 & I5) Ep.
    assert (Hp : p < length tab) by exact (nth_some_lt _ _ _ Ep).
    assert (Hjm : j < m) by (destruct (I2 p j c d Ep) as (A & _); rewrite <- I1; exact (nth_some_lt _ _ _ A)).
    assert (Ic : icomps (out ++ [IDis j; IIns (c1, d1)]) = icomps out ++ [(c1, d1)])
      by (rewrite icomps_app; reflexivity).
    assert (Hin : forall y, In y (out ++ [IDis j; IIns (c1, d1)]) <-> In y out \/ y = IDis j \/ y = IIns (c1, d1)).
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
      assert (Old : forall r jx cx dx, r <> p -> nth_error (upd tab p (Some (m, c1, d1))) r = Some (Some (jx, cx, dx)) -> jx < m).
      { intros r jx cx dx Hr E1; rewrite upd_ne in E1 by congruence.
        destruct (I2 r jx cx dx E1) as (A & _); rewrite <- I1; exact (nth_some_lt _ _ _ A). }
      destruct (Nat.eq_dec q p) as [->|Hq], (Nat.eq_dec q' p) as [->|Hq']; [reflexivity| | |].
      * rewrite upd_eq in E by exact Hp; injection E as <- _ _; pose proof (Old q' m c'' d'' Hq' E'); lia.
      * rewrite upd_eq in E' by exact Hp; injection E' as <- _ _; pose proof (Old q m c' d' Hq E); lia.
      * rewrite upd_ne in E, E' by congruence; exact (I3 q q' j' c' d' c'' d'' E E').
    + intros j' Hj Hn; rewrite Hin in Hn.
      destruct (Nat.eq_dec j' m) as [->|Hne].
      * exists p, c1, d1; apply upd_eq, Hp.
      * destruct (I4 j' ltac:(lia) ltac:(intros H; apply Hn; left; exact H)) as (q & c' & d' & E).
        destruct (Nat.eq_dec p q) as [<-|Hpq].
        -- rewrite Ep in E; injection E as -> _ _; exfalso; apply Hn; right; left; reflexivity.
        -- exists q, c', d'; rewrite upd_ne by exact Hpq; exact E.
    + intros j' H; rewrite Hin in H; destruct H as [H|[H|H]]; [pose proof (I5 _ H); lia|injection H as <-; lia|discriminate].
  Qed.

  Lemma tinv_step s x : TInv s -> TInv (cstep s x).
  Proof.
    destruct s as [[tab m] out]; intros (I1 & I2 & I3 & I4 & I5).
    destruct x as [c0 d0|p|p|p|p d0|p c1 τ]; cbn [cstep].
    - (* insert *)
      destruct (ok c0 d0); [|exact (conj I1 (conj I2 (conj I3 (conj I4 I5))))].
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
      destruct (ok c d0); [|exact (conj I1 (conj I2 (conj I3 (conj I4 I5))))].
      exact (tinv_replace tab m out p j c d c d0 (conj I1 (conj I2 (conj I3 (conj I4 I5)))) Ep).
    - (* upgrade *)
      destruct (nth_error tab p) as [[[[j c] d]|]|] eqn:Ep; [|exact (conj I1 (conj I2 (conj I3 (conj I4 I5))))..].
      destruct (ok c1 (τ d)); [|exact (conj I1 (conj I2 (conj I3 (conj I4 I5))))].
      exact (tinv_replace tab m out p j c d c1 (τ d) (conj I1 (conj I2 (conj I3 (conj I4 I5)))) Ep).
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

  (** What the table says of each plugin, forgetting root indices. *)
  Definition vw (tab : list Entry) : list (option C) :=
    map (option_map (fun e => (snd (fst e), snd e))) tab.

  Lemma survivors_vw ins :
    survivors ins = flat_map (fun o => match o with Some x => [x] | None => [] end) (vw (utab ins)).
  Proof.
    unfold survivors; generalize (utab ins) as tab; intros tab; unfold pick, vw.
    induction tab as [|[[[j c] d]|] tab IH]; cbn; [reflexivity|f_equal; exact IH|exact IH].
  Qed.

  Lemma vw_upd (tab : list Entry) p x :
    vw (upd tab p x) = upd (vw tab) p (option_map (fun e => (snd (fst e), snd e)) x).
  Proof. revert p; induction tab as [|e tab IH]; intros [|p]; cbn; [reflexivity..|f_equal; apply IH]. Qed.

  Lemma upd_same {A} (l : list A) p x : nth_error l p = Some x -> upd l p x = l.
  Proof. revert p; induction l as [|a l IH]; intros [|p] E; cbn in *; try discriminate; [congruence|f_equal; apply IH, E]. Qed.

  Lemma nth_vw (tab : list Entry) p : nth_error (vw tab) p = option_map (option_map (fun e => (snd (fst e), snd e))) (nth_error tab p).
  Proof. unfold vw; apply nth_error_map. Qed.

  Lemma utab_app ins xs : utab (ins ++ xs) = fst (fst (fold_left cstep xs (cfold ins))).
  Proof. unfold utab, cfold; rewrite fold_left_app; reflexivity. Qed.

  (** Every entry passed the check. *)
  Definition OkTab (tab : list Entry) : Prop :=
    forall p j c d, nth_error tab p = Some (Some (j, c, d)) -> ok c d = true.

  Lemma oktab_step s x : OkTab (fst (fst s)) -> OkTab (fst (fst (cstep s x))).
  Proof.
    destruct s as [[tab m] out]; cbn [fst]; intros H.
    destruct x as [c0 d0|p|p|p|p d0|p c1 τ]; cbn [cstep].
    - destruct (ok c0 d0) eqn:Eo; cbn [fst]; [|exact H].
      intros q j c d E; destruct (Nat.lt_ge_cases q (length tab)) as [Hq|Hq].
      + rewrite nth_error_app1 in E by exact Hq; exact (H q j c d E).
      + rewrite nth_error_app2 in E by exact Hq; destruct (q - length tab) as [|r]; cbn in E; [|destruct r; discriminate].
        injection E as _ <- <-; exact Eo.
    - destruct (nth_error tab p) as [[[[j c] d]|]|] eqn:Ep; cbn [fst]; [|exact H..].
      intros q j' c' d' E; destruct (Nat.eq_dec p q) as [<-|Hne].
      + rewrite upd_eq in E by exact (nth_some_lt _ _ _ Ep); discriminate.
      + rewrite upd_ne in E by exact Hne; exact (H q j' c' d' E).
    - destruct (nth_error tab p) as [[[[j c] d]|]|]; exact H.
    - destruct (nth_error tab p) as [[[[j c] d]|]|]; exact H.
    - destruct (nth_error tab p) as [[[[j c] d]|]|] eqn:Ep; cbn [fst]; [|exact H..].
      destruct (ok c d0) eqn:Eo; cbn [fst]; [|exact H].
      intros q j' c' d' E; destruct (Nat.eq_dec p q) as [<-|Hne].
      + rewrite upd_eq in E by exact (nth_some_lt _ _ _ Ep); injection E as _ <- <-; exact Eo.
      + rewrite upd_ne in E by exact Hne; exact (H q j' c' d' E).
    - destruct (nth_error tab p) as [[[[j c] d]|]|] eqn:Ep; cbn [fst]; [|exact H..].
      destruct (ok c1 (τ d)) eqn:Eo; cbn [fst]; [|exact H].
      intros q j' c' d' E; destruct (Nat.eq_dec p q) as [<-|Hne].
      + rewrite upd_eq in E by exact (nth_some_lt _ _ _ Ep); injection E as _ <- <-; exact Eo.
      + rewrite upd_ne in E by exact Hne; exact (H q j' c' d' E).
  Qed.

  Lemma utab_ok ins : OkTab (utab ins).
  Proof.
    unfold utab, cfold.
    assert (G : forall s, OkTab (fst (fst s)) -> OkTab (fst (fst (fold_left cstep ins s)))).
    { induction ins as [|x ins IH]; intros s H; cbn; [exact H|apply IH, oktab_step, H]. }
    apply G; intros [|p]; discriminate.
  Qed.

  (** R2. Every surviving plugin's data passes its version's check. *)
  Theorem survivors_ok ins : Forall (fun x => ok (fst x) (snd x) = true) (survivors ins).
  Proof.
    apply Forall_forall; intros x Hx; unfold survivors in Hx.
    apply in_map_iff in Hx as ((j, (c, d)) & <- & Hin); apply pick_in in Hin as (p & c' & d' & E & Eq).
    injection Eq as -> ->; exact (utab_ok ins p j c' d' E).
  Qed.

  (** One update or upgrade, on the table's view. *)
  Lemma vw_step_replace (tab : list Entry) m out p j c d x c1 d1 :
    nth_error tab p = Some (Some (j, c, d)) ->
    (x = UUpd p d1 /\ c1 = c \/ exists τ, x = UUpg p c1 τ /\ d1 = τ d) ->
    vw (fst (fst (cstep (tab, m, out) x))) = if ok c1 d1 then upd (vw tab) p (Some (c1, d1)) else vw tab.
  Proof.
    intros Ep [(-> & ->)|(τ & -> & ->)]; cbn [cstep]; rewrite Ep;
      destruct (ok _ _); cbn [fst]; try rewrite vw_upd; reflexivity.
  Qed.

  Lemma survivors_of_vw ins ins' : vw (utab ins) = vw (utab ins') -> survivors ins = survivors ins'.
  Proof. intros E; rewrite !survivors_vw, E; reflexivity. Qed.

  (** Updating a plugin and changing it back. *)
  Lemma survivors_revert ins p j c d d' :
    nth_error (utab ins) p = Some (Some (j, c, d)) ->
    survivors (ins ++ [UUpd p d'; UUpd p d]) = survivors ins.
  Proof.
    intros E; apply survivors_of_vw; rewrite utab_app; unfold utab in E |- *.
    pose proof (utab_ok ins p j c d E) as Ok; unfold utab in Ok.
    destruct (cfold ins) as [[tab m] out]; cbn [fst] in E, Ok |- *.
    assert (Hv : nth_error (vw tab) p = Some (Some (c, d))) by (rewrite nth_vw, E; reflexivity).
    cbn [fold_left].
    destruct (ok c d') eqn:Eo.
    - assert (E1 : cstep (tab, m, out) (UUpd p d') = (upd tab p (Some (m, c, d')), Datatypes.S m, out ++ [IDis j; IIns (c, d')]))
        by (cbn [cstep]; rewrite E, Eo; reflexivity).
      rewrite E1.
      assert (Ep1 : nth_error (upd tab p (Some (m, c, d'))) p = Some (Some (m, c, d'))) by exact (upd_eq _ _ _ (nth_some_lt _ _ _ E)).
      rewrite (vw_step_replace _ _ _ p m c d' (UUpd p d) c d Ep1 (or_introl (conj eq_refl eq_refl))), Ok.
      rewrite vw_upd, upd_upd; cbn; exact (upd_same _ _ _ Hv).
    - assert (E1 : cstep (tab, m, out) (UUpd p d') = (tab, m, out)) by (cbn [cstep]; rewrite E, Eo; reflexivity).
      rewrite E1, (vw_step_replace _ _ _ p j c d (UUpd p d) c d E (or_introl (conj eq_refl eq_refl))), Ok.
      exact (upd_same _ _ _ Hv).
  Qed.

  (** An upgrade whose new data passes the check takes effect ... *)
  Lemma upgrade_takes ins p j c d c' τ :
    nth_error (utab ins) p = Some (Some (j, c, d)) -> ok c' (τ d) = true ->
    vw (utab (ins ++ [UUpg p c' τ])) = upd (vw (utab ins)) p (Some (c', τ d)).
  Proof.
    intros E Ok; rewrite utab_app; unfold utab in E |- *.
    destruct (cfold ins) as [[tab m] out]; cbn [fst fold_left] in E |- *.
    rewrite (vw_step_replace _ _ _ p j c d (UUpg p c' τ) c' (τ d) E (or_intror (ex_intro _ τ (conj eq_refl eq_refl)))), Ok.
    reflexivity.
  Qed.

  (** ... one whose new data fails is rejected, the old version stays. *)
  Lemma upgrade_rejected ins p j c d c' τ :
    nth_error (utab ins) p = Some (Some (j, c, d)) -> ok c' (τ d) = false ->
    survivors (ins ++ [UUpg p c' τ]) = survivors ins.
  Proof.
    intros E Ko; apply survivors_of_vw; rewrite utab_app; unfold utab in E |- *.
    destruct (cfold ins) as [[tab m] out]; cbn [fst fold_left] in E |- *.
    rewrite (vw_step_replace _ _ _ p j c d (UUpg p c' τ) c' (τ d) E (or_intror (ex_intro _ τ (conj eq_refl eq_refl)))), Ko.
    reflexivity.
  Qed.

  (** τ is valid from [c] to [c'] (Gupta, Jalote and Barua's validity,
      on data): it carries every datum the old version accepts to one the
      new version accepts. *)
  Definition Valid (c c' : C0) (τ : D -> D) : Prop := forall d, ok c d = true -> ok c' (τ d) = true.

  (** With a valid τ, an upgrade always takes effect. *)
  Corollary upgrade_valid ins p j c d c' τ :
    nth_error (utab ins) p = Some (Some (j, c, d)) -> Valid c c' τ ->
    vw (utab (ins ++ [UUpg p c' τ])) = upd (vw (utab ins)) p (Some (c', τ d)).
  Proof. intros E V; exact (upgrade_takes ins p j c d c' τ E (V d (utab_ok ins p j c d E))). Qed.
  (** Restarting or resetting a plugin leaves its data as it was. *)
  Lemma restart_keeps ins p : utab (ins ++ [URestart p]) = utab ins /\ utab (ins ++ [UReset p]) = utab ins.
  Proof.
    rewrite !utab_app; unfold utab; destruct (cfold ins) as [[tab m] out]; cbn [fold_left cstep].
    destruct (nth_error tab p) as [[[[j c] d]|]|]; split; reflexivity.
  Qed.
End Table.

Section Reload.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C0 D : Type} (prog : C0 * D -> @Component K Σ (C0 * D)).
  Local Notation C := (C0 * D)%type.
  Local Notation State := (@State K Σ C).
  Local Notation S := (St Σ).
  Context (ok : C0 -> D -> bool).

  Variable rank : C -> nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  (** [Hwb], [HUI], [HTI] are asked only of the operations some component body performs. *)
  Local Notation OpUsed := (Recovery.OpUsed Σ prog).
  Hypothesis Hwb : forall a t, OpUsed a -> WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    OpUsed a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : S),
    OpUsed a -> match run a t s, run a t' s with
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
    (dynamic_agree_perm K_eq_dec Σ prog rank Hrank Hwb HUI HTI HRI HCom).

  (** Two histories leaving the same surviving plugins with the same last
      data, in any order, agree up to renaming. *)
  Theorem update_agree ins1 ins2 (γ1 γ2 : State) rs1 rs2 :
    Permutation (survivors ok ins1) (survivors ok ins2) ->
    DRun (compile ok ins1) γ1 rs1 -> DRun (compile ok ins2) γ2 rs2 ->
    quiet γ1 -> quiet γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    exists π : nat -> nat, (forall x y, π x = π y -> x = y) /\
      AgreeL Σ (slab rs1 (compile ok ins1)) (fun n => π (slab rs2 (compile ok ins2) n)) γ1 γ2.
  Proof.
    intros Pm R1 R2; apply (agree_perm _ _ γ1 γ2 rs1 rs2 R1 R2).
    unfold SameOutcome.
    exact (perm_trans (scomps_compile ok ins1) (perm_trans Pm (Permutation_sym (scomps_compile ok ins2)))).
  Qed.

  (** R1. Whatever interleaving of inserts, disposals, restarts, resets,
      updates and lifecycle steps, a quiet end with no failure agrees up
      to renaming with a plain installation of the surviving plugins, each
      with its last data. *)
  Theorem update_static ins (γ γs : State) rs rss :
    DRun (compile ok ins) γ rs -> DRun (map IIns (survivors ok ins)) γs rss ->
    quiet γ -> quiet γs -> NoFailed Σ γ -> NoFailed Σ γs ->
    exists π : nat -> nat, (forall x y, π x = π y -> x = y) /\
      AgreeL Σ (slab rs (compile ok ins)) (fun n => π (slab rss (map IIns (survivors ok ins)) n)) γ γs.
  Proof.
    intros R Rs; apply (agree_perm _ _ γ γs rs rss R Rs).
    unfold SameOutcome; rewrite scomps_static; exact (scomps_compile ok ins).
  Qed.

  (** Updating a plugin and changing it back is as if it had not been
      updated. *)
  Corollary update_revert ins p j c d d' (γ1 γ2 : State) rs1 rs2 :
    nth_error (utab ok ins) p = Some (Some (j, c, d)) ->
    DRun (compile ok (ins ++ [UUpd p d'; UUpd p d])) γ1 rs1 -> DRun (compile ok ins) γ2 rs2 ->
    quiet γ1 -> quiet γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    exists π : nat -> nat, (forall x y, π x = π y -> x = y) /\
      AgreeL Σ (slab rs1 (compile ok (ins ++ [UUpd p d'; UUpd p d]))) (fun n => π (slab rs2 (compile ok ins) n)) γ1 γ2.
  Proof.
    intros E; apply update_agree; rewrite (survivors_revert ok ins p j c d d' E); apply Permutation_refl.
  Qed.
  (** R2. With upgrades as well: the quiet end agrees with a cold start
      of the survivors, and every survivor's data passes its version's
      check, so each is a start the new version accepts. *)
  Theorem upgrade_static ins (γ γs : State) rs rss :
    DRun (compile ok ins) γ rs -> DRun (map IIns (survivors ok ins)) γs rss ->
    quiet γ -> quiet γs -> NoFailed Σ γ -> NoFailed Σ γs ->
    Forall (fun x => ok (fst x) (snd x) = true) (survivors ok ins) /\
    exists π : nat -> nat, (forall x y, π x = π y -> x = y) /\
      AgreeL Σ (slab rs (compile ok ins)) (fun n => π (slab rss (map IIns (survivors ok ins)) n)) γ γs.
  Proof.
    intros R Rs Q Qs F Fs; split; [exact (survivors_ok ok ins)|exact (update_static ins γ γs rs rss R Rs Q Qs F Fs)].
  Qed.

  (** An upgrade whose transformed data the new version rejects leaves
      everything as it was: the old version keeps running. *)
  Corollary upgrade_rollback ins p j c d c' τ (γ1 γ2 : State) rs1 rs2 :
    nth_error (utab ok ins) p = Some (Some (j, c, d)) -> ok c' (τ d) = false ->
    DRun (compile ok (ins ++ [UUpg p c' τ])) γ1 rs1 -> DRun (compile ok ins) γ2 rs2 ->
    quiet γ1 -> quiet γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    exists π : nat -> nat, (forall x y, π x = π y -> x = y) /\
      AgreeL Σ (slab rs1 (compile ok (ins ++ [UUpg p c' τ]))) (fun n => π (slab rs2 (compile ok ins) n)) γ1 γ2.
  Proof.
    intros E Ko; apply update_agree; rewrite (upgrade_rejected ok ins p j c d c' τ E Ko); apply Permutation_refl.
  Qed.
End Reload.

Section Recovery.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C0 D : Type} (prog : C0 * D -> @Component K Σ (C0 * D)).
  Context (ok : C0 -> D -> bool).
  Local Notation C := (C0 * D)%type.
  Local Notation State := (@State K Σ C).

  (** R4. Runs with updates and upgrades are orchestrations, so tiers 0
      and 2 hold as they are: every reachable state is well formed, and a
      fiber that is not installed has left no trace in the effect state.
      The data rides in the inputs, which unloading does not touch
      ([restart_keeps]). *)
  Theorem reload_wf ins (γ : State) rs :
    Dynamic.DRun K_eq_dec Σ prog (@init K Σ C) [] (compile ok ins) γ rs -> WF K_eq_dec Σ prog γ.
  Proof. exact (orch_wf K_eq_dec Σ prog (compile ok ins) γ rs). Qed.

  Theorem reload_recovery G n ins (γ : State) rs :
    RevertibleU Σ prog G -> Covers Σ prog G -> Dynamic.DRun K_eq_dec Σ prog (@init K Σ C) [] (compile ok ins) γ rs ->
    match fibers Σ γ n with Some f => is_installed Σ (life Σ f) = false | None => True end ->
    (exists ls σ, shadow_run K_eq_dec Σ prog n (@init K Σ C) ls (fun _ => None) = Some (γ, σ)) /\
    forall ls σ,
      shadow_run K_eq_dec Σ prog n (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
      forall k, match binds Σ γ k, σ k with
                | Some b, Some s => bst Σ b ≃ s
                | None, None => True
                | _, _ => False
                end.
  Proof. exact (orch_recovery K_eq_dec Σ prog G n (compile ok ins) γ rs). Qed.
End Recovery.
