(** * Hygiene: the host tags every contribution (docs/extensions/CONTRIB.md, stage E6d)

    Components are written with contributions and reads whose tag they do
    not choose. The host fills it in: [hprog] rewrites the startup program
    of component [c] so that every contribution carries tag [c] and every
    read reads as [c] ([retag]), the way a hygienic expander marks the
    names a macro introduces. No other change: dependencies, provisions,
    spawned children and handlers are those of the base table, and a
    spawned child is tagged by its own component when it starts.

    What tagging buys over E6b:

    - Reading one's own private names at startup. E6b excluded every read
      beside a contribution. A private name read by [c] resolves among
      [c]'s contributions only ([resolve_private_local]), so a read by [c]
      commutes with a contribution under any other tag. The relation
      [hyg_meet] admits that pair, and [hyg_hyps] shows the confluence
      hypotheses still hold.
    - Coverage from the shape of the programs alone ([hyg_covers]): reads
      at startup are of private names, and a component that reads runs in
      one fiber at a time (it provides a key). Then two fibers that meet
      at a contribution key are two different components, or they only
      contribute.
    - Recovery from [ReadsOwn] alone. [hyg_meet] is contained in
      [ContribConf.vmeet] ([hyg_vmeet]), under which recovery holds
      through [RecoveryAfter] (ContribConf.contrib_recovery), so two
      fibers of one component may contribute the same entry. The older
      route through [Recovery.v] asked distinct entries ([hyg_rev],
      [hyg_revertible], [hyg_covers_rev], with [ContribSingle]: a
      contributing component runs in one fiber at a time); no corollary
      needs it now.

    The corollaries ([hyg_confluence], [hyg_static], [hyg_recovery]) are
    the summary theorems read through [resolve], as in E6b, for the tagged
    table. Nothing in the core imports this file.

    The argument is written once, over any read of [RSvc] ([HygieneR]):
    it uses only that a read depends on the multiset of entries and that
    a contribution under another tag does not move a private read.
    Section [Hygiene] is the instance [rd := resolve]; [GHygiene.v] is the
    instance with its hygienic read [hread]. *)

From Stdlib Require Import RelationClasses List PeanoNat Bool Permutation.
From Cordis Require Import Prelude Service ServiceSeq Calculus Recovery Compose
  Confluence SpawnConf Dynamic Summary RecoveryAfter Listeners Contrib ContribConf ContribGuard.
Import ListNotations.

(** ** Hygiene over any read

    The argument does not look at how a read resolves, only at two facts:
    a read depends on the multiset of entries ([rd_perm]), and a
    contribution under another tag does not move a read of a private name
    ([rd_other]). [RSvc] with such a read is the service; [Contrib] is
    [RSvc] with [resolve] (definitionally), and [GHygiene]'s [GH] is
    [RSvc] with [hread]. *)
Section HygieneR.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Context (Name V : Type).
  Context (name_eq_dec : forall x y : Name, {x = y} + {x <> y}).
  Context (v_eq_dec : forall x y : V, {x = y} + {x <> y}).
  Context (public : Name -> bool).
  Context (R : Type) (rd : list (Entry C Name V) -> C -> Name -> R).
  Hypothesis rd_perm : forall s s' q x, Permutation s s' -> rd s q x = rd s' q x.
  Hypothesis rd_other : forall e s q x, public x = false -> etag C Name V e <> q -> rd (e :: s) q x = rd s q x.

  Local Notation RS := (RSvc C Name V C_eq_dec name_eq_dec v_eq_dec R rd).
  Local Notation Entry := (Entry C Name V).
  Local Notation etag := (etag C Name V).
  Local Notation edec := (entry_eq_dec C Name V C_eq_dec name_eq_dec v_eq_dec).
  Local Notation rf := (remove_first Entry edec).
  Local Notation Prog := (@Prog K RS C).

  (** *** Retagging *)
  Definition rtagop (c : C) (a : COp C Name V) : COp C Name V :=
    match a with
    | Contribute (_, x, v) => Contribute (c, x, v)
    | Read _ x => Read c x
    end.

  Fixpoint rretag (c : C) (P : Prog) : Prog :=
    match P with
    | PDone => PDone
    | PFail => PFail
    | POp k a κ => POp k (rtagop c a : Op RS) (fun o => rretag c (κ o))
    | PProvide k s Q => PProvide k s (rretag c Q)
    | PSpawn c' Q => PSpawn c' (rretag c Q)
    end.

  Context (uprog : C -> @Component K RS C).

  Definition rhprog (c : C) : @Component K RS C :=
    mkComponent (deps RS (uprog c)) (provs RS (uprog c))
                (rretag c (body RS (uprog c))) (reacts RS (uprog c)).

  Lemma opat_rretag c k a P :
    OpAt RS k a (rretag c P) -> exists a0, OpAt RS k a0 P /\ a = rtagop c a0.
  Proof.
    induction P as [| |k' b κ IH|k' s Q IH|c' Q IH]; cbn; intros H; inversion H; subst.
    - exists b; split; [constructor | reflexivity].
    - destruct (IH o H1) as (a0 & Ha0 & ->); exists a0; split; [apply at_cont with (o := o); exact Ha0 | reflexivity].
    - destruct (IH H1) as (a0 & Ha0 & ->); exists a0; split; [apply at_prov; exact Ha0 | reflexivity].
    - destruct (IH H1) as (a0 & Ha0 & ->); exists a0; split; [apply at_spawn; exact Ha0 | reflexivity].
  Qed.

  Definition rtag_of (a : COp C Name V) : C :=
    match a with Contribute e => etag e | Read q _ => q end.

  (** Every operation in [c]'s tagged program carries tag [c]. *)
  Corollary rhprog_tagged c k a :
    OpAt RS k a (body RS (rhprog c)) ->
    rtag_of a = c /\ exists a0, OpAt RS k a0 (body RS (uprog c)) /\ a = rtagop c a0.
  Proof.
    intros H; destruct (opat_rretag c k a _ H) as (a0 & Ha0 & ->).
    split; [destruct a0 as [[[t x] v]|q x]; reflexivity | exists a0; split; [exact Ha0 | reflexivity]].
  Qed.

  (** *** Reads of one's own private names *)
  Definition rhyg_meet (a b : COp C Name V) : Prop :=
    match a, b with
    | Contribute _, Contribute _ | Read _ _, Read _ _ => True
    | Contribute e, Read q x | Read q x, Contribute e => public x = false /\ etag e <> q
    end.

  Definition rhyg_rev (a b : COp C Name V) : Prop :=
    match a, b with
    | Contribute e, Contribute e' => e <> e'
    | Read _ _, Read _ _ => True
    | Contribute e, Read q x | Read q x, Contribute e => public x = false /\ etag e <> q
    end.

  (** Removing a contribution under another tag does not move a private
      read either: put it back in front, up to permutation. *)
  Lemma rd_other_rf e s q x :
    public x = false -> etag e <> q -> rd (rf e s) q x = rd s q x.
  Proof.
    intros Hp Hne.
    destruct (in_dec edec e s) as [Hin|Hin]; [|rewrite (rf_notin _ edec e s Hin); reflexivity].
    rewrite (rd_perm s (e :: rf e s) q x (rf_perm _ edec e s Hin)), (rd_other e (rf e s) q x Hp Hne).
    reflexivity.
  Qed.

  Local Notation inv_c := (rsvc_inv_contribute C Name V C_eq_dec name_eq_dec v_eq_dec R rd).
  Local Notation inv_r := (rsvc_inv_read C Name V C_eq_dec name_eq_dec v_eq_dec R rd).
  Local Notation after_in := (rsvc_after_in C Name V C_eq_dec name_eq_dec v_eq_dec R rd).
  Local Notation rf_skip := (ContribConf.rf_skip C Name V C_eq_dec name_eq_dec v_eq_dec).
  Local Notation rf_comm := (ContribConf.rf_comm C Name V C_eq_dec name_eq_dec v_eq_dec).

  Lemma rs_well_behaved a t : WellBehaved (Σ := RS) a t.
  Proof. exact (rsvc_well_behaved _ _ _ _ _ _ _ rd rd_perm a t). Qed.

  Lemma rhyg_revert_after : RevAfter RS rhyg_meet.
  Proof.
    intros a b ta tb g Hab _ Hy x Hx.
    destruct a as [e|q y].
    - rewrite (inv_c e ta g Hy).
      destruct b as [e'|q y]; cbn.
      + pose proof (after_in _ e ta x Hx) as Hin.
        split; [symmetry; exact (rf_cons_in _ edec e e' x Hin) | split; [intros z; reflexivity | reflexivity]].
      + destruct Hab as [Hp Hne].
        split; [reflexivity | split; [intros z; reflexivity | rewrite (rd_other_rf e x q y Hp Hne); reflexivity]].
    - rewrite (inv_r q y ta g Hy).
      destruct b as [e'|q' y']; cbn; (split; [reflexivity | split; [intros z; reflexivity | reflexivity]]).
  Qed.

  Lemma rhyg_com : ComG RS rhyg_meet.
  Proof.
    intros a b ta tb Hab _ s.
    destruct a as [e|q x], b as [e'|q' x']; cbn in Hab |- *.
    - split; [apply perm_swap | split; reflexivity].
    - destruct Hab as [Hp Hne]; split; [reflexivity | split; [reflexivity | rewrite (rd_other e s q' x' Hp Hne); reflexivity]].
    - destruct Hab as [Hp Hne]; split; [reflexivity | split; [rewrite (rd_other e' s q x Hp Hne); reflexivity | reflexivity]].
    - split; [reflexivity | split; reflexivity].
  Qed.

  Theorem rhyg_hyps : ConfHyps RS rhyg_meet.
  Proof.
    split.
    - exact rs_well_behaved.
    - exact (rsvc_inverse_uniform _ _ _ _ _ _ _ rd).
    - exact (rsvc_token_irrelevant _ _ _ _ _ _ _ rd).
    - exact rhyg_revert_after.
    - exact rhyg_com.
  Qed.

  Lemma rhyg_revert_indep a b ta tb : rhyg_rev a b -> RevertIndep (Σ := RS) a ta b tb.
  Proof.
    intros Hab g Hy.
    destruct a as [e|q y].
    - rewrite (inv_c e ta g Hy).
      destruct b as [e'|q y]; cbn in Hab.
      + split.
        * intros x; cbn [run RSvc rrun shifted].
          rewrite (rf_skip e' e x (fun E => Hab (eq_sym E))).
          split; [reflexivity | split; [intros z; reflexivity | reflexivity]].
        * intros h x Hh; rewrite (inv_c e' tb h Hh); cbn; rewrite rf_comm; reflexivity.
      + destruct Hab as [Hp Hne]; split.
        * intros x; cbn.
          split; [reflexivity | split; [intros z; reflexivity | rewrite (rd_other_rf e x q y Hp Hne); reflexivity]].
        * intros h x Hh; rewrite (inv_r q y tb h Hh); reflexivity.
    - rewrite (inv_r q y ta g Hy); split.
      + intros x; destruct b as [e'|q' y']; cbn;
          (split; [reflexivity | split; [intros z; reflexivity | reflexivity]]).
      + intros h x _; reflexivity.
  Qed.

  Theorem rhyg_revertible : Revertible RS rhyg_rev.
  Proof.
    split; [exact rs_well_behaved|].
    intros a b ta tb Hab _; exact (rhyg_revert_indep a b ta tb Hab).
  Qed.

  (** *** Coverage from the shape of the programs *)

  (** Startup reads are of private names, by a component that runs in one
      fiber at a time. *)
  Definition RReadsOwn : Prop :=
    forall c k q x, OpAt RS k (Read q x) (body RS (uprog c)) ->
      public x = false /\ provs RS (uprog c) <> [].

  (** A component that contributes runs in one fiber at a time. *)
  Definition RContribSingle : Prop :=
    forall c k e, OpAt RS k (Contribute e) (body RS (uprog c)) -> provs RS (uprog c) <> [].

  Lemma rread_shape c k q x :
    RReadsOwn -> OpAt RS k (Read q x) (body RS (rhprog c)) ->
    q = c /\ public x = false /\ provs RS (uprog c) <> [].
  Proof.
    intros RO H; destruct (rhprog_tagged c k _ H) as [Hq (a0 & Ha0 & E)].
    destruct a0 as [[[t y] v]|q0 y]; cbn in E; [discriminate|].
    injection E as -> ->; split; [reflexivity|].
    exact (RO c k q0 y Ha0).
  Qed.

  Theorem rhyg_covers : RReadsOwn -> Covers RS rhprog rhyg_meet.
  Proof.
    intros RO k a b Hcp; destruct (copair_exempt _ _ _ _ _ Hcp) as (c & c' & Ha & Hb & Hp).
    destruct a as [e|q x], b as [e'|q' x']; cbn; try exact I.
    - destruct (rread_shape c' k q' x' RO Hb) as (-> & Hpub & Hprov).
      pose proof (proj1 (rhprog_tagged c k _ Ha)) as Ht; cbn in Ht.
      split; [exact Hpub|]; rewrite Ht; intros ->; exact (Hprov (Hp eq_refl)).
    - destruct (rread_shape c k q x RO Ha) as (-> & Hpub & Hprov).
      pose proof (proj1 (rhprog_tagged c' k _ Hb)) as Ht; cbn in Ht.
      split; [exact Hpub|]; rewrite Ht; intros E; exact (Hprov (Hp (eq_sym E))).
  Qed.

  Theorem rhyg_covers_rev : RReadsOwn -> RContribSingle -> Covers RS rhprog rhyg_rev.
  Proof.
    intros RO CSg k a b Hcp.
    pose proof (rhyg_covers RO k a b Hcp) as Hm.
    destruct (copair_exempt _ _ _ _ _ Hcp) as (c & c' & Ha & Hb & Hp).
    destruct a as [e|q x], b as [e'|q' x']; cbn in Hm |- *; try exact Hm.
    intros ->.
    destruct (rhprog_tagged c k _ Ha) as [Ht (a0 & Ha0 & Ea0)].
    destruct (rhprog_tagged c' k _ Hb) as [Ht' _]; cbn in Ht, Ht'.
    assert (c = c') by congruence; subst c'.
    destruct a0 as [e0|q0 y0]; [|cbn in Ea0; discriminate].
    exact (CSg c k e0 Ha0 (Hp (eq_sym Ht))).
  Qed.

  (** *** The summary theorems for the tagged table

      The final states agree up to renaming, and each key's entries up to
      permutation ([AgreeL]); the instances read that through their read. *)
  Theorem rhyg_confluence rank ins (γ1 γ2 : @State K RS C) rs1 rs2 :
    RReadsOwn -> RankInc RS rhprog rank ->
    DRun K_eq_dec RS rhprog (@init K RS C) [] ins γ1 rs1 ->
    DRun K_eq_dec RS rhprog (@init K RS C) [] ins γ2 rs2 ->
    quiet K_eq_dec RS rhprog γ1 -> quiet K_eq_dec RS rhprog γ2 -> NoFailed RS γ1 -> NoFailed RS γ2 ->
    AgreeL RS (slab rs1 ins) (slab rs2 ins) γ1 γ2.
  Proof.
    intros RO HO R1 R2 Q1 Q2 N1 N2.
    exact (summary_confluence K_eq_dec RS rhprog rhyg_meet rank ins γ1 γ2 rs1 rs2
             (confhyps_u RS rhprog _ rhyg_hyps) (rhyg_covers RO) HO R1 R2 Q1 Q2 N1 N2).
  Qed.

  Theorem rhyg_static rank ins (γ γs : @State K RS C) rs rss :
    RReadsOwn -> RankInc RS rhprog rank ->
    DRun K_eq_dec RS rhprog (@init K RS C) [] ins γ rs ->
    DRun K_eq_dec RS rhprog (@init K RS C) [] (map IIns (scomps ins)) γs rss ->
    quiet K_eq_dec RS rhprog γ -> quiet K_eq_dec RS rhprog γs -> NoFailed RS γ -> NoFailed RS γs ->
    AgreeL RS (slab rs ins) (slab rss (map IIns (scomps ins))) γ γs.
  Proof.
    intros RO HO R1 R2 Q1 Q2 N1 N2.
    exact (summary_static K_eq_dec RS rhprog rhyg_meet rank ins γ γs rs rss
             (confhyps_u RS rhprog _ rhyg_hyps) (rhyg_covers RO) HO R1 R2 Q1 Q2 N1 N2).
  Qed.

  (** Recovery through [RecoveryAfter]: two fibers of one component may
      contribute the same entry. *)
  Theorem rhyg_recovery n ls (γ : @State K RS C) σ :
    RReadsOwn ->
    shadow_run K_eq_dec RS rhprog n (@init K RS C) ls (fun _ => None) = Some (γ, σ) ->
    match fibers RS γ n with Some f => is_installed RS (life RS f) = false | None => True end ->
    forall k, match binds RS γ k, σ k with
              | Some b, Some s => Permutation (bst RS b) s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros RO HS Hn k.
    exact (summary_recovery_after K_eq_dec RS rhprog rhyg_meet n ls γ σ
             (fun a t _ => rs_well_behaved a t)
             (fun a t s1 s2 s1' s2' g1 g2 o1 o2 _ =>
                rsvc_inverse_uniform _ _ _ _ _ _ _ rd a t s1 s2 s1' s2' g1 g2 o1 o2)
             (revafter_full_total _ _ rhyg_revert_after
                (fun a t s => match a with Contribute e => ltac:(discriminate) | Read q x => ltac:(discriminate) end))
             (rhyg_covers RO) HS Hn k).
  Qed.
End HygieneR.

Section Hygiene.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Context (Name V : Type).
  Context (name_eq_dec : forall x y : Name, {x = y} + {x <> y}).
  Context (v_eq_dec : forall x y : V, {x = y} + {x <> y}).
  Context (public : Name -> bool) (prio : V -> nat).

  (** Tags are components. *)
  Local Notation CS := (Contrib C Name V C_eq_dec name_eq_dec v_eq_dec public prio).
  Local Notation Entry := (Entry C Name V).
  Local Notation etag := (etag C Name V).
  Local Notation teqb := (teqb C C_eq_dec).
  Local Notation edec := (entry_eq_dec C Name V C_eq_dec name_eq_dec v_eq_dec).
  Local Notation rf := (remove_first Entry edec).
  Local Notation resolve := (resolve C Name V C_eq_dec name_eq_dec v_eq_dec public prio).
  Local Notation rperm := (resolve_perm C Name V C_eq_dec name_eq_dec v_eq_dec public prio).
  Local Notation Prog := (@Prog K CS C).

  Lemma teqb_false t q : t <> q -> teqb t q = false.
  Proof. intros H; unfold Contrib.teqb; destruct (C_eq_dec t q); [contradiction | reflexivity]. Qed.

  (** A contribution under another tag does not move a private read: the
      second hypothesis of [HygieneR]. *)
  Lemma read_other_cons e s q x :
    public x = false -> etag e <> q -> resolve (e :: s) q x = resolve s q x.
  Proof.
    intros Hp Hne.
    rewrite (resolve_private_local _ _ _ _ _ _ _ _ (e :: s) q x Hp),
            (resolve_private_local _ _ _ _ _ _ _ _ s q x Hp).
    cbn; rewrite (teqb_false _ _ Hne); reflexivity.
  Qed.

  (** ** Retagging *)
  Definition tagop (c : C) (a : Op CS) : Op CS := rtagop Name V c a.

  Definition retag (c : C) (P : Prog) : Prog :=
    rretag C_eq_dec Name V name_eq_dec v_eq_dec _ resolve c P.

  Context (uprog : C -> @Component K CS C).

  Definition hprog (c : C) : @Component K CS C :=
    rhprog C_eq_dec Name V name_eq_dec v_eq_dec _ resolve uprog c.

  Lemma opat_retag c k a P :
    OpAt CS k a (retag c P) -> exists a0, OpAt CS k a0 P /\ a = tagop c a0.
  Proof. exact (opat_rretag C_eq_dec Name V name_eq_dec v_eq_dec _ resolve c k a P). Qed.

  Definition tag_of (a : Op CS) : C := rtag_of Name V a.

  (** Every operation in [c]'s tagged program carries tag [c]. *)
  Corollary hprog_tagged c k a :
    OpAt CS k a (body CS (hprog c)) -> tag_of a = c /\ exists a0, OpAt CS k a0 (body CS (uprog c)) /\ a = tagop c a0.
  Proof. exact (rhprog_tagged C_eq_dec Name V name_eq_dec v_eq_dec _ resolve uprog c k a). Qed.

  (** ** Reads of one's own private names *)
  Definition hyg_meet (a b : Op CS) : Prop := rhyg_meet Name V public a b.
  Definition hyg_rev (a b : Op CS) : Prop := rhyg_rev Name V public a b.

  Theorem hyg_hyps : ConfHyps CS hyg_meet.
  Proof. exact (rhyg_hyps C_eq_dec Name V name_eq_dec v_eq_dec public _ resolve rperm read_other_cons). Qed.

  Theorem hyg_revertible : Revertible CS hyg_rev.
  Proof. exact (rhyg_revertible C_eq_dec Name V name_eq_dec v_eq_dec public _ resolve rperm read_other_cons). Qed.

  (** ** Coverage from the shape of the programs *)

  (** Startup reads are of private names, by a component that runs in one
      fiber at a time. *)
  Definition ReadsOwn : Prop := RReadsOwn C_eq_dec Name V name_eq_dec v_eq_dec public _ resolve uprog.

  (** A component that contributes runs in one fiber at a time. *)
  Definition ContribSingle : Prop := RContribSingle C_eq_dec Name V name_eq_dec v_eq_dec _ resolve uprog.

  Theorem hyg_covers : ReadsOwn -> Covers CS hprog hyg_meet.
  Proof. exact (rhyg_covers C_eq_dec Name V name_eq_dec v_eq_dec public _ resolve uprog). Qed.

  Theorem hyg_covers_rev : ReadsOwn -> ContribSingle -> Covers CS hprog hyg_rev.
  Proof. exact (rhyg_covers_rev C_eq_dec Name V name_eq_dec v_eq_dec public _ resolve uprog). Qed.

  Lemma hyg_vmeet a b : hyg_meet a b -> vmeet C Name V C_eq_dec name_eq_dec v_eq_dec public prio a b.
  Proof.
    destruct a as [e|q x], b as [e'|q' x']; cbn; try tauto;
      intros [Hp Ht]; unfold visible_to; rewrite Hp; cbn;
      unfold Contrib.teqb; [destruct (C_eq_dec (etag e) q')|destruct (C_eq_dec (etag e') q)];
      try contradiction; apply andb_false_r.
  Qed.

  (** ** The summary theorem for the tagged table *)
  Local Notation agree_resolve :=
    (agree_resolve C Name V C_eq_dec name_eq_dec v_eq_dec public prio).

  Theorem hyg_confluence rank ins (γ1 γ2 : @State K CS C) rs1 rs2 :
    ReadsOwn -> RankInc CS hprog rank ->
    DRun K_eq_dec CS hprog (@init K CS C) [] ins γ1 rs1 ->
    DRun K_eq_dec CS hprog (@init K CS C) [] ins γ2 rs2 ->
    quiet K_eq_dec CS hprog γ1 -> quiet K_eq_dec CS hprog γ2 -> NoFailed CS γ1 -> NoFailed CS γ2 ->
    AgreeL CS (slab rs1 ins) (slab rs2 ins) γ1 γ2 /\
    forall k b1 b2, binds CS γ1 k = Some b1 -> binds CS γ2 k = Some b2 ->
      forall q x, resolve (bst CS b1) q x = resolve (bst CS b2) q x.
  Proof.
    intros RO HO R1 R2 Q1 Q2 N1 N2.
    pose proof (rhyg_confluence K_eq_dec C_eq_dec Name V name_eq_dec v_eq_dec public _ resolve rperm read_other_cons
                  uprog rank ins γ1 γ2 rs1 rs2 RO HO R1 R2 Q1 Q2 N1 N2) as Ag.
    split; [exact Ag | exact (agree_resolve _ _ γ1 γ2 Ag)].
  Qed.

  Theorem hyg_static rank ins (γ γs : @State K CS C) rs rss :
    ReadsOwn -> RankInc CS hprog rank ->
    DRun K_eq_dec CS hprog (@init K CS C) [] ins γ rs ->
    DRun K_eq_dec CS hprog (@init K CS C) [] (map IIns (scomps ins)) γs rss ->
    quiet K_eq_dec CS hprog γ -> quiet K_eq_dec CS hprog γs -> NoFailed CS γ -> NoFailed CS γs ->
    AgreeL CS (slab rs ins) (slab rss (map IIns (scomps ins))) γ γs /\
    forall k b bs, binds CS γ k = Some b -> binds CS γs k = Some bs ->
      forall q x, resolve (bst CS b) q x = resolve (bst CS bs) q x.
  Proof.
    intros RO HO R1 R2 Q1 Q2 N1 N2.
    pose proof (rhyg_static K_eq_dec C_eq_dec Name V name_eq_dec v_eq_dec public _ resolve rperm read_other_cons
                  uprog rank ins γ γs rs rss RO HO R1 R2 Q1 Q2 N1 N2) as Ag.
    split; [exact Ag | exact (agree_resolve _ _ γ γs Ag)].
  Qed.

  (** Two fibers of one component may contribute the same entry. *)
  Theorem hyg_recovery n ls (γ : @State K CS C) σ :
    ReadsOwn ->
    shadow_run K_eq_dec CS hprog n (@init K CS C) ls (fun _ => None) = Some (γ, σ) ->
    match fibers CS γ n with Some f => is_installed CS (life CS f) = false | None => True end ->
    forall k, match binds CS γ k, σ k with
              | Some b, Some s => forall q x, resolve (bst CS b) q x = resolve s q x
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros RO.
    apply (contrib_recovery C Name V C_eq_dec name_eq_dec v_eq_dec public prio K_eq_dec hprog).
    intros k a b Hab; exact (hyg_vmeet a b (hyg_covers RO k a b Hab)).
  Qed.
End Hygiene.
