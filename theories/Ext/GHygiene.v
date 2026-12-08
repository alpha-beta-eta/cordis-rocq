(** * Hygiene for guarded contributions (docs/CONTRIB.md, the [GContrib] row after E6d)

    [Hygiene.v] lets a component read its own private names beside other
    components' contributions: a private name resolves among its tag's
    entries ([resolve_private_local]), so the read commutes with a
    contribution under another tag. With guards ([ContribGuard.v]) that is
    no longer true of [gresolve] as it stands. A private entry's guard may
    name a public name, whose node collects every tag's entries; and ranks
    are computed with a cap that counts every node. [priv_needs_closed]
    gives a contribution under another tag that changes a private read.

    Two things restore it.

    - The condition. When the guards of [q]'s private entries name only
      private names ([PrivClosed]), the nodes [(y, Some q)] are closed under
      dependency, and a private read is computed on [own q s], [q]'s entries
      at those nodes ([gresolve_private_local], in [ContribGuard.v]): the
      ranks agree although the caps differ, and so do the strata.
    - The service. The confluence hypotheses quantify over all states, and
      a state may hold entries that break the condition. The hygienic
      service [GH] therefore reads a private name on [own q s] ([hread]).
      On every state whose entries keep the condition it is [gresolve]
      ([hread_closed]); on the others it answers as if [q]'s private part
      were alone. Its states and operations are those of [GContrib].

    The rest is [Hygiene.v] over [GH]: retagging ([ghprog]), the wider
    meeting relation ([ghyg_hyps], [ghyg_revertible]), coverage from the
    shape of the programs, and the summary corollaries, which relate the
    final states by permutation and so give agreement of [gresolve] itself,
    at every name. [GuardsOwn] is the condition on the programs: then every
    entry the tagged programs contribute keeps it ([ghprog_closed]). *)

From Stdlib Require Import RelationClasses List PeanoNat Bool Permutation.
From Cordis Require Import Prelude Service ServiceSeq Calculus Recovery Compose
  Confluence SpawnConf Dynamic Summary Listeners Contrib ContribConf ContribGuard.
Import ListNotations.

Section GHygiene.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Context (Name V : Type).
  Context (name_eq_dec : forall x y : Name, {x = y} + {x <> y}).
  Context (v_eq_dec : forall x y : V, {x = y} + {x <> y}).
  Context (public : Name -> bool) (prio : V -> nat) (guard : V -> Guard Name).

  Local Notation Entry := (Entry C Name V).
  Local Notation etag := (etag C Name V).
  Local Notation ename := (ename C Name V).
  Local Notation edec := (entry_eq_dec C Name V C_eq_dec name_eq_dec v_eq_dec).
  Local Notation rf := (remove_first Entry edec).
  Local Notation gresolve := (gresolve C Name V C_eq_dec name_eq_dec v_eq_dec public prio guard).
  Local Notation own := (own C Name V C_eq_dec public).
  Local Notation onb := (onb C Name C_eq_dec).
  Local Notation enode := (enode C Name V public).
  Local Notation eguard := (eguard C Name V guard).
  Local Notation atoms := (atoms Name).
  Local Notation PrivClosed := (PrivClosed C Name V C_eq_dec public guard).

  (** ** The hygienic read *)
  Definition hread (s : list Entry) (q : C) (x : Name) : GRes C V :=
    if public x then gresolve s q x else gresolve (own q s) q x.

  Lemma hread_perm s s' q x : Permutation s s' -> hread s q x = hread s' q x.
  Proof.
    intros P; unfold hread; destruct (public x).
    - apply gresolve_perm, P.
    - apply gresolve_perm, own_perm, P.
  Qed.

  Theorem hread_gresolve s q x : PrivClosed q s -> hread s q x = gresolve s q x.
  Proof.
    intros H; unfold hread; destruct (public x) eqn:Hx; [reflexivity|].
    symmetry; exact (gresolve_private_local _ _ _ _ _ _ _ _ _ s q x Hx H).
  Qed.

  (** An entry keeps the condition when, if its name is private, so are
      the names its guard mentions. *)
  Definition EntryClosed (e : Entry) : Prop :=
    public (ename e) = false -> forall p y, In (p, y) (atoms (eguard e)) -> public y = false.

  Lemma closed_priv s q : (forall e, In e s -> EntryClosed e) -> PrivClosed q s.
  Proof.
    intros H e p y I O A; destruct (onb_enode _ _ _ _ _ q e O) as [_ Hn]; exact (H e I Hn p y A).
  Qed.

  Corollary hread_closed s : (forall e, In e s -> EntryClosed e) -> forall q x, hread s q x = gresolve s q x.
  Proof. intros H q x; apply hread_gresolve, closed_priv, H. Qed.

  Definition GH : Service := RSvc C Name V C_eq_dec name_eq_dec v_eq_dec (GRes C V) hread.

  Local Notation Prog := (@Prog K GH C).

  (** ** Retagging, as in [Hygiene.v] *)
  Definition gtagop (c : C) (a : Op GH) : Op GH :=
    match a with
    | Contribute (_, x, v) => Contribute (c, x, v)
    | Read _ x => Read c x
    end.

  Fixpoint gretag (c : C) (P : Prog) : Prog :=
    match P with
    | PDone => PDone
    | PFail => PFail
    | POp k a κ => POp k (gtagop c a) (fun o => gretag c (κ o))
    | PProvide k s Q => PProvide k s (gretag c Q)
    | PSpawn c' Q => PSpawn c' (gretag c Q)
    end.

  Context (uprog : C -> @Component K GH C).

  Definition ghprog (c : C) : @Component K GH C :=
    mkComponent (deps GH (uprog c)) (provs GH (uprog c))
                (gretag c (body GH (uprog c))) (reacts GH (uprog c)).

  Lemma opat_gretag c k a P :
    OpAt GH k a (gretag c P) -> exists a0, OpAt GH k a0 P /\ a = gtagop c a0.
  Proof.
    induction P as [| |k' b κ IH|k' s Q IH|c' Q IH]; cbn; intros H; inversion H; subst.
    - exists b; split; [constructor | reflexivity].
    - destruct (IH o H1) as (a0 & Ha0 & ->); exists a0; split; [apply at_cont with (o := o); exact Ha0 | reflexivity].
    - destruct (IH H1) as (a0 & Ha0 & ->); exists a0; split; [apply at_prov; exact Ha0 | reflexivity].
    - destruct (IH H1) as (a0 & Ha0 & ->); exists a0; split; [apply at_spawn; exact Ha0 | reflexivity].
  Qed.

  Definition gtag_of (a : Op GH) : C :=
    match a with Contribute e => etag e | Read q _ => q end.

  Corollary ghprog_tagged c k a :
    OpAt GH k a (body GH (ghprog c)) ->
    gtag_of a = c /\ exists a0, OpAt GH k a0 (body GH (uprog c)) /\ a = gtagop c a0.
  Proof.
    intros H; destruct (opat_gretag c k a _ H) as (a0 & Ha0 & ->).
    split; [destruct a0 as [[[t x] v]|q x]; reflexivity | exists a0; split; [exact Ha0 | reflexivity]].
  Qed.

  (** The condition on the programs: a private contribution's guard names
      private names only. Retagging keeps it, since the guard is read off
      the value. *)
  Definition GuardsOwn : Prop :=
    forall c k e, OpAt GH k (Contribute e) (body GH (uprog c)) -> EntryClosed e.

  Lemma ghprog_closed c k e :
    GuardsOwn -> OpAt GH k (Contribute e) (body GH (ghprog c)) -> EntryClosed e.
  Proof.
    intros G H; destruct (ghprog_tagged c k _ H) as [_ (a0 & Ha0 & E)].
    destruct a0 as [[[t x] v]|q x]; cbn in E; [|discriminate].
    injection E as ->; exact (G c k _ Ha0).
  Qed.

  (** ** Reads of one's own private names *)
  Definition ghyg_meet (a b : Op GH) : Prop :=
    match a, b with
    | Contribute _, Contribute _ | Read _ _, Read _ _ => True
    | Contribute e, Read q x | Read q x, Contribute e => public x = false /\ etag e <> q
    end.

  Definition ghyg_rev (a b : Op GH) : Prop :=
    match a, b with
    | Contribute e, Contribute e' => e <> e'
    | Read _ _, Read _ _ => True
    | Contribute e, Read q x | Read q x, Contribute e => public x = false /\ etag e <> q
    end.

  Lemma onb_other e q : etag e <> q -> onb q (enode e) = false.
  Proof.
    intros Hne; destruct (onb q (enode e)) eqn:O; [|reflexivity].
    exfalso; apply Hne, (onb_enode _ _ _ _ _ q e O).
  Qed.

  Lemma own_cons_other e s q : etag e <> q -> own q (e :: s) = own q s.
  Proof. intros Hne; unfold ContribGuard.own; cbn; rewrite (onb_other e q Hne); reflexivity. Qed.

  Lemma own_rf_other e s q : etag e <> q -> own q (rf e s) = own q s.
  Proof.
    intros Hne; unfold ContribGuard.own; induction s as [|y s IH]; cbn; [reflexivity|].
    destruct (edec y e) as [->|_]; cbn; [rewrite (onb_other e q Hne); reflexivity|].
    destruct (ContribGuard.onb C Name C_eq_dec q (ContribGuard.enode C Name V public y)); [f_equal|]; exact IH.
  Qed.

  (** A contribution under another tag does not move a private read. *)
  Lemma gread_other_cons e s q x :
    public x = false -> etag e <> q -> hread (e :: s) q x = hread s q x.
  Proof. intros Hp Hne; unfold hread; rewrite Hp, (own_cons_other e s q Hne); reflexivity. Qed.

  Lemma gread_other_rf e s q x :
    public x = false -> etag e <> q -> hread (rf e s) q x = hread s q x.
  Proof. intros Hp Hne; unfold hread; rewrite Hp, (own_rf_other e s q Hne); reflexivity. Qed.

  Local Notation inv_c := (rsvc_inv_contribute C Name V C_eq_dec name_eq_dec v_eq_dec (GRes C V) hread).
  Local Notation inv_r := (rsvc_inv_read C Name V C_eq_dec name_eq_dec v_eq_dec (GRes C V) hread).
  Local Notation after_in := (rsvc_after_in C Name V C_eq_dec name_eq_dec v_eq_dec (GRes C V) hread).
  Local Notation rf_skip := (ContribConf.rf_skip C Name V C_eq_dec name_eq_dec v_eq_dec).
  Local Notation rf_comm := (ContribConf.rf_comm C Name V C_eq_dec name_eq_dec v_eq_dec).

  Lemma gh_well_behaved a t : WellBehaved (Σ := GH) a t.
  Proof. exact (rsvc_well_behaved _ _ _ _ _ _ _ hread hread_perm a t). Qed.

  Lemma ghyg_revert_after : RevAfter GH ghyg_meet.
  Proof.
    intros a b ta tb g Hab _ Hy x Hx.
    destruct a as [e|q y].
    - rewrite (inv_c e ta g Hy).
      destruct b as [e'|q y]; cbn.
      + pose proof (after_in _ e ta x Hx) as Hin.
        split; [symmetry; exact (rf_cons_in _ edec e e' x Hin) | split; [intros z; reflexivity | reflexivity]].
      + destruct Hab as [Hp Hne].
        split; [reflexivity | split; [intros z; reflexivity | rewrite (gread_other_rf e x q y Hp Hne); reflexivity]].
    - rewrite (inv_r q y ta g Hy).
      destruct b as [e'|q' y']; cbn; (split; [reflexivity | split; [intros z; reflexivity | reflexivity]]).
  Qed.

  Lemma ghyg_com : ComG GH ghyg_meet.
  Proof.
    intros a b ta tb Hab _ s.
    destruct a as [e|q x], b as [e'|q' x']; cbn in Hab |- *.
    - split; [apply perm_swap | split; reflexivity].
    - destruct Hab as [Hp Hne]; split; [reflexivity | split; [reflexivity | rewrite (gread_other_cons e s q' x' Hp Hne); reflexivity]].
    - destruct Hab as [Hp Hne]; split; [reflexivity | split; [rewrite (gread_other_cons e' s q x Hp Hne); reflexivity | reflexivity]].
    - split; [reflexivity | split; reflexivity].
  Qed.

  Theorem ghyg_hyps : ConfHyps GH ghyg_meet.
  Proof.
    split.
    - exact gh_well_behaved.
    - exact (rsvc_inverse_uniform _ _ _ _ _ _ _ hread).
    - exact (rsvc_token_irrelevant _ _ _ _ _ _ _ hread).
    - exact ghyg_revert_after.
    - exact ghyg_com.
  Qed.

  Lemma ghyg_revert_indep a b ta tb : ghyg_rev a b -> RevertIndep (Σ := GH) a ta b tb.
  Proof.
    intros Hab g Hy.
    destruct a as [e|q y].
    - rewrite (inv_c e ta g Hy).
      destruct b as [e'|q y]; cbn in Hab.
      + split.
        * intros x; cbn [run GH RSvc rrun shifted].
          rewrite (rf_skip e' e x (fun E => Hab (eq_sym E))).
          split; [reflexivity | split; [intros z; reflexivity | reflexivity]].
        * intros h x Hh; rewrite (inv_c e' tb h Hh); cbn; rewrite rf_comm; reflexivity.
      + destruct Hab as [Hp Hne]; split.
        * intros x; cbn.
          split; [reflexivity | split; [intros z; reflexivity | rewrite (gread_other_rf e x q y Hp Hne); reflexivity]].
        * intros h x Hh; rewrite (inv_r q y tb h Hh); reflexivity.
    - rewrite (inv_r q y ta g Hy); split.
      + intros x; destruct b as [e'|q' y']; cbn;
          (split; [reflexivity | split; [intros z; reflexivity | reflexivity]]).
      + intros h x _; reflexivity.
  Qed.

  Theorem ghyg_revertible : Revertible GH ghyg_rev.
  Proof.
    split; [exact gh_well_behaved|].
    intros a b ta tb Hab _; exact (ghyg_revert_indep a b ta tb Hab).
  Qed.

  (** ** Coverage from the shape of the programs, as in [Hygiene.v] *)
  Definition GReadsOwn : Prop :=
    forall c k q x, OpAt GH k (Read q x) (body GH (uprog c)) ->
      public x = false /\ provs GH (uprog c) <> [].

  Definition GContribSingle : Prop :=
    forall c k e, OpAt GH k (Contribute e) (body GH (uprog c)) -> provs GH (uprog c) <> [].

  Lemma gread_shape c k q x :
    GReadsOwn -> OpAt GH k (Read q x) (body GH (ghprog c)) ->
    q = c /\ public x = false /\ provs GH (uprog c) <> [].
  Proof.
    intros RO H; destruct (ghprog_tagged c k _ H) as [Hq (a0 & Ha0 & E)].
    destruct a0 as [[[t y] v]|q0 y]; cbn in E; [discriminate|].
    injection E as -> ->; split; [reflexivity|].
    exact (RO c k q0 y Ha0).
  Qed.

  Theorem ghyg_covers : GReadsOwn -> Covers GH ghprog ghyg_meet.
  Proof.
    intros RO k a b Hcp; destruct (copair_exempt _ _ _ _ _ Hcp) as (c & c' & Ha & Hb & Hp).
    destruct a as [e|q x], b as [e'|q' x']; cbn; try exact I.
    - destruct (gread_shape c' k q' x' RO Hb) as (-> & Hpub & Hprov).
      pose proof (proj1 (ghprog_tagged c k _ Ha)) as Ht; cbn in Ht.
      split; [exact Hpub|]; rewrite Ht; intros ->; exact (Hprov (Hp eq_refl)).
    - destruct (gread_shape c k q x RO Ha) as (-> & Hpub & Hprov).
      pose proof (proj1 (ghprog_tagged c' k _ Hb)) as Ht; cbn in Ht.
      split; [exact Hpub|]; rewrite Ht; intros E; exact (Hprov (Hp (eq_sym E))).
  Qed.

  Theorem ghyg_covers_rev : GReadsOwn -> GContribSingle -> Covers GH ghprog ghyg_rev.
  Proof.
    intros RO CSg k a b Hcp.
    pose proof (ghyg_covers RO k a b Hcp) as Hm.
    destruct (copair_exempt _ _ _ _ _ Hcp) as (c & c' & Ha & Hb & Hp).
    destruct a as [e|q x], b as [e'|q' x']; cbn in Hm |- *; try exact Hm.
    intros ->.
    destruct (ghprog_tagged c k _ Ha) as [Ht (a0 & Ha0 & Ea0)].
    destruct (ghprog_tagged c' k _ Hb) as [Ht' _]; cbn in Ht, Ht'.
    assert (c = c') by congruence; subst c'.
    destruct a0 as [e0|q0 y0]; [|cbn in Ea0; discriminate].
    exact (CSg c k e0 Ha0 (Hp (eq_sym Ht))).
  Qed.

  (** ** The summary theorem for the tagged table

      The final states agree up to permutation, so [gresolve] agrees at
      every name, public ones included, and so does [hread]. *)
  Lemma agree_gresolve l1 l2 (γ1 γ2 : @State K GH C) :
    AgreeL GH l1 l2 γ1 γ2 ->
    forall k b1 b2, binds GH γ1 k = Some b1 -> binds GH γ2 k = Some b2 ->
      Permutation (bst GH b1) (bst GH b2).
  Proof.
    intros A k b1 b2 H1 H2.
    destruct A as (_ & _ & _ & _ & _ & _ & _ & _ & St); exact (St k b1 b2 H1 H2).
  Qed.

  Theorem ghyg_confluence Kb rank Rb ins (γ1 γ2 : @State K GH C) rs1 rs2 :
    GReadsOwn -> Obligations GH ghprog Kb rank Rb -> TotalProv GH ghprog ->
    DRun K_eq_dec GH ghprog (@init K GH C) [] ins γ1 rs1 ->
    DRun K_eq_dec GH ghprog (@init K GH C) [] ins γ2 rs2 ->
    quiet K_eq_dec GH ghprog γ1 -> quiet K_eq_dec GH ghprog γ2 -> NoFailed GH γ1 -> NoFailed GH γ2 ->
    AgreeL GH (slab rs1 ins) (slab rs2 ins) γ1 γ2 /\
    forall k b1 b2, binds GH γ1 k = Some b1 -> binds GH γ2 k = Some b2 ->
      forall q x, gresolve (bst GH b1) q x = gresolve (bst GH b2) q x /\
                  hread (bst GH b1) q x = hread (bst GH b2) q x.
  Proof.
    intros RO HO HT R1 R2 Q1 Q2 N1 N2.
    pose proof (summary_confluence K_eq_dec GH ghprog ghyg_meet Kb rank Rb ins γ1 γ2 rs1 rs2
                  ghyg_hyps (ghyg_covers RO) HO HT R1 R2 Q1 Q2 N1 N2) as Ag.
    split; [exact Ag|]; intros k b1 b2 H1 H2 q x.
    pose proof (agree_gresolve _ _ γ1 γ2 Ag k b1 b2 H1 H2) as P.
    split; [apply gresolve_perm, P | apply hread_perm, P].
  Qed.

  Theorem ghyg_static Kb rank Rb ins (γ γs : @State K GH C) rs rss :
    GReadsOwn -> Obligations GH ghprog Kb rank Rb -> TotalProv GH ghprog ->
    DRun K_eq_dec GH ghprog (@init K GH C) [] ins γ rs ->
    DRun K_eq_dec GH ghprog (@init K GH C) [] (map IIns (scomps ins)) γs rss ->
    quiet K_eq_dec GH ghprog γ -> quiet K_eq_dec GH ghprog γs -> NoFailed GH γ -> NoFailed GH γs ->
    AgreeL GH (slab rs ins) (slab rss (map IIns (scomps ins))) γ γs /\
    forall k b bs, binds GH γ k = Some b -> binds GH γs k = Some bs ->
      forall q x, gresolve (bst GH b) q x = gresolve (bst GH bs) q x.
  Proof.
    intros RO HO HT R1 R2 Q1 Q2 N1 N2.
    pose proof (summary_static K_eq_dec GH ghprog ghyg_meet Kb rank Rb ins γ γs rs rss
                  ghyg_hyps (ghyg_covers RO) HO HT R1 R2 Q1 Q2 N1 N2) as Ag.
    split; [exact Ag|]; intros k b bs H1 H2 q x.
    apply gresolve_perm, (agree_gresolve _ _ γ γs Ag k b bs H1 H2).
  Qed.

  Theorem ghyg_recovery n ls (γ : @State K GH C) σ :
    GReadsOwn -> GContribSingle ->
    shadow_run K_eq_dec GH ghprog n (@init K GH C) ls (fun _ => None) = Some (γ, σ) ->
    match fibers GH γ n with Some f => is_installed GH (life GH f) = false | None => True end ->
    forall k, match binds GH γ k, σ k with
              | Some b, Some s => forall q x, gresolve (bst GH b) q x = gresolve s q x
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros RO CSg HS Hn k.
    pose proof (summary_recovery K_eq_dec GH ghprog ghyg_rev n ls γ σ
                  ghyg_revertible (ghyg_covers_rev RO CSg) HS Hn k) as H.
    destruct (binds GH γ k), (σ k); try exact H.
    intros q x; apply gresolve_perm; exact H.
  Qed.
End GHygiene.

(** ** Without the condition, a private read moves

    Name [0] is public, the others private. [q = 1] contributes at the
    private name [5] with the guard [has 0]; tag [2] then contributes at
    [0]. The read of [5] by [1] goes from absent to that entry. The
    hygienic read does not move: it does not see [0]. *)
Section PrivExample.
  Definition px_public (n : nat) : bool := Nat.eqb n 0.
  Definition px_guard (v : nat) : Guard nat := match v with 1 => GHas 0 | _ => GTrue end.
  Definition px_own : Entry nat nat nat := (1, 5, 1).
  Definition px_other : Entry nat nat nat := (2, 0, 0).

  Local Notation pgres :=
    (gresolve nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec px_public (fun _ => 0) px_guard).
  Local Notation phread :=
    (hread Nat.eq_dec nat nat Nat.eq_dec Nat.eq_dec px_public (fun _ => 0) px_guard).

  Theorem priv_needs_closed :
    pgres [px_own] 1 5 = GOk RAbsent /\
    pgres [px_other; px_own] 1 5 = GOk (ROne 1 1) /\
    phread [px_own] 1 5 = phread [px_other; px_own] 1 5.
  Proof. repeat split; vm_compute; reflexivity. Qed.
End PrivExample.
