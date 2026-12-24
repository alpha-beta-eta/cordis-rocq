(** * Hygiene for guarded contributions (docs/extensions/CONTRIB.md, the [GContrib] row after E6d)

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

    The rest is [Hygiene.v] over [GH], as the instance of its generic
    section [HygieneR] with [rd := hread]: [hread_perm] and
    [gread_other_cons] are the two facts it asks. That gives retagging
    ([ghprog]), the wider meeting relation ([ghyg_hyps],
    [ghyg_revertible]), coverage from the shape of the programs, and the
    summary corollaries, which relate the
    final states by permutation and so give agreement of [gresolve] itself,
    at every name. Recovery goes through [RecoveryAfter] on [ghyg_meet]
    ([ghyg_recovery]), so it asks [GReadsOwn] only: two fibers of one
    component may contribute the same entry ([ghyg_rev] and
    [GContribSingle], the route through [Recovery.v], are not needed).
    [GuardsOwn] is the condition on the programs: then every
    entry the tagged programs contribute keeps it ([ghprog_closed]). *)

From Stdlib Require Import RelationClasses List PeanoNat Bool Permutation.
From Cordis Require Import Prelude Service ServiceSeq Calculus Recovery Compose
  Confluence SpawnConf Dynamic Summary RecoveryAfter Listeners Contrib ContribConf ContribGuard.
From Cordis Require Import Ext.Hygiene.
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

  (** ** Reads of one's own private names *)
  Lemma onb_other e q : etag e <> q -> onb q (enode e) = false.
  Proof.
    intros Hne; destruct (onb q (enode e)) eqn:O; [|reflexivity].
    exfalso; apply Hne, (onb_enode _ _ _ _ _ q e O).
  Qed.

  Lemma own_cons_other e s q : etag e <> q -> own q (e :: s) = own q s.
  Proof. intros Hne; unfold ContribGuard.own; cbn; rewrite (onb_other e q Hne); reflexivity. Qed.

  (** A contribution under another tag does not move a private read: the
      second hypothesis of [Hygiene.HygieneR]. *)
  Lemma gread_other_cons e s q x :
    public x = false -> etag e <> q -> hread (e :: s) q x = hread s q x.
  Proof. intros Hp Hne; unfold hread; rewrite Hp, (own_cons_other e s q Hne); reflexivity. Qed.

  (** ** Retagging, as in [Hygiene.v] *)
  Definition gtagop (c : C) (a : Op GH) : Op GH := rtagop Name V c a.

  Definition gretag (c : C) (P : Prog) : Prog :=
    rretag C_eq_dec Name V name_eq_dec v_eq_dec _ hread c P.

  Context (uprog : C -> @Component K GH C).

  Definition ghprog (c : C) : @Component K GH C :=
    rhprog C_eq_dec Name V name_eq_dec v_eq_dec _ hread uprog c.

  Definition gtag_of (a : Op GH) : C := rtag_of Name V a.

  Corollary ghprog_tagged c k a :
    OpAt GH k a (body GH (ghprog c)) ->
    gtag_of a = c /\ exists a0, OpAt GH k a0 (body GH (uprog c)) /\ a = gtagop c a0.
  Proof. exact (rhprog_tagged C_eq_dec Name V name_eq_dec v_eq_dec _ hread uprog c k a). Qed.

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

  (** ** The service hypotheses, as in [Hygiene.v] *)
  Definition ghyg_meet (a b : Op GH) : Prop := rhyg_meet Name V public a b.
  Definition ghyg_rev (a b : Op GH) : Prop := rhyg_rev Name V public a b.

  Theorem ghyg_hyps : ConfHyps GH ghyg_meet.
  Proof. exact (rhyg_hyps C_eq_dec Name V name_eq_dec v_eq_dec public _ hread hread_perm gread_other_cons). Qed.

  Theorem ghyg_revertible : Revertible GH ghyg_rev.
  Proof. exact (rhyg_revertible C_eq_dec Name V name_eq_dec v_eq_dec public _ hread hread_perm gread_other_cons). Qed.

  (** ** Coverage from the shape of the programs, as in [Hygiene.v] *)
  Definition GReadsOwn : Prop := RReadsOwn C_eq_dec Name V name_eq_dec v_eq_dec public _ hread uprog.

  Definition GContribSingle : Prop := RContribSingle C_eq_dec Name V name_eq_dec v_eq_dec _ hread uprog.

  Theorem ghyg_covers : GReadsOwn -> Covers GH ghprog ghyg_meet.
  Proof. exact (rhyg_covers C_eq_dec Name V name_eq_dec v_eq_dec public _ hread uprog). Qed.

  Theorem ghyg_covers_rev : GReadsOwn -> GContribSingle -> Covers GH ghprog ghyg_rev.
  Proof. exact (rhyg_covers_rev C_eq_dec Name V name_eq_dec v_eq_dec public _ hread uprog). Qed.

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

  Theorem ghyg_confluence rank ins (γ1 γ2 : @State K GH C) rs1 rs2 :
    GReadsOwn -> RankInc GH ghprog rank ->
    DRun K_eq_dec GH ghprog (@init K GH C) [] ins γ1 rs1 ->
    DRun K_eq_dec GH ghprog (@init K GH C) [] ins γ2 rs2 ->
    quiet K_eq_dec GH ghprog γ1 -> quiet K_eq_dec GH ghprog γ2 -> NoFailed GH γ1 -> NoFailed GH γ2 ->
    AgreeL GH (slab rs1 ins) (slab rs2 ins) γ1 γ2 /\
    forall k b1 b2, binds GH γ1 k = Some b1 -> binds GH γ2 k = Some b2 ->
      forall q x, gresolve (bst GH b1) q x = gresolve (bst GH b2) q x /\
                  hread (bst GH b1) q x = hread (bst GH b2) q x.
  Proof.
    intros RO HO R1 R2 Q1 Q2 N1 N2.
    pose proof (rhyg_confluence K_eq_dec C_eq_dec Name V name_eq_dec v_eq_dec public _ hread hread_perm gread_other_cons
                  uprog rank ins γ1 γ2 rs1 rs2 RO HO R1 R2 Q1 Q2 N1 N2 : AgreeL GH _ _ γ1 γ2) as Ag.
    split; [exact Ag|]; intros k b1 b2 H1 H2 q x.
    pose proof (agree_gresolve _ _ γ1 γ2 Ag k b1 b2 H1 H2) as P.
    split; [apply gresolve_perm, P | apply hread_perm, P].
  Qed.

  Theorem ghyg_static rank ins (γ γs : @State K GH C) rs rss :
    GReadsOwn -> RankInc GH ghprog rank ->
    DRun K_eq_dec GH ghprog (@init K GH C) [] ins γ rs ->
    DRun K_eq_dec GH ghprog (@init K GH C) [] (map IIns (scomps ins)) γs rss ->
    quiet K_eq_dec GH ghprog γ -> quiet K_eq_dec GH ghprog γs -> NoFailed GH γ -> NoFailed GH γs ->
    AgreeL GH (slab rs ins) (slab rss (map IIns (scomps ins))) γ γs /\
    forall k b bs, binds GH γ k = Some b -> binds GH γs k = Some bs ->
      forall q x, gresolve (bst GH b) q x = gresolve (bst GH bs) q x.
  Proof.
    intros RO HO R1 R2 Q1 Q2 N1 N2.
    pose proof (rhyg_static K_eq_dec C_eq_dec Name V name_eq_dec v_eq_dec public _ hread hread_perm gread_other_cons
                  uprog rank ins γ γs rs rss RO HO R1 R2 Q1 Q2 N1 N2 : AgreeL GH _ _ γ γs) as Ag.
    split; [exact Ag|]; intros k b bs H1 H2 q x.
    apply gresolve_perm, (agree_gresolve _ _ γ γs Ag k b bs H1 H2).
  Qed.

  Theorem ghyg_recovery n ls (γ : @State K GH C) σ :
    GReadsOwn ->
    shadow_run K_eq_dec GH ghprog n (@init K GH C) ls (fun _ => None) = Some (γ, σ) ->
    match fibers GH γ n with Some f => is_installed GH (life GH f) = false | None => True end ->
    forall k, match binds GH γ k, σ k with
              | Some b, Some s => forall q x, gresolve (bst GH b) q x = gresolve s q x
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros RO HS Hn k.
    pose proof (rhyg_recovery K_eq_dec C_eq_dec Name V name_eq_dec v_eq_dec public _ hread hread_perm gread_other_cons
                  uprog n ls γ σ RO HS Hn k
                : match binds GH γ k, σ k with
                  | Some b, Some s => Permutation (bst GH b) s
                  | None, None => True
                  | _, _ => False
                  end) as H.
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
