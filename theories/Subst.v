(** * Substitutability (docs/properties/PROPERTIES.md, P1)

    Two catalogs [prog1] and [prog2] over the same component names are
    related row by row ([CompR]): the same dependencies, provisions and
    handlers, and bodies of the same shape whose operations are related
    ([ProgR]; no observer tells them apart when the relation is
    observational, [Pub], see [rel_indist]). Observers compare service
    states key by key: [R k] relates two states on key [k], [O k] two
    outputs of an operation on [k]. An operation pair is related on [k] ([OpR k]) when, on
    [R k]-related states, both fail or both succeed with related
    successors, related inverses and [O k]-related outputs; two
    continuations are related when they are on [O k]-related outputs.

    - [step_rel]: from related states, a label applies under [prog1]
      exactly when it applies under [prog2], and the successors are
      related ([Rel]): the same names, parents, disposal flags, lifecycle
      shapes, views and bindings (pid and owner), with service states,
      initial states and undo items related by [R] of their key. One label
      for one label: no stuttering.
    - [run_rel]: the same holds for every list of labels, from the initial
      state; so the two catalogs accept the same label lists
      ([run_same_labels]), are quiet at once ([rel_quiet]), settle at once
      ([rel_settled]) and fail at once ([rel_nofailed]).
    - [subst_one]: replacing one row by a related one, when every other
      row is related to itself. Touching public keys only ([Pub]: [R k]
      reflexive, related outputs equal, every operation related to
      itself) is one way to be ([compr_refl]), not the only one: a row
      may touch a key outside [Pub] when it treats the difference of the
      two sides parametrically ([CounterSelf.counter_self] in Examples/SubstHandle.v).
      On a key outside [Pub] the two sides may keep different
      representations, say handles offset by a constant
      (Examples/SubstHandle.v), Mitchell's representation independence.
    - [subst_midrun]: switching the row in the middle of a run.
    - [rel_indist]: on a public key, related states are indistinguishable
      to every observer.
    - [subst_one_uniform], [subst_one_wb]: the first version, one relation
      for every key and equal outputs; [subst_one_wb] asks only the
      operations the unchanged rows use to be well behaved
      ([progr_wb_used]), the replaced row none.

    Programs of different shapes (one operation split into two, say) are
    out of scope: the correspondence is one step for one step, so names
    are drawn in the same order on both sides and need no renaming. *)

From Stdlib Require Import List PeanoNat Bool RelationClasses.
From Cordis Require Import Prelude Service Calculus.
From Cordis Require Progress Confluence Observe Recovery.
Import ListNotations.

Section Subst.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type}.
  Context (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop).

  Local Notation S := (St Σ).
  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Life := (@Life K Σ C).
  Local Notation Prog := (@Prog K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation Binding := (@Binding Σ).
  Local Notation Component := (@Component K Σ C).
  Local Notation Label := (@Label C).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation inilog := (inilog Σ).
  Local Notation comp := (comp Σ).
  Local Notation parent := (parent Σ).
  Local Notation disposed := (disposed Σ).
  Local Notation life := (life Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation bst := (bst Σ).
  Local Notation deps := (deps Σ).
  Local Notation provs := (provs Σ).
  Local Notation body := (body Σ).
  Local Notation reacts := (reacts Σ).

  (** ** Related operations, programs and components *)
  Definition FunR (k : K) (g1 g2 : S -> S) : Prop :=
    forall s1 s2, R k s1 s2 -> R k (g1 s1) (g2 s2).

  Definition OpR (k : K) (a1 a2 : Op Σ) : Prop :=
    forall t s1 s2, R k s1 s2 ->
      match run a1 t s1, run a2 t s2 with
      | None, None => True
      | Some (x1, g1, o1), Some (x2, g2, o2) => R k x1 x2 /\ FunR k g1 g2 /\ O k o1 o2
      | _, _ => False
      end.

  Inductive ProgR : Prog -> Prog -> Prop :=
  | PR_Done : ProgR PDone PDone
  | PR_Fail : ProgR PFail PFail
  | PR_Op k a1 a2 κ1 κ2 :
      OpR k a1 a2 -> (forall o1 o2, O k o1 o2 -> ProgR (κ1 o1) (κ2 o2)) ->
      ProgR (POp k a1 κ1) (POp k a2 κ2)
  | PR_Provide k s1 s2 P1 P2 :
      R k s1 s2 -> ProgR P1 P2 -> ProgR (PProvide k s1 P1) (PProvide k s2 P2)
  | PR_Spawn c P1 P2 : ProgR P1 P2 -> ProgR (PSpawn c P1) (PSpawn c P2).

  Definition CompR (c1 c2 : Component) : Prop :=
    deps c1 = deps c2 /\ provs c1 = provs c2 /\ reacts c1 = reacts c2 /\
    ProgR (body c1) (body c2).

  (** ** Related states *)
  Definition UndoR (u1 u2 : Undo) : Prop :=
    match u1, u2 with
    | UOp _ k1 p1 t1 g1, UOp _ k2 p2 t2 g2 => k1 = k2 /\ p1 = p2 /\ t1 = t2 /\ FunR k1 g1 g2
    | UProv _ k1 p1, UProv _ k2 p2 => k1 = k2 /\ p1 = p2
    | USpawn _ m1, USpawn _ m2 => m1 = m2
    | _, _ => False
    end.

  Definition LifeR (l1 l2 : Life) : Prop :=
    match l1, l2 with
    | Inactive _ z1, Inactive _ z2 => z1 = z2
    | Loading _ P1 a1 w1, Loading _ P2 a2 w2 => ProgR P1 P2 /\ Forall2 UndoR a1 a2 /\ w1 = w2
    | Active _ a1 w1, Active _ a2 w2 => Forall2 UndoR a1 a2 /\ w1 = w2
    | Unloading _ a1 w1 z1, Unloading _ a2 w2 z2 => Forall2 UndoR a1 a2 /\ w1 = w2 /\ z1 = z2
    | _, _ => False
    end.

  Definition FibR (f1 f2 : Fiber) : Prop :=
    comp f1 = comp f2 /\ parent f1 = parent f2 /\ disposed f1 = disposed f2 /\
    LifeR (life f1) (life f2).

  Definition BindR (k : K) (b1 b2 : Binding) : Prop :=
    pid b1 = pid b2 /\ owner b1 = owner b2 /\ R k (bst b1) (bst b2).

  (** [inilog] is indexed by pid, which does not name its key; an initial
      state is related under the relation of some key. *)
  Definition IniR (s1 s2 : S) : Prop := exists k, R k s1 s2.

  Definition optR {A : Type} (P : A -> A -> Prop) (x y : option A) : Prop :=
    match x, y with
    | Some a, Some b => P a b
    | None, None => True
    | _, _ => False
    end.

  (** [oplog] is left out: it records which operation ran, and the two
      sides run different ones. *)
  Record Rel (γ1 γ2 : State) : Prop := {
    r_next : next γ1 = next γ2;
    r_fib : forall n, optR FibR (fibers γ1 n) (fibers γ2 n);
    r_bind : forall k, optR (BindR k) (binds γ1 k) (binds γ2 k);
    r_ini : forall p, optR IniR (inilog γ1 p) (inilog γ2 p)
  }.

  Lemma rel_init : Rel (@init K Σ C) (@init K Σ C).
  Proof. split; intros; cbn; auto. Qed.

  (** ** Derived notions agree on related states *)
  Lemma existsb_ext' {A : Type} (f g : A -> bool) l :
    (forall x, In x l -> f x = g x) -> existsb f l = existsb g l.
  Proof.
    induction l as [|x l IH]; intros H; cbn; [reflexivity|].
    rewrite (H x (or_introl eq_refl)), IH; [reflexivity|].
    intros y Hy; exact (H y (or_intror Hy)).
  Qed.

  Section Derived.
    Context (γ1 γ2 : State) (H : Rel γ1 γ2).

    Lemma names_rel : names Σ γ1 = names Σ γ2.
    Proof. unfold names; rewrite (r_next _ _ H); reflexivity. Qed.

    Lemma visible_rel k : visible Σ γ1 k = visible Σ γ2 k.
    Proof.
      unfold visible; pose proof (r_bind _ _ H k) as Hb.
      destruct (binds γ1 k) as [b1|], (binds γ2 k) as [b2|]; cbn in Hb; try contradiction; [|reflexivity].
      destruct Hb as (Hp & Ho & _); rewrite Hp, Ho.
      pose proof (r_fib _ _ H (owner b2)) as Hf.
      destruct (fibers γ1 (owner b2)) as [f1|], (fibers γ2 (owner b2)) as [f2|]; cbn in Hf;
        try contradiction; [|reflexivity].
      destruct Hf as (_ & _ & _ & Hl).
      destruct (life f1), (life f2); cbn in Hl; try contradiction; reflexivity.
    Qed.

    Lemma resolve_rel ks : resolve Σ γ1 ks = resolve Σ γ2 ks.
    Proof.
      induction ks as [|k ks IH]; cbn; [reflexivity|].
      rewrite visible_rel, IH; reflexivity.
    Qed.

    Lemma view_of_rel l1 l2 : LifeR l1 l2 -> view_of Σ l1 = view_of Σ l2.
    Proof.
      destruct l1, l2; cbn; intros Hl; try contradiction; try reflexivity; tauto.
    Qed.

    Lemma installed_rel l1 l2 : LifeR l1 l2 -> is_installed Σ l1 = is_installed Σ l2.
    Proof. destruct l1, l2; cbn; intros Hl; try contradiction; reflexivity. Qed.

    Lemma resolves_rel m p : resolves Σ γ1 m p = resolves Σ γ2 m p.
    Proof.
      unfold resolves; pose proof (r_fib _ _ H m) as Hf.
      destruct (fibers γ1 m) as [f1|], (fibers γ2 m) as [f2|]; cbn in Hf; try contradiction; [|reflexivity].
      destruct Hf as (_ & _ & _ & Hl).
      rewrite (installed_rel _ _ Hl), (view_of_rel _ _ Hl); reflexivity.
    Qed.

    Lemma relied_rel n p : relied Σ γ1 n p = relied Σ γ2 n p.
    Proof.
      unfold relied; rewrite names_rel; apply existsb_ext'; intros m _.
      rewrite resolves_rel; reflexivity.
    Qed.

    Lemma held_rel n a1 a2 : Forall2 UndoR a1 a2 -> held Σ γ1 n a1 = held Σ γ2 n a2.
    Proof.
      unfold held; induction 1 as [|u1 u2 a1 a2 Hu _ IH]; cbn; [reflexivity|].
      rewrite IH; destruct u1, u2; cbn in Hu; try contradiction; try reflexivity.
      destruct Hu as [-> ->]; rewrite relied_rel; reflexivity.
    Qed.

    Lemma has_child_rel n : has_child Σ γ1 n = has_child Σ γ2 n.
    Proof.
      unfold has_child; rewrite names_rel; apply existsb_ext'; intros m _.
      pose proof (r_fib _ _ H m) as Hf.
      destruct (fibers γ1 m) as [f1|], (fibers γ2 m) as [f2|]; cbn in Hf; try contradiction; [|reflexivity].
      destruct Hf as (_ & Hp & _); rewrite Hp; reflexivity.
    Qed.

    Context (prog1 prog2 : C -> Component) (Hcat : forall c, CompR (prog1 c) (prog2 c)).

    Lemma target_rel n : target Σ prog1 γ1 n = target Σ prog2 γ2 n.
    Proof.
      unfold target; pose proof (r_fib _ _ H n) as Hf.
      destruct (fibers γ1 n) as [f1|], (fibers γ2 n) as [f2|]; cbn in Hf; try contradiction; [|reflexivity].
      destruct Hf as (Hc & _ & Hd & _); rewrite Hc, Hd.
      destruct (Hcat (comp f2)) as (Hdeps & _); rewrite Hdeps, resolve_rel; reflexivity.
    Qed.

    Lemma target_is_rel n w : target_is K_eq_dec Σ prog1 γ1 n w = target_is K_eq_dec Σ prog2 γ2 n w.
    Proof. unfold target_is; rewrite target_rel; reflexivity. Qed.

    Lemma conflict_rel c : conflict K_eq_dec Σ prog1 γ1 c = conflict K_eq_dec Σ prog2 γ2 c.
    Proof.
      unfold conflict; rewrite names_rel; apply existsb_ext'; intros m _.
      pose proof (r_fib _ _ H m) as Hf.
      destruct (fibers γ1 m) as [f1|], (fibers γ2 m) as [f2|]; cbn in Hf; try contradiction; [|reflexivity].
      destruct Hf as (Hc & _); rewrite Hc.
      destruct (Hcat c) as (_ & Hp1 & _), (Hcat (comp f2)) as (_ & Hp2 & _).
      rewrite Hp1, Hp2; reflexivity.
    Qed.
  End Derived.
  (** ** State updates keep the relation *)
  Section Updates.
    Context (γ1 γ2 : State) (H : Rel γ1 γ2).

    Lemma rel_bump : Rel (bump Σ γ1) (bump Σ γ2).
    Proof. destruct H; split; cbn; auto. Qed.

    Lemma rel_log_op t1 t2 a1 a2 : Rel (log_op Σ γ1 t1 a1) (log_op Σ γ2 t2 a2).
    Proof. destruct H; split; cbn; auto. Qed.

    Lemma rel_log_ini p k s1 s2 : R k s1 s2 -> Rel (log_ini Σ γ1 p s1) (log_ini Σ γ2 p s2).
    Proof.
      intros Hs; destruct H; split; cbn; auto.
      intros q; destruct (Nat.eqb q p); cbn; auto; exists k; exact Hs.
    Qed.

    Lemma rel_with_binds k o1 o2 : optR (BindR k) o1 o2 ->
      Rel (with_binds Σ γ1 (bupd K_eq_dec Σ (binds γ1) k o1))
          (with_binds Σ γ2 (bupd K_eq_dec Σ (binds γ2) k o2)).
    Proof.
      intros Ho; destruct H; split; cbn; auto.
      intros k'; unfold bupd; destruct (keqb K_eq_dec k' k) eqn:E; auto.
      unfold keqb in E; destruct (K_eq_dec k' k) as [->|]; [exact Ho | discriminate].
    Qed.

    Lemma rel_with_fibers n o1 o2 : optR FibR o1 o2 ->
      Rel (with_fibers Σ γ1 (fupd Σ (fibers γ1) n o1))
          (with_fibers Σ γ2 (fupd Σ (fibers γ2) n o2)).
    Proof.
      intros Ho; destruct H; split; cbn; auto.
      intros m; unfold fupd; destruct (Nat.eqb m n); auto.
    Qed.

    Lemma rel_set_fiber n f1 f2 : FibR f1 f2 -> Rel (set_fiber Σ γ1 n f1) (set_fiber Σ γ2 n f2).
    Proof. intros Hf; apply rel_with_fibers; exact Hf. Qed.

    Lemma rel_set_life n f1 f2 l1 l2 :
      comp f1 = comp f2 -> parent f1 = parent f2 -> disposed f1 = disposed f2 -> LifeR l1 l2 ->
      Rel (set_life Σ γ1 n f1 l1) (set_life Σ γ2 n f2 l2).
    Proof. intros Hc Hp Hd Hl; apply rel_set_fiber; repeat split; cbn; auto. Qed.
  End Updates.

  Section Steps.
    Context (prog1 prog2 : C -> Component) (Hcat : forall c, CompR (prog1 c) (prog2 c)).

    Lemma load_step_rel γ1 γ2 n f1 f2 P1 P2 a1 a2 w :
      Rel γ1 γ2 -> FibR f1 f2 -> ProgR P1 P2 -> Forall2 UndoR a1 a2 ->
      Rel (load_step K_eq_dec Σ prog1 γ1 n f1 P1 a1 w) (load_step K_eq_dec Σ prog2 γ2 n f2 P2 a2 w).
    Proof.
      intros H Hf HP Ha; destruct Hf as (Hc & Hp & Hd & _).
      assert (Fail : forall z, Rel (set_life Σ γ1 n f1 (Unloading Σ a1 w (Some z)))
                                   (set_life Σ γ2 n f2 (Unloading Σ a2 w (Some z)))).
      { intros z; apply rel_set_life; auto; cbn; auto. }
      destruct HP as [| |k b1 b2 κ1 κ2 Hop Hκ|k s1 s2 Q1 Q2 Hs HQ|c Q1 Q2 HQ]; cbn [load_step].
      - apply rel_set_life; auto; cbn; auto.
      - apply Fail.
      - rewrite Hc; destruct (Hcat (comp f2)) as (Hdeps & _); rewrite Hdeps.
        pose proof (r_bind _ _ H k) as Hb.
        destruct (binds γ1 k) as [c1|], (binds γ2 k) as [c2|]; cbn in Hb; try contradiction.
        2: destruct (kmem K_eq_dec k (deps (prog2 (comp f2)))); [destruct (lookup_view K_eq_dec k w)|]; apply Fail.
        destruct Hb as (Hpid & Hown & Hst); rewrite Hpid, Hown.
        destruct (if kmem K_eq_dec k (deps (prog2 (comp f2))) then lookup_view K_eq_dec k w
                  else if Nat.eqb (owner c2) n then Some (pid c2) else None) as [p|]; [|apply Fail].
        destruct (Nat.eqb (pid c2) p); [|apply Fail].
        rewrite (r_next _ _ H).
        pose proof (Hop (next γ2) _ _ Hst) as Hr.
        destruct (run b1 (next γ2) (bst c1)) as [[[x1 g1] o1]|],
                 (run b2 (next γ2) (bst c2)) as [[[x2 g2] o2]|]; try contradiction.
        + destruct Hr as (Hx & Hg & Ho).
          apply rel_set_life; auto.
          * apply rel_bump; apply rel_log_op; apply rel_with_binds; [exact H | cbn; repeat split; auto].
          * cbn; repeat split; [exact (Hκ _ _ Ho) | constructor; [cbn; repeat split; auto | exact Ha]].
        + apply rel_set_life; auto; [apply rel_bump; exact H | cbn; auto].
      - rewrite Hc; destruct (Hcat (comp f2)) as (_ & Hprovs & _); rewrite Hprovs.
        destruct (kmem K_eq_dec k (provs (prog2 (comp f2)))); [|apply Fail].
        pose proof (r_bind _ _ H k) as Hb.
        destruct (binds γ1 k) as [c1|], (binds γ2 k) as [c2|]; cbn in Hb; try contradiction; [apply Fail|].
        rewrite (r_next _ _ H).
        apply rel_set_life; auto.
        + apply rel_bump; refine (rel_log_ini _ _ _ _ k _ _ Hs); apply rel_with_binds; auto; cbn; repeat split; auto.
        + cbn; repeat split; auto; constructor; [cbn; repeat split; auto | exact Ha].
      - rewrite (conflict_rel _ _ H _ _ Hcat c).
        destruct (conflict K_eq_dec Σ prog2 γ2 c); [apply Fail|].
        rewrite (r_next _ _ H).
        apply rel_set_life; auto.
        + apply rel_bump; apply rel_with_fibers; [exact H | cbn; repeat split; auto].
        + cbn; repeat split; auto; constructor; [cbn; repeat split; auto | exact Ha].
    Qed.

    Lemma undo_step_rel γ1 γ2 n f1 f2 u1 u2 a1 a2 w z :
      Rel γ1 γ2 -> FibR f1 f2 -> UndoR u1 u2 -> Forall2 UndoR a1 a2 ->
      optR Rel (undo_step K_eq_dec Σ γ1 n f1 u1 a1 w z) (undo_step K_eq_dec Σ γ2 n f2 u2 a2 w z).
    Proof.
      intros H Hf Hu Ha; destruct Hf as (Hc & Hp & Hd & _).
      assert (Cont : forall γ1' γ2', Rel γ1' γ2' ->
                Rel (set_life Σ γ1' n f1 (Unloading Σ a1 w z)) (set_life Σ γ2' n f2 (Unloading Σ a2 w z))).
      { intros γ1' γ2' H'; apply rel_set_life; auto; cbn; auto. }
      destruct u1 as [k p t g1|k p|m], u2 as [k' p' t' g2|k' p'|m']; cbn in Hu; try contradiction; cbn [undo_step].
      - destruct Hu as (<- & <- & <- & Hg).
        pose proof (r_bind _ _ H k) as Hb.
        destruct (binds γ1 k) as [c1|], (binds γ2 k) as [c2|]; cbn in Hb; try contradiction; [|cbn; apply Cont; exact H].
        destruct Hb as (Hpid & Hown & Hst); rewrite Hpid.
        destruct (Nat.eqb (pid c2) p); cbn; apply Cont; auto.
        rewrite Hown; apply rel_with_binds; auto; cbn; repeat split; auto; apply Hg; exact Hst.
      - destruct Hu as (<- & <-); rewrite (relied_rel _ _ H).
        destruct (relied Σ γ2 n p); [cbn; auto|].
        pose proof (r_bind _ _ H k) as Hb.
        destruct (binds γ1 k) as [c1|], (binds γ2 k) as [c2|]; cbn in Hb; try contradiction; [|cbn; apply Cont; exact H].
        destruct Hb as (Hpid & _); rewrite Hpid.
        destruct (Nat.eqb (pid c2) p); cbn; apply Cont; auto.
        apply rel_with_binds; auto; cbn; repeat split; auto.
      - subst m'; pose proof (r_fib _ _ H m) as Hm.
        destruct (fibers γ1 m), (fibers γ2 m); cbn in Hm; try contradiction; cbn; auto.
    Qed.
  End Steps.

  Ltac red_ := cbn beta iota delta [optR LifeR UndoR].
  Ltac red_in H := cbn beta iota delta [optR LifeR UndoR] in H.

  Section Step.
    Context (prog1 prog2 : C -> Component) (Hcat : forall c, CompR (prog1 c) (prog2 c)).

    Lemma may_step_rel γ1 γ2 n P1 P2 w : Rel γ1 γ2 -> ProgR P1 P2 ->
      may_step K_eq_dec Σ prog1 γ1 n P1 w = may_step K_eq_dec Σ prog2 γ2 n P2 w.
    Proof.
      intros H HP; destruct HP; cbn [may_step]; try reflexivity.
      exact (target_is_rel _ _ H _ _ Hcat n w).
    Qed.

    (** One label for one label. *)
    Theorem step_rel γ1 γ2 ℓ : Rel γ1 γ2 ->
      optR Rel (step K_eq_dec Σ prog1 γ1 ℓ) (step K_eq_dec Σ prog2 γ2 ℓ).
    Proof.
      intros H.
      destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [step].
      1: { rewrite (conflict_rel _ _ H _ _ Hcat c).
           destruct (conflict K_eq_dec Σ prog2 γ2 c); red_; [exact I|].
           rewrite (r_next _ _ H); apply rel_bump; apply rel_with_fibers; [exact H | red_; repeat split; auto]. }
      all: pose proof (r_fib _ _ H n) as Hf.
      all: destruct (fibers γ1 n) as [f1|], (fibers γ2 n) as [f2|]; red_in Hf; try contradiction; red_; auto.
      all: pose proof Hf as Hf'; destruct Hf as (Hc & Hp & Hd & Hl).
      (* ODispose *)
      1: { apply rel_set_fiber; [exact H|]; repeat split; cbn; auto. }
      (* ORestart is last; handle the others by the life of the fiber *)
      11: { rewrite Hd; destruct (disposed f2) eqn:E2; red_; auto.
            destruct (life f1) as [z1|P1 a1 w1|a1 w1|a1 w1 z1], (life f2) as [z2|P2 a2 w2|a2 w2|a2 w2 z2];
              red_in Hl; try contradiction; red_; auto;
              apply rel_set_life; try congruence; red_; intuition. }
      all: destruct (life f1) as [z1|P1 a1 w1|a1 w1|a1 w1 z1], (life f2) as [z2|P2 a2 w2|a2 w2|a2 w2 z2];
             red_in Hl; try contradiction; red_; auto.
      - (* OReset *)
        subst z2; destruct z1; red_; auto; apply rel_set_life; auto; red_; auto.
      - (* LBegin *)
        subst z2; rewrite (target_rel _ _ H _ _ Hcat n).
        destruct z1; red_; auto.
        destruct (target Σ prog2 γ2 n) as [w|]; red_; auto.
        apply rel_set_life; auto; red_; repeat split; auto.
        rewrite Hc; destruct (Hcat (comp f2)) as (_ & _ & _ & Hb); exact Hb.
      - (* LStep *)
        destruct Hl as (HP & Ha & <-); rewrite (may_step_rel _ _ _ _ _ _ H HP).
        destruct (may_step K_eq_dec Σ prog2 γ2 n P2 w1); red_; auto.
        apply load_step_rel; auto.
      - (* LDivert *)
        destruct Hl as (HP & Ha & <-); rewrite (target_is_rel _ _ H _ _ Hcat n w1).
        destruct (target_is K_eq_dec Σ prog2 γ2 n w1); red_; auto.
        apply rel_set_life; auto; red_; auto.
      - (* LLeave *)
        destruct Hl as (Ha & <-); rewrite (target_is_rel _ _ H _ _ Hcat n w1).
        destruct (target_is K_eq_dec Σ prog2 γ2 n w1); red_; auto.
        apply rel_set_life; auto; red_; auto.
      - (* LUndo *)
        destruct Hl as (Ha & <- & <-).
        destruct Ha as [|u1 u2 a1 a2 Hu Ha]; red_; auto.
        rewrite (held_rel _ _ H n (u1 :: a1) (u2 :: a2) (Forall2_cons _ _ Hu Ha)).
        destruct (held Σ γ2 n (u2 :: a2)); red_; auto.
        apply undo_step_rel; auto.
      - (* LRetireChild *)
        destruct Hl as (Ha & <- & <-).
        destruct Ha as [|u1 u2 a1 a2 Hu Ha]; red_; auto.
        destruct u1 as [k p t g1|k p|m], u2 as [k' p' t' g2|k' p'|m']; red_in Hu; try contradiction; red_; auto.
        subst m'; pose proof (r_fib _ _ H m) as Hm.
        destruct (fibers γ1 m) as [g1|], (fibers γ2 m) as [g2|]; red_in Hm; try contradiction; red_; auto.
        destruct Hm as (Hmc & Hmp & Hmd & Hml).
        rewrite (held_rel _ _ H n (USpawn Σ m :: a1) (USpawn Σ m :: a2) (Forall2_cons (R := UndoR) (USpawn Σ m) (USpawn Σ m) (eq_refl m) Ha)), Hmd.
        destruct (held Σ γ2 n (USpawn Σ m :: a2) || disposed g2); red_; auto.
        apply rel_set_fiber; [exact H|]; repeat split; cbn; auto.
      - (* LUnloaded *)
        destruct Hl as (Ha & <- & <-).
        destruct Ha; red_; auto.
        apply rel_set_life; auto; red_; auto.
      - (* LRemove *)
        rewrite Hd, (has_child_rel _ _ H n).
        destruct (disposed f2 && negb (has_child Σ γ2 n)); red_; auto.
        apply rel_with_fibers; [exact H | red_; exact I].
      - (* OReact *)
        destruct Hl as (Ha & <-).
        rewrite Hc; destruct (Hcat (comp f2)) as (_ & _ & Hr & _); rewrite Hr.
        destruct (nth_error (reacts (prog2 (comp f2))) i) as [c|]; red_; auto.
        rewrite Hd, (conflict_rel _ _ H _ _ Hcat c).
        destruct (disposed f2 || conflict K_eq_dec Σ prog2 γ2 c); red_; auto.
        rewrite (r_next _ _ H).
        apply rel_set_life; auto.
        + apply rel_bump; apply rel_with_fibers; [exact H | red_; repeat split; auto].
        + red_; split; auto; constructor; [red_; reflexivity | exact Ha].
    Qed.
  End Step.

  (** ** Executions *)
  Section Run.
    Context (prog1 prog2 : C -> Component) (Hcat : forall c, CompR (prog1 c) (prog2 c)).

    Theorem run_rel γ1 γ2 ls : Rel γ1 γ2 ->
      optR Rel (run_labels K_eq_dec Σ prog1 γ1 ls) (run_labels K_eq_dec Σ prog2 γ2 ls).
    Proof.
      revert γ1 γ2; induction ls as [|ℓ ls IH]; intros γ1 γ2 H; cbn [run_labels]; [exact H|].
      pose proof (step_rel _ _ Hcat γ1 γ2 ℓ H) as Hs.
      destruct (step K_eq_dec Σ prog1 γ1 ℓ) as [γ1'|], (step K_eq_dec Σ prog2 γ2 ℓ) as [γ2'|];
        red_in Hs; try contradiction; [exact (IH _ _ Hs) | exact I].
    Qed.

    (** From the initial state, the two catalogs admit the same label
        lists, and reach related states. *)
    Corollary run_init ls :
      optR Rel (run_labels K_eq_dec Σ prog1 (@init K Σ C) ls) (run_labels K_eq_dec Σ prog2 (@init K Σ C) ls).
    Proof. exact (run_rel _ _ ls rel_init). Qed.

    Corollary run_same_labels ls :
      run_labels K_eq_dec Σ prog1 (@init K Σ C) ls = None <->
      run_labels K_eq_dec Σ prog2 (@init K Σ C) ls = None.
    Proof.
      pose proof (run_init ls) as H.
      destruct (run_labels K_eq_dec Σ prog1 (@init K Σ C) ls),
               (run_labels K_eq_dec Σ prog2 (@init K Σ C) ls); red_in H; try contradiction;
        split; intros; congruence.
    Qed.

    Section Obs.
      Context (γ1 γ2 : State) (H : Rel γ1 γ2).

      Lemma rel_quiet : quiet K_eq_dec Σ prog1 γ1 <-> quiet K_eq_dec Σ prog2 γ2.
      Proof.
        split; intros Q n ℓ Hin; pose proof (step_rel _ _ Hcat γ1 γ2 ℓ H) as Hs; pose proof (Q n ℓ Hin) as E.
        - rewrite E in Hs; destruct (step K_eq_dec Σ prog2 γ2 ℓ); red_in Hs; [contradiction | reflexivity].
        - rewrite E in Hs; destruct (step K_eq_dec Σ prog1 γ1 ℓ); red_in Hs; [contradiction | reflexivity].
      Qed.

      Lemma rel_settled : Progress.settled Σ prog1 γ1 <-> Progress.settled Σ prog2 γ2.
      Proof.
        unfold Progress.settled, Progress.settled_fiber.
        split; intros Hs n f Hn; pose proof (r_fib _ _ H n) as Hf; rewrite Hn in Hf.
        - destruct (fibers γ1 n) as [f1|] eqn:E; red_in Hf; try contradiction.
          specialize (Hs n f1 E); destruct Hf as (_ & _ & Hd & Hl).
          rewrite <- (target_rel _ _ H _ _ Hcat n), <- Hd.
          destruct (life f1) as [[e|]|P1 a1 w1|a1 w1|a1 w1 z1], (life f) as [[e'|]|P2 a2 w2|a2 w2|a2 w2 z2];
            red_in Hl; try contradiction; try discriminate; intuition congruence.
        - destruct (fibers γ2 n) as [f2|] eqn:E; red_in Hf; try contradiction.
          specialize (Hs n f2 E); destruct Hf as (_ & _ & Hd & Hl).
          rewrite (target_rel _ _ H _ _ Hcat n), Hd.
          destruct (life f) as [[e|]|P1 a1 w1|a1 w1|a1 w1 z1], (life f2) as [[e'|]|P2 a2 w2|a2 w2|a2 w2 z2];
            red_in Hl; try contradiction; try discriminate; intuition congruence.
      Qed.
    End Obs.

    Lemma rel_nofailed γ1 γ2 : Rel γ1 γ2 -> Confluence.NoFailed Σ γ1 <-> Confluence.NoFailed Σ γ2.
    Proof.
      intros H; unfold Confluence.NoFailed.
      split; intros Hn n f e Hf E; pose proof (r_fib _ _ H n) as Hr; rewrite Hf in Hr.
      - destruct (fibers γ1 n) as [f1|] eqn:E1; red_in Hr; try contradiction.
        destruct Hr as (_ & _ & _ & Hl); apply (Hn n f1 e E1).
        rewrite E in Hl; destruct (life f1); red_in Hl; try contradiction; congruence.
      - destruct (fibers γ2 n) as [f2|] eqn:E2; red_in Hr; try contradiction.
        destruct Hr as (_ & _ & _ & Hl); apply (Hn n f2 e E2).
        rewrite E in Hl; destruct (life f2); red_in Hl; try contradiction; congruence.
    Qed.
  End Run.

  (** ** Unchanged rows, and the observers' relation

      A key is public ([Pub]) when its relation is reflexive, related
      outputs are equal, and every operation is related to itself: then a
      program that only touches public keys is related to itself, whatever
      it does with the outputs. Keys outside [Pub] are where the two sides
      may differ in representation (a private store, handles); a row that
      is not replaced and touches them must still be related to itself,
      which [subst_one] asks directly. *)
  Definition Pub (k : K) : Prop :=
    (forall s, R k s s) /\ (forall o1 o2, O k o1 o2 -> o1 = o2) /\ (forall a, OpR k a a).

  Inductive OnKeys (Q : K -> Prop) : Prog -> Prop :=
  | OK_Done : OnKeys Q PDone
  | OK_Fail : OnKeys Q PFail
  | OK_Op k a κ : Q k -> (forall o, OnKeys Q (κ o)) -> OnKeys Q (POp k a κ)
  | OK_Provide k s P : Q k -> OnKeys Q P -> OnKeys Q (PProvide k s P)
  | OK_Spawn c P : OnKeys Q P -> OnKeys Q (PSpawn c P).

  Lemma progr_refl P : OnKeys Pub P -> ProgR P P.
  Proof.
    induction 1 as [| |k a κ Hk _ IH|k s P Hk _ IH|c P _ IH]; constructor; auto.
    - apply Hk.
    - intros o1 o2 Ho; destruct Hk as (_ & Heq & _); rewrite <- (Heq _ _ Ho); apply IH.
    - apply Hk.
  Qed.

  Lemma compr_refl c : OnKeys Pub (body c) -> CompR c c.
  Proof. intros H; repeat split; apply progr_refl, H. Qed.

  (** Replacing the row of [c0] by a related component, when the other
      rows are related to themselves (touching public keys only is
      enough: [compr_refl]). *)
  Theorem subst_one (C_eq_dec : forall x y : C, {x = y} + {x <> y}) (prog : C -> Component) c0 c' :
    (forall c, c <> c0 -> CompR (prog c) (prog c)) ->
    CompR (prog c0) c' ->
    let prog' := fun c => if C_eq_dec c c0 then c' else prog c in
    forall ls, optR Rel (run_labels K_eq_dec Σ prog (@init K Σ C) ls)
                        (run_labels K_eq_dec Σ prog' (@init K Σ C) ls).
  Proof.
    intros Ho Hc prog' ls; apply run_init.
    intros c; unfold prog'; destruct (C_eq_dec c c0) as [->|Hne]; [exact Hc | exact (Ho c Hne)].
  Qed.

  (** Every reachable state of a catalog related to itself is related to
      itself: the undo functions it holds were all produced by operations,
      which respect [R]. *)
  Lemma rel_reachable (prog : C -> Component) (Hself : forall c, CompR (prog c) (prog c)) ls γ :
    run_labels K_eq_dec Σ prog (@init K Σ C) ls = Some γ -> Rel γ γ.
  Proof.
    intros H; pose proof (run_init prog prog Hself ls) as Hr.
    rewrite H in Hr; exact Hr.
  Qed.

  Lemma run_labels_app (prog : C -> Component) γ ls1 ls2 :
    run_labels K_eq_dec Σ prog γ (ls1 ++ ls2) =
    match run_labels K_eq_dec Σ prog γ ls1 with
    | Some γ' => run_labels K_eq_dec Σ prog γ' ls2
    | None => None
    end.
  Proof.
    revert γ; induction ls1 as [|ℓ ls1 IH]; intros γ; cbn; [reflexivity|].
    destruct (step K_eq_dec Σ prog γ ℓ); [apply IH | reflexivity].
  Qed.

  (** Swapping a row in the middle of a run (kGraft's lazy switch):
      after any history under [prog], continuing under [prog'] gives
      states related to continuing under [prog]. Episodes in flight finish
      their old continuation; new episodes start the new body. This
      generalises [CatalogExtension.catalog_switch], whose rows must
      agree. The old catalog must be related to itself: a switch of
      representation (a key outside [Pub]) in mid-run needs a migration of
      the state already there, which Migrate.v adds ([migrate_midrun]). *)
  Theorem subst_midrun (prog prog' : C -> Component)
      (Hself : forall c, CompR (prog c) (prog c)) (Hc : forall c, CompR (prog c) (prog' c))
      ls1 ls2 γ :
    run_labels K_eq_dec Σ prog (@init K Σ C) ls1 = Some γ ->
    optR Rel (run_labels K_eq_dec Σ prog (@init K Σ C) (ls1 ++ ls2))
             (run_labels K_eq_dec Σ prog' γ ls2).
  Proof.
    intros H; rewrite run_labels_app, H.
    exact (run_rel prog prog' Hc γ γ ls2 (rel_reachable prog Hself ls1 γ H)).
  Qed.

  (** On a public key, states related by [R] are indistinguishable to
      every observer ([Observe.Indist]). *)
  Lemma opr_admissible k : Pub k -> @Observe.Admissible Σ (R k).
  Proof.
    intros (Hrefl & Heq & Hops); split.
    - intros a t s s' Hs; pose proof (Hops a t s s' Hs) as Ha.
      destruct (run a t s) as [[[x g] o]|], (run a t s') as [[[x' g'] o']|]; try contradiction; [|exact I].
      destruct Ha as (Hx & _ & Ho); split; [exact Hx | exact (Heq _ _ Ho)].
    - intros a t g (s0 & s0' & o & Hr) s s' Hs.
      pose proof (Hops a t s0 s0 (Hrefl s0)) as Ha; rewrite Hr in Ha; cbn beta iota in Ha.
      destruct Ha as (_ & Hg & _); exact (Hg s s' Hs).
  Qed.

  Corollary rel_indist γ1 γ2 k b1 b2 : Pub k -> Rel γ1 γ2 ->
    binds γ1 k = Some b1 -> binds γ2 k = Some b2 -> Observe.Indist (bst b1) (bst b2).
  Proof.
    intros Hk H E1 E2; pose proof (r_bind _ _ H k) as Hb; rewrite E1, E2 in Hb.
    destruct Hb as (_ & _ & Hs); exact (Observe.admissible_indist _ (opr_admissible k Hk) _ _ Hs).
  Qed.
End Subst.

Arguments OK_Done {K Σ C Q}.
Arguments OK_Fail {K Σ C Q}.

(** ** One relation for every key, equal outputs

    The first version: [R] the same on every key and outputs equal. Every
    key is public as soon as [R] is reflexive and every operation is
    related to itself, so every row may stay. *)
Section Uniform.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type}.
  Context (R : St Σ -> St Σ -> Prop).

  Local Notation RK := (fun _ : K => R).
  Local Notation OK := (fun _ : K => @eq (Out Σ)).

  Lemma onkeys_all (Q : K -> Prop) (P : @Prog K Σ C) : (forall k, Q k) -> OnKeys Σ Q P.
  Proof.
    intros HQ; induction P as [| |k a κ IH|k s P IH|c P IH]; constructor; auto.
  Qed.

  Lemma onkeys_mono (Q Q' : K -> Prop) (P : @Prog K Σ C) :
    (forall k, Q k -> Q' k) -> OnKeys Σ Q P -> OnKeys Σ Q' P.
  Proof. intros HQ; induction 1; constructor; auto. Qed.

  Lemma uniform_pub (Hrefl : forall s, R s s) (Hops : forall k a, OpR Σ RK OK k a a) k :
    Pub Σ RK OK k.
  Proof. repeat split; auto. Qed.

  Theorem subst_one_uniform (Hrefl : forall s, R s s) (Hops : forall k a, OpR Σ RK OK k a a)
      (C_eq_dec : forall x y : C, {x = y} + {x <> y}) (prog : C -> Component Σ) c0 c' :
    CompR Σ RK OK (prog c0) c' ->
    let prog' := fun c => if C_eq_dec c c0 then c' else prog c in
    forall ls, optR (Rel Σ RK OK) (run_labels K_eq_dec Σ prog (@init K Σ C) ls)
                                  (run_labels K_eq_dec Σ prog' (@init K Σ C) ls).
  Proof.
    intros Hc; apply (subst_one K_eq_dec Σ RK OK C_eq_dec prog c0 c'); [|exact Hc].
    intros c _; apply compr_refl, onkeys_all; intros k; apply uniform_pub; auto.
  Qed.
End Uniform.

(** ** The service's ≃, with well-behaved operations *)
Section WB.
  Context {K : Type} {Σ : Service}.

  Lemma wb_opr : (forall a t, WellBehaved (Σ := Σ) a t) ->
    forall (k : K) a, OpR Σ (fun _ => @st_eq Σ) (fun _ => @eq (Out Σ)) k a a.
  Proof.
    intros W k a t s1 s2 Hs.
    pose proof (wb_respects a t (W a t) s1 s2 Hs) as Hr.
    pose proof (wb_inv a t (W a t)) as Hi.
    destruct (run a t s1) as [[[x1 g1] o1]|] eqn:E1, (run a t s2) as [[[x2 g2] o2]|] eqn:E2;
      cbn in Hr; try contradiction; [|exact I].
    destruct Hr as (Hx & Hg & Ho); split; [exact Hx|split; [|exact Ho]].
    intros u1 u2 Hu; transitivity (g1 u2); [exact (Hi _ _ _ _ E1 u1 u2 Hu) | exact (Hg u2)].
  Qed.
End WB.

(** A body whose operations are all well behaved is related to itself
    up to ≃; operations it never performs do not matter. *)
Lemma progr_wb_used {K : Type} (Σ : Service) {C : Type} (P : @Prog K Σ C) :
  (forall a, Recovery.OpIn Σ a P -> forall t, WellBehaved (Σ := Σ) a t) ->
  ProgR Σ (fun _ => @st_eq Σ) (fun _ => @eq (Out Σ)) P P.
Proof.
  induction P as [| |k a κ IH|k s P IH|c P IH]; intros W; constructor.
  - intros t s1 s2 Hs.
    pose proof (wb_respects a t (W a (Recovery.op_here Σ a k κ) t) s1 s2 Hs) as Hr.
    pose proof (wb_inv a t (W a (Recovery.op_here Σ a k κ) t)) as Hi.
    destruct (run a t s1) as [[[x1 g1] o1]|] eqn:E1, (run a t s2) as [[[x2 g2] o2]|] eqn:E2;
      cbn in Hr; try contradiction; [|exact I].
    destruct Hr as (Hx & Hg & Ho); split; [exact Hx|split; [|exact Ho]].
    intros u1 u2 Hu; transitivity (g1 u2); [exact (Hi _ _ _ _ E1 u1 u2 Hu) | exact (Hg u2)].
  - intros o1 o2 <-; apply IH; intros b Hb; apply W; eapply Recovery.op_cont; exact Hb.
  - reflexivity.
  - apply IH; intros b Hb; apply W; constructor; exact Hb.
  - apply IH; intros b Hb; apply W; constructor; exact Hb.
Qed.

(** With [R] the service's ≃: when the operations the unchanged rows
    perform are well behaved, replacing one row by a component related
    up to ≃ leaves executions in lockstep. The new row's operations, and
    operations no unchanged row performs, need nothing. *)
Corollary subst_one_wb {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
    (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y})
    (prog : C -> Component Σ) c0 c'
    (W : forall c, c <> c0 -> forall a, Recovery.OpIn Σ a (body Σ (prog c)) -> forall t, WellBehaved (Σ := Σ) a t) :
  CompR Σ (fun _ : K => @st_eq Σ) (fun _ => eq) (prog c0) c' ->
  let prog' := fun c => if C_eq_dec c c0 then c' else prog c in
  forall ls, optR (Rel Σ (fun _ => @st_eq Σ) (fun _ => eq))
               (run_labels K_eq_dec Σ prog (@init K Σ C) ls)
               (run_labels K_eq_dec Σ prog' (@init K Σ C) ls).
Proof.
  intros Hc prog' ls.
  apply (subst_one K_eq_dec Σ _ _ C_eq_dec prog c0 c'); [|exact Hc].
  intros c Hne; repeat split; apply progr_wb_used, W, Hne.
Qed.
