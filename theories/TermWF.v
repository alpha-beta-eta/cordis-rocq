(** * Termination

    The numeric measure of [Termination.v] assumes [HK]: every component's
    program performs at most [Kb] steps on any path. Termination does not
    need it. Lifecycle
    steps alone still cannot go on for ever, under the rank hypotheses
    only ([Hrank], [Hbnd]); the programs need not be bounded, since a
    program is an inductive tree and every path through it is finite,
    even when an operation's continuation branches over infinitely many
    outputs.

    - [termination_wf]: [TInvW γ -> Acc LStepRelW γ];
    - [no_infinite_run_wf]: [TInvW γ -> NoInfiniteRun γ];
    - [no_infinite_run_reachable_wf]: from the initial state, after any
      orchestrated execution, there is no infinite run of lifecycle steps;
    - [termination_of_wf]: the original [Acc LStepRel γ] follows, for
      every [Kb], from [TInv] alone (no [HK]).

    The proof follows Termination.v, with the numeric measure replaced by
    a well-founded one:

    - a fiber's measure [muW] is a triple (level, program, count), ordered
      lexicographically ([ltM]), with programs ordered by the immediate
      subterm relation ([PSub]): level 3 is a load in flight whose target
      has turned, level 2 a fiber that will start a fresh load (its count
      the undo items still to run), level 1 a load in flight towards the
      current target (its program what remains), level 0 the rest;
    - the measure of a rank is the list of the measures of its fibers, in
      name order; a step of [n] replaces [n]'s entry by a smaller one or
      deletes it, and leaves the other entries of ranks up to [n]'s alone
      ([ListDec], well-founded by [listdec_wf]);
    - the measure of a state is the vector of these lists over the ranks
      [0 .. Rb], ordered lexicographically ([lexG], [lexG_wf]).

    What Termination.v needed [Kb] for: a load whose target turns must pay
    for unloading what it has already done, which grows with every step it
    takes; there it was bounded by [Kb], here the level drop pays for it. *)

From Stdlib Require Import List PeanoNat Bool Lia Wf_nat Compare_dec.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress Termination.
Import ListNotations.

Lemma fm_ext_in {A B : Type} (f g : A -> list B) (l : list A) :
  (forall a, In a l -> f a = g a) -> flat_map f l = flat_map g l.
Proof.
  induction l as [|a l IH]; intros H; cbn; [reflexivity|].
  rewrite (H a (or_introl eq_refl)), IH; [reflexivity|]; intros; apply H; right; auto.
Qed.

Lemma fm_nil {A B : Type} (f : A -> list B) (l : list A) :
  (forall a, In a l -> f a = []) -> flat_map f l = [].
Proof.
  induction l as [|a l IH]; intros H; cbn; [reflexivity|].
  rewrite (H a (or_introl eq_refl)), IH; [reflexivity|]; intros; apply H; right; auto.
Qed.

(** ** Removing or decreasing one entry of a list *)
Section ListDec.
  Context {A : Type} (R : A -> A -> Prop).

  Inductive ListDec : list A -> list A -> Prop :=
  | ld_del a b x : ListDec (a ++ b) (a ++ x :: b)
  | ld_dec a b x x' : R x' x -> ListDec (a ++ x' :: b) (a ++ x :: b).

  Lemma ld_nil l : ~ ListDec l [].
  Proof.
    intros H; remember [] as e eqn:E; destruct H; destruct a; discriminate.
  Qed.

  Lemma ld_cons_inv l' x l : ListDec l' (x :: l) ->
    l' = l \/ (exists x', R x' x /\ l' = x' :: l) \/ (exists l'', ListDec l'' l /\ l' = x :: l'').
  Proof.
    intros H; remember (x :: l) as e eqn:E; destruct H as [a b y|a b y y' Hy].
    - destruct a as [|z a]; cbn in E |- *; injection E as E1 E2; subst.
      + left; reflexivity.
      + right; right; exists (a ++ b); split; [constructor | reflexivity].
    - destruct a as [|z a]; cbn in E |- *; injection E as E1 E2; subst.
      + right; left; exists y'; auto.
      + right; right; exists (a ++ y' :: b); split; [constructor; exact Hy | reflexivity].
  Qed.

  Lemma ld_acc_cons x : Acc R x -> forall l, Acc ListDec l -> Acc ListDec (x :: l).
  Proof.
    intros Hx; induction Hx as [x _ IHx]; intros l Hl.
    induction Hl as [l Hl IHl].
    constructor; intros l' H.
    destruct (ld_cons_inv l' x l H) as [->|[(x' & Hx' & ->)|(l'' & H'' & ->)]].
    - constructor; exact Hl.
    - apply IHx; [exact Hx' | constructor; exact Hl].
    - apply IHl; exact H''.
  Qed.

  Theorem listdec_wf : well_founded R -> well_founded ListDec.
  Proof.
    intros W l; induction l as [|x l IH].
    - constructor; intros l' H; destruct (ld_nil l' H).
    - apply ld_acc_cons; [apply W | exact IH].
  Qed.

  (** Concatenating along an index list, with one index changed. *)
  Lemma flat_map_ld {I : Type} (g g' : I -> list A) (idx : list I) (n : I) :
    NoDup idx -> In n idx ->
    (forall m, In m idx -> m <> n -> g' m = g m) ->
    (exists x, g n = [x] /\ (g' n = [] \/ exists x', R x' x /\ g' n = [x'])) ->
    ListDec (flat_map g' idx) (flat_map g idx).
  Proof.
    induction idx as [|i idx IH]; intros ND Hin E Hn; [destruct Hin|].
    inversion ND as [|? ? Hni ND']; subst.
    cbn.
    destruct Hin as [<-|Hin].
    - rewrite (fm_ext_in g' g idx).
      2: { intros m Hm; apply E; [right; exact Hm | intros ->; contradiction]. }
      destruct Hn as (x & Hx & [Hx'|(x' & Hr & Hx')]); rewrite Hx, Hx'; cbn.
      + exact (ld_del [] _ x).
      + exact (ld_dec [] _ x x' Hr).
    - assert (Hi : i <> n) by (intros ->; contradiction).
      rewrite (E i (or_introl eq_refl) Hi).
      specialize (IH ND' Hin (fun m Hm Hmn => E m (or_intror Hm) Hmn) Hn).
      destruct IH as [a b x|a b x x' Hr].
      + rewrite !app_assoc; constructor.
      + rewrite !app_assoc; constructor; exact Hr.
  Qed.
End ListDec.

(** ** The lexicographic order on vectors [0 .. R] *)
Section LexG.
  Context {A : Type} (R : A -> A -> Prop).

  Definition lexG (Rb : nat) (v' v : nat -> A) : Prop :=
    exists r, r <= Rb /\ (forall i, i < r -> v' i = v i) /\ R (v' r) (v r).

  Lemma lexG_wf : well_founded R -> forall Rb v, Acc (lexG Rb) v.
  Proof.
    intros W Rb; induction Rb as [|Rb IH].
    - assert (G : forall a, Acc R a -> forall v, v 0 = a -> Acc (lexG 0) v).
      { intros a Ha; induction Ha as [a _ IHa]; intros v Ea.
        constructor; intros v' (r & Hr & _ & Hlt).
        assert (r = 0) by lia; subst r.
        apply (IHa (v' 0)); [rewrite <- Ea; exact Hlt | reflexivity]. }
      intros v; exact (G (v 0) (W _) v eq_refl).
    - assert (Main : forall a, Acc R a -> forall v, v 0 = a -> forall u, Acc (lexG Rb) u ->
                (forall i, v (S i) = u i) -> Acc (lexG (S Rb)) v).
      { intros a Ha; induction Ha as [a _ IHa]; intros v Ea u Hu.
        revert v Ea; induction Hu as [u _ IHu]; intros v Ea Hvu.
        constructor; intros v' (r & Hr & Heq & Hlt).
        destruct r as [|r].
        + apply (IHa (v' 0) ltac:(rewrite <- Ea; exact Hlt) v' eq_refl (fun i => v' (S i)) (IH _)).
          intros; reflexivity.
        + assert (E0 : v' 0 = a) by (rewrite (Heq 0 ltac:(lia)); exact Ea).
          apply (IHu (fun i => v' (S i))); [| exact E0 | intros; reflexivity].
          exists r; split; [lia|]; split.
          * intros i Hi; rewrite <- Hvu; apply Heq; lia.
          * rewrite <- Hvu; exact Hlt. }
      intros v; exact (Main (v 0) (W _) v eq_refl (fun i => v (S i)) (IH _) (fun _ => eq_refl)).
  Qed.
End LexG.

(** ** Programs and fiber measures *)
Section Measure.
  Context {K : Type} {Σ : Service} {C : Type}.
  Local Notation Prog := (@Prog K Σ C).

  (** [P'] is an immediate continuation of [P]. *)
  Inductive PSub : Prog -> Prog -> Prop :=
  | ps_op k a κ o : PSub (κ o) (POp k a κ)
  | ps_prov k s P : PSub P (PProvide k s P)
  | ps_spawn c P : PSub P (PSpawn c P).

  Lemma psub_wf : well_founded PSub.
  Proof.
    intros P; induction P as [| |k a κ IH|k s P IH|c P IH]; constructor; intros P' H;
      inversion H; subst; auto.
  Qed.

  Definition M : Type := (nat * Prog * nat)%type.

  Inductive ltM : M -> M -> Prop :=
  | lt_lvl l l' p p' x x' : l' < l -> ltM (l', p', x') (l, p, x)
  | lt_prog l p p' x x' : PSub p' p -> ltM (l, p', x') (l, p, x)
  | lt_cnt l p x x' : x' < x -> ltM (l, p, x') (l, p, x).

  Lemma ltM_wf : well_founded ltM.
  Proof.
    assert (G : forall l, (forall l', l' < l -> forall p x, Acc ltM (l', p, x)) ->
                forall p, Acc PSub p -> forall x, Acc ltM (l, p, x)).
    { intros l IHl p Hp; induction Hp as [p _ IHp]; intros x.
      induction x as [x IHx] using (well_founded_induction lt_wf).
      constructor; intros y Hy; inversion Hy; subst; auto. }
    intros [[l p] x]; revert p x.
    induction l as [l IHl] using (well_founded_induction lt_wf).
    intros p x; apply G; [exact IHl | apply psub_wf].
  Qed.
End Measure.

Section TermWF.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Life := (@Life K Σ C).
  Local Notation Prog := (@Prog K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation Above := (Above Σ prog).
  Local Notation target := (target Σ prog).
  Local Notation target_is := (target_is K_eq_dec Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation TInvW := (TInvW K_eq_dec Σ prog).
  Local Notation Wt := (Wt Σ).
  Local Notation childflag := (childflag Σ).
  Local Notation dflag := (dflag Σ).

  Variable rank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c c', Above c c' -> rank c < rank c'.
  Hypothesis Hbnd : forall c, rank c <= Rb.

  Local Notation frank f := (rank (fcomp f)).
  Local Notation lstep_effects_w := (lstep_effects_w K_eq_dec Σ prog rank Hrank).
  Local Notation lower_same := (lower_same_w K_eq_dec Σ prog rank Hrank).
  Local Notation target_stable := (target_stable_w K_eq_dec Σ prog rank Hrank).
  Local Notation own_item_ne := (own_item_ne_w K_eq_dec Σ prog rank Hrank).
  Local Notation target_is_stable := (target_is_stable K_eq_dec Σ prog).

  (** ** The measure of a fiber *)
  Definition muW (γ : State) (n : nat) (f : Fiber) : @M K Σ C :=
    match life f with
    | Inactive _ (Some _) => (0, PDone, dflag f)
    | Inactive _ None =>
        match target γ n with Some _ => (2, PDone, 0) | None => (0, PDone, dflag f) end
    | Loading _ P _ w => if target_is γ n w then (1, P, 0) else (3, P, 0)
    | Active _ acc w => if target_is γ n w then (0, PDone, 0) else (2, PDone, Wt γ acc + 2)
    | Unloading _ acc _ z =>
        match z, target γ n with
        | None, Some _ => (2, PDone, Wt γ acc + 1)
        | _, _ => (0, PDone, Wt γ acc + 1 + dflag f)
        end
    end.

  (** ** The measure of [n] drops at a step of [n] *)
  Lemma muW_drop (γ γ' : State) (n : nat) (ℓ : @Label C) (fn : Fiber) :
    TInvW γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> fibers γ n = Some fn ->
    forall fn', fibers γ' n = Some fn' -> ltM (muW γ' n fn') (muW γ n fn).
  Proof.
    intros I Hin H Hn.
    pose proof (lstep_effects_w γ γ' n ℓ fn I Hin H Hn) as EF.
    pose proof EF as (_ & _ & E3 & _ & _).
    assert (Ht : forall fn', fibers γ' n = Some fn' -> target γ' n = target γ n).
    { intros fn' Hn'; destruct (E3 fn' Hn') as [Hc Hd].
      exact (target_stable γ γ' n fn n fn fn' I EF Hn Hn Hn' Hc Hd (le_n _)). }
    assert (Hrl : forall γ1 (l : Life), fibers (set_life Σ γ1 n fn l) n =
                    Some (mkFiber Σ (fcomp fn) (parent fn) (disposed fn) l))
      by (intros; rewrite fibers_set_life, Nat.eqb_refl; reflexivity).
    assert (Fin : forall γ1 (l : Life) fn',
              fibers (set_life Σ γ1 n fn l) n = Some fn' ->
              fn' = mkFiber Σ (fcomp fn) (parent fn) (disposed fn) l)
      by (intros γ1 l fn' E; rewrite Hrl in E; injection E as <-; reflexivity).
    cbn in Hin.
    repeat (destruct Hin as [<-|Hin]; [cbn [step] in H; rewrite Hn in H|]); [| | | | | | | |destruct Hin].
    - (* LBegin *)
      destruct (life fn) as [[z|]| | |] eqn:Hl; try discriminate.
      destruct (target γ n) as [w|] eqn:Htg; [|discriminate]; injection H as <-.
      intros fn' Hn'; pose proof (Fin _ _ _ Hn') as ->; specialize (Ht _ Hn').
      unfold muW; cbn [life]; rewrite Hl, Htg.
      rewrite (proj2 (target_is_spec K_eq_dec Σ prog _ n w) Ht).
      apply lt_lvl; lia.
    - (* LStep *)
      destruct (life fn) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (may_step K_eq_dec Σ prog γ n P w) eqn:Hms; [|discriminate]; injection H as <-.
      intros fn' Hn'.
      (* what a step of the program leaves *)
      assert (Shape : forall γ1 (l : Life), set_life Σ γ1 n fn l = load_step K_eq_dec Σ prog γ n fn P acc w ->
                match l with
                | Active _ acc' w' => P = PDone /\ w' = w
                | Unloading _ acc' w' (Some _) => True
                | Loading _ P' acc' w' => PSub P' P /\ w' = w
                | _ => False
                end).
      { intros γ1 l E.
        assert (Hl1 : fibers (load_step K_eq_dec Σ prog γ n fn P acc w) n =
                      Some (mkFiber Σ (fcomp fn) (parent fn) (disposed fn) l))
          by (rewrite <- E; apply Hrl).
        clear E.
        destruct P as [| |k a κ|k s P'|c P'].
        - cbn [load_step] in Hl1; rewrite Hrl in Hl1; injection Hl1 as <-; auto.
        - cbn [load_step] in Hl1; rewrite Hrl in Hl1; injection Hl1 as <-; auto.
        - rewrite (load_step_op K_eq_dec Σ prog γ n fn k a κ acc w) in Hl1.
          destruct (op_binding K_eq_dec Σ prog γ n fn k w) as [b|];
            [|rewrite Hrl in Hl1; injection Hl1 as <-; auto].
          destruct (run a (next γ) (bst Σ b)) as [[[s' g] o]|];
            rewrite Hrl in Hl1; injection Hl1 as <-; [split; [constructor | reflexivity] | auto].
        - cbn [load_step] in Hl1.
          destruct (kmem K_eq_dec k (provs Σ (prog (fcomp fn))));
            [|rewrite Hrl in Hl1; injection Hl1 as <-; auto].
          destruct (binds γ k); rewrite Hrl in Hl1; injection Hl1 as <-;
            [auto | split; [constructor | reflexivity]].
        - cbn [load_step] in Hl1.
          destruct (conflict K_eq_dec Σ prog γ c); rewrite Hrl in Hl1; injection Hl1 as <-;
            [auto | split; [constructor | reflexivity]]. }
      assert (Ex : exists γ1 l, load_step K_eq_dec Σ prog γ n fn P acc w = set_life Σ γ1 n fn l).
      { destruct P as [| |k a κ|k s P'|c P'].
        - cbn [load_step]; do 2 eexists; reflexivity.
        - cbn [load_step]; do 2 eexists; reflexivity.
        - rewrite (load_step_op K_eq_dec Σ prog γ n fn k a κ acc w).
          destruct (op_binding K_eq_dec Σ prog γ n fn k w) as [b|]; [|do 2 eexists; reflexivity].
          destruct (run a (next γ) (bst Σ b)) as [[[s' g] o]|]; do 2 eexists; reflexivity.
        - cbn [load_step].
          destruct (kmem K_eq_dec k (provs Σ (prog (fcomp fn)))); [|do 2 eexists; reflexivity].
          destruct (binds γ k); do 2 eexists; reflexivity.
        - cbn [load_step]; destruct (conflict K_eq_dec Σ prog γ c); do 2 eexists; reflexivity. }
      destruct Ex as (γ1 & l & El).
      pose proof (Shape γ1 l (eq_sym El)) as Sh.
      rewrite El in Hn', Ht |- *.
      pose proof (Fin _ _ _ Hn') as ->; specialize (Ht _ Hn').
      unfold muW; cbn [life]; rewrite Hl.
      destruct l as [z'|P' acc' w'|acc' w'|acc' w' [e|]]; try contradiction.
      + (* still loading *)
        destruct Sh as [Hs ->].
        rewrite (target_is_stable γ _ n w Ht).
        destruct (target_is γ n w); apply lt_prog; exact Hs.
      + (* finished *)
        destruct Sh as [-> ->].
        cbn in Hms; rewrite Hms; rewrite (target_is_stable γ _ n w Ht), Hms.
        apply lt_lvl; lia.
      + (* failed *)
        destruct (target_is γ n w); apply lt_lvl; lia.
    - (* LDivert *)
      destruct (life fn) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (target_is γ n w) eqn:Hti; [discriminate|]; injection H as <-.
      intros fn' Hn'; pose proof (Fin _ _ _ Hn') as ->; specialize (Ht _ Hn').
      unfold muW; cbn [life]; rewrite Hl, Hti, Ht.
      destruct (target γ n); apply lt_lvl; lia.
    - (* LLeave *)
      destruct (life fn) as [| |acc w|] eqn:Hl; try discriminate.
      destruct (target_is γ n w) eqn:Hti; [discriminate|]; injection H as <-.
      intros fn' Hn'; pose proof (Fin _ _ _ Hn') as ->; specialize (Ht _ Hn').
      unfold muW; cbn [life]; rewrite Hl, Hti, Ht.
      rewrite (Wt_ext Σ γ _ acc).
      2: { intros x Hx; apply childflag_relife; [reflexivity|].
           apply (own_item_ne γ n fn x I Hn); rewrite Hl; exact Hx. }
      destruct (target γ n); [apply lt_cnt; lia | apply lt_lvl; lia].
    - (* LUndo *)
      destruct (life fn) as [| | |[|u acc] w z] eqn:Hl; try discriminate.
      unheld H.
      destruct (undo_step_shape K_eq_dec Σ γ γ' n fn u acc w z H) as (γ1 & -> & E).
      intros fn' Hn'; pose proof (Fin _ _ _ Hn') as ->; specialize (Ht _ Hn').
      unfold muW; cbn [life]; rewrite Hl, Ht; cbn [Termination.Wt].
      rewrite (Wt_ext Σ γ _ acc).
      2: { intros x Hx; apply childflag_relife; [exact E|].
           apply (own_item_ne γ n fn x I Hn); rewrite Hl; right; exact Hx. }
      assert (1 <= wt Σ γ u) by (destruct u; cbn; lia).
      destruct z; [|destruct (target γ n)]; apply lt_cnt; unfold Termination.dflag; cbn [Calculus.disposed]; lia.
    - (* LRetireChild *)
      destruct (life fn) as [| | |[|[k p t g|k p|mm] acc] w z] eqn:Hl; try discriminate.
      destruct (fibers γ mm) as [g|] eqn:Hg; [|discriminate].
      unheld H; destruct (disposed g) eqn:Hdg; [discriminate|]; injection H as <-.
      assert (Hmn : mm <> n)
        by (apply (own_item_ne γ n fn mm I Hn); rewrite Hl; left; reflexivity).
      assert (Hn0 : fibers (set_fiber Σ γ mm (mkFiber Σ (fcomp g) (parent g) true (life g))) n
                    = Some fn).
      { cbn; unfold fupd; destruct (Nat.eqb_spec n mm); [congruence | exact Hn]. }
      intros fn' Hn'; rewrite Hn0 in Hn'; injection Hn' as <-; specialize (Ht _ Hn0).
      unfold muW; rewrite Hl, Ht; cbn [Termination.Wt wt].
      assert (Hf : childflag (set_fiber Σ γ mm (mkFiber Σ (fcomp g) (parent g) true (life g))) mm = 0)
        by (unfold Termination.childflag; cbn; unfold fupd; rewrite Nat.eqb_refl; reflexivity).
      assert (Hf0 : childflag γ mm = 1)
        by (unfold Termination.childflag; rewrite Hg, Hdg; reflexivity).
      assert (Hm : Wt (set_fiber Σ γ mm (mkFiber Σ (fcomp g) (parent g) true (life g))) acc
                   <= Wt γ acc).
      { apply Wt_mono; intros x _; unfold Termination.childflag; cbn; unfold fupd.
        destruct (Nat.eqb_spec x mm) as [->|_]; [rewrite Hg, Hdg; cbn; lia | apply Nat.le_refl]. }
      rewrite Hf, Hf0.
      destruct z; [|destruct (target γ n)]; apply lt_cnt; lia.
    - (* LUnloaded *)
      destruct (life fn) as [| | |[|u acc] w z] eqn:Hl; try discriminate; injection H as <-.
      intros fn' Hn'; pose proof (Fin _ _ _ Hn') as ->; specialize (Ht _ Hn').
      unfold muW; cbn [life]; rewrite Hl, Ht; cbn [Termination.Wt].
      unfold Termination.dflag; cbn [Calculus.disposed].
      destruct z as [e|]; [apply lt_cnt; lia|].
      destruct (target γ n); apply lt_cnt; lia.
    - (* LRemove *)
      destruct (life fn) as [z| | |] eqn:Hl; try discriminate.
      destruct (disposed fn) eqn:Hd; [|discriminate]; cbn in H.
      destruct (negb (has_child Σ γ n)); [|discriminate]; injection H as <-.
      intros fn'; cbn; unfold fupd; rewrite Nat.eqb_refl; discriminate.
  Qed.

  (** ** The measure of the other fibers of rank at most that of [n] *)
  Lemma muW_other (γ γ' : State) (n : nat) (ℓ : @Label C) (fn : Fiber) (m : nat) (fm : Fiber) :
    TInvW γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> fibers γ n = Some fn ->
    m <> n -> fibers γ m = Some fm -> frank fm <= frank fn ->
    fibers γ' m = Some fm /\ muW γ' m fm = muW γ m fm.
  Proof.
    intros I Hin H Hn Hmn Hm Hr.
    pose proof (lstep_effects_w γ γ' n ℓ fn I Hin H Hn) as EF.
    pose proof (lower_same γ γ' n fn m fm I EF Hn Hmn Hm Hr) as Hm'.
    split; [exact Hm'|].
    pose proof (target_stable γ γ' n fn m fm fm I EF Hn Hm Hm' eq_refl eq_refl Hr) as Ht.
    assert (Hfl : forall x, In (USpawn Σ x) (acc_of (life fm)) -> childflag γ' x = childflag γ x).
    { intros x Hx; destruct EF as (E1 & E2 & E3 & E5 & _).
      unfold Termination.childflag.
      destruct (fibers γ x) as [fx|] eqn:Hfx.
      - destruct (Nat.eq_dec x n) as [->|Hxn].
        + rewrite Hn in Hfx; injection Hfx as <-.
          destruct (fibers γ' n) as [fn'|] eqn:Hn'.
          * destruct (E3 fn' eq_refl) as [_ ->]; reflexivity.
          * rewrite (E5 eq_refl); reflexivity.
        + destruct (E1 x fx Hxn Hfx) as [->|[_ Hinn]]; [reflexivity|].
          exfalso.
          pose proof (tw_so _ _ _ _ I m fm x fx Hm Hx Hfx) as P1.
          pose proof (tw_so _ _ _ _ I n fn x fx Hn Hinn Hfx) as P2.
          congruence.
      - destruct (fibers γ' x) as [fx'|] eqn:Hfx'; [|reflexivity].
        destruct (E2 x fx' Hfx Hfx') as [Hxe _].
        pose proof (wf_spawn_lt K_eq_dec Σ prog γ (tw_wf _ _ _ _ I) m fm x Hm Hx); lia. }
    unfold muW.
    destruct (life fm) as [[e|]|P acc w|acc w|acc w z] eqn:Hl.
    - reflexivity.
    - rewrite Ht; reflexivity.
    - rewrite (target_is_stable γ γ' m w Ht); reflexivity.
    - rewrite (target_is_stable γ γ' m w Ht), (Wt_ext Σ γ γ' acc); [reflexivity|].
      intros x Hx; apply Hfl; exact Hx.
    - rewrite Ht, (Wt_ext Σ γ γ' acc); [reflexivity|].
      intros x Hx; apply Hfl; exact Hx.
  Qed.

  (** ** The measure of a state *)
  Definition contribW (γ : State) (r m : nat) : list (@M K Σ C) :=
    match fibers γ m with
    | Some f => if Nat.eqb (frank f) r then [muW γ m f] else []
    | None => []
    end.

  Definition PhiW (γ : State) (r : nat) : list (@M K Σ C) :=
    flat_map (contribW γ r) (names Σ γ).

  Lemma PhiW_ext (γ : State) r N :
    Preservation.WF K_eq_dec Σ prog γ -> next γ <= N -> PhiW γ r = flat_map (contribW γ r) (seq 0 N).
  Proof.
    intros W HN; unfold PhiW, names.
    replace N with (next γ + (N - next γ)) by lia.
    rewrite seq_app, flat_map_app.
    rewrite (fm_nil (contribW γ r) (seq (0 + next γ) _)); [rewrite app_nil_r; reflexivity|].
    intros x Hx; apply in_seq in Hx; unfold contribW.
    destruct (fibers γ x) eqn:E; [|reflexivity].
    apply (wf_names K_eq_dec Σ prog γ W) in E; lia.
  Qed.

  Local Notation ListDecM := (ListDec (@ltM K Σ C)).

  Theorem phiW_drop (γ γ' : State) (n : nat) (ℓ : @Label C) :
    TInvW γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' ->
    lexG ListDecM Rb (PhiW γ') (PhiW γ).
  Proof.
    intros I Hin H.
    destruct (fibers γ n) as [fn|] eqn:Hn.
    2: { rewrite (step_absent K_eq_dec Σ prog γ n ℓ Hn Hin) in H; discriminate. }
    pose proof (tinvw_step K_eq_dec Σ prog γ γ' ℓ I H) as I'.
    pose proof (lstep_effects_w γ γ' n ℓ fn I Hin H Hn) as EF.
    pose proof EF as (E1 & E2 & E3 & E5 & _).
    set (r0 := frank fn).
    assert (P1 : forall r, r <= r0 -> forall m, (m <> n \/ r < r0) -> contribW γ' r m = contribW γ r m).
    { intros r Hr m Hc; unfold contribW.
      destruct (Nat.eq_dec m n) as [->|Hmn].
      - destruct Hc as [Hc|Hc]; [contradiction|].
        rewrite Hn.
        destruct (fibers γ' n) as [fn'|] eqn:Hn'.
        + destruct (E3 fn' eq_refl) as [Hc' _]; rewrite Hc'.
          destruct (Nat.eqb_spec (frank fn) r); [subst r0; lia | reflexivity].
        + destruct (Nat.eqb_spec (frank fn) r); [subst r0; lia | reflexivity].
      - destruct (fibers γ m) as [fm|] eqn:Hm.
        + destruct (Compare_dec.le_lt_dec (frank fm) r0) as [Hle|Hgt].
          * destruct (muW_other γ γ' n ℓ fn m fm I Hin H Hn Hmn Hm Hle) as [Hm' Hmu].
            rewrite Hm', Hmu; reflexivity.
          * destruct (E1 m fm Hmn Hm) as [Hm'|[Hm' _]]; rewrite Hm'; cbn [Calculus.comp];
              (destruct (Nat.eqb_spec (frank fm) r); [subst r0; lia | reflexivity]).
        + destruct (fibers γ' m) as [fm'|] eqn:Hm'; [|reflexivity].
          destruct (E2 m fm' Hm Hm') as [_ HS].
          assert (frank fn < frank fm') by (apply Hrank; right; left; exact HS).
          destruct (Nat.eqb_spec (frank fm') r); [subst r0; lia | reflexivity]. }
    set (N := next γ + next γ').
    pose proof (tw_wf _ _ _ _ I) as W; pose proof (tw_wf _ _ _ _ I') as W'.
    exists r0; split; [apply Hbnd|]; split.
    - intros i Hi.
      rewrite (PhiW_ext γ' i N W') by lia; rewrite (PhiW_ext γ i N W) by lia.
      apply fm_ext_in; intros m _; apply P1; [lia | right; exact Hi].
    - rewrite (PhiW_ext γ' r0 N W') by lia; rewrite (PhiW_ext γ r0 N W) by lia.
      apply (flat_map_ld _ _ _ _ n).
      + apply seq_NoDup.
      + apply in_seq; pose proof (wf_names K_eq_dec Σ prog γ W n fn Hn); lia.
      + intros m _ Hmn; apply P1; [lia | left; exact Hmn].
      + exists (muW γ n fn); unfold contribW; rewrite Hn; subst r0; rewrite Nat.eqb_refl.
        split; [reflexivity|].
        destruct (fibers γ' n) as [fn'|] eqn:Hn'; [|left; reflexivity].
        right; exists (muW γ' n fn').
        destruct (E3 fn' eq_refl) as [Hc _]; rewrite Hc, Nat.eqb_refl.
        split; [exact (muW_drop γ γ' n ℓ fn I Hin H Hn fn' Hn') | reflexivity].
  Qed.

  (** ** Termination *)
  Definition LStepRelW (γ' γ : State) : Prop :=
    TInvW γ /\ exists n ℓ, In ℓ (lifecycle_labels n) /\ step γ ℓ = Some γ'.

  Theorem termination_wf (γ : State) : TInvW γ -> Acc LStepRelW γ.
  Proof.
    assert (G : forall v, Acc (lexG ListDecM Rb) v ->
                forall γ, TInvW γ -> (forall r, PhiW γ r = v r) -> Acc LStepRelW γ).
    { intros v Hacc; induction Hacc as [v _ IH]; intros γ0 I E.
      constructor; intros γ1 [I0 (n & ℓ & Hin & H)].
      destruct (phiW_drop γ0 γ1 n ℓ I0 Hin H) as (r & Hr & Heq & Hlt).
      apply (IH (PhiW γ1)); [| exact (tinvw_step K_eq_dec Σ prog γ0 γ1 ℓ I0 H) | intros; reflexivity].
      exists r; split; [exact Hr|]; split.
      - intros i Hi; rewrite <- E; apply Heq; exact Hi.
      - rewrite <- E; exact Hlt. }
    intros I.
    exact (G (PhiW γ) (lexG_wf _ (listdec_wf _ ltM_wf) Rb _) γ I (fun _ => eq_refl)).
  Qed.

  Corollary no_infinite_run_wf (γ : State) : TInvW γ -> NoInfiniteRun K_eq_dec Σ prog γ.
  Proof.
    intros I (g & G0 & Gs).
    assert (Inv : forall i, TInvW (g i)).
    { induction i as [|i IH]; [rewrite G0; exact I|].
      destruct (Gs i) as (n & ℓ & _ & H); exact (tinvw_step K_eq_dec Σ prog _ _ ℓ IH H). }
    assert (A : forall x, Acc LStepRelW x -> forall i, g i = x -> False).
    { intros x Hx; induction Hx as [x _ IHx]; intros i Ei.
      refine (IHx (g (S i)) _ (S i) eq_refl).
      rewrite <- Ei; split; [exact (Inv i) | exact (Gs i)]. }
    exact (A γ (termination_wf γ I) 0 G0).
  Qed.

  Corollary no_infinite_run_reachable_wf ls (γ : State) :
    run_labels K_eq_dec Σ prog (@init K Σ C) ls = Some γ -> NoInfiniteRun K_eq_dec Σ prog γ.
  Proof.
    intros H; exact (no_infinite_run_wf γ (tinvw_reachable K_eq_dec Σ prog ls γ H)).
  Qed.

  (** The original statement, for any [Kb], without [HK]. *)
  Corollary termination_of_wf (Kb : nat) (γ : State) :
    TInv K_eq_dec Σ prog Kb γ -> Acc (LStepRel K_eq_dec Σ prog Kb) γ.
  Proof.
    intros I.
    assert (G : forall x, Acc LStepRelW x -> Acc (LStepRel K_eq_dec Σ prog Kb) x).
    { intros x Hx; induction Hx as [x _ IHx]; constructor; intros y [Iy Hy].
      apply IHx; split; [exact (tinv_w K_eq_dec Σ prog Kb x Iy) | exact Hy]. }
    exact (G γ (termination_wf γ (tinv_w K_eq_dec Σ prog Kb γ I))).
  Qed.
End TermWF.
