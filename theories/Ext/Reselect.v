(** * Re-selection extensions: termination, no deadlock, control confluence

    Optional dependencies ([Ext/Optional.v]), hygienic keys
    ([keys/Scoped.v]) and their composition ([keys/KeysOptional.v]) share
    one shape. A fiber's component is a record over a core table [prog];
    a fiber records a choice made when it began (the optional keys present,
    the selection of exported names) and the choice can go stale
    ([fresh]). The lifecycle rules are then ([rlstep]):
    - [X-Begin n]: an Inactive fiber prepares ([bprep]: re-chooses, or
      checks that its inherited choice is current), then the core
      [L-Begin];
    - [X-Step n]: the core step, while the choice is fresh;
    - [X-Divert n], [X-Leave n]: the core rule, or, when the choice is
      stale, the same move to Unloading;
    - every other lifecycle label: the core rule.

    This file proves, once for all of them, that lifecycle steps alone
    cannot go on for ever ([rtermination], [rno_infinite_run]), with no
    bound on the programs: the measure is the well-founded one of
    [TermWF.v], with two changes, as in the numeric measures the
    extensions had before:
    - a Loading or Active fiber is "on target" when its choice is fresh and
      the core target equals its view;
    - whether a fiber that is Inactive, or about to finish unloading, would
      begin again is read from the target it would have after preparing
      ([bt]), not from the core target.

    What an extension supplies:
    - a state-dependent table [tab γ]: [prog] with handler lists extended
      ([extra]), so that the core's [TInvW] can hold where re-chosen
      children no longer match their parent's spawns literally; only the
      handler lists differ, so no lifecycle rule tells [tab γ] from [prog];
    - an invariant [RI] giving [TInvW (tab γ) γ] ([HT]), a rank rising
      along [Above (tab γ)] ([HR]) and bounded ([Hbnd]), and kept by every
      extended lifecycle step ([HRstep]);
    - stability: a step of [n] to a well-formed state changes neither [bt]
      nor [fresh] of a fiber of rank at most that of [n] ([HS]); a fresh fiber's [bt] is its core
      target ([Hbt]);
    - what [bprep] does: change fiber [n]'s component only, leave
      everything the measure reads of the other fibers, and leave [n]
      fresh ([HB]).

    No deadlock is proved here too, under a weaker invariant of its own
    ([Section RProgress], [rquiet_settled]): at a state where no [rlstep]
    lifecycle rule applies, no fiber is Loading or Unloading, an Active
    fiber is fresh and on target, and an Inactive one is not disposed and,
    without an error, has no target after preparing ([bt = None]). The
    extension gives well-formedness, unique pids, a rank rising along the
    static [Above] and along spawn items (no bound), what [bprep] does when
    it succeeds, and that where it fails [bt] is [None]. Keys
    ([keys/ScopedProgress.v]) and Keys × Optional
    ([keys/KeysOptionalLive.v]) are instances; Optional's own theorem
    ([Ext/OptProgress.v]) goes through the core one and says more (settled
    in the core sense).

    Control confluence is proved here too ([Section RConfluence],
    [rcontrol_confluence]): two quiet states with no failure, reached by
    runs that keep the fibers of a common start and what each keeps of
    its component ([stat], with the provided keys a function of it),
    have the same fibers, the same of them Active, the same keys visible
    and every key bound by the same fiber. At such a state a fiber is
    Active iff [bt] is defined ([ract_bt]); the extension shows that [bt]
    is defined alike in the two states once the keys related to the
    fiber's component ([Rel]) are equally visible ([HBT]), and those keys
    are provided by fibers of lower rank ([HRel]), so activity agrees by
    induction on the rank. Keys ([keys/ScopedConf.v]) and Keys × Optional
    ([keys/KeysOptionalConf.v]) are instances, and derive their candidates
    and selections from the visibility this gives; Optional's
    ([Ext/OptConfluence.v]) goes through the core analysis of settled
    states, which applies to it.

    Nothing in the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool Lia Wf_nat Compare_dec.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress Termination TermWF Confluence.
Import ListNotations.

Section Reselect.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Life := (@Life K Σ C).
  Local Notation View := (@View K).
  Local Notation Label := (@Label C).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (Calculus.next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation fparent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation target := (target Σ prog).
  Local Notation target_is := (target_is K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation Wt := (Wt Σ).
  Local Notation childflag := (childflag Σ).
  Local Notation dflag := (dflag Σ).

  (** ** The table with extended handler lists *)
  Variable extra : State -> C -> list C.

  Definition tab (γ0 : State) (x : C) : @Component K Σ C :=
    mkComponent (deps Σ (prog x)) (provs Σ (prog x)) (body Σ (prog x)) (reacts Σ (prog x) ++ extra γ0 x).

  Lemma step_tab γ0 (γ : State) n ℓ :
    In ℓ (lifecycle_labels n) -> Calculus.step K_eq_dec Σ (tab γ0) γ ℓ = step γ ℓ.
  Proof.
    cbn; intros Hin; destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]; reflexivity.
  Qed.

  Lemma wf_tab γ0 (γ : State) : Preservation.WF K_eq_dec Σ (tab γ0) γ -> WF γ.
  Proof. intros W; destruct W; split; assumption. Qed.

  Lemma above_tab γ0 x y : Above Σ prog x y -> Above Σ (tab γ0) x y.
  Proof.
    intros [H|[H|H]]; [left; exact H | right; left; exact H |].
    right; right; cbn [tab reacts]; apply in_or_app; left; exact H.
  Qed.

  (** ** The rules *)
  Variable fresh : State -> Fiber -> bool.
  Variable bprep : State -> nat -> Fiber -> option State.

  Definition rlstep (γ : State) (ℓ : Label) : option State :=
    match ℓ with
    | LBegin n =>
        match fibers γ n with
        | Some f =>
            match life f with
            | Inactive _ None =>
                match bprep γ n f with Some γ1 => step γ1 (LBegin n) | None => None end
            | _ => None
            end
        | None => None
        end
    | LStep n =>
        match fibers γ n with
        | Some f => if fresh γ f then step γ (LStep n) else None
        | None => None
        end
    | LDivert n =>
        match fibers γ n with
        | Some f =>
            if fresh γ f then step γ (LDivert n)
            else match life f with
                 | Loading _ _ acc w => Some (set_life Σ γ n f (Unloading Σ acc w None))
                 | _ => None
                 end
        | None => None
        end
    | LLeave n =>
        match fibers γ n with
        | Some f =>
            if fresh γ f then step γ (LLeave n)
            else match life f with
                 | Active _ acc w => Some (set_life Σ γ n f (Unloading Σ acc w None))
                 | _ => None
                 end
        | None => None
        end
    | _ => step γ ℓ
    end.

  (** ** What the extension supplies *)
  Variable bt : State -> nat -> option View.
  Variable RI : State -> Prop.
  Variable rank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hbnd : forall c, rank c <= Rb.

  Local Notation frank f := (rank (fcomp f)).

  Hypothesis HT : forall γ, RI γ -> TInvW K_eq_dec Σ (tab γ) γ.
  Hypothesis HR : forall γ, RI γ -> forall x y, Above Σ (tab γ) x y -> rank x < rank y.

  (** What a step of [n] may do, with the rank in place of the table. *)
  Definition REffects (γ γ' : State) n (fn : Fiber) : Prop :=
    (forall x fx, x <> n -> fibers γ x = Some fx ->
       fibers γ' x = Some fx \/
       (fibers γ' x = Some (mkFiber Σ (fcomp fx) (fparent fx) true (life fx)) /\
        In (USpawn Σ x) (acc_of (life fn)))) /\
    (forall x fx', fibers γ x = None -> fibers γ' x = Some fx' -> x = next γ /\ frank fn < frank fx') /\
    (forall fn', fibers γ' n = Some fn' -> fcomp fn' = fcomp fn /\ disposed fn' = disposed fn) /\
    (fibers γ' n = None -> disposed fn = true) /\
    BindsOK K_eq_dec Σ prog γ γ' fn.

  Hypothesis HS : forall (γ γ' : State) n fn m fm fm',
    RI γ -> WF γ' -> REffects γ γ' n fn -> fibers γ n = Some fn ->
    fibers γ m = Some fm -> fibers γ' m = Some fm' ->
    fcomp fm' = fcomp fm -> disposed fm' = disposed fm -> fparent fm' = fparent fm -> frank fm <= frank fn ->
    bt γ' m = bt γ m /\ fresh γ' fm' = fresh γ fm.

  Hypothesis Hbt : forall (γ : State) n f,
    RI γ -> fibers γ n = Some f -> fresh γ f = true -> bt γ n = target γ n.

  Hypothesis HB : forall (γ γ1 : State) n f,
    RI γ -> fibers γ n = Some f -> life f = Inactive Σ None -> bprep γ n f = Some γ1 ->
    RI γ1 /\ next γ1 = next γ /\ binds γ1 = binds γ /\
    (forall m, m <> n -> fibers γ1 m = fibers γ m) /\
    (exists f1, fibers γ1 n = Some f1 /\ life f1 = life f /\ disposed f1 = disposed f /\
                frank f1 = frank f /\ fresh γ1 f1 = true /\ bt γ1 n = bt γ n) /\
    (forall m fm, m <> n -> fibers γ m = Some fm -> bt γ1 m = bt γ m /\ fresh γ1 fm = fresh γ fm).

  Hypothesis HRstep : forall (γ γ' : State) n ℓ,
    RI γ -> In ℓ (lifecycle_labels n) -> rlstep γ ℓ = Some γ' -> RI γ'.

  (** ** Effects of the steps *)
  Lemma reffects_core (γ γ' : State) n ℓ fn :
    RI γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> fibers γ n = Some fn ->
    REffects γ γ' n fn.
  Proof.
    intros I Hin H Hn.
    rewrite <- (step_tab γ γ n ℓ Hin) in H.
    destruct (lstep_effects_w K_eq_dec Σ (tab γ) rank (HR γ I) γ γ' n ℓ fn (HT γ I) Hin H Hn)
      as (E1 & E2 & E3 & E5 & EB).
    split; [exact E1|]; split; [|split; [exact E3 | split; [exact E5 | exact EB]]].
    intros x fx' Hx Hx'; destruct (E2 x fx' Hx Hx') as [Ex Hs]; split; [exact Ex|].
    exact (HR γ I _ _ (or_intror (or_introl Hs))).
  Qed.

  Lemma reffects_relife (γ : State) n fn (l : Life) :
    fibers γ n = Some fn -> REffects γ (set_life Σ γ n fn l) n fn.
  Proof.
    intros Hn; split; [|split; [|split; [|split]]].
    - intros x fx Hxn Hx; left; rewrite fibers_set_life.
      destruct (Nat.eqb_spec x n); [contradiction | exact Hx].
    - intros x fx' Hx Hx'; rewrite fibers_set_life in Hx'.
      destruct (Nat.eqb_spec x n) as [->|_]; congruence.
    - intros fn' H; rewrite fibers_set_life, Nat.eqb_refl in H; injection H as <-; auto.
    - rewrite fibers_set_life, Nat.eqb_refl; discriminate.
    - intros k; left; reflexivity.
  Qed.

  Lemma child_rank_r (γ : State) n fn x fx :
    RI γ -> fibers γ n = Some fn -> In (USpawn Σ x) (acc_of (life fn)) ->
    fibers γ x = Some fx -> frank fn < frank fx.
  Proof. intros I; exact (child_rank_w K_eq_dec Σ (tab γ) rank (HR γ I) γ n fn x fx (HT γ I)). Qed.

  Lemma own_item_ne_r (γ : State) n fn x :
    RI γ -> fibers γ n = Some fn -> In (USpawn Σ x) (acc_of (life fn)) -> x <> n.
  Proof. intros I Hn Hin ->; pose proof (child_rank_r γ n fn n fn I Hn Hin Hn); lia. Qed.

  Lemma lower_same_r (γ γ' : State) n fn x fx :
    RI γ -> REffects γ γ' n fn -> fibers γ n = Some fn ->
    x <> n -> fibers γ x = Some fx -> frank fx <= frank fn -> fibers γ' x = Some fx.
  Proof.
    intros I [E1 _] Hn Hxn Hx Hr.
    destruct (E1 x fx Hxn Hx) as [H|[_ Hin]]; [exact H|].
    pose proof (child_rank_r γ n fn x fx I Hn Hin Hx); lia.
  Qed.

  (** Core targets of fibers of rank at most that of [n] do not move. *)
  Lemma target_stable_r (γ γ' : State) n fn m fm fm' :
    RI γ -> REffects γ γ' n fn -> fibers γ n = Some fn ->
    fibers γ m = Some fm -> fibers γ' m = Some fm' ->
    fcomp fm' = fcomp fm -> disposed fm' = disposed fm -> frank fm <= frank fn ->
    target γ' m = target γ m.
  Proof.
    intros I EF Hn Hm Hm' Hc Hd Hr.
    pose proof EF as (_ & _ & _ & _ & EB).
    pose proof (wf_tab γ γ (tw_wf _ _ _ _ (HT γ I))) as W.
    assert (Vis : forall k, In k (deps Σ (prog (fcomp fm))) -> visible Σ γ' k = visible Σ γ k).
    { intros k Hk.
      assert (Owner : forall b, binds γ k = Some b -> fibers γ' (owner Σ b) = fibers γ (owner Σ b)).
      { intros b Hb.
        destruct (wf_bind K_eq_dec Σ prog γ W k b Hb) as (fo & Ho & _ & Hko & _).
        assert (Hlt : frank fo < frank fm).
        { apply (HR γ I); left; exists k; split; [exact (kmem_In K_eq_dec k _ Hko) | exact Hk]. }
        assert (Hon : owner Σ b <> n) by (intros Heq; rewrite Heq, Hn in Ho; injection Ho as <-; lia).
        rewrite Ho; exact (lower_same_r γ γ' n fn (owner Σ b) fo I EF Hn Hon Ho ltac:(lia)). }
      destruct (EB k) as [Eq|[(b & b' & Hb & Hb' & Hp & Ho)|Hkm]].
      - unfold visible; rewrite Eq.
        destruct (binds γ k) as [b|] eqn:Hb; [|reflexivity].
        rewrite (Owner b eq_refl); reflexivity.
      - unfold visible; rewrite Hb, Hb', Ho, Hp, (Owner b Hb); reflexivity.
      - assert (frank fn < frank fm).
        { apply (HR γ I); left; exists k; split; [exact (kmem_In K_eq_dec k _ Hkm) | exact Hk]. }
        lia. }
    unfold Calculus.target; rewrite Hm, Hm', Hd, Hc.
    destruct (disposed fm); [reflexivity|].
    apply (resolve_stable Σ); exact Vis.
  Qed.

  (** ** The measure of a fiber *)
  Definition rtis (γ : State) (n : nat) (f : Fiber) (w : View) : bool :=
    fresh γ f && target_is γ n w.

  Definition muR (γ : State) (n : nat) (f : Fiber) : @M K Σ C :=
    match life f with
    | Inactive _ (Some _) => (0, PDone, dflag f)
    | Inactive _ None =>
        match bt γ n with Some _ => (2, PDone, 0) | None => (0, PDone, dflag f) end
    | Loading _ P _ w => if rtis γ n f w then (1, P, 0) else (3, P, 0)
    | Active _ acc w => if rtis γ n f w then (0, PDone, 0) else (2, PDone, Wt γ acc + 2)
    | Unloading _ acc _ z =>
        match z, bt γ n with
        | None, Some _ => (2, PDone, Wt γ acc + 1)
        | _, _ => (0, PDone, Wt γ acc + 1 + dflag f)
        end
    end.

  (** ** The measure of [n] drops at a core lifecycle step of [n] *)
  Lemma muR_drop_core (γ γ' : State) (n : nat) (ℓ : Label) (fn : Fiber) :
    RI γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> fibers γ n = Some fn ->
    ((ℓ = LBegin n \/ ℓ = LStep n) -> fresh γ fn = true) ->
    forall fn', fibers γ' n = Some fn' -> ltM (muR γ' n fn') (muR γ n fn).
  Proof.
    intros I Hin H Hn Fr.
    pose proof (reffects_core γ γ' n ℓ fn I Hin H Hn) as EF.
    pose proof EF as (_ & _ & E3 & _ & _).
    pose proof (preservation K_eq_dec Σ prog γ γ' ℓ (wf_tab γ γ (tw_wf _ _ _ _ (HT γ I))) H) as W'.
    assert (Ht : forall fn', fibers γ' n = Some fn' -> target γ' n = target γ n).
    { intros fn' Hn'; destruct (E3 fn' Hn') as [Hc Hd].
      exact (target_stable_r γ γ' n fn n fn fn' I EF Hn Hn Hn' Hc Hd (le_n _)). }
    assert (Hbf : forall fn', fibers γ' n = Some fn' -> fparent fn' = fparent fn ->
                  bt γ' n = bt γ n /\ fresh γ' fn' = fresh γ fn).
    { intros fn' Hn' Hp; destruct (E3 fn' Hn') as [Hc Hd].
      exact (HS γ γ' n fn n fn fn' I W' EF Hn Hn Hn' Hc Hd Hp (le_n _)). }
    pose proof (tw_wf _ _ _ _ (HT γ I)) as WG.
    assert (Hrl : forall γ1 (l : Life), fibers (set_life Σ γ1 n fn l) n =
                    Some (mkFiber Σ (fcomp fn) (fparent fn) (disposed fn) l))
      by (intros; rewrite fibers_set_life, Nat.eqb_refl; reflexivity).
    assert (Fin : forall γ1 (l : Life) fn',
              fibers (set_life Σ γ1 n fn l) n = Some fn' ->
              fn' = mkFiber Σ (fcomp fn) (fparent fn) (disposed fn) l)
      by (intros γ1 l fn' E; rewrite Hrl in E; injection E as <-; reflexivity).
    assert (Own : forall x, In (USpawn Σ x) (acc_of (life fn)) -> x <> n)
      by (intros x Hx; exact (own_item_ne_r γ n fn x I Hn Hx)).
    cbn in Hin.
    repeat (destruct Hin as [<-|Hin]; [cbn [Calculus.step] in H; rewrite Hn in H|]); [| | | | | | | |destruct Hin].
    - (* LBegin *)
      specialize (Fr (or_introl eq_refl)).
      destruct (life fn) as [[z|]| | |] eqn:Hl; try discriminate.
      destruct (target γ n) as [w|] eqn:Htg; [|discriminate]; injection H as <-.
      intros fn' Hn'; pose proof (Fin _ _ _ Hn') as ->; specialize (Ht _ Hn').
      destruct (Hbf _ Hn' eq_refl) as [_ Hf].
      unfold muR, rtis; cbn [life]; rewrite Hl, Hf, Fr, (Hbt γ n fn I Hn Fr), Htg.
      rewrite (proj2 (target_is_spec K_eq_dec Σ prog _ n w) Ht).
      apply lt_lvl; lia.
    - (* LStep *)
      specialize (Fr (or_intror eq_refl)).
      destruct (life fn) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (may_step K_eq_dec Σ prog γ n P w) eqn:Hms; [|discriminate]; injection H as <-.
      intros fn' Hn'.
      assert (Shape : forall γ1 (l : Life), set_life Σ γ1 n fn l = load_step K_eq_dec Σ prog γ n fn P acc w ->
                match l with
                | Active _ acc' w' => P = PDone /\ w' = w
                | Unloading _ acc' w' (Some _) => True
                | Loading _ P' acc' w' => PSub P' P /\ w' = w
                | _ => False
                end).
      { intros γ1 l E.
        assert (Hl1 : fibers (load_step K_eq_dec Σ prog γ n fn P acc w) n =
                      Some (mkFiber Σ (fcomp fn) (fparent fn) (disposed fn) l))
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
      rewrite El in Hn', Ht, Hbf |- *.
      pose proof (Fin _ _ _ Hn') as ->; specialize (Ht _ Hn'); destruct (Hbf _ Hn' eq_refl) as [_ Hf].
      unfold muR, rtis; cbn [life]; rewrite Hl, Hf.
      destruct l as [z'|P' acc' w'|acc' w'|acc' w' [e|]]; try contradiction.
      + (* still loading *)
        destruct Sh as [Hs ->].
        rewrite (target_is_stable K_eq_dec Σ prog γ _ n w Ht).
        destruct (fresh γ fn && target_is γ n w); apply lt_prog; exact Hs.
      + (* finished *)
        destruct Sh as [-> ->].
        cbn in Hms; rewrite Fr; cbn [andb]; rewrite (target_is_stable K_eq_dec Σ prog γ _ n w Ht), Hms.
        apply lt_lvl; lia.
      + (* failed *)
        destruct (fresh γ fn && target_is γ n w); apply lt_lvl; lia.
    - (* LDivert *)
      destruct (life fn) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (target_is γ n w) eqn:Hti; [discriminate|]; injection H as <-.
      intros fn' Hn'; pose proof (Fin _ _ _ Hn') as ->; destruct (Hbf _ Hn' eq_refl) as [Hb _].
      unfold muR, rtis; cbn [life]; rewrite Hl, Hti, andb_false_r, Hb.
      destruct (bt γ n); apply lt_lvl; lia.
    - (* LLeave *)
      destruct (life fn) as [| |acc w|] eqn:Hl; try discriminate.
      destruct (target_is γ n w) eqn:Hti; [discriminate|]; injection H as <-.
      intros fn' Hn'; pose proof (Fin _ _ _ Hn') as ->; destruct (Hbf _ Hn' eq_refl) as [Hb _].
      unfold muR, rtis; cbn [life]; rewrite Hl, Hti, andb_false_r, Hb.
      rewrite (Wt_ext Σ γ _ acc).
      2: { intros x Hx; apply childflag_relife; [reflexivity|].
           apply Own; cbn [acc_of]; exact Hx. }
      destruct (bt γ n); [apply lt_cnt; lia | apply lt_lvl; lia].
    - (* LUndo *)
      destruct (life fn) as [| | |[|u acc] w z] eqn:Hl; try discriminate.
      unheld H.
      destruct (undo_step_shape K_eq_dec Σ γ γ' n fn u acc w z H) as (γ1 & -> & E).
      intros fn' Hn'; pose proof (Fin _ _ _ Hn') as ->; destruct (Hbf _ Hn' eq_refl) as [Hb _].
      unfold muR; cbn [life]; rewrite Hl, Hb; cbn [Termination.Wt].
      rewrite (Wt_ext Σ γ _ acc).
      2: { intros x Hx; apply childflag_relife; [exact E|].
           apply Own; cbn [acc_of]; right; exact Hx. }
      assert (1 <= wt Σ γ u) by (destruct u; cbn; lia).
      destruct z; [|destruct (bt γ n)]; apply lt_cnt; unfold Termination.dflag; cbn [Calculus.disposed]; lia.
    - (* LRetireChild *)
      destruct (life fn) as [| | |[|[k p t g|k p|mm] acc] w z] eqn:Hl; try discriminate.
      destruct (fibers γ mm) as [g|] eqn:Hg; [|discriminate].
      unheld H; destruct (disposed g) eqn:Hdg; [discriminate|]; injection H as <-.
      assert (Hmn : mm <> n) by (apply Own; cbn [acc_of]; left; reflexivity).
      assert (Hn0 : fibers (set_fiber Σ γ mm (mkFiber Σ (fcomp g) (fparent g) true (life g))) n
                    = Some fn).
      { cbn; unfold fupd; destruct (Nat.eqb_spec n mm); [congruence | exact Hn]. }
      intros fn' Hn'; rewrite Hn0 in Hn'; injection Hn' as <-.
      destruct (Hbf _ Hn0 eq_refl) as [Hb _].
      unfold muR; rewrite Hl, Hb; cbn [Termination.Wt wt].
      assert (Hf : childflag (set_fiber Σ γ mm (mkFiber Σ (fcomp g) (fparent g) true (life g))) mm = 0)
        by (unfold Termination.childflag; cbn; unfold fupd; rewrite Nat.eqb_refl; reflexivity).
      assert (Hf0 : childflag γ mm = 1)
        by (unfold Termination.childflag; rewrite Hg, Hdg; reflexivity).
      assert (Hm : Wt (set_fiber Σ γ mm (mkFiber Σ (fcomp g) (fparent g) true (life g))) acc
                   <= Wt γ acc).
      { apply Wt_mono; intros x _; unfold Termination.childflag; cbn; unfold fupd.
        destruct (Nat.eqb_spec x mm) as [->|_]; [rewrite Hg, Hdg; cbn; lia | apply Nat.le_refl]. }
      rewrite Hf, Hf0.
      destruct z; [|destruct (bt γ n)]; apply lt_cnt; lia.
    - (* LUnloaded *)
      destruct (life fn) as [| | |[|u acc] w z] eqn:Hl; try discriminate; injection H as <-.
      intros fn' Hn'; pose proof (Fin _ _ _ Hn') as ->; destruct (Hbf _ Hn' eq_refl) as [Hb _].
      unfold muR; cbn [life]; rewrite Hl, Hb; cbn [Termination.Wt].
      unfold Termination.dflag; cbn [Calculus.disposed].
      destruct z as [e|]; [apply lt_cnt; lia|].
      destruct (bt γ n); apply lt_cnt; lia.
    - (* LRemove *)
      destruct (life fn) as [z| | |] eqn:Hl; try discriminate.
      destruct (disposed fn) eqn:Hd; [|discriminate]; cbn in H.
      destruct (negb (has_child Σ γ n)); [|discriminate]; injection H as <-.
      intros fn'; cbn; unfold fupd; rewrite Nat.eqb_refl; discriminate.
  Qed.

  (** A stale fiber moving to Unloading. *)
  Lemma muR_drop_restart (γ : State) n fn acc w :
    RI γ -> WF (set_life Σ γ n fn (Unloading Σ acc w None)) -> fibers γ n = Some fn -> fresh γ fn = false ->
    (exists P, life fn = Loading Σ P acc w \/ life fn = Active Σ acc w) ->
    ltM (muR (set_life Σ γ n fn (Unloading Σ acc w None)) n
             (mkFiber Σ (fcomp fn) (fparent fn) (disposed fn) (Unloading Σ acc w None)))
        (muR γ n fn).
  Proof.
    intros I W' Hn F (P & Hl).
    pose proof (reffects_relife γ n fn (Unloading Σ acc w None) Hn) as EF.
    assert (Hn' : fibers (set_life Σ γ n fn (Unloading Σ acc w None)) n =
                  Some (mkFiber Σ (fcomp fn) (fparent fn) (disposed fn) (Unloading Σ acc w None)))
      by (rewrite fibers_set_life, Nat.eqb_refl; reflexivity).
    destruct (HS γ _ n fn n fn _ I W' EF Hn Hn Hn' eq_refl eq_refl eq_refl (le_n _)) as [Hb _].
    assert (Hw : Wt (set_life Σ γ n fn (Unloading Σ acc w None)) acc = Wt γ acc).
    { apply Wt_ext; intros x Hx; apply childflag_relife; [reflexivity|].
      apply (own_item_ne_r γ n fn x I Hn); destruct Hl as [Hl|Hl]; rewrite Hl; exact Hx. }
    unfold muR at 1; cbn [life]; rewrite Hb, Hw.
    unfold muR, rtis; rewrite F; cbn [andb].
    destruct Hl as [Hl|Hl]; rewrite Hl.
    - destruct (bt γ n); apply lt_lvl; lia.
    - destruct (bt γ n); [apply lt_cnt; lia | apply lt_lvl; lia].
  Qed.

  (** ** The measure of the other fibers of rank at most that of [n] *)
  Lemma muR_other (γ γ' : State) n fn m fm :
    RI γ -> WF γ' -> REffects γ γ' n fn -> fibers γ n = Some fn ->
    m <> n -> fibers γ m = Some fm -> frank fm <= frank fn ->
    fibers γ' m = Some fm /\ muR γ' m fm = muR γ m fm.
  Proof.
    intros I W' EF Hn Hmn Hm Hr.
    pose proof (lower_same_r γ γ' n fn m fm I EF Hn Hmn Hm Hr) as Hm'.
    split; [exact Hm'|].
    pose proof (target_stable_r γ γ' n fn m fm fm I EF Hn Hm Hm' eq_refl eq_refl Hr) as Ht.
    destruct (HS γ γ' n fn m fm fm I W' EF Hn Hm Hm' eq_refl eq_refl eq_refl Hr) as [Hb Hf].
    pose proof (HT γ I) as T.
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
          pose proof (tw_so _ _ _ _ T m fm x fx Hm Hx Hfx) as P1.
          pose proof (tw_so _ _ _ _ T n fn x fx Hn Hinn Hfx) as P2.
          congruence.
      - destruct (fibers γ' x) as [fx'|] eqn:Hfx'; [|reflexivity].
        destruct (E2 x fx' Hfx Hfx') as [Hxe _].
        pose proof (wf_spawn_lt K_eq_dec Σ prog γ (wf_tab γ γ (tw_wf _ _ _ _ T)) m fm x Hm Hx); lia. }
    unfold muR, rtis.
    destruct (life fm) as [[e|]|P acc w|acc w|acc w z] eqn:Hl.
    - reflexivity.
    - rewrite Hb; reflexivity.
    - rewrite Hf, (target_is_stable K_eq_dec Σ prog γ γ' m w Ht); reflexivity.
    - rewrite Hf, (target_is_stable K_eq_dec Σ prog γ γ' m w Ht), (Wt_ext Σ γ γ' acc); [reflexivity|].
      intros x Hx; apply Hfl; exact Hx.
    - rewrite Hb, (Wt_ext Σ γ γ' acc); [reflexivity|].
      intros x Hx; apply Hfl; exact Hx.
  Qed.

  (** ** The measure of a state *)
  Definition contribR (γ : State) (r m : nat) : list (@M K Σ C) :=
    match fibers γ m with
    | Some f => if Nat.eqb (frank f) r then [muR γ m f] else []
    | None => []
    end.

  Definition PhiR (γ : State) (r : nat) : list (@M K Σ C) :=
    flat_map (contribR γ r) (names Σ γ).

  Lemma PhiR_ext (γ : State) r M :
    WF γ -> next γ <= M -> PhiR γ r = flat_map (contribR γ r) (seq 0 M).
  Proof.
    intros W HM; unfold PhiR, names.
    replace M with (next γ + (M - next γ)) by lia.
    rewrite seq_app, flat_map_app.
    rewrite (fm_nil (contribR γ r) (seq (0 + next γ) _)); [rewrite app_nil_r; reflexivity|].
    intros x Hx; apply in_seq in Hx; unfold contribR.
    destruct (fibers γ x) eqn:E; [|reflexivity].
    apply (wf_names K_eq_dec Σ prog γ W) in E; lia.
  Qed.

  Local Notation ListDecM := (ListDec (@ltM K Σ C)).

  Theorem phiR_drop_gen (γ γ' : State) n fn :
    RI γ -> RI γ' -> REffects γ γ' n fn -> fibers γ n = Some fn ->
    (forall fn', fibers γ' n = Some fn' -> ltM (muR γ' n fn') (muR γ n fn)) ->
    lexG ListDecM Rb (PhiR γ') (PhiR γ).
  Proof.
    intros I I' EF Hn Hd.
    pose proof EF as (E1 & E2 & E3 & E5 & _).
    pose proof (wf_tab γ' γ' (tw_wf _ _ _ _ (HT γ' I'))) as W'0.
    set (r0 := frank fn).
    assert (P1 : forall r, r <= r0 -> forall m, (m <> n \/ r < r0) -> contribR γ' r m = contribR γ r m).
    { intros r Hr m Hc; unfold contribR.
      destruct (Nat.eq_dec m n) as [->|Hmn].
      - destruct Hc as [Hc|Hc]; [contradiction|].
        rewrite Hn.
        destruct (fibers γ' n) as [fn'|] eqn:Hn'.
        + destruct (E3 fn' eq_refl) as [Hc' _]; rewrite Hc'.
          destruct (Nat.eqb_spec (frank fn) r); [subst r0; lia | reflexivity].
        + destruct (Nat.eqb_spec (frank fn) r); [subst r0; lia | reflexivity].
      - destruct (fibers γ m) as [fm|] eqn:Hm.
        + destruct (Compare_dec.le_lt_dec (frank fm) r0) as [Hle|Hgt].
          * destruct (muR_other γ γ' n fn m fm I W'0 EF Hn Hmn Hm Hle) as [Hm' Hmu].
            rewrite Hm', Hmu; reflexivity.
          * destruct (E1 m fm Hmn Hm) as [Hm'|[Hm' _]]; rewrite Hm'; cbn [Calculus.comp];
              (destruct (Nat.eqb_spec (frank fm) r); [subst r0; lia | reflexivity]).
        + destruct (fibers γ' m) as [fm'|] eqn:Hm'; [|reflexivity].
          destruct (E2 m fm' Hm Hm') as [_ HS'].
          destruct (Nat.eqb_spec (frank fm') r); [subst r0; lia | reflexivity]. }
    set (N := next γ + next γ').
    pose proof (wf_tab γ γ (tw_wf _ _ _ _ (HT γ I))) as W.
    pose proof (wf_tab γ' γ' (tw_wf _ _ _ _ (HT γ' I'))) as W'.
    exists r0; split; [apply Hbnd|]; split.
    - intros i Hi.
      rewrite (PhiR_ext γ' i N W') by lia; rewrite (PhiR_ext γ i N W) by lia.
      apply fm_ext_in; intros m _; apply P1; [lia | right; exact Hi].
    - rewrite (PhiR_ext γ' r0 N W') by lia; rewrite (PhiR_ext γ r0 N W) by lia.
      apply (flat_map_ld _ _ _ _ n).
      + apply seq_NoDup.
      + apply in_seq; pose proof (wf_names K_eq_dec Σ prog γ W n fn Hn); lia.
      + intros m _ Hmn; apply P1; [lia | left; exact Hmn].
      + exists (muR γ n fn); unfold contribR; rewrite Hn; subst r0; rewrite Nat.eqb_refl.
        split; [reflexivity|].
        destruct (fibers γ' n) as [fn'|] eqn:Hn'; [|left; reflexivity].
        right; exists (muR γ' n fn').
        destruct (E3 fn' eq_refl) as [Hc _]; rewrite Hc, Nat.eqb_refl.
        split; [exact (Hd fn' eq_refl) | reflexivity].
  Qed.

  (** ** Preparing to begin leaves the measure *)
  Lemma phiR_prep (γ γ1 : State) n f :
    RI γ -> fibers γ n = Some f -> life f = Inactive Σ None -> bprep γ n f = Some γ1 ->
    forall r, PhiR γ1 r = PhiR γ r.
  Proof.
    intros I Hn Hl Hp r.
    destruct (HB γ γ1 n f I Hn Hl Hp)
      as (_ & Enx & Eb & Ef & (f1 & Hn1 & El1 & Ed1 & Er1 & _ & Ebt1) & Eo).
    assert (Hv : forall k, visible Σ γ1 k = visible Σ γ k).
    { intros k; unfold visible; rewrite Eb.
      destruct (binds γ k) as [b|]; [|reflexivity].
      destruct (Nat.eq_dec (owner Σ b) n) as [->|Hne].
      - rewrite Hn1, Hn, El1; reflexivity.
      - rewrite (Ef _ Hne); reflexivity. }
    assert (Hcf : forall x, childflag γ1 x = childflag γ x).
    { intros x; unfold Termination.childflag.
      destruct (Nat.eq_dec x n) as [->|Hne].
      - rewrite Hn1, Hn, Ed1; reflexivity.
      - rewrite (Ef _ Hne); reflexivity. }
    assert (Hwt : forall l, Wt γ1 l = Wt γ l) by (intros l; apply Wt_ext; intros x _; apply Hcf).
    unfold PhiR, names; rewrite Enx.
    apply fm_ext_in; intros m _; unfold contribR.
    destruct (Nat.eq_dec m n) as [->|Hmn].
    - rewrite Hn1, Hn, Er1.
      destruct (Nat.eqb (frank f) r); [|reflexivity].
      unfold muR; rewrite El1, Hl, Ebt1; unfold Termination.dflag; rewrite Ed1; reflexivity.
    - rewrite (Ef _ Hmn).
      destruct (fibers γ m) as [fm|] eqn:Hm; [|reflexivity].
      destruct (Nat.eqb (frank fm) r); [|reflexivity].
      destruct (Eo m fm Hmn Hm) as [Ebt Efr].
      assert (Etg : target γ1 m = target γ m).
      { unfold Calculus.target; rewrite (Ef _ Hmn), Hm.
        destruct (disposed fm); [reflexivity|].
        apply (resolve_stable Σ); intros k _; apply Hv. }
      unfold muR, rtis, target_is; rewrite Ebt, Etg, Efr.
      destruct (life fm); rewrite ?Hwt; reflexivity.
  Qed.

  (** ** Every extended lifecycle step decreases the measure *)
  Theorem phiR_drop (γ γ' : State) n ℓ :
    RI γ -> In ℓ (lifecycle_labels n) -> rlstep γ ℓ = Some γ' ->
    lexG ListDecM Rb (PhiR γ') (PhiR γ).
  Proof.
    intros I Hin H.
    pose proof (HRstep γ γ' n ℓ I Hin H) as I'.
    destruct (fibers γ n) as [fn|] eqn:Hn.
    2: { exfalso.
         assert (Hs : forall ℓ0, In ℓ0 (lifecycle_labels n) -> step γ ℓ0 = None)
           by (intros ℓ0 Hin0; exact (step_absent K_eq_dec Σ prog γ n ℓ0 Hn Hin0)).
         pose proof Hin as Hin0.
         cbn in Hin; destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];
           cbn [rlstep] in H; rewrite ?Hn in H; try discriminate H;
           rewrite (Hs _ Hin0) in H; discriminate H. }
    assert (Core : forall ℓ', In ℓ' (lifecycle_labels n) -> step γ ℓ' = Some γ' ->
              ((ℓ' = LBegin n \/ ℓ' = LStep n) -> fresh γ fn = true) ->
              lexG ListDecM Rb (PhiR γ') (PhiR γ)).
    { intros ℓ' Hin' St Fr.
      exact (phiR_drop_gen γ γ' n fn I I' (reffects_core γ γ' n ℓ' fn I Hin' St Hn) Hn
               (muR_drop_core γ γ' n ℓ' fn I Hin' St Hn Fr)). }
    pose proof Hin as Hin'.
    cbn in Hin; destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]].
    - (* X-Begin: prepare, then the core L-Begin *)
      cbn [rlstep] in H; rewrite Hn in H.
      destruct (life fn) as [[z|]| | |] eqn:Hl; try discriminate.
      destruct (bprep γ n fn) as [γ1|] eqn:Hp; [|discriminate].
      destruct (HB γ γ1 n fn I Hn Hl Hp) as (I1 & _ & _ & _ & (f1 & Hn1 & El1 & _ & Er1 & Fr1 & _) & _).
      pose proof (phiR_drop_gen γ1 γ' n f1 I1 I' (reffects_core γ1 γ' n _ f1 I1 Hin' H Hn1) Hn1
                    (muR_drop_core γ1 γ' n _ f1 I1 Hin' H Hn1 (fun _ => Fr1))) as (r & Hr & Heq & Hlt).
      exists r; split; [exact Hr|]; split.
      + intros i Hi; rewrite <- (phiR_prep γ γ1 n fn I Hn Hl Hp i); exact (Heq i Hi).
      + rewrite <- (phiR_prep γ γ1 n fn I Hn Hl Hp r); exact Hlt.
    - (* X-Step *)
      cbn [rlstep] in H; rewrite Hn in H.
      destruct (fresh γ fn) eqn:F; [|discriminate].
      exact (Core _ Hin' H (fun _ => eq_refl)).
    - (* X-Divert *)
      cbn [rlstep] in H; rewrite Hn in H.
      destruct (fresh γ fn) eqn:F; [exact (Core _ Hin' H (fun E => ltac:(destruct E; discriminate)))|].
      destruct (life fn) as [|P acc w| |] eqn:Hl; try discriminate; injection H as <-.
      apply (phiR_drop_gen γ _ n fn I I' (reffects_relife γ n fn _ Hn) Hn).
      intros fn'; rewrite fibers_set_life, Nat.eqb_refl; intros E; injection E as <-.
      exact (muR_drop_restart γ n fn acc w I (wf_tab _ _ (tw_wf _ _ _ _ (HT _ I'))) Hn F (ex_intro _ P (or_introl Hl))).
    - (* X-Leave *)
      cbn [rlstep] in H; rewrite Hn in H.
      destruct (fresh γ fn) eqn:F; [exact (Core _ Hin' H (fun E => ltac:(destruct E; discriminate)))|].
      destruct (life fn) as [| |acc w|] eqn:Hl; try discriminate; injection H as <-.
      apply (phiR_drop_gen γ _ n fn I I' (reffects_relife γ n fn _ Hn) Hn).
      intros fn'; rewrite fibers_set_life, Nat.eqb_refl; intros E; injection E as <-.
      exact (muR_drop_restart γ n fn acc w I (wf_tab _ _ (tw_wf _ _ _ _ (HT _ I'))) Hn F (ex_intro _ PDone (or_intror Hl))).
    - exact (Core _ Hin' H (fun E => ltac:(destruct E; discriminate))).
    - exact (Core _ Hin' H (fun E => ltac:(destruct E; discriminate))).
    - exact (Core _ Hin' H (fun E => ltac:(destruct E; discriminate))).
    - exact (Core _ Hin' H (fun E => ltac:(destruct E; discriminate))).
  Qed.

  (** ** Termination *)
  Definition RLStepRel (γ' γ : State) : Prop :=
    RI γ /\ exists n ℓ, In ℓ (lifecycle_labels n) /\ rlstep γ ℓ = Some γ'.

  Theorem rtermination (γ : State) : RI γ -> Acc RLStepRel γ.
  Proof.
    assert (G : forall v, Acc (lexG ListDecM Rb) v ->
                forall γ, RI γ -> (forall r, PhiR γ r = v r) -> Acc RLStepRel γ).
    { intros v Hacc; induction Hacc as [v _ IH]; intros γ0 I E.
      constructor; intros γ1 [I0 (n & ℓ & Hin & H)].
      destruct (phiR_drop γ0 γ1 n ℓ I0 Hin H) as (r & Hr & Heq & Hlt).
      apply (IH (PhiR γ1)); [| exact (HRstep γ0 γ1 n ℓ I0 Hin H) | intros; reflexivity].
      exists r; split; [exact Hr|]; split.
      - intros i Hi; rewrite <- E; apply Heq; exact Hi.
      - rewrite <- E; exact Hlt. }
    intros I.
    exact (G (PhiR γ) (lexG_wf _ (listdec_wf _ ltM_wf) Rb _) γ I (fun _ => eq_refl)).
  Qed.

  (** An extension's own step relation terminates when each of its
      lifecycle steps is an [rlstep] (the extensions name labels over their
      base components, so the step there is [rlstep] of the mapped label). *)
  Corollary rtermination_by (R : State -> State -> Prop) (γ : State) :
    (forall γ' γ, R γ' γ -> RLStepRel γ' γ) -> RI γ -> Acc R γ.
  Proof.
    intros Inc I.
    assert (G : forall x, Acc RLStepRel x -> Acc R x).
    { intros x Hx; induction Hx as [x _ IHx]; constructor; intros y Hy; apply IHx, Inc, Hy. }
    exact (G γ (rtermination γ I)).
  Qed.

  (** No infinite sequence of steps, each of which is an [rlstep] of a
      lifecycle label. *)
  Corollary rno_infinite_run {L : Type} (xs : State -> L -> option State) (lc : nat -> L -> Prop) (γ : State) :
    (forall γ γ' n ℓ, RI γ -> lc n ℓ -> xs γ ℓ = Some γ' -> RLStepRel γ' γ) -> RI γ ->
    ~ exists g : nat -> State, g 0 = γ /\
        forall i, exists n ℓ, lc n ℓ /\ xs (g i) ℓ = Some (g (S i)).
  Proof.
    intros Inc I (g & G0 & Gs).
    assert (Inv : forall i, RI (g i) /\ RLStepRel (g (S i)) (g i)).
    { induction i as [|i IH].
      - rewrite G0; destruct (Gs 0) as (n & ℓ & Hl & H); rewrite G0 in H.
        split; [exact I | exact (Inc γ _ n ℓ I Hl H)].
      - assert (I1 : RI (g (S i))).
        { destruct IH as [_ (I0 & n & ℓ & Hin & H)]; exact (HRstep _ _ n ℓ I0 Hin H). }
        destruct (Gs (S i)) as (n & ℓ & Hl & H).
        split; [exact I1 | exact (Inc _ _ n ℓ I1 Hl H)]. }
    assert (A : forall x, Acc RLStepRel x -> forall i, g i = x -> False).
    { intros x Hx; induction Hx as [x _ IHx]; intros i Ei.
      refine (IHx (g (S i)) _ (S i) eq_refl).
      rewrite <- Ei; exact (proj2 (Inv i)). }
    exact (A γ (rtermination γ I) 0 G0).
  Qed.

  (** ** No deadlock

      Stated with its own invariant [PI], weaker than what termination
      asks: well-formedness, unique pids, and a rank rising along the
      static [Above] and from a fiber to the children it holds spawn items
      for. No bound on the rank is needed (a state has finitely many
      fibers), no table from the extension either: the core lemma is
      applied to [rtab γ], which adds as handlers of [x] the components of
      [γ]'s fibers ranked above [x]. Plus two facts about preparing. *)
  Section RProgress.
    Variable PI : State -> Prop.
    Hypothesis HPW : forall γ, PI γ -> WF γ.
    Hypothesis HPU : forall γ, PI γ -> PidUnique Σ γ.
    Hypothesis HPA : forall γ, PI γ -> forall x y, Above Σ prog x y -> rank x < rank y.
    Hypothesis HPS : forall γ x f m fm, PI γ -> fibers γ x = Some f -> In (USpawn Σ m) (acc_of (life f)) ->
      fibers γ m = Some fm -> rank (fcomp f) < rank (fcomp fm).

    Definition comps_of (γ0 : State) : list C :=
      flat_map (fun m => match fibers γ0 m with Some fm => [fcomp fm] | None => [] end) (names Σ γ0).

    Definition rtab (γ0 : State) (x : C) : @Component K Σ C :=
      mkComponent (deps Σ (prog x)) (provs Σ (prog x)) (body Σ (prog x))
        (reacts Σ (prog x) ++ filter (fun c => Nat.ltb (rank x) (rank c)) (comps_of γ0)).

    Lemma step_rtab γ0 (γ : State) n ℓ :
      In ℓ (lifecycle_labels n) -> Calculus.step K_eq_dec Σ (rtab γ0) γ ℓ = step γ ℓ.
    Proof.
      cbn; intros Hin; destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]; reflexivity.
    Qed.

    Lemma wf_rtab γ0 (γ : State) : WF γ -> Preservation.WF K_eq_dec Σ (rtab γ0) γ.
    Proof. intros W; destruct W; split; assumption. Qed.

    Lemma inv2_rtab (γ : State) : PI γ -> Inv2 Σ (rtab γ) γ.
    Proof.
      intros Pi; split; [exact (HPU γ Pi)|].
      intros x f m fm Hx Hu Hm; right; cbn [reacts rtab]; apply in_or_app; right.
      apply filter_In; split; [|apply Nat.ltb_lt; exact (HPS γ x f m fm Pi Hx Hu Hm)].
      unfold comps_of; apply in_flat_map; exists m; split.
      - unfold names; apply in_seq; split; [lia|]; exact (wf_names _ _ _ _ (HPW γ Pi) m fm Hm).
      - rewrite Hm; left; reflexivity.
    Qed.

    Lemma above_rtab (γ : State) : PI γ -> forall x y, Above Σ (rtab γ) x y -> rank x < rank y.
    Proof.
      intros Pi x y [H|[H|H]].
      - apply (HPA γ Pi); left; exact H.
      - apply (HPA γ Pi); right; left; exact H.
      - cbn [reacts rtab] in H; apply in_app_or in H as [H|H].
        + apply (HPA γ Pi); right; right; exact H.
        + apply filter_In in H as [_ H]; apply Nat.ltb_lt; exact H.
    Qed.

    (** Preparing keeps the fiber's life, and [bt] is the target after it. *)
    Hypothesis HPB : forall (γ γ1 : State) n f,
      PI γ -> fibers γ n = Some f -> life f = Inactive Σ None -> bprep γ n f = Some γ1 ->
      exists f1, fibers γ1 n = Some f1 /\ life f1 = life f /\ bt γ n = target γ1 n.

    (** What a quiet state says of every fiber: none is Loading or
        Unloading, and the Active ones are fresh. *)
    Definition RQuietRest (γ : State) : Prop :=
      forall m fm, fibers γ m = Some fm ->
        match life fm with
        | Loading _ _ _ _ | Unloading _ _ _ _ => False
        | Active _ _ _ => fresh γ fm = true
        | Inactive _ _ => True
        end.

    (** Where preparing fails, choosing would give no target. *)
    Hypothesis HBN : forall (γ : State) n f,
      PI γ -> RQuietRest γ -> fibers γ n = Some f -> life f = Inactive Σ None -> disposed f = false ->
      bprep γ n f = None -> bt γ n = None.

    Definition rquiet (γ : State) : Prop :=
      forall n ℓ, In ℓ (lifecycle_labels n) -> rlstep γ ℓ = None.

    (** Settled in the re-selection sense: [bt] in place of [target] for
        an Inactive fiber, and an Active fiber's choice current. *)
    Definition rsettled_fiber (γ : State) n (f : Fiber) : Prop :=
      match life f with
      | Inactive _ (Some _) => disposed f = false
      | Inactive _ None => disposed f = false /\ bt γ n = None
      | Active _ _ w => target γ n = Some w /\ fresh γ f = true
      | _ => False
      end.

    Definition rsettled (γ : State) : Prop :=
      forall n f, fibers γ n = Some f -> rsettled_fiber γ n f.

    (** At a quiet state no core rule but [L-Begin] applies: a stale fiber
        that is Loading or Active would be moved by X-Divert or X-Leave,
        and the core [L-Step], [L-Divert], [L-Leave] apply to nothing
        else. *)
    Lemma rquiet_down (γ : State) : rquiet γ -> DownStuck K_eq_dec Σ (rtab γ) γ.
    Proof.
      intros Q n ℓ Hin Hne; rewrite (step_rtab γ γ n ℓ Hin).
      pose proof (Q n ℓ Hin) as E.
      destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]; try exact E.
      - contradiction.
      - cbn [rlstep] in E; cbn [Calculus.step].
        destruct (fibers γ n) as [f|] eqn:Hn; [|reflexivity].
        destruct (fresh γ f) eqn:F; [cbn [Calculus.step] in E; rewrite Hn in E; exact E|].
        destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try reflexivity.
        pose proof (Q n (LDivert n) ltac:(cbn; tauto)) as E2.
        cbn [rlstep] in E2; rewrite Hn, F, Hl in E2; discriminate.
      - cbn [rlstep] in E; cbn [Calculus.step].
        destruct (fibers γ n) as [f|] eqn:Hn; [|reflexivity].
        destruct (fresh γ f) eqn:F; [cbn [Calculus.step] in E; rewrite Hn in E; exact E|].
        destruct (life f) eqn:Hl; try reflexivity; discriminate.
      - cbn [rlstep] in E; cbn [Calculus.step].
        destruct (fibers γ n) as [f|] eqn:Hn; [|reflexivity].
        destruct (fresh γ f) eqn:F; [cbn [Calculus.step] in E; rewrite Hn in E; exact E|].
        destruct (life f) eqn:Hl; try reflexivity; discriminate.
    Qed.

    (** At a quiet state every fiber is settled: [Progress.down_stuck_in]
        for the table [rtab γ], plus the two places re-selection changes. *)
    Theorem rquiet_settled (γ : State) : PI γ -> rquiet γ -> rsettled γ.
    Proof.
      intros Pi Q.
      pose proof (down_stuck_in K_eq_dec Σ (rtab γ) γ (wf_rtab γ γ (HPW γ Pi)) (inv2_rtab γ Pi)
                    (present_wf_rank K_eq_dec Σ (rtab γ) rank γ (above_rtab γ Pi) (wf_rtab γ γ (HPW γ Pi)))
                    (rquiet_down γ Q)) as D.
      assert (AF : forall m fm acc w, fibers γ m = Some fm -> life fm = Active Σ acc w -> fresh γ fm = true).
      { intros m fm acc w Hm Hl; destruct (fresh γ fm) eqn:F; [reflexivity|].
        pose proof (Q m (LLeave m) ltac:(cbn; tauto)) as E.
        cbn [rlstep] in E; rewrite Hm, F, Hl in E; discriminate. }
      assert (QR : RQuietRest γ).
      { intros m fm Hm; pose proof (D m fm Hm) as Dm.
        destruct (life fm) eqn:Hl; try contradiction; [exact Logic.I | exact (AF m fm _ _ Hm Hl)]. }
      intros n f Hn; pose proof (D n f Hn) as Dn; unfold rsettled_fiber.
      destruct (life f) as [[e|]|P acc w|acc w|acc w z] eqn:Hl; try contradiction.
      - exact Dn.
      - split; [exact Dn|].
        pose proof (Q n (LBegin n) ltac:(cbn; tauto)) as E; cbn [rlstep] in E; rewrite Hn, Hl in E.
        destruct (bprep γ n f) as [γ1|] eqn:Hp; [|exact (HBN γ n f Pi QR Hn Hl Dn Hp)].
        destruct (HPB γ γ1 n f Pi Hn Hl Hp) as (f1 & Hn1 & Hl1 & ->).
        cbn [Calculus.step] in E; rewrite Hn1, Hl1, Hl in E.
        destruct (target γ1 n); [discriminate | reflexivity].
      - split; [exact Dn | exact (AF n f acc w Hn Hl)].
    Qed.

    (** The same for an extension's own step, whose lifecycle labels are
        mapped onto the [rlstep] ones (the extensions name labels over
        their base components). *)
    Corollary rquiet_settled_by {L : Type} (xs : State -> L -> option State) (xl : State -> L -> Label)
        (lc : nat -> L -> Prop) (γ : State) :
      (forall n ℓ, In ℓ (lifecycle_labels n) -> exists x, lc n x /\ xl γ x = ℓ) ->
      (forall n x, lc n x -> xs γ x = rlstep γ (xl γ x)) ->
      PI γ -> (forall n x, lc n x -> xs γ x = None) -> rsettled γ.
    Proof.
      intros Hsur Hstep Pi Q; apply (rquiet_settled γ Pi).
      intros n ℓ Hin; destruct (Hsur n ℓ Hin) as (x & Hx & <-).
      rewrite <- (Hstep n x Hx); exact (Q n x Hx).
    Qed.
  End RProgress.
  (** ** Control confluence

      Two final states reached from one start agree on everything the core
      control confluence speaks of, once they agree on what each fiber
      keeps along a run ([stat], with the provided keys a function of it):
      the same fibers, the same of them Active, the same keys visible, and
      every key bound by the same fiber. The argument is the rank
      induction of keys' [ScopedConf.v]: at a quiet state with no failure
      a fiber is Active iff [bt] is defined ([ract_bt]), and [bt] reads
      only the visibility of keys related to the fiber's component by
      [Rel], whose providers rank lower ([HRel]; [HBT]). *)
  Section RConfluence.
    Variable FI : State -> Prop.
    Hypothesis HFW : forall γ, FI γ -> WF γ.
    Hypothesis HF0 : forall γ, FI γ -> CInv0 K_eq_dec Σ prog γ.
    Hypothesis HFbt : forall (γ : State) n f, FI γ -> fibers γ n = Some f -> fresh γ f = true -> bt γ n = target γ n.

    Variable Stat : Type.
    Variable stat : C -> Stat.
    Hypothesis Hprovs : forall x y, stat x = stat y -> provs Σ (prog x) = provs Σ (prog y).

    Variable Rel : C -> K -> Prop.
    Hypothesis HRel : forall c c' k, Rel c k -> In k (provs Σ (prog c')) -> rank c' < rank c.

    (** What a run keeps of its start: every fiber was there with the same
        [stat] and disposal flag, and no undisposed fiber left. *)
    Definition RStatic (γ0 γ : State) : Prop :=
      (forall n f, fibers γ n = Some f ->
         exists f0, fibers γ0 n = Some f0 /\ stat (fcomp f) = stat (fcomp f0) /\ disposed f = disposed f0) /\
      (forall n f0, fibers γ0 n = Some f0 -> disposed f0 = false -> exists f, fibers γ n = Some f).

    Definition Vis (γ : State) (k : K) : Prop := exists p, visible Σ γ k = Some p.

    Definition StatAgree (γ1 γ2 : State) : Prop :=
      (forall n, (exists f, fibers γ1 n = Some f) <-> (exists f, fibers γ2 n = Some f)) /\
      (forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
         stat (fcomp f1) = stat (fcomp f2) /\ disposed f1 = disposed f2).

    Hypothesis HBT : forall (γ1 γ2 : State) n f1 f2,
      FI γ1 -> FI γ2 -> StatAgree γ1 γ2 -> fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
      (forall k, Rel (fcomp f1) k -> (Vis γ1 k <-> Vis γ2 k)) ->
      (bt γ1 n <> None <-> bt γ2 n <> None).

    Lemma rshape (γ : State) n f :
      rsettled γ -> NoFailed Σ γ -> fibers γ n = Some f ->
      disposed f = false /\
      ((life f = Inactive Σ None /\ bt γ n = None) \/
       (exists acc w, life f = Active Σ acc w /\ target γ n = Some w /\ fresh γ f = true)).
    Proof.
      intros St NF Hn; pose proof (St n f Hn) as Sf; unfold rsettled_fiber in Sf.
      destruct (life f) as [[e|]|P acc w|acc w|acc w z] eqn:Hl.
      - exfalso; exact (NF n f e Hn Hl).
      - destruct Sf as [Hd Hb]; split; [exact Hd | left; auto].
      - destruct Sf.
      - destruct Sf as [Ht F]; split.
        + unfold Calculus.target in Ht; rewrite Hn in Ht; destruct (disposed f); [discriminate | reflexivity].
        + right; exists acc, w; auto.
      - destruct Sf.
    Qed.

    (** At a quiet state with no failure, a fiber is Active iff choosing
        would give it a target. *)
    Lemma ract_bt (γ : State) n f :
      FI γ -> rsettled γ -> NoFailed Σ γ -> fibers γ n = Some f ->
      (is_active Σ (life f) = true <-> bt γ n <> None).
    Proof.
      intros I St NF Hn.
      destruct (rshape γ n f St NF Hn) as [_ [[Hl Hb]|(acc & w & Hl & Ht & F)]].
      - rewrite Hl; split; [discriminate | intros E; contradiction].
      - rewrite Hl; split; [intros _ | reflexivity].
        rewrite (HFbt γ n f I Hn F), Ht; discriminate.
    Qed.

    (** A key is visible iff an Active fiber may provide it. *)
    Lemma rvis (γ : State) k :
      FI γ -> (Vis γ k <-> exists m fm, fibers γ m = Some fm /\ is_active Σ (life fm) = true /\
                                         In k (provs Σ (prog (fcomp fm)))).
    Proof.
      intros I; split.
      - intros [p Hv]; unfold visible in Hv.
        destruct (binds γ k) as [b|] eqn:Hb; [|discriminate].
        destruct (fibers γ (owner Σ b)) as [fo|] eqn:Ho; [|discriminate].
        destruct (is_active Σ (life fo)) eqn:Ha; [|discriminate].
        destruct (wf_bind K_eq_dec Σ prog γ (HFW γ I) k b Hb) as (fo' & Ho' & _ & Hko & _).
        rewrite Ho in Ho'; injection Ho' as <-.
        exists (owner Σ b), fo; repeat split; auto; exact (kmem_In K_eq_dec k _ Hko).
      - intros (m & fm & Hm & Ha & Hk).
        destruct (active_binds K_eq_dec Σ prog γ m fm k (HF0 γ I) Hm Ha Hk) as (b & Hb & Ho).
        exists (pid Σ b); unfold visible; rewrite Hb, Ho, Hm, Ha; reflexivity.
    Qed.

    (** A key is bound by [m] iff [m] is Active and may provide it. *)
    Lemma rowner (γ : State) k m :
      FI γ -> rsettled γ -> NoFailed Σ γ ->
      (option_map (owner Σ) (binds γ k) = Some m <->
       exists fm, fibers γ m = Some fm /\ is_active Σ (life fm) = true /\ In k (provs Σ (prog (fcomp fm)))).
    Proof.
      intros I St NF; split.
      - destruct (binds γ k) as [b|] eqn:Hb; cbn; [intros [= <-] | discriminate].
        destruct (wf_bind K_eq_dec Σ prog γ (HFW γ I) k b Hb) as (fo & Ho & Hio & Hko & _).
        exists fo; split; [exact Ho|]; split; [|exact (kmem_In K_eq_dec k _ Hko)].
        destruct (rshape γ _ fo St NF Ho) as [_ [[Hl _]|(acc & w & Hl & _)]];
          rewrite Hl in *; [discriminate | reflexivity].
      - intros (fm & Hm & Ha & Hk).
        destruct (active_binds K_eq_dec Σ prog γ m fm k (HF0 γ I) Hm Ha Hk) as (b & Hb & Ho).
        rewrite Hb; cbn; congruence.
    Qed.

    (** Two final states of runs from one start. *)
    Theorem rcontrol_confluence (γ0 γ1 γ2 : State) :
      RStatic γ0 γ1 -> RStatic γ0 γ2 -> FI γ1 -> FI γ2 -> rsettled γ1 -> rsettled γ2 ->
      NoFailed Σ γ1 -> NoFailed Σ γ2 ->
      StatAgree γ1 γ2 /\
      (forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
         is_active Σ (life f1) = is_active Σ (life f2)) /\
      (forall k, Vis γ1 k <-> Vis γ2 k) /\
      (forall k, option_map (owner Σ) (binds γ1 k) = option_map (owner Σ) (binds γ2 k)).
    Proof.
      intros [T1 U1] [T2 U2] C1 C2 St1 St2 NF1 NF2.
      assert (Dom : forall n, (exists f, fibers γ1 n = Some f) <-> (exists f, fibers γ2 n = Some f)).
      { assert (Pres : forall γ, RStatic γ0 γ -> rsettled γ -> NoFailed Σ γ ->
                  forall n, (exists f, fibers γ n = Some f) <->
                            exists f0, fibers γ0 n = Some f0 /\ disposed f0 = false).
        { intros γ [Ta Ub] St NF n; split.
          - intros [f Hf]; destruct (Ta n f Hf) as (f0 & H0 & _ & Hd).
            exists f0; split; [exact H0|].
            rewrite <- Hd; exact (proj1 (rshape γ n f St NF Hf)).
          - intros (f0 & H0 & Hd); exact (Ub n f0 H0 Hd). }
        intros n; rewrite (Pres γ1 (conj T1 U1) St1 NF1 n), (Pres γ2 (conj T2 U2) St2 NF2 n); reflexivity. }
      assert (Sta : forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
                stat (fcomp f1) = stat (fcomp f2) /\ disposed f1 = disposed f2).
      { intros n f1 f2 H1 H2.
        destruct (T1 n f1 H1) as (f0 & H0 & Hs1 & Hd1).
        destruct (T2 n f2 H2) as (f0' & H0' & Hs2 & Hd2).
        rewrite H0 in H0'; injection H0' as <-; split; congruence. }
      assert (SA : StatAgree γ1 γ2) by (split; [exact Dom | exact Sta]).
      (* visibility of a key from the activity of its providers *)
      assert (VisFrom : forall k,
                (forall m fm1 fm2, fibers γ1 m = Some fm1 -> fibers γ2 m = Some fm2 ->
                   In k (provs Σ (prog (fcomp fm1))) -> is_active Σ (life fm1) = is_active Σ (life fm2)) ->
                (Vis γ1 k <-> Vis γ2 k)).
      { intros k HA; rewrite (rvis γ1 k C1), (rvis γ2 k C2).
        split; intros (m & fm & Hm & Ha & Hk).
        - destruct (proj1 (Dom m) (ex_intro _ fm Hm)) as [fm2 Hm2].
          destruct (Sta m fm fm2 Hm Hm2) as (Es & _).
          exists m, fm2; split; [exact Hm2|]; split; [rewrite <- (HA m fm fm2 Hm Hm2 Hk); exact Ha|].
          rewrite <- (Hprovs _ _ Es); exact Hk.
        - destruct (proj2 (Dom m) (ex_intro _ fm Hm)) as [fm1 Hm1].
          destruct (Sta m fm1 fm Hm1 Hm) as (Es & _).
          rewrite <- (Hprovs _ _ Es) in Hk.
          exists m, fm1; split; [exact Hm1|]; split; [rewrite (HA m fm1 fm Hm1 Hm Hk); exact Ha | exact Hk]. }
      (* activity agrees, by induction on the rank *)
      assert (Act : forall r n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
                rank (fcomp f1) < r -> is_active Σ (life f1) = is_active Σ (life f2)).
      { induction r as [|r IH]; intros n f1 f2 H1 H2 Hr; [lia|].
        assert (Ebt : bt γ1 n <> None <-> bt γ2 n <> None).
        { apply (HBT γ1 γ2 n f1 f2 C1 C2 SA H1 H2).
          intros k Hk; apply VisFrom; intros m fm1 fm2 Hm1 Hm2 Hp.
          apply (IH m fm1 fm2 Hm1 Hm2).
          pose proof (HRel _ _ k Hk Hp); lia. }
        pose proof (ract_bt γ1 n f1 C1 St1 NF1 H1) as A1.
        pose proof (ract_bt γ2 n f2 C2 St2 NF2 H2) as A2.
        destruct (is_active Σ (life f1)), (is_active Σ (life f2)); try reflexivity; exfalso.
        - discriminate (proj2 A2 (proj1 Ebt (proj1 A1 eq_refl))).
        - discriminate (proj2 A1 (proj2 Ebt (proj1 A2 eq_refl))). }
      assert (ActAll : forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
                is_active Σ (life f1) = is_active Σ (life f2))
        by (intros n f1 f2 H1 H2; exact (Act (S (rank (fcomp f1))) n f1 f2 H1 H2 ltac:(lia))).
      assert (VisAll : forall k, Vis γ1 k <-> Vis γ2 k)
        by (intros k; apply VisFrom; intros m fm1 fm2 Hm1 Hm2 _; exact (ActAll m fm1 fm2 Hm1 Hm2)).
      split; [exact SA|]; split; [exact ActAll|]; split; [exact VisAll|].
      intros k.
      assert (O : forall m, option_map (owner Σ) (binds γ1 k) = Some m <->
                            option_map (owner Σ) (binds γ2 k) = Some m).
      { intros m; rewrite (rowner γ1 k m C1 St1 NF1), (rowner γ2 k m C2 St2 NF2).
        split; intros (fm & Hm & Ha & Hp).
        - destruct (proj1 (Dom m) (ex_intro _ fm Hm)) as [fm2 Hm2].
          destruct (Sta m fm fm2 Hm Hm2) as (Es & _).
          exists fm2; split; [exact Hm2|]; split; [rewrite <- (ActAll m fm fm2 Hm Hm2); exact Ha|].
          rewrite <- (Hprovs _ _ Es); exact Hp.
        - destruct (proj2 (Dom m) (ex_intro _ fm Hm)) as [fm1 Hm1].
          destruct (Sta m fm1 fm Hm1 Hm) as (Es & _).
          exists fm1; split; [exact Hm1|]; split; [rewrite (ActAll m fm1 fm Hm1 Hm); exact Ha|].
          rewrite (Hprovs _ _ Es); exact Hp. }
      destruct (option_map (owner Σ) (binds γ1 k)) as [m1|] eqn:O1,
               (option_map (owner Σ) (binds γ2 k)) as [m2|] eqn:O2; try reflexivity.
      + pose proof (proj1 (O m1) eq_refl) as E; congruence.
      + pose proof (proj1 (O m1) eq_refl) as E; congruence.
      + pose proof (proj2 (O m2) eq_refl) as E; congruence.
    Qed.
  End RConfluence.
End Reselect.
