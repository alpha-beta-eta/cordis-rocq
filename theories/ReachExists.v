(** * L4 in existential form (docs/properties/LOCALITY.md, section 3.2)

    [ReachOnce.reach_L4] bounds every schedule after one input at a
    settled state; [ReachTwice] shows the bound fails for some schedules
    once a second input arrives before the first has settled. What
    survives is the existential form: from any state the invariants hold
    at, however many inputs are in flight, some lifecycle run reaches a
    quiet state with every fiber beginning at most once
    ([reach_L4_exists], and [reach_L4_reachable] from the initial state).

    The schedule is "tear down, then build up". First take every
    lifecycle step but [L-Begin] until none applies ([run_until]). There
    nothing is Loading or Unloading, nothing is disposed, and every Active
    fiber agrees with its target ([Progress.down_stuck]): that is
    [ReachOnce.UInv], so from there on nothing leaves and no fiber begins
    twice ([ReachOnce.u_count]), whatever order the rest takes. The first
    phase begins nothing.

    Like [reach_L4], this asks no spawn in component bodies ([Hns]); it
    is used only by the second phase. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Progress Termination TermWF.
From Cordis Require Confluence ReachOnce.
Import ListNotations.

Section ReachExists.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation run_labels := (run_labels K_eq_dec Σ prog).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation begins := (@ReachOnce.begins C).
  Local Notation Lifecycle := (@ReachOnce.Lifecycle C).

  Variable rank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Hypothesis Hbnd : forall c, rank c <= Rb.
  Hypothesis Hns : forall c c', ~ SpawnIn Σ c' (cbody c).

  Local Notation TInvW := (TInvW K_eq_dec Σ prog).

  Lemma tinv_run (γ γ' : State) ls : TInvW γ -> run_labels γ ls = Some γ' -> TInvW γ'.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ T H; cbn in H; [congruence|].
    destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
    exact (IH γ1 (tinvw_step K_eq_dec Σ prog γ γ1 ℓ T Hs) H).
  Qed.

  (** ** Running a class of lifecycle steps until none applies *)
  Section Until.
    Variable ok : @Label C -> bool.

    Definition enabled_ok (γ : State) : bool :=
      existsb (fun n => existsb (fun ℓ => ok ℓ && match step γ ℓ with Some _ => true | None => false end)
                                (lifecycle_labels n)) (names Σ γ).

    Lemma run_until (γ : State) :
      TInvW γ -> exists ls δ,
        Lifecycle ls /\ (forall ℓ, In ℓ ls -> ok ℓ = true) /\ run_labels γ ls = Some δ /\
        forall n ℓ, In ℓ (lifecycle_labels n) -> ok ℓ = true -> step δ ℓ = None.
    Proof.
      intros T.
      pose proof (termination_wf K_eq_dec Σ prog rank Rb Hrank Hbnd γ T) as A.
      revert T; induction A as [γ _ IH]; intros T.
      pose proof (tw_wf K_eq_dec Σ prog γ T) as W.
      destruct (enabled_ok γ) eqn:E.
      - apply existsb_exists in E as (n & _ & E).
        apply existsb_exists in E as (ℓ & Hin & E).
        apply andb_true_iff in E as [Hok E].
        destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
        destruct (IH γ1 (conj T (ex_intro _ n (ex_intro _ ℓ (conj Hin Hs))))
                     (tinvw_step K_eq_dec Σ prog γ γ1 ℓ T Hs)) as (ls & δ & Hl & Ho & Hr & Hst).
        exists (ℓ :: ls), δ; split; [|split; [|split]].
        + intros ℓ' [<-|H]; [exists n; exact Hin | exact (Hl ℓ' H)].
        + intros ℓ' [<-|H]; [exact Hok | exact (Ho ℓ' H)].
        + cbn; rewrite Hs; exact Hr.
        + exact Hst.
      - exists [], γ; split; [intros ℓ []|split; [intros ℓ []|split; [reflexivity|]]].
        intros n ℓ Hin Hok.
        destruct (fibers γ n) as [f|] eqn:Hn; [|exact (step_absent K_eq_dec Σ prog γ n ℓ Hn Hin)].
        destruct (step γ ℓ) as [γ'|] eqn:Hs; [|reflexivity].
        exfalso; apply (proj2 (not_true_iff_false _) E), existsb_exists.
        exists n; split; [exact (in_names K_eq_dec Σ prog γ n f W Hn)|].
        apply existsb_exists; exists ℓ; split; [exact Hin | rewrite Hok, Hs; reflexivity].
    Qed.
  End Until.

  Definition notbegin (ℓ : @Label C) : bool := match ℓ with LBegin _ => false | _ => true end.

  Lemma begins_none n (ls : list (@Label C)) : (forall ℓ, In ℓ ls -> notbegin ℓ = true) -> begins n ls = 0.
  Proof.
    induction ls as [|ℓ ls IH]; intros H; [reflexivity|].
    pose proof (H ℓ (or_introl eq_refl)) as Hℓ.
    destruct ℓ; cbn [begins]; try discriminate; apply IH; intros ℓ' H'; exact (H ℓ' (or_intror H')).
  Qed.

  Lemma begins_app n (l1 l2 : list (@Label C)) : begins n (l1 ++ l2) = begins n l1 + begins n l2.
  Proof.
    induction l1 as [|ℓ l1 IH]; [reflexivity|].
    destruct ℓ; cbn [app begins]; rewrite IH; try reflexivity; lia.
  Qed.

  Lemma run_app' (γ γm γ' : State) l1 l2 :
    run_labels γ l1 = Some γm -> run_labels γm l2 = Some γ' -> run_labels γ (l1 ++ l2) = Some γ'.
  Proof.
    revert γ; induction l1 as [|ℓ l1 IH]; intros γ H1 H2; cbn in *; [congruence|].
    destruct (step γ ℓ) as [γ1|]; [exact (IH γ1 H1 H2) | discriminate].
  Qed.

  (** ** Where the first phase stops, the up phase starts *)
  Lemma stuck_uinv (δ : State) :
    TInvW δ -> (forall n ℓ, In ℓ (lifecycle_labels n) -> notbegin ℓ = true -> step δ ℓ = None) ->
    ReachOnce.UInv K_eq_dec Σ prog δ.
  Proof.
    intros T S.
    assert (D : DownStuck K_eq_dec Σ prog δ).
    { intros n ℓ Hin Hne; apply (S n ℓ Hin).
      destruct ℓ; try reflexivity; exfalso; apply Hne; cbn in Hin; intuition congruence. }
    pose proof (down_stuck K_eq_dec Σ prog (Confluence.Hwf Σ prog rank Rb Hrank Hbnd) δ
                  (tw_wf _ _ _ _ T) (tw_inv2 _ _ _ _ T) D) as G.
    split; [exact T| | | |].
    - intros y fy acc w Hy Hl; pose proof (G y fy Hy) as Gy; rewrite Hl in Gy; exact Gy.
    - intros y fy P acc w Hy Hl; pose proof (G y fy Hy) as Gy; rewrite Hl in Gy; contradiction.
    - intros y fy acc w z Hy Hl; pose proof (G y fy Hy) as Gy; rewrite Hl in Gy; contradiction.
    - intros y fy Hy; pose proof (G y fy Hy) as Gy.
      destruct (life fy) as [z|P acc w|acc w|acc w z] eqn:Hl; try contradiction; [exact Gy|].
      exact (ReachOnce.undisposed Σ prog δ y fy w Hy Gy).
  Qed.

  (** ** L4, existential form *)
  Theorem reach_L4_exists (γ : State) :
    TInvW γ -> exists ld lu γ',
      Lifecycle (ld ++ lu) /\ run_labels γ (ld ++ lu) = Some γ' /\ quiet K_eq_dec Σ prog γ' /\
      (forall n, begins n ld = 0) /\ (forall n, begins n (ld ++ lu) <= 1).
  Proof.
    intros T.
    destruct (run_until notbegin γ T) as (ld & δ & Hld & Hnb & Hrd & Hst).
    pose proof (tinv_run γ δ ld T Hrd) as Tδ.
    destruct (run_until (fun _ => true) δ Tδ) as (lu & γ' & Hlu & _ & Hru & Hq).
    exists ld, lu, γ'; split; [|split; [|split; [|split]]].
    - intros ℓ H; apply in_app_or in H as [H|H]; [exact (Hld ℓ H) | exact (Hlu ℓ H)].
    - exact (run_app' γ δ γ' ld lu Hrd Hru).
    - intros n ℓ Hin; exact (Hq n ℓ Hin eq_refl).
    - intros n; exact (begins_none n ld Hnb).
    - intros n; rewrite begins_app, (begins_none n ld Hnb); cbn [Nat.add].
      exact (proj1 (ReachOnce.u_count K_eq_dec Σ prog rank Hrank Hns δ lu γ' n
                      (stuck_uinv δ Tδ Hst) Hlu Hru)).
  Qed.

  (** From any reachable state: whatever inputs, reactions and lifecycle
      steps led there, and whatever is still in flight. *)
  Corollary reach_L4_reachable ls (γ : State) :
    run_labels (@init K Σ C) ls = Some γ -> exists ld lu γ',
      Lifecycle (ld ++ lu) /\ run_labels γ (ld ++ lu) = Some γ' /\ quiet K_eq_dec Σ prog γ' /\
      (forall n, begins n ld = 0) /\ (forall n, begins n (ld ++ lu) <= 1).
  Proof.
    intros H; exact (reach_L4_exists γ (tinvw_reachable K_eq_dec Σ prog ls γ H)).
  Qed.

  (** ** L4 for every teardown-first run

      The schedule class behind [reach_L4_exists]: the first [L-Begin]
      happens only once no other lifecycle step applies; after that
      anything goes. Every run of this class, from any state meeting
      [TInvW] and whatever inputs are in flight, begins each fiber at most
      once. Bodies may spawn if the run is safe from its first [L-Begin]
      on: [ReachSafe.reach_L4_tfirst_safe], of which this is the case
      without spawn. *)
  Inductive TFirst : State -> list (@Label C) -> Prop :=
  | tf_nil γ : TFirst γ []
  | tf_begin γ n ls :
      (forall m ℓ, In ℓ (lifecycle_labels m) -> notbegin ℓ = true -> step γ ℓ = None) ->
      TFirst γ (LBegin n :: ls)
  | tf_other γ ℓ γ1 ls : notbegin ℓ = true -> step γ ℓ = Some γ1 -> TFirst γ1 ls -> TFirst γ (ℓ :: ls).

  Theorem reach_L4_tfirst (γ γ' : State) ls n :
    TInvW γ -> TFirst γ ls -> Lifecycle ls -> run_labels γ ls = Some γ' -> begins n ls <= 1.
  Proof.
    intros T H; revert γ' T; induction H as [γ|γ m ls Hst|γ ℓ γ1 ls Hnb Hs H IH]; intros γ' T Hl Hr.
    - cbn; lia.
    - exact (proj1 (ReachOnce.u_count K_eq_dec Σ prog rank Hrank Hns γ (LBegin m :: ls) γ' n
                      (stuck_uinv γ T Hst) Hl Hr)).
    - cbn [run_labels] in Hr; rewrite Hs in Hr.
      assert (E : begins n (ℓ :: ls) = begins n ls) by (destruct ℓ; try discriminate; reflexivity).
      rewrite E; apply (IH γ' (tinvw_step K_eq_dec Σ prog γ γ1 ℓ T Hs)); [|exact Hr].
      intros ℓ' H'; exact (Hl ℓ' (or_intror H')).
  Qed.
End ReachExists.
