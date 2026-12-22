(** * Live-loc layer 1 needs a bound on the rank of [U] (review 4, item RE8)

    [LiveLoc.finitely_many_U] asks, besides a rank strictly increasing
    along [Above] inside [U] ([Hrank]), a bound [Rb] on it ([Hbnd]). The
    conclusion does not mention [Rb]; the bound serves the lexicographic
    measure ([Termination.lexR]). It cannot be dropped: a well-founded
    [Above] is not enough.

    [cprog] is the table over [nat] where component [i] does nothing but
    spawn component [i + 1]. Take [U] to be every component. All the other
    hypotheses of [finitely_many_U] hold: no keys at all ([Hdep], [Hcop]),
    [U] is closed under spawning ([Hkid]), every body is bounded by 1
    ([HK]), and [rank i = i] increases along [Above] ([Hrank]); [Above] is
    even well founded in the converse direction asked by [Progress.v]
    (each component is above only its predecessor). The execution [ex]
    inserts component 0 and then lets fiber [j] begin and spawn fiber
    [j + 1], for every [j]: lifecycle steps only, every one a step of a
    fiber of [U] ([live_loc_needs_bound]). And no rank increasing along
    [Above] is bounded on [U] ([cprog_rank_unbounded]), so [Hbnd] cannot be
    met by another choice of rank: the bound is what rules this out.

    Read with the review's question: a bound depending on the execution
    (the components reachable from [e 0] by spawning) does not help either,
    since here those are all of [nat]. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Termination Progress Confluence LiveLoc.
Import ListNotations.

Section Unbounded.
  Context (Σ : Service).

  Definition ue (x y : unit) : {x = y} + {x <> y}.
  Proof. left; destruct x, y; reflexivity. Defined.

  (** Component [i] spawns component [i + 1]. *)
  Definition cprog (i : nat) : @Component unit Σ nat :=
    mkComponent [] [] (PSpawn (S i) PDone) [].

  Local Notation State := (@State unit Σ nat).
  Local Notation step := (step ue Σ cprog).
  Local Notation fibers := (fibers Σ).
  Local Notation next := (next Σ).

  Definition ub (_ : nat) : bool := true.
  Definition crank (i : nat) : nat := i.

  Lemma conflict_false (γ : State) c : conflict ue Σ cprog γ c = false.
  Proof.
    unfold conflict; induction (names Σ γ) as [|m l IH]; cbn; [reflexivity|].
    destruct (fibers γ m); exact IH.
  Qed.

  (** The execution: insert [0], then fiber [j] begins and spawns. *)
  Definition γ0 : State :=
    match step (init Σ) (OInsert 0) with Some γ => γ | None => init Σ end.

  Lemma step0 : step (init Σ) (OInsert 0) = Some γ0.
  Proof. reflexivity. Qed.

  Definition lab (i : nat) : @Label nat :=
    if Nat.even i then LBegin (Nat.div2 i) else LStep (Nat.div2 i).

  Fixpoint ex (i : nat) : State :=
    match i with
    | 0 => γ0
    | S i' => match step (ex i') (lab i') with Some γ => γ | None => ex i' end
    end.

  Lemma ex_S i : ex (S i) = match step (ex i) (lab i) with Some γ => γ | None => ex i end.
  Proof. reflexivity. Qed.

  Lemma lab_even j : lab (2 * j) = LBegin j.
  Proof. unfold lab; rewrite Nat.even_mul; cbn [Nat.even orb]; rewrite Nat.div2_double; reflexivity. Qed.

  Lemma lab_odd j : lab (S (2 * j)) = LStep j.
  Proof.
    unfold lab; rewrite Nat.even_succ; unfold Nat.odd; rewrite Nat.even_mul; cbn [Nat.even orb negb].
    rewrite Nat.div2_succ_double; reflexivity.
  Qed.

  Definition Ready (j : nat) (γ : State) : Prop :=
    next γ = S j /\ exists p, fibers γ j = Some (mkFiber Σ j p false (Inactive Σ None)).

  Lemma ready0 : Ready 0 γ0.
  Proof. split; [reflexivity | exists None; reflexivity]. Qed.

  Lemma step_begin j (γ : State) : Ready j γ ->
    exists γ' p, step γ (LBegin j) = Some γ' /\ next γ' = S j /\
      fibers γ' j = Some (mkFiber Σ j p false (Loading Σ (PSpawn (S j) PDone) [] [])).
  Proof.
    intros (Hn & p & Hf).
    eexists; exists p; split; [unfold step, target; rewrite Hf; reflexivity|].
    split; [cbn; exact Hn|].
    cbn; unfold fupd; rewrite Nat.eqb_refl; reflexivity.
  Qed.

  Lemma step_spawn j p (γ : State) :
    next γ = S j -> fibers γ j = Some (mkFiber Σ j p false (Loading Σ (PSpawn (S j) PDone) [] [])) ->
    exists γ', step γ (LStep j) = Some γ' /\ Ready (S j) γ'.
  Proof.
    intros Hn Hf.
    eexists; split.
    - unfold step; rewrite Hf; cbn [life may_step].
      unfold load_step; rewrite conflict_false; reflexivity.
    - split; [cbn; rewrite Hn; reflexivity|].
      exists (Some j); cbn; unfold fupd.
      destruct (Nat.eqb_spec (S j) j) as [E|_]; [lia|].
      rewrite Hn, Nat.eqb_refl; reflexivity.
  Qed.

  Lemma ex_ready j : Ready j (ex (2 * j)).
  Proof.
    induction j as [|j IH]; [exact ready0|].
    destruct (step_begin j _ IH) as (γ1 & p & H1 & N1 & F1).
    assert (E1 : ex (S (2 * j)) = γ1) by (rewrite ex_S, lab_even, H1; reflexivity).
    destruct (step_spawn j p γ1 N1 F1) as (γ2 & H2 & R2).
    replace (2 * S j) with (S (S (2 * j))) by lia.
    rewrite ex_S, E1, lab_odd, H2; exact R2.
  Qed.

  Lemma ex_ok i :
    step (ex i) (lab i) = Some (ex (S i)) /\
    exists n f, In (lab i) (lifecycle_labels n) /\ fibers (ex i) n = Some f.
  Proof.
    destruct (Nat.Even_or_Odd i) as [[j ->]|[j ->]].
    - destruct (ex_ready j) as [Hn (p & Hf)].
      destruct (step_begin j _ (ex_ready j)) as (γ1 & p1 & H1 & _ & _).
      rewrite ex_S, lab_even, H1; split; [reflexivity|].
      exists j, (mkFiber Σ j p false (Inactive Σ None)); split; [left; reflexivity | exact Hf].
    - replace (2 * j + 1) with (S (2 * j)) by lia.
      destruct (step_begin j _ (ex_ready j)) as (γ1 & p & H1 & N1 & F1).
      assert (E1 : ex (S (2 * j)) = γ1) by (rewrite ex_S, lab_even, H1; reflexivity).
      destruct (step_spawn j p γ1 N1 F1) as (γ2 & H2 & _).
      rewrite (ex_S (S (2 * j))), E1, lab_odd, H2; split; [reflexivity|].
      exists j, (mkFiber Σ j p false (Loading Σ (PSpawn (S j) PDone) [] [])).
      split; [right; left; reflexivity | exact F1].
  Qed.

  Lemma above_succ c c' : Above Σ cprog c c' -> c' = S c.
  Proof.
    intros [(k & [] & _)|[H|[]]].
    inversion H as [P| | |c'' P H']; [reflexivity|].
    inversion H'.
  Qed.

  (** No rank increasing along [Above] is bounded. *)
  Theorem cprog_rank_unbounded (rank : nat -> nat) :
    (forall c c', Above Σ cprog c c' -> rank c < rank c') -> forall Rb, ~ (forall c, rank c <= Rb).
  Proof.
    intros Hr Rb Hb.
    assert (G : forall i, i <= rank i).
    { induction i as [|i IH]; [lia|].
      assert (A : Above Σ cprog i (S i)) by (right; left; apply spi_here).
      pose proof (Hr i (S i) A); lia. }
    pose proof (G (S Rb)); pose proof (Hb (S Rb)); lia.
  Qed.

  (** Every hypothesis of [finitely_many_U] but [Hbnd] holds, and its
      conclusion fails. *)
  Theorem live_loc_needs_bound :
    (forall c c' k, ub c = true -> In k (deps Σ (cprog c)) -> In k (provs Σ (cprog c')) -> ub c' = true) /\
    (forall c c' k, ub c = true -> In k (provs Σ (cprog c)) -> In k (provs Σ (cprog c')) -> ub c' = true) /\
    (forall c c', Spawns Σ cprog c c' -> ub c = ub c') /\
    (forall c, ub c = true -> Bounded Σ 1 (body Σ (cprog c))) /\
    (forall c c', ub c = true -> ub c' = true -> Above Σ cprog c c' -> crank c < crank c') /\
    LExec ue Σ cprog ex (fun i => Some (lab i)) /\
    LInv ue Σ cprog ub 1 (ex 0) /\
    (forall i, exists j, i <= j /\ UStep Σ ub ex (fun i => Some (lab i)) j).
  Proof.
    assert (Hdep : forall c c' k, ub c = true -> In k (deps Σ (cprog c)) -> In k (provs Σ (cprog c')) -> ub c' = true)
      by (intros c c' k _ []).
    assert (Hcop : forall c c' k, ub c = true -> In k (provs Σ (cprog c)) -> In k (provs Σ (cprog c')) -> ub c' = true)
      by (intros c c' k _ []).
    assert (Hkid : forall c c', Spawns Σ cprog c c' -> ub c = ub c') by reflexivity.
    assert (HK : forall c, ub c = true -> Bounded Σ 1 (body Σ (cprog c)))
      by (intros c _; apply bd_spawn, bd_done).
    split; [exact Hdep|]; split; [exact Hcop|]; split; [exact Hkid|]; split; [exact HK|]; split.
    { intros c c' _ _ H; rewrite (above_succ c c' H); unfold crank; lia. }
    split.
    { intros i; cbn beta iota.
      destruct (ex_ok i) as [H (n & f & Hin & _)]; split; [exists n; exact Hin | exact H]. }
    split.
    { exact (linv_step ue Σ cprog ub Hdep Hcop Hkid 1 HK _ _ _ (linv_init ue Σ cprog ub 1) step0). }
    intros i; exists i; split; [lia|].
    destruct (ex_ok i) as [_ (n & f & Hin & Hf)].
    exists (lab i), n, f; split; [reflexivity|]; split; [exact Hin|]; split; [exact Hf | reflexivity].
  Qed.
End Unbounded.
