(** * L4 fails with spawn, already for one input (docs/properties/LOCALITY.md, section 3.2)

    [ReachOnce.reach_L4] assumes no component body spawns. Here one input
    at a settled state, then a run of lifecycle steps, and a fiber begins
    twice; every other hypothesis of [reach_L4] holds ([spawn_hyps]).

    Five components, two keys, no operations. [A] spawns [G] and [P] and
    then fails; [G] provides [j]; [Y] declares [j] and spawns a [P]; [P]
    provides [k]; [D] declares [k]. At the settled state [g0] only [Y] and
    [D] are present, both waiting (nothing provides [j] or [k]). The input
    inserts [A]. [A] spawns [G] and [P], both load, so [D] begins against
    [P] and [Y] begins against [G]. Then [A] fails: rolling back it
    retires [P], [D] leaves, [P] unloads and is removed. [G] is retired
    later, so [Y] is still loading against it; [Y]'s spawn of a new [P]
    no longer conflicts, the new [P] loads, and [D] begins again
    ([twice]).

    Without spawn a loading fiber's failure removes nothing visible: its
    provisions are visible only once it is Active. With spawn its
    children are Active while it is still loading, so its rollback can
    take visible bindings away in the middle of the up phase that
    [ReachOnce] relies on. Counting by canonical name ([SpawnConf.CN])
    does not help: [D] is top level. *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses.
From Cordis Require Import Prelude Service Calculus Preservation Progress Termination.
From Cordis Require Reach ReachOnce Counterexamples.ReactRace Counterexamples.ReachTwice ReachRank Confluence.
Import ListNotations.

Definition ΣT : Service := ReachTwice.ΣT.

Definition kj : nat := 0.
Definition kk : nat := 1.

(** Component 0 is [A], 1 is [G], 2 is [Y], 3 is [P], 4 is [D]. *)
Definition progS (c : nat) : @Component nat ΣT nat :=
  match c with
  | 0 => mkComponent [] [] (PSpawn 1 (PSpawn 3 PFail)) []
  | 1 => mkComponent [] [kj] (PProvide kj (tt : St ΣT) PDone) []
  | 2 => mkComponent [kj] [] (PSpawn 3 PDone) []
  | 3 => mkComponent [] [kk] (PProvide kk (tt : St ΣT) PDone) []
  | 4 => mkComponent [kk] [] PDone []
  | _ => mkComponent [] [] PDone []
  end.

Definition rankS (c : nat) : nat := Nat.min c 5.

Lemma hypS_HK : forall c, Bounded ΣT 2 (body ΣT (progS c)).
Proof. intros [|[|[|[|[|c]]]]]; cbn; repeat constructor. Qed.

Lemma hypS_rank : forall c c', Above ΣT progS c c' -> rankS c < rankS c'.
Proof.
  intros c c' [(k & Hp & Hd)|[Hs|Hr]].
  - destruct c as [|[|[|[|[|c]]]]]; cbn in Hp; try contradiction;
      destruct Hp as [<-|[]]; destruct c' as [|[|[|[|[|c']]]]]; cbn in Hd;
      repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] | H : False |- _ => destruct H end;
      cbv in *; first [discriminate | lia].
  - destruct c as [|[|[|[|[|c]]]]]; cbn in Hs;
      repeat match goal with H : SpawnIn _ _ _ |- _ => inversion H; clear H; subst end;
      cbv; lia.
  - destruct c as [|[|[|[|[|c]]]]]; cbn in Hr; contradiction.
Qed.

Local Notation ST := (@State nat ΣT nat).
Notation stepS := (Calculus.step Nat.eq_dec ΣT progS).
Notation runS := (Calculus.run_labels Nat.eq_dec ΣT progS).
Definition get (o : option ST) : ST := match o with Some γ => γ | None => @init nat ΣT nat end.

Lemma run_get (γ : ST) L : runS γ L <> None -> runS γ L = Some (get (runS γ L)).
Proof. destruct (runS γ L); [reflexivity | congruence]. Qed.

Lemma step_get (γ : ST) ℓ : stepS γ ℓ <> None -> stepS γ ℓ = Some (get (stepS γ ℓ)).
Proof. destruct (stepS γ ℓ); [reflexivity | congruence]. Qed.

(** [Y] is fiber 0, [D] fiber 1; both wait. *)
Definition g0 : ST := get (runS (@init nat ΣT nat) [OInsert 2; OInsert 4]).

(** The input: insert [A] (fiber 2). *)
Definition g1 : ST := get (stepS g0 (OInsert 0)).

(** [A] spawns [G] (fiber 3) and [P] (fiber 4); [G] provides [j] (pid 5),
    [P] provides [k] (pid 6); [D] begins against [P], [Y] against [G].
    [A] fails and retires [P]; [D] leaves, [P] unloads and is removed.
    [Y] spawns a new [P] (fiber 7), which provides [k] (pid 8), and [D]
    begins again. *)
Definition run1 : list (@Label nat) :=
  [LBegin 2; LStep 2; LStep 2;
   LBegin 3; LStep 3; LStep 3;
   LBegin 4; LStep 4; LStep 4;
   LBegin 1; LStep 1;
   LBegin 0;
   LStep 2; LRetireChild 2; LLeave 4; LLeave 1; LUnloaded 1;
   LUndo 4; LUnloaded 4; LRemove 4;
   LStep 0; LBegin 7; LStep 7; LStep 7;
   LBegin 1].

Definition gr : ST := get (runS g1 run1).

Ltac nn := vm_compute; discriminate.

Lemma tinv_g0 : TInv Nat.eq_dec ΣT progS 2 g0.
Proof.
  assert (H : forall L (γ : ST), TInv Nat.eq_dec ΣT progS 2 γ -> runS γ L <> None ->
                TInv Nat.eq_dec ΣT progS 2 (get (runS γ L))).
  { induction L as [|ℓ L IH]; intros γ T Hr; cbn in Hr |- *; [exact T|].
    destruct (stepS γ ℓ) as [γ1|] eqn:Hs; [|congruence].
    exact (IH γ1 (tinv_step Nat.eq_dec ΣT progS 2 hypS_HK γ γ1 ℓ T Hs) Hr). }
  apply H; [exact (tinv_init Nat.eq_dec ΣT progS 2) | nn].
Qed.

Lemma lifecycle_of (L : list (@Label nat)) :
  forallb ReactRace.lifeb L = true -> @ReachOnce.Lifecycle nat L.
Proof.
  intros H ℓ Hin; pose proof (proj1 (forallb_forall _ _) H ℓ Hin) as Hl.
  destruct ℓ; cbn in Hl; try discriminate; eexists; cbn; tauto.
Qed.

(** Every hypothesis of [reach_L4] except the absence of spawn. *)
Lemma spawn_hyps :
  (forall c, Bounded ΣT 2 (body ΣT (progS c))) /\
  (forall c c', Above ΣT progS c c' -> rankS c < rankS c') /\
  TInv Nat.eq_dec ΣT progS 2 g0 /\ settled ΣT progS g0 /\
  Reach.InputAt ΣT g0 (OInsert 0) (next ΣT g0) /\ stepS g0 (OInsert 0) = Some g1 /\
  SpawnIn ΣT 3 (body ΣT (progS 2)).
Proof.
  split; [exact hypS_HK|]; split; [exact hypS_rank|].
  split; [exact tinv_g0|].
  split; [apply (ReachTwice.settledb_ok Nat.eq_dec ΣT progS _ (t_wf _ _ _ _ _ tinv_g0));
          vm_compute; reflexivity|].
  split; [left; exists 0; split; reflexivity|].
  split; [apply step_get; nn|].
  cbn; repeat constructor.
Qed.

(** One input at a settled state, then lifecycle steps only, and fiber 1
    ([D]) begins twice. *)
Theorem twice :
  ReachOnce.Lifecycle run1 /\ runS g1 run1 = Some gr /\ ReachOnce.begins 1 run1 = 2.
Proof.
  split; [apply lifecycle_of; vm_compute; reflexivity|].
  split; [apply run_get; nn|].
  vm_compute; reflexivity.
Qed.

(** ** With spawn, rank-ordered scheduling does not help either

    [ReachRank.reach_L4_rank] assumes no body spawns. Here bodies spawn, and a lowest-rank-first run begins a
    fiber twice. Four components: [X] provides [x] and spawns a [P];
    [P] provides [k]; [D] declares [k]; [R] declares [x]. Ranks follow the
    numbering: [X] 0, [P] 1, [D] 2, [R] 3. At the settled [h0], [X], its
    child [P] and [R] are Active. Two inputs: insert [D], restart [X].
    [X] is now unloading but held by [R], which still resolves [x]; it can
    take no step. [P] is still Active and visible, so [D], of lower rank
    than [R], begins first. Once [R] has left, [X] retires [P], [D] leaves,
    [X] reloads and spawns a new [P], and [D] begins again ([twice_rank]).
    Every step is taken by a fiber of least rank among those with a step
    ([lowrunb]). The held parent is the gap: it has no step, yet it will
    later take away a child of lower rank than the fiber now beginning. *)

Definition kx : nat := 0.

(** Component 0 is [X], 1 is [P], 2 is [D], 3 is [R]. *)
Definition progR (c : nat) : @Component nat ΣT nat :=
  match c with
  | 0 => mkComponent [] [kx] (PProvide kx (tt : St ΣT) (PSpawn 1 PDone)) []
  | 1 => mkComponent [] [kk] (PProvide kk (tt : St ΣT) PDone) []
  | 2 => mkComponent [kk] [] PDone []
  | 3 => mkComponent [kx] [] PDone []
  | _ => mkComponent [] [] PDone []
  end.

Definition rankR (c : nat) : nat := Nat.min c 4.

Lemma hypR_HK : forall c, Bounded ΣT 2 (body ΣT (progR c)).
Proof. intros [|[|[|[|c]]]]; cbn; repeat constructor. Qed.

Lemma hypR_rank : forall c c', Above ΣT progR c c' -> rankR c < rankR c'.
Proof.
  intros c c' [(k & Hp & Hd)|[Hs|Hr]].
  - destruct c as [|[|[|[|c]]]]; cbn in Hp; try contradiction;
      destruct Hp as [<-|[]]; destruct c' as [|[|[|[|c']]]]; cbn in Hd;
      repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] | H : False |- _ => destruct H end;
      cbv in *; first [discriminate | lia].
  - destruct c as [|[|[|[|c]]]]; cbn in Hs;
      repeat match goal with H : SpawnIn _ _ _ |- _ => inversion H; clear H; subst end;
      cbv; lia.
  - destruct c as [|[|[|[|c]]]]; cbn in Hr; contradiction.
Qed.

Notation stepR := (Calculus.step Nat.eq_dec ΣT progR).
Notation runR := (Calculus.run_labels Nat.eq_dec ΣT progR).

(** [X] is fiber 0, [R] fiber 1, [P] fiber 3 (pids 2 and 4). *)
Definition h0 : ST := get (runR (@init nat ΣT nat)
  [OInsert 0; OInsert 3; LBegin 0; LStep 0; LStep 0; LStep 0; LBegin 3; LStep 3; LStep 3; LBegin 1; LStep 1]).

(** Insert [D] (fiber 5), restart [X]. *)
Definition h2 : ST := get (runR h0 [OInsert 2; ORestart 0]).

Definition run2 : list (@Label nat) :=
  [LBegin 5; LStep 5;
   LLeave 1; LUnloaded 1;
   LRetireChild 0; LLeave 3; LLeave 5; LUnloaded 5;
   LUndo 3; LUnloaded 3; LRemove 3;
   LUndo 0; LUndo 0; LUnloaded 0;
   LBegin 0; LStep 0; LStep 0; LStep 0;
   LBegin 7; LStep 7; LStep 7;
   LBegin 5].

(** Checking that every step is of a fiber of least rank. *)
Definition label_fiber (ℓ : @Label nat) : option nat :=
  match ℓ with
  | LBegin n | LStep n | LDivert n | LLeave n | LUndo n | LRetireChild n | LUnloaded n | LRemove n => Some n
  | _ => None
  end.

Definition lowestb (γ : ST) (x : nat) : bool :=
  match fibers ΣT γ x with
  | Some fx =>
      forallb (fun m => match fibers ΣT γ m with
                        | Some fm =>
                            if rankR (comp ΣT fm) <? rankR (comp ΣT fx)
                            then forallb (fun ℓ => match stepR γ ℓ with Some _ => false | None => true end)
                                         (@lifecycle_labels nat m)
                            else true
                        | None => true
                        end) (names ΣT γ)
  | None => false
  end.

Fixpoint lowrunb (γ : ST) (ls : list (@Label nat)) : bool :=
  match ls with
  | [] => true
  | ℓ :: ls' =>
      match label_fiber ℓ, stepR γ ℓ with
      | Some x, Some γ1 => lowestb γ x && lowrunb γ1 ls'
      | _, _ => false
      end
  end.

Lemma label_fiber_in ℓ x : label_fiber ℓ = Some x -> In ℓ (@lifecycle_labels nat x).
Proof. destruct ℓ; cbn; intros [= <-]; tauto. Qed.

Lemma lowestb_ok (γ : ST) x :
  WF Nat.eq_dec ΣT progR γ -> lowestb γ x = true -> ReachRank.Lowest Nat.eq_dec ΣT progR rankR γ x.
Proof.
  intros W H fx m fm ℓ Hx Hm Hr Hin; unfold lowestb in H; rewrite Hx in H.
  pose proof (proj1 (forallb_forall _ _) H m (in_names Nat.eq_dec ΣT progR γ m fm W Hm)) as Hm'.
  cbn beta in Hm'; rewrite Hm in Hm'; apply Nat.ltb_lt in Hr; rewrite Hr in Hm'.
  pose proof (proj1 (forallb_forall _ _) Hm' ℓ Hin) as Hl; cbn beta in Hl.
  destruct (stepR γ ℓ); [discriminate | reflexivity].
Qed.

Lemma lowrunb_ok ls : forall (γ : ST), WF Nat.eq_dec ΣT progR γ -> lowrunb γ ls = true ->
  ReachRank.LowRun Nat.eq_dec ΣT progR rankR γ ls.
Proof.
  induction ls as [|ℓ ls IH]; intros γ W H; [constructor|]; cbn in H.
  destruct (label_fiber ℓ) as [x|] eqn:Hx; [|discriminate].
  destruct (stepR γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
  apply andb_true_iff in H as [H1 H2].
  apply (ReachRank.lw_cons _ _ _ _ γ ℓ x γ1 ls (label_fiber_in ℓ x Hx) (lowestb_ok γ x W H1) Hs).
  exact (IH γ1 (preservation Nat.eq_dec ΣT progR _ _ _ W Hs) H2).
Qed.

Lemma wf_h2 : WF Nat.eq_dec ΣT progR h2.
Proof.
  assert (G : forall L (γ : ST), WF Nat.eq_dec ΣT progR γ -> runR γ L <> None ->
                WF Nat.eq_dec ΣT progR (get (runR γ L))).
  { intros L γ W Hr; destruct (runR γ L) as [γ'|] eqn:E; [|congruence].
    exact (ReactRace.run_wf Nat.eq_dec ΣT progR _ _ _ W E). }
  unfold h2; apply G; [|vm_compute; discriminate].
  unfold h0; apply G; [exact (Preservation.wf_init _ _ _) | vm_compute; discriminate].
Qed.

(** A lowest-rank-first run after two inputs at a settled state, in which
    fiber 5 ([D]) begins twice; [h2] has a spawn item, [X]'s. *)
Theorem twice_rank :
  ReachRank.LowRun Nat.eq_dec ΣT progR rankR h2 run2 /\
  runR h2 run2 <> None /\ ReachOnce.begins 5 run2 = 2 /\
  ~ Confluence.NoSpawnInv ΣT h2.
Proof.
  split; [apply lowrunb_ok; [exact wf_h2 | vm_compute; reflexivity]|].
  split; [vm_compute; discriminate|].
  split; [vm_compute; reflexivity|].
  intros N.
  assert (E : exists f, fibers ΣT h2 0 = Some f /\ In (USpawn ΣT 3) (acc_of ΣT (life ΣT f))).
  { eexists; split; [vm_compute; reflexivity | vm_compute; tauto]. }
  destruct E as (f & Hf & Hin); exact (N 0 f 3 Hf Hin).
Qed.
