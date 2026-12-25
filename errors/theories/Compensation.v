(** * The compensation that settling replaced (edsl/FREER.md 34.8, 35)

    Before [Load.settling], the EDSL adapter on the fork line (fork core
    [4.0.0-rc.16+fork.7]) split an asynchronous acquisition into a task
    that waits for it and an effect that commits it. When the task
    returned while the load was still current, the handle was handed to
    the program and recorded as pending. If the load was abandoned before
    the commit effect ran, the program went no further, so the commit
    never happened. The handle was then released only when the same fiber
    began its next load.

    This file models that runtime:

    - [cpend]: acquisitions in flight (as in [Settling]);
    - [ret]: acquisitions that came back to a current load, not yet
      committed;
    - [orph]: acquisitions whose load was abandoned between the two; they
      are released when their fiber next begins ([LBegin]).

    Its core part is still a core execution ([crun_erase]). But the
    acquisitions in [orph] were never steps of that execution: the journal
    does not have them, so [all_unloaded_exact] says nothing about them.
    [Example.orphan_outlives] is a run of a two-component table in which
    the dependent is disposed between return and commit. At its end both
    fibers are removed and the journal is empty, while the acquisition is
    still held. Only the next [LBegin] of its fiber would release it, and
    the core refuses to begin a fiber that is not there
    ([Example.begin_needs_fiber]; fresh fibers take new names).
    [Settling.settling_exact] rules out the same end for the
    settling runtime: there, once nothing is installed, nothing is held.

    The run is reproduced in JS by [edsl/test/settle.mjs]: on fork
    [82c36b2] with the adapter of cordis-rocq [18a8032], disposing the
    dependent zero or one microtask after its acquisition came back leaves
    it held (edsl/FREER.md 35). *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Summary.
From CordisErr Require Import Settling.
From CordisErr Require AsyncAcquire.
Import ListNotations.

Section Compensation.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Label := (@Label C).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation turned := (turned K_eq_dec Σ prog).

  Record CState : Type := mkC { core : State; cpend : list nat; ret : list nat; orph : list nat }.

  Definition cinit : CState := mkC (@init K Σ C) [] [] [].

  (** A fiber's own step, divert and restart wait while its acquisition is
      in flight or came back uncommitted (its [apply] has not returned). *)
  Definition cwaits (p r : list nat) (ℓ : Label) : bool :=
    match ℓ with
    | LStep n | LDivert n | ORestart n => mem n p || mem n r
    | _ => false
    end.

  (** The next load of a fiber releases what its abandoned load left. *)
  Definition reclaim (ℓ : Label) (o : list nat) : list nat :=
    match ℓ with LBegin n => remove Nat.eq_dec n o | _ => o end.

  Inductive cstep : CState -> CState -> Prop :=
  | c_issue γ p r o n :
      AsyncAcquire.AtOp Σ γ n -> ~ In n p -> ~ In n r ->
      cstep (mkC γ p r o) (mkC γ (n :: p) r o)
  (** It comes back to a current load: handed to the program, uncommitted. *)
  | c_return γ p r o n :
      In n p -> turned γ n = false ->
      cstep (mkC γ p r o) (mkC γ (remove Nat.eq_dec n p) (n :: r) o)
  (** It comes back to an abandoned load: released at once. *)
  | c_drop γ p r o n :
      In n p -> turned γ n = true ->
      cstep (mkC γ p r o) (mkC γ (remove Nat.eq_dec n p) r o)
  (** The commit effect, while the load is still current. *)
  | c_commit γ p r o n γ' :
      In n r -> turned γ n = false -> step γ (LStep n) = Some γ' ->
      cstep (mkC γ p r o) (mkC γ' p (remove Nat.eq_dec n r) o)
  (** The load was abandoned before the commit: the program goes no
      further, the handle waits for the fiber's next load. *)
  | c_abandon γ p r o n :
      In n r -> turned γ n = true ->
      cstep (mkC γ p r o) (mkC γ p (remove Nat.eq_dec n r) (n :: o))
  | c_other γ p r o ℓ γ' :
      cwaits p r ℓ = false -> step γ ℓ = Some γ' ->
      cstep (mkC γ p r o) (mkC γ' p r (reclaim ℓ o)).

  Inductive crun : CState -> CState -> Prop :=
  | cr_nil σ : crun σ σ
  | cr_cons σ σ1 σ2 : cstep σ σ1 -> crun σ1 σ2 -> crun σ σ2.

  Theorem crun_erase σ σ' :
    crun σ σ' -> exists ls, run_labels K_eq_dec Σ prog (core σ) ls = Some (core σ').
  Proof.
    intros R; induction R as [σ|σ σ1 σ2 S _ (ls & IH)]; [exists []; reflexivity|].
    destruct S as [γ p r o n|γ p r o n|γ p r o n|γ p r o n γ' _ _ H|γ p r o n|γ p r o ℓ γ' _ H];
      cbn [core] in *;
      solve [exists ls; exact IH
            | exists (LStep n :: ls); cbn [run_labels]; rewrite H; exact IH
            | exists (ℓ :: ls); cbn [run_labels]; rewrite H; exact IH].
  Qed.
End Compensation.

(** ** A held acquisition with no fiber left *)
Module Example.
  (** One service, a read-only bool; its one operation stands for the
      acquisition. *)
  Definition RS : Service := {|
    St := bool; st_eq := eq; st_eq_equiv := (@RelationClasses.eq_equivalence bool);
    Op := unit; Out := bool;
    run := fun _ _ s => Some (s, fun x => x, s) |}.

  (** [true]: a provider of key 0. [false]: a dependent on key 0 whose
      program is the acquisition. *)
  Definition prg (c : bool) : @Component nat RS bool :=
    if c then @mkComponent nat RS bool [] [0] (PProvide 0 (true : St RS) PDone) []
    else @mkComponent nat RS bool [0] [] (POp 0 (tt : Op RS) (fun _ => PDone)) [].

  Local Notation cstep := (cstep Nat.eq_dec RS prg).
  Local Notation crun := (crun Nat.eq_dec RS prg).
  Local Notation cinit := (@cinit nat RS bool).

  (** The provider starts and becomes Active; the dependent begins and
      issues its acquisition, which comes back while the load is current.
      Then the dependent is disposed before the commit: the load is
      abandoned, the handle is orphaned. Both fibers unload and are
      removed. *)
  Theorem orphan_outlives :
    exists σ, crun cinit σ /\
      (forall n, fibers RS (core RS σ) n = None) /\
      (forall t, oplog RS (core RS σ) t = None) /\
      orph RS σ = [2].
  Proof.
    eexists; split.
    { (* provider: insert, begin, provide, done *)
      eapply cr_cons; [apply (c_other _ _ _ _ _ _ _ (OInsert true)); [reflexivity | cbv; reflexivity]|].
      eapply cr_cons; [apply (c_other _ _ _ _ _ _ _ (LBegin 0)); [reflexivity | cbv; reflexivity]|].
      eapply cr_cons; [apply (c_other _ _ _ _ _ _ _ (LStep 0)); [reflexivity | cbv; reflexivity]|].
      eapply cr_cons; [apply (c_other _ _ _ _ _ _ _ (LStep 0)); [reflexivity | cbv; reflexivity]|].
      (* dependent: insert, begin, issue *)
      eapply cr_cons; [apply (c_other _ _ _ _ _ _ _ (OInsert false)); [reflexivity | cbv; reflexivity]|].
      eapply cr_cons; [apply (c_other _ _ _ _ _ _ _ (LBegin 2)); [reflexivity | cbv; reflexivity]|].
      eapply cr_cons; [apply (c_issue _ _ _ _ _ _ _ 2); [do 6 eexists; split; [cbv; reflexivity | reflexivity] | cbn; tauto | cbn; tauto]|].
      (* it comes back to the current load *)
      eapply cr_cons; [apply (c_return _ _ _ _ _ _ _ 2); [left; reflexivity | cbv; reflexivity]|].
      (* the dependent is disposed before the commit *)
      eapply cr_cons; [apply (c_other _ _ _ _ _ _ _ (ODispose 2)); [reflexivity | cbv; reflexivity]|].
      eapply cr_cons; [apply (c_abandon _ _ _ _ _ _ _ 2); [left; reflexivity | cbv; reflexivity]|].
      (* it unloads with nothing on its stack and is removed *)
      eapply cr_cons; [apply (c_other _ _ _ _ _ _ _ (LDivert 2)); [reflexivity | cbv; reflexivity]|].
      eapply cr_cons; [apply (c_other _ _ _ _ _ _ _ (LUnloaded 2)); [reflexivity | cbv; reflexivity]|].
      eapply cr_cons; [apply (c_other _ _ _ _ _ _ _ (LRemove 2)); [reflexivity | cbv; reflexivity]|].
      (* the provider goes too *)
      eapply cr_cons; [apply (c_other _ _ _ _ _ _ _ (ODispose 0)); [reflexivity | cbv; reflexivity]|].
      eapply cr_cons; [apply (c_other _ _ _ _ _ _ _ (LLeave 0)); [reflexivity | cbv; reflexivity]|].
      eapply cr_cons; [apply (c_other _ _ _ _ _ _ _ (LUndo 0)); [reflexivity | cbv; reflexivity]|].
      eapply cr_cons; [apply (c_other _ _ _ _ _ _ _ (LUnloaded 0)); [reflexivity | cbv; reflexivity]|].
      eapply cr_cons; [apply (c_other _ _ _ _ _ _ _ (LRemove 0)); [reflexivity | cbv; reflexivity]|].
      apply cr_nil. }
    cbn; split; [|split; [|reflexivity]].
    - intros n; cbv.
      repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
    - intros t; reflexivity.
  Qed.

  (** The fiber that would release it is gone for good: no step of the
      core begins a fiber that is not there. *)
  Lemma begin_needs_fiber (γ : State RS) n :
    fibers RS γ n = None -> Calculus.step Nat.eq_dec RS prg γ (LBegin n) = None.
  Proof. intros H; cbn [Calculus.step]; rewrite H; reflexivity. Qed.
End Example.

Print Assumptions crun_erase.
Print Assumptions Example.orphan_outlives.
