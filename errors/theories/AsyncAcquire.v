(** * An asynchronous acquisition is one atomic step (edsl/PROTOTYPE.md 10.14)

    In the runtime an acquisition may have to wait for the outside world
    (a port bound, a connection open): [acquire] returns a promise, the
    fiber is marked pending, and only when the answer comes is the step
    taken, committing the acquisition onto the undo stack or failing. While
    an acquisition is in flight the fiber neither diverts nor restarts
    ([rt.js]: [Manager.step] looks at [pending] first; a restart waits for
    the commit, [restartAfter]). Everything else goes on.

    This file models that runtime over the core calculus and shows it adds
    nothing: a pending set beside the core state, an issue step that only
    marks a fiber at an operation, a commit step that is the core [LStep],
    and every other core step unless it is the step, divert or restart of
    a pending fiber.

    - [loading_frame]: a step whose subject is another fiber leaves a
      Loading fiber as it was;
    - [rinv_step]: pending fibers stay Loading at their operation;
    - [rstep_erase], [rrun_erase], [rreach_reachable]: every runtime
      execution, with the issue steps erased, is a core execution, so
      every core theorem holds of the states it reaches (in particular
      the exact resource outcome of [ResourceExactness.v]: each physical
      acquisition that happens is an [LStep]);
    - [commit_enabled]: a pending acquisition can always land, whatever
      happened to the target meanwhile (the core's [may_step] lets an
      operation in flight land after the target turned);
    - [rquiet_settled]: a runtime state where nothing can move has nothing
      pending, and its core state is quiet. So no acquisition is left
      hanging, and none is ever dropped without passing the undo stack.

    The waiting is all the cost: a divert or restart of a pending fiber
    waits for the answer, which the runtime bounds by the acquisition's
    timeout (outside the model). *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Summary.
Import ListNotations.

Section AsyncAcquire.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Label := (@Label C).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).

  (** ** A step about another fiber leaves a Loading fiber alone *)

  (** [ℓ] is not the step, divert or restart of [n]. *)
  Definition other (n : nat) (ℓ : Label) : bool :=
    match ℓ with
    | LStep m | LDivert m | ORestart m => negb (Nat.eqb m n)
    | _ => true
    end.

  Lemma set_life_other {γ1 : State} {m g l n f} :
    m <> n -> fibers γ1 n = Some f -> fibers (set_life Σ γ1 m g l) n = Some f.
  Proof.
    intros Ne H; rewrite fibers_set_life.
    destruct (Nat.eqb_spec n m) as [->|_]; [contradiction | exact H].
  Qed.

  Lemma loading_frame (γ γ' : State) ℓ n f P acc w :
    WF γ -> step γ ℓ = Some γ' -> other n ℓ = true ->
    fibers γ n = Some f -> life f = Loading Σ P acc w ->
    exists f', fibers γ' n = Some f' /\ life f' = Loading Σ P acc w.
  Proof.
    intros W H O Hn Hf.
    destruct ℓ as [c|m|m|m|m|m|m|m|m|m|m|m i|m]; cbn [step] in H.
    - (* OInsert *)
      destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      exists f; split; [|exact Hf]; cbn; unfold fupd.
      pose proof (wf_names K_eq_dec Σ prog γ W n f Hn).
      destruct (Nat.eqb_spec n (next Σ γ)) as [E|_]; [lia | exact Hn].
    - (* ODispose *)
      destruct (fibers γ m) as [g|] eqn:Hm; [|discriminate]; injection H as <-.
      cbn; unfold fupd; destruct (Nat.eqb_spec n m) as [->|_].
      + rewrite Hn in Hm; injection Hm as <-; eexists; split; [reflexivity | exact Hf].
      + exists f; split; [exact Hn | exact Hf].
    - (* OReset *)
      destruct (Nat.eq_dec m n) as [->|Ne].
      + rewrite Hn, Hf in H; discriminate.
      + destruct (fibers γ m) as [g|]; [|discriminate].
        destruct (life g) as [[z|]| | |]; try discriminate; injection H as <-.
        exists f; split; [apply set_life_other; assumption | exact Hf].
    - (* LBegin *)
      destruct (Nat.eq_dec m n) as [->|Ne].
      + rewrite Hn, Hf in H; discriminate.
      + destruct (fibers γ m) as [g|]; [|discriminate].
        destruct (life g) as [[z|]| | |]; try discriminate.
        destruct (target Σ prog γ m); [|discriminate]; injection H as <-.
        exists f; split; [apply set_life_other; assumption | exact Hf].
    - (* LStep *)
      cbn in O; apply negb_true_iff, Nat.eqb_neq in O.
      destruct (fibers γ m) as [g|] eqn:Hm; [|discriminate].
      destruct (life g) as [|P' acc' w'| |] eqn:Hg; try discriminate.
      destruct (may_step K_eq_dec Σ prog γ m P' w'); [|discriminate]; injection H as <-.
      destruct (load_step_shape K_eq_dec Σ prog γ m g P' acc' w' W Hm Hg)
        as (γ1 & l & E & [Hk _] & _).
      rewrite E; exists f; split; [apply set_life_other; [exact O | exact (Hk n f Hn)] | exact Hf].
    - (* LDivert *)
      cbn in O; apply negb_true_iff, Nat.eqb_neq in O.
      destruct (fibers γ m) as [g|]; [|discriminate].
      destruct (life g) as [|P' acc' w'| |]; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ m w'); [discriminate|]; injection H as <-.
      exists f; split; [apply set_life_other; assumption | exact Hf].
    - (* LLeave *)
      destruct (Nat.eq_dec m n) as [->|Ne].
      + rewrite Hn, Hf in H; discriminate.
      + destruct (fibers γ m) as [g|]; [|discriminate].
        destruct (life g) as [| |acc' w'|]; try discriminate.
        destruct (target_is K_eq_dec Σ prog γ m w'); [discriminate|]; injection H as <-.
        exists f; split; [apply set_life_other; assumption | exact Hf].
    - (* LUndo *)
      destruct (Nat.eq_dec m n) as [->|Ne].
      + rewrite Hn, Hf in H; discriminate.
      + destruct (fibers γ m) as [g|]; [|discriminate].
        destruct (life g) as [| | |[|u acc'] w' z]; try discriminate.
        unheld H.
        destruct (undo_step_shape K_eq_dec Σ γ γ' m g u acc' w' z H) as (γ1 & -> & E).
        exists f; split; [apply (set_life_other Ne); rewrite E; exact Hn | exact Hf].
    - (* LRetireChild *)
      destruct (Nat.eq_dec m n) as [->|Ne].
      + rewrite Hn, Hf in H; discriminate.
      + destruct (fibers γ m) as [g|]; [|discriminate].
        destruct (life g) as [| | |[|[k p t g'|k p|m0] acc'] w' z]; try discriminate.
        destruct (fibers γ m0) as [h|] eqn:Hm0; [|discriminate].
        unheld H; destruct (disposed Σ h); [discriminate|]; injection H as <-.
        cbn; unfold fupd; destruct (Nat.eqb_spec n m0) as [->|_].
        * rewrite Hn in Hm0; injection Hm0 as <-; eexists; split; [reflexivity | exact Hf].
        * exists f; split; [exact Hn | exact Hf].
    - (* LUnloaded *)
      destruct (Nat.eq_dec m n) as [->|Ne].
      + rewrite Hn, Hf in H; discriminate.
      + destruct (fibers γ m) as [g|]; [|discriminate].
        destruct (life g) as [| | |[|u acc'] w' z]; try discriminate; injection H as <-.
        exists f; split; [apply set_life_other; assumption | exact Hf].
    - (* LRemove *)
      destruct (Nat.eq_dec m n) as [->|Ne].
      + rewrite Hn, Hf in H; discriminate.
      + destruct (fibers γ m) as [g|]; [|discriminate].
        destruct (life g) as [z| | |]; try discriminate.
        destruct (disposed Σ g && negb (has_child Σ γ m)); [|discriminate]; injection H as <-.
        exists f; split; [|exact Hf]; cbn; unfold fupd.
        destruct (Nat.eqb_spec n m) as [E|_]; [congruence | exact Hn].
    - (* OReact *)
      destruct (Nat.eq_dec m n) as [->|Ne].
      + rewrite Hn, Hf in H; discriminate.
      + destruct (fibers γ m) as [g|]; [|discriminate].
        destruct (life g) as [| |acc' w'|]; try discriminate.
        destruct (nth_error (reacts Σ (prog (Calculus.comp Σ g))) i) as [c|]; [|discriminate].
        destruct (disposed Σ g || conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
        exists f; split; [|exact Hf]; apply set_life_other; [exact Ne|].
        cbn; unfold fupd.
        pose proof (wf_names K_eq_dec Σ prog γ W n f Hn).
        destruct (Nat.eqb_spec n (next Σ γ)) as [E|_]; [lia | exact Hn].
    - (* ORestart *)
      cbn in O; apply negb_true_iff, Nat.eqb_neq in O.
      destruct (fibers γ m) as [g|]; [|discriminate].
      destruct (disposed Σ g); [discriminate|].
      destruct (life g) as [|P' acc' w'|acc' w'|]; try discriminate; injection H as <-;
        (exists f; split; [apply set_life_other; assumption | exact Hf]).
  Qed.

  (** ** The runtime with acquisitions in flight *)

  (** [n] is Loading, at an operation. *)
  Definition AtOp (γ : State) (n : nat) : Prop :=
    exists f k a κ acc w, fibers γ n = Some f /\ life f = Loading Σ (POp k a κ) acc w.

  (** The steps a pending fiber waits on: its own step (that is the
      commit), divert and restart. *)
  Definition waits (pend : list nat) (ℓ : Label) : bool :=
    match ℓ with
    | LStep n | LDivert n | ORestart n => existsb (Nat.eqb n) pend
    | _ => false
    end.

  Definition RState : Type := (State * list nat)%type.

  Inductive rstep : RState -> RState -> Prop :=
  | r_issue γ pend n :
      AtOp γ n -> ~ In n pend -> rstep (γ, pend) (γ, n :: pend)
  | r_commit γ pend n γ' :
      In n pend -> step γ (LStep n) = Some γ' -> rstep (γ, pend) (γ', remove Nat.eq_dec n pend)
  | r_other γ pend ℓ γ' :
      waits pend ℓ = false -> step γ ℓ = Some γ' -> rstep (γ, pend) (γ', pend).

  Inductive rrun : RState -> RState -> Prop :=
  | rr_nil σ : rrun σ σ
  | rr_cons σ σ1 σ2 : rstep σ σ1 -> rrun σ1 σ2 -> rrun σ σ2.

  (** ** Erasure: a runtime execution is a core execution *)
  Theorem rstep_erase σ σ' :
    rstep σ σ' -> fst σ' = fst σ \/ exists ℓ, step (fst σ) ℓ = Some (fst σ').
  Proof.
    intros R; destruct R as [γ pend n _ _|γ pend n γ' _ H|γ pend ℓ γ' _ H]; cbn.
    - left; reflexivity.
    - right; exists (LStep n); exact H.
    - right; exists ℓ; exact H.
  Qed.

  Theorem rrun_erase σ σ' :
    rrun σ σ' -> exists ls, run_labels K_eq_dec Σ prog (fst σ) ls = Some (fst σ').
  Proof.
    intros R; induction R as [σ|σ σ1 σ2 S _ (ls & IH)]; [exists []; reflexivity|].
    destruct (rstep_erase σ σ1 S) as [E|(ℓ & H)].
    - exists ls; rewrite <- E; exact IH.
    - exists (ℓ :: ls); cbn; rewrite H; exact IH.
  Qed.

  Corollary rreach_reachable σ :
    rrun (@init K Σ C, []) σ -> Reachable K_eq_dec Σ prog (fst σ).
  Proof. intros R; exact (rrun_erase _ _ R). Qed.

  (** ** Pending fibers stay at their operation *)
  Definition RInv (σ : RState) : Prop :=
    WF (fst σ) /\ NoDup (snd σ) /\ forall n, In n (snd σ) -> AtOp (fst σ) n.

  Lemma rinv_init : RInv (@init K Σ C, []).
  Proof.
    split; [exact (wf_init K_eq_dec Σ prog)|]; split; [constructor|]; intros n [].
  Qed.

  Lemma nodup_remove (l : list nat) n : NoDup l -> NoDup (remove Nat.eq_dec n l).
  Proof.
    induction l as [|x l IH]; intros N; cbn; [constructor|].
    apply NoDup_cons_iff in N as [Nx N].
    destruct (Nat.eq_dec n x) as [_|_]; [exact (IH N)|].
    constructor; [|exact (IH N)].
    intros I; apply Nx; exact (proj1 (in_remove _ _ _ _ I)).
  Qed.

  Lemma atop_frame (γ γ' : State) ℓ n :
    WF γ -> step γ ℓ = Some γ' -> other n ℓ = true -> AtOp γ n -> AtOp γ' n.
  Proof.
    intros W H O (f & k & a & κ & acc & w & Hn & Hf).
    destruct (loading_frame γ γ' ℓ n f _ acc w W H O Hn Hf) as (f' & Hn' & Hf').
    exists f', k, a, κ, acc, w; split; assumption.
  Qed.

  Lemma waits_other pend ℓ n : waits pend ℓ = false -> In n pend -> other n ℓ = true.
  Proof.
    intros Wt I; destruct ℓ as [c|m|m|m|m|m|m|m|m|m|m|m i|m]; cbn in *; try reflexivity;
      (apply negb_true_iff, Nat.eqb_neq; intros ->;
       assert (E : existsb (Nat.eqb n) pend = true)
         by (apply existsb_exists; exists n; split; [exact I | apply Nat.eqb_refl]);
       congruence).
  Qed.

  Theorem rinv_step σ σ' : RInv σ -> rstep σ σ' -> RInv σ'.
  Proof.
    intros (W & N & A) R.
    destruct R as [γ pend n At Ni|γ pend n γ' I H|γ pend ℓ γ' Wt H]; cbn [fst snd] in *.
    - split; [exact W|]; split; [constructor; assumption|].
      intros m [<-|Im]; [exact At | exact (A m Im)].
    - split; [exact (preservation K_eq_dec Σ prog γ γ' _ W H)|].
      split; [exact (nodup_remove pend n N)|].
      intros m Im; apply in_remove in Im as [Im Ne].
      apply (atop_frame γ γ' (LStep n) m W H); [|exact (A m Im)].
      cbn; apply negb_true_iff, Nat.eqb_neq; intros E; exact (Ne (eq_sym E)).
    - split; [exact (preservation K_eq_dec Σ prog γ γ' _ W H)|].
      split; [exact N|].
      intros m Im; exact (atop_frame γ γ' ℓ m W H (waits_other pend ℓ m Wt Im) (A m Im)).
  Qed.

  Corollary rinv_run σ σ' : RInv σ -> rrun σ σ' -> RInv σ'.
  Proof.
    intros I R; induction R as [σ|σ σ1 σ2 S _ IH]; [exact I | exact (IH (rinv_step σ σ1 I S))].
  Qed.

  (** ** A pending acquisition can always land *)
  Theorem commit_enabled σ n :
    RInv σ -> In n (snd σ) ->
    exists σ', rstep σ σ' /\ step (fst σ) (LStep n) = Some (fst σ') /\
               snd σ' = remove Nat.eq_dec n (snd σ).
  Proof.
    destruct σ as [γ pend]; intros (_ & _ & A) I; cbn [fst snd] in *.
    destruct (A n I) as (f & k & a & κ & acc & w & Hn & Hf).
    assert (H : step γ (LStep n) = Some (load_step K_eq_dec Σ prog γ n f (POp k a κ) acc w))
      by (cbn [step]; rewrite Hn, Hf; reflexivity).
    exists (load_step K_eq_dec Σ prog γ n f (POp k a κ) acc w, remove Nat.eq_dec n pend).
    split; [exact (r_commit γ pend n _ I H)|]; split; [exact H | reflexivity].
  Qed.

  (** ** Nothing hangs *)
  Definition rquiet (σ : RState) : Prop := forall σ', ~ rstep σ σ'.

  Theorem rquiet_settled σ :
    RInv σ -> rquiet σ -> snd σ = [] /\ quiet K_eq_dec Σ prog (fst σ).
  Proof.
    destruct σ as [γ pend]; intros Iv Q; cbn.
    assert (E : pend = []).
    { destruct pend as [|n pend']; [reflexivity|].
      destruct (commit_enabled (γ, n :: pend') n Iv (or_introl eq_refl)) as (σ' & S & _).
      exfalso; exact (Q σ' S). }
    subst pend; split; [reflexivity|].
    intros n ℓ _; destruct (step γ ℓ) as [γ'|] eqn:H; [|reflexivity].
    exfalso; apply (Q (γ', [])), (r_other γ [] ℓ); [|exact H].
    destruct ℓ; reflexivity.
  Qed.
End AsyncAcquire.
