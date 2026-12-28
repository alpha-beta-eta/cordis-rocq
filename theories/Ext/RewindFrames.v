(** * The undo stack as the path of a zipper (docs/extensions/UNDO-ZIPPER.md, stage Z1)

    A loading fiber holds the program it has left and the undo items of
    the steps it has taken. Together they are nearly a zipper on the
    component's body: the program is the focus, the items are the path from
    the root. An item lacks what is needed to move the focus back up: the
    program the step was taken at, and the output it received. This file
    keeps these two beside each item, as a frame, in a table outside the
    state; the calculus and its undo items are unchanged.

    - [fnext]: the program after a frame's step. [Path B fs P]: from the
      body [B], through the frames [fs] (newest first), to [P].
    - [frs_step]: how the table changes along a step. A step that leaves
      the fiber loading pushes the current program and the output; an undo
      pops; beginning and finishing a load clear. A handler started by
      [O-React] adds a [USpawn] to an Active fiber, whose program is at
      [PDone] and stays there; its frame is [PDone], with [fnext] the same
      program.
    - [path_step]: every step, orchestration and reactions included, keeps
      [FrInv]: each fiber's frames match its items one by one ([fits]), and
      lead from its component's body to the program it has left (to [PDone]
      when Active). [path_run]: hence along every run from [init]. The only
      premise is [WF]; no service hypothesis.
    - [path_pop], [path_undo]: without its newest frame the path leads to
      the program recorded in that frame. [path_suffix]: what is left after
      any number of undos is a path to [focus], the [fnext] of the newest
      frame left (the body, when none is). This is how rt.js resumes
      ([_resumeFrom] reads [at] and [out] off the last item kept).

    Not here (stage Z2, Ext/RewindFramesResume.v): that [focus] is the
    program [RewindResume.resume] computes, and the extended steps
    [es_done] and [es_deeper], whose program is given by a trace. Instance: Examples/RewindFramesEx.v. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation.
Import ListNotations.

Section Frames.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Life := (@Life K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation Prog := (@Prog K Σ C).
  Local Notation Label := (@Label C).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation life := (life Σ).
  Local Notation next := (next Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation cbody c := (body Σ (prog c)).

  (** ** Frames and paths *)
  Record Frame : Type := mkFrame { at_ : Prog; out_ : option (Out Σ) }.

  Definition fnext (f : Frame) : option Prog :=
    match at_ f, out_ f with
    | POp _ _ κ, Some o => Some (κ o)
    | PProvide _ _ P, _ => Some P
    | PSpawn _ P, _ => Some P
    | PDone, _ => Some PDone
    | _, _ => None
    end.

  Inductive Path (B : Prog) : list Frame -> Prog -> Prop :=
  | path_nil : Path B [] B
  | path_cons f fs P : Path B fs (at_ f) -> fnext f = Some P -> Path B (f :: fs) P.

  (** Where a path leads, read off its newest frame alone. *)
  Definition focus (B : Prog) (fs : list Frame) : option Prog :=
    match fs with [] => Some B | f :: _ => fnext f end.

  Theorem path_pop B f fs P : Path B (f :: fs) P -> Path B fs (at_ f) /\ fnext f = Some P.
  Proof. intros H; inversion H; subst; auto. Qed.

  Lemma path_focus B fs P : Path B fs P -> focus B fs = Some P.
  Proof. destruct 1; [reflexivity | assumption]. Qed.

  Corollary path_det B fs P P' : Path B fs P -> Path B fs P' -> P = P'.
  Proof. intros H H'; apply path_focus in H, H'; congruence. Qed.

  Theorem path_suffix B fs1 fs2 P : Path B (fs1 ++ fs2) P ->
    exists P', Path B fs2 P' /\ focus B fs2 = Some P'.
  Proof.
    revert P; induction fs1 as [|f fs1 IH]; cbn; intros P H.
    - exists P; split; [exact H | exact (path_focus _ _ _ H)].
    - exact (IH _ (proj1 (path_pop _ _ _ _ H))).
  Qed.

  (** ** The table along a step *)
  Definition Frs : Type := nat -> list Frame.
  Definition frs0 : Frs := fun _ => [].
  Definition fset (fr : Frs) (n : nat) (fs : list Frame) : Frs :=
    fun m => if Nat.eqb m n then fs else fr m.

  (** The output the step at [P] receives, if [P] is an operation. *)
  Definition out_at (γ : State) (P : Prog) : option (Out Σ) :=
    match P with
    | POp k a _ =>
        match binds γ k with
        | Some b => match run a (next γ) (bst Σ b) with Some (_, _, o) => Some o | None => None end
        | None => None
        end
    | _ => None
    end.

  Definition lifeo (γ : State) (n : nat) : option Life := option_map life (fibers γ n).

  Definition frs_step (γ : State) (ℓ : Label) (γ' : State) (fr : Frs) : Frs :=
    match ℓ with
    | LBegin n | LUnloaded n => fset fr n []
    | LStep n =>
        match lifeo γ n, lifeo γ' n with
        | Some (Loading _ P _ _), Some (Loading _ _ _ _) => fset fr n (mkFrame P (out_at γ P) :: fr n)
        | _, _ => fr
        end
    | LUndo n => fset fr n (tl (fr n))
    | OReact n _ => fset fr n (mkFrame PDone None :: fr n)
    | _ => fr
    end.

  (** ** The invariant *)
  Definition fits (f : Frame) (u : Undo) : Prop :=
    match at_ f, u with
    | POp k _ _, UOp _ k' _ _ _ => k' = k
    | PProvide k _ _, UProv _ k' _ => k' = k
    | PSpawn _ _, USpawn _ _ => True
    | PDone, USpawn _ _ => True
    | _, _ => False
    end.

  Definition at_focus (l : Life) (P : Prog) : Prop :=
    match l with
    | Loading _ P' _ _ => P = P'
    | Active _ _ _ => P = PDone
    | _ => True
    end.

  Definition FrF (fs : list Frame) (fo : option Fiber) : Prop :=
    match fo with
    | None => fs = []
    | Some f => Forall2 fits fs (acc_of (life f)) /\
                exists P, Path (cbody (fcomp f)) fs P /\ at_focus (life f) P
    end.

  Definition FrInv (γ : State) (fr : Frs) : Prop := forall m, FrF (fr m) (fibers γ m).

  Lemma frs_init : FrInv (init Σ) frs0.
  Proof. intros m; reflexivity. Qed.

  Local Ltac crush H :=
    cbn [Calculus.step] in H; unfold load_step, undo_step in H; cbv zeta in H;
    repeat match type of H with context [match ?e with _ => _ end] => destruct e eqn:? end;
    try discriminate; injection H as <-.

  (** Taking the newest frame off with the newest item. *)
  Lemma frs_pop B fs u acc P : Forall2 fits fs (u :: acc) -> Path B fs P ->
    exists f fs', fs = f :: fs' /\ Forall2 fits fs' acc /\ Path B fs' (at_ f).
  Proof.
    intros F HP; inversion F as [|f u' fs' acc' _ F']; subst.
    exists f, fs'; repeat split; [exact F' | exact (proj1 (path_pop _ _ _ _ HP))].
  Qed.

  Local Ltac norm :=
    repeat (cbn in *; match goal with
      | E : Calculus.fibers _ _ ?n = _ |- context [Calculus.fibers _ _ ?n] => rewrite E
      | E : Calculus.life _ ?f = _ |- context [Calculus.life _ ?f] => rewrite E
      | E : Calculus.binds _ _ ?k = _ |- context [Calculus.binds _ _ ?k] => rewrite E
      | E : run _ _ _ = _ |- context [run _ _ _] => rewrite E
      | E : Calculus.fibers _ _ ?n = _, H : context [Calculus.fibers _ _ ?n] |- _ =>
          lazymatch H with E => fail | _ => rewrite E in H end
      | E : Calculus.life _ ?f = _, H : context [Calculus.life _ ?f] |- _ =>
          lazymatch H with E => fail | _ => rewrite E in H end
      | |- context [Nat.eqb ?a ?a] => rewrite Nat.eqb_refl
      | |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb_spec a b); subst
      end).

  Lemma path_step_fresh (γ γ' : State) ℓ fr :
    fibers γ (next γ) = None -> step γ ℓ = Some γ' -> FrInv γ fr -> FrInv γ' (frs_step γ ℓ γ' fr).
  Proof.
    intros Hf H I m; pose proof (I m) as Im; clear I.
    destruct ℓ; crush H; unfold frs_step, lifeo, out_at, fset, FrF in *; cbn; unfold fupd; norm;
      try congruence; try exact Im;
      try (rewrite Im; split; [constructor | eexists; split; [constructor | exact I]]);
      try (destruct Im as [F (Q & HP & HQ)]; subst; split; [try exact F | eexists; split; [first [exact HP | constructor] | first [reflexivity | exact I | exact HQ]]]).
    all: try (constructor; [reflexivity | exact F]); try (constructor; [exact I | exact F]);
      try solve [constructor]; try reflexivity; try exact HP.
    all: try (destruct Im as [F (Q & HP & _)]; destruct (frs_pop _ _ _ _ _ F HP) as (h & fs & E & F' & HP');
      rewrite E; cbn; split; [exact F' | exists (at_ h); split; [exact HP' | exact I]]).
    all: first [destruct Im as [F _]; inversion F; congruence | cbn in HQ |- *; subst Q; exact HP].
  Qed.

  Theorem path_step (γ γ' : State) ℓ fr :
    WF γ -> step γ ℓ = Some γ' -> FrInv γ fr -> FrInv γ' (frs_step γ ℓ γ' fr).
  Proof.
    intros W; apply path_step_fresh.
    destruct (fibers γ (next γ)) as [f|] eqn:E; [|reflexivity].
    pose proof (wf_names K_eq_dec Σ prog γ W _ f E); lia.
  Qed.

  (** ** Reading the invariant *)
  Corollary path_length γ fr n f : FrInv γ fr -> fibers γ n = Some f ->
    length (fr n) = length (acc_of (life f)).
  Proof. intros I Hn; specialize (I n); rewrite Hn in I; exact (Forall2_length (proj1 I)). Qed.

  Corollary path_loading γ fr n f P acc w : FrInv γ fr -> fibers γ n = Some f ->
    life f = Loading Σ P acc w -> Path (cbody (fcomp f)) (fr n) P.
  Proof.
    intros I Hn Hl; specialize (I n); rewrite Hn in I; destruct I as [_ (Q & HP & HQ)].
    rewrite Hl in HQ; cbn in HQ; subst Q; exact HP.
  Qed.

  (** An undo moves the focus back to the program the step was taken at. *)
  Theorem path_undo γ γ' fr n f : FrInv γ fr -> fibers γ n = Some f -> step γ (LUndo n) = Some γ' ->
    exists h, fr n = h :: frs_step γ (LUndo n) γ' fr n /\
      Path (cbody (fcomp f)) (frs_step γ (LUndo n) γ' fr n) (at_ h).
  Proof.
    intros I Hn H; specialize (I n); rewrite Hn in I; destruct I as [F (Q & HP & _)].
    cbn [Calculus.step] in H; rewrite Hn in H.
    destruct (life f) as [z|P acc w|acc w|[|u acc] w z]; try discriminate.
    destruct (frs_pop _ _ _ _ _ F HP) as (h & fs & E & _ & HP').
    exists h; cbn; unfold fset; rewrite Nat.eqb_refl, E; split; [reflexivity | exact HP'].
  Qed.

  (** ** Along a run *)
  Fixpoint frs_run (γ : State) (ls : list Label) (fr : Frs) : Frs :=
    match ls with
    | [] => fr
    | ℓ :: ls' =>
        match step γ ℓ with
        | Some γ' => frs_run γ' ls' (frs_step γ ℓ γ' fr)
        | None => fr
        end
    end.

  Theorem path_run_from ls (γ γ' : State) fr :
    WF γ -> FrInv γ fr -> run_labels K_eq_dec Σ prog γ ls = Some γ' -> FrInv γ' (frs_run γ ls fr).
  Proof.
    revert γ fr; induction ls as [|ℓ ls IH]; cbn; intros γ fr W I H; [injection H as <-; exact I|].
    destruct (step γ ℓ) as [γ1|] eqn:E; [|discriminate].
    exact (IH γ1 _ (preservation K_eq_dec Σ prog γ γ1 ℓ W E) (path_step γ γ1 ℓ fr W E I) H).
  Qed.

  Corollary path_run ls (γ : State) :
    run_labels K_eq_dec Σ prog (init Σ) ls = Some γ -> FrInv γ (frs_run (init Σ) ls frs0).
  Proof. exact (path_run_from ls (init Σ) γ frs0 (wf_init K_eq_dec Σ prog) frs_init). Qed.
End Frames.
