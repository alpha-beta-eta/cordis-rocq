(** * The fork's resume point is the computed one (edsl/FREER.md 33.9)

    [Ext/EffectForest.v] reads a fiber's forest of effects (cordis
    4.0.0-rc.16+fork.6) as the calculus' accumulator: one item per
    top-level node, newest first ([EffectForest.acc_of it F]). The fork's
    rewind keeps the first [n] top-level nodes and undoes the rest, and
    [@cordisjs/freer] goes on at the first instruction undone. A read of a
    service is an item of the calculus but no effect of the core, which
    only logs the access; so for the theorems here to apply to a program
    that reads, the forest must have a node without children for each read,
    in its place. That the node the package goes on at is this resume point
    is in [Ext/RewindSaved.v]. [Ext/RewindResume.v] computes the calculus'
    resume point ([resume]: [walk] along the events of the kept items) and
    proves it meets [es_done]'s premise. This file puts the two together.

    Statements.
    - [pop_dropped]: from the accumulator of [F], popping as many items as
      there are dropped nodes (one [LUndo] each) leaves the accumulator of
      the kept nodes.
    - [forest_done]: when a rewinding fiber holds the accumulator of the
      kept nodes and they touch no key of [ks] ([Kept]), [resume] returns
      a program [P] that meets [es_done]'s premise, [es_done] takes it, and
      [P] is reached by walking exactly as many events as there are kept
      nodes, reads included: as many as the kept entries of the rewind log
      ([EffectForest.log_cut]; the accesses an effect declares count with
      it), which is where the fork goes on.
    - [forest_done_unique], [forest_done_same]: any program the trace
      premise allows for the kept items is the one [resume] returns: the
      fork, resuming at that position, resumes [P].
    - [forest_deeper], [forest_deeper_unique]: the same for [es_deeper].

    The theorems assume [RI], which holds along every extended run without
    reactions from [init] ([RewindResume.ri_init], [ri_nrun], under the
    service hypotheses there). The reading itself (each instruction with
    an item is one top-level node, and [it] is its item) is not
    proved, as in [EffectForest.v]. *)

From Stdlib Require Import List PeanoNat Lia.
From Cordis Require Import Prelude Service Calculus Episode.
From Cordis Require Import Ext.Rewind Ext.RewindResume.
From Cordis Require Ext.EffectForest.
Import ListNotations.

Module EF := Cordis.Ext.EffectForest.

Section ForestResume.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation Prog := (@Prog K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation Tr := (Episode.Tr K_eq_dec Σ prog).
  Local Notation Corr := (Episode.Corr K_eq_dec Σ prog).
  Local Notation rho := (Episode.rho K_eq_dec Σ).
  Local Notation Kept := (Rewind.Kept K_eq_dec Σ).
  Local Notation wdrop := (wdrop K_eq_dec).
  Local Notation resume := (resume K_eq_dec Σ prog).
  Local Notation walk := (walk K_eq_dec Σ prog).

  Variable drop : C -> list K -> C.
  Hypothesis Hdeps : forall c ks, cdeps (drop c ks) = kdrop K_eq_dec ks (cdeps c).
  Hypothesis Hbody : forall c ks, cbody (drop c ks) = cbody c.

  Local Notation RI := (RI K_eq_dec Σ prog drop).

  (** The effects of one fiber, and the item each top-level node stands for. *)
  Context {E : Type} (it : EF.Tree (E := E) -> Undo).
  Local Notation accF := (EF.acc_of it).

  Lemma pop_dropped (F : list (EF.Tree (E := E))) (n : nat) :
    skipn (length (skipn n F)) (accF F) = accF (firstn n F).
  Proof. exact (proj2 (EF.acc_kept it F n)). Qed.

  Lemma length_accF (F : list (EF.Tree (E := E))) : length (accF F) = length F.
  Proof. unfold EF.acc_of. now rewrite length_rev, length_map. Qed.

  (** [Corr] pairs the items with the events one by one. *)
  Lemma corr_length γ c w acc evs : Corr γ c w acc evs -> length evs = length acc.
  Proof. induction 1; cbn; congruence. Qed.

  Theorem forest_done γ ph m f ks w (F : list (EF.Tree (E := E))) (n : nat) :
    RI γ ph -> fibers γ m = Some f -> ph m = PRew ks ->
    life f = Unloading Σ (accF (firstn n F)) w None -> Kept ks (accF (firstn n F)) ->
    exists P evs,
      resume γ (drop (fcomp f) ks) (wdrop ks w) (accF (firstn n F)) = Some P /\
      Tr (drop (fcomp f) ks) (rho γ (wdrop ks w)) evs P /\
      Corr γ (drop (fcomp f) ks) (wdrop ks w) (accF (firstn n F)) evs /\
      length evs = length (map EF.root (firstn n F)) /\
      EStep K_eq_dec Σ prog drop false γ ph
        (set_fiber Σ γ m (mkFiber Σ (drop (fcomp f) ks) (parent Σ f) (disposed Σ f)
           (Loading Σ P (accF (firstn n F)) (wdrop ks w))))
        (phset ph m (PWait (fcomp f) ks)).
  Proof.
    intros Hi Hm Hp Hl HK.
    destruct (done_resume K_eq_dec Σ prog drop Hdeps Hbody γ ph m f ks _ w Hi Hm Hp Hl HK)
      as (P & Hr & evs & T & Co).
    exists P, evs. repeat split; try assumption.
    - rewrite (corr_length _ _ _ _ _ Co), length_accF. now rewrite length_map.
    - exact (es_done K_eq_dec Σ prog drop false γ ph m f ks _ w P Hm Hp Hl HK (ex_intro _ evs (conj T Co))).
  Qed.

  (** The trace premise allows one program for the events: the computed one. *)
  Theorem forest_done_unique γ ph m f ks w (F : list (EF.Tree (E := E))) (n : nat) P' evs :
    RI γ ph -> fibers γ m = Some f -> ph m = PRew ks ->
    life f = Unloading Σ (accF (firstn n F)) w None -> Kept ks (accF (firstn n F)) ->
    Tr (drop (fcomp f) ks) (rho γ (wdrop ks w)) evs P' ->
    Corr γ (drop (fcomp f) ks) (wdrop ks w) (accF (firstn n F)) evs ->
    resume γ (drop (fcomp f) ks) (wdrop ks w) (accF (firstn n F)) = Some P'.
  Proof.
    intros Hi Hm Hp Hl HK T Co.
    pose proof (kept_nosp _ _ ks _ HK) as NS.
    exact (resume_tr K_eq_dec Σ prog γ _ _ _ evs P' T Co NS).
  Qed.
  Corollary forest_done_same γ ph m f ks w (F : list (EF.Tree (E := E))) (n : nat) P P' evs :
    RI γ ph -> fibers γ m = Some f -> ph m = PRew ks ->
    life f = Unloading Σ (accF (firstn n F)) w None -> Kept ks (accF (firstn n F)) ->
    resume γ (drop (fcomp f) ks) (wdrop ks w) (accF (firstn n F)) = Some P ->
    Tr (drop (fcomp f) ks) (rho γ (wdrop ks w)) evs P' ->
    Corr γ (drop (fcomp f) ks) (wdrop ks w) (accF (firstn n F)) evs ->
    P' = P.
  Proof.
    intros Hi Hm Hp Hl HK Hr T Co.
    rewrite (forest_done_unique γ ph m f ks w F n P' evs Hi Hm Hp Hl HK T Co) in Hr. congruence.
  Qed.

  (** Rewinding deeper while waiting ([es_deeper]). *)
  Theorem forest_deeper γ ph m f c ks ks' w (F : list (EF.Tree (E := E))) (n : nat) :
    RI γ ph -> fibers γ m = Some f -> ph m = PGive c -> fcomp f = drop c ks ->
    life f = Unloading Σ (accF (firstn n F)) w None -> Kept ks' (accF (firstn n F)) ->
    ks' <> [] -> (forall k, In k ks' -> In k (cdeps c) /\ kmem K_eq_dec k ks = false) ->
    exists P evs,
      resume γ (drop c (ks ++ ks')) (wdrop ks' w) (accF (firstn n F)) = Some P /\
      Tr (drop c (ks ++ ks')) (rho γ (wdrop ks' w)) evs P /\
      Corr γ (drop c (ks ++ ks')) (wdrop ks' w) (accF (firstn n F)) evs /\
      length evs = length (map EF.root (firstn n F)) /\
      EStep K_eq_dec Σ prog drop false γ ph
        (set_fiber Σ γ m (mkFiber Σ (drop c (ks ++ ks')) (parent Σ f) (disposed Σ f)
           (Loading Σ P (accF (firstn n F)) (wdrop ks' w))))
        (phset ph m (PWait c (ks ++ ks'))).
  Proof.
    intros Hi Hm Hp Hc Hl HK Hne Hnew.
    destruct (deeper_resume K_eq_dec Σ prog drop Hdeps Hbody γ ph m f c ks ks' _ w None Hi Hm Hp Hc Hl HK)
      as (P & Hr & evs & T & Co).
    exists P, evs. repeat split; try assumption.
    - rewrite (corr_length _ _ _ _ _ Co), length_accF. now rewrite length_map.
    - exact (es_deeper K_eq_dec Σ prog drop false γ ph m f c ks ks' _ w P Hm Hp Hc Hl HK Hne Hnew
               (ex_intro _ evs (conj T Co))).
  Qed.

  Theorem forest_deeper_unique γ ph m f c ks ks' w (F : list (EF.Tree (E := E))) (n : nat) P' evs :
    RI γ ph -> fibers γ m = Some f -> ph m = PGive c ->
    life f = Unloading Σ (accF (firstn n F)) w None ->
    Tr (drop c (ks ++ ks')) (rho γ (wdrop ks' w)) evs P' ->
    Corr γ (drop c (ks ++ ks')) (wdrop ks' w) (accF (firstn n F)) evs ->
    resume γ (drop c (ks ++ ks')) (wdrop ks' w) (accF (firstn n F)) = Some P'.
  Proof.
    intros Hi Hm Hp Hl T Co.
    pose proof (ph_f _ _ _ _ _ (ri_ph _ _ _ _ _ _ Hi) m) as NS; rewrite Hm, Hp in NS.
    destruct NS as (f' & ks0 & acc0 & w0 & z & [= <-] & _ & _ & Hl0 & NS & _).
    rewrite Hl in Hl0; injection Hl0 as <- _ _.
    exact (resume_tr K_eq_dec Σ prog γ _ _ _ evs P' T Co NS).
  Qed.
End ForestResume.
