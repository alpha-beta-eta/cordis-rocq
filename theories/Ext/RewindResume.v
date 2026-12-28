(** * The resume point of a local rewind, computed (edsl/FREER.md 21, 27, 30)

    [Ext/Rewind.v] takes the program a rewound fiber resumes from as a
    premise of [es_done] and [es_deeper]: some trace [Tr] of the dropped
    component, reading the current view, that produced the kept items
    ([Corr]). Implementations compute it instead: rt.js resumes after the
    last kept item, the fork's [@cordisjs/freer] at the instruction it
    undid to, the layered adapter from the layer's node. This file
    computes the resume point and proves that, in every state an extended
    run reaches, the computed point meets the premise. The premise thus
    holds of itself and constrains nothing an implementation must check.

    Computation. [evs_of] reads the trace events off the kept items (the
    logged operation of each [UOp], the initial state of each [UProv],
    the component of each [USpawn]); [walk] follows the body along them,
    oldest first, taking each continuation's argument from the output of
    the program's own operation run on the replayed state, as [Tr] does;
    [resume] is [walk] on the dropped component and the dropped view.
    [walk] reads only keys and the program: it does not compare operations,
    so [Op] needs no decidable equality.

    Statements.
    - [walk_tr]: [walk] returns the program of any trace ([Tr]); with
      [tr_det] this is the only program a trace allows.
    - [tr_narrow]: a trace of [c] whose kept items touch no key of [ks]
      ([Kept ks]) is a trace of [drop c ks] reading the view less [ks]; the
      converse of [Rewind.tr_widen].
    - [RT]: every fiber in [PRew] or [PGive] holds items that correspond to
      a trace of its own component and view. [ri_step]: [RI] ([PInv],
      [PhI], [RT]) is kept by every extended step without orchestration;
      [ri_init], [ri_run]. [ri_nrun]: also by inserts, disposals, resets
      and restarts ([NStep]), everything but reactions.
    - [done_resume]: in an [RI] state, when [es_done]'s other premises
      hold, [resume] returns a program and [es_done]'s trace premise holds
      for it; [es_done_computed] is the step itself. [deeper_resume],
      [es_deeper_computed]: the same for [es_deeper].
    - [ri_done_computed]: along any reaction-free run from [init], every
      rewinding fiber whose remaining items are [Kept] can take [es_done]
      with the computed resume point. (Until 2026-12-28 this was stated
      for [ERun false] from [init], which has no [OInsert] and so no
      fiber: it held vacuously.)

    Hypotheses: those of [Episode.pinv_step] (a rank, [Total], and the
    service hypotheses of confluence), since the trace of a running fiber
    comes from [EPInv]; no [NoSpawn], no load bound. Runs are without
    reactions, which may break [PInv]. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode StateConf Compose.
From Cordis Require Import Ext.Rewind.
Import ListNotations.

Section Resume.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation Prog := (@Prog K Σ C).
  Local Notation View := (@View K).
  Local Notation S := (St Σ).
  Local Notation Ev := (@Ev K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation next := (next Σ).
  Local Notation oplog := (oplog Σ).
  Local Notation inilog := (inilog Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation view_of := (view_of Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation kmem := (kmem K_eq_dec).
  Local Notation Tr := (Episode.Tr K_eq_dec Σ prog).
  Local Notation Corr := (Episode.Corr K_eq_dec Σ prog).
  Local Notation rho := (Episode.rho K_eq_dec Σ).
  Local Notation resolveI := (Episode.resolveI K_eq_dec Σ prog).
  Local Notation ownIt := (Episode.ownIt K_eq_dec Σ).

  (** ** Computing the resume point *)
  Fixpoint replayF (l : list (Op Σ * nat)) (s : S) : option S :=
    match l with
    | [] => Some s
    | (a, t) :: l' => match run a t s with Some (s1, _, _) => replayF l' s1 | None => None end
    end.

  Lemma replayF_spec l s s' : Replay l s s' -> replayF l s = Some s'.
  Proof.
    induction 1 as [s|a t l s s1 g o s2 Hr Hl IH]; [reflexivity|].
    cbn; rewrite Hr; exact IH.
  Qed.

  (** Follow the body of [c] along [evs] (newest first, as in [Tr]). *)
  Fixpoint walk (c : C) (ρ : K -> option S) (evs : list Ev) : option Prog :=
    match evs with
    | [] => Some (cbody c)
    | TOp _ _ _ :: evs' =>
        match walk c ρ evs' with
        | Some (POp k a κ) =>
            match resolveI c ρ evs' k with
            | Some s0 =>
                match replayF (ownIt k evs') s0 with
                | Some s1 => match run a 0 s1 with Some (_, _, o) => Some (κ o) | None => None end
                | None => None
                end
            | None => None
            end
        | _ => None
        end
    | TProv _ _ _ :: evs' =>
        match walk c ρ evs' with Some (PProvide _ _ P) => Some P | _ => None end
    | TSpawn _ _ :: evs' =>
        match walk c ρ evs' with Some (PSpawn _ P) => Some P | _ => None end
    end.

  Lemma walk_tr c ρ evs P : Tr c ρ evs P -> walk c ρ evs = Some P.
  Proof.
    induction 1 as [|evs k a κ s0 s1 s' g o T IH R Rp X|evs k s P T IH|evs c' P T IH]; cbn.
    - reflexivity.
    - rewrite IH, R, (replayF_spec _ _ _ Rp), X; reflexivity.
    - rewrite IH; reflexivity.
    - rewrite IH; reflexivity.
  Qed.

  (** The events of the items, as [Corr] reads them. *)
  Definition ev_of (γ : State) (u : Undo) : option Ev :=
    match u with
    | UOp _ k _ t _ => match oplog γ t with Some a => Some (TOp Σ k a) | None => None end
    | UProv _ k p => match inilog γ p with Some s => Some (TProv Σ k s) | None => None end
    | USpawn _ m => match fibers γ m with Some fm => Some (TSpawn Σ (fcomp fm)) | None => None end
    end.

  Fixpoint evs_of (γ : State) (acc : list Undo) : option (list Ev) :=
    match acc with
    | [] => Some []
    | u :: acc' =>
        match ev_of γ u, evs_of γ acc' with Some e, Some evs => Some (e :: evs) | _, _ => None end
    end.

  Lemma corr_evs γ c w acc evs :
    Corr γ c w acc evs -> (forall m, In (USpawn Σ m) acc -> fibers γ m <> None) ->
    evs_of γ acc = Some evs.
  Proof.
    induction 1 as [|k p t g a acc evs Co IH Ho Hk|k p s0 acc evs Co IH Hi|m c' acc evs Co IH Hf];
      intros Hsp; cbn.
    - reflexivity.
    - rewrite Ho, IH; [reflexivity|]; intros m Hm; exact (Hsp m (or_intror Hm)).
    - rewrite Hi, IH; [reflexivity|]; intros m Hm; exact (Hsp m (or_intror Hm)).
    - destruct (fibers γ m) as [fm|] eqn:Hm; [|exfalso; exact (Hsp m (or_introl eq_refl) Hm)].
      rewrite (Hf fm eq_refl), IH; [reflexivity|]; intros m' Hm'; exact (Hsp m' (or_intror Hm')).
  Qed.

  (** The resume point: [walk] along the events of the kept items [acc],
      for the component [c] and the view [w] the fiber resumes with. *)
  Definition resume (γ : State) (c : C) (w : View) (acc : list Undo) : option Prog :=
    match evs_of γ acc with Some evs => walk c (rho γ w) evs | None => None end.

  Lemma resume_tr γ c w acc evs P :
    Tr c (rho γ w) evs P -> Corr γ c w acc evs -> (forall m, ~ In (USpawn Σ m) acc) ->
    resume γ c w acc = Some P.
  Proof.
    intros T Co NS; unfold resume.
    rewrite (corr_evs γ c w acc evs Co) by (intros m Hm; exfalso; exact (NS m Hm)).
    exact (walk_tr _ _ _ _ T).
  Qed.

  (** ** Dropping keys from a trace *)
  Variable drop : C -> list K -> C.
  Hypothesis Hdeps : forall c ks, cdeps (drop c ks) = kdrop K_eq_dec ks (cdeps c).
  Hypothesis Hprovs : forall c ks, cprovs (drop c ks) = cprovs c.
  Hypothesis Hbody : forall c ks, cbody (drop c ks) = cbody c.

  Local Notation Kept := (Rewind.Kept K_eq_dec Σ).
  Local Notation wdrop := (wdrop K_eq_dec).

  Lemma kept_tail ks u acc : Kept ks (u :: acc) -> Kept ks acc.
  Proof. intros H x Hx; exact (H x (or_intror Hx)). Qed.

  Lemma tr_narrow γ c ks w acc evs P :
    Tr c (rho γ w) evs P -> Corr γ c w acc evs -> Kept ks acc ->
    Tr (drop c ks) (rho γ (wdrop ks w)) evs P /\ Corr γ (drop c ks) (wdrop ks w) acc evs.
  Proof.
    intros H; revert acc; induction H as [|evs k a κ s0 s1 s' g o T IH R Rp X|evs k s0 P T IH|evs c' P T IH];
      intros acc Co Hk.
    - inversion Co; subst; split; [rewrite <- (Hbody c ks); constructor | constructor].
    - inversion Co as [|k' p t' g' a' acc' evs' Co' Ho Hkv| |]; subst.
      destruct (IH acc' Co' (kept_tail _ _ _ Hk)) as [T' C'].
      destruct (Hk _ (or_introl eq_refl)) as (k1 & p1 & t1 & g1 & [= <- <- <- <-] & Hks).
      assert (Ek : kmem k (cdeps (drop c ks)) = kmem k (cdeps c)).
      { rewrite Hdeps; destruct (kmem k (cdeps c)) eqn:E.
        - apply kmem_iff, in_kdrop; split; [apply (kmem_In K_eq_dec); exact E | exact Hks].
        - destruct (kmem k (kdrop K_eq_dec ks (cdeps c))) eqn:E'; [|reflexivity].
          apply kmem_iff, in_kdrop in E' as [E' _]; assert (kmem k (cdeps c) = true) by (apply kmem_iff; exact E'); congruence. }
      split.
      + eapply tr_op; [exact T' | | exact Rp | exact X].
        unfold Episode.resolveI in *; rewrite Ek.
        destruct (kmem k (cdeps c)); [|exact R].
        unfold Episode.rho in *; rewrite lookup_wdrop by exact Hks; exact R.
      + apply co_op; [exact C' | exact Ho|]; rewrite Ek.
        destruct (kmem k (cdeps c)); [|exact Hkv].
        rewrite lookup_wdrop by exact Hks; exact Hkv.
    - inversion Co; subst.
      destruct (Hk _ (or_introl eq_refl)) as (k1 & p1 & t1 & g1 & E & _); discriminate.
    - inversion Co; subst.
      destruct (Hk _ (or_introl eq_refl)) as (k1 & p1 & t1 & g1 & E & _); discriminate.
  Qed.

  (** Traces only see a component's body and which keys it declares. *)
  Lemma tr_conv c1 c2 ρ evs P :
    cbody c1 = cbody c2 -> (forall k, kmem k (cdeps c1) = kmem k (cdeps c2)) ->
    Tr c1 ρ evs P -> Tr c2 ρ evs P.
  Proof.
    intros Eb Ed; induction 1 as [|evs k a κ s0 s1 s' g o T IH R Rp X|evs k s0 P T IH|evs c' P T IH].
    - rewrite Eb; constructor.
    - eapply tr_op; [exact IH | | exact Rp | exact X].
      unfold Episode.resolveI in *; rewrite <- Ed; exact R.
    - apply tr_prov; exact IH.
    - apply tr_spawn; exact IH.
  Qed.

  Lemma corr_conv γ c1 c2 w acc evs :
    (forall k, kmem k (cdeps c1) = kmem k (cdeps c2)) ->
    Corr γ c1 w acc evs -> Corr γ c2 w acc evs.
  Proof.
    intros Ed; induction 1 as [|k p t g a acc evs Co IH Ho Hk|k p s0 acc evs Co IH Hi|m c' acc evs Co IH Hf].
    - constructor.
    - apply co_op; [exact IH | exact Ho|]; rewrite <- Ed; exact Hk.
    - apply co_prov; assumption.
    - apply co_spawn; assumption.
  Qed.

  Lemma kmem_kdrop k ks l : kmem k (kdrop K_eq_dec ks l) = kmem k l && negb (kmem k ks).
  Proof.
    destruct (kmem k (kdrop K_eq_dec ks l)) eqn:E.
    - apply kmem_iff, in_kdrop in E as [E1 E2]; rewrite (proj2 (kmem_iff K_eq_dec k l) E1), E2; reflexivity.
    - destruct (kmem k l) eqn:E1, (kmem k ks) eqn:E2; cbn; auto.
      exfalso; assert (Hin : In k (kdrop K_eq_dec ks l)) by (apply in_kdrop; split; [apply (kmem_In K_eq_dec)|]; assumption).
      rewrite (proj2 (kmem_iff K_eq_dec _ _) Hin) in E; discriminate.
  Qed.

  Lemma deps_drop_app c ks ks' k :
    kmem k (cdeps (drop (drop c ks) ks')) = kmem k (cdeps (drop c (ks ++ ks'))).
  Proof. rewrite !Hdeps, kdrop_app; reflexivity. Qed.
  (** ** Fibers that rewind hold the items of a trace *)
  Local Notation Ph := (@Ph K C).
  Local Notation PhI := (Rewind.PhI Σ prog drop).
  Local Notation EStep := (Rewind.EStep K_eq_dec Σ prog drop).
  Local Notation ERun := (Rewind.ERun K_eq_dec Σ prog drop).
  Local Notation NoSp := (Rewind.NoSp Σ).
  Local Notation SInvW := (SInvW K_eq_dec Σ prog).
  Local Notation PInv := (Episode.PInv K_eq_dec Σ prog).

  Definition TrOK (γ : State) (c : C) (acc : list Undo) (w : View) : Prop :=
    exists evs P, Tr c (rho γ w) evs P /\ Corr γ c w acc evs.

  Definition Rewinding (x : @Phase K C) : Prop :=
    match x with PRew _ | PGive _ => True | _ => False end.

  Definition RT (γ : State) (ph : Ph) : Prop :=
    forall m f, fibers γ m = Some f -> Rewinding (ph m) ->
      TrOK γ (fcomp f) (acc_of (life f)) (view_of (life f)).

  (** The children named by the spawn items [acc] keep their component
      (or are gone): what [Corr] reads of them. *)
  Definition SpF (γ γ' : State) (acc : list Undo) : Prop :=
    forall x, In (USpawn Σ x) acc -> forall fx', fibers γ' x = Some fx' ->
      exists fx, fibers γ x = Some fx /\ fcomp fx = fcomp fx'.

  Definition NFr (γ γ' : State) : Prop :=
    forall m fm, fibers γ m = Some fm -> SpF γ γ' (acc_of (life fm)).

  (** A step that changes only a root's record touches no child. *)
  Lemma nf_root (γ γ' : State) n fn : TInvW K_eq_dec Σ prog γ -> fibers γ n = Some fn -> parent Σ fn = None ->
    (forall x, x <> n -> fibers γ' x = fibers γ x) -> NFr γ γ'.
  Proof.
    intros T Hn Hp E m fm Hm x Hx fx' Hx'; destruct (Nat.eq_dec x n) as [->|Hne].
    - exfalso; pose proof (tw_so _ _ _ _ T m fm n fn Hm Hx Hn) as P; rewrite Hp in P; discriminate.
    - rewrite (E x Hne) in Hx'; exists fx'; auto.
  Qed.

  Lemma nf_setlife (γ : State) n fn l : TInvW K_eq_dec Σ prog γ -> fibers γ n = Some fn -> parent Σ fn = None ->
    NFr γ (set_life Σ γ n fn l).
  Proof.
    intros T Hn Hp; apply (nf_root γ _ n fn T Hn Hp); intros x Hx; rewrite fibers_set_life.
    apply Nat.eqb_neq in Hx; rewrite Hx; reflexivity.
  Qed.

  Lemma nf_setfiber (γ : State) n fn g : TInvW K_eq_dec Σ prog γ -> fibers γ n = Some fn -> parent Σ fn = None ->
    NFr γ (set_fiber Σ γ n g).
  Proof.
    intros T Hn Hp; apply (nf_root γ _ n fn T Hn Hp); intros x Hx; cbn; unfold fupd.
    apply Nat.eqb_neq in Hx; rewrite Hx; reflexivity.
  Qed.

  (** A fiber that is not running is a root. *)
  Lemma phi_root γ ph n f : PhI γ ph -> fibers γ n = Some f -> ph n <> PRun -> parent Σ f = None.
  Proof.
    intros PI Hn Hr; pose proof (ph_f _ _ _ _ _ PI n) as F; rewrite Hn in F.
    destruct (ph n) as [|ks|c ks|c]; cbn in F; [contradiction| | |].
    - destruct F as (f' & acc & w & [= <-] & Hp & _); exact Hp.
    - destruct F as (f' & P & acc & w & [= <-] & Hp & _); exact Hp.
    - destruct F as (f' & ks & acc & w & z & [= <-] & Hp & _); exact Hp.
  Qed.

  (** Items and views of a present fiber name entries already logged. *)
  Lemma trok_keep (γ γ' : State) m f :
    SInvW γ -> fibers γ m = Some f -> SpF γ γ' (acc_of (life f)) ->
    (forall p, p < next γ -> inilog γ' p = inilog γ p) ->
    (forall t, t < next γ -> oplog γ' t = oplog γ t) ->
    TrOK γ (fcomp f) (acc_of (life f)) (view_of (life f)) ->
    TrOK γ' (fcomp f) (acc_of (life f)) (view_of (life f)).
  Proof.
    intros SI Hm NS Ei Eo (evs & P & T & Co).
    pose proof (sinvw_wf K_eq_dec Σ prog γ SI) as W.
    exists evs, P; split.
    - apply (tr_ext K_eq_dec Σ prog _ (rho γ (view_of (life f)))); [|exact T].
      intros k; unfold Episode.rho; destruct (lookup_view K_eq_dec k _) as [p|] eqn:Hp; [|reflexivity].
      apply (lv_In K_eq_dec) in Hp.
      destruct (wf_view K_eq_dec Σ prog γ W m f k p Hm Hp) as (b & Hb & <- & _).
      symmetry; apply Ei; exact (wf_pids K_eq_dec Σ prog γ W k b Hb).
    - apply (corr_mono K_eq_dec Σ prog γ γ' _ _ _ evs Co).
      + intros k p t g Hin; apply Eo.
        exact (proj1 (proj2 (proj2 (pv_fib Σ prog γ (sinvw_prov K_eq_dec Σ prog γ SI) m f Hm) k p t g Hin))).
      + intros k p Hin; destruct (wf_uprov K_eq_dec Σ prog γ W m f k p Hm Hin) as (b & Hb & <- & _).
        apply Ei; exact (wf_pids K_eq_dec Σ prog γ W k b Hb).
      + exact NS.
  Qed.

  Lemma trok_pop γ c u acc w : TrOK γ c (u :: acc) w -> TrOK γ c acc w.
  Proof.
    intros (evs & P & T & Co).
    inversion Co as [|k p t g a acc' evs' Co'|k p s0 acc' evs' Co'|m c' acc' evs' Co']; subst;
      destruct (tr_drop K_eq_dec Σ prog c _ [_] evs' P T) as (P' & T'); exists evs', P'; auto.
  Qed.

  (** A Loading or Active fiber's items have a trace ([EPInv]). *)
  Lemma epl_trok γ c l : Episode.epl K_eq_dec Σ prog γ c l ->
    (exists P acc w, l = Loading Σ P acc w) \/ (exists acc w, l = Active Σ acc w) ->
    TrOK γ c (acc_of l) (view_of l).
  Proof.
    intros E [(P & acc & w & ->)|(acc & w & ->)]; cbn in E |- *;
      destruct E as (evs & T & Co); eexists _, _; split; eassumption.
  Qed.

  Local Ltac crush H :=
    cbn [Calculus.step] in H; unfold load_step, undo_step in H; cbv zeta in H;
    repeat match type of H with context [match ?e with _ => _ end] => destruct e eqn:? end;
    try discriminate; injection H as <-.

  Lemma inilog_core (γ γ' : State) ℓ p : step γ ℓ = Some γ' -> p < next γ -> inilog γ' p = inilog γ p.
  Proof.
    intros H Hp; destruct ℓ; crush H; cbn; try reflexivity;
      destruct (Nat.eqb_spec p (next γ)); try lia; reflexivity.
  Qed.

  Lemma oplog_core (γ γ' : State) ℓ t : step γ ℓ = Some γ' -> t < next γ -> oplog γ' t = oplog γ t.
  Proof.
    intros H Ht; destruct ℓ; crush H; cbn; try reflexivity;
      destruct (Nat.eqb_spec t (next γ)); try lia; reflexivity.
  Qed.

  Lemma rt_frame γ γ' ph ph' n :
    SInvW γ -> PhI γ ph -> RT γ ph -> NFr γ γ' -> Frame Σ γ γ' n -> (forall m, m <> n -> ph' m = ph m) ->
    (forall p, p < next γ -> inilog γ' p = inilog γ p) ->
    (forall t, t < next γ -> oplog γ' t = oplog γ t) ->
    (forall f', fibers γ' n = Some f' -> Rewinding (ph' n) ->
       TrOK γ' (fcomp f') (acc_of (life f')) (view_of (life f'))) ->
    RT γ' ph'.
  Proof.
    intros SI PI R NF Fr E Ei Eo Hn m f' Hm Hr.
    destruct (Nat.eq_dec m n) as [->|Hne]; [exact (Hn f' Hm Hr)|].
    rewrite (E m Hne) in Hr.
    destruct (Fr m Hne) as [E'|[(fm & d & H1 & H2)|E']].
    - rewrite E' in Hm.
      exact (trok_keep γ γ' m f' SI Hm (NF m f' Hm) Ei Eo (R m f' Hm Hr)).
    - rewrite H2 in Hm; injection Hm as <-; cbn [Calculus.comp Calculus.life].
      exact (trok_keep γ γ' m fm SI H1 (NF m fm H1) Ei Eo (R m fm H1 Hr)).
    - rewrite (ph_none _ _ _ _ _ PI m E') in Hr; contradiction.
  Qed.

  (** ** The invariants along extended runs without orchestration *)
  Variable rank : C -> nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Hypothesis Total : forall c k, In k (cprovs c) -> AllDoneProv Σ k (cbody c).
  Local Notation OpUsed := (Recovery.OpUsed Σ prog).
  Hypothesis Hwb : forall a t, OpUsed a -> WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    OpUsed a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : S),
    OpUsed a ->
    match run a t s, run a t' s with
    | None, None => True
    | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ s1 s2 /\ o1 = o2
    | _, _ => False
    end.
  Hypothesis HRI : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : S -> S), (@CoPair K Σ C prog) k a b -> ta <> tb ->
    yields (Σ := Σ) a ta g ->
    forall x, After ((@CoPair K Σ C prog) k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Hypothesis HCom : forall (k : K) (a b : Op Σ) (ta tb : nat), (@CoPair K Σ C prog) k a b -> ta <> tb ->
    Commute (Σ := Σ) a ta b tb.

  Local Notation pstep := (pinv_step K_eq_dec Σ prog rank Hrank Total Hwb HUI HTI HRI HCom).

  Lemma pinv_tw γ : PInv γ -> TInvW K_eq_dec Σ prog γ.
  Proof. intros P0; exact (c0_t _ _ _ _ (s_c _ _ _ _ (p_s _ _ _ _ P0))). Qed.

  Lemma pinv_sw γ : PInv γ -> SInvW γ.
  Proof. intros P0; exact (sinv_sinvw _ _ _ _ (p_s _ _ _ _ P0)). Qed.

  Lemma lc_nr n (ℓ : @Label C) : In ℓ (lifecycle_labels n) -> forall m i, ℓ <> OReact m i.
  Proof. intros Hin m i ->; cbn in Hin; intuition discriminate. Qed.

  Local Ltac postp H := exact (proj1 (proj2 (proj2 (proj2 H))) ltac:(assumption)).

  Lemma ext_pinv γ ph γ' ph' : PInv γ -> PhI γ ph -> EStep false γ ph γ' ph' -> PInv γ'.
  Proof.
    intros P0 PI H; pose proof (pinv_tw γ P0) as T.
    destruct H as [γ ph n ℓ γ' Hp Hin H|γ ph ℓ γ' Hf Ho H|γ ph n f ks γ' Hn Hp Hpar Hpv H
                  |γ ph n γ' Hp H|γ ph n ks γ' Hp H|γ ph n f ks acc w P Hn Hp Hl HK Htr
                  |γ ph n f c ks P acc w t Hn Hp Hl Hd Hr Hw|γ ph n c ks γ' Hp H|γ ph n f c ks ks' acc w P Hn Hp Hc Hl HKp Hne Hnew Htr|γ ph n c γ1 f1 Hp H H1|γ ph n ks γ' Hp H].
    - exact (pstep γ γ' ℓ (lc_nr n ℓ Hin) P0 H).
    - discriminate.
    - destruct H as [H|H]; refine (pstep γ γ' _ _ P0 H); intros ? ? E; discriminate E.
    - refine (pstep γ γ' _ _ P0 H); intros ? ? E; discriminate E.
    - refine (pstep γ γ' _ _ P0 H); intros ? ? E; discriminate E.
    - postp (done_post_w K_eq_dec Σ prog drop Hdeps Hprovs Hbody γ ph n f ks acc w P T PI Hn Hp Hl ltac:(eassumption) Htr).
    - postp (resume_post_w K_eq_dec Σ prog drop Hdeps Hprovs Hbody γ ph n f c ks P acc w t T PI Hn Hp Hl Hr Hw).
    - destruct H as [H|H]; refine (pstep γ γ' _ _ P0 H); intros ? ? E; discriminate E.
    - postp (deeper_post_w K_eq_dec Σ prog drop Hdeps Hprovs Hbody γ ph n f c ks ks' acc w P T PI Hn Hp Hc Hl Htr).
    - assert (P1 : PInv γ1) by (refine (pstep γ γ1 _ _ P0 H); intros ? ? E; discriminate E).
      postp (unloaded_post_w K_eq_dec Σ prog drop Hprovs Hbody γ ph n c γ1 f1 (pinv_tw γ1 P1) PI Hp H H1).
    - refine (pstep γ γ' _ _ P0 H); intros ? ? E; discriminate E.
  Qed.

  (** A core step keeps every name below the counter ([Episode.step_names]),
      and a child's name is below it. *)
  Lemma nf_core (γ γ' : State) ℓ : TInvW K_eq_dec Σ prog γ -> step γ ℓ = Some γ' -> NFr γ γ'.
  Proof.
    intros T H m fm Hm x Hx fx' Hx'.
    exact (step_names K_eq_dec Σ prog rank Hrank γ γ' ℓ T H x fx' Hx' (wf_spawn_lt _ _ _ _ (tw_wf _ _ _ _ T) m fm x Hm Hx)).
  Qed.

  (** A fiber that leaves [Loading] or [Active] for [Unloading], with the
      same items and view, keeps its trace. *)
  Lemma trok_leave γ n f l :
    PInv γ -> fibers γ n = Some f -> SpF γ (set_life Σ γ n f l) (acc_of (life f)) ->
    ((exists P acc w, life f = Loading Σ P acc w) \/ (exists acc w, life f = Active Σ acc w)) ->
    acc_of l = acc_of (life f) -> view_of l = view_of (life f) ->
    TrOK (set_life Σ γ n f l) (fcomp f) (acc_of l) (view_of l).
  Proof.
    intros P0 Hn NS Hl Ea Ev; rewrite Ea, Ev.
    pose proof (epl_trok γ (fcomp f) (life f) (p_e _ _ _ _ P0 n f Hn) Hl) as (evs & P & T & Co).
    exists evs, P; split.
    - apply (tr_ext K_eq_dec Σ prog _ (rho γ (view_of (life f)))); [|exact T]; intros k; reflexivity.
    - apply (corr_mono K_eq_dec Σ prog γ _ _ _ _ evs Co); try reflexivity; exact NS.
  Qed.

  Lemma rt_step γ ph γ' ph' : PInv γ -> PhI γ ph -> RT γ ph -> EStep false γ ph γ' ph' -> RT γ' ph'.
  Proof.
    intros P0 PI R H.
    pose proof (pinv_sw γ P0) as SI; pose proof (sinvw_wf _ _ _ _ SI) as W.
    pose proof (pinv_tw γ P0) as T.
    assert (Hcore : forall ℓ γ1, step γ ℓ = Some γ1 ->
      (forall p, p < next γ -> inilog γ1 p = inilog γ p) /\ (forall t, t < next γ -> oplog γ1 t = oplog γ t)).
    { intros ℓ γ1 Hs; split; intros; [apply (inilog_core γ γ1 ℓ) | apply (oplog_core γ γ1 ℓ)]; assumption. }
    assert (Hrefl : forall γ1 : State, inilog γ1 = inilog γ -> oplog γ1 = oplog γ ->
      (forall p, p < next γ -> inilog γ1 p = inilog γ p) /\ (forall t, t < next γ -> oplog γ1 t = oplog γ t)).
    { intros γ1 E1 E2; split; intros; [rewrite E1 | rewrite E2]; reflexivity. }
    destruct H as [γ ph n ℓ γ' Hp Hin H|γ ph ℓ γ' Hf Ho H|γ ph n f ks γ' Hn Hp Hpar Hpv H
                  |γ ph n γ' Hp H|γ ph n ks γ' Hp H|γ ph n f ks acc w P Hn Hp Hl HK Htr
                  |γ ph n f c ks P acc w t Hn Hp Hl Hd Hr Hw|γ ph n c ks γ' Hp H|γ ph n f c ks ks' acc w P Hn Hp Hc Hl HKp Hne Hnew Htr|γ ph n c γ1 f1 Hp H H1|γ ph n ks γ' Hp H].
    - (* a lifecycle step of a running fiber *)
      destruct (Hcore _ _ H) as [Ei Eo].
      apply (rt_frame γ γ' ph ph n SI PI R (nf_core γ γ' ℓ T H) (frame_lc K_eq_dec Σ prog γ γ' n ℓ W Hin H)); auto.
      intros f' _; rewrite Hp; cbn; contradiction.
    - discriminate.
    - (* es_rewind *)
      assert (Hγ : γ' = set_life Σ γ n f (Unloading Σ (acc_of (life f)) (view_of (life f)) None) /\
                   ((exists P acc w, life f = Loading Σ P acc w) \/ (exists acc w, life f = Active Σ acc w))).
      { destruct H as [H|H]; [destruct (divert_shape K_eq_dec Σ prog γ γ' n f H Hn) as (P & acc & w & Hl & ->)
                             | destruct (leave_shape K_eq_dec Σ prog γ γ' n f H Hn) as (acc & w & Hl & ->)];
          rewrite Hl; split; eauto 6. }
      destruct Hγ as [-> Hlf].
      apply (rt_frame γ _ ph _ n SI PI R (nf_setlife γ n f _ T Hn Hpar) (frame_set_life Σ _ _ _ _)); try (intros; reflexivity).
      + intros m Hm; unfold phset; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity.
      + rewrite fibers_set_life, Nat.eqb_refl; intros f' [= <-] _; cbn [Calculus.comp Calculus.life].
        exact (trok_leave γ n f (Unloading Σ (acc_of (life f)) (view_of (life f)) None) P0 Hn (nf_setlife γ n f _ T Hn Hpar n f Hn) Hlf eq_refl eq_refl).
    - (* es_undo *)
      destruct (fibers γ n) as [f|] eqn:Hn.
      2: { cbn [Calculus.step] in H; rewrite Hn in H; discriminate. }
      destruct (undo_shape K_eq_dec Σ prog γ γ' n f H Hn) as (u & acc & w & z & Hl & Hn' & Ho).
      destruct (Hcore _ _ H) as [Ei Eo].
      apply (rt_frame γ γ' ph ph n SI PI R (nf_core γ γ' _ T H)); auto.
      + intros m Hm; left; exact (Ho m Hm).
      + rewrite Hn'; intros f' [= <-] Hr; cbn [Calculus.comp Calculus.life acc_of view_of].
        assert (Hr0 : Rewinding (ph n)) by exact Hr.
        pose proof (trok_keep γ γ' n f SI Hn (nf_core γ γ' _ T H n f Hn) Ei Eo (R n f Hn Hr0)) as K1.
        rewrite Hl in K1; exact (trok_pop _ _ _ _ _ K1).
    - (* es_rew_unloaded *)
      destruct (Hcore _ _ H) as [Ei Eo].
      destruct (fibers γ n) as [f|] eqn:Hn.
      2: { cbn [Calculus.step] in H; rewrite Hn in H; discriminate. }
      destruct (unloaded_shape K_eq_dec Σ prog γ γ' n f H Hn) as (w & z & Hl & ->).
      apply (rt_frame γ _ ph _ n SI PI R (nf_core γ _ _ T H) (frame_set_life Σ _ _ _ _)); auto.
      + intros m Hm; unfold phset; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity.
      + unfold phset; rewrite Nat.eqb_refl; intros ? ? [].
    - (* es_done *)
      apply (rt_frame γ _ ph _ n SI PI R (nf_setfiber γ n f _ T Hn (phi_root γ ph n f PI Hn ltac:(rewrite Hp; discriminate))) (frame_set_fiber Σ _ _ _)); try (intros; reflexivity).
      + intros m Hm; unfold phset; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity.
      + unfold phset; rewrite Nat.eqb_refl; intros ? ? [].
    - (* es_resume *)
      apply (rt_frame γ _ ph _ n SI PI R (nf_setfiber γ n f _ T Hn (phi_root γ ph n f PI Hn ltac:(rewrite Hp; discriminate))) (frame_set_fiber Σ _ _ _)); try (intros; reflexivity).
      + intros m Hm; unfold phset; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity.
      + unfold phset; rewrite Nat.eqb_refl; intros ? ? [].
    - (* es_give *)
      pose proof (ph_f _ _ _ _ _ PI n) as F; rewrite Hp in F; cbn in F.
      destruct F as (f & P & acc & w & Hn & Hpar & Hpv & Hc & Hl & Hns).
      assert (Hγ : γ' = set_life Σ γ n f (Unloading Σ acc w None)).
      { destruct H as [H|H].
        - destruct (restart_shape _ _ _ γ γ' n H) as (f' & acc' & w' & Hn' & _ & [P' [Hl'|Hl']] & ->);
            rewrite Hn in Hn'; injection Hn' as <-; rewrite Hl in Hl'; [injection Hl' as _ <- <-; reflexivity | discriminate].
        - destruct (divert_shape K_eq_dec Σ prog γ γ' n f H Hn) as (P' & acc' & w' & Hl' & ->).
          rewrite Hl in Hl'; injection Hl' as _ <- <-; reflexivity. }
      subst γ'.
      apply (rt_frame γ _ ph _ n SI PI R (nf_setlife γ n f _ T Hn Hpar) (frame_set_life Σ _ _ _ _)); try (intros; reflexivity).
      + intros m Hm; unfold phset; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity.
      + rewrite fibers_set_life, Nat.eqb_refl; intros f' [= <-] _; cbn [Calculus.comp Calculus.life].
        refine (trok_leave γ n f (Unloading Σ acc w None) P0 Hn (nf_setlife γ n f _ T Hn Hpar n f Hn) _ _ _); [left; eauto | rewrite Hl; reflexivity | rewrite Hl; reflexivity].
    - (* es_deeper *)
      apply (rt_frame γ _ ph _ n SI PI R (nf_setfiber γ n f _ T Hn (phi_root γ ph n f PI Hn ltac:(rewrite Hp; discriminate))) (frame_set_fiber Σ _ _ _)); try (intros; reflexivity).
      + intros m Hm; unfold phset; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity.
      + unfold phset; rewrite Nat.eqb_refl; intros ? ? [].
    - (* es_unloaded *)
      destruct (Hcore _ _ H) as [Ei Eo].
      destruct (fibers γ n) as [f|] eqn:Hn.
      2: { cbn [Calculus.step] in H; rewrite Hn in H; discriminate. }
      destruct (unloaded_shape K_eq_dec Σ prog γ γ1 n f H Hn) as (w & z & Hl & ->).
      assert (NF : NFr γ (set_fiber Σ (set_life Σ γ n f (Inactive Σ z)) n (mkFiber Σ c (parent Σ f1) (disposed Σ f1) (life f1)))).
      { apply (nf_root γ _ n f T Hn (phi_root γ ph n f PI Hn ltac:(rewrite Hp; discriminate))).
        intros x Hx; cbn; unfold fupd; rewrite ?fibers_set_life; apply Nat.eqb_neq in Hx; rewrite ?Hx; reflexivity. }
      apply (rt_frame γ _ ph _ n SI PI R NF).
      + intros m Hm; left; cbn; unfold fupd; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity.
      + intros m Hm; unfold phset; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity.
      + exact Ei.
      + exact Eo.
      + unfold phset; rewrite Nat.eqb_refl; intros ? ? [].
    - (* es_retire: a core step; the fiber's record stays *)
      destruct (Hcore _ _ H) as [Ei Eo].
      destruct (fibers γ n) as [f|] eqn:Hn.
      2: { cbn [Calculus.step] in H; rewrite Hn in H; discriminate. }
      apply (rt_frame γ γ' ph ph n SI PI R (nf_core γ γ' _ T H) (frame_lc K_eq_dec Σ prog γ γ' n (LRetireChild n) W ltac:(cbn; tauto) H)); auto.
      intros f' Hf' Hr.
      assert (E : fcomp f' = fcomp f /\ life f' = life f).
      { pose proof H as H0; cbn [Calculus.step] in H0; rewrite Hn in H0.
        destruct (life f) as [| | |[|[| |x] acc] w z] eqn:Hl; try discriminate.
        destruct (fibers γ x) as [gx|] eqn:Hx; [|discriminate].
        destruct (_ || _); [discriminate|]; injection H0 as <-.
        cbn in Hf'; unfold fupd in Hf'; destruct (Nat.eqb_spec n x) as [<-|].
        - rewrite Hx in Hn; injection Hn as ->; injection Hf' as <-; cbn; split; congruence.
        - rewrite Hn in Hf'; injection Hf' as <-; split; congruence. }
      destruct E as [Ec El]; rewrite Ec, El.
      exact (trok_keep γ γ' n f SI Hn (nf_core γ γ' _ T H n f Hn) Ei Eo (R n f Hn Hr)).
  Qed.

  Record RI (γ : State) (ph : Ph) : Prop := {
    ri_p : PInv γ;
    ri_ph : PhI γ ph;
    ri_rt : RT γ ph
  }.

  Lemma ri_init : RI (@init K Σ C) (fun _ => PRun).
  Proof.
    split; [exact (pinv_init K_eq_dec Σ prog) | exact (phi_init Σ prog drop _) |].
    intros m f _ [].
  Qed.

  Lemma ri_step γ ph γ' ph' : RI γ ph -> EStep false γ ph γ' ph' -> RI γ' ph'.
  Proof.
    intros [P0 PI R] H; split.
    - exact (ext_pinv γ ph γ' ph' P0 PI H).
    - exact (phi_step _ _ _ _ Hbody _ γ ph γ' ph' (tw_wf _ _ _ _ (pinv_tw γ P0)) PI H).
    - exact (rt_step γ ph γ' ph' P0 PI R H).
  Qed.

  Lemma ri_run γ ph γ' ph' : RI γ ph -> ERun false γ ph γ' ph' -> RI γ' ph'.
  Proof.
    intros I H; induction H as [γ ph|γ ph γ1 ph1 γ2 ph2 S1 Rn IH]; [exact I|].
    exact (IH (ri_step _ _ _ _ I S1)).
  Qed.

  (** ** With orchestration other than reactions

      [EStep false] has no [OInsert], so its runs from [init] stay empty.
      [NStep] adds the orchestration a reaction-free run may take: insert,
      dispose, and reset or restart of a running fiber. *)
  Inductive NStep : State -> Ph -> State -> Ph -> Prop :=
  | ns_ext γ ph γ' ph' : EStep false γ ph γ' ph' -> NStep γ ph γ' ph'
  | ns_orch γ ph ℓ γ' : (forall n i, ℓ <> OReact n i) -> Rewind.orch_ok ph ℓ -> step γ ℓ = Some γ' ->
      NStep γ ph γ' ph.

  Inductive NRun : State -> Ph -> State -> Ph -> Prop :=
  | nr_nil γ ph : NRun γ ph γ ph
  | nr_cons γ ph γ1 ph1 γ2 ph2 : NStep γ ph γ1 ph1 -> NRun γ1 ph1 γ2 ph2 -> NRun γ ph γ2 ph2.

  (** Orchestration leaves the items and the view of a rewinding fiber. *)
  Lemma orch_rewinding (γ γ' : State) ph ℓ m f' : PhI γ ph -> fibers γ (next γ) = None ->
    (forall n i, ℓ <> OReact n i) -> Rewind.orch_ok ph ℓ -> step γ ℓ = Some γ' ->
    Rewinding (ph m) -> fibers γ' m = Some f' ->
    exists f, fibers γ m = Some f /\ fcomp f' = fcomp f /\ life f' = life f.
  Proof.
    intros PI Hf Hr Ho H Rw Hm.
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; try contradiction;
      try (exfalso; exact (Hr _ _ eq_refl)); crush H; cbn in Hm, Ho; unfold fupd in Hm;
      try (exists f'; auto; fail);
      match type of Hm with context [m =? ?x] => destruct (Nat.eqb_spec m x) as [->|] end;
      try (rewrite Ho in Rw; contradiction);
      try (exists f'; auto; fail);
      try (rewrite (ph_none _ _ _ _ _ PI (next γ) Hf) in Rw; contradiction).
    all: injection Hm as <-; eexists; split; [eassumption | auto].
  Qed.

  Lemma ri_nstep γ ph γ' ph' : RI γ ph -> NStep γ ph γ' ph' -> RI γ' ph'.
  Proof.
    intros I H; destruct H as [γ ph γ' ph' H|γ ph ℓ γ' Hr Ho H]; [exact (ri_step _ _ _ _ I H)|].
    destruct I as [P0 PI R].
    pose proof (pinv_sw γ P0) as SI; pose proof (sinvw_wf _ _ _ _ SI) as W; pose proof (pinv_tw γ P0) as T.
    split.
    - exact (pstep γ γ' ℓ Hr P0 H).
    - exact (phi_step _ _ _ _ Hbody true γ ph γ' ph W PI (es_orch K_eq_dec Σ prog drop true γ ph ℓ γ' eq_refl Ho H)).
    - intros m f' Hm Rw.
      assert (Hf : fibers γ (next γ) = None).
      { destruct (fibers γ (next γ)) as [f|] eqn:E; [|reflexivity].
        pose proof (wf_names K_eq_dec Σ prog γ W _ f E); lia. }
      destruct (orch_rewinding γ γ' ph ℓ m f' PI Hf Hr Ho H Rw Hm) as (f & Hm0 & Ec & El).
      rewrite Ec, El.
      exact (trok_keep γ γ' m f SI Hm0 (nf_core γ γ' ℓ T H m f Hm0) (fun p => inilog_core γ γ' ℓ p H)
               (fun t => oplog_core γ γ' ℓ t H) (R m f Hm0 Rw)).
  Qed.

  Lemma ri_nrun γ ph γ' ph' : RI γ ph -> NRun γ ph γ' ph' -> RI γ' ph'.
  Proof.
    intros I H; induction H as [γ ph|γ ph γ1 ph1 γ2 ph2 S1 Rn IH]; [exact I|].
    exact (IH (ri_nstep _ _ _ _ I S1)).
  Qed.

  (** ** The computed resume point meets the premise *)
  Theorem done_resume γ ph n f ks acc w :
    RI γ ph -> fibers γ n = Some f -> ph n = PRew ks -> life f = Unloading Σ acc w None -> Kept ks acc ->
    exists P, resume γ (drop (fcomp f) ks) (wdrop ks w) acc = Some P /\
      exists evs, Tr (drop (fcomp f) ks) (rho γ (wdrop ks w)) evs P /\
                  Corr γ (drop (fcomp f) ks) (wdrop ks w) acc evs.
  Proof.
    intros [P0 PI R] Hn Hp Hl HK.
    assert (Hr : Rewinding (ph n)) by (rewrite Hp; exact I).
    pose proof (kept_nosp _ _ ks acc HK) as NS.
    destruct (R n f Hn Hr) as (evs & P & T & Co); rewrite Hl in T, Co; cbn in T, Co.
    destruct (tr_narrow γ (fcomp f) ks w acc evs P T Co HK) as [T' C'].
    exists P; split; [exact (resume_tr γ _ _ acc evs P T' C' NS) | exists evs; split; assumption].
  Qed.

  Theorem deeper_resume γ ph n f c ks ks' acc w z :
    RI γ ph -> fibers γ n = Some f -> ph n = PGive c -> fcomp f = drop c ks ->
    life f = Unloading Σ acc w z -> Kept ks' acc ->
    exists P, resume γ (drop c (ks ++ ks')) (wdrop ks' w) acc = Some P /\
      exists evs, Tr (drop c (ks ++ ks')) (rho γ (wdrop ks' w)) evs P /\
                  Corr γ (drop c (ks ++ ks')) (wdrop ks' w) acc evs.
  Proof.
    intros [P0 PI R] Hn Hp Hc Hl HK.
    assert (Hr : Rewinding (ph n)) by (rewrite Hp; exact I).
    pose proof (kept_nosp _ _ ks' acc HK) as NS.
    destruct (R n f Hn Hr) as (evs & P & T & Co); rewrite Hl, Hc in T, Co; cbn in T, Co.
    destruct (tr_narrow γ (drop c ks) ks' w acc evs P T Co HK) as [T' C'].
    assert (Eb : cbody (drop (drop c ks) ks') = cbody (drop c (ks ++ ks'))) by (rewrite !Hbody; reflexivity).
    pose proof (tr_conv _ _ _ _ _ Eb (deps_drop_app c ks ks') T') as T''.
    pose proof (corr_conv γ _ _ _ _ _ (deps_drop_app c ks ks') C') as C''.
    exists P; split; [exact (resume_tr γ _ _ acc evs P T'' C'' NS) | exists evs; split; assumption].
  Qed.

  (** So [es_done] needs no trace premise: [Kept] and the computed point suffice. *)
  Theorem es_done_computed b γ ph n f ks acc w :
    RI γ ph -> fibers γ n = Some f -> ph n = PRew ks -> life f = Unloading Σ acc w None -> Kept ks acc ->
    exists P, resume γ (drop (fcomp f) ks) (wdrop ks w) acc = Some P /\
      EStep b γ ph
        (set_fiber Σ γ n (mkFiber Σ (drop (fcomp f) ks) (parent Σ f) (disposed Σ f) (Loading Σ P acc (wdrop ks w))))
        (phset ph n (PWait (fcomp f) ks)).
  Proof.
    intros I Hn Hp Hl HK.
    destruct (done_resume γ ph n f ks acc w I Hn Hp Hl HK) as (P & Hr & Htr).
    exists P; split; [exact Hr|]; exact (es_done K_eq_dec Σ prog drop b γ ph n f ks acc w P Hn Hp Hl HK Htr).
  Qed.

  Theorem es_deeper_computed b γ ph n f c ks ks' acc w :
    RI γ ph -> fibers γ n = Some f -> ph n = PGive c -> fcomp f = drop c ks ->
    life f = Unloading Σ acc w None -> Kept ks' acc ->
    ks' <> [] -> (forall k, In k ks' -> In k (cdeps c) /\ kmem k ks = false) ->
    exists P, resume γ (drop c (ks ++ ks')) (wdrop ks' w) acc = Some P /\
      EStep b γ ph
        (set_fiber Σ γ n (mkFiber Σ (drop c (ks ++ ks')) (parent Σ f) (disposed Σ f) (Loading Σ P acc (wdrop ks' w))))
        (phset ph n (PWait c (ks ++ ks'))).
  Proof.
    intros I Hn Hp Hc Hl HK Hne Hnew.
    destruct (deeper_resume γ ph n f c ks ks' acc w None I Hn Hp Hc Hl HK) as (P & Hr & Htr).
    exists P; split; [exact Hr|].
    exact (es_deeper K_eq_dec Σ prog drop b γ ph n f c ks ks' acc w P Hn Hp Hc Hl HK Hne Hnew Htr).
  Qed.

  (** Along any extended run from [init] without reactions. *)
  Theorem ri_done_computed γ ph n f ks acc w :
    NRun (@init K Σ C) (fun _ => PRun) γ ph ->
    fibers γ n = Some f -> ph n = PRew ks -> life f = Unloading Σ acc w None -> Kept ks acc ->
    exists P, resume γ (drop (fcomp f) ks) (wdrop ks w) acc = Some P /\
      EStep false γ ph
        (set_fiber Σ γ n (mkFiber Σ (drop (fcomp f) ks) (parent Σ f) (disposed Σ f) (Loading Σ P acc (wdrop ks w))))
        (phset ph n (PWait (fcomp f) ks)).
  Proof. intros Hrun; exact (es_done_computed false γ ph n f ks acc w (ri_nrun _ _ _ _ ri_init Hrun)). Qed.

  Theorem ri_deeper_computed γ ph n f c ks ks' acc w :
    NRun (@init K Σ C) (fun _ => PRun) γ ph ->
    fibers γ n = Some f -> ph n = PGive c -> fcomp f = drop c ks ->
    life f = Unloading Σ acc w None -> Kept ks' acc ->
    ks' <> [] -> (forall k, In k ks' -> In k (cdeps c) /\ kmem k ks = false) ->
    exists P, resume γ (drop c (ks ++ ks')) (wdrop ks' w) acc = Some P /\
      EStep false γ ph
        (set_fiber Σ γ n (mkFiber Σ (drop c (ks ++ ks')) (parent Σ f) (disposed Σ f) (Loading Σ P acc (wdrop ks' w))))
        (phset ph n (PWait c (ks ++ ks'))).
  Proof. intros Hrun; exact (es_deeper_computed false γ ph n f c ks ks' acc w (ri_nrun _ _ _ _ ri_init Hrun)). Qed.

End Resume.
