(** * The resume point read off the frames (docs/extensions/UNDO-ZIPPER.md, stage Z2)

    [Ext/RewindResume.v] computes the program a rewound fiber resumes from
    by replaying the kept items from the body ([resume]). [Ext/RewindFrames.v]
    keeps a frame beside each item and reads the program off the newest one
    ([focus]), which is what rt.js does. This file proves the two equal in
    every state an extended run without reactions reaches.

    - [frs_move]: the table along an extended step, read off the two states:
      an item more is a push, an item less a pop, otherwise nothing changes.
      So [es_done], [es_deeper] and [es_resume], which keep the items, keep
      the frames. On the core steps it is [RewindFrames.frs_step]
      ([move_step]).
    - [ATr]: frames aligned with the events of a trace. Every suffix of the
      frames, not only the whole, leads to the program its events lead to:
      two paths of the same length may meet at one program and differ below.
    - [ff_step], [ff_nstep], [fr_run]: along extended runs, inserts and
      disposals included, every fiber's frames are aligned with a
      trace that its items correspond to ([FT]).
    - [atr_path]: aligned frames are a [Path] from the body. [path_tr]: after
      any number of undos, the frames left lead to the program of the trace
      of the items left.
    - [frame_done], [frame_deeper]: where [es_done] or [es_deeper] applies,
      [focus] is the program [resume] computes, and the only one the trace
      premise of the step allows. [run_frame_done], [run_frame_deeper]: along
      any run from [init] ([core_frun]: a core run is one).

    The outputs in the frames come from the run itself, those of [resume]
    from a replay under token 0; they agree by [tr_det] and the trace of a
    running fiber ([EPInv]). Hypotheses are those of [RewindResume.ri_step].
    Instance: Examples/RewindFramesResumeEx.v. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode StateConf Compose.
From Cordis Require Import Ext.Rewind Ext.RewindResume Ext.RewindFrames.
Import ListNotations.

Section FramesResume.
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
  Local Notation Kept := (Rewind.Kept K_eq_dec Σ).
  Local Notation wdrop := (wdrop K_eq_dec).
  Local Notation resume := (RewindResume.resume K_eq_dec Σ prog).
  Local Notation Frame := (@Frame K Σ C).
  Local Notation mkFrame := (mkFrame Σ).
  Local Notation at_ := (at_ Σ).
  Local Notation fnext := (fnext Σ).
  Local Notation Path := (Path Σ).
  Local Notation focus := (focus Σ).
  Local Notation Frs := (@Frs K Σ C).
  Local Notation out_at := (out_at Σ).
  Local Notation PInv := (Episode.PInv K_eq_dec Σ prog).
  Local Notation SInvW := (SInvW K_eq_dec Σ prog).
  Local Notation OpUsed := (Recovery.OpUsed Σ prog).

  (** ** Frames aligned with a trace *)
  Inductive ATr (c : C) (ρ : K -> option S) : list Ev -> list Frame -> Prop :=
  | atr_nil : ATr c ρ [] []
  | atr_cons e evs f fs P :
      ATr c ρ evs fs -> Tr c ρ evs (at_ f) -> fnext f = Some P -> Tr c ρ (e :: evs) P ->
      ATr c ρ (e :: evs) (f :: fs).

  Lemma atr_len c ρ evs fs : ATr c ρ evs fs -> length evs = length fs.
  Proof. induction 1; cbn; congruence. Qed.

  Lemma atr_focus c ρ evs fs : ATr c ρ evs fs -> exists P, focus (cbody c) fs = Some P /\ Tr c ρ evs P.
  Proof. destruct 1 as [|e evs f fs P A T E T']; [exists (cbody c); split; [reflexivity | constructor] | exists P; auto]. Qed.

  Lemma corr_len γ c w acc evs : Corr γ c w acc evs -> length acc = length evs.
  Proof. induction 1; cbn; congruence. Qed.

  Lemma corr_tail γ c w u acc evs : Corr γ c w (u :: acc) evs -> exists e evs', evs = e :: evs' /\ Corr γ c w acc evs'.
  Proof. intros H; inversion H; subst; eauto. Qed.

  (** Moving an alignment to another component or view, trace by trace. *)
  Lemma atr_map γ c1 w1 ρ1 c2 ρ2 (Q : list Undo -> Prop) :
    (forall u acc, Q (u :: acc) -> Q acc) ->
    (forall acc evs P, Q acc -> Corr γ c1 w1 acc evs -> Tr c1 ρ1 evs P -> Tr c2 ρ2 evs P) ->
    forall evs fs, ATr c1 ρ1 evs fs -> forall acc, Q acc -> Corr γ c1 w1 acc evs -> ATr c2 ρ2 evs fs.
  Proof.
    intros Qt H evs fs A; induction A as [|e evs f fs P A IH T E T']; intros acc Hq Co; [constructor|].
    destruct acc as [|u acc]; [inversion Co|].
    destruct (corr_tail _ _ _ _ _ _ Co) as (e' & evs' & [= <- <-] & Co').
    exact (atr_cons c2 ρ2 e evs f fs P (IH acc (Qt _ _ Hq) Co') (H _ _ _ (Qt _ _ Hq) Co' T) E (H _ _ _ Hq Co T')).
  Qed.

  Lemma atr_ext c ρ1 ρ2 evs fs : (forall k, ρ1 k = ρ2 k) -> ATr c ρ1 evs fs -> ATr c ρ2 evs fs.
  Proof.
    intros Er; induction 1 as [|e evs f fs P A IH T E T']; [constructor|].
    exact (atr_cons c ρ2 e evs f fs P IH (tr_ext K_eq_dec Σ prog c ρ1 ρ2 _ _ Er T) E (tr_ext K_eq_dec Σ prog c ρ1 ρ2 _ _ Er T')).
  Qed.

  (** ** The table along an extended step *)
  Definition accl (γ : State) (m : nat) : nat :=
    match fibers γ m with Some f => length (acc_of (life f)) | None => 0 end.

  Definition cur (γ : State) (m : nat) : Prog :=
    match fibers γ m with Some f => match life f with Loading _ P _ _ => P | _ => PDone end | None => PDone end.

  Definition frs_move (γ γ' : State) (fr : Frs) : Frs := fun m =>
    if Nat.eqb (accl γ' m) (Datatypes.S (accl γ m)) then mkFrame (cur γ m) (out_at γ (cur γ m)) :: fr m
    else if Nat.eqb (Datatypes.S (accl γ' m)) (accl γ m) then tl (fr m)
    else fr m.

  Local Ltac crush H :=
    cbn [Calculus.step] in H; unfold load_step, undo_step in H; cbv zeta in H;
    repeat match type of H with context [match ?e with _ => _ end] => destruct e eqn:? end;
    try discriminate; injection H as <-.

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

  Lemma wf_fresh (γ : State) : WF γ -> fibers γ (next γ) = None.
  Proof.
    intros W; destruct (fibers γ (next γ)) as [f|] eqn:E; [|reflexivity].
    pose proof (wf_names K_eq_dec Σ prog γ W _ f E); lia.
  Qed.

  Lemma move_same (γ γ' : State) fr m : accl γ' m = accl γ m -> frs_move γ γ' fr m = fr m.
  Proof.
    intros E; unfold frs_move; rewrite E.
    destruct (Nat.eqb_spec (accl γ m) (Datatypes.S (accl γ m))); [lia|].
    destruct (Nat.eqb_spec (Datatypes.S (accl γ m)) (accl γ m)); [lia | reflexivity].
  Qed.

  Lemma move_push (γ γ' : State) fr m : accl γ' m = Datatypes.S (accl γ m) ->
    frs_move γ γ' fr m = mkFrame (cur γ m) (out_at γ (cur γ m)) :: fr m.
  Proof. intros E; unfold frs_move; rewrite E, Nat.eqb_refl; reflexivity. Qed.

  Lemma move_pop (γ γ' : State) fr m : Datatypes.S (accl γ' m) = accl γ m -> frs_move γ γ' fr m = tl (fr m).
  Proof.
    intros E; unfold frs_move; rewrite <- E, Nat.eqb_refl.
    destruct (Nat.eqb_spec (accl γ' m) (Datatypes.S (Datatypes.S (accl γ' m)))); [lia | reflexivity].
  Qed.

  Theorem move_step (γ γ' : State) ℓ fr : WF γ -> FrInv Σ prog γ fr -> step γ ℓ = Some γ' ->
    forall m, frs_move γ γ' fr m = frs_step Σ γ ℓ γ' fr m.
  Proof.
    intros W I H m; pose proof (wf_fresh γ W) as Hf.
    pose proof (I m) as Im; clear I W.
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; try destruct (Nat.eq_dec m n) as [->|Hmn];
      crush H; unfold frs_step, lifeo, fset, FrF in *;
      first [ rewrite move_same by (unfold accl; cbn; unfold fupd; norm; cbn in *; first [reflexivity | congruence])
            | rewrite move_push by (unfold accl; cbn; unfold fupd; norm; cbn in *; first [reflexivity | congruence])
            | rewrite move_pop by (unfold accl; cbn; unfold fupd; norm; cbn in *; first [reflexivity | congruence]) | idtac ];
      unfold cur; cbn; unfold fupd; norm; cbn in *; try congruence; auto.
    all: try (destruct Im as [F _]; inversion F; subst; cbn in *; congruence).
    (* a retired child: its own record, or another *)
    apply move_same; unfold accl; cbn; unfold fupd; destruct (Nat.eqb_spec n m) as [<-|]; [|reflexivity].
    rewrite Heqo in Heqo0; injection Heqo0 as <-; rewrite Heqo; reflexivity.
  Qed.

  (** ** How a step changes one fiber *)
  Inductive Mv (γ : State) (fo : option Fiber) (f' : Fiber) : Prop :=
  | mv_same f : fo = Some f -> fcomp f' = fcomp f -> acc_of (life f') = acc_of (life f) ->
      view_of (life f') = view_of (life f) -> Mv γ fo f'
  | mv_none : fo = None \/ (exists f, fo = Some f /\ acc_of (life f) = []) -> acc_of (life f') = [] -> Mv γ fo f'
  | mv_pop f u : fo = Some f -> fcomp f' = fcomp f -> acc_of (life f) = u :: acc_of (life f') ->
      view_of (life f') = view_of (life f) -> Mv γ fo f'
  | mv_push f P P' acc w u : fo = Some f -> fcomp f' = fcomp f -> life f = Loading Σ P acc w ->
      life f' = Loading Σ P' (u :: acc) w -> fnext (mkFrame P (out_at γ P)) = Some P' -> Mv γ fo f'.

  Lemma core_mv (γ γ' : State) ℓ : WF γ -> (forall n i, ℓ <> OReact n i) -> step γ ℓ = Some γ' ->
    forall m, match fibers γ' m with
              | Some f' => Mv γ (fibers γ m) f'
              | None => accl γ m = 0
              end.
  Proof.
    intros W Hr H m; pose proof (wf_fresh γ W) as Hf; clear W.
    destruct ℓ; try (exfalso; exact (Hr _ _ eq_refl)); clear Hr; crush H; unfold accl; cbn; unfold fupd; norm; cbn in *;
      try congruence;
      try (destruct (fibers γ m) eqn:?; [eapply mv_same; reflexivity | reflexivity]);
      try (eapply mv_same; [reflexivity | reflexivity | norm; reflexivity | norm; reflexivity]);
      try (eapply mv_none; [solve [left; reflexivity | right; eexists; split; [reflexivity | norm; reflexivity]] | reflexivity]);
      try (eapply mv_pop; [reflexivity | reflexivity | norm; reflexivity | norm; reflexivity]);
      try (eapply mv_push; [reflexivity | reflexivity | eassumption | reflexivity | cbn; norm; reflexivity]).
  Qed.

  (** ** Every fiber's frames are aligned with the trace of its items *)
  Definition FF (γ : State) (fs : list Frame) (fo : option Fiber) : Prop :=
    match fo with
    | None => fs = []
    | Some f => exists evs, ATr (fcomp f) (rho γ (view_of (life f))) evs fs /\
                            Corr γ (fcomp f) (view_of (life f)) (acc_of (life f)) evs
    end.

  Definition FT (γ : State) (fr : Frs) : Prop := forall m, FF γ (fr m) (fibers γ m).

  Lemma ft_init : FT (@init K Σ C) (frs0 Σ).
  Proof. intros m; reflexivity. Qed.

  Lemma ff_len γ fs f : FF γ fs (Some f) -> length fs = length (acc_of (life f)).
  Proof. intros (evs & A & Co); rewrite <- (atr_len _ _ _ _ A), (corr_len _ _ _ _ _ Co); reflexivity. Qed.

  Lemma ff_nil γ fs f : acc_of (life f) = [] -> fs = [] -> FF γ fs (Some f).
  Proof. intros E ->; exists []; rewrite E; split; constructor. Qed.

  (** An alignment reads only what is already logged. *)
  Lemma ff_keep (γ γ' : State) m f fs :
    SInvW γ -> fibers γ m = Some f -> SpF Σ γ γ' (acc_of (life f)) ->
    (forall p, p < next γ -> inilog γ' p = inilog γ p) ->
    (forall t, t < next γ -> oplog γ' t = oplog γ t) ->
    (forall k, rho γ (view_of (life f)) k = rho γ' (view_of (life f)) k) /\
    (FF γ fs (Some f) -> FF γ' fs (Some f)).
  Proof.
    intros SI Hm NS Ei Eo.
    pose proof (sinvw_wf K_eq_dec Σ prog γ SI) as W.
    assert (Er : forall k, rho γ (view_of (life f)) k = rho γ' (view_of (life f)) k).
    { intros k; unfold Episode.rho; destruct (lookup_view K_eq_dec k _) as [p|] eqn:Hp; [|reflexivity].
      apply (lv_In K_eq_dec) in Hp.
      destruct (wf_view K_eq_dec Σ prog γ W m f k p Hm Hp) as (b & Hb & <- & _).
      symmetry; apply Ei; exact (wf_pids K_eq_dec Σ prog γ W k b Hb). }
    split; [exact Er|]; intros (evs & A & Co); exists evs; split.
    - exact (atr_ext _ _ _ _ _ Er A).
    - apply (corr_mono K_eq_dec Σ prog γ γ' _ _ _ evs Co).
      + intros k p t g Hin; apply Eo.
        exact (proj1 (proj2 (proj2 (pv_fib Σ prog γ (sinvw_prov K_eq_dec Σ prog γ SI) m f Hm) k p t g Hin))).
      + intros k p Hin; destruct (wf_uprov K_eq_dec Σ prog γ W m f k p Hm Hin) as (b & Hb & <- & _).
        apply Ei; exact (wf_pids K_eq_dec Σ prog γ W k b Hb).
      + exact NS.
  Qed.

  Lemma ff_same γ fs f f' : fcomp f' = fcomp f -> acc_of (life f') = acc_of (life f) ->
    view_of (life f') = view_of (life f) -> FF γ fs (Some f) -> FF γ fs (Some f').
  Proof. intros E1 E2 E3; unfold FF; rewrite E1, E2, E3; auto. Qed.

  Section Steps.
  Hypothesis Hwb : forall a t, OpUsed a -> WellBehaved (Σ := Σ) a t.

  Local Notation trdet := (tr_det K_eq_dec Σ prog Hwb).

  (** Aligned frames are a path from the body. *)
  Lemma atr_path c ρ evs fs P : ATr c ρ evs fs -> focus (cbody c) fs = Some P -> Path (cbody c) fs P.
  Proof.
    intros A; revert P; induction A as [|e evs f fs P0 A IH T E T']; intros P H.
    - injection H as <-; constructor.
    - destruct (atr_focus _ _ _ _ A) as (Q & HQ & TQ).
      destruct (trdet c ρ ρ evs evs Q (at_ f) (fun _ _ => eq_refl) TQ T eq_refl) as [_ ->].
      exact (path_cons Σ _ f fs P (IH _ HQ) H).
  Qed.

  (** One fiber through a step, from its [Mv]. *)
  Lemma ff_mv (γ γ' : State) (fr : Frs) m f' :
    SInvW γ -> EPInv K_eq_dec Σ prog γ -> EPInv K_eq_dec Σ prog γ' -> NFr Σ γ γ' ->
    (forall p, p < next γ -> inilog γ' p = inilog γ p) ->
    (forall t, t < next γ -> oplog γ' t = oplog γ t) ->
    fibers γ' m = Some f' -> Mv γ (fibers γ m) f' ->
    FF γ (fr m) (fibers γ m) -> FF γ' (frs_move γ γ' fr m) (Some f').
  Proof.
    intros SI E0 E1 NF Ei Eo Hm' M F.
    destruct M as [f Hm Ec Ea Ev|Ho Ea|f u Hm Ec Ea Ev|f P P' acc w u Hm Ec Hl Hl' Hx].
    - rewrite move_same by (unfold accl; rewrite Hm, Hm', Ea; reflexivity); rewrite Hm in F.
      apply (ff_same γ' _ f f' Ec Ea Ev), (proj2 (ff_keep γ γ' m f _ SI Hm (NF m f Hm) Ei Eo)), F.
    - rewrite move_same; [apply ff_nil; [exact Ea|]|]; destruct Ho as [Ho|(f & Ho & E)].
      + rewrite Ho in F; exact F.
      + rewrite Ho in F; apply ff_len in F; rewrite E in F; destruct (fr m); [reflexivity | discriminate].
      + unfold accl; rewrite Ho, Hm', Ea; reflexivity.
      + unfold accl; rewrite Ho, Hm', Ea, E; reflexivity.
    - rewrite move_pop by (unfold accl; rewrite Hm, Hm', Ea; reflexivity); rewrite Hm in F.
      apply (proj2 (ff_keep γ γ' m f _ SI Hm (NF m f Hm) Ei Eo)) in F.
      destruct F as (evs & A & Co); unfold FF; rewrite Ec, Ev; rewrite Ea in Co.
      destruct (corr_tail _ _ _ _ _ _ Co) as (e & evs' & -> & Co').
      inversion A; subst; exists evs'; split; assumption.
    - rewrite move_push by (unfold accl; rewrite Hm, Hm', Hl, Hl'; reflexivity); rewrite Hm in F.
      unfold cur; rewrite Hm, Hl.
      destruct (ff_keep γ γ' m f (fr m) SI Hm (NF m f Hm) Ei Eo) as [Er KF].
      apply KF in F; destruct F as (evs & A & Co).
      pose proof (E0 m f Hm) as L0; pose proof (E1 m f' Hm') as L1; rewrite Ec in L1.
      rewrite Hl in *; rewrite Hl' in *; cbn [epl Calculus.acc_of Calculus.view_of] in *.
      destruct L0 as (ev0 & T0 & C0); destruct L1 as (ev1 & T1 & C1).
      apply (tr_ext K_eq_dec Σ prog _ _ _ _ _ Er) in T0.
      destruct (atr_focus _ _ _ _ A) as (Q & _ & TQ).
      assert (L : length ev0 = length evs)
        by (rewrite <- (corr_len _ _ _ _ _ C0), <- (corr_len _ _ _ _ _ Co); reflexivity).
      destruct (trdet _ _ _ _ _ _ _ (fun _ _ => eq_refl) T0 TQ L) as [-> _].
      destruct (corr_tail _ _ _ _ _ _ C1) as (e & ev2 & -> & C2).
      destruct (tr_drop K_eq_dec Σ prog _ _ [e] ev2 P' T1) as (Q2 & T2).
      assert (L2 : length ev2 = length evs)
        by (rewrite <- (corr_len _ _ _ _ _ C2), <- (corr_len _ _ _ _ _ Co); reflexivity).
      destruct (trdet _ _ _ _ _ _ _ (fun _ _ => eq_refl) T2 TQ L2) as [-> _].
      unfold FF; rewrite Ec, Hl'; cbn [Calculus.acc_of Calculus.view_of].
      exists (e :: evs); split; [|exact C1].
      exact (atr_cons _ _ e evs (mkFrame P (out_at γ P)) (fr m) P' A T0 Hx T1).
  Qed.

  (** Replacing one fiber's record, its items kept: the other fibers, and
      the frames, stay; the fiber itself needs the new alignment. *)
  Lemma ft_swap (γ : State) (fr : Frs) n f g :
    SInvW γ -> TInvW K_eq_dec Σ prog γ -> fibers γ n = Some f -> parent Σ f = None ->
    acc_of (life g) = acc_of (life f) -> FT γ fr ->
    (forall evs, ATr (fcomp f) (rho γ (view_of (life f))) evs (fr n) ->
                 Corr γ (fcomp f) (view_of (life f)) (acc_of (life f)) evs ->
                 ATr (fcomp g) (rho γ (view_of (life g))) evs (fr n) /\
                 Corr γ (fcomp g) (view_of (life g)) (acc_of (life f)) evs) ->
    FT (set_fiber Σ γ n g) (frs_move γ (set_fiber Σ γ n g) fr).
  Proof.
    intros SI T Hn Hp Ea F Hx m.
    pose proof (nf_setfiber K_eq_dec Σ prog γ n f g T Hn Hp) as NF.
    assert (Em : fibers (set_fiber Σ γ n g) m = if Nat.eqb m n then Some g else fibers γ m) by reflexivity.
    rewrite move_same.
    2:{ unfold accl; rewrite Em; destruct (Nat.eqb_spec m n) as [->|]; [rewrite Hn, Ea|]; reflexivity. }
    rewrite Em; destruct (Nat.eqb_spec m n) as [->|Hne].
    - pose proof (F n) as Fn; rewrite Hn in Fn; destruct Fn as (evs & A & Co).
      destruct (Hx evs A Co) as [A' C']; exists evs; split.
      + exact (atr_ext _ _ _ _ _ (fun k => eq_refl) A').
      + rewrite Ea; apply (corr_mono K_eq_dec Σ prog γ _ _ _ _ evs C'); try reflexivity; exact (NF n f Hn).
    - pose proof (F m) as Fm; destruct (fibers γ m) as [fm|] eqn:Hm; [|exact Fm].
      exact (proj2 (ff_keep γ (set_fiber Σ γ n g) m fm _ SI Hm (NF m fm Hm) (fun _ _ => eq_refl) (fun _ _ => eq_refl)) Fm).
  Qed.

  (** ** Along extended runs *)
  Variable drop : C -> list K -> C.
  Hypothesis Hdeps : forall c ks, cdeps (drop c ks) = kdrop K_eq_dec ks (cdeps c).
  Hypothesis Hprovs : forall c ks, cprovs (drop c ks) = cprovs c.
  Hypothesis Hbody : forall c ks, cbody (drop c ks) = cbody c.
  Variable rank : C -> nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Hypothesis Total : forall c k, In k (cprovs c) -> AllDoneProv Σ k (cbody c).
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

  Local Notation Ph := (@Ph K C).
  Local Notation EStep := (Rewind.EStep K_eq_dec Σ prog drop).
  Local Notation RI := (RewindResume.RI K_eq_dec Σ prog drop).
  Local Notation pstep := (pinv_step K_eq_dec Σ prog rank Hrank Total Hwb HUI HTI HRI HCom).

  Lemma ft_core (γ γ' : State) ℓ fr : PInv γ -> (forall n i, ℓ <> OReact n i) -> step γ ℓ = Some γ' ->
    FT γ fr -> FT γ' (frs_move γ γ' fr).
  Proof.
    intros P0 Hr H F m.
    pose proof (pstep γ γ' ℓ Hr P0 H) as P1.
    pose proof (pinv_sw K_eq_dec Σ prog γ P0) as SI; pose proof (pinv_tw K_eq_dec Σ prog γ P0) as T.
    pose proof (core_mv γ γ' ℓ (sinvw_wf _ _ _ _ SI) Hr H m) as M.
    destruct (fibers γ' m) as [f'|] eqn:Hm'.
    - apply ff_mv; auto; try exact (p_e _ _ _ _ P0); try exact (p_e _ _ _ _ P1).
      + exact (nf_core K_eq_dec Σ prog rank Hrank γ γ' ℓ T H).
      + intros p; exact (inilog_core K_eq_dec Σ prog γ γ' ℓ p H).
      + intros t; exact (oplog_core K_eq_dec Σ prog γ γ' ℓ t H).
    - cbn; rewrite move_same by (unfold accl at 1; rewrite Hm'; symmetry; exact M).
      pose proof (F m) as Fm; unfold accl in M; destruct (fibers γ m) as [f|]; [|exact Fm].
      apply ff_len in Fm; rewrite M in Fm; destruct (fr m); [reflexivity | discriminate].
  Qed.

  Theorem ff_step γ ph γ' ph' fr : RI γ ph -> EStep false γ ph γ' ph' -> FT γ fr -> FT γ' (frs_move γ γ' fr).
  Proof.
    intros [P0 PI _] H F.
    pose proof (pinv_sw K_eq_dec Σ prog γ P0) as SI; pose proof (pinv_tw K_eq_dec Σ prog γ P0) as T.
    assert (Rt : forall n f, fibers γ n = Some f -> ph n <> PRun -> parent Σ f = None)
      by (intros n f; exact (phi_root Σ prog drop γ ph n f PI)).
    destruct H as [γ ph n ℓ γ' Hp Hin H|γ ph ℓ γ' Hf Ho H|γ ph n f ks γ' Hn Hp Hpar Hpv H
                  |γ ph n γ' Hp H|γ ph n ks γ' Hp H|γ ph n f ks acc w P Hn Hp Hl HK Htr
                  |γ ph n f c ks P acc w t Hn Hp Hl Hd Hr Hw|γ ph n c ks γ' Hp H|γ ph n f c ks ks' acc w P Hn Hp Hc Hl HKp Hne Hnew Htr|γ ph n c γ1 f1 Hp H H1|γ ph n ks γ' Hp H].
    - exact (ft_core γ γ' ℓ fr P0 (lc_nr n ℓ Hin) H F).
    - discriminate.
    - destruct H as [H|H]; refine (ft_core γ γ' _ fr P0 _ H F); intros ? ? E; discriminate E.
    - refine (ft_core γ γ' _ fr P0 _ H F); intros ? ? E; discriminate E.
    - refine (ft_core γ γ' _ fr P0 _ H F); intros ? ? E; discriminate E.
    - (* es_done *)
      apply (ft_swap γ fr n f _ SI T Hn (Rt n f Hn ltac:(rewrite Hp; discriminate)));
        [rewrite Hl; reflexivity | exact F|].
      rewrite Hl; cbn; intros evs A Co; split.
      + exact (atr_map γ _ w _ _ _ (Kept ks) (kept_tail K_eq_dec Σ ks)
          (fun a e Q HQ C0 T0 => proj1 (tr_narrow K_eq_dec Σ prog drop Hdeps Hbody γ _ ks w a e Q T0 C0 HQ)) evs _ A acc HK Co).
      + destruct (atr_focus _ _ _ _ A) as (Q & _ & TQ).
        exact (proj2 (tr_narrow K_eq_dec Σ prog drop Hdeps Hbody γ _ ks w acc evs Q TQ Co HK)).
    - (* es_resume *)
      pose proof (ph_f _ _ _ _ _ PI n) as X; rewrite Hp in X; cbn in X.
      destruct X as (f' & P' & acc' & w' & Hn' & _ & [_ [NU _]] & Hc & Hl' & NS).
      rewrite Hn in Hn'; injection Hn' as <-; rewrite Hl in Hl'; injection Hl' as <- <- <-.
      apply (ft_swap γ fr n f _ SI T Hn (Rt n f Hn ltac:(rewrite Hp; discriminate)));
        [rewrite Hl; reflexivity | exact F|].
      rewrite Hl, Hc, <- Hw; cbn; intros evs A Co.
      set (Qk := fun a : list Undo => (forall k p, ~ In (UProv Σ k p) a) /\ (forall m, ~ In (USpawn Σ m) a)).
      assert (Hq : Qk acc) by (split; [exact NU | exact NS]).
      split.
      + refine (atr_map γ _ _ _ _ _ Qk _ _ evs _ A acc Hq Co).
        * intros u a [H1 H2]; split; intros; intros Hin; [eapply H1 | eapply H2]; right; exact Hin.
        * intros a e Q [H1 H2] C0 T0; exact (proj1 (tr_widen K_eq_dec Σ prog drop Hdeps Hbody γ c ks t Q a e T0 C0 H1 H2)).
      + destruct (atr_focus _ _ _ _ A) as (Q & _ & TQ).
        exact (proj2 (tr_widen K_eq_dec Σ prog drop Hdeps Hbody γ c ks t Q acc evs TQ Co NU NS)).
    - destruct H as [H|H]; refine (ft_core γ γ' _ fr P0 _ H F); intros ? ? E; discriminate E.
    - (* es_deeper *)
      apply (ft_swap γ fr n f _ SI T Hn (Rt n f Hn ltac:(rewrite Hp; discriminate)));
        [rewrite Hl; reflexivity | exact F|].
      rewrite Hl, Hc; cbn; intros evs A Co.
      assert (Eb : cbody (drop (drop c ks) ks') = cbody (drop c (ks ++ ks'))) by (rewrite !Hbody; reflexivity).
      pose proof (deps_drop_app K_eq_dec Σ prog drop Hdeps c ks ks') as Ed.
      split.
      + exact (atr_map γ _ w _ _ _ (Kept ks') (kept_tail K_eq_dec Σ ks')
          (fun a e Q HQ C0 T0 => tr_conv K_eq_dec Σ prog _ _ _ _ _ Eb Ed
             (proj1 (tr_narrow K_eq_dec Σ prog drop Hdeps Hbody γ _ ks' w a e Q T0 C0 HQ))) evs _ A acc HKp Co).
      + destruct (atr_focus _ _ _ _ A) as (Q & _ & TQ).
        exact (corr_conv K_eq_dec Σ prog γ _ _ _ _ _ Ed
                 (proj2 (tr_narrow K_eq_dec Σ prog drop Hdeps Hbody γ _ ks' w acc evs Q TQ Co HKp))).
    - (* es_unloaded *)
      assert (Hr : forall x i, @LUnloaded C n <> OReact x i) by (intros ? ? E; discriminate E).
      pose proof (pstep γ γ1 _ Hr P0 H) as P1; pose proof (ft_core γ γ1 _ fr P0 Hr H F) as F1.
      destruct (fibers γ n) as [f|] eqn:Hn.
      2: { cbn [Calculus.step] in H; rewrite Hn in H; discriminate. }
      destruct (unloaded_shape K_eq_dec Σ prog γ γ1 n f H Hn) as (w & z & Hl & E1).
      assert (Ef1 : f1 = mkFiber Σ (fcomp f) (parent Σ f) (disposed Σ f) (Inactive Σ z)).
      { rewrite E1, fibers_set_life, Nat.eqb_refl in H1; injection H1 as <-; reflexivity. }
      assert (Hpar : parent Σ f1 = None) by (rewrite Ef1; exact (Rt n f Hn ltac:(rewrite Hp; discriminate))).
      assert (El : life f1 = Inactive Σ z) by (rewrite Ef1; reflexivity).
      pose proof (ft_swap γ1 (frs_move γ γ1 fr) n f1 (mkFiber Σ c (parent Σ f1) (disposed Σ f1) (life f1))
                    (pinv_sw _ _ _ _ P1) (pinv_tw _ _ _ _ P1) H1 Hpar eq_refl F1) as F2.
      match type of F2 with ?X -> _ => assert (HX : X) end.
      { rewrite El; cbn; intros evs A Co; inversion Co; subst; inversion A; subst; split; constructor. }
      specialize (F2 HX); intros m; specialize (F2 m).
      assert (Ea : accl (set_fiber Σ γ1 n (mkFiber Σ c (parent Σ f1) (disposed Σ f1) (life f1))) m = accl γ1 m).
      { unfold accl; cbn; unfold fupd; destruct (Nat.eqb_spec m n) as [->|]; [rewrite H1|]; reflexivity. }
      rewrite (move_same γ1 _ _ m Ea) in F2.
      unfold frs_move at 1; rewrite Ea; exact F2.
    - refine (ft_core γ γ' _ fr P0 _ H F); intros ? ? E; discriminate E.
  Qed.

  (** A reaction-free run ([RewindResume.NRun]) with its table. *)
  Local Notation NStep := (RewindResume.NStep K_eq_dec Σ prog drop).
  Local Notation NRun := (RewindResume.NRun K_eq_dec Σ prog drop).
  Local Notation rinstep := (ri_nstep K_eq_dec Σ prog drop Hdeps Hprovs Hbody rank Hrank Total Hwb HUI HTI HRI HCom).

  Theorem ff_nstep γ ph γ' ph' fr : RI γ ph -> NStep γ ph γ' ph' -> FT γ fr -> FT γ' (frs_move γ γ' fr).
  Proof.
    intros I H F; destruct H as [γ ph γ' ph' H|γ ph ℓ γ' Hr _ H]; [exact (ff_step _ _ _ _ _ I H F)|].
    exact (ft_core γ γ' ℓ fr (ri_p _ _ _ _ _ _ I) Hr H F).
  Qed.

  Inductive FRun : State -> Ph -> Frs -> State -> Ph -> Frs -> Prop :=
  | fr_nil γ ph fr : FRun γ ph fr γ ph fr
  | fr_cons γ ph fr γ1 ph1 γ2 ph2 fr2 :
      NStep γ ph γ1 ph1 -> FRun γ1 ph1 (frs_move γ γ1 fr) γ2 ph2 fr2 -> FRun γ ph fr γ2 ph2 fr2.

  Lemma nrun_frun γ ph γ' ph' : NRun γ ph γ' ph' -> forall fr, exists fr', FRun γ ph fr γ' ph' fr'.
  Proof.
    induction 1 as [γ ph|γ ph γ1 ph1 γ2 ph2 S1 _ IH]; intros fr; [exists fr; constructor|].
    destruct (IH (frs_move γ γ1 fr)) as (fr' & R); exists fr'; exact (fr_cons _ _ _ _ _ _ _ _ S1 R).
  Qed.

  Lemma frun_app γ ph fr γ1 ph1 fr1 γ2 ph2 fr2 :
    FRun γ ph fr γ1 ph1 fr1 -> FRun γ1 ph1 fr1 γ2 ph2 fr2 -> FRun γ ph fr γ2 ph2 fr2.
  Proof. induction 1; intros R; [exact R|]; eapply fr_cons; [eassumption | auto]. Qed.

  (** A core run without reactions is such a run, with every phase [PRun]. *)
  Fixpoint mv_run (γ : State) (ls : list (@Label C)) (fr : Frs) : Frs :=
    match ls with
    | [] => fr
    | ℓ :: ls' => match step γ ℓ with Some γ' => mv_run γ' ls' (frs_move γ γ' fr) | None => fr end
    end.

  Lemma core_frun ls (γ γ' : State) fr : (forall n i, ~ In (OReact n i) ls) ->
    run_labels K_eq_dec Σ prog γ ls = Some γ' -> FRun γ (fun _ => PRun) fr γ' (fun _ => PRun) (mv_run γ ls fr).
  Proof.
    revert γ fr; induction ls as [|ℓ ls IH]; cbn; intros γ fr Hr H; [injection H as <-; constructor|].
    destruct (step γ ℓ) as [γ1|] eqn:E; [|discriminate].
    refine (fr_cons _ _ _ γ1 (fun _ => PRun) _ _ _ _ (IH γ1 _ (fun n i Hin => Hr n i (or_intror Hin)) H)).
    assert (He : forall n, In ℓ (lifecycle_labels n) -> NStep γ (fun _ => PRun) γ1 (fun _ => PRun))
      by (intros n Hin; exact (ns_ext _ _ _ _ _ _ _ _ (es_run K_eq_dec Σ prog drop false γ (fun _ => PRun) n ℓ γ1 eq_refl Hin E))).
    assert (Ho : Rewind.orch_ok (fun _ : nat => @PRun K C) ℓ -> NStep γ (fun _ => PRun) γ1 (fun _ => PRun))
      by (intros Ho; exact (ns_orch _ _ _ _ _ _ ℓ _ (fun n i En => Hr n i (or_introl En)) Ho E)).
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n];
      first [exact (Ho I) | exact (Ho eq_refl) | apply (He n); cbn; tauto].
  Qed.

  Theorem fr_run γ ph fr γ' ph' fr' : FRun γ ph fr γ' ph' fr' -> RI γ ph -> FT γ fr -> RI γ' ph' /\ FT γ' fr'.
  Proof.
    induction 1 as [γ ph fr|γ ph fr γ1 ph1 γ2 ph2 fr2 S1 _ IH]; intros I F; [auto|].
    exact (IH (rinstep _ _ _ _ I S1) (ff_nstep _ _ _ _ _ I S1 F)).
  Qed.

  (** ** The frames left, the trace of the items left, and [resume] *)
  Theorem path_tr γ fr n f acc1 acc2 : FT γ fr -> fibers γ n = Some f -> acc_of (life f) = acc1 ++ acc2 ->
    exists fs1 fs2 evs P, fr n = fs1 ++ fs2 /\ length fs1 = length acc1 /\
      Path (cbody (fcomp f)) fs2 P /\ focus (cbody (fcomp f)) fs2 = Some P /\
      Tr (fcomp f) (rho γ (view_of (life f))) evs P /\
      Corr γ (fcomp f) (view_of (life f)) acc2 evs.
  Proof.
    intros F Hn Ha; specialize (F n); rewrite Hn in F; destruct F as (evs & A & Co).
    rewrite Ha in Co; clear Ha; revert evs A Co; generalize (fr n) as fs.
    induction acc1 as [|u acc1 IH]; intros fs evs A Co.
    - destruct (atr_focus _ _ _ _ A) as (P & HP & T); exists [], fs, evs, P.
      repeat split; auto; exact (atr_path _ _ _ _ _ A HP).
    - destruct (corr_tail _ _ _ _ _ _ Co) as (e & evs' & -> & Co'); inversion A; subst.
      destruct (IH _ _ ltac:(eassumption) Co') as (fs1 & fs2 & ev2 & Q & -> & L & R).
      eexists (_ :: fs1), fs2, ev2, Q; repeat split; [cbn; rewrite L; reflexivity | apply R ..].
  Qed.

  (** The program any trace premise allows is the one in the frames. *)
  Lemma focus_tr γ fr n f c w acc evs P :
    FT γ fr -> fibers γ n = Some f -> acc_of (life f) = acc -> cbody c = cbody (fcomp f) ->
    (forall evs P, Tr (fcomp f) (rho γ (view_of (life f))) evs P -> Corr γ (fcomp f) (view_of (life f)) acc evs ->
       Tr c (rho γ w) evs P) ->
    Tr c (rho γ w) evs P -> Corr γ c w acc evs -> focus (cbody c) (fr n) = Some P.
  Proof.
    intros F Hn Ha Eb Hx T Co; specialize (F n); rewrite Hn in F; destruct F as (ev & A & C0).
    rewrite Ha in C0; destruct (atr_focus _ _ _ _ A) as (P' & HP & T').
    pose proof (Hx _ _ T' C0) as T2.
    assert (L : length evs = length ev)
      by (rewrite <- (corr_len _ _ _ _ _ C0), <- (corr_len _ _ _ _ _ Co); reflexivity).
    destruct (trdet _ _ _ _ _ _ _ (fun _ _ => eq_refl) T T2 L) as [_ ->]; rewrite Eb; exact HP.
  Qed.

  Theorem frame_done γ ph fr n f ks acc w :
    RI γ ph -> FT γ fr -> fibers γ n = Some f -> ph n = PRew ks -> life f = Unloading Σ acc w None -> Kept ks acc ->
    exists P, focus (cbody (fcomp f)) (fr n) = Some P /\
      resume γ (drop (fcomp f) ks) (wdrop ks w) acc = Some P /\
      (forall evs P', Tr (drop (fcomp f) ks) (rho γ (wdrop ks w)) evs P' ->
         Corr γ (drop (fcomp f) ks) (wdrop ks w) acc evs -> P' = P).
  Proof.
    intros I F Hn Hp Hl HK.
    destruct (done_resume K_eq_dec Σ prog drop Hdeps Hbody γ ph n f ks acc w I Hn Hp Hl HK) as (P & Hr & evs & T & Co).
    assert (G : forall evs P', Tr (drop (fcomp f) ks) (rho γ (wdrop ks w)) evs P' ->
         Corr γ (drop (fcomp f) ks) (wdrop ks w) acc evs -> focus (cbody (fcomp f)) (fr n) = Some P').
    { intros ev P' T' C'; rewrite <- (Hbody (fcomp f) ks).
      refine (focus_tr γ fr n f _ (wdrop ks w) acc ev P' F Hn _ (Hbody _ _) _ T' C'); [rewrite Hl; reflexivity|].
      rewrite Hl; cbn; intros e Q TQ CQ; exact (proj1 (tr_narrow K_eq_dec Σ prog drop Hdeps Hbody γ _ ks w acc e Q TQ CQ HK)). }
    exists P; split; [exact (G _ _ T Co) | split; [exact Hr|]].
    intros ev P' T' C'; pose proof (G _ _ T' C') as E; rewrite (G _ _ T Co) in E; congruence.
  Qed.

  Theorem frame_deeper γ ph fr n f c ks ks' acc w z :
    RI γ ph -> FT γ fr -> fibers γ n = Some f -> ph n = PGive c -> fcomp f = drop c ks ->
    life f = Unloading Σ acc w z -> Kept ks' acc ->
    exists P, focus (cbody c) (fr n) = Some P /\
      resume γ (drop c (ks ++ ks')) (wdrop ks' w) acc = Some P /\
      (forall evs P', Tr (drop c (ks ++ ks')) (rho γ (wdrop ks' w)) evs P' ->
         Corr γ (drop c (ks ++ ks')) (wdrop ks' w) acc evs -> P' = P).
  Proof.
    intros I F Hn Hp Hc Hl HK.
    destruct (deeper_resume K_eq_dec Σ prog drop Hdeps Hbody γ ph n f c ks ks' acc w z I Hn Hp Hc Hl HK) as (P & Hr & evs & T & Co).
    assert (Eb : cbody (drop (drop c ks) ks') = cbody (drop c (ks ++ ks'))) by (rewrite !Hbody; reflexivity).
    pose proof (deps_drop_app K_eq_dec Σ prog drop Hdeps c ks ks') as Ed.
    assert (G : forall evs P', Tr (drop c (ks ++ ks')) (rho γ (wdrop ks' w)) evs P' ->
         Corr γ (drop c (ks ++ ks')) (wdrop ks' w) acc evs -> focus (cbody c) (fr n) = Some P').
    { intros ev P' T' C'; rewrite <- (Hbody c (ks ++ ks')).
      refine (focus_tr γ fr n f _ (wdrop ks' w) acc ev P' F Hn _ _ _ T' C');
        [rewrite Hl; reflexivity | rewrite Hc, !Hbody; reflexivity|].
      rewrite Hl, Hc; cbn; intros e Q TQ CQ; apply (tr_conv K_eq_dec Σ prog _ _ _ _ _ Eb Ed).
      exact (proj1 (tr_narrow K_eq_dec Σ prog drop Hdeps Hbody γ _ ks' w acc e Q TQ CQ HK)). }
    exists P; split; [exact (G _ _ T Co) | split; [exact Hr|]].
    intros ev P' T' C'; pose proof (G _ _ T' C') as E; rewrite (G _ _ T Co) in E; congruence.
  Qed.

  (** Along any run from [init] without reactions. *)
  Lemma frun_init γ ph fr : FRun (@init K Σ C) (fun _ => PRun) (frs0 Σ) γ ph fr -> RI γ ph /\ FT γ fr.
  Proof. intros R; exact (fr_run _ _ _ _ _ _ R (ri_init K_eq_dec Σ prog drop) ft_init). Qed.

  Theorem run_frame_done γ ph fr n f ks acc w :
    FRun (@init K Σ C) (fun _ => PRun) (frs0 Σ) γ ph fr ->
    fibers γ n = Some f -> ph n = PRew ks -> life f = Unloading Σ acc w None -> Kept ks acc ->
    exists P, focus (cbody (fcomp f)) (fr n) = Some P /\
      resume γ (drop (fcomp f) ks) (wdrop ks w) acc = Some P.
  Proof.
    intros R Hn Hp Hl HK; destruct (frun_init _ _ _ R) as [I F].
    destruct (frame_done γ ph fr n f ks acc w I F Hn Hp Hl HK) as (P & H1 & H2 & _); eauto.
  Qed.

  Theorem run_frame_deeper γ ph fr n f c ks ks' acc w z :
    FRun (@init K Σ C) (fun _ => PRun) (frs0 Σ) γ ph fr ->
    fibers γ n = Some f -> ph n = PGive c -> fcomp f = drop c ks -> life f = Unloading Σ acc w z -> Kept ks' acc ->
    exists P, focus (cbody c) (fr n) = Some P /\
      resume γ (drop c (ks ++ ks')) (wdrop ks' w) acc = Some P.
  Proof.
    intros R Hn Hp Hc Hl HK; destruct (frun_init _ _ _ R) as [I F].
    destruct (frame_deeper γ ph fr n f c ks ks' acc w z I F Hn Hp Hc Hl HK) as (P & H1 & H2 & _); eauto.
  Qed.
  End Steps.
End FramesResume.
