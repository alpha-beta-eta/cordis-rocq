(** * The resume point the fork saves (docs/extensions/UNDO-ZIPPER.md, stage Z3)

    rt.js resumes from the newest item kept: the program recorded there,
    applied to the output recorded there ([RewindFrames.focus]). The
    package [@cordisjs/freer] of the fork records less and reads elsewhere.
    Its trace holds, for each instruction it ran, the node of that
    instruction ([at]), and besides the node where the load stopped
    ([end]); no output. After a rewind that keeps the first [n]
    instructions it goes on at [prev[n].at], the node of the first
    instruction undone, or at [end] when none was ([resume] in
    packages/freer/src/index.ts, fork 94533a1). The trace is the one of the
    load that was rewound: rewinding deeper does not touch it.

    This file proves that this is the same program.

    - [saved_at fs e n]: [prev[n].at], else [end], read off the frames [fs]
      of the rewound load (newest first). [saved_path], [saved_focus]: on a
      path to [e], it is where the oldest [n] frames lead, that is, what
      rt.js reads off the newest frame kept. The outputs are not needed.
    - [ARun m]: a reaction-free extended run along which fiber [m] is
      rewinding, waiting or giving up ([ph m <> PRun]) after every step.
      [away_frames]: its frames are then only taken off the top, so what is
      left is the oldest part of the frames it had.
    - [saved_done], [saved_deeper]: where [es_done] or [es_deeper] applies
      after such a run, [resume] computes [saved_at] of the frames the
      fiber had when it left [PRun]. [run_saved_done], [run_saved_deeper]:
      the same from [init].
    - [forest_saved_done], [forest_saved_deeper]: with the accumulator read
      off the forest of effects as in [Ext/ForestResume.v].

    The reading. One entry of the trace is one instruction with an item: an
    effect (with the accesses to its keys) or a read of a service. The core
    makes no effect of a read, it only logs the access; so the forest [F]
    here, as in [Ext/ForestResume.v], has a node without children for each
    read, in its place among the effects. Not covered: choice points
    (after a catch the handler's nodes do not lie on the path from the
    body), [par] regions, and a load stopped at [await]. That the package
    does what is described here is not proved.
    Instance: Examples/RewindSavedEx.v. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode StateConf Compose.
From Cordis Require Import Ext.Rewind Ext.RewindResume Ext.RewindFrames Ext.RewindFramesResume Ext.ForestResume.
Import ListNotations.

Section Saved.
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

  Local Notation FT := (FT K_eq_dec Σ prog).
  Local Notation accl := (accl Σ).
  Local Notation frs_move := (frs_move Σ).

  (** ** The saved point on a path *)
  Definition saved_at (fs : list Frame) (e : Prog) (n : nat) : Prog := nth n (map at_ (rev fs)) e.

  Theorem saved_path B fs1 fs2 e : Path B (fs1 ++ fs2) e -> Path B fs2 (saved_at (fs1 ++ fs2) e (length fs2)).
  Proof.
    unfold saved_at; destruct fs1 as [|f fs1 _] using rev_ind; intros H.
    - cbn [app] in *; rewrite nth_overflow by (rewrite length_map, length_rev; lia); exact H.
    - rewrite <- app_assoc in H |- *; cbn [app] in *.
      destruct (path_suffix Σ B fs1 (f :: fs2) e H) as (P & HP & _).
      rewrite rev_app_distr; cbn [rev]; rewrite <- app_assoc, map_app; cbn [app map].
      rewrite app_nth2 by (rewrite length_map, length_rev; lia).
      rewrite length_map, length_rev, Nat.sub_diag; cbn; exact (proj1 (path_pop Σ _ _ _ _ HP)).
  Qed.

  Corollary saved_focus B fs1 fs2 e : Path B (fs1 ++ fs2) e ->
    focus B fs2 = Some (saved_at (fs1 ++ fs2) e (length fs2)).
  Proof. intros H; exact (path_focus Σ _ _ _ (saved_path _ _ _ _ H)). Qed.

  Section Steps.
  Hypothesis Hwb : forall a t, OpUsed a -> WellBehaved (Σ := Σ) a t.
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
  Local Notation RI := (RI K_eq_dec Σ prog drop).
  Local Notation NStep := (RewindResume.NStep K_eq_dec Σ prog drop).
  Local Notation FRun := (FRun K_eq_dec Σ prog drop).

  (** ** While a fiber is away from [PRun] *)
  Inductive ARun (m : nat) : State -> Ph -> Frs -> State -> Ph -> Frs -> Prop :=
  | ar_nil γ ph fr : ARun m γ ph fr γ ph fr
  | ar_cons γ ph fr γ1 ph1 γ2 ph2 fr2 :
      NStep γ ph γ1 ph1 -> ph1 m <> PRun -> ARun m γ1 ph1 (frs_move γ γ1 fr) γ2 ph2 fr2 ->
      ARun m γ ph fr γ2 ph2 fr2.

  Local Ltac crush H :=
    cbn [Calculus.step] in H; unfold load_step, undo_step in H; cbv zeta in H;
    repeat match type of H with context [match ?e with _ => _ end] => destruct e eqn:? end;
    try discriminate; injection H as <-.

  Local Ltac norm :=
    repeat (cbn in *; match goal with
      | E : Calculus.fibers _ _ ?n = _ |- context [Calculus.fibers _ _ ?n] => rewrite E
      | E : Calculus.life _ ?f = _ |- context [Calculus.life _ ?f] => rewrite E
      | E : Calculus.fibers _ _ ?n = _, H : context [Calculus.fibers _ _ ?n] |- _ =>
          lazymatch H with E => fail | _ => rewrite E in H end
      | E : Calculus.life _ ?f = _, H : context [Calculus.life _ ?f] |- _ =>
          lazymatch H with E => fail | _ => rewrite E in H end
      | H : context [Nat.eqb ?a ?a] |- _ => rewrite Nat.eqb_refl in H
      | H : context [Nat.eqb ?a ?b] |- _ => destruct (Nat.eqb_spec a b); subst
      end).

  (** Only its own steps and reactions give a fiber an item. *)
  Lemma push_label (γ γ' : State) ℓ m : step γ ℓ = Some γ' -> accl γ' m = Datatypes.S (accl γ m) ->
    ℓ = LStep m \/ exists i, ℓ = OReact m i.
  Proof.
    intros H E; destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; crush H; unfold RewindFramesResume.accl in E;
      cbn in E; unfold fupd in E; norm; try congruence; try lia; eauto.
    all: cbn in E; first [discriminate E | lia].
  Qed.

  Lemma core_comp (γ γ' : State) ℓ m f' : fibers γ (next γ) = None -> step γ ℓ = Some γ' -> fibers γ' m = Some f' ->
    fibers γ m = None \/ exists f, fibers γ m = Some f /\ fcomp f' = fcomp f.
  Proof.
    intros Hx H Hm; destruct (fibers γ m) as [f|] eqn:E; [right; exists f; split; [reflexivity|] | left; reflexivity].
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; crush H; cbn in Hm; unfold fupd in Hm; norm; try congruence.
    all: injection Hm as <-; cbn; congruence.
  Qed.

  Lemma accl_set (γ : State) n f g m : fibers γ n = Some f -> acc_of (life g) = acc_of (life f) ->
    accl (set_fiber Σ γ n g) m = accl γ m.
  Proof.
    intros Hn E; unfold RewindFramesResume.accl; cbn; unfold fupd.
    destruct (Nat.eqb_spec m n) as [->|]; [rewrite Hn, E|]; reflexivity.
  Qed.

  Lemma away_len γ ph γ' ph' m : NStep γ ph γ' ph' -> ph' m <> PRun -> accl γ' m <> Datatypes.S (accl γ m).
  Proof.
    intros H Hm E.
    assert (Hc : forall ℓ, step γ ℓ = Some γ' -> (forall x i, ℓ <> OReact x i) -> ℓ = LStep m).
    { intros ℓ Hs Hr; destruct (push_label γ γ' ℓ m Hs E) as [->|(i & ->)]; [reflexivity | destruct (Hr m i eq_refl)]. }
    destruct H as [γ ph γ' ph' H|γ ph ℓ γ' Hr Ho H].
    2: { rewrite (Hc ℓ H Hr) in Ho; exact Ho. }
    destruct H as [γ ph n ℓ γ' Hp Hin H|γ ph ℓ γ' Hf Ho H|γ ph n f ks γ' Hn Hp Hpar Hpv H
                  |γ ph n γ' Hp H|γ ph n ks γ' Hp H|γ ph n f ks acc w P Hn Hp Hl HK Htr
                  |γ ph n f c ks P acc w t Hn Hp Hl Hd Hr Hw|γ ph n c ks γ' Hp H|γ ph n f c ks ks' acc w P Hn Hp Hc' Hl HKp Hne Hnew Htr|γ ph n c γ1 f1 Hp H H1|γ ph n ks γ' Hp H].
    - assert (Hr : forall x i, ℓ <> OReact x i) by (intros x i ->; cbn in Hin; intuition discriminate).
      pose proof (Hc ℓ H Hr) as ->; cbn in Hin.
      assert (n = m) as -> by (intuition congruence); contradiction.
    - discriminate.
    - destruct H as [H|H]; discriminate (Hc _ H ltac:(discriminate)).
    - discriminate (Hc _ H ltac:(discriminate)).
    - discriminate (Hc _ H ltac:(discriminate)).
    - rewrite (accl_set γ n f _ m Hn) in E by (rewrite Hl; reflexivity); lia.
    - rewrite (accl_set γ n f _ m Hn) in E by (rewrite Hl; reflexivity); lia.
    - destruct H as [H|H]; discriminate (Hc _ H ltac:(discriminate)).
    - rewrite (accl_set γ n f _ m Hn) in E by (rewrite Hl; reflexivity); lia.
    - rewrite (accl_set γ1 n f1 _ m H1) in E by reflexivity.
      destruct (push_label γ γ1 _ m H E) as [X|(i & X)]; discriminate X.
    - discriminate (Hc _ H ltac:(discriminate)).
  Qed.

  Theorem away_frames m γ ph fr γ' ph' fr' : ARun m γ ph fr γ' ph' fr' -> exists fs, fr m = fs ++ fr' m.
  Proof.
    induction 1 as [γ ph fr|γ ph fr γ1 ph1 γ2 ph2 fr2 H Hm _ (fs & IH)]; [exists []; reflexivity|].
    pose proof (away_len _ _ _ _ m H Hm) as L; revert IH; unfold RewindFramesResume.frs_move at 1.
    destruct (Nat.eqb_spec (accl γ1 m) (Datatypes.S (accl γ m))) as [E|_]; [destruct (L E)|].
    destruct (Nat.eqb _ _); intros IH; [|exists fs; exact IH].
    destruct (fr m) as [|f fs0]; cbn in IH; [exists fs; exact IH | exists (f :: fs); cbn; rewrite IH; reflexivity].
  Qed.

  (** Its component keeps its body. *)
  Lemma away_step_body γ ph γ' ph' m f' : RI γ ph -> NStep γ ph γ' ph' -> ph' m <> PRun ->
    fibers γ' m = Some f' -> exists f, fibers γ m = Some f /\ cbody (fcomp f') = cbody (fcomp f).
  Proof.
    intros I H Hm Hf; pose proof (ri_ph _ _ _ _ _ _ I) as PI.
    pose proof (wf_fresh K_eq_dec Σ prog γ (sinvw_wf K_eq_dec Σ prog γ (pinv_sw K_eq_dec Σ prog γ (ri_p _ _ _ _ _ _ I)))) as Hx.
    assert (HN : ph m <> PRun -> fibers γ m <> None)
      by (intros X Y; exact (X (ph_none _ _ _ _ _ PI m Y))).
    assert (Hc : forall ℓ, step γ ℓ = Some γ' -> fibers γ m <> None ->
               exists f, fibers γ m = Some f /\ cbody (fcomp f') = cbody (fcomp f)).
    { intros ℓ Hs X; destruct (core_comp γ γ' ℓ m f' Hx Hs Hf) as [Y|(f & Y & E)]; [contradiction|].
      exists f; rewrite E; auto. }
    assert (Hset : forall n f g, fibers γ n = Some f -> γ' = set_fiber Σ γ n g -> cbody (fcomp g) = cbody (fcomp f) ->
               exists f, fibers γ m = Some f /\ cbody (fcomp f') = cbody (fcomp f)).
    { intros n f g Hn E Eb; rewrite E in Hf; cbn in Hf; unfold fupd in Hf.
      destruct (Nat.eqb_spec m n) as [->|]; [injection Hf as <-; exists f; auto | exists f'; auto]. }
    destruct H as [γ ph γ' ph' H|γ ph ℓ γ' Hr Ho H]; [|exact (Hc ℓ H (HN Hm))].
    destruct H as [γ ph n ℓ γ' Hp Hin H|γ ph ℓ γ' Hf' Ho H|γ ph n f ks γ' Hn Hp Hpar Hpv H
                  |γ ph n γ' Hp H|γ ph n ks γ' Hp H|γ ph n f ks acc w P Hn Hp Hl HK Htr
                  |γ ph n f c ks P acc w t Hn Hp Hl Hd Hr Hw|γ ph n c ks γ' Hp H|γ ph n f c ks ks' acc w P Hn Hp Hc' Hl HKp Hne Hnew Htr|γ ph n c γ1 f1 Hp H H1|γ ph n ks γ' Hp H];
      unfold phset in Hm.
    - exact (Hc _ H (HN Hm)).
    - discriminate.
    - assert (X : fibers γ m <> None) by (destruct (Nat.eqb_spec m n) as [->|]; [congruence | exact (HN Hm)]).
      destruct H as [H|H]; exact (Hc _ H X).
    - exact (Hc _ H (HN Hm)).
    - destruct (Nat.eqb m n); [contradiction | exact (Hc _ H (HN Hm))].
    - exact (Hset n f _ Hn eq_refl (Hbody _ _)).
    - destruct (Nat.eqb_spec m n) as [->|Hne]; [contradiction|].
      cbn in Hf; unfold fupd in Hf; apply Nat.eqb_neq in Hne; rewrite Hne in Hf; exists f'; auto.
    - assert (X : fibers γ m <> None)
        by (destruct (Nat.eqb_spec m n) as [->|]; [apply HN; congruence | exact (HN Hm)]).
      destruct H as [H|H]; exact (Hc _ H X).
    - refine (Hset n f _ Hn eq_refl _); cbn; rewrite Hc', !Hbody; reflexivity.
    - destruct (Nat.eqb_spec m n) as [->|Hne]; [contradiction|].
      cbn in Hf; unfold fupd in Hf; apply Nat.eqb_neq in Hne; rewrite Hne in Hf.
      destruct (core_comp γ γ1 _ m f' Hx H Hf) as [Y|(f & Y & E)]; [destruct (HN Hm Y) | exists f; rewrite E; auto].
    - exact (Hc _ H (HN Hm)).
  Qed.

  Lemma away_run m γ ph fr γ' ph' fr' : ARun m γ ph fr γ' ph' fr' -> RI γ ph -> FT γ fr ->
    RI γ' ph' /\ FT γ' fr' /\
    (forall f', fibers γ' m = Some f' -> exists f, fibers γ m = Some f /\ cbody (fcomp f') = cbody (fcomp f)).
  Proof.
    induction 1 as [γ ph fr|γ ph fr γ1 ph1 γ2 ph2 fr2 H Hm _ IH]; intros I F; [eauto 6|].
    pose proof (ri_nstep K_eq_dec Σ prog drop Hdeps Hprovs Hbody rank Hrank Total Hwb HUI HTI HRI HCom _ _ _ _ I H) as I1.
    pose proof (ff_nstep K_eq_dec Σ prog Hwb drop Hdeps Hbody rank Hrank Total HUI HTI HRI HCom _ _ _ _ _ I H F) as F1.
    destruct (IH I1 F1) as (I2 & F2 & B); split; [exact I2 | split; [exact F2|]].
    intros f' Hf'; destruct (B f' Hf') as (f1 & Hf1 & E1).
    destruct (away_step_body _ _ _ _ m f1 I H Hm Hf1) as (f & Hf & E); exists f; split; congruence.
  Qed.

  (** ** Where the load stood *)
  Definition stands (l : @Life K Σ C) (e : Prog) : Prop :=
    match l with Loading _ P _ _ => e = P | Active _ _ _ => e = PDone | _ => False end.

  Lemma stands_path γ ph fr m f e : RI γ ph -> FT γ fr -> fibers γ m = Some f -> stands (life f) e ->
    Path (cbody (fcomp f)) (fr m) e.
  Proof.
    intros I F Hm He; specialize (F m); rewrite Hm in F; destruct F as (evs & A & Co).
    destruct (atr_focus _ _ _ _ _ _ _ A) as (Q & HQ & TQ).
    assert (X : exists ev, Tr (fcomp f) (rho γ (view_of (life f))) ev e /\
                           Corr γ (fcomp f) (view_of (life f)) (acc_of (life f)) ev).
    { pose proof (p_e _ _ _ _ (ri_p _ _ _ _ _ _ I) m f Hm) as L.
      destruct (life f); cbn in He, L |- *; try contradiction; subst e; exact L. }
    destruct X as (ev & T & C0).
    assert (L : length ev = length evs)
      by (rewrite <- (corr_len _ _ _ _ _ _ _ _ C0), <- (corr_len _ _ _ _ _ _ _ _ Co); reflexivity).
    destruct (tr_det K_eq_dec Σ prog Hwb _ _ _ _ _ _ _ (fun _ _ => eq_refl) T TQ L) as [_ ->].
    exact (atr_path K_eq_dec Σ prog Hwb _ _ _ _ _ A HQ).
  Qed.

  Lemma saved_left m γ0 ph0 fr0 f0 e γ ph fr f :
    RI γ0 ph0 -> FT γ0 fr0 -> fibers γ0 m = Some f0 -> stands (life f0) e ->
    ARun m γ0 ph0 fr0 γ ph fr -> fibers γ m = Some f ->
    RI γ ph /\ FT γ fr /\
    focus (cbody (fcomp f)) (fr m) = Some (saved_at (fr0 m) e (length (acc_of (life f)))).
  Proof.
    intros I0 F0 H0 He R Hm; destruct (away_run _ _ _ _ _ _ _ R I0 F0) as (I & F & B).
    split; [exact I | split; [exact F|]].
    destruct (B f Hm) as (f0' & H0' & Eb); rewrite H0 in H0'; injection H0' as <-.
    pose proof (stands_path _ _ _ _ _ _ I0 F0 H0 He) as HP.
    destruct (away_frames _ _ _ _ _ _ _ R) as (fs & Ef); rewrite Ef in HP |- *.
    pose proof (F m) as Fm; rewrite Hm in Fm; rewrite <- (ff_len _ _ _ _ _ _ Fm), Eb.
    exact (saved_focus _ _ _ _ HP).
  Qed.

  (** ** The saved point is the computed one *)
  Theorem saved_done m γ0 ph0 fr0 f0 e γ ph fr f ks acc w :
    RI γ0 ph0 -> FT γ0 fr0 -> fibers γ0 m = Some f0 -> stands (life f0) e ->
    ARun m γ0 ph0 fr0 γ ph fr ->
    fibers γ m = Some f -> ph m = PRew ks -> life f = Unloading Σ acc w None -> Kept ks acc ->
    resume γ (drop (fcomp f) ks) (wdrop ks w) acc = Some (saved_at (fr0 m) e (length acc)).
  Proof.
    intros I0 F0 H0 He R Hm Hp Hl HK.
    destruct (saved_left _ _ _ _ _ _ _ _ _ _ I0 F0 H0 He R Hm) as (I & F & E); rewrite Hl in E; cbn in E.
    destruct (frame_done K_eq_dec Σ prog Hwb drop Hdeps Hbody γ ph fr m f ks acc w I F Hm Hp Hl HK) as (P & E' & Hr & _).
    rewrite E in E'; injection E' as <-; exact Hr.
  Qed.

  Theorem saved_deeper m γ0 ph0 fr0 f0 e γ ph fr f c ks ks' acc w z :
    RI γ0 ph0 -> FT γ0 fr0 -> fibers γ0 m = Some f0 -> stands (life f0) e ->
    ARun m γ0 ph0 fr0 γ ph fr ->
    fibers γ m = Some f -> ph m = PGive c -> fcomp f = drop c ks -> life f = Unloading Σ acc w z -> Kept ks' acc ->
    resume γ (drop c (ks ++ ks')) (wdrop ks' w) acc = Some (saved_at (fr0 m) e (length acc)).
  Proof.
    intros I0 F0 H0 He R Hm Hp Hc Hl HK.
    destruct (saved_left _ _ _ _ _ _ _ _ _ _ I0 F0 H0 He R Hm) as (I & F & E); rewrite Hl in E; cbn in E.
    destruct (frame_deeper K_eq_dec Σ prog Hwb drop Hdeps Hbody γ ph fr m f c ks ks' acc w z I F Hm Hp Hc Hl HK) as (P & E' & Hr & _).
    rewrite Hc, Hbody in E; rewrite E in E'; injection E' as <-; exact Hr.
  Qed.

  (** From [init]: the fiber stands at [e], leaves [PRun], and is rewound. *)
  Local Notation run0 := (FRun (@init K Σ C) (fun _ => PRun) (frs0 Σ)).
  Local Notation inv0 := (frun_init K_eq_dec Σ prog Hwb drop Hdeps Hprovs Hbody rank Hrank Total HUI HTI HRI HCom _ _ _).

  Corollary run_saved_done m γ0 ph0 fr0 f0 e γ ph fr f ks acc w :
    run0 γ0 ph0 fr0 -> fibers γ0 m = Some f0 -> stands (life f0) e -> ARun m γ0 ph0 fr0 γ ph fr ->
    fibers γ m = Some f -> ph m = PRew ks -> life f = Unloading Σ acc w None -> Kept ks acc ->
    resume γ (drop (fcomp f) ks) (wdrop ks w) acc = Some (saved_at (fr0 m) e (length acc)).
  Proof. intros R0; destruct (inv0 R0) as [I0 F0]; exact (saved_done m γ0 ph0 fr0 f0 e γ ph fr f ks acc w I0 F0). Qed.

  Corollary run_saved_deeper m γ0 ph0 fr0 f0 e γ ph fr f c ks ks' acc w z :
    run0 γ0 ph0 fr0 -> fibers γ0 m = Some f0 -> stands (life f0) e -> ARun m γ0 ph0 fr0 γ ph fr ->
    fibers γ m = Some f -> ph m = PGive c -> fcomp f = drop c ks -> life f = Unloading Σ acc w z -> Kept ks' acc ->
    resume γ (drop c (ks ++ ks')) (wdrop ks' w) acc = Some (saved_at (fr0 m) e (length acc)).
  Proof. intros R0; destruct (inv0 R0) as [I0 F0]; exact (saved_deeper m γ0 ph0 fr0 f0 e γ ph fr f c ks ks' acc w z I0 F0). Qed.

  (** ** Read off the forest: the first [n] nodes are kept *)
  Context {E : Type} (it : EF.Tree (E := E) -> Undo).
  Local Notation accF := (EF.acc_of it).

  Lemma length_kept (F : list (EF.Tree (E := E))) n : n <= length F -> length (accF (firstn n F)) = n.
  Proof. intros H; rewrite (length_accF Σ it), length_firstn; lia. Qed.

  Theorem forest_saved_done m γ0 ph0 fr0 f0 e γ ph fr f ks w (F : list (EF.Tree (E := E))) n :
    RI γ0 ph0 -> FT γ0 fr0 -> fibers γ0 m = Some f0 -> stands (life f0) e -> ARun m γ0 ph0 fr0 γ ph fr ->
    fibers γ m = Some f -> ph m = PRew ks -> n <= length F ->
    life f = Unloading Σ (accF (firstn n F)) w None -> Kept ks (accF (firstn n F)) ->
    resume γ (drop (fcomp f) ks) (wdrop ks w) (accF (firstn n F)) = Some (saved_at (fr0 m) e n).
  Proof.
    intros I0 F0 H0 He R Hm Hp Hn Hl HK; rewrite <- (length_kept F n Hn) at 2.
    exact (saved_done _ _ _ _ _ _ _ _ _ _ _ _ _ I0 F0 H0 He R Hm Hp Hl HK).
  Qed.

  Theorem forest_saved_deeper m γ0 ph0 fr0 f0 e γ ph fr f c ks ks' w z (F : list (EF.Tree (E := E))) n :
    RI γ0 ph0 -> FT γ0 fr0 -> fibers γ0 m = Some f0 -> stands (life f0) e -> ARun m γ0 ph0 fr0 γ ph fr ->
    fibers γ m = Some f -> ph m = PGive c -> fcomp f = drop c ks -> n <= length F ->
    life f = Unloading Σ (accF (firstn n F)) w z -> Kept ks' (accF (firstn n F)) ->
    resume γ (drop c (ks ++ ks')) (wdrop ks' w) (accF (firstn n F)) = Some (saved_at (fr0 m) e n).
  Proof.
    intros I0 F0 H0 He R Hm Hp Hc Hn Hl HK; rewrite <- (length_kept F n Hn) at 2.
    exact (saved_deeper _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I0 F0 H0 He R Hm Hp Hc Hl HK).
  Qed.
  End Steps.
End Saved.
