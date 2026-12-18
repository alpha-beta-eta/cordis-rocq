(** * Open-world checking (M3)

    The summary theorem's obligations quantify over the whole component
    table. A deployment knows only the components it installs. This file
    states the obligations of a list [L] of components ([CheckedIn]) and
    shows two things.

    - Relativization ([open_confluence], [open_static]): if [L] passes
      and is closed under spawning and reactions, executions whose inputs
      insert only components of [L] have the summary theorem's confluence
      and static assembly, whatever the rest of the table is. The proof
      replaces every component outside [L] by an empty one and uses
      [CatalogExtension] to see that the executions are the same.

    - Linking ([link_checked]), in the shape of Cardelli's lemma 5-11
      (POPL 1997, "Program fragments, linking, and modularization"): if [S]
      passes, [P] passes, and the two are compatible ([Compat]), then
      [S ++ P] passes. Compatibility asks only what involves [P]: no new
      component of [P] lies below a component of [S] (an [S] component
      neither depends on a key one of them provides nor is created by
      one), and the pairs of operations one component of [S] and one of
      [P] may perform at one key are covered. The per-component parts
      ([ProvOK], [Bounded]) need nothing; the rank of [S ++ P] is [S]'s
      rank, with [P]'s new components placed above it.

    Cardelli's lemma also asks the exports to be disjoint. Here that is
    not part of the check: a root insertion that conflicts is refused by
    [O-Insert], so it never appears in a [DRun]; a spawn that conflicts
    fails ([EConflict]), which the confluence theorem already excludes.

    Incremental assembly equals assembly from scratch ([incremental]): an
    execution may settle [S] before inserting [P], or insert everything
    first; both are executions of the same inputs, so they agree with each
    other and with static assembly. The frame part (outside [P]'s cone the
    assembly of [S ++ P] is that of [S]) is [Locality.settled_frame]. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence SpawnConf Dynamic Compose Summary ProvCheck CatalogExtension.
Import ListNotations.

Section OpenWorld.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Context (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).

  Definition Disj (c c' : C) : Prop := forall k', In k' (cprovs c) -> ~ In k' (cprovs c').

  (** ** The obligations of a list of components *)
  Record CheckedIn (L : list C) (Kb : nat) (rank : C -> nat) (Rb : nat)
      (G : Op Σ -> Op Σ -> Prop) : Prop := {
    ck_prov : forall c, In c L -> ProvOK Σ (cdeps c) (cprovs c) [] (cbody c);
    ck_bnd : forall c, In c L -> Bounded Σ Kb (cbody c);
    ck_rank : forall c c', In c L -> In c' L -> Above Σ prog c c' -> rank c < rank c';
    ck_rb : forall c, In c L -> rank c <= Rb;
    ck_cov : forall k a b c c', In c L -> In c' L ->
      OpAt Σ k a (cbody c) -> OpAt Σ k b (cbody c') -> Disj c c' -> G a b
  }.

  Definition SpawnClosed (L : list C) : Prop :=
    forall c d, In c L -> Spawns Σ prog c d -> In d L.

  (** ** Linking *)
  Record Compat (S P : list C) (G : Op Σ -> Op Σ -> Prop) : Prop := {
    cp_below : forall c c', In c P -> ~ In c S -> In c' S -> ~ Above Σ prog c c';
    cp_cov : forall k a b c c', (In c S /\ In c' P) \/ (In c P /\ In c' S) ->
      OpAt Σ k a (cbody c) -> OpAt Σ k b (cbody c') -> Disj c c' -> G a b
  }.

  Definition link_rank (S : list C) (rS : C -> nat) (RS : nat) (rP : C -> nat) (c : C) : nat :=
    if in_dec C_eq_dec c S then rS c else RS + 1 + rP c.

  Theorem link_checked S P Kb rS RS rP RP G :
    CheckedIn S Kb rS RS G -> CheckedIn P Kb rP RP G -> Compat S P G ->
    CheckedIn (S ++ P) Kb (link_rank S rS RS rP) (RS + 1 + RP) G.
  Proof.
    intros HS HP HC; split.
    - intros c Hc; apply in_app_or in Hc as [Hc|Hc]; [exact (ck_prov _ _ _ _ _ HS c Hc) | exact (ck_prov _ _ _ _ _ HP c Hc)].
    - intros c Hc; apply in_app_or in Hc as [Hc|Hc]; [exact (ck_bnd _ _ _ _ _ HS c Hc) | exact (ck_bnd _ _ _ _ _ HP c Hc)].
    - intros c c' Hc Hc' HA; unfold link_rank.
      destruct (in_dec C_eq_dec c S) as [Hs|Hs], (in_dec C_eq_dec c' S) as [Hs'|Hs'].
      + exact (ck_rank _ _ _ _ _ HS c c' Hs Hs' HA).
      + pose proof (ck_rb _ _ _ _ _ HS c Hs); lia.
      + apply in_app_or in Hc as [Hc|Hc]; [contradiction|].
        exfalso; exact (cp_below _ _ _ HC c c' Hc Hs Hs' HA).
      + apply in_app_or in Hc as [Hc|Hc]; [contradiction|].
        apply in_app_or in Hc' as [Hc'|Hc']; [contradiction|].
        pose proof (ck_rank _ _ _ _ _ HP c c' Hc Hc' HA); lia.
    - intros c Hc; unfold link_rank.
      destruct (in_dec C_eq_dec c S) as [Hs|Hs]; [pose proof (ck_rb _ _ _ _ _ HS c Hs); lia|].
      apply in_app_or in Hc as [Hc|Hc]; [contradiction|].
      pose proof (ck_rb _ _ _ _ _ HP c Hc); lia.
    - intros k a b c c' Hc Hc' Ha Hb D.
      apply in_app_or in Hc as [Hc|Hc], Hc' as [Hc'|Hc'].
      + exact (ck_cov _ _ _ _ _ HS k a b c c' Hc Hc' Ha Hb D).
      + exact (cp_cov _ _ _ HC k a b c c' (or_introl (conj Hc Hc')) Ha Hb D).
      + exact (cp_cov _ _ _ HC k a b c c' (or_intror (conj Hc Hc')) Ha Hb D).
      + exact (ck_cov _ _ _ _ _ HP k a b c c' Hc Hc' Ha Hb D).
  Qed.

  Lemma link_closed S P : SpawnClosed S -> SpawnClosed P -> SpawnClosed (S ++ P).
  Proof.
    intros HS HP c d Hc Hd; apply in_or_app.
    apply in_app_or in Hc as [Hc|Hc]; [left; exact (HS c d Hc Hd) | right; exact (HP c d Hc Hd)].
  Qed.

  (** ** The table cut down to [L] *)
  Definition empty : @Component K Σ C := mkComponent [] [] PDone [].

  Definition progL (L : list C) (c : C) : @Component K Σ C :=
    if in_dec C_eq_dec c L then prog c else empty.

  Lemma progL_in L c : In c L -> progL L c = prog c.
  Proof. intros H; unfold progL; destruct (in_dec C_eq_dec c L); [reflexivity | contradiction]. Qed.

  Lemma progL_out L c : ~ In c L -> progL L c = empty.
  Proof. intros H; unfold progL; destruct (in_dec C_eq_dec c L); [contradiction | reflexivity]. Qed.

  Lemma no_spawn_done c : ~ SpawnIn Σ c (@PDone K Σ C).
  Proof. intros H; inversion H. Qed.

  Lemma no_op_done k a : ~ OpAt Σ k a (body Σ empty).
  Proof. intros H; inversion H. Qed.

  Section Cut.
    Variable L : list C.
    Variables (Kb : nat) (rank : C -> nat) (Rb : nat) (G : Op Σ -> Op Σ -> Prop).
    Hypothesis HL : CheckedIn L Kb rank Rb G.
    Hypothesis Hcl : SpawnClosed L.

    Local Notation pL := (progL L).

    Definition rankL (c : C) : nat := if in_dec C_eq_dec c L then rank c else 0.

    Lemma spawns_L c c' : Spawns Σ pL c c' -> In c L /\ In c' L /\ Spawns Σ prog c c'.
    Proof.
      intros Hs.
      destruct (in_dec C_eq_dec c L) as [Hc|Hc].
      2: { unfold Spawns in Hs; rewrite (progL_out L c Hc) in Hs; destruct Hs as [Hs|Hs]; [inversion Hs | destruct Hs]. }
      unfold Spawns in Hs; rewrite (progL_in L c Hc) in Hs.
      split; [exact Hc|]; split; [exact (Hcl c c' Hc Hs) | exact Hs].
    Qed.

    Lemma above_L c c' : Above Σ pL c c' -> In c L /\ In c' L /\ Above Σ prog c c'.
    Proof.
      intros [(k & Hp & Hd)|Hs].
      - destruct (in_dec C_eq_dec c L) as [Hc|Hc].
        2: { rewrite (progL_out L c Hc) in Hp; destruct Hp. }
        destruct (in_dec C_eq_dec c' L) as [Hc'|Hc'].
        2: { rewrite (progL_out L c' Hc') in Hd; destruct Hd. }
        rewrite (progL_in L c Hc) in Hp; rewrite (progL_in L c' Hc') in Hd.
        split; [exact Hc|]; split; [exact Hc'|]; left; exists k; split; assumption.
      - destruct (spawns_L c c' Hs) as (Hc & Hc' & Hs'); split; [exact Hc|]; split; [exact Hc'|].
        right; exact Hs'.
    Qed.

    Lemma obligations_L : Obligations Σ pL Kb rankL Rb.
    Proof.
      split; [|split].
      - intros c; destruct (in_dec C_eq_dec c L) as [Hc|Hc].
        + rewrite (progL_in L c Hc); exact (ck_bnd _ _ _ _ _ HL c Hc).
        + rewrite (progL_out L c Hc); apply bd_done.
      - intros c c' HA; destruct (above_L c c' HA) as (Hc & Hc' & HA').
        unfold rankL; destruct (in_dec C_eq_dec c L); [|contradiction].
        destruct (in_dec C_eq_dec c' L); [|contradiction].
        exact (ck_rank _ _ _ _ _ HL c c' Hc Hc' HA').
      - intros c; unfold rankL; destruct (in_dec C_eq_dec c L) as [Hc|Hc]; [exact (ck_rb _ _ _ _ _ HL c Hc)|lia].
    Qed.

    Lemma total_L : TotalProv Σ pL.
    Proof.
      intros c k Hk; destruct (in_dec C_eq_dec c L) as [Hc|Hc].
      - rewrite (progL_in L c Hc) in Hk |- *.
        exact (provok_adp K_eq_dec Σ _ _ _ _ (ck_prov _ _ _ _ _ HL c Hc) k Hk (fun E => E)).
      - rewrite (progL_out L c Hc) in Hk; destruct Hk.
    Qed.

    Lemma covers_L : Covers Σ pL G.
    Proof.
      intros k a b (c & c' & Ha & Hb & D).
      destruct (in_dec C_eq_dec c L) as [Hc|Hc].
      2: { rewrite (progL_out L c Hc) in Ha; exfalso; exact (no_op_done k a Ha). }
      destruct (in_dec C_eq_dec c' L) as [Hc'|Hc'].
      2: { rewrite (progL_out L c' Hc') in Hb; exfalso; exact (no_op_done k b Hb). }
      rewrite (progL_in L c Hc) in Ha, D; rewrite (progL_in L c' Hc') in Hb, D.
      exact (ck_cov _ _ _ _ _ HL k a b c c' Hc Hc' Ha Hb D).
    Qed.

    (** The same executions under both tables. *)
    Local Notation old := (fun c => In c L).

    Lemma same_row : forall c, old c -> prog c = pL c.
    Proof. intros c Hc; symmetry; exact (progL_in L c Hc). Qed.

    Lemma lifecycle_catalog (ℓ : @Label C) : is_lifecycle ℓ -> catalog_label old ℓ.
    Proof.
      intros (m & Hm); cbn in Hm.
      repeat (destruct Hm as [<-|Hm]; [exact I|]); destruct Hm.
    Qed.

    Lemma olabel_catalog rs x (ℓ : @Label C) :
      olabel rs x = Some ℓ -> (forall c, x = IIns c -> In c L) -> catalog_label old ℓ.
    Proof.
      destruct x as [c|i|i|i]; cbn; intros E H.
      - injection E as <-; exact (H c eq_refl).
      - destruct (nth_error rs i); cbn in E; [injection E as <-; exact I | discriminate].
      - destruct (nth_error rs i); cbn in E; [injection E as <-; exact I | discriminate].
      - destruct (nth_error rs i); cbn in E; [injection E as <-; exact I | discriminate].
    Qed.

    Lemma drun_L (γ : State) rs ins γ' rs' :
      DRun K_eq_dec Σ prog γ rs ins γ' rs' -> catalog_state Σ old γ ->
      (forall c, In c (icomps ins) -> In c L) ->
      DRun K_eq_dec Σ pL γ rs ins γ' rs' /\ catalog_state Σ old γ'.
    Proof.
      induction 1 as [γ rs|γ rs ins ℓ γ1 γ2 rs2 Hl Hs _ IH|γ rs x ins ℓ γ1 γ2 rs2 Ho Hs _ IH];
        intros Hc Hi.
      - split; [apply dr_nil | exact Hc].
      - pose proof (lifecycle_catalog ℓ Hl) as Hcl'.
        destruct (IH (catalog_step_preserved K_eq_dec Σ prog old Hcl γ γ1 ℓ Hc Hcl' Hs) Hi) as [D Hc2].
        split; [|exact Hc2].
        apply (dr_life K_eq_dec Σ pL γ rs ins ℓ γ1 γ2 rs2 Hl); [|exact D].
        rewrite <- (catalog_step K_eq_dec Σ prog pL old same_row Hcl γ ℓ Hc Hcl'); exact Hs.
      - assert (Hcl' : catalog_label old ℓ).
        { apply (olabel_catalog rs x ℓ Ho); intros c ->; apply Hi; left; reflexivity. }
        assert (Hi' : forall c, In c (icomps ins) -> In c L).
        { intros c Hc'; apply Hi; destruct x; cbn; [right|..]; exact Hc'. }
        destruct (IH (catalog_step_preserved K_eq_dec Σ prog old Hcl γ γ1 ℓ Hc Hcl' Hs) Hi') as [D Hc2].
        split; [|exact Hc2].
        apply (dr_orch K_eq_dec Σ pL γ rs x ins ℓ γ1 γ2 rs2 Ho); [|exact D].
        rewrite <- (catalog_step K_eq_dec Σ prog pL old same_row Hcl γ ℓ Hc Hcl'); exact Hs.
    Qed.

    Lemma quiet_L (γ : State) :
      catalog_state Σ old γ -> quiet K_eq_dec Σ prog γ -> quiet K_eq_dec Σ pL γ.
    Proof. intros Hc; apply (catalog_quiet K_eq_dec Σ prog pL old same_row Hcl γ Hc). Qed.

    (** ** Confluence and static assembly over [L] *)
    Theorem open_confluence ins (γ1 γ2 : State) rs1 rs2 :
      ConfHyps Σ G -> (forall c, In c (icomps ins) -> In c L) ->
      DRun K_eq_dec Σ prog (@init K Σ C) [] ins γ1 rs1 ->
      DRun K_eq_dec Σ prog (@init K Σ C) [] ins γ2 rs2 ->
      quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
      AgreeL Σ (slab rs1 ins) (slab rs2 ins) γ1 γ2.
    Proof.
      intros H Hi D1 D2 Q1 Q2 N1 N2.
      destruct (drun_L _ _ _ _ _ D1 (catalog_state_init Σ old) Hi) as [D1' C1].
      destruct (drun_L _ _ _ _ _ D2 (catalog_state_init Σ old) Hi) as [D2' C2].
      exact (summary_confluence K_eq_dec Σ pL G Kb rankL Rb ins γ1 γ2 rs1 rs2 H covers_L obligations_L
               total_L D1' D2' (quiet_L γ1 C1 Q1) (quiet_L γ2 C2 Q2) N1 N2).
    Qed.

    Lemma keepi_In {A} f (l : list A) j x : In x (keepi f l j) -> In x l.
    Proof.
      revert j; induction l as [|y l IH]; cbn; intros j H; [exact H|].
      destruct (f j); [destruct H as [<-|H]; [left; reflexivity | right; exact (IH _ H)] | right; exact (IH _ H)].
    Qed.

    Lemma icomps_map (l : list C) : icomps (map IIns l) = l.
    Proof. induction l as [|c l IH]; cbn; [reflexivity | f_equal; exact IH]. Qed.

    Theorem open_static ins (γ γs : State) rs rss :
      ConfHyps Σ G -> (forall c, In c (icomps ins) -> In c L) ->
      DRun K_eq_dec Σ prog (@init K Σ C) [] ins γ rs ->
      DRun K_eq_dec Σ prog (@init K Σ C) [] (map IIns (scomps ins)) γs rss ->
      quiet K_eq_dec Σ prog γ -> quiet K_eq_dec Σ prog γs -> NoFailed Σ γ -> NoFailed Σ γs ->
      AgreeL Σ (slab rs ins) (slab rss (map IIns (scomps ins))) γ γs.
    Proof.
      intros H Hi D1 D2 Q1 Q2 N1 N2.
      assert (Hi2 : forall c, In c (icomps (map IIns (scomps ins))) -> In c L).
      { intros c Hc; rewrite icomps_map in Hc; apply Hi; exact (keepi_In _ _ _ _ Hc). }
      destruct (drun_L _ _ _ _ _ D1 (catalog_state_init Σ old) Hi) as [D1' C1].
      destruct (drun_L _ _ _ _ _ D2 (catalog_state_init Σ old) Hi2) as [D2' C2].
      exact (summary_static K_eq_dec Σ pL G Kb rankL Rb ins γ γs rs rss H covers_L obligations_L
               total_L D1' D2' (quiet_L γ C1 Q1) (quiet_L γs C2 Q2) N1 N2).
    Qed.
  End Cut.

  (** ** M3: linking two checked lists *)
  Corollary link_confluence S P Kb rS RS rP RP G ins (γ1 γ2 : State) rs1 rs2 :
    ConfHyps Σ G ->
    CheckedIn S Kb rS RS G -> CheckedIn P Kb rP RP G -> Compat S P G ->
    SpawnClosed S -> SpawnClosed P ->
    (forall c, In c (icomps ins) -> In c (S ++ P)) ->
    DRun K_eq_dec Σ prog (@init K Σ C) [] ins γ1 rs1 ->
    DRun K_eq_dec Σ prog (@init K Σ C) [] ins γ2 rs2 ->
    quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    AgreeL Σ (slab rs1 ins) (slab rs2 ins) γ1 γ2.
  Proof.
    intros H HS HP HC CS CP.
    exact (open_confluence (S ++ P) Kb (link_rank S rS RS rP) (RS + 1 + RP) G
             (link_checked S P Kb rS RS rP RP G HS HP HC) (link_closed S P CS CP) ins γ1 γ2 rs1 rs2 H).
  Qed.

  (** Incremental assembly: insert [S], let it settle (or not), then
      insert [P]. Any such execution agrees with inserting [S ++ P] and
      settling once, and with static assembly. Both are executions of the
      inputs [map IIns (S ++ P)]: what differs is only where the lifecycle
      steps fall between the insertions. *)
  Corollary incremental S P Kb rS RS rP RP G (γ1 γ2 : State) rs1 rs2 :
    ConfHyps Σ G ->
    CheckedIn S Kb rS RS G -> CheckedIn P Kb rP RP G -> Compat S P G ->
    SpawnClosed S -> SpawnClosed P ->
    DRun K_eq_dec Σ prog (@init K Σ C) [] (map IIns S ++ map IIns P) γ1 rs1 ->
    DRun K_eq_dec Σ prog (@init K Σ C) [] (map IIns (S ++ P)) γ2 rs2 ->
    quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    AgreeL Σ (slab rs1 (map IIns (S ++ P))) (slab rs2 (map IIns (S ++ P))) γ1 γ2.
  Proof.
    intros H HS HP HC CS CP D1 D2.
    rewrite <- map_app in D1.
    apply (link_confluence S P Kb rS RS rP RP G _ γ1 γ2 rs1 rs2 H HS HP HC CS CP); [|exact D1 | exact D2].
    intros c Hc; rewrite icomps_map in Hc; exact Hc.
  Qed.
End OpenWorld.
