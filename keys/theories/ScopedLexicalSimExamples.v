(** * Progress and confluence for two branches with the same private names (review K3)

    [ScopedLexicalExamples.unqualified_rank_is_impossible] shows that the
    table [LexicalExamples.source_table] has no rank for [KAbove]: the two
    children each privately provide the name the other reads from its own
    ancestor. Here every hypothesis of [lexical_quiet_settled] and
    [lexical_dynamic_agree] ([ScopedLexicalSim.v]) is proved for that
    table, so keys progress, termination and confluence hold for it.

    The clones: [Root c] for every component inserted at the top, and the
    two children [Left] (component 2 under 0) and [Right] (component 3
    under 1). Every clone has a valid context with [roots] the whole
    table (a top-level 2 reads no ancestor; its Local dependency stays
    vacant). The rank is [branch_rank]: [LexicalAbove] holds only along
    spawns, because no component exports a name. The table has no
    operation, so no two operations meet and [HRI], [HCom] hold
    vacuously. *)

From Stdlib Require Import List PeanoNat Lia.
From Cordis Require Import Prelude Service ServiceSeq Calculus Progress Termination Confluence Recovery
  Dynamic SpawnConf Services.Registry.
From CordisKeys Require Import Scoped ScopedTerm ScopedLexicalRank ScopedProgress ScopedSpawn ScopedDynamic
  ScopedConf ScopedLexicalSim ScopedLexicalPaths ScopedLexicalExamples.
Import ListNotations.

Module TwoBranches.
  Import LexicalExamples.

  Inductive Clone := Root (c : nat) | Left | Right.

  Definition clone_eq_dec (a b : Clone) : {a = b} + {a <> b}.
  Proof. decide equality; apply Nat.eq_dec. Defined.

  Definition source a := match a with Root c => c | Left => 2 | Right => 3 end.
  Definition clone_ancestry a := match a with Root _ => [] | Left => [0] | Right => [1] end.
  Definition child a b :=
    match source a, b with 0, 2 => Left | 1, 3 => Right | _, _ => Root b end.
  Definition slot := source.
  Definition every (_ : nat) := True.

  Lemma creates_cases a b : KSpawns Σ source_table a b -> (a = 0 /\ b = 2) \/ (a = 1 /\ b = 3).
  Proof.
    intros [Spawn|Reaction].
    - destruct a as [|[|[|[|a]]]]; cbn [source_table component xbody put] in Spawn;
        repeat match goal with Here : SpawnIn _ _ _ |- _ => inversion Here; subst; clear Here end; auto.
    - destruct a as [|[|[|[|a]]]]; inversion Reaction.
  Qed.

  Lemma child_source a b : KSpawns Σ source_table (source a) b -> source (child a b) = b.
  Proof. intros H; apply creates_cases in H as [[E ->]|[E ->]]; unfold child; rewrite E; reflexivity. Qed.

  Lemma child_ancestry a b : KSpawns Σ source_table (source a) b ->
    clone_ancestry (child a b) = source a :: clone_ancestry a.
  Proof.
    intros H; apply creates_cases in H as [[E ->]|[E ->]]; unfold child; rewrite E;
      destruct a as [c| |]; cbn in E |- *; subst; reflexivity || discriminate.
  Qed.

  Lemma root_slot c : slot (Root c) = xinst Σ (source_table c).
  Proof. destruct c as [|[|[|[|c]]]]; reflexivity. Qed.

  Lemma rank_increases a b :
    LexicalAbove Nat.eq_dec Σ source_table every a b -> branch_rank a < branch_rank b.
  Proof.
    intros [Spawn|(name & Export & _)].
    - apply creates_cases in Spawn as [[-> ->]|[-> ->]]; vm_compute; lia.
    - destruct a as [|[|[|[|a]]]]; inversion Export.
  Qed.

  Lemma rank_bounded c : branch_rank c <= 1.
  Proof. unfold branch_rank; destruct (c <? 2); lia. Qed.

  Lemma contexts a : ContextOf Σ source_table every (source a) (clone_ancestry a).
  Proof.
    destruct a as [c| |]; cbn [source clone_ancestry].
    - apply RootContext; exact I.
    - apply ChildContext; [apply RootContext; exact I|]. left; apply spi_prov, spi_here.
    - apply ChildContext; [apply RootContext; exact I|]. left; apply spi_prov, spi_here.
  Qed.

  Lemma no_globals c y : ~ In y (globals Σ source_table c).
  Proof. destruct c as [|[|[|[|c]]]]; cbn; tauto. Qed.

  Lemma sub c c' : KSpawns Σ source_table c c' ->
    forall y, In y (globals Σ source_table c') -> In y (globals Σ source_table c).
  Proof. intros _ y H; destruct (no_globals c' y H). Qed.

  Lemma bounded_bodies c : Termination.Bounded Σ 2 (xbody Σ (source_table c)).
  Proof. destruct c as [|[|[|[|c]]]]; cbn; repeat constructor. Qed.

  Lemma total c y : In y (xprovs Σ source_table c) -> AllDoneProv Σ y (xbody Σ (source_table c)).
  Proof. destruct c as [|[|[|[|c]]]]; cbn; intros H; intuition (subst; constructor). Qed.

  Lemma well_behaved : forall a t, WellBehaved (Σ := Σ) a t.
  Proof. exact (registry_well_behaved nat nat Nat.eq_dec). Qed.

  Lemma undo_independent : forall (a : Op Σ) (t : nat) s1 s2 s1' s2' (g1 g2 : St Σ -> St Σ) (o1 o2 : Out Σ),
    run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq g1 g2.
  Proof.
    intros [x v|x] t s1 s2 s1' s2' g1 g2 o1 o2; cbn.
    - destruct (s1 x), (s2 x); try discriminate; intros [= _ <- _] [= _ <- _] z w; reflexivity.
    - intros [= _ <- _] [= _ <- _] z w; reflexivity.
  Qed.

  Lemma token_independent : forall (a : Op Σ) (t t' : nat) (s : St Σ),
    match run a t s, run a t' s with
    | None, None => True
    | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ s1 s2 /\ o1 = o2
    | _, _ => False
    end.
  Proof.
    intros [x v|x] t t' s; cbn; [destruct (s x)|]; cbn; try exact I; split; try reflexivity; intros z; reflexivity.
  Qed.

  Local Notation name_eq := (lexical_name_eq_dec Nat.eq_dec Nat.eq_dec).
  Local Notation clone_table := (rekey_table Nat.eq_dec Σ source_table source clone_ancestry child slot).

  (** The renamed table has no operation. *)
  Lemma no_op x k a : ~ OpAt Σ k a (body Σ (prog' name_eq Σ clone_table x)).
  Proof.
    destruct x as [[[|[|[|[|c]]]]| |] s e l t]; cbn; intros H;
      repeat match goal with Ho : OpAt _ _ _ _ |- _ => inversion Ho; subst; clear Ho end.
  Qed.

  Lemma no_copair k a b : ~ CoPair Σ (prog' name_eq Σ clone_table) k a b.
  Proof. intros (x & _ & H & _); exact (no_op x k a H). Qed.

  (** Keys progress for the two branches. *)
  Theorem two_branch_progress γ :
    KReachable Nat.eq_dec Σ source_table γ -> kquiet Nat.eq_dec Σ source_table γ ->
    ksettled Nat.eq_dec Σ source_table γ.
  Proof.
    exact (lexical_quiet_settled Nat.eq_dec Nat.eq_dec Σ source_table source clone_ancestry child slot Root
             child_source child_ancestry (fun _ => eq_refl) (fun _ => eq_refl) root_slot
             clone_eq_dec branch_rank 1 every rank_increases rank_bounded contexts sub γ).
  Qed.

  (** Termination of lifecycle steps for the two branches. *)
  Theorem two_branch_termination γ :
    KReachable Nat.eq_dec Σ source_table γ -> Acc (KLStepRel Nat.eq_dec Σ source_table 2) γ.
  Proof.
    exact (lexical_termination Nat.eq_dec Nat.eq_dec Σ source_table source clone_ancestry child slot Root
             child_source child_ancestry (fun _ => eq_refl) (fun _ => eq_refl) root_slot
             clone_eq_dec branch_rank 1 every rank_increases rank_bounded contexts 2 bounded_bodies γ).
  Qed.

  (** Keys confluence under interleaved orchestration for the two branches. *)
  Theorem two_branch_confluence ins1 ins2 γ1 γ2 rs1 rs2 :
    KDRun Nat.eq_dec Σ source_table initial [] ins1 γ1 rs1 ->
    KDRun Nat.eq_dec Σ source_table initial [] ins2 γ2 rs2 ->
    scomps ins1 = scomps ins2 ->
    kquiet Nat.eq_dec Σ source_table γ1 -> kquiet Nat.eq_dec Σ source_table γ2 ->
    Confluence.NoFailed Σ γ1 -> Confluence.NoFailed Σ γ2 ->
    AgreeL Σ (slab rs1 ins1) (slab rs2 ins2) (norm Nat.eq_dec Σ source_table γ1) (norm Nat.eq_dec Σ source_table γ2) /\
    (forall y, select Nat.eq_dec Σ source_table γ1 y = select Nat.eq_dec Σ source_table γ2 y /\
               tied Nat.eq_dec Σ source_table γ1 y = tied Nat.eq_dec Σ source_table γ2 y).
  Proof.
    exact (lexical_dynamic_agree Nat.eq_dec Nat.eq_dec Σ source_table source clone_ancestry child slot Root
             child_source child_ancestry (fun _ => eq_refl) (fun _ => eq_refl) root_slot
             branch_rank 1 every rank_increases rank_bounded contexts sub
             2 bounded_bodies total well_behaved undo_independent token_independent
             (fun k a b _ _ _ C => match no_copair k a b C with end)
             (fun k a b _ _ C => match no_copair k a b C with end)
             ins1 ins2 γ1 γ2 rs1 rs2).
  Qed.
End TwoBranches.

(** The same table through the generic path clones of [ScopedLexicalPaths.v]:
    only the list of children is given; the clone structure, its
    equations and the valid contexts come from there. The rank is
    obtained from [GlobalAbove] by [path_rank]: no component exports a
    name, so provisions and exports are disjoint. *)
Module TwoBranchPaths.
  Import LexicalExamples.
  Import TwoBranches.

  Definition children (c : nat) : list nat :=
    match c with 0 => [2] | 1 => [3] | _ => [] end.

  Lemma children_spec a b : In b (children a) <-> KSpawns Σ source_table a b.
  Proof.
    split.
    - intros H; destruct a as [|[|a]]; cbn in H; try contradiction;
        destruct H as [<-|[]]; left; apply spi_prov, spi_here.
    - intros H; apply creates_cases in H as [[-> ->]|[-> ->]]; cbn; auto.
  Qed.

  Lemma disjoint c y : In y (xprivs Σ (source_table c)) -> ~ In y (xexports Σ (source_table c)).
  Proof. intros _; destruct c as [|[|[|[|c]]]]; cbn; tauto. Qed.

  Lemma global_increases a b : GlobalAbove Σ source_table a b -> branch_rank a < branch_rank b.
  Proof.
    intros [Spawn|(name & Export & _)].
    - apply creates_cases in Spawn as [[-> ->]|[-> ->]]; vm_compute; lia.
    - destruct a as [|[|[|[|a]]]]; inversion Export.
  Qed.

  Local Notation name_eq := (lexical_name_eq_dec Nat.eq_dec Nat.eq_dec).
  Local Notation path_table := (ptab Nat.eq_dec Nat.eq_dec Σ source_table children).

  Lemma no_op x k a : ~ OpAt Σ k a (body Σ (prog' name_eq Σ path_table x)).
  Proof.
    destruct x as [[[|[|[|[|c]]]] anc] s e l t]; cbn; intros H;
      repeat match goal with Ho : OpAt _ _ _ _ |- _ => inversion Ho; subst; clear Ho end.
  Qed.

  Lemma no_copair k a b : ~ CoPair Σ (prog' name_eq Σ path_table) k a b.
  Proof. intros (x & _ & H & _); exact (no_op x k a H). Qed.

  Local Notation rank_ok := (path_rank Nat.eq_dec Σ source_table branch_rank disjoint global_increases).

  Theorem paths_progress γ :
    KReachable Nat.eq_dec Σ source_table γ -> kquiet Nat.eq_dec Σ source_table γ ->
    ksettled Nat.eq_dec Σ source_table γ.
  Proof.
    exact (path_quiet_settled Nat.eq_dec Nat.eq_dec Σ source_table children children_spec
             branch_rank 1 rank_ok rank_bounded sub γ).
  Qed.

  Theorem paths_no_infinite_run γ :
    KReachable Nat.eq_dec Σ source_table γ ->
    ~ exists g : nat -> _, g 0 = γ /\
        forall i, exists n ℓ, In ℓ (@lifecycle_labels nat n) /\
          kstep Nat.eq_dec Σ source_table (g i) ℓ = Some (g (S i)).
  Proof.
    exact (path_no_infinite_run Nat.eq_dec Nat.eq_dec Σ source_table children children_spec
             branch_rank 1 rank_ok rank_bounded 2 bounded_bodies γ).
  Qed.

  Theorem paths_confluence ins1 ins2 γ1 γ2 rs1 rs2 :
    KDRun Nat.eq_dec Σ source_table initial [] ins1 γ1 rs1 ->
    KDRun Nat.eq_dec Σ source_table initial [] ins2 γ2 rs2 ->
    scomps ins1 = scomps ins2 ->
    kquiet Nat.eq_dec Σ source_table γ1 -> kquiet Nat.eq_dec Σ source_table γ2 ->
    Confluence.NoFailed Σ γ1 -> Confluence.NoFailed Σ γ2 ->
    AgreeL Σ (slab rs1 ins1) (slab rs2 ins2) (norm Nat.eq_dec Σ source_table γ1) (norm Nat.eq_dec Σ source_table γ2) /\
    (forall y, select Nat.eq_dec Σ source_table γ1 y = select Nat.eq_dec Σ source_table γ2 y /\
               tied Nat.eq_dec Σ source_table γ1 y = tied Nat.eq_dec Σ source_table γ2 y).
  Proof.
    exact (path_dynamic_agree Nat.eq_dec Nat.eq_dec Σ source_table children children_spec
             branch_rank 1 rank_ok rank_bounded sub
             2 bounded_bodies total well_behaved undo_independent token_independent
             (fun k a b _ _ _ C => match no_copair k a b C with end)
             (fun k a b _ _ C => match no_copair k a b C with end)
             ins1 ins2 γ1 γ2 rs1 rs2).
  Qed.

  (** Lifecycle-only completions of an orchestrated start, with spawns. *)
  Theorem paths_spawn_confluence ins rs γ0 γ1 γ2 :
    KDRun Nat.eq_dec Σ source_table initial [] ins γ0 rs ->
    KLRun Nat.eq_dec Σ source_table γ0 γ1 -> KLRun Nat.eq_dec Σ source_table γ0 γ2 ->
    kquiet Nat.eq_dec Σ source_table γ1 -> kquiet Nat.eq_dec Σ source_table γ2 ->
    Confluence.NoFailed Σ γ1 -> Confluence.NoFailed Σ γ2 ->
    Agree Σ (norm Nat.eq_dec Σ source_table γ1) (norm Nat.eq_dec Σ source_table γ2) /\
    (forall y, select Nat.eq_dec Σ source_table γ1 y = select Nat.eq_dec Σ source_table γ2 y /\
               tied Nat.eq_dec Σ source_table γ1 y = tied Nat.eq_dec Σ source_table γ2 y).
  Proof.
    exact (path_spawn_confluence Nat.eq_dec Nat.eq_dec Σ source_table children children_spec
             branch_rank 1 rank_ok rank_bounded sub
             2 bounded_bodies total well_behaved undo_independent token_independent
             (fun k a b _ _ _ C => match no_copair k a b C with end)
             (fun k a b _ _ C => match no_copair k a b C with end)
             ins rs γ0 γ1 γ2).
  Qed.
End TwoBranchPaths.

(** Control confluence without spawn. Two roots: 0 privately provides
    name 0 and reads [Local 1]; 1 privately provides name 1 and reads
    [Local 0]. By name each provides what the other reads, so [KAbove]
    has a cycle and no rank exists ([name_rank_impossible]). A root has
    no ancestor, so both Local reads stay vacant and [LexicalAbove] is
    empty: [path_control_confluence] applies with rank 0. *)
Module TwoRoots.
  Import LexicalExamples.

  Definition table c :=
    match c with
    | 0 => component [Scoped.Local 1] [0] (put 0 PDone) 0
    | 1 => component [Scoped.Local 0] [1] (put 1 PDone) 1
    | _ => component [] [] PDone c
    end.

  Definition children (_ : nat) : list nat := [].

  Lemma no_spawn c c' : ~ SpawnIn Σ c' (xbody Σ (table c)).
  Proof.
    destruct c as [|[|c]]; cbn [table component xbody put]; intros H;
      repeat match goal with Here : SpawnIn _ _ _ |- _ => inversion Here; subst; clear Here end.
  Qed.

  Lemma no_creates a b : ~ KSpawns Σ table a b.
  Proof. intros [Spawn|Reaction]; [exact (no_spawn _ _ Spawn)|destruct a as [|[|a]]; inversion Reaction]. Qed.

  Lemma children_spec a b : In b (children a) <-> KSpawns Σ table a b.
  Proof. split; [intros []|intros H; destruct (no_creates _ _ H)]. Qed.

  Theorem name_rank_impossible :
    ~ exists rank : nat -> nat, forall a b, KAbove Σ table a b -> rank a < rank b.
  Proof.
    intros (rank & H).
    assert (H01 : rank 0 < rank 1) by (apply H; left; exists 0; split; cbn; tauto).
    assert (H10 : rank 1 < rank 0) by (apply H; left; exists 1; split; cbn; tauto).
    lia.
  Qed.

  Lemma disjoint c y : In y (xprivs Σ (table c)) -> ~ In y (xexports Σ (table c)).
  Proof. intros _; destruct c as [|[|c]]; cbn; tauto. Qed.

  Lemma global_increases a b : GlobalAbove Σ table a b -> 0 < 0.
  Proof.
    intros [Spawn|(name & Export & _)]; [destruct (no_creates _ _ Spawn)|].
    destruct a as [|[|a]]; inversion Export.
  Qed.

  Lemma rank_bounded (c : nat) : (fun _ : nat => 0) c <= 0.
  Proof. reflexivity. Qed.

  Lemma sub c c' : KSpawns Σ table c c' ->
    forall y, In y (globals Σ table c') -> In y (globals Σ table c).
  Proof. intros H; destruct (no_creates _ _ H). Qed.

  Lemma bounded_bodies c : Termination.Bounded Σ 2 (xbody Σ (table c)).
  Proof. destruct c as [|[|c]]; cbn; repeat constructor. Qed.

  Lemma total c y : In y (xprovs Σ table c) -> AllDoneProv Σ y (xbody Σ (table c)).
  Proof. destruct c as [|[|c]]; cbn; intros H; intuition (subst; constructor). Qed.

  Theorem two_roots_control ins rs γ0 γ1 γ2 :
    KDRun Nat.eq_dec Σ table initial [] ins γ0 rs ->
    KLRun Nat.eq_dec Σ table γ0 γ1 -> KLRun Nat.eq_dec Σ table γ0 γ2 ->
    kquiet Nat.eq_dec Σ table γ1 -> kquiet Nat.eq_dec Σ table γ2 ->
    Confluence.NoFailed Σ γ1 -> Confluence.NoFailed Σ γ2 ->
    (forall n, (exists f, fibers Σ γ1 n = Some f) <-> (exists f, fibers Σ γ2 n = Some f)) /\
    (forall n f1 f2, fibers Σ γ1 n = Some f1 -> fibers Σ γ2 n = Some f2 ->
       base (Calculus.comp Σ f1) = base (Calculus.comp Σ f2) /\
       scope (Calculus.comp Σ f1) = scope (Calculus.comp Σ f2) /\
       env (Calculus.comp Σ f1) = env (Calculus.comp Σ f2) /\
       is_active Σ (life Σ f1) = is_active Σ (life Σ f2) /\
       (is_active Σ (life Σ f1) = true -> sel (Calculus.comp Σ f1) = sel (Calculus.comp Σ f2))) /\
    (forall k, option_map (owner Σ) (binds Σ γ1 k) = option_map (owner Σ) (binds Σ γ2 k)) /\
    (forall y, candidates Nat.eq_dec Σ table γ1 y = candidates Nat.eq_dec Σ table γ2 y).
  Proof.
    exact (path_control_confluence Nat.eq_dec Nat.eq_dec Σ table children children_spec
             (fun _ => 0) 0 (path_rank Nat.eq_dec Σ table (fun _ => 0) disjoint global_increases)
             rank_bounded sub 2 bounded_bodies total no_spawn ins rs γ0 γ1 γ2).
  Qed.
End TwoRoots.

Print Assumptions TwoBranches.two_branch_progress.
Print Assumptions TwoBranches.two_branch_termination.
Print Assumptions TwoBranches.two_branch_confluence.
Print Assumptions TwoBranchPaths.paths_progress.
Print Assumptions TwoBranchPaths.paths_no_infinite_run.
Print Assumptions TwoBranchPaths.paths_confluence.
Print Assumptions TwoBranchPaths.paths_spawn_confluence.
Print Assumptions TwoRoots.name_rank_impossible.
Print Assumptions TwoRoots.two_roots_control.
