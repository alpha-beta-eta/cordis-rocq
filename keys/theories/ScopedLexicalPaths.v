(** * Path clones for the lexical simulation

    [ScopedLexicalSim.v] transfers progress, termination and confluence
    from the renamed clone table back to the source table, given a clone
    structure: [source], [ancestry], [child], [slot], [root], five
    equations relating them, and a valid context for every clone. This
    file builds that structure once, for any source table whose spawn
    relation is given by a list of children per component.

    A clone is a pair of a component and an ancestry (nearest first).
    [pancestry] keeps the ancestry when it is a real spawn path
    ([valid_path]) and drops it otherwise, so every clone has a valid
    context. [pchild a b] records [psource a] in front of [a]'s ancestry;
    it is a valid path exactly when [psource a] creates [b], which is the
    only case the simulation asks about.

    [ScopedLexicalSim.roots_total] shows that the clone hypotheses force
    [roots] to be every component; the theorems below fix it to [every].
    With no component both privately providing and exporting a name, the
    rank obligation reduces to [GlobalAbove]
    ([ScopedLexicalRank.lexical_above_disjoint], [path_rank]).

    The theorems are those of [ScopedLexicalSim.v] with the clone
    structure discharged: [path_quiet_settled], [path_termination],
    [path_no_infinite_run], [path_dynamic_agree],
    [path_dynamic_confluence], [path_static_assembly],
    [path_spawn_confluence], [path_control_confluence]. [HRI] and [HCom]
    remain stated on the renamed table [ptab]. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service ServiceSeq Calculus Progress Termination Confluence
  Recovery SpawnConf Dynamic.
From CordisKeys Require Import Scoped ScopedTerm ScopedLexicalRank ScopedProgress ScopedSpawn
  ScopedConf ScopedDynamic ScopedLexicalSim.
Import ListNotations.

Section Paths.
  Context {N C : Type} (N_eq_dec : forall a b : N, {a = b} + {a <> b})
          (C_eq_dec : forall a b : C, {a = b} + {a <> b}).
  Context (Σ : Service) (source_table : C -> @XComponent N Σ C).
  Local Notation creates := (KSpawns Σ source_table).

  Context (children : C -> list C).
  Hypothesis children_spec : forall a b, In b (children a) <-> creates a b.

  Definition PathClone : Type := (C * list C)%type.

  Definition is_child (a b : C) : bool :=
    if in_dec C_eq_dec b (children a) then true else false.

  Fixpoint valid_path (s : C) (ancestry : list C) : bool :=
    match ancestry with
    | [] => true
    | p :: rest => is_child p s && valid_path p rest
    end.

  Definition psource (a : PathClone) : C := fst a.
  Definition pancestry (a : PathClone) : list C :=
    if valid_path (fst a) (snd a) then snd a else [].
  Definition pchild (a : PathClone) (b : C) : PathClone := (b, psource a :: pancestry a).
  Definition proot (c : C) : PathClone := (c, []).
  Definition pslot (a : PathClone) : nat := xinst Σ (source_table (psource a)).

  Definition path_eq_dec : forall a b : PathClone, {a = b} + {a <> b}.
  Proof. decide equality; solve [apply (list_eq_dec C_eq_dec) | apply C_eq_dec]. Defined.

  Definition every (_ : C) : Prop := True.

  Lemma is_child_spec a b : is_child a b = true <-> creates a b.
  Proof.
    unfold is_child. destruct (in_dec C_eq_dec b (children a)) as [H|H]; split; intros E.
    - now apply children_spec.
    - reflexivity.
    - discriminate.
    - exfalso; apply H; now apply children_spec.
  Qed.

  Lemma valid_pancestry a : valid_path (psource a) (pancestry a) = true.
  Proof.
    unfold pancestry, psource. destruct (valid_path (fst a) (snd a)) eqn:V; [exact V|reflexivity].
  Qed.

  Lemma pchild_source a b : creates (psource a) b -> psource (pchild a b) = b.
  Proof. intros _; reflexivity. Qed.

  Lemma pchild_ancestry a b : creates (psource a) b ->
    pancestry (pchild a b) = psource a :: pancestry a.
  Proof.
    intros Spawn. unfold pancestry at 1. cbn [pchild fst snd valid_path].
    rewrite (proj2 (is_child_spec _ _) Spawn), valid_pancestry. reflexivity.
  Qed.

  Lemma proot_source c : psource (proot c) = c.
  Proof. reflexivity. Qed.

  Lemma proot_ancestry c : pancestry (proot c) = [].
  Proof. reflexivity. Qed.

  Lemma proot_slot c : pslot (proot c) = xinst Σ (source_table c).
  Proof. reflexivity. Qed.

  Lemma valid_context s ancestry :
    valid_path s ancestry = true -> ContextOf Σ source_table every s ancestry.
  Proof.
    revert s; induction ancestry as [|p rest IH]; intros s V; [apply RootContext; exact I|].
    cbn [valid_path] in V. apply andb_true_iff in V as [Child Rest].
    apply ChildContext; [now apply IH|now apply is_child_spec].
  Qed.

  Lemma pcontexts a : ContextOf Σ source_table every (psource a) (pancestry a).
  Proof. apply valid_context, valid_pancestry. Qed.

  (** The rank obligation, when provisions and exports are disjoint. *)
  Lemma path_rank (rank : C -> nat) :
    (forall c y, In y (xprivs Σ (source_table c)) -> ~ In y (xexports Σ (source_table c))) ->
    (forall a b, GlobalAbove Σ source_table a b -> rank a < rank b) ->
    forall a b, LexicalAbove N_eq_dec Σ source_table every a b -> rank a < rank b.
  Proof.
    intros Disjoint Increases a b Above.
    exact (Increases a b (lexical_above_disjoint N_eq_dec Σ source_table every a b Disjoint Above)).
  Qed.

  Local Notation name_eq := (lexical_name_eq_dec N_eq_dec C_eq_dec).
  Local Notation Name := (LexicalName N C).
  Local Notation RK := (@Key Name).
  Local Notation SK := (@Key N).
  Local Notation SX := (@XC N C).
  Local Notation SState := (@State SK Σ SX).

  (** The renamed table of path clones. *)
  Definition ptab : PathClone -> @XComponent Name Σ PathClone :=
    rekey_table N_eq_dec Σ source_table psource pancestry pchild pslot.

  Local Notation rprog' := (prog' name_eq Σ ptab).

  Section Inherit.
    Context (rank : C -> nat) (Rb : nat).
    Hypothesis increases : forall a b, LexicalAbove N_eq_dec Σ source_table every a b -> rank a < rank b.
    Hypothesis bounded : forall c, rank c <= Rb.
    Hypothesis kSub : forall c c', creates c c' ->
      forall y, In y (globals Σ source_table c') -> In y (globals Σ source_table c).

    Theorem path_quiet_settled (γ : SState) :
      KReachable N_eq_dec Σ source_table γ -> kquiet N_eq_dec Σ source_table γ ->
      ksettled N_eq_dec Σ source_table γ.
    Proof.
      exact (lexical_quiet_settled N_eq_dec C_eq_dec Σ source_table psource pancestry pchild pslot proot
               pchild_source pchild_ancestry proot_source proot_ancestry proot_slot
               path_eq_dec rank Rb every increases bounded pcontexts kSub γ).
    Qed.

    Variable Kb : nat.
    Hypothesis kHK : forall c, Termination.Bounded Σ Kb (xbody Σ (source_table c)).

    Theorem path_termination (γ : SState) :
      KReachable N_eq_dec Σ source_table γ -> Acc (KLStepRel N_eq_dec Σ source_table Kb) γ.
    Proof.
      exact (lexical_termination N_eq_dec C_eq_dec Σ source_table psource pancestry pchild pslot proot
               pchild_source pchild_ancestry proot_source proot_ancestry proot_slot
               path_eq_dec rank Rb every increases bounded pcontexts Kb kHK γ).
    Qed.

    Corollary path_no_infinite_run (γ : SState) :
      KReachable N_eq_dec Σ source_table γ ->
      ~ exists g : nat -> SState, g 0 = γ /\
          forall i, exists n ℓ, In ℓ (@lifecycle_labels C n) /\
            kstep N_eq_dec Σ source_table (g i) ℓ = Some (g (S i)).
    Proof.
      exact (lexical_no_infinite_run N_eq_dec C_eq_dec Σ source_table psource pancestry pchild pslot proot
               pchild_source pchild_ancestry proot_source proot_ancestry proot_slot
               path_eq_dec rank Rb every increases bounded pcontexts Kb kHK γ).
    Qed.

    Hypothesis kTotal : forall c y, In y (xprovs Σ source_table c) -> AllDoneProv Σ y (xbody Σ (source_table c)).
    Hypothesis Hwb : forall a t, WellBehaved (Σ := Σ) a t.
    Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : St Σ) (g1 g2 : St Σ -> St Σ) (o1 o2 : Out Σ),
      run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
    Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : St Σ),
      match run a t s, run a t' s with
      | None, None => True
      | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ s1 s2 /\ o1 = o2
      | _, _ => False
      end.
    Hypothesis HRI : forall (k : RK) (a b : Op Σ) (ta tb : nat) (g : St Σ -> St Σ),
      CoPair Σ rprog' k a b -> ta <> tb -> yields (Σ := Σ) a ta g ->
      forall x, After (CoPair Σ rprog' k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
    Hypothesis HCom : forall (k : RK) (a b : Op Σ) (ta tb : nat), CoPair Σ rprog' k a b -> ta <> tb ->
      Commute (Σ := Σ) a ta b tb.

    Theorem path_dynamic_agree ins1 ins2 (γ1 γ2 : SState) rs1 rs2 :
      KDRun N_eq_dec Σ source_table (@init SK Σ SX) [] ins1 γ1 rs1 ->
      KDRun N_eq_dec Σ source_table (@init SK Σ SX) [] ins2 γ2 rs2 ->
      scomps ins1 = scomps ins2 ->
      kquiet N_eq_dec Σ source_table γ1 -> kquiet N_eq_dec Σ source_table γ2 ->
      Confluence.NoFailed Σ γ1 -> Confluence.NoFailed Σ γ2 ->
      AgreeL Σ (slab rs1 ins1) (slab rs2 ins2) (norm N_eq_dec Σ source_table γ1) (norm N_eq_dec Σ source_table γ2) /\
      (forall y, select N_eq_dec Σ source_table γ1 y = select N_eq_dec Σ source_table γ2 y /\
                 tied N_eq_dec Σ source_table γ1 y = tied N_eq_dec Σ source_table γ2 y).
    Proof.
      exact (lexical_dynamic_agree N_eq_dec C_eq_dec Σ source_table psource pancestry pchild pslot proot
               pchild_source pchild_ancestry proot_source proot_ancestry proot_slot
               rank Rb every increases bounded pcontexts kSub Kb kHK kTotal Hwb HUI HTI HRI HCom
               ins1 ins2 γ1 γ2 rs1 rs2).
    Qed.

    Corollary path_dynamic_confluence ins (γ1 γ2 : SState) rs1 rs2 :
      KDRun N_eq_dec Σ source_table (@init SK Σ SX) [] ins γ1 rs1 ->
      KDRun N_eq_dec Σ source_table (@init SK Σ SX) [] ins γ2 rs2 ->
      kquiet N_eq_dec Σ source_table γ1 -> kquiet N_eq_dec Σ source_table γ2 ->
      Confluence.NoFailed Σ γ1 -> Confluence.NoFailed Σ γ2 ->
      AgreeL Σ (slab rs1 ins) (slab rs2 ins) (norm N_eq_dec Σ source_table γ1) (norm N_eq_dec Σ source_table γ2) /\
      (forall y, select N_eq_dec Σ source_table γ1 y = select N_eq_dec Σ source_table γ2 y /\
                 tied N_eq_dec Σ source_table γ1 y = tied N_eq_dec Σ source_table γ2 y).
    Proof. intros R1 R2; exact (path_dynamic_agree ins ins γ1 γ2 rs1 rs2 R1 R2 eq_refl). Qed.

    Corollary path_static_assembly ins (γ γs : SState) rs rss :
      KDRun N_eq_dec Σ source_table (@init SK Σ SX) [] ins γ rs ->
      KDRun N_eq_dec Σ source_table (@init SK Σ SX) [] (map IIns (scomps ins)) γs rss ->
      kquiet N_eq_dec Σ source_table γ -> kquiet N_eq_dec Σ source_table γs ->
      Confluence.NoFailed Σ γ -> Confluence.NoFailed Σ γs ->
      AgreeL Σ (slab rs ins) (slab rss (map IIns (scomps ins))) (norm N_eq_dec Σ source_table γ)
             (norm N_eq_dec Σ source_table γs) /\
      (forall y, select N_eq_dec Σ source_table γ y = select N_eq_dec Σ source_table γs y /\
                 tied N_eq_dec Σ source_table γ y = tied N_eq_dec Σ source_table γs y).
    Proof.
      intros R Rs; apply (path_dynamic_agree ins _ γ γs rs rss R Rs).
      rewrite scomps_static; reflexivity.
    Qed.

    (** Two lifecycle-only completions of an orchestrated start. *)
    Theorem path_spawn_confluence ins rs (γ0 γ1 γ2 : SState) :
      KDRun N_eq_dec Σ source_table (@init SK Σ SX) [] ins γ0 rs ->
      KLRun N_eq_dec Σ source_table γ0 γ1 -> KLRun N_eq_dec Σ source_table γ0 γ2 ->
      kquiet N_eq_dec Σ source_table γ1 -> kquiet N_eq_dec Σ source_table γ2 ->
      Confluence.NoFailed Σ γ1 -> Confluence.NoFailed Σ γ2 ->
      Agree Σ (norm N_eq_dec Σ source_table γ1) (norm N_eq_dec Σ source_table γ2) /\
      (forall y, select N_eq_dec Σ source_table γ1 y = select N_eq_dec Σ source_table γ2 y /\
                 tied N_eq_dec Σ source_table γ1 y = tied N_eq_dec Σ source_table γ2 y).
    Proof.
      exact (lexical_spawn_confluence N_eq_dec C_eq_dec Σ source_table psource pancestry pchild pslot proot
               pchild_source pchild_ancestry proot_source proot_ancestry proot_slot
               rank Rb every increases bounded pcontexts kSub Kb kHK kTotal Hwb HUI HTI HRI HCom
               ins rs γ0 γ1 γ2).
    Qed.

    Hypothesis kNoSpawn : forall c c', ~ SpawnIn Σ c' (xbody Σ (source_table c)).

    Theorem path_control_confluence ins rs (γ0 γ1 γ2 : SState) :
      KDRun N_eq_dec Σ source_table (@init SK Σ SX) [] ins γ0 rs ->
      KLRun N_eq_dec Σ source_table γ0 γ1 -> KLRun N_eq_dec Σ source_table γ0 γ2 ->
      kquiet N_eq_dec Σ source_table γ1 -> kquiet N_eq_dec Σ source_table γ2 ->
      Confluence.NoFailed Σ γ1 -> Confluence.NoFailed Σ γ2 ->
      (forall n, (exists f, fibers Σ γ1 n = Some f) <-> (exists f, fibers Σ γ2 n = Some f)) /\
      (forall n f1 f2, fibers Σ γ1 n = Some f1 -> fibers Σ γ2 n = Some f2 ->
         base (Calculus.comp Σ f1) = base (Calculus.comp Σ f2) /\
         scope (Calculus.comp Σ f1) = scope (Calculus.comp Σ f2) /\
         env (Calculus.comp Σ f1) = env (Calculus.comp Σ f2) /\
         is_active Σ (life Σ f1) = is_active Σ (life Σ f2) /\
         (is_active Σ (life Σ f1) = true -> sel (Calculus.comp Σ f1) = sel (Calculus.comp Σ f2))) /\
      (forall k, option_map (owner Σ) (binds Σ γ1 k) = option_map (owner Σ) (binds Σ γ2 k)) /\
      (forall y, candidates N_eq_dec Σ source_table γ1 y = candidates N_eq_dec Σ source_table γ2 y).
    Proof.
      exact (lexical_control_confluence N_eq_dec C_eq_dec Σ source_table psource pancestry pchild pslot proot
               pchild_source pchild_ancestry proot_source proot_ancestry proot_slot
               rank Rb every increases bounded pcontexts kSub Kb kHK kTotal kNoSpawn
               ins rs γ0 γ1 γ2).
    Qed.
  End Inherit.
End Paths.

Print Assumptions path_quiet_settled.
Print Assumptions path_termination.
Print Assumptions path_no_infinite_run.
Print Assumptions path_dynamic_agree.
Print Assumptions path_static_assembly.
Print Assumptions path_spawn_confluence.
Print Assumptions path_control_confluence.
