(** * The lexical clone table simulates the source table (review K3)

    [ScopedLexicalRank.v] renames a source table into a table of
    contextual clones whose private names carry their provider
    ([rekey_table]). The renamed table can satisfy the rank obligation
    [KAbove] where the source cannot: two branches may each privately
    provide the same name ([ScopedLexicalExamples.unqualified_rank_is_impossible]).
    This file proves that the two tables run in lock step, so that progress
    and confluence proved for the renamed table hold for the source table.

    The relation [R γ δ] between a source state [γ] and a renamed state [δ]:
    - the fibers correspond one to one, under the same names; a source
      record is the image [psi x] of the renamed record [x] (base by
      [source], names by [original_name]); lives correspond, a Loading
      program being the lift of a source subprogram and of its renaming;
    - a renamed key [(s, n')] is "canonical" ([KeyOK]) when [n'] is the
      name the fiber of scope [s] (if any) gives to [original_name n'];
      on canonical keys the bindings agree.
    Every key the extended rules compare is canonical in reachable states,
    because scopes are unique ([SI]), a fiber's ancestors stay present, a
    Local dependency points to an ancestor's provision, and a fresh
    selection points to a present exporter. The main result is [sim_kstep]:
    from related reachable states, the two extended steps both fail or
    both succeed into related states. Then:
    - [lexical_quiet_settled]: progress for the source table;
    - [lexical_termination], [lexical_no_infinite_run]: termination of
      lifecycle steps for the source table;
    - [lexical_dynamic_agree] and its corollaries: confluence under
      interleaved orchestration for the source table;
    - [lexical_spawn_confluence], [lexical_control_confluence]: two
      lifecycle-only completions of an orchestrated start agree, with
      spawns and service state, or at the control level without spawn.
    The rank obligation is [LexicalAbove] on base components, which
    imposes nothing between a private provider and a Local consumer that
    is not its descendant. The service obligations [HRI] and [HCom] are
    stated on the renamed table. The clone hypotheses force [roots] to be
    every component ([roots_total]); [ScopedLexicalPaths.v] fixes it so
    and builds the clone structure from a list of children.

    Nothing in the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Progress Termination
  Confluence Recovery SpawnConf Dynamic Episode.
From CordisKeys Require Import Scoped ScopedSafety ScopedTerm ScopedLexicalRank ScopedProgress
  ScopedConf ScopedSpawn ScopedDynamic.
Import ListNotations.

(** The control invariant of [ScopedConf.v] holds along an orchestrated
    execution of a table without spawn: lifecycle steps keep it
    ([kstep_cinv]), and an orchestration input is a core step that is not
    a reaction ([korch_core]). *)
Section KDRunControl.
  Context {N C : Type} (N_eq_dec : forall a b : N, {a = b} + {a <> b}).
  Context (Σ : Service) (xprog : C -> @XComponent N Σ C).
  Variable Kb : nat.
  Hypothesis kHK : forall c, Termination.Bounded Σ Kb (xbody Σ (xprog c)).
  Variable xrank : C -> nat.
  Hypothesis Hrank : forall c c', KAbove Σ xprog c c' -> xrank c < xrank c'.
  Hypothesis kNoSpawn : forall c c', ~ SpawnIn Σ c' (xbody Σ (xprog c)).
  Hypothesis kTotal : forall c y, In y (xprovs Σ xprog c) -> AllDoneProv Σ y (xbody Σ (xprog c)).

  Lemma kdrun_kcinv γ rs ins γ' rs' :
    KDRun N_eq_dec Σ xprog γ rs ins γ' rs' -> KCInv N_eq_dec Σ xprog Kb γ -> KCInv N_eq_dec Σ xprog Kb γ'.
  Proof.
    induction 1 as [γ rs|γ rs ins n ℓ γ1 γ2 rs2 Hl Hs Rn IH|γ rs x ins ℓ γ1 γ2 rs2 Ho Hs Rn IH]; intros I.
    - exact I.
    - exact (IH (proj1 (kstep_cinv N_eq_dec Σ xprog Kb kHK xrank Hrank kNoSpawn kTotal γ γ1 n ℓ I Hl Hs))).
    - apply IH. destruct I as [CI S0]. split.
      + exact (cinv_step (key_eq_dec N_eq_dec) Σ (prog' N_eq_dec Σ xprog) Kb
                 (HK' N_eq_dec Σ xprog Kb kHK) (NoSpawn' N_eq_dec Σ xprog kNoSpawn)
                 (Total' N_eq_dec Σ xprog kTotal) γ γ1 _ (klab_not_react Σ xprog rs x ℓ γ Ho) CI
                 (korch_core N_eq_dec Σ xprog γ γ1 rs x ℓ Ho Hs)).
      + exact (si_kstep N_eq_dec Σ xprog γ γ1 ℓ (t_wf _ _ _ _ _ (c_t _ _ _ _ _ CI)) S0 Hs).
  Qed.

  Lemma kcinv_init : KCInv N_eq_dec Σ xprog Kb (@init (@Key N) Σ (@XC N C)).
  Proof.
    split; [exact (cinv_init (key_eq_dec N_eq_dec) Σ (prog' N_eq_dec Σ xprog) Kb)|exact (si_init N_eq_dec Σ xprog)].
  Qed.
End KDRunControl.

Section LexicalSim.
  Context {N C : Type} (N_eq_dec : forall a b : N, {a = b} + {a <> b})
          (C_eq_dec : forall a b : C, {a = b} + {a <> b}).
  Context (Σ : Service) (source_table : C -> @XComponent N Σ C).
  Context {Clone : Type} (source : Clone -> C) (ancestry : Clone -> list C)
          (child : Clone -> C -> Clone) (slot : Clone -> nat) (root : C -> Clone).

  Local Notation creates := (KSpawns Σ source_table).

  (** The clone structure: a child clone is made for what its parent
      creates and records the parent in its ancestry; every component has
      a root clone, inserted under the source instance id. *)
  Hypothesis child_source : forall a b, creates (source a) b -> source (child a b) = b.
  Hypothesis child_ancestry : forall a b, creates (source a) b ->
    ancestry (child a b) = source a :: ancestry a.
  Hypothesis root_source : forall c, source (root c) = c.
  Hypothesis root_ancestry : forall c, ancestry (root c) = [].
  Hypothesis root_slot : forall c, slot (root c) = xinst Σ (source_table c).

  Local Notation Name := (LexicalName N C).
  Local Notation name_eq := (lexical_name_eq_dec N_eq_dec C_eq_dec).
  Local Notation SX := (@XC N C).
  Local Notation RX := (@XC Name Clone).
  Local Notation SK := (@Key N).
  Local Notation RK := (@Key Name).
  Local Notation SState := (@State SK Σ SX).
  Local Notation RState := (@State RK Σ RX).
  Local Notation SFiber := (@Fiber SK Σ SX).
  Local Notation RFiber := (@Fiber RK Σ RX).
  Local Notation rtab := (rekey_table N_eq_dec Σ source_table source ancestry child slot).
  Local Notation rprog := (rekey_program N_eq_dec Σ source_table source ancestry child).
  Local Notation sdec := (key_eq_dec N_eq_dec).
  Local Notation rdec := (key_eq_dec name_eq).
  Local Notation sprog' := (prog' N_eq_dec Σ source_table).
  Local Notation rprog' := (prog' name_eq Σ rtab).
  Local Notation sstep := (Calculus.step sdec Σ sprog').
  Local Notation rstep := (Calculus.step rdec Σ rprog').
  Local Notation skstep := (kstep N_eq_dec Σ source_table).
  Local Notation rkstep := (kstep name_eq Σ rtab).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation fparent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation next := (Calculus.next Σ).
  Local Notation orig := (@original_name N C).
  Local Notation own := (own_name N_eq_dec Σ source_table).
  Local Notation privs c := (xprivs Σ (source_table c)).
  Local Notation exports c := (xexports Σ (source_table c)).

  (** ** From renamed to source *)
  Definition kpi (k : RK) : SK := (fst k, orig (snd k)).
  Definition epi (e : @Env Name) : @Env N := map (fun p => (orig (fst p), snd p)) e.
  Definition psi (x : RX) : SX := mkXC (source (base x)) (scope x) (epi (env x)) (epi (sel x)) (tick x).
  Definition vpi (w : @View RK) : @View SK := map (fun kp => (kpi (fst kp), snd kp)) w.
  Definition upi (u : @Undo RK Σ) : @Undo SK Σ :=
    match u with
    | UOp _ k p t g => UOp Σ (kpi k) p t g
    | UProv _ k p => UProv Σ (kpi k) p
    | USpawn _ m => USpawn Σ m
    end.

  Definition mapl (ℓ : @Calculus.Label C) : @Calculus.Label Clone :=
    match ℓ with
    | OInsert c => OInsert (root c)
    | ODispose n => ODispose n
    | OReset n => OReset n
    | LBegin n => LBegin n
    | LStep n => LStep n
    | LDivert n => LDivert n
    | LLeave n => LLeave n
    | LUndo n => LUndo n
    | LRetireChild n => LRetireChild n
    | LUnloaded n => LUnloaded n
    | LRemove n => LRemove n
    | OReact n i => OReact n i
    | ORestart n => ORestart n
    end.

  (** ** The relation *)
  Definition LoadR (x : RX) (P1 : @Prog SK Σ SX) (P2 : @Prog RK Σ RX) : Prop :=
    exists j Q, P1 = Scoped.lift N_eq_dec Σ source_table (psi x) j Q /\
                P2 = Scoped.lift name_eq Σ rtab x j (rprog (base x) Q) /\
                (forall b, SpawnIn Σ b Q -> creates (source (base x)) b).

  Definition LifeR (x : RX) (l1 : @Life SK Σ SX) (l2 : @Life RK Σ RX) : Prop :=
    match l1, l2 with
    | Inactive _ z1, Inactive _ z2 => z1 = z2
    | Loading _ P1 acc1 w1, Loading _ P2 acc2 w2 => LoadR x P1 P2 /\ acc1 = map upi acc2 /\ w1 = vpi w2
    | Active _ acc1 w1, Active _ acc2 w2 => acc1 = map upi acc2 /\ w1 = vpi w2
    | Unloading _ acc1 w1 z1, Unloading _ acc2 w2 z2 => acc1 = map upi acc2 /\ w1 = vpi w2 /\ z1 = z2
    | _, _ => False
    end.

  Definition PublicSel (e : @Env Name) : Prop := forall p, In p e -> exists y, fst p = PublicName y.

  Definition GoodX (x : RX) : Prop :=
    (exists frames, env x = rekey_environment N_eq_dec Σ source_table frames /\
                    ancestry (base x) = map fst frames) /\ PublicSel (sel x).

  Definition FibR (f1 : SFiber) (f2 : RFiber) : Prop :=
    fcomp f1 = psi (fcomp f2) /\ fparent f1 = fparent f2 /\ disposed f1 = disposed f2 /\
    LifeR (fcomp f2) (life f1) (life f2) /\ GoodX (fcomp f2).

  Definition FibOpt (o1 : option SFiber) (o2 : option RFiber) : Prop :=
    match o1, o2 with
    | None, None => True
    | Some f1, Some f2 => FibR f1 f2
    | _, _ => False
    end.

  (** A renamed key is canonical when the fiber of its scope, if any,
      gives that name to the original name. *)
  Definition KeyOK (δ : RState) (k : RK) : Prop :=
    forall m f, fibers δ m = Some f -> scope (fcomp f) = fst k ->
      snd k = own (source (base (fcomp f))) (orig (snd k)).

  Definition ParentOK (δ : RState) : Prop :=
    forall m fm q, fibers δ m = Some fm -> fparent fm = Some q ->
      exists fq, fibers δ q = Some fq /\ (exists g, scope (fcomp fm) = g :: scope (fcomp fq)) /\
                 env (fcomp fm) = child_env Σ rtab (fcomp fq).

  Definition RootOK (δ : RState) : Prop :=
    forall m fm, fibers δ m = Some fm -> fparent fm = None -> env (fcomp fm) = [].

  (** An operation undo item names a key of the view or the fiber's own key. *)
  Definition AccL (x : RX) (l : @Life RK Σ RX) : Prop :=
    forall k p t g, In (UOp Σ k p t g) (acc_of Σ l) ->
      In k (map fst (view_of Σ l)) \/ (fst k = scope x /\ snd k = own (source (base x)) (orig (snd k))).

  Definition AccOK (δ : RState) : Prop :=
    forall m f, fibers δ m = Some f -> AccL (fcomp f) (life f).

  Record R (γ : SState) (δ : RState) : Prop := {
    r_next : next γ = next δ;
    r_oplog : oplog Σ γ = oplog Σ δ;
    r_inilog : inilog Σ γ = inilog Σ δ;
    r_fib : forall n, FibOpt (fibers γ n) (fibers δ n);
    r_bind1 : forall k b, binds δ k = Some b -> binds γ (kpi k) = Some b;
    r_bind2 : forall k1 b, binds γ k1 = Some b -> exists k, kpi k = k1 /\ binds δ k = Some b;
    r_parent : ParentOK δ;
    r_root : RootOK δ;
    r_acc : AccOK δ
  }.

  Definition Bundle (γ : SState) (δ : RState) : Prop :=
    WF sdec Σ sprog' γ /\ SI N_eq_dec Σ source_table γ /\
    WF rdec Σ rprog' δ /\ SI name_eq Σ rtab δ /\ R γ δ.

  (** ** Names *)
  Lemma orig_own c y : orig (own c y) = y.
  Proof. apply own_name_keeps_original. Qed.

  Lemma own_inj c y y' : own c y = own c y' -> y = y'.
  Proof. intros E; rewrite <- (orig_own c y), <- (orig_own c y'), E; reflexivity. Qed.

  Lemma epi_rekey_env frames :
    epi (rekey_environment N_eq_dec Σ source_table frames) = source_environment Σ source_table frames.
  Proof.
    unfold epi, rekey_environment, source_environment.
    induction frames as [|[c s] fr IH]; [reflexivity|].
    cbn [flat_map]; rewrite map_app, IH, map_map; f_equal; apply map_ext; intros y; cbn; rewrite orig_own; reflexivity.
  Qed.

  Lemma public_sel_rekey e : PublicSel e -> e = rekey_selection (epi e).
  Proof.
    induction e as [|[n s] e IH]; intros P; [reflexivity|].
    destruct (P (n, s) (or_introl eq_refl)) as [y Ey]; cbn in Ey; subst n.
    cbn; f_equal; apply IH; intros p Hp; apply P; right; exact Hp.
  Qed.

  Lemma epi_rekey_sel e : epi (rekey_selection e) = e.
  Proof. induction e as [|[n s] e IH]; [reflexivity|]; cbn; f_equal; exact IH. Qed.

  Lemma assoc_public e y :
    PublicSel e -> assoc name_eq (PublicName y) e = assoc N_eq_dec y (epi e).
  Proof.
    intros P; rewrite (public_sel_rekey e P) at 1.
    rewrite (rekey_selection_keeps_global_lookup N_eq_dec C_eq_dec).
    reflexivity.
  Qed.

  Lemma assoc_or_public e y :
    PublicSel e -> assoc_or name_eq (PublicName y) e = assoc_or N_eq_dec y (epi e).
  Proof. intros P; unfold assoc_or; rewrite assoc_public by exact P; reflexivity. Qed.

  Lemma public_sel_map (l : list N) (F : Name -> Scope) :
    PublicSel (map (fun y => (y, F y)) (map PublicName l)).
  Proof.
    intros p Hp; rewrite map_map in Hp; apply in_map_iff in Hp as (y & <- & _); exists y; reflexivity.
  Qed.

  Lemma public_sel_choose (δ : RState) a : PublicSel (choose name_eq Σ rtab δ a).
  Proof.
    unfold choose; rewrite (rekey_globals_are_public N_eq_dec Σ source_table source ancestry child slot).
    apply public_sel_map.
  Qed.

  Lemma public_sel_inherit (x : RX) a : PublicSel (inherit name_eq Σ rtab x a).
  Proof.
    unfold inherit; rewrite (rekey_globals_are_public N_eq_dec Σ source_table source ancestry child slot).
    apply public_sel_map.
  Qed.

  (** ** Records *)
  Lemma epi_inherit (x : RX) a :
    PublicSel (sel x) ->
    epi (inherit name_eq Σ rtab x a) = inherit N_eq_dec Σ source_table (psi x) (source a).
  Proof.
    intros P; unfold inherit; rewrite (rekey_globals_are_public N_eq_dec Σ source_table source ancestry child slot).
    unfold epi; rewrite !map_map; apply map_ext; intros y; cbn.
    rewrite assoc_or_public by exact P; reflexivity.
  Qed.

  Lemma epi_child_env (x : RX) :
    epi (child_env Σ rtab x) = child_env Σ source_table (psi x).
  Proof.
    unfold child_env, epi; cbn [rekey_table xprivs psi base scope env].
    rewrite map_app, !map_map; f_equal; apply map_ext; intros y; cbn; rewrite orig_own; reflexivity.
  Qed.

  Lemma psi_child (x : RX) g b :
    PublicSel (sel x) -> creates (source (base x)) b ->
    psi (Scoped.child name_eq Σ rtab x g (child (base x) b)) = Scoped.child N_eq_dec Σ source_table (psi x) g b.
  Proof.
    intros P Cr; unfold Scoped.child, psi at 1; cbn [base scope env sel tick].
    rewrite (child_source _ _ Cr), epi_child_env, epi_inherit by exact P.
    rewrite (child_source _ _ Cr); reflexivity.
  Qed.

  Lemma goodx_child (x : RX) g b :
    GoodX x -> creates (source (base x)) b -> GoodX (Scoped.child name_eq Σ rtab x g (child (base x) b)).
  Proof.
    intros [(fr & Ee & Ea) P] Cr; split; [|apply public_sel_inherit].
    exists ((source (base x), scope x) :: fr); cbn [Scoped.child base env]; split.
    - unfold child_env; rewrite Ee; cbn [rekey_environment flat_map rekey_table xprivs].
      rewrite map_map; reflexivity.
    - rewrite (child_ancestry _ _ Cr), Ea; reflexivity.
  Qed.

  Lemma snd_keyof (x : SX) y : snd (keyof N_eq_dec Σ source_table x y) = y.
  Proof.
    unfold keyof; destruct (find _ _) as [d|] eqn:F; [|reflexivity].
    apply find_some in F as [_ E]; unfold neqb in E.
    destruct (N_eq_dec (dname d) y) as [<-|]; [|discriminate].
    destruct d; reflexivity.
  Qed.

  Lemma keyof_map (x : RX) y :
    GoodX x ->
    kpi (keyof name_eq Σ rtab x (operation_name N_eq_dec Σ source_table source ancestry (base x) y)) =
    keyof N_eq_dec Σ source_table (psi x) y.
  Proof.
    intros [(fr & Ee & Ea) P].
    rewrite (rekey_operation_keeps_scope N_eq_dec Σ source_table source ancestry child slot C_eq_dec
               (base x) y fr (psi x) x eq_refl eq_refl Ea).
    - unfold kpi; cbn [fst snd].
      rewrite (operation_name_keeps_name N_eq_dec Σ source_table source ancestry).
      rewrite <- (snd_keyof (psi x) y) at 2; destruct (keyof _ _ _ _ _); reflexivity.
    - cbn [psi env]; rewrite Ee; apply epi_rekey_env.
    - exact Ee.
    - cbn [psi sel]; apply public_sel_rekey, P.
    - reflexivity.
  Qed.

  Lemma local_name_orig path y : orig (local_name N_eq_dec Σ source_table path y) = y.
  Proof. exact (rekey_dependency_keeps_name N_eq_dec Σ source_table path (Local y)). Qed.

  Lemma dkey_map (x : RX) d :
    GoodX x ->
    kpi (dkey name_eq x (rekey_dependency N_eq_dec Σ source_table (ancestry (base x)) d)) =
    dkey N_eq_dec (psi x) d.
  Proof.
    intros [(fr & Ee & Ea) P]; destruct d as [y|y].
    - rewrite Ea.
      rewrite (rekey_local_dependency_keeps_scope N_eq_dec Σ source_table C_eq_dec (Clone := Clone) y fr (psi x) x).
      + unfold kpi; cbn [fst snd]; rewrite local_name_orig; reflexivity.
      + cbn [psi env]; rewrite Ee; apply epi_rekey_env.
      + exact Ee.
    - cbn [rekey_dependency dkey kpi fst snd orig]; unfold kpi; cbn [fst snd psi sel].
      rewrite assoc_or_public by exact P; reflexivity.
  Qed.

  Lemma deps_map (x : RX) :
    GoodX x -> deps Σ (sprog' (psi x)) = map kpi (deps Σ (rprog' x)).
  Proof.
    intros G; cbn [prog' deps rekey_table xdeps psi base].
    rewrite !map_map; apply map_ext; intros d; symmetry; exact (dkey_map x d G).
  Qed.

  Lemma provs_map (x : RX) :
    provs Σ (sprog' (psi x)) = map kpi (provs Σ (rprog' x)).
  Proof.
    cbn [prog' provs psi base scope].
    rewrite (rekey_table_provisions_are_own_names N_eq_dec Σ source_table source ancestry child slot).
    rewrite !map_map; apply map_ext; intros y; unfold kpi; cbn; rewrite orig_own; reflexivity.
  Qed.

  (** ** Lives *)
  Lemma lifeR_props x l1 l2 :
    LifeR x l1 l2 ->
    is_active Σ l1 = is_active Σ l2 /\ is_installed Σ l1 = is_installed Σ l2 /\
    view_of Σ l1 = vpi (view_of Σ l2) /\ acc_of Σ l1 = map upi (acc_of Σ l2).
  Proof.
    destruct l1, l2; cbn; intros H; try contradiction; repeat split; try tauto; try reflexivity.
  Qed.

  Lemma fib_l (γ : SState) (δ : RState) n f2 :
    R γ δ -> fibers δ n = Some f2 -> exists f1, fibers γ n = Some f1 /\ FibR f1 f2.
  Proof.
    intros Rl H; pose proof (r_fib _ _ Rl n) as F; rewrite H in F.
    destruct (fibers γ n) as [f1|]; [exists f1; auto | contradiction].
  Qed.

  Lemma fib_r (γ : SState) (δ : RState) n f1 :
    R γ δ -> fibers γ n = Some f1 -> exists f2, fibers δ n = Some f2 /\ FibR f1 f2.
  Proof.
    intros Rl H; pose proof (r_fib _ _ Rl n) as F; rewrite H in F.
    destruct (fibers δ n) as [f2|]; [exists f2; auto | contradiction].
  Qed.

  Lemma fib_none (γ : SState) (δ : RState) n :
    R γ δ -> (fibers γ n = None <-> fibers δ n = None).
  Proof.
    intros Rl; pose proof (r_fib _ _ Rl n) as F.
    destruct (fibers γ n), (fibers δ n); cbn in F; try contradiction; split; congruence.
  Qed.

  (** ** Canonical keys *)
  Lemma keyok_own (δ : RState) m f y :
    SI name_eq Σ rtab δ -> fibers δ m = Some f ->
    KeyOK δ (scope (fcomp f), own (source (base (fcomp f))) y).
  Proof.
    intros S Hm m' f' Hm' E; cbn [fst snd] in *.
    pose proof (si_uniq _ _ _ _ S m' m f' f Hm' Hm E) as ->.
    rewrite Hm in Hm'; injection Hm' as <-; rewrite orig_own; reflexivity.
  Qed.

  Lemma keyok_vacant (δ : RState) k :
    (forall m f, fibers δ m = Some f -> scope (fcomp f) <> fst k) -> KeyOK δ k.
  Proof. intros H m f Hm E; exfalso; exact (H m f Hm E). Qed.

  Lemma xprovs_r a : xprovs Σ rtab a = map (own (source a)) (xprovs Σ source_table (source a)).
  Proof. apply (rekey_table_provisions_are_own_names N_eq_dec Σ source_table source ancestry child slot). Qed.

  Lemma rprovs_own (x : RX) k :
    In k (provs Σ (rprog' x)) ->
    exists y, k = (scope x, own (source (base x)) y) /\ In y (xprovs Σ source_table (source (base x))).
  Proof.
    cbn [prog' provs]; rewrite xprovs_r, map_map; intros H.
    apply in_map_iff in H as (y & <- & Hy); exists y; auto.
  Qed.

  Lemma bound_keyok (δ : RState) k b :
    WF rdec Σ rprog' δ -> SI name_eq Σ rtab δ -> binds δ k = Some b ->
    KeyOK δ k /\ exists f, fibers δ (owner Σ b) = Some f /\ scope (fcomp f) = fst k.
  Proof.
    intros W S Hb.
    destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Ho & _ & Ko & _).
    unfold fprovs in Ko; apply (kmem_In rdec) in Ko.
    destruct (rprovs_own _ _ Ko) as (y & -> & _).
    split; [exact (keyok_own δ _ fo y S Ho)|]; exists fo; auto.
  Qed.

  (** Two canonical keys of an occupied scope with the same image are equal. *)
  Lemma keyok_inj (δ : RState) k k' m f :
    KeyOK δ k -> KeyOK δ k' -> fibers δ m = Some f -> scope (fcomp f) = fst k ->
    kpi k' = kpi k -> k' = k.
  Proof.
    intros K K' Hm E P; destruct k as [s n], k' as [s' n']; unfold kpi in P; cbn [fst snd] in P, E.
    injection P as -> Eo.
    pose proof (K m f Hm E) as A; pose proof (K' m f Hm E) as B; cbn [fst snd] in A, B.
    f_equal; congruence.
  Qed.

  (** A bound key is the only key with its image that is canonical. *)
  Lemma bound_inj (δ : RState) k k' b :
    WF rdec Σ rprog' δ -> SI name_eq Σ rtab δ -> KeyOK δ k -> binds δ k' = Some b -> kpi k' = kpi k -> k' = k.
  Proof.
    intros W S K Hb E; destruct (bound_keyok δ k' b W S Hb) as (K' & fo & Ho & Es).
    apply (keyok_inj δ k k' (owner Σ b) fo K K' Ho); [|exact E].
    rewrite Es; unfold kpi in E; injection E as E _; exact E.
  Qed.

  Lemma binds_R (γ : SState) (δ : RState) k :
    R γ δ -> WF rdec Σ rprog' δ -> SI name_eq Σ rtab δ -> KeyOK δ k -> binds γ (kpi k) = binds δ k.
  Proof.
    intros Rl W S K; destruct (binds δ k) as [b|] eqn:Hb; [exact (r_bind1 _ _ Rl k b Hb)|].
    destruct (binds γ (kpi k)) as [b|] eqn:Hg; [|reflexivity].
    destruct (r_bind2 _ _ Rl _ b Hg) as (k' & E & Hb').
    rewrite (bound_inj δ k k' b W S K Hb' E) in Hb'; congruence.
  Qed.

  (** ** Visibility and resolution *)
  Lemma visible_R (γ : SState) (δ : RState) k :
    R γ δ -> WF rdec Σ rprog' δ -> SI name_eq Σ rtab δ -> KeyOK δ k -> visible Σ γ (kpi k) = visible Σ δ k.
  Proof.
    intros Rl W S K; unfold visible; rewrite (binds_R γ δ k Rl W S K).
    destruct (binds δ k) as [b|]; [|reflexivity].
    pose proof (r_fib _ _ Rl (owner Σ b)) as F.
    destruct (fibers γ (owner Σ b)) as [f1|], (fibers δ (owner Σ b)) as [f2|]; cbn in F; try contradiction;
      [|reflexivity].
    destruct F as (_ & _ & _ & L & _); rewrite (proj1 (lifeR_props _ _ _ L)); reflexivity.
  Qed.

  Lemma resolve_R (γ : SState) (δ : RState) ks :
    R γ δ -> WF rdec Σ rprog' δ -> SI name_eq Σ rtab δ -> (forall k, In k ks -> KeyOK δ k) ->
    resolve Σ γ (map kpi ks) = option_map vpi (resolve Σ δ ks).
  Proof.
    intros Rl W S; induction ks as [|k ks IH]; intros K; [reflexivity|].
    cbn [map resolve]; rewrite (visible_R γ δ k Rl W S (K k (or_introl eq_refl))).
    rewrite IH by (intros k' Hk; apply K; right; exact Hk).
    destruct (visible Σ δ k), (resolve Σ δ ks); reflexivity.
  Qed.

  Lemma resolve_keys (δ : RState) ks t : resolve Σ δ ks = Some t -> map fst t = ks.
  Proof.
    revert t; induction ks as [|k ks IH]; cbn; intros t H; [injection H as <-; reflexivity|].
    destruct (visible Σ δ k), (resolve Σ δ ks) as [t'|] eqn:E; try discriminate.
    injection H as <-; cbn; f_equal; apply IH; reflexivity.
  Qed.

  Lemma target_R (γ : SState) (δ : RState) n f2 :
    R γ δ -> WF rdec Σ rprog' δ -> SI name_eq Σ rtab δ -> fibers δ n = Some f2 -> (forall k, In k (deps Σ (rprog' (fcomp f2))) -> KeyOK δ k) ->
    target Σ sprog' γ n = option_map vpi (target Σ rprog' δ n).
  Proof.
    intros Rl W S Hn K; destruct (fib_l γ δ n f2 Rl Hn) as (f1 & H1 & Ec & _ & Ed & _ & G).
    unfold target; rewrite H1, Hn, Ed.
    destruct (disposed f2); [reflexivity|].
    rewrite Ec, deps_map by exact G; exact (resolve_R γ δ _ Rl W S K).
  Qed.

  Lemma vpi_keys_inj (w t : @View RK) : map fst w = map fst t -> vpi w = vpi t -> w = t.
  Proof.
    revert t; induction w as [|[k p] w IH]; intros [|[k' p'] t] Ek Ev; cbn in *; try discriminate; [reflexivity|].
    injection Ek as -> Ek; injection Ev as Ep Ev; subst; f_equal; apply IH; assumption.
  Qed.

  Lemma target_is_R (γ : SState) (δ : RState) n f2 w :
    R γ δ -> WF rdec Σ rprog' δ -> SI name_eq Σ rtab δ -> fibers δ n = Some f2 -> (forall k, In k (deps Σ (rprog' (fcomp f2))) -> KeyOK δ k) ->
    map fst w = deps Σ (rprog' (fcomp f2)) ->
    target_is sdec Σ sprog' γ n (vpi w) = target_is rdec Σ rprog' δ n w.
  Proof.
    intros Rl W S Hn K Ew; unfold target_is; rewrite (target_R γ δ n f2 Rl W S Hn K).
    destruct (target Σ rprog' δ n) as [t|] eqn:Et; cbn [option_map]; [|reflexivity].
    assert (Kt : map fst t = deps Σ (rprog' (fcomp f2))).
    { unfold target in Et; rewrite Hn in Et; destruct (disposed f2); [discriminate|].
      exact (resolve_keys δ _ t Et). }
    destruct (view_eq_dec sdec (vpi w) (vpi t)) as [E|E], (view_eq_dec rdec w t) as [E'|E'];
      try reflexivity.
    - exfalso; apply E', vpi_keys_inj; [congruence | exact E].
    - exfalso; apply E; rewrite E'; reflexivity.
  Qed.

  (** ** Where the keys of a reachable renamed state point *)
  Lemma env_ok (δ : RState) :
    SI name_eq Σ rtab δ -> ParentOK δ -> RootOK δ ->
    forall m f ln s, fibers δ m = Some f -> In (ln, s) (env (fcomp f)) -> KeyOK δ (s, ln).
  Proof.
    intros S PO RO.
    assert (G : forall L m f ln s, length (scope (fcomp f)) <= L -> fibers δ m = Some f ->
                  In (ln, s) (env (fcomp f)) -> KeyOK δ (s, ln)).
    { induction L as [|L IH]; intros m f ln s Hl Hm Hin;
        destruct (fparent f) as [q|] eqn:Hp;
        try (rewrite (RO m f Hm Hp) in Hin; destruct Hin).
      - destruct (PO m f q Hm Hp) as (fq & _ & (g & Es) & _); rewrite Es in Hl; cbn in Hl; lia.
      - destruct (PO m f q Hm Hp) as (fq & Hq & (g & Es) & Ee).
        rewrite Ee in Hin; unfold child_env in Hin; apply in_app_or in Hin as [Hin|Hin].
        + cbn [rekey_table xprivs] in Hin; rewrite map_map in Hin.
          apply in_map_iff in Hin as (y & E & _); injection E as <- <-.
          exact (keyok_own δ q fq y S Hq).
        + apply (IH q fq ln s); [rewrite Es in Hl; cbn in Hl; lia | exact Hq | exact Hin]. }
    intros m f ln s Hm Hin; exact (G _ m f ln s (le_n _) Hm Hin).
  Qed.

  Lemma assoc_some_in (e : @Env Name) y s : assoc name_eq y e = Some s -> In (y, s) e.
  Proof.
    induction e as [|[y' s'] e IH]; cbn; [discriminate|].
    unfold neqb; destruct (name_eq y y') as [<-|]; [intros [= <-]; left; reflexivity|].
    intros H; right; exact (IH H).
  Qed.

  Lemma assoc_map_fun {A} (eq : forall a b : A, {a = b} + {a <> b}) (F : A -> Scope) l y :
    assoc eq y (map (fun z => (z, F z)) l) = if existsb (neqb eq y) l then Some (F y) else None.
  Proof.
    induction l as [|z l IH]; [reflexivity|]; cbn [map assoc existsb].
    destruct (neqb eq y z) eqn:E; [|exact IH].
    unfold neqb in E; destruct (eq y z) as [<-|]; [reflexivity|discriminate].
  Qed.

  Lemma select_some (δ : RState) y s :
    select name_eq Σ rtab δ y = Some s -> exists m p, candidate name_eq Σ rtab δ y m = Some (s, p).
  Proof.
    unfold select; set (cs := candidates name_eq Σ rtab δ y).
    set (top := fold_right _ 0 cs).
    destruct (filter _ cs) as [|[s' p] [|]] eqn:F; try discriminate.
    intros [= <-].
    assert (Hin : In (s', p) cs).
    { assert (H : In (s', p) (filter (fun c => Nat.eqb (snd c) top) cs)) by (rewrite F; left; reflexivity).
      apply filter_In in H; tauto. }
    unfold cs, candidates in Hin.
    destruct (omap_In _ _ _ Hin) as (m & _ & Hm); exists m, p; exact Hm.
  Qed.

  Lemma candidate_shape (δ : RState) y m s p :
    candidate name_eq Σ rtab δ (PublicName y) m = Some (s, p) ->
    exists f, fibers δ m = Some f /\ scope (fcomp f) = s /\ In y (exports (source (base (fcomp f)))).
  Proof.
    unfold candidate; destruct (fibers δ m) as [f|]; [|discriminate].
    cbn [rekey_table xexports].
    rewrite (rekey_exports_keep_membership N_eq_dec C_eq_dec).
    destruct (nmem N_eq_dec y _) eqn:E; [|discriminate].
    destruct (visible Σ δ _); [|discriminate].
    intros [= <- _]; exists f; split; [reflexivity|]; split; [reflexivity|].
    exact (nmem_In N_eq_dec y _ E).
  Qed.

  Lemma keyok_exporter (δ : RState) y s :
    SI name_eq Σ rtab δ -> select name_eq Σ rtab δ (PublicName y) = Some s -> KeyOK δ (s, PublicName y).
  Proof.
    intros S Hs; destruct (select_some δ _ s Hs) as (m & p & Hc).
    destruct (candidate_shape δ y m s p Hc) as (f & Hm & <- & Ex).
    intros m' f' Hm' E; cbn [fst snd] in *.
    pose proof (si_uniq _ _ _ _ S m' m f' f Hm' Hm E) as ->.
    rewrite Hm in Hm'; injection Hm' as <-; cbn [original_name].
    rewrite (exported_own_name N_eq_dec Σ source_table _ _ Ex); reflexivity.
  Qed.

  (** Every dependency of a record whose selection is the current choice
      names a canonical key. *)
  Lemma deps_ok (δ : RState) m f (x : RX) :
    SI name_eq Σ rtab δ -> ParentOK δ -> RootOK δ -> fibers δ m = Some f ->
    base x = base (fcomp f) -> env x = env (fcomp f) ->
    all_selected name_eq Σ rtab δ (base x) = true -> sel x = choose name_eq Σ rtab δ (base x) ->
    forall k, In k (deps Σ (rprog' x)) -> KeyOK δ k.
  Proof.
    intros S PO RO Hm Eb Ee Ha Es k Hk.
    cbn [prog' deps] in Hk; apply in_map_iff in Hk as (d & <- & Hd).
    destruct d as [ln|ln]; cbn [dkey].
    - unfold assoc_or; destruct (assoc name_eq ln (env x)) as [s|] eqn:A.
      + rewrite Ee in A; exact (env_ok δ S PO RO m f ln s Hm (assoc_some_in _ _ _ A)).
      + apply keyok_vacant; intros m' f' Hm' E; exact (si_ne _ _ _ _ S m' f' Hm' E).
    - cbn [rekey_table xdeps] in Hd; apply in_map_iff in Hd as (d0 & Ed & Hd0).
      destruct d0 as [y|y]; cbn [rekey_dependency] in Ed; [discriminate|]; injection Ed as <-.
      assert (Hg : In (PublicName y) (globals Σ rtab (base x))).
      { rewrite (rekey_globals_are_public N_eq_dec Σ source_table source ancestry child slot).
        apply in_map; unfold globals; exact (In_omap _ _ _ y Hd0 eq_refl). }
      unfold all_selected in Ha; rewrite forallb_forall in Ha; specialize (Ha _ Hg).
      unfold selected in Ha; destruct (select name_eq Σ rtab δ (PublicName y)) as [s|] eqn:Hs; [|discriminate].
      rewrite Es; unfold choose, assoc_or; rewrite assoc_map_fun.
      assert (Hm' : existsb (neqb name_eq (PublicName y)) (globals Σ rtab (base x)) = true).
      { apply existsb_exists; exists (PublicName y); split; [exact Hg|].
        unfold neqb; destruct (name_eq _ _); [reflexivity | contradiction]. }
      rewrite Hm', Hs; exact (keyok_exporter δ y s S Hs).
  Qed.

  Lemma fresh_deps_ok (δ : RState) m f :
    SI name_eq Σ rtab δ -> ParentOK δ -> RootOK δ -> fibers δ m = Some f ->
    fresh name_eq Σ rtab δ f = true -> forall k, In k (deps Σ (rprog' (fcomp f))) -> KeyOK δ k.
  Proof.
    intros S PO RO Hm Fr; unfold fresh in Fr; apply andb_true_iff in Fr as [Ha Es].
    destruct (list_eq_dec _ _ _) as [E|]; [|discriminate].
    exact (deps_ok δ m f (fcomp f) S PO RO Hm eq_refl eq_refl Ha E).
  Qed.

  (** ** Selection *)
  Lemma visible_providers (γ : SState) (δ : RState) :
    R γ δ -> WF rdec Σ rprog' δ -> SI name_eq Σ rtab δ -> rekey_visible_providers N_eq_dec Σ source_table source γ δ.
  Proof.
    intros Rl W S; split; [symmetry; exact (r_next _ _ Rl)|].
    intros id; pose proof (r_fib _ _ Rl id) as F.
    destruct (fibers γ id) as [f1|], (fibers δ id) as [f2|] eqn:H2; cbn in F; try contradiction; [|exact I].
    destruct F as (Ec & _); rewrite Ec; cbn [psi base scope]; split; [reflexivity|]; split; [reflexivity|].
    intros name; rewrite <- (visible_R γ δ _ Rl W S (keyok_own δ id f2 name S H2)).
    unfold kpi; cbn [fst snd]; rewrite orig_own; reflexivity.
  Qed.

  Lemma select_R (γ : SState) (δ : RState) y :
    R γ δ -> WF rdec Σ rprog' δ -> SI name_eq Σ rtab δ ->
    select name_eq Σ rtab δ (PublicName y) = select N_eq_dec Σ source_table γ y /\
    tied name_eq Σ rtab δ (PublicName y) = tied N_eq_dec Σ source_table γ y.
  Proof.
    intros Rl W S; destruct (rekey_candidates_keep_selection N_eq_dec Σ source_table source ancestry child slot
                             C_eq_dec γ δ y (visible_providers γ δ Rl W S)) as (_ & E1 & E2); auto.
  Qed.

  Lemma all_selected_R (γ : SState) (δ : RState) a :
    R γ δ -> WF rdec Σ rprog' δ -> SI name_eq Σ rtab δ ->
    all_selected name_eq Σ rtab δ a = all_selected N_eq_dec Σ source_table γ (source a).
  Proof.
    intros Rl W S; unfold all_selected.
    rewrite (rekey_globals_are_public N_eq_dec Σ source_table source ancestry child slot).
    induction (globals Σ source_table (source a)) as [|y l IH]; [reflexivity|].
    cbn [map forallb]; rewrite IH; unfold selected; rewrite (proj1 (select_R γ δ y Rl W S)); reflexivity.
  Qed.

  Lemma choose_R (γ : SState) (δ : RState) a :
    R γ δ -> WF rdec Σ rprog' δ -> SI name_eq Σ rtab δ ->
    choose name_eq Σ rtab δ a = rekey_selection (choose N_eq_dec Σ source_table γ (source a)).
  Proof.
    intros Rl W S; exact (rekey_choice_keeps_global_selection N_eq_dec Σ source_table source ancestry child slot
                          C_eq_dec γ δ a (visible_providers γ δ Rl W S)).
  Qed.

  Lemma fresh_R (γ : SState) (δ : RState) f1 f2 :
    R γ δ -> WF rdec Σ rprog' δ -> SI name_eq Σ rtab δ -> fcomp f1 = psi (fcomp f2) -> PublicSel (sel (fcomp f2)) ->
    fresh N_eq_dec Σ source_table γ f1 = fresh name_eq Σ rtab δ f2.
  Proof.
    intros Rl W S Ec P; unfold fresh; rewrite Ec; cbn [psi base sel].
    rewrite <- (all_selected_R γ δ _ Rl W S); f_equal.
    rewrite (choose_R γ δ _ Rl W S).
    destruct (list_eq_dec _ (epi (sel (fcomp f2))) _) as [E|E],
             (list_eq_dec _ (sel (fcomp f2)) _) as [E'|E']; try reflexivity.
    - exfalso; apply E'; rewrite (public_sel_rekey _ P), E; reflexivity.
    - exfalso; apply E; rewrite E', epi_rekey_sel; reflexivity.
  Qed.

  (** ** Updates *)
  Lemma fset_eq {K' X : Type} (γ : @State K' Σ X) n f : fibers (set_fiber Σ γ n f) n = Some f.
  Proof. cbn; unfold fupd; rewrite Nat.eqb_refl; reflexivity. Qed.

  Lemma fset_ne {K' X : Type} (γ : @State K' Σ X) n f m : m <> n -> fibers (set_fiber Σ γ n f) m = fibers γ m.
  Proof. intros Ne; cbn; unfold fupd; apply Nat.eqb_neq in Ne; rewrite Ne; reflexivity. Qed.

  Lemma fadd_eq {K' X : Type} (γ : @State K' Σ X) n o :
    fibers (bump Σ (with_fibers Σ γ (fupd Σ (fibers γ) n o))) n = o.
  Proof. cbn; unfold fupd; rewrite Nat.eqb_refl; reflexivity. Qed.

  Lemma fadd_ne {K' X : Type} (γ : @State K' Σ X) n o m :
    m <> n -> fibers (bump Σ (with_fibers Σ γ (fupd Σ (fibers γ) n o))) m = fibers γ m.
  Proof. intros Ne; cbn; unfold fupd; apply Nat.eqb_neq in Ne; rewrite Ne; reflexivity. Qed.

  Lemma child_env_ext (x x' : RX) :
    base x' = base x -> scope x' = scope x -> env x' = env x -> child_env Σ rtab x' = child_env Σ rtab x.
  Proof. intros Eb Es Ee; unfold child_env; rewrite Eb, Es, Ee; reflexivity. Qed.

  Lemma scope_cons_neq (g : Seg) (s : Scope) : g :: s <> s.
  Proof. intros E; apply (f_equal (@length Seg)) in E; cbn in E; lia. Qed.

  Lemma fibr_mk f1 f2 l1 l2 :
    FibR f1 f2 -> LifeR (fcomp f2) l1 l2 ->
    FibR (mkFiber Σ (fcomp f1) (fparent f1) (disposed f1) l1) (mkFiber Σ (fcomp f2) (fparent f2) (disposed f2) l2).
  Proof. intros (Ec & Ep & Ed & _ & G) L; exact (conj Ec (conj Ep (conj Ed (conj L G)))). Qed.

  Lemma R_set (γ : SState) (δ : RState) n f2 f1' f2' :
    R γ δ -> fibers δ n = Some f2 -> FibR f1' f2' ->
    base (fcomp f2') = base (fcomp f2) -> scope (fcomp f2') = scope (fcomp f2) ->
    env (fcomp f2') = env (fcomp f2) -> fparent f2' = fparent f2 -> AccL (fcomp f2') (life f2') ->
    R (set_fiber Σ γ n f1') (set_fiber Σ δ n f2').
  Proof.
    intros Rl Hn FR Eb Es Ee Ep A; split.
    - exact (r_next _ _ Rl).
    - exact (r_oplog _ _ Rl).
    - exact (r_inilog _ _ Rl).
    - intros m; destruct (Nat.eq_dec m n) as [->|Ne].
      + rewrite !fset_eq; exact FR.
      + rewrite !(fset_ne _ _ _ _ Ne); exact (r_fib _ _ Rl m).
    - exact (r_bind1 _ _ Rl).
    - exact (r_bind2 _ _ Rl).
    - intros m fm q Hm Hq; destruct (Nat.eq_dec m n) as [->|Ne].
      + rewrite fset_eq in Hm; injection Hm as <-; rewrite Ep in Hq.
        destruct (r_parent _ _ Rl n f2 q Hn Hq) as (fq & Hfq & (g & Eg) & Ee').
        assert (Nq : q <> n).
        { intros ->; rewrite Hn in Hfq; injection Hfq as <-; exact (scope_cons_neq g _ (eq_sym Eg)). }
        exists fq; rewrite (fset_ne _ _ _ _ Nq); split; [exact Hfq|].
        rewrite Es, Ee; split; [exists g; exact Eg | exact Ee'].
      + rewrite (fset_ne _ _ _ _ Ne) in Hm.
        destruct (r_parent _ _ Rl m fm q Hm Hq) as (fq & Hfq & (g & Eg) & Ee').
        destruct (Nat.eq_dec q n) as [->|Nq].
        * rewrite Hn in Hfq; injection Hfq as <-; exists f2'; rewrite fset_eq; split; [reflexivity|].
          rewrite Es; split; [exists g; exact Eg|]; rewrite Ee'; symmetry; apply child_env_ext; assumption.
        * exists fq; rewrite (fset_ne _ _ _ _ Nq); split; [exact Hfq|]; split; [exists g; exact Eg | exact Ee'].
    - intros m fm Hm Hq; destruct (Nat.eq_dec m n) as [->|Ne].
      + rewrite fset_eq in Hm; injection Hm as <-; rewrite Ee; apply (r_root _ _ Rl n f2 Hn); rewrite <- Ep; exact Hq.
      + rewrite (fset_ne _ _ _ _ Ne) in Hm; exact (r_root _ _ Rl m fm Hm Hq).
    - intros m fm Hm; destruct (Nat.eq_dec m n) as [->|Ne].
      + rewrite fset_eq in Hm; injection Hm as <-; exact A.
      + rewrite (fset_ne _ _ _ _ Ne) in Hm; exact (r_acc _ _ Rl m fm Hm).
  Qed.

  Lemma R_life (γ : SState) (δ : RState) n f1 f2 l1 l2 :
    R γ δ -> fibers δ n = Some f2 -> FibR f1 f2 -> LifeR (fcomp f2) l1 l2 -> AccL (fcomp f2) l2 ->
    R (set_life Σ γ n f1 l1) (set_life Σ δ n f2 l2).
  Proof.
    intros Rl Hn FR L A; unfold set_life.
    apply (R_set γ δ n f2); try reflexivity; [exact Rl | exact Hn | exact (fibr_mk f1 f2 l1 l2 FR L) | exact A].
  Qed.

  Lemma R_bump (γ : SState) (δ : RState) : R γ δ -> R (bump Σ γ) (bump Σ δ).
  Proof.
    intros Rl; split; try exact (r_oplog _ _ Rl); try exact (r_inilog _ _ Rl); try exact (r_fib _ _ Rl);
      try exact (r_bind1 _ _ Rl); try exact (r_bind2 _ _ Rl); try exact (r_parent _ _ Rl);
      try exact (r_root _ _ Rl); try exact (r_acc _ _ Rl).
    cbn; f_equal; exact (r_next _ _ Rl).
  Qed.

  Lemma R_log_op (γ : SState) (δ : RState) t a : R γ δ -> R (log_op Σ γ t a) (log_op Σ δ t a).
  Proof.
    intros Rl; split; try exact (r_next _ _ Rl); try exact (r_inilog _ _ Rl); try exact (r_fib _ _ Rl);
      try exact (r_bind1 _ _ Rl); try exact (r_bind2 _ _ Rl); try exact (r_parent _ _ Rl);
      try exact (r_root _ _ Rl); try exact (r_acc _ _ Rl).
    cbn [log_op Calculus.oplog]; rewrite (r_oplog _ _ Rl); reflexivity.
  Qed.

  Lemma R_log_ini (γ : SState) (δ : RState) p st : R γ δ -> R (log_ini Σ γ p st) (log_ini Σ δ p st).
  Proof.
    intros Rl; split; try exact (r_next _ _ Rl); try exact (r_oplog _ _ Rl); try exact (r_fib _ _ Rl);
      try exact (r_bind1 _ _ Rl); try exact (r_bind2 _ _ Rl); try exact (r_parent _ _ Rl);
      try exact (r_root _ _ Rl); try exact (r_acc _ _ Rl).
    cbn [log_ini Calculus.inilog]; rewrite (r_inilog _ _ Rl); reflexivity.
  Qed.

  Lemma R_bupd (γ : SState) (δ : RState) k o :
    R γ δ -> WF rdec Σ rprog' δ -> SI name_eq Σ rtab δ -> KeyOK δ k ->
    R (with_binds Σ γ (bupd sdec Σ (binds γ) (kpi k) o)) (with_binds Σ δ (bupd rdec Σ (binds δ) k o)).
  Proof.
    intros Rl W S K; split; try exact (r_next _ _ Rl); try exact (r_oplog _ _ Rl);
      try exact (r_inilog _ _ Rl); try exact (r_fib _ _ Rl); try exact (r_parent _ _ Rl);
      try exact (r_root _ _ Rl); try exact (r_acc _ _ Rl).
    - intros k' b; cbn [with_binds Calculus.binds]; unfold bupd, keqb.
      destruct (rdec k' k) as [->|Ne].
      + destruct (sdec (kpi k) (kpi k)) as [_|Cn]; [auto | contradiction].
      + intros Hb; destruct (sdec (kpi k') (kpi k)) as [E|_].
        * exfalso; exact (Ne (bound_inj δ k k' b W S K Hb E)).
        * exact (r_bind1 _ _ Rl k' b Hb).
    - intros k1 b; cbn [with_binds Calculus.binds]; unfold bupd, keqb.
      destruct (sdec k1 (kpi k)) as [->|Ne].
      + intros Ho; exists k; split; [reflexivity|]; destruct (rdec k k) as [_|Cn]; [exact Ho | contradiction].
      + intros Hb; destruct (r_bind2 _ _ Rl k1 b Hb) as (k' & <- & Hb').
        exists k'; split; [reflexivity|]; destruct (rdec k' k) as [->|_]; [contradiction | exact Hb'].
  Qed.

  Lemma R_add (γ : SState) (δ : RState) f1 f2 :
    R γ δ -> (forall q fq, fibers δ q = Some fq -> q < next δ) -> FibR f1 f2 ->
    (match fparent f2 with
     | None => env (fcomp f2) = []
     | Some q => exists fq, fibers δ q = Some fq /\ (exists g, scope (fcomp f2) = g :: scope (fcomp fq)) /\
                            env (fcomp f2) = child_env Σ rtab (fcomp fq)
     end) ->
    AccL (fcomp f2) (life f2) ->
    R (bump Σ (with_fibers Σ γ (fupd Σ (fibers γ) (next γ) (Some f1))))
      (bump Σ (with_fibers Σ δ (fupd Σ (fibers δ) (next δ) (Some f2)))).
  Proof.
    intros Rl HN FR PO A; rewrite (r_next _ _ Rl); split.
    - cbn; f_equal; exact (r_next _ _ Rl).
    - exact (r_oplog _ _ Rl).
    - exact (r_inilog _ _ Rl).
    - intros m; destruct (Nat.eq_dec m (next δ)) as [->|Ne].
      + rewrite !fadd_eq; exact FR.
      + rewrite !(fadd_ne _ _ _ _ Ne); exact (r_fib _ _ Rl m).
    - exact (r_bind1 _ _ Rl).
    - exact (r_bind2 _ _ Rl).
    - intros m fm q Hm Hq; destruct (Nat.eq_dec m (next δ)) as [->|Ne].
      + rewrite fadd_eq in Hm; injection Hm as <-; rewrite Hq in PO.
        destruct PO as (fq & Hfq & Eg & Ee); exists fq.
        assert (Nq : q <> next δ) by (pose proof (HN q fq Hfq); lia).
        rewrite (fadd_ne _ _ _ _ Nq); auto.
      + rewrite (fadd_ne _ _ _ _ Ne) in Hm.
        destruct (r_parent _ _ Rl m fm q Hm Hq) as (fq & Hfq & Eg & Ee); exists fq.
        assert (Nq : q <> next δ) by (pose proof (HN q fq Hfq); lia).
        rewrite (fadd_ne _ _ _ _ Nq); auto.
    - intros m fm Hm Hq; destruct (Nat.eq_dec m (next δ)) as [->|Ne].
      + rewrite fadd_eq in Hm; injection Hm as <-; rewrite Hq in PO; exact PO.
      + rewrite (fadd_ne _ _ _ _ Ne) in Hm; exact (r_root _ _ Rl m fm Hm Hq).
    - intros m fm Hm; destruct (Nat.eq_dec m (next δ)) as [->|Ne].
      + rewrite fadd_eq in Hm; injection Hm as <-; exact A.
      + rewrite (fadd_ne _ _ _ _ Ne) in Hm; exact (r_acc _ _ Rl m fm Hm).
  Qed.

  Lemma R_remove (γ : SState) (δ : RState) n :
    R γ δ -> (forall m fm, fibers δ m = Some fm -> fparent fm <> Some n) ->
    R (with_fibers Σ γ (fupd Σ (fibers γ) n None)) (with_fibers Σ δ (fupd Σ (fibers δ) n None)).
  Proof.
    intros Rl NC.
    assert (Fe : forall {K' X : Type} (γ0 : @State K' Σ X) m,
               fibers (with_fibers Σ γ0 (fupd Σ (fibers γ0) n None)) m = if Nat.eqb m n then None else fibers γ0 m)
      by reflexivity.
    split; try exact (r_next _ _ Rl); try exact (r_oplog _ _ Rl); try exact (r_inilog _ _ Rl);
      try exact (r_bind1 _ _ Rl); try exact (r_bind2 _ _ Rl).
    - intros m; rewrite !Fe; destruct (Nat.eqb m n); [exact I | exact (r_fib _ _ Rl m)].
    - intros m fm q Hm Hq; rewrite Fe in Hm; destruct (Nat.eqb_spec m n) as [_|Ne]; [discriminate|].
      destruct (r_parent _ _ Rl m fm q Hm Hq) as (fq & Hfq & Eg & Ee); exists fq; rewrite Fe.
      destruct (Nat.eqb_spec q n) as [->|_]; [exfalso; exact (NC m fm Hm Hq) | auto].
    - intros m fm Hm Hq; rewrite Fe in Hm; destruct (Nat.eqb m n); [discriminate | exact (r_root _ _ Rl m fm Hm Hq)].
    - intros m fm Hm; rewrite Fe in Hm; destruct (Nat.eqb m n); [discriminate | exact (r_acc _ _ Rl m fm Hm)].
  Qed.

  (** ** The simulation, rule by rule *)
  Definition OptR (o1 : option SState) (o2 : option RState) : Prop :=
    match o1, o2 with
    | None, None => True
    | Some g, Some d => R g d
    | _, _ => False
    end.

  Lemma accl_same x acc w z : AccL x (Unloading Σ acc w z) <-> AccL x (Active Σ acc w).
  Proof. split; intros A k p t g H; exact (A k p t g H). Qed.

  Lemma accl_cons x l l' :
    acc_of Σ l' = tl (acc_of Σ l) -> view_of Σ l' = view_of Σ l -> AccL x l -> AccL x l'.
  Proof.
    intros Ea Ev A k p t g H; rewrite Ev; apply (A k p t g).
    rewrite Ea in H; destruct (acc_of Σ l); [destruct H | right; exact H].
  Qed.

  Lemma accl_eq x l l' :
    acc_of Σ l' = acc_of Σ l -> view_of Σ l' = view_of Σ l -> AccL x l -> AccL x l'.
  Proof. intros Ea Ev A k p t g H; rewrite Ev; apply (A k p t g); rewrite <- Ea; exact H. Qed.

  Lemma sim_dispose (γ : SState) (δ : RState) n :
    Bundle γ δ -> OptR (skstep γ (ODispose n)) (rkstep δ (mapl (ODispose n))).
  Proof.
    intros (Wg & Sg & Wd & Sd & Rl); cbn [mapl kstep klab Calculus.step].
    pose proof (r_fib _ _ Rl n) as F.
    destruct (fibers γ n) as [f1|] eqn:H1, (fibers δ n) as [f2|] eqn:H2; cbn in F; try contradiction;
      cbn [OptR]; [|exact I].
    apply (R_set γ δ n f2); try reflexivity; [exact Rl | exact H2 | | exact (r_acc _ _ Rl n f2 H2)].
    destruct F as (Ec & Ep & _ & L & G); exact (conj Ec (conj Ep (conj eq_refl (conj L G)))).
  Qed.

  Lemma sim_reset (γ : SState) (δ : RState) n :
    Bundle γ δ -> OptR (skstep γ (OReset n)) (rkstep δ (mapl (OReset n))).
  Proof.
    intros (Wg & Sg & Wd & Sd & Rl); cbn [mapl kstep klab Calculus.step].
    pose proof (r_fib _ _ Rl n) as F.
    destruct (fibers γ n) as [f1|] eqn:H1, (fibers δ n) as [f2|] eqn:H2; cbn in F; try contradiction;
      cbn [OptR]; [|exact I].
    pose proof F as (_ & _ & _ & L & _).
    destruct (life f1) as [z1|P1 acc1 w1|acc1 w1|acc1 w1 z1] eqn:L1,
             (life f2) as [z2|P2 acc2 w2|acc2 w2|acc2 w2 z2] eqn:L2; cbn in L; try contradiction;
      cbn beta iota delta [OptR]; try exact I.
    subst z2; destruct z1; cbn beta iota delta [OptR]; [|exact I].
    apply (R_life γ δ n f1 f2); auto; [reflexivity | intros k p t g []].
  Qed.

  Lemma sim_restart (γ : SState) (δ : RState) n :
    Bundle γ δ -> OptR (skstep γ (ORestart n)) (rkstep δ (mapl (ORestart n))).
  Proof.
    intros (Wg & Sg & Wd & Sd & Rl); cbn [mapl kstep klab Calculus.step].
    pose proof (r_fib _ _ Rl n) as F.
    destruct (fibers γ n) as [f1|] eqn:H1, (fibers δ n) as [f2|] eqn:H2; cbn in F; try contradiction;
      cbn [OptR]; [|exact I].
    pose proof F as (_ & _ & Ed & L & _); rewrite Ed.
    destruct (disposed f2); cbn [OptR]; [exact I|].
    pose proof (r_acc _ _ Rl n f2 H2) as A.
    destruct (life f1) as [z1|P1 acc1 w1|acc1 w1|acc1 w1 z1] eqn:L1,
             (life f2) as [z2|P2 acc2 w2|acc2 w2|acc2 w2 z2] eqn:L2; cbn in L; try contradiction;
      cbn beta iota delta [OptR]; try exact I;
      (apply (R_life γ δ n f1 f2); [exact Rl | exact H2 | exact F | cbn; tauto | exact (accl_eq _ _ _ eq_refl eq_refl A)]).
  Qed.

  Lemma sim_unloaded (γ : SState) (δ : RState) n :
    Bundle γ δ -> OptR (skstep γ (LUnloaded n)) (rkstep δ (mapl (LUnloaded n))).
  Proof.
    intros (Wg & Sg & Wd & Sd & Rl); cbn [mapl kstep klab Calculus.step].
    pose proof (r_fib _ _ Rl n) as F.
    destruct (fibers γ n) as [f1|] eqn:H1, (fibers δ n) as [f2|] eqn:H2; cbn in F; try contradiction;
      cbn [OptR]; [|exact I].
    pose proof F as (_ & _ & _ & L & _).
    destruct (life f1) as [z1|P1 acc1 w1|acc1 w1|acc1 w1 z1] eqn:L1,
             (life f2) as [z2|P2 acc2 w2|acc2 w2|acc2 w2 z2] eqn:L2; cbn in L; try contradiction;
      cbn beta iota delta [OptR]; try exact I.
    destruct L as (-> & -> & ->); destruct acc2; cbn [map]; cbn beta iota delta [OptR]; [|exact I].
    apply (R_life γ δ n f1 f2); auto; [reflexivity | intros k p t g []].
  Qed.

  Lemma existsb_ext' {A} (g g' : A -> bool) l : (forall a, g a = g' a) -> existsb g l = existsb g' l.
  Proof. intros E; induction l as [|a l IH]; cbn; [reflexivity|]; rewrite E, IH; reflexivity. Qed.

  Lemma resolves_R (γ : SState) (δ : RState) m p : R γ δ -> resolves Σ γ m p = resolves Σ δ m p.
  Proof.
    intros Rl; unfold resolves; pose proof (r_fib _ _ Rl m) as F.
    destruct (fibers γ m) as [f1|], (fibers δ m) as [f2|]; cbn in F; try contradiction; [|reflexivity].
    destruct F as (_ & _ & _ & L & _); destruct (lifeR_props _ _ _ L) as (_ & Ei & Ev & _).
    rewrite Ei, Ev; f_equal; unfold vpi.
    generalize (view_of Σ (life f2)) as l; clear Ev; intros l.
    induction l as [|kp l IH]; cbn; [reflexivity|]; rewrite IH; reflexivity.
  Qed.

  Lemma relied_R (γ : SState) (δ : RState) n p : R γ δ -> relied Σ γ n p = relied Σ δ n p.
  Proof.
    intros Rl; unfold relied, names; rewrite (r_next _ _ Rl).
    apply existsb_ext'; intros m; rewrite (resolves_R γ δ m p Rl); reflexivity.
  Qed.

  Lemma held_R (γ : SState) (δ : RState) n acc : R γ δ -> held Σ γ n (map upi acc) = held Σ δ n acc.
  Proof.
    intros Rl; unfold held; induction acc as [|u acc IH]; [reflexivity|].
    cbn [map existsb]; rewrite IH; destruct u; cbn [upi]; try reflexivity.
    rewrite (relied_R γ δ n pid Rl); reflexivity.
  Qed.

  Lemma has_child_R (γ : SState) (δ : RState) n : R γ δ -> has_child Σ γ n = has_child Σ δ n.
  Proof.
    intros Rl; unfold has_child, names; rewrite (r_next _ _ Rl).
    apply existsb_ext'; intros m; pose proof (r_fib _ _ Rl m) as F.
    destruct (fibers γ m) as [f1|], (fibers δ m) as [f2|]; cbn in F; try contradiction; [|reflexivity].
    destruct F as (_ & Ep & _); rewrite Ep; reflexivity.
  Qed.

  Lemma has_child_false (δ : RState) n :
    WF rdec Σ rprog' δ -> has_child Σ δ n = false -> forall m fm, fibers δ m = Some fm -> fparent fm <> Some n.
  Proof.
    intros W E m fm Hm Hp; apply Bool.not_true_iff_false in E; apply E, existsb_exists.
    exists m; split; [apply in_seq; pose proof (wf_names _ _ _ _ W m fm Hm); lia|].
    rewrite Hm, Hp, Nat.eqb_refl; reflexivity.
  Qed.

  Lemma accl_keyok (δ : RState) m f l k p t g :
    WF rdec Σ rprog' δ -> SI name_eq Σ rtab δ -> fibers δ m = Some f -> life f = l ->
    AccL (fcomp f) l -> In (UOp Σ k p t g) (acc_of Σ l) -> KeyOK δ k.
  Proof.
    intros W S Hm El A H; destruct (A k p t g H) as [Hv|(Es & En)].
    - apply in_map_iff in Hv as ([k' p'] & <- & Hv); cbn [fst].
      rewrite <- El in Hv; destruct (wf_view _ _ _ _ W m f k' p' Hm Hv) as (b & Hb & _).
      exact (proj1 (bound_keyok δ k' b W S Hb)).
    - destruct k as [s nm]; cbn [fst snd] in Es, En; subst s; rewrite En.
      exact (keyok_own δ m f _ S Hm).
  Qed.

  Lemma sim_undo (γ : SState) (δ : RState) n :
    Bundle γ δ -> OptR (skstep γ (LUndo n)) (rkstep δ (mapl (LUndo n))).
  Proof.
    intros (Wg & Sg & Wd & Sd & Rl); cbn [mapl kstep klab Calculus.step].
    pose proof (r_fib _ _ Rl n) as F.
    destruct (fibers γ n) as [f1|] eqn:H1, (fibers δ n) as [f2|] eqn:H2; cbn in F; try contradiction;
      cbn [OptR]; [|exact I].
    pose proof F as (_ & _ & _ & L & _).
    pose proof (r_acc _ _ Rl n f2 H2) as A.
    destruct (life f1) as [z1|P1 acc1 w1|acc1 w1|acc1 w1 z1] eqn:L1,
             (life f2) as [z2|P2 acc2 w2|acc2 w2|acc2 w2 z2] eqn:L2; cbn in L; try contradiction;
      cbn beta iota delta [OptR]; try exact I.
    destruct L as (-> & -> & ->); destruct acc2 as [|u acc2]; cbn [map]; cbn beta iota delta [OptR]; [exact I|].
    change (upi u :: map upi acc2) with (map upi (u :: acc2)); rewrite (held_R γ δ n _ Rl).
    destruct (held Σ δ n (u :: acc2)); cbn beta iota delta [OptR]; [exact I|].
    assert (AT : AccL (fcomp f2) (Unloading Σ acc2 w2 z2)) by exact (accl_cons (fcomp f2) (Unloading Σ (u :: acc2) w2 z2) (Unloading Σ acc2 w2 z2) eq_refl eq_refl A).
    assert (LT : LifeR (fcomp f2) (Unloading Σ (map upi acc2) (vpi w2) z2) (Unloading Σ acc2 w2 z2))
      by (cbn; tauto).
    destruct u as [k p t g|k p|m]; cbn [upi undo_step].
    - assert (K : KeyOK δ k) by exact (accl_keyok δ n f2 _ k p t g Wd Sd H2 L2 A (or_introl eq_refl)).
      rewrite (binds_R γ δ k Rl Wd Sd K).
      destruct (binds δ k) as [b|]; cbn beta iota delta [OptR].
      + destruct (Nat.eqb (pid Σ b) p); cbn beta iota delta [OptR].
        * apply (R_life _ _ n f1 f2); [apply (R_bupd γ δ k _ Rl Wd Sd K) | exact H2 | exact F | exact LT | exact AT].
        * apply (R_life _ _ n f1 f2); [exact Rl | exact H2 | exact F | exact LT | exact AT].
      + apply (R_life _ _ n f1 f2); [exact Rl | exact H2 | exact F | exact LT | exact AT].
    - rewrite (relied_R γ δ n p Rl); destruct (relied Σ δ n p); cbn beta iota delta [OptR]; [exact I|].
      assert (K : KeyOK δ k).
      { assert (Hu : In (UProv Σ k p) (acc_of Σ (life f2))) by (rewrite L2; left; reflexivity).
        destruct (wf_uprov _ _ _ _ Wd n f2 k p H2 Hu) as (b & Hb & _).
        exact (proj1 (bound_keyok δ k b Wd Sd Hb)). }
      rewrite (binds_R γ δ k Rl Wd Sd K).
      destruct (binds δ k) as [b|]; cbn beta iota delta [OptR].
      + destruct (Nat.eqb (pid Σ b) p); cbn beta iota delta [OptR].
        * apply (R_life _ _ n f1 f2); [apply (R_bupd γ δ k _ Rl Wd Sd K) | exact H2 | exact F | exact LT | exact AT].
        * apply (R_life _ _ n f1 f2); [exact Rl | exact H2 | exact F | exact LT | exact AT].
      + apply (R_life _ _ n f1 f2); [exact Rl | exact H2 | exact F | exact LT | exact AT].
    - pose proof (r_fib _ _ Rl m) as G.
      destruct (fibers γ m), (fibers δ m); cbn in G; try contradiction; cbn beta iota delta [OptR]; [exact I|].
      apply (R_life _ _ n f1 f2); [exact Rl | exact H2 | exact F | exact LT | exact AT].
  Qed.

  Lemma sim_retire (γ : SState) (δ : RState) n :
    Bundle γ δ -> OptR (skstep γ (LRetireChild n)) (rkstep δ (mapl (LRetireChild n))).
  Proof.
    intros (Wg & Sg & Wd & Sd & Rl); cbn [mapl kstep klab Calculus.step].
    pose proof (r_fib _ _ Rl n) as F.
    destruct (fibers γ n) as [f1|] eqn:H1, (fibers δ n) as [f2|] eqn:H2; cbn in F; try contradiction;
      cbn [OptR]; [|exact I].
    pose proof F as (_ & _ & _ & L & _).
    destruct (life f1) as [z1|P1 acc1 w1|acc1 w1|acc1 w1 z1] eqn:L1,
             (life f2) as [z2|P2 acc2 w2|acc2 w2|acc2 w2 z2] eqn:L2; cbn in L; try contradiction;
      cbn beta iota delta [OptR]; try exact I.
    destruct L as (-> & -> & ->); destruct acc2 as [|u acc2]; cbn [map]; cbn beta iota delta [OptR]; [exact I|].
    destruct u as [k p t g|k p|m]; cbn [upi]; cbn beta iota delta [OptR]; try exact I.
    pose proof (r_fib _ _ Rl m) as G.
    destruct (fibers γ m) as [g1|] eqn:G1, (fibers δ m) as [g2|] eqn:G2; cbn in G; try contradiction;
      cbn beta iota delta [OptR]; [|exact I].
    change (USpawn Σ m :: map upi acc2) with (map upi (USpawn Σ m :: acc2)); rewrite (held_R γ δ n _ Rl).
    pose proof G as (_ & _ & Edg & _ & _); rewrite Edg.
    destruct (held Σ δ n (USpawn Σ m :: acc2) || disposed g2); cbn beta iota delta [OptR]; [exact I|].
    apply (R_set γ δ m g2); try reflexivity; [exact Rl | exact G2 | | exact (r_acc _ _ Rl m g2 G2)].
    destruct G as (Ec & Ep & _ & Lg & Gg); exact (conj Ec (conj Ep (conj eq_refl (conj Lg Gg)))).
  Qed.

  Lemma sim_remove (γ : SState) (δ : RState) n :
    Bundle γ δ -> OptR (skstep γ (LRemove n)) (rkstep δ (mapl (LRemove n))).
  Proof.
    intros (Wg & Sg & Wd & Sd & Rl); cbn [mapl kstep klab Calculus.step].
    pose proof (r_fib _ _ Rl n) as F.
    destruct (fibers γ n) as [f1|] eqn:H1, (fibers δ n) as [f2|] eqn:H2; cbn in F; try contradiction;
      cbn [OptR]; [|exact I].
    pose proof F as (_ & _ & Ed & L & _).
    destruct (life f1) as [z1|P1 acc1 w1|acc1 w1|acc1 w1 z1] eqn:L1,
             (life f2) as [z2|P2 acc2 w2|acc2 w2|acc2 w2 z2] eqn:L2; cbn in L; try contradiction;
      cbn beta iota delta [OptR]; try exact I.
    rewrite Ed, (has_child_R γ δ n Rl).
    destruct (disposed f2 && negb (has_child Σ δ n)) eqn:E; cbn beta iota delta [OptR]; [|exact I].
    apply (R_remove γ δ n Rl).
    apply andb_true_iff in E as [_ E]; apply negb_true_iff in E; exact (has_child_false δ n Wd E).
  Qed.

  (** ** Keys addressed by a loading fiber *)
  Lemma kmem_iff {K' : Type} (d : forall a b : K', {a = b} + {a <> b}) k l : kmem d k l = true <-> In k l.
  Proof.
    unfold kmem, keqb; rewrite existsb_exists; split.
    - intros (k' & H & E); destruct (d k k') as [->|]; [exact H | discriminate].
    - intros H; exists k; split; [exact H|]; destruct (d k k) as [_|Cn]; [reflexivity | contradiction].
  Qed.

  Lemma kmem_inj (k : RK) (l : list RK) :
    (forall k', In k' l -> kpi k' = kpi k -> k' = k) -> kmem sdec (kpi k) (map kpi l) = kmem rdec k l.
  Proof.
    intros Inj; destruct (kmem rdec k l) eqn:E.
    - apply kmem_iff; apply kmem_iff in E; apply in_map; exact E.
    - apply Bool.not_true_iff_false; intros H; apply kmem_iff in H; apply in_map_iff in H as (k' & Ek & Hk).
      rewrite (Inj k' Hk Ek) in Hk; apply (kmem_iff rdec) in Hk; congruence.
  Qed.

  Lemma lookup_inj (k : RK) (w : @View RK) :
    (forall k', In k' (map fst w) -> kpi k' = kpi k -> k' = k) ->
    lookup_view sdec (kpi k) (vpi w) = lookup_view rdec k w.
  Proof.
    unfold vpi; induction w as [|[k' p] w IH]; intros Inj; [reflexivity|]; cbn [map lookup_view fst snd]; unfold keqb.
    destruct (rdec k k') as [<-|Ne].
    - destruct (sdec (kpi k) (kpi k)) as [_|Cn]; [reflexivity | contradiction].
    - destruct (sdec (kpi k) (kpi k')) as [E|_].
      + exfalso; apply Ne; symmetry; apply Inj; [left; reflexivity | symmetry; exact E].
      + apply IH; intros k'' H; apply Inj; right; exact H.
  Qed.

  Lemma neqb_refl_name (a : Name) : neqb name_eq a a = true.
  Proof. unfold neqb; destruct (name_eq a a); [reflexivity | contradiction]. Qed.

  Lemma keyof_cases (x : RX) y :
    In (keyof name_eq Σ rtab x (operation_name N_eq_dec Σ source_table source ancestry (base x) y))
       (deps Σ (rprog' x)) \/
    keyof name_eq Σ rtab x (operation_name N_eq_dec Σ source_table source ancestry (base x) y) =
      (scope x, own (source (base x)) y).
  Proof.
    unfold keyof.
    destruct (find _ (xdeps Σ (rtab (base x)))) as [d|] eqn:Fd.
    - left; apply find_some in Fd as [Hd _]; cbn [prog' deps]; apply in_map; exact Hd.
    - right; unfold operation_name in *.
      destruct (find _ (xdeps Σ (source_table (source (base x))))) as [dep|] eqn:Fs; [|reflexivity].
      exfalso; apply find_some in Fs as [Hs _].
      assert (Hr : In (rekey_dependency N_eq_dec Σ source_table (ancestry (base x)) dep) (xdeps Σ (rtab (base x)))).
      { cbn [rekey_table xdeps]; apply in_map; exact Hs. }
      pose proof (find_none _ _ Fd _ Hr) as E; cbn beta in E; rewrite neqb_refl_name in E; discriminate.
  Qed.

  Lemma keyof_ok (δ : RState) n f y :
    WF rdec Σ rprog' δ -> SI name_eq Σ rtab δ -> fibers δ n = Some f -> is_installed Σ (life f) = true ->
    KeyOK δ (keyof name_eq Σ rtab (fcomp f) (operation_name N_eq_dec Σ source_table source ancestry (base (fcomp f)) y)).
  Proof.
    intros W S Hn I; destruct (keyof_cases (fcomp f) y) as [Hd|E].
    - assert (Vk : map fst (view_of Σ (life f)) = deps Σ (rprog' (fcomp f))) by exact (wf_view_keys _ _ _ _ W n f Hn I).
      rewrite <- Vk in Hd; apply in_map_iff in Hd as ([k' p] & Ek & Hv); cbn [fst] in Ek.
      destruct (wf_view _ _ _ _ W n f k' p Hn Hv) as (b & Hb & _); rewrite <- Ek.
      exact (proj1 (bound_keyok δ k' b W S Hb)).
    - rewrite E; exact (keyok_own δ n f y S Hn).
  Qed.

  Lemma provs_inj (x : RX) y :
    forall k', In k' (provs Σ (rprog' x)) -> kpi k' = kpi (scope x, own (source (base x)) y) ->
               k' = (scope x, own (source (base x)) y).
  Proof.
    intros k' Hk E; destruct (rprovs_own x k' Hk) as (z & -> & _).
    unfold kpi in E; cbn [fst snd] in E; rewrite !orig_own in E; injection E as ->; reflexivity.
  Qed.

  Lemma accl_push x l l' u :
    AccL x l -> acc_of Σ l' = u :: acc_of Σ l -> view_of Σ l' = view_of Σ l ->
    (forall k p t g, u <> UOp Σ k p t g) -> AccL x l'.
  Proof.
    intros A Ea Ev Nu k p t g H; rewrite Ea in H; rewrite Ev.
    destruct H as [E|H]; [exfalso; exact (Nu k p t g E) | exact (A k p t g H)].
  Qed.

  Lemma accl_op x l l' k p t g :
    AccL x l -> (In k (map fst (view_of Σ l)) \/ exists y, k = (scope x, own (source (base x)) y)) ->
    acc_of Σ l' = UOp Σ k p t g :: acc_of Σ l -> view_of Σ l' = view_of Σ l -> AccL x l'.
  Proof.
    intros A Hk Ea Ev k' p' t' g' H; rewrite Ea in H; rewrite Ev.
    destruct H as [E|H]; [|exact (A k' p' t' g' H)].
    injection E as <- _ _ _; destruct Hk as [Hk|(y & ->)]; [left; exact Hk|].
    right; cbn [fst snd]; rewrite orig_own; split; reflexivity.
  Qed.

  Lemma lifeR_x x x' l1 l2 :
    (forall P acc w, l2 <> Loading Σ P acc w) -> LifeR x l1 l2 -> LifeR x' l1 l2.
  Proof.
    intros NL H; destruct l1, l2; cbn in *; try exact H; try contradiction; exfalso; exact (NL _ _ _ eq_refl).
  Qed.

  Lemma keyok_set (δ : RState) n f f' k :
    fibers δ n = Some f -> base (fcomp f') = base (fcomp f) -> scope (fcomp f') = scope (fcomp f) ->
    KeyOK δ k -> KeyOK (set_fiber Σ δ n f') k.
  Proof.
    intros Hn Eb Es K m fm Hm E; destruct (Nat.eq_dec m n) as [->|Ne].
    - rewrite fset_eq in Hm; injection Hm as <-; rewrite Eb; rewrite Es in E; exact (K n f Hn E).
    - rewrite (fset_ne _ _ _ _ Ne) in Hm; exact (K m fm Hm E).
  Qed.

  (** Conflicts never arise for a spawn or a reaction ([ScopedSafety]). *)
  Lemma spawn_free {N' C' : Type} (nd : forall a b : N', {a = b} + {a <> b}) (tab : C' -> @XComponent N' Σ C')
      (γ0 : @State (@Key N') Σ (@XC N' C')) n f x j b Q acc w :
    SI nd Σ tab γ0 -> fibers γ0 n = Some f -> life f = Loading Σ (Scoped.lift nd Σ tab x j (PSpawn b Q)) acc w ->
    fcomp f = x -> conflict (key_eq_dec nd) Σ (prog' nd Σ tab) γ0 (Scoped.child nd Σ tab x (Sp j) b) = false.
  Proof.
    intros S Hn L Ex; destruct (si_load nd Σ tab γ0 S n f Hn _ acc w L) as (j' & Q' & EP & K).
    rewrite Ex in EP, K; destruct Q' as [| | | |b' Q'']; cbn [Scoped.lift] in EP; try discriminate.
    injection EP; intros; subst.
    apply (conflict_scope nd Σ tab); intros m fm Hm E; cbn [Scoped.child scope] in E.
    pose proof (K m fm _ Hm E); lia.
  Qed.

  Lemma react_free {N' C' : Type} (nd : forall a b : N', {a = b} + {a <> b}) (tab : C' -> @XComponent N' Σ C')
      (γ0 : @State (@Key N') Σ (@XC N' C')) n f x i c :
    SI nd Σ tab γ0 -> fibers γ0 n = Some f -> scope x = scope (fcomp f) ->
    conflict (key_eq_dec nd) Σ (prog' nd Σ tab) (set_fiber Σ γ0 n (mkFiber Σ x (fparent f) (disposed f) (life f)))
             (Scoped.child nd Σ tab x (Re i (next γ0)) c) = false.
  Proof.
    intros S Hn Es; apply (conflict_scope nd Σ tab); intros m fm Hm E; cbn [Scoped.child scope] in E.
    assert (B : exists m0 fm0, fibers γ0 m0 = Some fm0 /\ scope (fcomp fm0) = scope (fcomp fm)).
    { destruct (Nat.eq_dec m n) as [->|Ne].
      - rewrite fset_eq in Hm; injection Hm as <-; exists n, f; split; [exact Hn | cbn; symmetry; exact Es].
      - rewrite (fset_ne _ _ _ _ Ne) in Hm; exists m, fm; auto. }
    destruct B as (m0 & fm0 & H0 & E0); pose proof (si_bound nd Σ tab γ0 S m0 fm0 H0 (Re i (next γ0))) as B.
    rewrite E0, E in B; cbn in B; specialize (B (or_introl eq_refl)); lia.
  Qed.

  Lemma taken_R (γ : SState) (δ : RState) i : R γ δ -> taken Σ γ i = taken Σ δ i.
  Proof.
    intros Rl; unfold taken, names; rewrite (r_next _ _ Rl).
    apply existsb_ext'; intros m; pose proof (r_fib _ _ Rl m) as F.
    destruct (fibers γ m) as [f1|], (fibers δ m) as [f2|]; cbn in F; try contradiction; [|reflexivity].
    destruct F as (Ec & _); rewrite Ec; reflexivity.
  Qed.

  (** ** Beginning *)
  Lemma begin_R (γ : SState) (δ : RState) n f1 f2 :
    R γ δ -> WF rdec Σ rprog' δ -> SI name_eq Σ rtab δ ->
    fibers γ n = Some f1 -> fibers δ n = Some f2 -> FibR f1 f2 ->
    life f1 = Inactive Σ None -> life f2 = Inactive Σ None ->
    (forall k, In k (deps Σ (rprog' (fcomp f2))) -> KeyOK δ k) ->
    OptR (sstep γ (LBegin n)) (rstep δ (LBegin n)).
  Proof.
    intros Rl W S H1 H2 F L1 L2 K; cbn [Calculus.step]; rewrite H1, H2, L1, L2.
    rewrite (target_R γ δ n f2 Rl W S H2 K).
    destruct (target Σ rprog' δ n) as [w|]; cbn [option_map OptR]; [|exact I].
    apply (R_life γ δ n f1 f2); [exact Rl | exact H2 | exact F | | intros k p t g []].
    pose proof F as (Ec & _); rewrite Ec; cbn [LifeR]; split; [|split; reflexivity].
    exists 0, (xbody Σ (source_table (source (base (fcomp f2))))); split; [reflexivity|]; split; [reflexivity|].
    intros b Hb; left; exact Hb.
  Qed.

  Lemma fibr_recomp (γ : SState) (δ : RState) f1 f2 :
    R γ δ -> WF rdec Σ rprog' δ -> SI name_eq Σ rtab δ -> FibR f1 f2 ->
    (forall P acc w, life f2 <> Loading Σ P acc w) ->
    FibR (mkFiber Σ (mkXC (base (fcomp f1)) (scope (fcomp f1)) (env (fcomp f1))
                          (choose N_eq_dec Σ source_table γ (base (fcomp f1))) (tick (fcomp f1)))
                  (fparent f1) (disposed f1) (life f1))
         (mkFiber Σ (mkXC (base (fcomp f2)) (scope (fcomp f2)) (env (fcomp f2))
                          (choose name_eq Σ rtab δ (base (fcomp f2))) (tick (fcomp f2)))
                  (fparent f2) (disposed f2) (life f2)).
  Proof.
    intros Rl W S (Ec & Ep & Ed & L & ((fr & Ee & Ea) & P)) NL.
    split; [|split; [exact Ep | split; [exact Ed | split]]]; cbn [Calculus.comp Calculus.life].
    - rewrite Ec; unfold psi; cbn [base scope env sel tick].
      rewrite (choose_R γ δ _ Rl W S), epi_rekey_sel; reflexivity.
    - exact (lifeR_x _ _ _ _ NL L).
    - split; [exists fr; cbn [env base]; split; assumption | apply public_sel_choose].
  Qed.

  Lemma sim_begin (γ : SState) (δ : RState) n :
    Bundle γ δ -> OptR (skstep γ (LBegin n)) (rkstep δ (mapl (LBegin n))).
  Proof.
    intros (Wg & Sg & Wd & Sd & Rl); cbn [mapl kstep].
    pose proof (r_fib _ _ Rl n) as F.
    destruct (fibers γ n) as [f1|] eqn:H1, (fibers δ n) as [f2|] eqn:H2; cbn in F; try contradiction;
      cbn [OptR]; [|exact I].
    pose proof F as (Ec & Ep & Ed & L & G).
    destruct (life f1) as [z1|P1 acc1 w1|acc1 w1|acc1 w1 z1] eqn:L1,
             (life f2) as [z2|P2 acc2 w2|acc2 w2|acc2 w2 z2] eqn:L2; cbn in L; try contradiction;
      cbn [OptR]; try exact I.
    subst z2; destruct z1 as [e|]; cbn [OptR]; [exact I|].
    rewrite Ep; destruct (fparent f2) as [q|] eqn:Hp.
    - rewrite (fresh_R γ δ f1 f2 Rl Wd Sd Ec (proj2 G)).
      destruct (fresh name_eq Σ rtab δ f2) eqn:Fr; cbn [OptR]; [|exact I].
      exact (begin_R γ δ n f1 f2 Rl Wd Sd H1 H2 F L1 L2
               (fresh_deps_ok δ n f2 Sd (r_parent _ _ Rl) (r_root _ _ Rl) H2 Fr)).
    - rewrite Ec; change (base (psi (fcomp f2))) with (source (base (fcomp f2))).
      rewrite <- (all_selected_R γ δ (base (fcomp f2)) Rl Wd Sd).
      destruct (all_selected name_eq Σ rtab δ (base (fcomp f2))) eqn:As; cbn [OptR]; [|exact I].
      assert (NL : forall P acc w, life f2 <> Loading Σ P acc w) by (rewrite L2; discriminate).
      pose proof (fibr_recomp γ δ f1 f2 Rl Wd Sd F NL) as FR'.
      pose proof (R_set γ δ n f2 _ _ Rl H2 FR' eq_refl eq_refl eq_refl eq_refl (r_acc _ _ Rl n f2 H2)) as Rl'.
      assert (Hi : is_installed Σ (life f2) = false) by (rewrite L2; reflexivity).
      pose proof (wf_recomp name_eq Σ rtab δ n f2 Wd H2 Hi) as W'.
      pose proof (si_recomp_gen name_eq Σ rtab δ n f2
                    (mkXC (base (fcomp f2)) (scope (fcomp f2)) (env (fcomp f2))
                          (choose name_eq Σ rtab δ (base (fcomp f2))) (tick (fcomp f2)))
                    Wd Sd H2 eq_refl eq_refl NL (or_intror (conj Hp Hi))) as S'.
      refine (begin_R _ _ n _ _ Rl' W' S' (fset_eq _ _ _) (fset_eq _ _ _) FR' L1 L2 _).
      intros k Hk.
      apply (keyok_set δ n f2 (mkFiber Σ (mkXC (base (fcomp f2)) (scope (fcomp f2)) (env (fcomp f2))
               (choose name_eq Σ rtab δ (base (fcomp f2))) (tick (fcomp f2))) (fparent f2) (disposed f2) (life f2))
               k H2 eq_refl eq_refl).
      exact (deps_ok δ n f2 (mkXC (base (fcomp f2)) (scope (fcomp f2)) (env (fcomp f2))
               (choose name_eq Σ rtab δ (base (fcomp f2))) (tick (fcomp f2)))
               Sd (r_parent _ _ Rl) (r_root _ _ Rl) H2 eq_refl eq_refl As eq_refl k Hk).
  Qed.

  (** ** Loading steps *)
  Lemma sim_lstep (γ : SState) (δ : RState) n :
    Bundle γ δ -> OptR (skstep γ (LStep n)) (rkstep δ (mapl (LStep n))).
  Proof.
    intros (Wg & Sg & Wd & Sd & Rl); cbn [mapl kstep].
    pose proof (r_fib _ _ Rl n) as F.
    destruct (fibers γ n) as [f1|] eqn:H1, (fibers δ n) as [f2|] eqn:H2; cbn in F; try contradiction;
      cbn [OptR]; [|exact I].
    pose proof F as (Ec & Ep & Ed & L & G).
    rewrite (fresh_R γ δ f1 f2 Rl Wd Sd Ec (proj2 G)).
    destruct (fresh name_eq Σ rtab δ f2) eqn:Fr; cbn [OptR]; [|exact I].
    pose proof (fresh_deps_ok δ n f2 Sd (r_parent _ _ Rl) (r_root _ _ Rl) H2 Fr) as K.
    pose proof (r_acc _ _ Rl n f2 H2) as A.
    cbn [Calculus.step]; rewrite H1, H2.
    destruct (life f1) as [z1|P1 acc1 w1|acc1 w1|acc1 w1 z1] eqn:L1,
             (life f2) as [z2|P2 acc2 w2|acc2 w2|acc2 w2 z2] eqn:L2; cbn in L; try contradiction;
      cbn [OptR]; try exact I.
    assert (I2 : is_installed Σ (life f2) = true) by (rewrite L2; reflexivity).
    assert (Vk : map fst w2 = deps Σ (rprog' (fcomp f2))).
    { pose proof (wf_view_keys _ _ _ _ Wd n f2 H2 I2) as E; rewrite L2 in E; exact E. }
    assert (Vi : forall k, KeyOK δ k -> forall k', In k' (map fst w2) -> kpi k' = kpi k -> k' = k).
    { intros k Kk k' Hk' E; apply in_map_iff in Hk' as ([k0 p0] & <- & Hv); cbn [fst] in *.
      assert (Hv' : In (k0, p0) (view_of Σ (life f2))) by (rewrite L2; exact Hv).
      destruct (wf_view _ _ _ _ Wd n f2 k0 p0 H2 Hv') as (b & Hb & _).
      exact (bound_inj δ k k0 b Wd Sd Kk Hb E). }
    destruct L as ((j & Q & -> & -> & HS) & -> & ->).
    destruct Q as [| |y a κ|y st Q'|b Q']; cbn [Scoped.lift rekey_program may_step load_step].
    - (* done *)
      rewrite (target_is_R γ δ n f2 w2 Rl Wd Sd H2 K Vk).
      destruct (target_is rdec Σ rprog' δ n w2); cbn [OptR]; [|exact I].
      apply (R_life γ δ n f1 f2); [exact Rl | exact H2 | exact F | cbn; tauto |].
      refine (accl_eq _ _ _ _ _ A); reflexivity.
    - (* fail *)
      cbn [OptR]; apply (R_life γ δ n f1 f2); [exact Rl | exact H2 | exact F | cbn; tauto |].
      refine (accl_eq _ _ _ _ _ A); reflexivity.
    - (* operation *)
      rewrite <- (keyof_map (fcomp f2) y G).
      set (k := keyof name_eq Σ rtab (fcomp f2) (operation_name N_eq_dec Σ source_table source ancestry (base (fcomp f2)) y)).
      assert (Kk : KeyOK δ k) by exact (keyof_ok δ n f2 y Wd Sd H2 I2).
      assert (Ck : In k (map fst w2) \/ exists y', k = (scope (fcomp f2), own (source (base (fcomp f2))) y')).
      { rewrite Vk; destruct (keyof_cases (fcomp f2) y) as [Hd|Ek]; [left; exact Hd | right; exists y; exact Ek]. }
      rewrite Ec, (deps_map (fcomp f2) G), <- Vk, (kmem_inj k _ (Vi k Kk)), (lookup_inj k w2 (Vi k Kk)).
      rewrite (binds_R γ δ k Rl Wd Sd Kk), (r_next _ _ Rl); cbn [OptR].
      destruct (if kmem rdec k (map fst w2) then lookup_view rdec k w2 else _) as [p|].
      2: { apply (R_life γ δ n f1 f2); [exact Rl | exact H2 | exact F | cbn; tauto |].
           refine (accl_eq _ _ _ _ _ A); reflexivity. }
      destruct (binds δ k) as [b|].
      2: { apply (R_life γ δ n f1 f2); [exact Rl | exact H2 | exact F | cbn; tauto |].
           refine (accl_eq _ _ _ _ _ A); reflexivity. }
      destruct (Nat.eqb (pid Σ b) p).
      2: { apply (R_life γ δ n f1 f2); [exact Rl | exact H2 | exact F | cbn; tauto |].
           refine (accl_eq _ _ _ _ _ A); reflexivity. }
      destruct (run a (next δ) (bst Σ b)) as [[[s' g] o]|].
      + apply (R_life _ _ n f1 f2); [apply R_bump, R_log_op, (R_bupd γ δ k _ Rl Wd Sd Kk) | exact H2 | exact F | |].
        * cbn [LifeR]; split; [|split; reflexivity].
          exists j, (κ o); split; [reflexivity|]; split; [reflexivity|].
          intros b0 Hb0; apply HS; eapply spi_op; exact Hb0.
        * refine (accl_op _ _ _ _ _ _ _ A Ck _ _); reflexivity.
      + apply (R_life _ _ n f1 f2); [apply R_bump, Rl | exact H2 | exact F | cbn; tauto |].
        refine (accl_eq _ _ _ _ _ A); reflexivity.
    - (* provide *)
      change (scope (psi (fcomp f2))) with (scope (fcomp f2)).
      set (k := (scope (fcomp f2), own (source (base (fcomp f2))) y)).
      replace (scope (fcomp f2), y) with (kpi k) by (unfold kpi, k; cbn [fst snd]; rewrite orig_own; reflexivity).
      assert (Kk : KeyOK δ k) by exact (keyok_own δ n f2 y Sd H2).
      rewrite Ec, (provs_map (fcomp f2)), (kmem_inj k _ (provs_inj (fcomp f2) y)).
      rewrite (binds_R γ δ k Rl Wd Sd Kk), (r_next _ _ Rl); cbn [OptR].
      destruct (kmem rdec k (provs Σ (rprog' (fcomp f2)))).
      2: { apply (R_life γ δ n f1 f2); [exact Rl | exact H2 | exact F | cbn; tauto |].
           refine (accl_eq _ _ _ _ _ A); reflexivity. }
      destruct (binds δ k) as [b|].
      { apply (R_life γ δ n f1 f2); [exact Rl | exact H2 | exact F | cbn; tauto |].
        refine (accl_eq _ _ _ _ _ A); reflexivity. }
      apply (R_life _ _ n f1 f2); [apply R_bump, R_log_ini, (R_bupd γ δ k _ Rl Wd Sd Kk) | exact H2 | exact F | |].
      + cbn [LifeR]; split; [|split; reflexivity].
        exists j, Q'; split; [reflexivity|]; split; [reflexivity|].
        intros b0 Hb0; apply HS; apply spi_prov; exact Hb0.
      + refine (accl_push _ _ _ _ A _ _ _); [reflexivity | reflexivity | discriminate].
    - (* spawn *)
      assert (Cr : creates (source (base (fcomp f2))) b) by (apply HS; apply spi_here).
      rewrite (spawn_free N_eq_dec source_table γ n f1 (psi (fcomp f2)) j b Q' _ _ Sg H1 L1 Ec).
      rewrite (spawn_free name_eq rtab δ n f2 (fcomp f2) j (child (base (fcomp f2)) b)
                 (rprog (base (fcomp f2)) Q') _ _ Sd H2 L2 eq_refl).
      cbn [OptR].
      assert (Nn : n <> next δ) by (pose proof (wf_names _ _ _ _ Wd n f2 H2); lia).
      apply (R_life _ _ n f1 f2); [| rewrite (fadd_ne _ _ _ _ Nn); exact H2 | exact F | |].
      + apply (R_add γ δ); [exact Rl | exact (wf_names _ _ _ _ Wd) | | | intros k p t g []].
        * split; [symmetry; exact (psi_child (fcomp f2) (Sp j) b (proj2 G) Cr)|].
          split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|].
          exact (goodx_child (fcomp f2) (Sp j) b G Cr).
        * exists f2; split; [exact H2|]; split; [exists (Sp j); reflexivity | reflexivity].
      + cbn [LifeR]; split; [|split; [cbn [map upi]; rewrite (r_next _ _ Rl); reflexivity | reflexivity]].
        exists (S j), Q'; split; [reflexivity|]; split; [reflexivity|].
        intros b0 Hb0; apply HS; apply spi_spawn; exact Hb0.
      + refine (accl_push _ _ _ _ A _ _ _); [reflexivity | reflexivity | discriminate].
  Qed.

  (** ** Unloading moves *)
  Lemma sim_divert (γ : SState) (δ : RState) n :
    Bundle γ δ -> OptR (skstep γ (LDivert n)) (rkstep δ (mapl (LDivert n))).
  Proof.
    intros (Wg & Sg & Wd & Sd & Rl); cbn [mapl kstep].
    pose proof (r_fib _ _ Rl n) as F.
    destruct (fibers γ n) as [f1|] eqn:H1, (fibers δ n) as [f2|] eqn:H2; cbn in F; try contradiction;
      cbn [OptR]; [|exact I].
    pose proof F as (Ec & Ep & Ed & L & G).
    pose proof (r_acc _ _ Rl n f2 H2) as A.
    rewrite (fresh_R γ δ f1 f2 Rl Wd Sd Ec (proj2 G)).
    destruct (fresh name_eq Σ rtab δ f2) eqn:Fr.
    - pose proof (fresh_deps_ok δ n f2 Sd (r_parent _ _ Rl) (r_root _ _ Rl) H2 Fr) as K.
      cbn [Calculus.step]; rewrite H1, H2.
      destruct (life f1) as [z1|P1 acc1 w1|acc1 w1|acc1 w1 z1] eqn:L1,
               (life f2) as [z2|P2 acc2 w2|acc2 w2|acc2 w2 z2] eqn:L2; cbn in L; try contradiction;
        cbn [OptR]; try exact I.
      assert (Vk : map fst w2 = deps Σ (rprog' (fcomp f2))).
      { assert (I2 : is_installed Σ (life f2) = true) by (rewrite L2; reflexivity).
        pose proof (wf_view_keys _ _ _ _ Wd n f2 H2 I2) as E; rewrite L2 in E; exact E. }
      destruct L as (_ & -> & ->); rewrite (target_is_R γ δ n f2 w2 Rl Wd Sd H2 K Vk).
      destruct (target_is rdec Σ rprog' δ n w2); cbn [OptR]; [exact I|].
      apply (R_life γ δ n f1 f2); [exact Rl | exact H2 | exact F | cbn; tauto |].
      refine (accl_eq _ _ _ _ _ A); reflexivity.
    - destruct (life f1) as [z1|P1 acc1 w1|acc1 w1|acc1 w1 z1] eqn:L1,
               (life f2) as [z2|P2 acc2 w2|acc2 w2|acc2 w2 z2] eqn:L2; cbn in L; try contradiction;
        cbn [OptR]; try exact I.
      destruct L as (_ & -> & ->).
      apply (R_life γ δ n f1 f2); [exact Rl | exact H2 | exact F | cbn; tauto |].
      refine (accl_eq _ _ _ _ _ A); reflexivity.
  Qed.

  Lemma sim_leave (γ : SState) (δ : RState) n :
    Bundle γ δ -> OptR (skstep γ (LLeave n)) (rkstep δ (mapl (LLeave n))).
  Proof.
    intros (Wg & Sg & Wd & Sd & Rl); cbn [mapl kstep].
    pose proof (r_fib _ _ Rl n) as F.
    destruct (fibers γ n) as [f1|] eqn:H1, (fibers δ n) as [f2|] eqn:H2; cbn in F; try contradiction;
      cbn [OptR]; [|exact I].
    pose proof F as (Ec & Ep & Ed & L & G).
    pose proof (r_acc _ _ Rl n f2 H2) as A.
    rewrite (fresh_R γ δ f1 f2 Rl Wd Sd Ec (proj2 G)).
    destruct (fresh name_eq Σ rtab δ f2) eqn:Fr.
    - pose proof (fresh_deps_ok δ n f2 Sd (r_parent _ _ Rl) (r_root _ _ Rl) H2 Fr) as K.
      cbn [Calculus.step]; rewrite H1, H2.
      destruct (life f1) as [z1|P1 acc1 w1|acc1 w1|acc1 w1 z1] eqn:L1,
               (life f2) as [z2|P2 acc2 w2|acc2 w2|acc2 w2 z2] eqn:L2; cbn in L; try contradiction;
        cbn [OptR]; try exact I.
      assert (Vk : map fst w2 = deps Σ (rprog' (fcomp f2))).
      { assert (I2 : is_installed Σ (life f2) = true) by (rewrite L2; reflexivity).
        pose proof (wf_view_keys _ _ _ _ Wd n f2 H2 I2) as E; rewrite L2 in E; exact E. }
      destruct L as (-> & ->); rewrite (target_is_R γ δ n f2 w2 Rl Wd Sd H2 K Vk).
      destruct (target_is rdec Σ rprog' δ n w2); cbn [OptR]; [exact I|].
      apply (R_life γ δ n f1 f2); [exact Rl | exact H2 | exact F | cbn; tauto |].
      refine (accl_eq _ _ _ _ _ A); reflexivity.
    - destruct (life f1) as [z1|P1 acc1 w1|acc1 w1|acc1 w1 z1] eqn:L1,
               (life f2) as [z2|P2 acc2 w2|acc2 w2|acc2 w2 z2] eqn:L2; cbn in L; try contradiction;
        cbn [OptR]; try exact I.
      destruct L as (-> & ->).
      apply (R_life γ δ n f1 f2); [exact Rl | exact H2 | exact F | cbn; tauto |].
      refine (accl_eq _ _ _ _ _ A); reflexivity.
  Qed.

  (** ** Insertion *)
  Lemma sim_insert (γ : SState) (δ : RState) c :
    Bundle γ δ -> OptR (skstep γ (OInsert c)) (rkstep δ (mapl (OInsert c))).
  Proof.
    intros (Wg & Sg & Wd & Sd & Rl); cbn [mapl kstep klab].
    change (xinst Σ (rtab (root c))) with (slot (root c)); rewrite root_slot.
    set (i := xinst Σ (source_table c)).
    rewrite (taken_R γ δ i Rl).
    destruct (taken Σ δ i) eqn:Tk; cbn [OptR]; [exact I|].
    assert (Tg : taken Σ γ i = false) by (rewrite (taken_R γ δ i Rl); exact Tk).
    cbn [Calculus.step].
    rewrite (conflict_scope N_eq_dec Σ source_table γ (mkXC c [Rt i] [] [] 0) (taken_free N_eq_dec Σ source_table γ i Wg Tg)).
    rewrite (conflict_scope name_eq Σ rtab δ (mkXC (root c) [Rt i] [] [] 0) (taken_free name_eq Σ rtab δ i Wd Tk)).
    cbn [OptR]; apply (R_add γ δ); [exact Rl | exact (wf_names _ _ _ _ Wd) | | reflexivity | intros k p t g []].
    split; [cbn [Calculus.comp]; unfold psi; cbn [base scope env sel tick]; rewrite root_source; reflexivity|].
    split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|].
    split; [exists []; split; [reflexivity | cbn [Calculus.comp base]; rewrite root_ancestry; reflexivity] | intros p []].
  Qed.

  (** ** Reactions *)
  Lemma fibr_retick f1 f2 t :
    FibR f1 f2 -> (forall P acc w, life f2 <> Loading Σ P acc w) ->
    FibR (mkFiber Σ (mkXC (base (fcomp f1)) (scope (fcomp f1)) (env (fcomp f1)) (sel (fcomp f1)) t)
                  (fparent f1) (disposed f1) (life f1))
         (mkFiber Σ (mkXC (base (fcomp f2)) (scope (fcomp f2)) (env (fcomp f2)) (sel (fcomp f2)) t)
                  (fparent f2) (disposed f2) (life f2)).
  Proof.
    intros (Ec & Ep & Ed & L & ((fr & Ee & Ea) & P)) NL.
    split; [|split; [exact Ep | split; [exact Ed | split]]]; cbn [Calculus.comp Calculus.life].
    - rewrite Ec; reflexivity.
    - exact (lifeR_x _ _ _ _ NL L).
    - split; [exists fr; cbn [env base]; split; assumption | exact P].
  Qed.

  Lemma react_R (γ : SState) (δ : RState) n i f1 f2 acc2 w2 :
    R γ δ -> WF rdec Σ rprog' δ -> fibers γ n = Some f1 -> fibers δ n = Some f2 -> FibR f1 f2 ->
    life f1 = Active Σ (map upi acc2) (vpi w2) -> life f2 = Active Σ acc2 w2 -> AccL (fcomp f2) (life f2) ->
    (forall c, conflict sdec Σ sprog' γ (Scoped.child N_eq_dec Σ source_table (fcomp f1) (Re i (tick (fcomp f1))) c) = false) ->
    (forall c, conflict rdec Σ rprog' δ (Scoped.child name_eq Σ rtab (fcomp f2) (Re i (tick (fcomp f2))) c) = false) ->
    OptR (sstep γ (OReact n i)) (rstep δ (OReact n i)).
  Proof.
    intros Rl W H1 H2 F L1 L2 A Hc1 Hc2; cbn [Calculus.step]; rewrite H1, H2, L1, L2.
    cbn [prog' Calculus.reacts].
    rewrite (nth_handlers N_eq_dec Σ source_table), (nth_handlers name_eq Σ rtab); change (0 + i) with i.
    change (xreacts Σ (rtab (base (fcomp f2))))
      with (map (child (base (fcomp f2))) (xreacts Σ (source_table (source (base (fcomp f2)))))).
    rewrite nth_error_map.
    pose proof F as (Ec & Ep & Ed & L & G).
    replace (base (fcomp f1)) with (source (base (fcomp f2))) by (rewrite Ec; reflexivity).
    destruct (nth_error (xreacts Σ (source_table (source (base (fcomp f2))))) i) as [c|] eqn:Nc;
      cbn [option_map OptR]; [|exact I].
    rewrite Ed, Hc1, Hc2; destruct (disposed f2); cbn [orb OptR]; [exact I|].
    assert (Cr : creates (source (base (fcomp f2))) c) by (right; exact (nth_error_In _ _ Nc)).
    assert (Nn : n <> next δ) by (pose proof (wf_names _ _ _ _ W n f2 H2); lia).
    apply (R_life _ _ n f1 f2); [| rewrite (fadd_ne _ _ _ _ Nn); exact H2 | exact F | |].
    - apply (R_add γ δ); [exact Rl | exact (wf_names _ _ _ _ W) | | | intros k p t g []].
      + split; [rewrite Ec; symmetry; exact (psi_child (fcomp f2) (Re i (tick (fcomp f2))) c (proj2 G) Cr)|].
        split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|].
        exact (goodx_child (fcomp f2) (Re i (tick (fcomp f2))) c G Cr).
      + exists f2; split; [exact H2|]; split; [exists (Re i (tick (fcomp f2))); reflexivity | reflexivity].
    - cbn [LifeR]; split; [cbn [map upi]; rewrite (r_next _ _ Rl); reflexivity | reflexivity].
    - rewrite L2 in A; refine (accl_push _ _ _ _ A _ _ _); [reflexivity | reflexivity | discriminate].
  Qed.

  Lemma sim_react (γ : SState) (δ : RState) n i :
    Bundle γ δ -> OptR (skstep γ (OReact n i)) (rkstep δ (mapl (OReact n i))).
  Proof.
    intros (Wg & Sg & Wd & Sd & Rl); cbn [mapl kstep].
    pose proof (r_fib _ _ Rl n) as F.
    destruct (fibers γ n) as [f1|] eqn:H1, (fibers δ n) as [f2|] eqn:H2; cbn in F; try contradiction;
      cbn [OptR]; [|exact I].
    pose proof F as (Ec & Ep & Ed & L & G).
    pose proof (r_acc _ _ Rl n f2 H2) as A.
    destruct (life f1) as [z1|P1 acc1 w1|acc1 w1|acc1 w1 z1] eqn:L1,
             (life f2) as [z2|P2 acc2 w2|acc2 w2|acc2 w2 z2] eqn:L2; cbn in L; try contradiction;
      cbn [OptR]; try exact I.
    destruct L as (-> & ->).
    assert (NL : forall P acc w, life f2 <> Loading Σ P acc w) by (rewrite L2; discriminate).
    pose proof (fibr_retick f1 f2 (next δ) F NL) as FR'.
    pose proof (R_set γ δ n f2 _ _ Rl H2 FR' eq_refl eq_refl eq_refl eq_refl (r_acc _ _ Rl n f2 H2)) as Rl'.
    unfold retick; rewrite (r_next _ _ Rl).
    refine (react_R _ _ n i _ _ acc2 w2 Rl' (wf_retick name_eq Σ rtab δ n f2 Wd H2) (fset_eq _ _ _) (fset_eq _ _ _)
              FR' L1 L2 (r_acc _ _ Rl n f2 H2) _ _).
    - intros c; rewrite <- (r_next _ _ Rl).
      exact (react_free N_eq_dec source_table γ n f1
               (mkXC (base (fcomp f1)) (scope (fcomp f1)) (env (fcomp f1)) (sel (fcomp f1)) (next γ)) i c Sg H1 eq_refl).
    - intros c; exact (react_free name_eq rtab δ n f2
               (mkXC (base (fcomp f2)) (scope (fcomp f2)) (env (fcomp f2)) (sel (fcomp f2)) (next δ)) i c Sd H2 eq_refl).
  Qed.

  (** ** The simulation *)
  Theorem sim_kstep_R (γ : SState) (δ : RState) ℓ : Bundle γ δ -> OptR (skstep γ ℓ) (rkstep δ (mapl ℓ)).
  Proof.
    intros B; destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n].
    - exact (sim_insert γ δ c B).
    - exact (sim_dispose γ δ n B).
    - exact (sim_reset γ δ n B).
    - exact (sim_begin γ δ n B).
    - exact (sim_lstep γ δ n B).
    - exact (sim_divert γ δ n B).
    - exact (sim_leave γ δ n B).
    - exact (sim_undo γ δ n B).
    - exact (sim_retire γ δ n B).
    - exact (sim_unloaded γ δ n B).
    - exact (sim_remove γ δ n B).
    - exact (sim_react γ δ n i B).
    - exact (sim_restart γ δ n B).
  Qed.

  Definition OptB (o1 : option SState) (o2 : option RState) : Prop :=
    match o1, o2 with
    | None, None => True
    | Some g, Some d => Bundle g d
    | _, _ => False
    end.

  (** From related states, the extended steps of the two tables both fail
      or both succeed into related states. *)
  Theorem sim_kstep (γ : SState) (δ : RState) ℓ : Bundle γ δ -> OptB (skstep γ ℓ) (rkstep δ (mapl ℓ)).
  Proof.
    intros B; pose proof (sim_kstep_R γ δ ℓ B) as H; destruct B as (Wg & Sg & Wd & Sd & _).
    destruct (skstep γ ℓ) as [γ'|] eqn:E1, (rkstep δ (mapl ℓ)) as [δ'|] eqn:E2; cbn in H |- *;
      try contradiction; [|exact I].
    refine (conj (kpreservation N_eq_dec Σ source_table γ γ' ℓ Wg E1)
           (conj (si_kstep N_eq_dec Σ source_table γ γ' ℓ Wg Sg E1)
           (conj (kpreservation name_eq Σ rtab δ δ' _ Wd E2)
           (conj (si_kstep name_eq Σ rtab δ δ' _ Wd Sd E2) H)))).
  Qed.

  Lemma bundle_init : Bundle (@init SK Σ SX) (@init RK Σ RX).
  Proof.
    refine (conj (wf_init sdec Σ sprog') (conj (si_init N_eq_dec Σ source_table)
           (conj (wf_init rdec Σ rprog') (conj (si_init name_eq Σ rtab) _)))).
    split; cbn; try reflexivity; intros; try discriminate; exact I.
  Qed.

  Theorem sim_krun (γ : SState) (δ : RState) ls :
    Bundle γ δ -> OptB (krun N_eq_dec Σ source_table γ ls) (krun name_eq Σ rtab δ (map mapl ls)).
  Proof.
    revert γ δ; induction ls as [|ℓ ls IH]; intros γ δ B; [exact B|].
    cbn [krun map]; pose proof (sim_kstep γ δ ℓ B) as H.
    destruct (skstep γ ℓ) as [γ1|], (rkstep δ (mapl ℓ)) as [δ1|]; cbn in H; try contradiction;
      [exact (IH γ1 δ1 H) | exact I].
  Qed.

  Corollary sim_reachable (γ : SState) :
    KReachable N_eq_dec Σ source_table γ -> exists δ, KReachable name_eq Σ rtab δ /\ Bundle γ δ.
  Proof.
    intros [ls H]; pose proof (sim_krun _ _ ls bundle_init) as S; rewrite H in S.
    destruct (krun name_eq Σ rtab _ (map mapl ls)) as [δ|] eqn:E; cbn in S; [|contradiction].
    exists δ; split; [exists (map mapl ls); exact E | exact S].
  Qed.

  (** ** Quiescence and settledness *)
  Lemma lifecycle_map n ℓ : In ℓ (@lifecycle_labels C n) -> In (mapl ℓ) (@lifecycle_labels Clone n).
  Proof.
    cbn; intros H.
    destruct H as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]; cbn; tauto.
  Qed.

  Lemma lifecycle_back n ℓ' :
    In ℓ' (@lifecycle_labels Clone n) -> exists ℓ, In ℓ (@lifecycle_labels C n) /\ mapl ℓ = ℓ'.
  Proof.
    cbn; intros H.
    destruct H as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];
      [exists (LBegin n)|exists (LStep n)|exists (LDivert n)|exists (LLeave n)|exists (LUndo n)
      |exists (LRetireChild n)|exists (LUnloaded n)|exists (LRemove n)]; split; cbn; tauto.
  Qed.

  Lemma kquiet_R (γ : SState) (δ : RState) :
    Bundle γ δ -> kquiet N_eq_dec Σ source_table γ -> kquiet name_eq Σ rtab δ.
  Proof.
    intros B Q n ℓ' H; destruct (lifecycle_back n ℓ' H) as (ℓ & Hl & <-).
    pose proof (sim_kstep_R γ δ ℓ B) as S; rewrite (Q n ℓ Hl) in S.
    destruct (rkstep δ (mapl ℓ)); cbn in S; [contradiction | reflexivity].
  Qed.

  Lemma nofailed_R (γ : SState) (δ : RState) : R γ δ -> Confluence.NoFailed Σ γ -> Confluence.NoFailed Σ δ.
  Proof.
    intros Rl NF n f2 e H2 L2; destruct (fib_l γ δ n f2 Rl H2) as (f1 & H1 & (_ & _ & _ & L & _)).
    rewrite L2 in L; destruct (life f1) eqn:L1; cbn in L; try contradiction.
    subst; exact (NF n f1 e H1 L1).
  Qed.

  Lemma rcomp_R (γ : SState) (δ : RState) x :
    R γ δ -> WF rdec Σ rprog' δ -> SI name_eq Σ rtab δ ->
    psi (rcomp name_eq Σ rtab δ x) = rcomp N_eq_dec Σ source_table γ (psi x).
  Proof.
    intros Rl W S; unfold rcomp, psi; cbn [base scope env sel tick].
    rewrite (choose_R γ δ _ Rl W S), epi_rekey_sel; reflexivity.
  Qed.

  Lemma goodx_rcomp (δ : RState) x : GoodX x -> GoodX (rcomp name_eq Σ rtab δ x).
  Proof. intros [G _]; split; [exact G | apply public_sel_choose]. Qed.

  Lemma bt_R (γ : SState) (δ : RState) n :
    Bundle γ δ -> bt N_eq_dec Σ source_table γ n = option_map vpi (bt name_eq Σ rtab δ n).
  Proof.
    intros (Wg & Sg & Wd & Sd & Rl); unfold bt.
    pose proof (r_fib _ _ Rl n) as F.
    destruct (fibers γ n) as [f1|] eqn:H1, (fibers δ n) as [f2|] eqn:H2; cbn in F; try contradiction;
      [|reflexivity].
    destruct F as (Ec & _ & Ed & _ & G); rewrite Ed; destruct (disposed f2); [reflexivity|].
    rewrite Ec; change (base (psi (fcomp f2))) with (source (base (fcomp f2))).
    rewrite <- (all_selected_R γ δ _ Rl Wd Sd).
    destruct (all_selected name_eq Σ rtab δ (base (fcomp f2))) eqn:As; [|reflexivity].
    rewrite <- (rcomp_R γ δ _ Rl Wd Sd), (deps_map _ (goodx_rcomp δ _ G)).
    apply (resolve_R γ δ _ Rl Wd Sd).
    exact (deps_ok δ n f2 (rcomp name_eq Σ rtab δ (fcomp f2)) Sd (r_parent _ _ Rl) (r_root _ _ Rl) H2
             eq_refl eq_refl As eq_refl).
  Qed.

  Lemma ksettled_R (γ : SState) (δ : RState) :
    Bundle γ δ -> ksettled name_eq Σ rtab δ -> ksettled N_eq_dec Σ source_table γ.
  Proof.
    intros B Hs n f1 H1; pose proof B as (Wg & Sg & Wd & Sd & Rl).
    destruct (fib_r γ δ n f1 Rl H1) as (f2 & H2 & F).
    pose proof (Hs n f2 H2) as K2; pose proof F as (Ec & Ep & Ed & L & G).
    unfold ksettled_fiber in K2 |- *.
    destruct (life f1) as [z1|P1 acc1 w1|acc1 w1|acc1 w1 z1] eqn:L1,
             (life f2) as [z2|P2 acc2 w2|acc2 w2|acc2 w2 z2] eqn:L2; cbn in L; try contradiction;
      cbn beta iota in K2 |- *; try contradiction.
    - subst z2; rewrite Ed; destruct z1; [exact K2|].
      destruct K2 as [Kd Kb]; split; [exact Kd|]; rewrite (bt_R γ δ n B), Kb; reflexivity.
    - destruct K2 as [Kt Kf]; destruct L as [-> ->]; split.
      + rewrite (target_R γ δ n f2 Rl Wd Sd H2
                   (fresh_deps_ok δ n f2 Sd (r_parent _ _ Rl) (r_root _ _ Rl) H2 Kf)), Kt; reflexivity.
      + rewrite (fresh_R γ δ f1 f2 Rl Wd Sd Ec (proj2 G)); exact Kf.
  Qed.

  (** ** Orchestrated executions *)
  Definition mapi (x : @Input C) : @Input Clone :=
    match x with
    | IIns c => IIns (root c)
    | IDis i => IDis i
    | IRestart i => IRestart i
    | IReset i => IReset i
    end.

  Lemma olabel_map rs x : olabel rs (mapi x) = option_map mapl (olabel rs x).
  Proof. destruct x as [c|i|i|i]; cbn; try reflexivity; destruct (nth_error rs i); reflexivity. Qed.

  Lemma kradd_map (γ : SState) (δ : RState) rs x : R γ δ -> kradd Σ rs δ (mapi x) = kradd Σ rs γ x.
  Proof. intros Rl; destruct x; cbn; try reflexivity; rewrite (r_next _ _ Rl); reflexivity. Qed.

  Theorem sim_kdrun (γ : SState) rs ins (γ' : SState) rs' :
    KDRun N_eq_dec Σ source_table γ rs ins γ' rs' ->
    forall δ, Bundle γ δ -> exists δ', KDRun name_eq Σ rtab δ rs (map mapi ins) δ' rs' /\ Bundle γ' δ'.
  Proof.
    induction 1 as [γ rs|γ rs ins n ℓ γ1 γ2 rs2 Hl Hs _ IH|γ rs x ins ℓ γ1 γ2 rs2 Ho Hs _ IH]; intros δ B.
    - exists δ; split; [constructor | exact B].
    - pose proof (sim_kstep γ δ ℓ B) as S; rewrite Hs in S.
      destruct (rkstep δ (mapl ℓ)) as [δ1|] eqn:E; cbn in S; [|contradiction].
      destruct (IH δ1 S) as (δ' & D & B'); exists δ'; split; [|exact B'].
      eapply kdr_life; [exact (lifecycle_map n ℓ Hl) | exact E | exact D].
    - pose proof (sim_kstep γ δ ℓ B) as S; rewrite Hs in S.
      destruct (rkstep δ (mapl ℓ)) as [δ1|] eqn:E; cbn in S; [|contradiction].
      destruct (IH δ1 S) as (δ' & D & B'); exists δ'; split; [|exact B'].
      cbn [map]; eapply kdr_orch; [rewrite olabel_map, Ho; reflexivity | exact E |].
      rewrite (kradd_map γ δ rs x (proj2 (proj2 (proj2 (proj2 B))))); exact D.
  Qed.

  Lemma keepi_ext {A} (f g : nat -> bool) (l : list A) k : (forall i, f i = g i) -> keepi f l k = keepi g l k.
  Proof. intros E; revert k; induction l as [|a l IH]; intros k; cbn; [reflexivity|]; rewrite E, !IH; reflexivity. Qed.

  Lemma keepi_map {A B} (h : A -> B) f (l : list A) k : keepi f (map h l) k = map h (keepi f l k).
  Proof.
    revert k; induction l as [|a l IH]; intros k; cbn; [reflexivity|].
    destruct (f k); cbn; rewrite IH; reflexivity.
  Qed.

  Lemma live_ix_map ins i : live_ix (map mapi ins) i = live_ix ins i.
  Proof.
    unfold live_ix; f_equal; induction ins as [|[c|j|j|j] ins IH]; cbn; [reflexivity|..]; rewrite IH; reflexivity.
  Qed.

  Lemma slab_map rs ins : slab rs (map mapi ins) = slab rs ins.
  Proof. unfold slab, sroots; rewrite (keepi_ext _ _ rs 0 (live_ix_map ins)); reflexivity. Qed.

  Lemma icomps_map ins : icomps (map mapi ins) = map root (icomps ins).
  Proof. induction ins as [|[c|j|j|j] ins IH]; cbn; try rewrite IH; reflexivity. Qed.

  Lemma scomps_map ins : scomps (map mapi ins) = map root (scomps ins).
  Proof.
    unfold scomps; rewrite icomps_map, keepi_map, (keepi_ext _ _ _ 0 (live_ix_map ins)); reflexivity.
  Qed.

  (** ** Final states *)
  Lemma spawns_upi acc : spawns Σ (map upi acc) = spawns Σ acc.
  Proof. induction acc as [|[] acc IH]; cbn; rewrite ?IH; reflexivity. Qed.

  Lemma nfib_parent {N' C' : Type} (nd : forall a b : N', {a = b} + {a <> b}) (tab : C' -> @XComponent N' Σ C')
      (γ0 : @State (@Key N') Σ (@XC N' C')) f : fparent (nfib nd Σ tab γ0 f) = fparent f.
  Proof.
    unfold nfib; destruct (fparent f) eqn:E; [exact E|].
    destruct (is_installed Σ (life f)); [exact E | reflexivity].
  Qed.

  Lemma nfib_life {N' C' : Type} (nd : forall a b : N', {a = b} + {a <> b}) (tab : C' -> @XComponent N' Σ C')
      (γ0 : @State (@Key N') Σ (@XC N' C')) f : life (nfib nd Σ tab γ0 f) = life f.
  Proof. unfold nfib; destruct (fparent f); [reflexivity|]; destruct (is_installed Σ (life f)); reflexivity. Qed.

  Lemma fnorm_eq {N' C' : Type} (nd : forall a b : N', {a = b} + {a <> b}) (tab : C' -> @XComponent N' Σ C')
      (γ0 : @State (@Key N') Σ (@XC N' C')) n :
    fibers (norm nd Σ tab γ0) n = option_map (nfib nd Σ tab γ0) (fibers γ0 n).
  Proof. reflexivity. Qed.

  Lemma fnorm_some {N' C' : Type} (nd : forall a b : N', {a = b} + {a <> b}) (tab : C' -> @XComponent N' Σ C')
      (γ0 : @State (@Key N') Σ (@XC N' C')) n f' :
    fibers (norm nd Σ tab γ0) n = Some f' -> exists f, fibers γ0 n = Some f /\ f' = nfib nd Σ tab γ0 f.
  Proof.
    cbn [norm with_fibers Calculus.fibers]; destruct (fibers γ0 n) as [f|]; cbn; intros H;
      [injection H as <-; exists f; auto | discriminate].
  Qed.

  Lemma nfib_comp_R (γ : SState) (δ : RState) f1 f2 :
    R γ δ -> WF rdec Σ rprog' δ -> SI name_eq Σ rtab δ -> FibR f1 f2 ->
    fcomp (nfib N_eq_dec Σ source_table γ f1) = psi (fcomp (nfib name_eq Σ rtab δ f2)).
  Proof.
    intros Rl W S (Ec & Ep & _ & L & _); unfold nfib; rewrite Ep.
    destruct (lifeR_props _ _ _ L) as (_ & Ei & _ & _); rewrite Ei.
    destruct (fparent f2); [exact Ec|].
    destruct (is_installed Σ (life f2)); [exact Ec|].
    cbn [Calculus.comp]; rewrite Ec; symmetry; apply rcomp_R; assumption.
  Qed.

  Definition Shape (γ' : SState) (δ' : RState) : Prop :=
    forall n, match fibers γ' n, fibers δ' n with
              | None, None => True
              | Some f1, Some f2 =>
                  fparent f1 = fparent f2 /\ spawns Σ (acc_of Σ (life f1)) = spawns Σ (acc_of Σ (life f2))
              | _, _ => False
              end.

  Lemma shape_norm (γ : SState) (δ : RState) :
    R γ δ -> Shape (norm N_eq_dec Σ source_table γ) (norm name_eq Σ rtab δ).
  Proof.
    intros Rl n; cbn [norm with_fibers Calculus.fibers]; pose proof (r_fib _ _ Rl n) as F.
    destruct (fibers γ n) as [f1|], (fibers δ n) as [f2|]; cbn in F |- *; try contradiction; [|exact I].
    rewrite !nfib_parent, !nfib_life; destruct F as (_ & Ep & _ & L & _); split; [exact Ep|].
    destruct (lifeR_props _ _ _ L) as (_ & _ & _ & Ea); rewrite Ea; apply spawns_upi.
  Qed.

  Lemma cn_to rt (γ' : SState) (δ' : RState) n x : Shape γ' δ' -> CN Σ rt γ' n x -> CN Σ rt δ' n x.
  Proof.
    intros Sh H; induction H as [n f Hn Hp|n f p fp x j Hn Hp Hfp Hx IH Hj].
    - pose proof (Sh n) as E; rewrite Hn in E.
      destruct (fibers δ' n) as [f2|] eqn:H2; [|contradiction]; destruct E as [Ep _].
      apply (cn_root Σ rt δ' n f2 H2); rewrite <- Ep; exact Hp.
    - pose proof (Sh n) as E; rewrite Hn in E.
      destruct (fibers δ' n) as [f2|] eqn:H2; [|contradiction]; destruct E as [Ep _].
      pose proof (Sh p) as Ep'; rewrite Hfp in Ep'.
      destruct (fibers δ' p) as [fp2|] eqn:Hp2; [|contradiction]; destruct Ep' as [_ Es].
      apply (cn_child Σ rt δ' n f2 p fp2 x j H2); [rewrite <- Ep; exact Hp | exact Hp2 | exact IH |].
      unfold SpawnAt in *; rewrite <- Es; exact Hj.
  Qed.

  Lemma cn_from rt (γ' : SState) (δ' : RState) n x : Shape γ' δ' -> CN Σ rt δ' n x -> CN Σ rt γ' n x.
  Proof.
    intros Sh H; induction H as [n f Hn Hp|n f p fp x j Hn Hp Hfp Hx IH Hj].
    - pose proof (Sh n) as E; rewrite Hn in E.
      destruct (fibers γ' n) as [f1|] eqn:H1; [|contradiction]; destruct E as [Ep _].
      apply (cn_root Σ rt γ' n f1 H1); rewrite Ep; exact Hp.
    - pose proof (Sh n) as E; rewrite Hn in E.
      destruct (fibers γ' n) as [f1|] eqn:H1; [|contradiction]; destruct E as [Ep _].
      pose proof (Sh p) as Ep'; rewrite Hfp in Ep'.
      destruct (fibers γ' p) as [fp1|] eqn:Hp1; [|contradiction]; destruct Ep' as [_ Es].
      apply (cn_child Σ rt γ' n f1 p fp1 x j H1); [rewrite Ep; exact Hp | exact Hp1 | exact IH |].
      unfold SpawnAt in *; rewrite Es; exact Hj.
  Qed.

  (** Agreement of two renamed final states gives agreement of the two
      source final states they simulate. *)
  Lemma agree_R l1 l2 (γ1 γ2 : SState) (δ1 δ2 : RState) :
    Bundle γ1 δ1 -> Bundle γ2 δ2 ->
    AgreeL Σ l1 l2 (norm name_eq Σ rtab δ1) (norm name_eq Σ rtab δ2) ->
    AgreeL Σ l1 l2 (norm N_eq_dec Σ source_table γ1) (norm N_eq_dec Σ source_table γ2).
  Proof.
    intros (Wg1 & Sg1 & Wd1 & Sd1 & R1) (Wg2 & Sg2 & Wd2 & Sd2 & R2) (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
    pose proof (shape_norm γ1 δ1 R1) as Sh1; pose proof (shape_norm γ2 δ2 R2) as Sh2.
    assert (Fw : forall (γ : SState) (δ : RState) n f1', R γ δ -> fibers (norm N_eq_dec Σ source_table γ) n = Some f1' ->
              exists f1 f2, fibers γ n = Some f1 /\ fibers δ n = Some f2 /\ FibR f1 f2 /\
                            f1' = nfib N_eq_dec Σ source_table γ f1 /\
                            fibers (norm name_eq Σ rtab δ) n = Some (nfib name_eq Σ rtab δ f2)).
    { intros γ δ n f1' Rl H; destruct (fnorm_some _ _ _ _ _ H) as (f1 & H1 & ->).
      destruct (fib_r γ δ n f1 Rl H1) as (f2 & H2 & F); exists f1, f2.
      split; [exact H1|]; split; [exact H2|]; split; [exact F|]; split; [reflexivity|].
      rewrite fnorm_eq, H2; reflexivity. }
    assert (Bw : forall (γ : SState) (δ : RState) n f2', R γ δ -> fibers (norm name_eq Σ rtab δ) n = Some f2' ->
              exists f1 f2, fibers γ n = Some f1 /\ fibers δ n = Some f2 /\ FibR f1 f2 /\
                            f2' = nfib name_eq Σ rtab δ f2 /\
                            fibers (norm N_eq_dec Σ source_table γ) n = Some (nfib N_eq_dec Σ source_table γ f1)).
    { intros γ δ n f2' Rl H; destruct (fnorm_some _ _ _ _ _ H) as (f2 & H2 & ->).
      destruct (fib_l γ δ n f2 Rl H2) as (f1 & H1 & F); exists f1, f2.
      split; [exact H1|]; split; [exact H2|]; split; [exact F|]; split; [reflexivity|].
      rewrite fnorm_eq, H1; reflexivity. }
    assert (Ia : forall f1 f2 (γ : SState) (δ : RState), FibR f1 f2 ->
              is_active Σ (life (nfib N_eq_dec Σ source_table γ f1)) = is_active Σ (life (nfib name_eq Σ rtab δ f2))).
    { intros f1 f2 γ δ (_ & _ & _ & L & _); rewrite !nfib_life; exact (proj1 (lifeR_props _ _ _ L)). }
    split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]].
    - intros n f H; destruct (Fw γ1 δ1 n f R1 H) as (f1 & f2 & _ & _ & _ & _ & H2).
      destruct (A1 n _ H2) as (x & Hx); exists x; exact (cn_from _ _ _ n x Sh1 Hx).
    - intros n f H; destruct (Fw γ2 δ2 n f R2 H) as (f1 & f2 & _ & _ & _ & _ & H2).
      destruct (A2 n _ H2) as (x & Hx); exists x; exact (cn_from _ _ _ n x Sh2 Hx).
    - intros n x x' H H'; exact (A3 n x x' (cn_to _ _ _ n x Sh1 H) (cn_to _ _ _ n x' Sh1 H')).
    - intros n x x' H H'; exact (A4 n x x' (cn_to _ _ _ n x Sh2 H) (cn_to _ _ _ n x' Sh2 H')).
    - intros x n1 f1' Hx H; destruct (Fw γ1 δ1 n1 f1' R1 H) as (f1 & f2 & _ & _ & F & -> & H2).
      destruct (A5 x n1 _ (cn_to _ _ _ n1 x Sh1 Hx) H2) as (n2 & g2' & Hx2 & G2 & Ec & Ea).
      destruct (Bw γ2 δ2 n2 g2' R2 G2) as (g1 & g2 & _ & _ & FG & -> & G1).
      exists n2, (nfib N_eq_dec Σ source_table γ2 g1); split; [exact (cn_from _ _ _ n2 x Sh2 Hx2)|].
      split; [exact G1|]; split.
      + rewrite (nfib_comp_R γ2 δ2 g1 g2 R2 Wd2 Sd2 FG), Ec; symmetry; exact (nfib_comp_R γ1 δ1 f1 f2 R1 Wd1 Sd1 F).
      + rewrite (Ia g1 g2 γ2 δ2 FG), (Ia f1 f2 γ1 δ1 F); exact Ea.
    - intros x n2 f2' Hx H; destruct (Fw γ2 δ2 n2 f2' R2 H) as (f1 & f2 & _ & _ & F & -> & H2).
      destruct (A6 x n2 _ (cn_to _ _ _ n2 x Sh2 Hx) H2) as (n1 & g2' & Hx1 & G2 & Ec & Ea).
      destruct (Bw γ1 δ1 n1 g2' R1 G2) as (g1 & g2 & _ & _ & FG & -> & G1).
      exists n1, (nfib N_eq_dec Σ source_table γ1 g1); split; [exact (cn_from _ _ _ n1 x Sh1 Hx1)|].
      split; [exact G1|]; split.
      + rewrite (nfib_comp_R γ1 δ1 g1 g2 R1 Wd1 Sd1 FG), Ec; symmetry; exact (nfib_comp_R γ2 δ2 f1 f2 R2 Wd2 Sd2 F).
      + rewrite (Ia g1 g2 γ1 δ1 FG), (Ia f1 f2 γ2 δ2 F); exact Ea.
    - intros k b1 x Hb Hx; cbn [norm with_fibers Calculus.binds] in Hb.
      destruct (r_bind2 _ _ R1 k b1 Hb) as (k' & <- & Hb').
      destruct (A7 k' b1 x Hb' (cn_to _ _ _ _ x Sh1 Hx)) as (b2 & Hb2 & Hx2).
      exists b2; split; [exact (r_bind1 _ _ R2 k' b2 Hb2) | exact (cn_from _ _ _ _ x Sh2 Hx2)].
    - intros k b2 x Hb Hx; cbn [norm with_fibers Calculus.binds] in Hb.
      destruct (r_bind2 _ _ R2 k b2 Hb) as (k' & <- & Hb').
      destruct (A8 k' b2 x Hb' (cn_to _ _ _ _ x Sh2 Hx)) as (b1 & Hb1 & Hx1).
      exists b1; split; [exact (r_bind1 _ _ R1 k' b1 Hb1) | exact (cn_from _ _ _ _ x Sh1 Hx1)].
    - intros k b1 b2 Hb1 Hb2; cbn [norm with_fibers Calculus.binds] in Hb1, Hb2.
      destruct (r_bind2 _ _ R1 k b1 Hb1) as (k1 & <- & H1).
      destruct (r_bind2 _ _ R2 _ b2 Hb2) as (k2 & E2 & H2).
      destruct (wf_bind _ _ _ _ Wd1 k1 b1 H1) as (fo & Ho & _).
      assert (Ho' : fibers (norm name_eq Σ rtab δ1) (owner Σ b1) = Some (nfib name_eq Σ rtab δ1 fo))
        by (rewrite fnorm_eq, Ho; reflexivity).
      destruct (A1 _ _ Ho') as (x & Hx).
      destruct (A7 k1 b1 x H1 Hx) as (b2' & H2' & _).
      pose proof (proj1 (bound_keyok δ2 k2 b2 Wd2 Sd2 H2)) as K2.
      pose proof (bound_inj δ2 k2 k1 b2' Wd2 Sd2 K2 H2' (eq_sym E2)) as ->.
      exact (A9 k2 b1 b2 H1 H2).
  Qed.

  (** ** The source table inherits progress and confluence *)
  Section Inherit.
    Context (clone_eq_dec : forall a b : Clone, {a = b} + {a <> b}).
    Context (rank : C -> nat) (Rb : nat) (roots : C -> Prop).
    Hypothesis increases : forall a b, LexicalAbove N_eq_dec Σ source_table roots a b -> rank a < rank b.
    Hypothesis bounded : forall c, rank c <= Rb.
    Hypothesis valid_contexts : forall a, ContextOf Σ source_table roots (source a) (ancestry a).
    Hypothesis kSub : forall c c', creates c c' ->
      forall y, In y (globals Σ source_table c') -> In y (globals Σ source_table c).

    (** Every component has a root clone with empty ancestry, so
        [valid_contexts] forces every component to be a root: [roots] can
        only be the whole of [C]. The parameter is kept so that the rank
        obligation reads as in [ScopedLexicalRank.v]; see
        [ScopedLexicalPaths.v] for the form with [roots] fixed. *)
    Lemma roots_total c : roots c.
    Proof.
      pose proof (valid_contexts (root c)) as V.
      rewrite root_source, root_ancestry in V. now inversion V.
    Qed.

    Lemma rHrank a b : KAbove Σ rtab a b -> rank (source a) < rank (source b).
    Proof.
      exact (contextual_rank_recovers_kabove N_eq_dec Σ source_table rank roots increases
               source ancestry child slot valid_contexts child_source a b).
    Qed.

    Lemma rkSub a a' : KSpawns Σ rtab a a' -> forall y, In y (globals Σ rtab a') -> In y (globals Σ rtab a).
    Proof.
      intros Sp y; rewrite !(rekey_globals_are_public N_eq_dec Σ source_table source ancestry child slot).
      intros H; apply in_map_iff in H as (y0 & <- & H); apply in_map.
      exact (kSub _ _ (rekey_table_spawns_only_source_children N_eq_dec Σ source_table
                         source ancestry child slot child_source a a' Sp) y0 H).
    Qed.

    (** Progress: a quiescent reachable state of the source table is settled. *)
    Theorem lexical_quiet_settled (γ : SState) :
      KReachable N_eq_dec Σ source_table γ -> kquiet N_eq_dec Σ source_table γ ->
      ksettled N_eq_dec Σ source_table γ.
    Proof.
      intros Rg Q; destruct (sim_reachable γ Rg) as (δ & Rd & B).
      apply (ksettled_R γ δ B).
      exact (kquiet_settled_reachable name_eq Σ clone_eq_dec rtab (fun a => rank (source a)) Rb rHrank
               (fun a => bounded (source a)) rkSub δ Rd (kquiet_R γ δ B Q)).
    Qed.

    Variable Kb : nat.
    Hypothesis kHK : forall c, Termination.Bounded Σ Kb (xbody Σ (source_table c)).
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
    (** The two obligations on pairs of operations are stated on the
        renamed table, whose keys tell apart same-named private provisions. *)
    Hypothesis HRI : forall (k : RK) (a b : Op Σ) (ta tb : nat) (g : St Σ -> St Σ),
      CoPair Σ rprog' k a b -> ta <> tb -> yields (Σ := Σ) a ta g ->
      forall x, After (CoPair Σ rprog' k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
    Hypothesis HCom : forall (k : RK) (a b : Op Σ) (ta tb : nat), CoPair Σ rprog' k a b -> ta <> tb ->
      Commute (Σ := Σ) a ta b tb.

    Lemma rkHK a : Termination.Bounded Σ Kb (xbody Σ (rtab a)).
    Proof.
      cbn [rekey_table xbody]; exact (rekey_program_keeps_bound N_eq_dec Σ source_table source ancestry child
                                        a Kb _ (kHK (source a))).
    Qed.

    Lemma rkTotal a y : In y (xprovs Σ rtab a) -> AllDoneProv Σ y (xbody Σ (rtab a)).
    Proof. exact (rekey_table_preserves_total_provision N_eq_dec Σ source_table source ancestry child slot kTotal a y). Qed.

    (** Termination for the source table: a lifecycle step of the source
        is matched by one of the renamed table, which terminates. *)
    Lemma rktinv_reachable (δ : RState) : KReachable name_eq Σ rtab δ -> KTInv name_eq Σ rtab Kb δ.
    Proof.
      intros [ls H].
      assert (G : forall δ0, KTInv name_eq Σ rtab Kb δ0 -> krun name_eq Σ rtab δ0 ls = Some δ ->
                             KTInv name_eq Σ rtab Kb δ).
      { clear H; induction ls as [|ℓ ls IH]; cbn; intros δ0 I0 H0.
        - injection H0 as <-; exact I0.
        - destruct (rkstep δ0 ℓ) as [δ1|] eqn:Hs; [|discriminate].
          exact (IH δ1 (ktinv_step name_eq Σ clone_eq_dec rtab Kb rkHK δ0 δ1 ℓ I0 Hs) H0). }
      exact (G _ (ktinv_init name_eq Σ rtab Kb) H).
    Qed.

    Lemma acc_back (δ : RState) :
      Acc (KLStepRel name_eq Σ rtab Kb) δ -> KTInv name_eq Σ rtab Kb δ ->
      forall γ : SState, Bundle γ δ -> Acc (KLStepRel N_eq_dec Σ source_table Kb) γ.
    Proof.
      intros A; induction A as [δ _ IH]; intros I γ B.
      constructor; intros γ1 (_ & n & ℓ & Hin & H).
      pose proof (sim_kstep γ δ ℓ B) as S; rewrite H in S.
      destruct (rkstep δ (mapl ℓ)) as [δ1|] eqn:E; cbn in S; [|contradiction].
      apply (IH δ1); [| exact (ktinv_step name_eq Σ clone_eq_dec rtab Kb rkHK δ δ1 _ I E) | exact S].
      exact (conj I (ex_intro _ n (ex_intro _ (mapl ℓ) (conj (lifecycle_map n ℓ Hin) E)))).
    Qed.

    Theorem lexical_termination (γ : SState) :
      KReachable N_eq_dec Σ source_table γ -> Acc (KLStepRel N_eq_dec Σ source_table Kb) γ.
    Proof.
      intros Rg; destruct (sim_reachable γ Rg) as (δ & Rd & B).
      apply (acc_back δ); [| exact (rktinv_reachable δ Rd) | exact B].
      exact (ktermination_reachable name_eq Σ clone_eq_dec rtab Kb rkHK (fun a => rank (source a)) Rb rHrank
               (fun a => bounded (source a)) δ Rd).
    Qed.

    (** No infinite sequence of lifecycle steps of the source table. *)
    Corollary lexical_no_infinite_run (γ : SState) :
      KReachable N_eq_dec Σ source_table γ ->
      ~ exists g : nat -> SState, g 0 = γ /\
          forall i, exists n ℓ, In ℓ (@lifecycle_labels C n) /\ skstep (g i) ℓ = Some (g (S i)).
    Proof.
      intros Rg (g & G0 & Gs).
      assert (Rch : forall i, KReachable N_eq_dec Σ source_table (g i)).
      { induction i as [|i IH]; [rewrite G0; exact Rg|].
        destruct IH as [ls Hl], (Gs i) as (n & ℓ & _ & H).
        exists (ls ++ [ℓ]); revert Hl; generalize (@init SK Σ SX) as γ0.
        induction ls as [|ℓ0 ls IHl]; cbn; intros γ0 Hl.
        - injection Hl as ->; rewrite H; reflexivity.
        - destruct (skstep γ0 ℓ0); [exact (IHl _ Hl) | discriminate]. }
      assert (A : forall x, Acc (KLStepRel N_eq_dec Σ source_table Kb) x -> forall i, g i = x -> False).
      { intros x Hx; induction Hx as [x _ IHx]; intros i Ei.
        refine (IHx (g (S i)) _ (S i) eq_refl).
        rewrite <- Ei; split; [|exact (Gs i)].
        destruct (Rch i) as [ls Hl].
        assert (G : forall γ0, KTInv N_eq_dec Σ source_table Kb γ0 ->
                               krun N_eq_dec Σ source_table γ0 ls = Some (g i) ->
                               KTInv N_eq_dec Σ source_table Kb (g i)).
        { clear Hl; induction ls as [|ℓ ls IH]; cbn; intros γ0 I0 H0.
          - injection H0 as <-; exact I0.
          - destruct (skstep γ0 ℓ) as [γ1|] eqn:Hs; [|discriminate].
            exact (IH γ1 (ktinv_step N_eq_dec Σ C_eq_dec source_table Kb kHK γ0 γ1 ℓ I0 Hs) H0). }
        exact (G _ (ktinv_init N_eq_dec Σ source_table Kb) Hl). }
      exact (A γ (lexical_termination γ Rg) 0 G0).
    Qed.

    (** Confluence under interleaved orchestration, for the source table. *)
    Theorem lexical_dynamic_agree ins1 ins2 (γ1 γ2 : SState) rs1 rs2 :
      KDRun N_eq_dec Σ source_table (@init SK Σ SX) [] ins1 γ1 rs1 ->
      KDRun N_eq_dec Σ source_table (@init SK Σ SX) [] ins2 γ2 rs2 ->
      scomps ins1 = scomps ins2 ->
      kquiet N_eq_dec Σ source_table γ1 -> kquiet N_eq_dec Σ source_table γ2 ->
      Confluence.NoFailed Σ γ1 -> Confluence.NoFailed Σ γ2 ->
      AgreeL Σ (slab rs1 ins1) (slab rs2 ins2) (norm N_eq_dec Σ source_table γ1) (norm N_eq_dec Σ source_table γ2) /\
      (forall y, select N_eq_dec Σ source_table γ1 y = select N_eq_dec Σ source_table γ2 y /\
                 tied N_eq_dec Σ source_table γ1 y = tied N_eq_dec Σ source_table γ2 y).
    Proof.
      intros R1 R2 Es Q1 Q2 NF1 NF2.
      destruct (sim_kdrun _ _ _ _ _ R1 _ bundle_init) as (δ1 & D1 & B1).
      destruct (sim_kdrun _ _ _ _ _ R2 _ bundle_init) as (δ2 & D2 & B2).
      assert (Es' : scomps (map mapi ins1) = scomps (map mapi ins2)) by (rewrite !scomps_map, Es; reflexivity).
      destruct (kdynamic_agree name_eq Σ rtab Kb rkHK (fun a => rank (source a)) Rb rHrank
                  (fun a => bounded (source a)) rkTotal rkSub Hwb HUI HTI HRI HCom
                  (map mapi ins1) (map mapi ins2) δ1 δ2 rs1 rs2 D1 D2 Es'
                  (kquiet_R γ1 δ1 B1 Q1) (kquiet_R γ2 δ2 B2 Q2)
                  (nofailed_R γ1 δ1 (proj2 (proj2 (proj2 (proj2 B1)))) NF1)
                  (nofailed_R γ2 δ2 (proj2 (proj2 (proj2 (proj2 B2)))) NF2)) as [A Sel].
      rewrite !slab_map in A.
      split; [exact (agree_R _ _ γ1 γ2 δ1 δ2 B1 B2 A)|].
      intros y; destruct B1 as (_ & _ & Wd1 & Sd1 & Rl1), B2 as (_ & _ & Wd2 & Sd2 & Rl2).
      destruct (select_R γ1 δ1 y Rl1 Wd1 Sd1) as [E1 T1], (select_R γ2 δ2 y Rl2 Wd2 Sd2) as [E2 T2].
      destruct (Sel (PublicName y)) as [E T]; rewrite <- E1, <- E2, <- T1, <- T2; auto.
    Qed.

    Corollary lexical_dynamic_confluence ins (γ1 γ2 : SState) rs1 rs2 :
      KDRun N_eq_dec Σ source_table (@init SK Σ SX) [] ins γ1 rs1 ->
      KDRun N_eq_dec Σ source_table (@init SK Σ SX) [] ins γ2 rs2 ->
      kquiet N_eq_dec Σ source_table γ1 -> kquiet N_eq_dec Σ source_table γ2 ->
      Confluence.NoFailed Σ γ1 -> Confluence.NoFailed Σ γ2 ->
      AgreeL Σ (slab rs1 ins) (slab rs2 ins) (norm N_eq_dec Σ source_table γ1) (norm N_eq_dec Σ source_table γ2) /\
      (forall y, select N_eq_dec Σ source_table γ1 y = select N_eq_dec Σ source_table γ2 y /\
                 tied N_eq_dec Σ source_table γ1 y = tied N_eq_dec Σ source_table γ2 y).
    Proof. intros R1 R2; exact (lexical_dynamic_agree ins ins γ1 γ2 rs1 rs2 R1 R2 eq_refl). Qed.

    Corollary lexical_static_assembly ins (γ γs : SState) rs rss :
      KDRun N_eq_dec Σ source_table (@init SK Σ SX) [] ins γ rs ->
      KDRun N_eq_dec Σ source_table (@init SK Σ SX) [] (map IIns (scomps ins)) γs rss ->
      kquiet N_eq_dec Σ source_table γ -> kquiet N_eq_dec Σ source_table γs ->
      Confluence.NoFailed Σ γ -> Confluence.NoFailed Σ γs ->
      AgreeL Σ (slab rs ins) (slab rss (map IIns (scomps ins))) (norm N_eq_dec Σ source_table γ)
             (norm N_eq_dec Σ source_table γs) /\
      (forall y, select N_eq_dec Σ source_table γ y = select N_eq_dec Σ source_table γs y /\
                 tied N_eq_dec Σ source_table γ y = tied N_eq_dec Σ source_table γs y).
    Proof.
      intros R Rs; apply (lexical_dynamic_agree ins _ γ γs rs rss R Rs).
      rewrite scomps_static; reflexivity.
    Qed.

    (** ** Lifecycle-only completions of an orchestrated start

        [kspawn_confluence] and [kcontrol_confluence] compare two
        lifecycle-only runs from a common start that satisfies an
        invariant. Here the start is the end of an orchestrated execution
        of the source table (for example a prefix that only inserts
        roots); the invariant then holds on the renamed side. *)
    Lemma klrun_sim (γ γ' : SState) :
      KLRun N_eq_dec Σ source_table γ γ' ->
      forall δ, Bundle γ δ -> exists δ', KLRun name_eq Σ rtab δ δ' /\ Bundle γ' δ'.
    Proof.
      induction 1 as [γ|γ n ℓ γ1 γ2 Hl Hs Rn IH]; intros δ B.
      - exists δ; split; [constructor|exact B].
      - pose proof (sim_kstep γ δ ℓ B) as S; rewrite Hs in S.
        destruct (rkstep δ (mapl ℓ)) as [δ1|] eqn:E; cbn in S; [|contradiction].
        destruct (IH δ1 S) as (δ2 & Rn2 & B2).
        exists δ2; split; [econstructor; [exact (lifecycle_map n ℓ Hl)|exact E|exact Rn2]|exact B2].
    Qed.

    (** Confluence with startup spawns and service state, for the source table. *)
    Theorem lexical_spawn_confluence ins rs (γ0 γ1 γ2 : SState) :
      KDRun N_eq_dec Σ source_table (@init SK Σ SX) [] ins γ0 rs ->
      KLRun N_eq_dec Σ source_table γ0 γ1 -> KLRun N_eq_dec Σ source_table γ0 γ2 ->
      kquiet N_eq_dec Σ source_table γ1 -> kquiet N_eq_dec Σ source_table γ2 ->
      Confluence.NoFailed Σ γ1 -> Confluence.NoFailed Σ γ2 ->
      Agree Σ (norm N_eq_dec Σ source_table γ1) (norm N_eq_dec Σ source_table γ2) /\
      (forall y, select N_eq_dec Σ source_table γ1 y = select N_eq_dec Σ source_table γ2 y /\
                 tied N_eq_dec Σ source_table γ1 y = tied N_eq_dec Σ source_table γ2 y).
    Proof.
      intros D L1 L2 Q1 Q2 NF1 NF2.
      destruct (sim_kdrun _ _ _ _ _ D _ bundle_init) as (δ0 & D0 & B0).
      assert (SL0 : SLInv Σ (@init RK Σ RX)) by (split; intros; discriminate).
      destruct (kdrun_inv name_eq Σ rtab Kb rkHK (fun a => rank (source a)) rHrank rkTotal Hwb HUI HTI HRI HCom
                  _ _ _ _ _ [] D0 (kledger_init Σ rtab) (pinv_init rdec Σ rprog' Kb) SL0 (si_init name_eq Σ rtab))
        as (_ & P0 & S0 & I0).
      destruct (klrun_sim γ0 γ1 L1 δ0 B0) as (δ1 & Rn1 & B1).
      destruct (klrun_sim γ0 γ2 L2 δ0 B0) as (δ2 & Rn2 & B2).
      destruct (kspawn_confluence name_eq Σ rtab Kb rkHK (fun a => rank (source a)) Rb rHrank
                  (fun a => bounded (source a)) rkTotal rkSub Hwb HUI HTI HRI HCom
                  δ0 δ1 δ2 P0 S0 I0 Rn1 Rn2 (kquiet_R γ1 δ1 B1 Q1) (kquiet_R γ2 δ2 B2 Q2)
                  (nofailed_R γ1 δ1 (proj2 (proj2 (proj2 (proj2 B1)))) NF1)
                  (nofailed_R γ2 δ2 (proj2 (proj2 (proj2 (proj2 B2)))) NF2)) as [A Sel].
      split; [exact (agree_R _ _ γ1 γ2 δ1 δ2 B1 B2 A)|].
      intros y; destruct B1 as (_ & _ & Wd1 & Sd1 & Rl1), B2 as (_ & _ & Wd2 & Sd2 & Rl2).
      destruct (select_R γ1 δ1 y Rl1 Wd1 Sd1) as [E1 T1], (select_R γ2 δ2 y Rl2 Wd2 Sd2) as [E2 T2].
      destruct (Sel (PublicName y)) as [E T]; rewrite <- E1, <- E2, <- T1, <- T2; auto.
    Qed.

    (** Control confluence, for a source table without spawn. It needs no
        service obligation. *)
    Hypothesis kNoSpawn : forall c c', ~ SpawnIn Σ c' (xbody Σ (source_table c)).

    Lemma rkNoSpawn a b : ~ SpawnIn Σ b (xbody Σ (rtab a)).
    Proof.
      intros H; cbn [rekey_table xbody] in H.
      destruct (rekey_program_spawns_from_source N_eq_dec Σ source_table source ancestry child a _ b H)
        as (o & Ho & _).
      exact (kNoSpawn _ _ Ho).
    Qed.

    Lemma dom_R (γ : SState) (δ : RState) n :
      R γ δ -> ((exists f, fibers γ n = Some f) <-> (exists f, fibers δ n = Some f)).
    Proof.
      intros Rl; pose proof (r_fib _ _ Rl n) as F.
      destruct (fibers γ n), (fibers δ n); cbn in F; try contradiction;
        split; intros [x E]; first [discriminate | eexists; reflexivity].
    Qed.

    Theorem lexical_control_confluence ins rs (γ0 γ1 γ2 : SState) :
      KDRun N_eq_dec Σ source_table (@init SK Σ SX) [] ins γ0 rs ->
      KLRun N_eq_dec Σ source_table γ0 γ1 -> KLRun N_eq_dec Σ source_table γ0 γ2 ->
      kquiet N_eq_dec Σ source_table γ1 -> kquiet N_eq_dec Σ source_table γ2 ->
      Confluence.NoFailed Σ γ1 -> Confluence.NoFailed Σ γ2 ->
      (forall n, (exists f, fibers γ1 n = Some f) <-> (exists f, fibers γ2 n = Some f)) /\
      (forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
         base (fcomp f1) = base (fcomp f2) /\ scope (fcomp f1) = scope (fcomp f2) /\
         env (fcomp f1) = env (fcomp f2) /\ Calculus.is_active Σ (life f1) = Calculus.is_active Σ (life f2) /\
         (Calculus.is_active Σ (life f1) = true -> sel (fcomp f1) = sel (fcomp f2))) /\
      (forall k, option_map (Calculus.owner Σ) (binds γ1 k) = option_map (Calculus.owner Σ) (binds γ2 k)) /\
      (forall y, candidates N_eq_dec Σ source_table γ1 y = candidates N_eq_dec Σ source_table γ2 y).
    Proof.
      intros D L1 L2 Q1 Q2 NF1 NF2.
      destruct (sim_kdrun _ _ _ _ _ D _ bundle_init) as (δ0 & D0 & B0).
      assert (I0 : KCInv name_eq Σ rtab Kb δ0)
        by exact (kdrun_kcinv name_eq Σ rtab Kb rkHK (fun a => rank (source a)) rHrank rkNoSpawn rkTotal
                    _ _ _ _ _ D0 (kcinv_init name_eq Σ rtab Kb)).
      destruct (klrun_sim γ0 γ1 L1 δ0 B0) as (δ1 & Rn1 & B1).
      destruct (klrun_sim γ0 γ2 L2 δ0 B0) as (δ2 & Rn2 & B2).
      destruct (kcontrol_confluence name_eq Σ rtab Kb rkHK (fun a => rank (source a)) Rb rHrank
                  (fun a => bounded (source a)) rkNoSpawn rkTotal rkSub
                  δ0 δ1 δ2 I0 Rn1 Rn2 (kquiet_R γ1 δ1 B1 Q1) (kquiet_R γ2 δ2 B2 Q2)
                  (nofailed_R γ1 δ1 (proj2 (proj2 (proj2 (proj2 B1)))) NF1)
                  (nofailed_R γ2 δ2 (proj2 (proj2 (proj2 (proj2 B2)))) NF2))
        as (Dom & Fib & Own & Cand).
      destruct B1 as (_ & _ & Wd1 & Sd1 & Rl1), B2 as (_ & _ & Wd2 & Sd2 & Rl2).
      split; [|split; [|split]].
      - intros n. rewrite (dom_R γ1 δ1 n Rl1), (dom_R γ2 δ2 n Rl2). exact (Dom n).
      - intros n f1 f2 H1 H2.
        destruct (fib_r γ1 δ1 n f1 Rl1 H1) as (g1 & G1 & (C1 & _ & _ & LR1 & _)).
        destruct (fib_r γ2 δ2 n f2 Rl2 H2) as (g2 & G2 & (C2 & _ & _ & LR2 & _)).
        destruct (Fib n g1 g2 G1 G2) as (Eb & Es & Ee & Ea & Esel).
        destruct (lifeR_props _ _ _ LR1) as (A1 & _), (lifeR_props _ _ _ LR2) as (A2 & _).
        rewrite C1, C2; cbn [psi base scope env sel]. rewrite A1, A2.
        split; [now rewrite Eb|]. split; [exact Es|]. split; [now rewrite Ee|]. split; [exact Ea|].
        intros Act; now rewrite (Esel Act).
      - intros k1.
        destruct (binds γ1 k1) as [b1|] eqn:H1.
        + destruct (r_bind2 _ _ Rl1 k1 b1 H1) as (k & <- & K1).
          pose proof (Own k) as O; rewrite K1 in O.
          destruct (binds δ2 k) as [b2|] eqn:K2; cbn in O; [|discriminate].
          rewrite (r_bind1 _ _ Rl2 k b2 K2). exact O.
        + destruct (binds γ2 k1) as [b2|] eqn:H2; [|reflexivity].
          destruct (r_bind2 _ _ Rl2 k1 b2 H2) as (k & <- & K2).
          pose proof (Own k) as O; rewrite K2 in O.
          destruct (binds δ1 k) as [b1|] eqn:K1; cbn in O; [|discriminate].
          rewrite (r_bind1 _ _ Rl1 k b1 K1) in H1; discriminate.
      - intros y.
        destruct (rekey_candidates_keep_selection N_eq_dec Σ source_table source ancestry child slot
                    C_eq_dec γ1 δ1 y (visible_providers γ1 δ1 Rl1 Wd1 Sd1)) as (E1 & _).
        destruct (rekey_candidates_keep_selection N_eq_dec Σ source_table source ancestry child slot
                    C_eq_dec γ2 δ2 y (visible_providers γ2 δ2 Rl2 Wd2 Sd2)) as (E2 & _).
        rewrite <- E1, <- E2. exact (Cand (PublicName y)).
    Qed.
  End Inherit.
End LexicalSim.
