(** * Hygienic keys with optional dependencies and intersection lifetimes

    The three extensions at once (keys/DESIGN.md, section 7). A component
    has optional exported dependencies (as in [KeysOptional]) and handler
    families (as in [KeysIntersect]). The construction composes the two
    table constructions: a fiber's base component is a pair [(c, S)], [S]
    the optional names present at its last begin ([KeysOptional.C']), and
    the keys table at payload [x] is [KeysOptional.xprog' (oprogE x)], the
    optional construction applied to the components with handler families
    instantiated at [x] ([oprogE]). Read the other way it is
    [KeysIntersect.tableE iprogT x], the intersection construction applied
    to the pair components ([iprogT]); the two are the same table
    ([tables_agree]), which is the order-independence of
    docs/calculus/DIRECT-SEMANTICS.md, section 6.

    The rules:
    - [T-Begin n]: re-choose presence ([KeysOptional.orecomp]), then let a
      reaction child choose what it did not inherit ([KeysIntersect.own]),
      then the keys [X-Begin];
    - [T-Step], [T-Divert], [T-Leave] and every other label: the rule of
      [KeysOptional] (the keys rule while the presence is current, the
      forced reload otherwise), on the table with no handlers;
    - [T-React n i e]: the keys [X-React] on the table at [Some e].

    Results:
    - [ktstep_cases]: every step is a keys step of one of the tables,
      possibly after [orecomp] and [own], or a core step (the forced
      reload);
    - [ktpreservation], [ktwf_reachable]: the core invariant [WF] holds
      along every execution;
    - [ktstep_intersect], [ktrun_intersect_init]: with no optional
      dependency, the composition is [KeysIntersect] over the pair
      components (whose [(c, [])] is the intersection component of [c],
      [iprogT_noopt]), step by step at every state of [Unchosen] and so on
      every word from the initial state, refusal included; [Unchosen]
      holds along every execution ([ktunchosen_reachable]);
    - [ktstep_optional]: when handlers do not look at the payload and the
      state is [KeysIntersect.Resolved], the step is the [KeysOptional]
      step (a reaction at any payload);
    - [ktresolved_reachable], [ktrun_optional_init]: under the link
      condition [TLinked] (the [kSub] of [KeysIntersect.Linked], on required
      exported dependencies, for every presence) and [OptNotReq] (optional
      names are not required ones too, the assumption of
      [KeysOptional.orecomp]), every reachable state is [Resolved]; so with
      handlers that do not look at the payload the composition runs every
      word of [KeysOptional] as [KeysOptional] does, refusal included.

    Termination and progress are in [KeysTripleLive.v], confluence of
    lifecycle runs in [KeysTripleConf.v].
    External reads ([KeysAsync]) are a per-world unfolding of bodies, which
    commutes with both table constructions as [KeysAsync.unfold_elift]
    does with the keys one; it is not written out. Nothing in the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool.
From Cordis Require Import Prelude Service Calculus Preservation Progress CatalogExtension.
From CordisKeys Require Import Scoped KeysOptional KeysIntersect.
Import ListNotations.

Section KeysTriple.
  Context {N : Type} (N_eq_dec : forall x y : N, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} {E : Type}.

  (** ** Components *)
  Record TComponent : Type := mkT {
    tdeps : list (@Dep N);
    topt : list N;                        (* optional, exported names *)
    tprivs : list N;
    texports : list N;
    tprio : N -> nat;
    tbody : (N -> bool) -> @Prog N Σ C;   (* by presence of the optional names *)
    treacts : list (E -> C);              (* handler families *)
    tinst : nat
  }.

  Context (tprog : C -> TComponent).

  Local Notation C2 := (@KeysOptional.C' N C).

  (** Optional components, handler families instantiated at [x]. *)
  Definition oprogE (x : option E) (c : C) : @OComponent N Σ C :=
    let t := tprog c in
    mkO Σ (tdeps t) (topt t) (tprivs t) (texports t) (tprio t) (tbody t)
        (match x with Some e => map (fun h => h e) (treacts t) | None => [] end) (tinst t).

  Local Notation oN := (oprogE None).

  (** Intersection components over pairs. *)
  Definition iprogT (x : C2) : @IComponent N Σ C2 E :=
    let t := tprog (fst x) in
    mkI Σ (tdeps t ++ map Global (chosen N_eq_dec Σ oN (fst x) (snd x))) (tprivs t) (texports t) (tprio t)
        (@olift N Σ C (tbody t (fun y => nmem N_eq_dec y (snd x))))
        (map (fun h e => (h e, [])) (treacts t)) (tinst t).

  Local Notation tab x := (xprog' N_eq_dec Σ (oprogE x)).

  (** The two orders of construction give the same table. *)
  Theorem tables_agree x : tableE Σ iprogT x = tab x.
  Proof.
    apply functional_extensionality; intros [c S].
    unfold tableE, iprogT, xprog', oprogE; cbn.
    destruct x as [e|]; [|reflexivity].
    rewrite !map_map; reflexivity.
  Qed.

  Local Notation XC := (@XC N C2).
  Local Notation Key := (@Key N).
  Local Notation State := (@State Key Σ XC).
  Local Notation Fiber := (@Fiber Key Σ XC).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation kdec := (key_eq_dec N_eq_dec).
  Local Notation kstepT x := (Scoped.kstep N_eq_dec Σ (tab x)).
  Local Notation progT x := (Scoped.prog' N_eq_dec Σ (tab x)).
  Local Notation WF := (WF kdec Σ (progT None)).
  Local Notation orecomp := (orecomp N_eq_dec Σ oN).
  Local Notation own := (own N_eq_dec Σ iprogT).

  (** ** Rules *)
  Inductive TLabel : Type :=
  | TCore (ℓ : @Label C)
  | TReact (n i : nat) (e : E).

  Definition ktstep (γ : State) (ℓ : TLabel) : option State :=
    match ℓ with
    | TCore (LBegin n) =>
        match fibers γ n with
        | Some f =>
            match life f with
            | Inactive _ None =>
                let γ1 := orecomp γ n f in
                match fibers γ1 n with
                | Some f1 => kstepT None (own γ1 n f1) (LBegin n)
                | None => None
                end
            | _ => None
            end
        | None => None
        end
    | TCore ℓ => kostep N_eq_dec Σ oN γ ℓ
    | TReact n i e => kostep N_eq_dec Σ (oprogE (Some e)) γ (OReact n i)
    end.

  Fixpoint ktrun (γ : State) (ls : list TLabel) : option State :=
    match ls with
    | [] => Some γ
    | ℓ :: ls' => match ktstep γ ℓ with Some γ' => ktrun γ' ls' | None => None end
    end.

  Definition KTReachable (γ : State) : Prop := exists ls, ktrun (@init Key Σ XC) ls = Some γ.

  Lemma fibers_orecomp (γ : State) n f :
    exists f1, fibers (orecomp γ n f) n = Some f1 /\ life f1 = life f /\
               Calculus.parent Σ f1 = Calculus.parent Σ f /\ fst (base (fcomp f1)) = fst (base (fcomp f)).
  Proof.
    unfold KeysOptional.orecomp; cbn; unfold fupd; rewrite Nat.eqb_refl.
    eexists; split; [reflexivity|]; cbn; auto.
  Qed.

  (** ** Correspondence *)
  Theorem ktstep_cases (γ γ' : State) ℓ :
    ktstep γ ℓ = Some γ' ->
    (exists x l, kstepT x γ l = Some γ') \/
    (exists n f f1, ℓ = TCore (LBegin n) /\ fibers γ n = Some f /\ life f = Inactive Σ None /\
       fibers (orecomp γ n f) n = Some f1 /\ kstepT None (own (orecomp γ n f) n f1) (LBegin n) = Some γ') \/
    (exists l', step kdec Σ (progT None) γ l' = Some γ').
  Proof.
    destruct ℓ as [ℓ|n i e]; cbn [ktstep].
    - intros H.
      assert (Gen : kostep N_eq_dec Σ oN γ ℓ = Some γ' ->
                (exists x l, kstepT x γ l = Some γ') \/ (exists n, ℓ = LBegin n) \/
                (exists l', step kdec Σ (progT None) γ l' = Some γ')).
      { intros S; destruct (kostep_cases N_eq_dec Σ oN γ γ' ℓ S) as [S'|[(n & f & -> & _)|S']].
        - left; exists None, (olab ℓ); exact S'.
        - right; left; exists n; reflexivity.
        - right; right; exact S'. }
      destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n];
        try (destruct (Gen H) as [A|[(n0 & Q)|B]]; [left; exact A | discriminate Q | right; right; exact B]).
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [[z|]| | |] eqn:Hl; try discriminate.
      destruct (fibers (orecomp γ n f) n) as [f1|] eqn:H1; [|discriminate].
      right; left; exists n, f, f1; auto.
    - intros H; left; exists (Some e), (OReact n i); exact H.
  Qed.

  (** ** Safety *)
  Lemma wf_tab x y (γ : State) : Preservation.WF kdec Σ (progT x) γ -> Preservation.WF kdec Σ (progT y) γ.
  Proof. intros W; destruct W; split; assumption. Qed.

  Lemma wf_own' (γ : State) n f : WF γ -> fibers γ n = Some f -> life f = Inactive Σ None -> WF (own γ n f).
  Proof.
    intros W Hn Hl; pose proof (wf_own N_eq_dec Σ iprogT γ n f) as H.
    rewrite tables_agree in H; exact (H W Hn Hl).
  Qed.

  Theorem ktpreservation (γ γ' : State) ℓ : WF γ -> ktstep γ ℓ = Some γ' -> WF γ'.
  Proof.
    intros W H.
    destruct (ktstep_cases γ γ' ℓ H) as [(x & l & S)|[(n & f & f1 & _ & Hn & Hl & H1 & S)|(l' & S)]].
    - apply (wf_tab x None).
      exact (Scoped.kpreservation N_eq_dec Σ (tab x) γ γ' l (wf_tab None x γ W) S).
    - destruct (fibers_orecomp γ n f) as (f2 & H2 & El & _); rewrite H1 in H2; injection H2 as <-.
      refine (Scoped.kpreservation N_eq_dec Σ (tab None) _ γ' _ _ S).
      apply wf_own'; [exact (wf_orecomp N_eq_dec Σ oN γ n f W Hn Hl) | exact H1 | rewrite El; exact Hl].
    - exact (preservation kdec Σ _ γ γ' l' W S).
  Qed.

  Theorem ktwf_reachable (γ : State) : KTReachable γ -> WF γ.
  Proof.
    intros [ls H].
    assert (G : forall γ0, WF γ0 -> ktrun γ0 ls = Some γ -> WF γ).
    { clear H; induction ls as [|ℓ ls IH]; cbn; intros γ0 W0 H0.
      - injection H0 as <-; exact W0.
      - destruct (ktstep γ0 ℓ) as [γ1|] eqn:Hs; [|discriminate].
        exact (IH γ1 (ktpreservation γ0 γ1 ℓ W0 Hs) H0). }
    exact (G _ (wf_init kdec Σ _) H).
  Qed.

  (** ** No optional dependency: the composition is [KeysIntersect] *)
  Definition TNoOpt : Prop := forall c, topt (tprog c) = [].

  Lemma noopt_E x : TNoOpt -> NoOptional Σ (oprogE x).
  Proof. intros H c; exact (H c). Qed.

  (** [(c, [])] is the intersection component of [c]. *)
  Lemma iprogT_noopt c :
    iprogT (c, []) = mkI Σ (tdeps (tprog c)) (tprivs (tprog c)) (texports (tprog c)) (tprio (tprog c))
                         (@olift N Σ C (tbody (tprog c) (fun _ => false)))
                         (map (fun h e => (h e, [])) (treacts (tprog c))) (tinst (tprog c)).
  Proof. unfold iprogT, chosen; cbn; rewrite app_nil_r; reflexivity. Qed.

  Definition tlabI (ℓ : TLabel) : @KILabel C2 E :=
    match ℓ with
    | TCore l => KCore (olab l)
    | TReact n i e => KReact n i e
    end.

  Theorem ktstep_intersect (γ : State) ℓ :
    TNoOpt -> Unchosen Σ γ -> ktstep γ ℓ = kistep N_eq_dec Σ iprogT γ (tlabI ℓ).
  Proof.
    intros No U.
    destruct ℓ as [ℓ|n i e]; cbn [ktstep tlabI kistep].
    - destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [olab kistep];
        try (rewrite (kostep_conservative N_eq_dec Σ oN γ _ (noopt_E None No) U), tables_agree; reflexivity).
      destruct (fibers γ n) as [f|] eqn:Hn; [|reflexivity].
      destruct (life f) as [[z|]| | |]; try reflexivity.
      rewrite (orecomp_noopt N_eq_dec Σ oN γ n f (noopt_E None No) U Hn), Hn, tables_agree; reflexivity.
    - rewrite tables_agree; reflexivity.
  Qed.

  Local Notation CS := (catalog_state Σ (@Unc N C)).

  Lemma cs_own (γ : State) n f : CS γ -> fibers γ n = Some f -> CS (own γ n f).
  Proof.
    intros H Hn; unfold KeysIntersect.own.
    destruct (reaction_scope (scope (fcomp f))); [|exact H].
    refine (cs_refiber Σ γ n f (mkXC _ _ _ _ _) H Hn eq_refl).
  Qed.

  Lemma cs_ktstep (γ γ' : State) ℓ : TNoOpt -> CS γ -> ktstep γ ℓ = Some γ' -> CS γ'.
  Proof.
    intros No H S.
    pose proof (cs_unchosen Σ γ H) as U.
    destruct ℓ as [ℓ|n i e]; cbn [ktstep] in S.
    - destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n];
        try (rewrite (kostep_conservative N_eq_dec Σ oN γ _ (noopt_E None No) U) in S;
             exact (cs_kstep N_eq_dec Σ oN γ γ' _ H S)).
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [[z|]| | |]; try discriminate.
      rewrite (orecomp_noopt N_eq_dec Σ oN γ n f (noopt_E None No) U Hn), Hn in S.
      exact (cs_kstep N_eq_dec Σ oN _ γ' (LBegin n) (cs_own γ n f H Hn) S).
    - exact (cs_kstep N_eq_dec Σ (oprogE (Some e)) γ γ' (OReact n i) H S).
  Qed.

  Theorem ktrun_intersect (γ : State) ls :
    TNoOpt -> CS γ -> ktrun γ ls = kirun N_eq_dec Σ iprogT γ (map tlabI ls).
  Proof.
    intros No; revert γ; induction ls as [|ℓ ls IH]; intros γ H; [reflexivity|]; cbn [ktrun kirun map].
    rewrite <- (ktstep_intersect γ ℓ No (cs_unchosen Σ γ H)).
    destruct (ktstep γ ℓ) as [γ'|] eqn:S; [|reflexivity].
    exact (IH γ' (cs_ktstep γ γ' ℓ No H S)).
  Qed.

  Corollary ktrun_intersect_init ls :
    TNoOpt -> ktrun (@init Key Σ XC) ls = kirun N_eq_dec Σ iprogT (@init Key Σ XC) (map tlabI ls).
  Proof. intros No; exact (ktrun_intersect _ ls No (catalog_state_init Σ _)). Qed.

  Theorem ktunchosen_reachable (γ : State) : TNoOpt -> KTReachable γ -> Unchosen Σ γ.
  Proof.
    intros No [ls H]; apply cs_unchosen.
    assert (G : forall γ0, CS γ0 -> ktrun γ0 ls = Some γ -> CS γ).
    { clear H; induction ls as [|ℓ ls IH]; cbn; intros γ0 C0 H0.
      - injection H0 as <-; exact C0.
      - destruct (ktstep γ0 ℓ) as [γ1|] eqn:S; [|discriminate].
        exact (IH γ1 (cs_ktstep γ0 γ1 ℓ No C0 S) H0). }
    exact (G _ (catalog_state_init Σ _) H).
  Qed.

  (** ** Handlers that do not look at the payload: the composition is [KeysOptional] *)

  (** Re-choosing presence keeps every entry resolved: a child takes for
      its present optional names what its parent resolves. *)
  Lemma resolved_orecomp (γ : State) n f :
    Resolved Σ γ -> fibers γ n = Some f -> Resolved Σ (orecomp γ n f).
  Proof.
    intros Rs Hn m fm Hm; unfold KeysOptional.orecomp in Hm; cbn in Hm; unfold fupd in Hm.
    destruct (Nat.eqb_spec m n) as [->|]; [|exact (Rs m fm Hm)].
    injection Hm as <-; cbn [Calculus.comp sel].
    pose proof (Rs n f Hn) as R0.
    destruct (Calculus.parent Σ f) as [q|] eqn:Hp; [|exact R0].
    rewrite forallb_app; apply andb_true_iff; split.
    - rewrite forallb_forall in R0 |- *; intros p Hp'; apply filter_In in Hp' as [Hp' _]; exact (R0 p Hp').
    - apply forallb_forall; intros p Hp'; apply in_map_iff in Hp' as (y & <- & Hy).
      unfold chosen in Hy; apply filter_In in Hy as [Hy _].
      unfold expected in Hy; rewrite Hp in Hy; apply filter_In in Hy as [_ Hy].
      unfold resolved_in in Hy; cbn; unfold assoc_or.
      destruct (assoc N_eq_dec y (parent_sel Σ γ f)) as [[|g s]|]; [discriminate | reflexivity | discriminate].
  Qed.

  Lemma kostep_tab x y (γ : State) ℓ :
    (forall n i, ℓ <> OReact n i) -> kostep N_eq_dec Σ (oprogE x) γ ℓ = kostep N_eq_dec Σ (oprogE y) γ ℓ.
  Proof. intros H; destruct ℓ; try reflexivity; exfalso; eapply H; reflexivity. Qed.

  Context (op : C -> @OComponent N Σ C).
  Hypothesis op_agrees : forall e, oprogE (Some e) = op.

  (** Given any payload [e0], at a state where every inherited entry is
      resolved, a step of the composition is the [KeysOptional] step over
      [op]: a reaction at any payload, every other label as it is. *)
  Theorem ktstep_optional (e0 : E) (γ : State) :
    Resolved Σ γ ->
    (forall ℓ, (forall n i, ℓ <> OReact n i) -> ktstep γ (TCore ℓ) = kostep N_eq_dec Σ op γ ℓ) /\
    (forall n i e, ktstep γ (TReact n i e) = kostep N_eq_dec Σ op γ (OReact n i)).
  Proof.
    intros Rs; split.
    - intros ℓ NR; rewrite <- (op_agrees e0), <- (kostep_tab None (Some e0) γ ℓ NR).
      destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [ktstep]; try reflexivity.
      cbn [kostep]; destruct (fibers γ n) as [f|] eqn:Hn; [|reflexivity].
      destruct (life f) as [[z|]| | |]; try reflexivity.
      destruct (fibers_orecomp γ n f) as (f1 & H1 & _); rewrite H1.
      rewrite (own_resolved N_eq_dec Σ iprogT _ n f1 (resolved_orecomp γ n f Rs Hn) H1); reflexivity.
    - intros n i e; cbn [ktstep]; rewrite (op_agrees e); reflexivity.
  Qed.

  (** ** [Resolved] along executions *)

  (** The names a component depends on through the exported namespace, as
      declared (required ones). *)
  Definition tglobals (c : C) : list N :=
    omap (fun d => match d with Global y => Some y | Local _ => None end) (tdeps (tprog c)).

  Local Notation glT := (Scoped.globals Σ (tableE Σ iprogT None)).
  Local Notation RS := (gstate Σ (@rold N C2) (rready Σ iprogT)).

  Lemma omap_app' {A B} (g : A -> option B) l1 l2 : omap g (l1 ++ l2) = omap g l1 ++ omap g l2.
  Proof. induction l1 as [|a l1 IH]; cbn; [reflexivity|]; destruct (g a); rewrite IH; reflexivity. Qed.

  Lemma glT_pair c S : glT (c, S) = tglobals c ++ chosen N_eq_dec Σ oN c S.
  Proof.
    unfold Scoped.globals.
    change (Scoped.xdeps Σ (tableE Σ iprogT None (c, S))) with (tdeps (tprog c) ++ map Global (chosen N_eq_dec Σ oN c S)).
    rewrite omap_app'; f_equal.
    induction (chosen N_eq_dec Σ oN c S) as [|y l IH]; cbn; [reflexivity | rewrite IH; reflexivity].
  Qed.

  Lemma spawnin_olift d (P : @Prog N Σ C) :
    SpawnIn Σ d (@olift N Σ C P) -> exists d0, d = (d0, []) /\ SpawnIn Σ d0 P.
  Proof.
    induction P as [| |y a κ IH|y st Q IH|c Q IH]; cbn; intros H; inversion H; subst.
    - destruct (IH o H1) as (d0 & -> & Hd); exists d0; split; [reflexivity | eapply spi_op; exact Hd].
    - destruct (IH H1) as (d0 & -> & Hd); exists d0; split; [reflexivity | apply spi_prov; exact Hd].
    - exists c; split; [reflexivity | apply spi_here].
    - destruct (IH H1) as (d0 & -> & Hd); exists d0; split; [reflexivity | apply spi_spawn; exact Hd].
  Qed.

  (** The link condition on the components: what a component spawns, under
      any presence, and its handler families at any payload, depend
      through the exported namespace only on required names it declares. *)
  Definition TLinked : Prop :=
    (forall c T d, SpawnIn Σ d (tbody (tprog c) T) -> incl (tglobals d) (tglobals c)) /\
    (forall c h e, In h (treacts (tprog c)) -> incl (tglobals (h e)) (tglobals c)).

  (** Optional names are not required ones too (the assumption of
      [KeysOptional.orecomp]). *)
  Definition OptNotReq : Prop := forall c y, In y (tglobals c) -> ~ In y (topt (tprog c)).

  Lemma linked_T : TLinked -> Linked Σ iprogT.
  Proof.
    intros [L1 L2]; split.
    - intros [c S] d H y Hy; cbn in H.
      destruct (spawnin_olift d _ H) as (d0 & -> & Hd).
      rewrite glT_pair in Hy |- *; unfold chosen in Hy; cbn in Hy; rewrite app_nil_r in Hy.
      apply in_or_app; left; exact (L1 c _ d0 Hd y Hy).
    - intros [c S] h e Hh y Hy; cbn in Hh.
      apply in_map_iff in Hh as (h0 & <- & Hh0).
      rewrite glT_pair in Hy |- *; unfold chosen in Hy; cbn in Hy; rewrite app_nil_r in Hy.
      apply in_or_app; left; exact (L2 c h0 e Hh0 y Hy).
  Qed.

  Lemma nmem_In' y l : nmem N_eq_dec y l = true -> In y l.
  Proof.
    unfold nmem; intros H; apply existsb_exists in H as (y' & Hy & Ey).
    unfold neqb in Ey; destruct (N_eq_dec y y') as [->|]; [exact Hy | discriminate].
  Qed.

  Lemma In_nmem y l : In y l -> nmem N_eq_dec y l = true.
  Proof.
    intros H; unfold nmem; apply existsb_exists; exists y; split; [exact H|].
    unfold neqb; destruct (N_eq_dec y y) as [_|Q]; [reflexivity | contradiction Q; reflexivity].
  Qed.

  (** Re-choosing presence keeps the slice. *)
  Lemma rs_orecomp (Onr : OptNotReq) (γ : State) n f :
    RS γ -> fibers γ n = Some f -> life f = Inactive Σ None -> RS (orecomp γ n f).
  Proof.
    intros H Hn Hl.
    destruct (H n f Hn) as ((Rf & Ns) & Rd & _).
    pose proof (resolved_orecomp γ n f (rs_resolved Σ iprogT γ H) Hn) as Rs'.
    destruct (fibers_orecomp γ n f) as (f1 & H1 & El & Ep & Eb).
    unfold KeysOptional.orecomp in H1 |- *; cbn in H1; unfold fupd in H1; rewrite Nat.eqb_refl in H1.
    injection H1 as <-.
    apply gset_fiber; [exact H|].
    assert (Hn' : fibers (orecomp γ n f) n = Some (mkFiber Σ (mkXC (fst (base (fcomp f)), expected N_eq_dec Σ oN γ f)
                     (scope (fcomp f)) (env (fcomp f))
                     (match Calculus.parent Σ f with
                      | Some _ => filter (fun p => negb (nmem N_eq_dec (fst p) (oopt Σ (oN (fst (base (fcomp f)))))))
                                    (sel (fcomp f)) ++
                                  map (fun y => (y, assoc_or N_eq_dec y (parent_sel Σ γ f)))
                                    (chosen N_eq_dec Σ oN (fst (base (fcomp f))) (expected N_eq_dec Σ oN γ f))
                      | None => sel (fcomp f)
                      end) (tick (fcomp f))) (Calculus.parent Σ f) (Calculus.disposed Σ f) (life f))).
    { unfold KeysOptional.orecomp; cbn; unfold fupd; rewrite Nat.eqb_refl; reflexivity. }
    split; [split; [exact (Rs' n _ Hn') | exact Ns]|].
    split; [|cbn [Calculus.life]; rewrite Hl; exact I].
    cbn [Calculus.parent Calculus.life]; rewrite Hl.
    destruct (Calculus.parent Σ f) as [q|] eqn:Hp; [left | right; split; [reflexivity | eexists; reflexivity]].
    destruct Rd as [Rd|(Np & _)]; [|discriminate].
    unfold rready in Rd |- *; cbn [base sel Calculus.comp] in Rd |- *.
    destruct (base (fcomp f)) as [c S] eqn:Ebf; cbn [fst] in *.
    rewrite glT_pair in Rd |- *; intros y Hy; rewrite map_app; apply in_or_app.
    apply in_app_or in Hy as [Hy|Hy].
    - left; destruct (proj1 (in_map_iff _ _ _) (Rd y (in_or_app _ _ _ (or_introl Hy)))) as (p & Ep' & Hp').
      apply in_map_iff; exists p; split; [exact Ep'|].
      apply filter_In; split; [exact Hp'|].
      apply negb_true_iff; destruct (nmem N_eq_dec (fst p) (oopt Σ (oN c))) eqn:Em; [|reflexivity].
      exfalso; apply (Onr c y Hy); rewrite <- Ep'; exact (nmem_In' _ _ Em).
    - right; rewrite map_map; cbn; rewrite map_id; exact Hy.
  Qed.

  Lemma rs_ktstep (L : TLinked) (Onr : OptNotReq) (γ γ' : State) ℓ : RS γ -> ktstep γ ℓ = Some γ' -> RS γ'.
  Proof.
    intros H S.
    pose proof (linked_T L) as L'.
    assert (K : forall x l γ0, RS γ0 -> kstepT x γ0 l = Some γ' -> RS γ').
    { intros x l γ0 H0 S0; rewrite <- tables_agree in S0; exact (rs_kstep N_eq_dec Σ iprogT L' x γ0 γ' l H0 S0). }
    destruct ℓ as [ℓ|n i e]; cbn [ktstep] in S; [|exact (K _ _ γ H S)].
    assert (Forced : forall n f acc w, fibers γ n = Some f -> (forall z, life f <> Inactive Σ z) ->
              γ' = set_life Σ γ n f (Unloading Σ acc w None) -> RS γ').
    { intros m f acc w Hm Hz ->.
      destruct (H m f Hm) as (Ho & Rd & _).
      apply gset_life; [exact H | exact Ho | | exact I].
      destruct Rd as [Rd|(_ & z & Ez)]; [exact Rd | contradiction (Hz z Ez)]. }
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [kostep olab] in S; try exact (K _ _ γ H S).
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [[z|]| | |] eqn:Hl; try discriminate.
      destruct (fibers (orecomp γ n f) n) as [f1|] eqn:H1; [|discriminate].
      pose proof (rs_orecomp Onr γ n f H Hn Hl) as R1.
      rewrite (own_resolved N_eq_dec Σ iprogT _ n f1 (rs_resolved Σ iprogT _ R1) H1) in S.
      exact (K _ _ _ R1 S).
    - destruct (fibers γ n) as [f|]; [|discriminate].
      destruct (ofresh N_eq_dec Σ oN γ f); [exact (K _ _ γ H S) | discriminate].
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (ofresh N_eq_dec Σ oN γ f); [exact (K _ _ γ H S)|].
      destruct (life f) as [|P acc w| |] eqn:Hl; try discriminate; injection S as <-.
      refine (Forced n f acc w Hn _ eq_refl); intros z; rewrite Hl; discriminate.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (ofresh N_eq_dec Σ oN γ f); [exact (K _ _ γ H S)|].
      destruct (life f) as [| |acc w|] eqn:Hl; try discriminate; injection S as <-.
      refine (Forced n f acc w Hn _ eq_refl); intros z; rewrite Hl; discriminate.
  Qed.

  (** Under the link condition, every reachable state is [Resolved], so
      [ktstep_optional] applies at every step. *)
  Theorem ktresolved_reachable (γ : State) : TLinked -> OptNotReq -> KTReachable γ -> Resolved Σ γ.
  Proof.
    intros L Onr [ls H]; apply (rs_resolved Σ iprogT).
    assert (G : forall γ0, RS γ0 -> ktrun γ0 ls = Some γ -> RS γ).
    { clear H; induction ls as [|ℓ ls IH]; cbn; intros γ0 R0 H0.
      - injection H0 as <-; exact R0.
      - destruct (ktstep γ0 ℓ) as [γ1|] eqn:S; [|discriminate].
        exact (IH γ1 (rs_ktstep L Onr γ0 γ1 ℓ R0 S) H0). }
    exact (G _ (gstate_init Σ _ _) H).
  Qed.

  (** A [KeysOptional] label as a label of the composition: a reaction at
      payload [e0], every other label as it is. *)
  Definition tembed (e0 : E) (ℓ : @Label C) : TLabel :=
    match ℓ with
    | OReact n i => TReact n i e0
    | _ => TCore ℓ
    end.

  (** Under the link condition, with handlers that do not look at the
      payload, the composition runs every word of [KeysOptional] over [op]
      as [KeysOptional] runs it, refusal included. *)
  Theorem ktrun_optional (L : TLinked) (Onr : OptNotReq) (e0 : E) (γ : State) ls :
    RS γ -> ktrun γ (map (tembed e0) ls) = korun N_eq_dec Σ op γ ls.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ H; [reflexivity|]; cbn [map ktrun korun].
    assert (Eq : ktstep γ (tembed e0 ℓ) = kostep N_eq_dec Σ op γ ℓ).
    { destruct (ktstep_optional e0 γ (rs_resolved Σ iprogT γ H)) as [A B].
      destruct ℓ; cbn [tembed]; try (apply A; intros ? ? Q; discriminate Q).
      apply B. }
    rewrite <- Eq; destruct (ktstep γ (tembed e0 ℓ)) as [γ'|] eqn:S; [|reflexivity].
    exact (IH γ' (rs_ktstep L Onr γ γ' _ H S)).
  Qed.

  Corollary ktrun_optional_init (L : TLinked) (Onr : OptNotReq) (e0 : E) ls :
    ktrun (@init Key Σ XC) (map (tembed e0) ls) = korun N_eq_dec Σ op (@init Key Σ XC) ls.
  Proof. exact (ktrun_optional L Onr e0 _ ls (gstate_init Σ _ _)). Qed.
End KeysTriple.
