(** * Hygienic keys with optional dependencies: conservativity on the
    optional side (keys/DESIGN.md, section 7)

    When every provided name is exported and every dependency is on an
    exported name, the composition of [KeysOptional.v] and the optional
    extension [Ext/Optional.v] over the base table make the same moves, a
    name standing for a key, as [ScopedCons.v] shows for the keys
    extension alone. The correspondence is [ScopedCons.R] for the keys
    table [xprog'] of the composition; its base table is the table
    [Optional.prog'] of the components read as optional ones ([oxp],
    [bprog_oxp]).

    The two differ where [ScopedCons] says the keys extension and the
    core differ (a conflict the core reports, an instance id in use, an
    inertial step of a displaced fiber), and in one more place: a child
    takes its presence from its parent's selection ([expected]), the
    optional extension from what is visible now ([Optional.present]).
    For a root the two agree ([expected_root]). For a child they differ
    when the parent does not declare an optional name the child declares
    (the child reads it as absent), or when the parent's selection is
    stale (the child keeps it). [Agree] asks they agree at the fiber the
    step is about.

    Theorems:
    - [kosim]: a step of the composition and the step of the optional
      extension with the same label correspond, when [ScopedCons.ok]
      holds and the fiber agrees;
    - [ko_back], [ko_fwd]: the two directions as in [ScopedCons];
    - [koback_run]: every execution of the composition that keeps each
      state disjoint and steps only at fibers that agree is an execution
      of the optional extension, under the correspondence;
    - [kofwd_run], [koback_run_plain]: when children declare no optional
      name, every fiber agrees, and the two directions hold along
      executions with only the exceptions of [ScopedCons].

    The invariant along executions is [OCI]: [ScopedCons.KI] for the
    table [tableK (rsP γ)] of [KeysOptionalLive.v] (whose handler lists
    hold the components of present children), [OSpawnProv], and that a
    child depends on no exported name its parent does not ([CSub]); it
    gives [ScopedCons.KW] for [xprog'], which is what [ScopedCons.sim]
    asks. Hypotheses: no private name, no private dependency, optional
    names are not required ones ([OptNotReq]), and a parent declares the
    required exported names of what it spawns ([OSub]). The only axiom is
    functional extensionality. Nothing in the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool FunctionalExtensionality.
From Cordis Require Import Prelude Service Calculus Preservation Recovery Progress.
From Cordis Require Ext.Optional.
From CordisKeys Require Import Scoped ScopedSafety ScopedTerm ScopedProgress ScopedCons
  KeysOptional KeysOptionalLive.
Import ListNotations.

Section KeysOptionalCons.
  Context {N : Type} (N_eq_dec : forall x y : N, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Context (oprog : C -> @OComponent N Σ C).

  Local Notation CC := (@C' N C).
  Local Notation XC := (@XC N CC).
  Local Notation Key := (@Key N).
  Local Notation KState := (@State Key Σ XC).
  Local Notation BState := (@State N Σ CC).
  Local Notation KFiber := (@Fiber Key Σ XC).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation fparent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation kdec := (key_eq_dec N_eq_dec).
  Local Notation X' := (xprog' N_eq_dec Σ oprog).
  Local Notation T rs := (tableK N_eq_dec Σ oprog rs).
  Local Notation rsP := (rsP N_eq_dec Σ C_eq_dec oprog).
  Local Notation orecomp := (KeysOptional.orecomp N_eq_dec Σ oprog).
  Local Notation expected := (KeysOptional.expected N_eq_dec Σ oprog).
  Local Notation ofresh := (KeysOptional.ofresh N_eq_dec Σ oprog).
  Local Notation kpresent := (KeysOptional.present N_eq_dec Σ oprog).
  Local Notation kostep := (KeysOptional.kostep N_eq_dec Σ oprog).
  Local Notation chosen := (KeysOptional.chosen N_eq_dec Σ oprog).
  Local Notation kstepX := (Scoped.kstep N_eq_dec Σ X').
  Local Notation og := (og Σ oprog).

  (** ** The components read as optional ones *)
  Definition oxp (c : C) : @Optional.XComponent N Σ C :=
    Optional.mkX Σ (map dname (odeps Σ (oprog c))) (oopt Σ (oprog c))
                 (oprivs Σ (oprog c) ++ oexports Σ (oprog c)) (obody Σ (oprog c)) (oreacts Σ (oprog c)).

  Local Notation OP := (Optional.prog' N_eq_dec Σ oxp).
  Local Notation xstep := (Optional.xstep N_eq_dec Σ oxp).
  Local Notation bstep := (Calculus.step N_eq_dec Σ OP).
  Local Notation BWF := (Preservation.WF N_eq_dec Σ OP).

  Lemma olift_lift (P : @Prog N Σ C) : olift Σ P = Optional.lift Σ P.
  Proof.
    induction P as [| |y a κ IH|y st Q IH|c Q IH]; cbn; f_equal; auto.
  Qed.

  Lemma kmem_nmem (y : N) l : kmem N_eq_dec y l = nmem N_eq_dec y l.
  Proof. reflexivity. Qed.

  Lemma map_dname_global (l : list N) : map dname (map Global l) = l.
  Proof. induction l as [|y l IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

  (** The base table of the composition is the optional extension's table. *)
  Lemma bprog_oxp_at (x : CC) : bprog Σ X' x = OP x.
  Proof.
    destruct x as [c S]; unfold bprog, Optional.prog', xprog', chosen; cbn.
    rewrite map_app, map_dname_global, olift_lift; reflexivity.
  Qed.

  Lemma bprog_oxp : bprog Σ X' = OP.
  Proof. apply functional_extensionality; exact bprog_oxp_at. Qed.

  Lemma olab_xlab (ℓ : @Label C) : olab (N:=N) ℓ = Optional.xlab (K:=N) ℓ.
  Proof. destruct ℓ; reflexivity. Qed.

  (** ** Hypotheses *)
  Hypothesis NoPrivO : forall c, oprivs Σ (oprog c) = [].
  Hypothesis NoLocalO : forall c d, In d (odeps Σ (oprog c)) -> exists y, d = Global y.
  Hypothesis Onr : OptNotReq Σ oprog.

  Lemma NoPrivX : forall x, xprivs Σ (X' x) = [].
  Proof. intros [c S]; exact (NoPrivO c). Qed.

  Lemma NoLocalX : forall x d, In d (Scoped.xdeps Σ (X' x)) -> exists y, d = Global y.
  Proof.
    intros [c S] d H; cbn in H; apply in_app_or in H as [H|H]; [exact (NoLocalO c d H)|].
    apply in_map_iff in H as (y & <- & _); exists y; reflexivity.
  Qed.


  (** ** The invariant along executions *)
  Variable Sp : C -> C -> Prop.
  Hypothesis Sp_body : forall c Tp d, SpawnIn Σ d (obody Σ (oprog c) Tp) -> Sp c d.
  Hypothesis Sp_reacts : forall c d, In d (oreacts Σ (oprog c)) -> Sp c d.
  Hypothesis oSub : OSub Σ oprog Sp.

  Local Notation OSP := (OSpawnProv Σ Sp).
  Local Notation KIT rs := (KI N_eq_dec Σ (T rs)).
  Local Notation CSubX := (CSub Σ X').
  Local Notation progX := (Scoped.prog' N_eq_dec Σ X').

  Definition OCI (γ : KState) : Prop := KIT (rsP γ) γ /\ OSP γ /\ CSubX γ.

  Lemma oci_init : OCI (@init Key Σ XC).
  Proof.
    split; [apply ki_init|split].
    - intros x f m fm H; discriminate.
    - intros m f q fq H; discriminate.
  Qed.

  Lemma globals_X c S : Scoped.globals Σ X' (c, S) = og c ++ chosen c S.
  Proof. exact (globals_K N_eq_dec Σ oprog (rsX Σ oprog) c S). Qed.

  Lemma oci_kw (γ : KState) : OCI γ -> KW N_eq_dec Σ X' γ.
  Proof.
    intros [[I O Sh Ro] [_ Cs]]; split.
    - exact (wf_K N_eq_dec Σ oprog (rsP γ) (rsX Σ oprog) γ (ki_wf _ _ _ _ I)).
    - exact (si_K N_eq_dec Σ oprog (rsP γ) (rsX Σ oprog) γ (ki_si _ _ _ _ I)).
    - exact O.
    - exact Sh.
    - exact Ro.
    - exact Cs.
  Qed.

  Lemma ki_conv rs1 rs2 (γ : KState) : KIT rs1 γ -> KSpawnProv Σ (T rs2) γ -> KIT rs2 γ.
  Proof.
    intros [[W P U _ S] O Sh Ro] X; split; [split|exact O|exact Sh|exact Ro].
    - exact (wf_K N_eq_dec Σ oprog rs1 rs2 γ W).
    - exact (prov_K N_eq_dec Σ oprog rs1 rs2 γ P).
    - exact U.
    - exact X.
    - exact (si_K N_eq_dec Σ oprog rs1 rs2 γ S).
  Qed.

  Lemma oci_after rs (γ' : KState) : RsOK Sp rs -> KIT rs γ' -> CSubX γ' -> OCI γ'.
  Proof.
    intros Ok K Cs; split; [|split; [|exact Cs]].
    - apply (ki_conv rs (rsP γ') γ' K).
      destruct K as [I _ _ _].
      apply (kspawnprov_K N_eq_dec Σ C_eq_dec oprog γ' (rsP γ')); [exact (wf_K N_eq_dec Σ oprog rs _ γ' (ki_wf _ _ _ _ I))|].
      intros c a Ha; apply in_or_app; right; exact Ha.
    - destruct K as [I _ _ _]; intros q f m fm Hq Hu Hm.
      exact (spawns_K N_eq_dec Σ oprog Sp Sp_body rs _ _ Ok (ki_spawn _ _ _ _ I q f m fm Hq Hu Hm)).
  Qed.

  (** A component created by a step has chosen nothing. *)
  Lemma spawner_unc (γ0 : KState) n x :
    Prov Σ progX γ0 -> Spawner Σ progX γ0 n x -> snd (base x) = [].
  Proof.
    intros P (fn & Hn & [(Q & acc & w & Hl)|(acc & w & i & Hl & Hi)]).
    - destruct (pv_fib Σ _ γ0 P n fn Hn) as [H1 _].
      assert (H0 : SpawnIn Σ x (PSpawn x Q)) by constructor.
      pose proof (SpawnIn_Sub Σ x _ _ (H1 _ acc w Hl) H0) as Hs.
      exact (KeysOptional.spawnin_lift N_eq_dec Σ oprog (fcomp fn) 0 _ x Hs).
    - cbn [Scoped.prog' reacts] in Hi.
      exact (KeysOptional.handlers_unc N_eq_dec Σ oprog (fcomp fn) 0 _ x (nth_error_In _ _ Hi)).
  Qed.

  Lemma csub_pre (γ γ0 : KState) : CSubX γ -> Pre N_eq_dec Σ X' γ γ0 -> CSubX γ0.
  Proof.
    intros Cs P; destruct (pre_fibers N_eq_dec Σ X' γ γ0 P) as (_ & _ & _ & Hf).
    intros m f0 q fq0 Hm Hp Hq y Hy.
    destruct (Hf m f0 Hm) as (f & H & _ & Ep & _ & Eb & _).
    destruct (Hf q fq0 Hq) as (fq & Hq' & _ & _ & _ & Ebq & _).
    rewrite Ebq; rewrite Eb in Hy; rewrite Ep in Hp.
    exact (Cs m f q fq H Hp Hq' y Hy).
  Qed.

  Lemma csub_core (γ0 γ' : KState) ℓ0 :
    Preservation.WF kdec Σ progX γ0 -> Prov Σ progX γ0 -> CSubX γ0 -> OSP γ' ->
    Calculus.step kdec Σ progX γ0 ℓ0 = Some γ' -> CSubX γ'.
  Proof.
    intros W P Cs XP St m f' q fq' Hm Hp Hq y Hy.
    pose proof (preservation kdec Σ _ γ0 γ' ℓ0 W St) as W'.
    destruct (step_frame kdec Σ _ γ0 γ' ℓ0 W St) as (_ & _ & _ & FF).
    destruct (FF m f' Hm) as [(f & H & Ec & Ep & _)|(Hn & _ & [(_ & Hp0)|(q' & Hp' & Sp')])].
    - rewrite Ep in Hp; rewrite Ec in Hy.
      destruct (wf_parent _ _ _ _ W m f q H Hp) as (fq & Hq0 & _ & _).
      destruct (FF q fq' Hq) as [(fq0 & Hq1 & Ecq & _)|(Hqn & _)].
      + rewrite Hq0 in Hq1; injection Hq1 as <-; rewrite Ecq.
        exact (Cs m f q fq H Hp Hq0 y Hy).
      + congruence.
    - congruence.
    - rewrite Hp in Hp'; injection Hp' as <-.
      pose proof (spawner_unc γ0 q _ P Sp') as Eu.
      destruct (wf_parent _ _ _ _ W' m f' q Hm Hp) as (fq & Hq1 & _ & Uq).
      rewrite Hq in Hq1; injection Hq1 as <-.
      pose proof (XP q fq' m f' Hq Uq Hm) as Hs.
      destruct (base (fcomp f')) as [d S] eqn:Eb; cbn in Eu; subst S.
      rewrite globals_X in Hy; cbn in Hy; rewrite app_nil_r in Hy.
      destruct (base (fcomp fq')) as [c S'] eqn:Ebq; rewrite globals_X; apply in_or_app; left.
      cbn in Hs; exact (oSub c d Hs y Hy).
  Qed.

  Lemma oci_kstep (γ γ' : KState) ℓ : OCI γ -> kstepX γ ℓ = Some γ' -> OCI γ'.
  Proof.
    intros [K [XP Cs]] H.
    pose proof H as H0; rewrite (kstep_X N_eq_dec Σ oprog) in H0.
    pose proof (kstep_rsP N_eq_dec Σ C_eq_dec oprog γ γ γ' ℓ H0) as HT.
    pose proof (ki_step N_eq_dec Σ (cdec N_eq_dec C_eq_dec) (T (rsP γ)) γ γ' ℓ K HT) as K'.
    pose proof (rsP_ok N_eq_dec Σ C_eq_dec oprog Sp Sp_reacts γ XP) as Ok.
    destruct K as [I O Sh Ro].
    pose proof (wf_K N_eq_dec Σ oprog (rsP γ) (rsX Σ oprog) γ (ki_wf _ _ _ _ I)) as WX.
    destruct (ScopedCons.kstep_cases N_eq_dec Σ X' γ γ' ℓ WX H) as (γ0 & ℓ0 & Pr & St & _ & _).
    pose proof (kinv_pre N_eq_dec Σ (T (rsP γ)) γ γ0 I Pr) as I0.
    apply (oci_after (rsP γ) γ' Ok K').
    apply (csub_core γ0 γ' ℓ0).
    - exact (wf_K N_eq_dec Σ oprog (rsP γ) (rsX Σ oprog) γ0 (ki_wf _ _ _ _ I0)).
    - exact (prov_K N_eq_dec Σ oprog (rsP γ) (rsX Σ oprog) γ0 (ki_prov _ _ _ _ I0)).
    - exact (csub_pre γ γ0 Cs Pr).
    - destruct K' as [I' _ _ _]; intros q f m fm Hq Hu Hm.
      exact (spawns_K N_eq_dec Σ oprog Sp Sp_body (rsP γ) _ _ Ok (ki_spawn _ _ _ _ I' q f m fm Hq Hu Hm)).
    - exact St.
  Qed.

  (** Changing the life of an installed fiber, keeping its undo items. *)
  Lemma keep_relife (γ : KState) n f l :
    fibers γ n = Some f -> acc_of Σ (life f) = acc_of Σ l -> is_installed Σ (life f) = true ->
    OpKey Σ γ -> RootShaped Σ X' γ -> RootScope Σ X' γ -> CSubX γ -> OSP γ ->
    OpKey Σ (set_life Σ γ n f l) /\ RootShaped Σ X' (set_life Σ γ n f l) /\
    RootScope Σ X' (set_life Σ γ n f l) /\ CSubX (set_life Σ γ n f l) /\ OSP (set_life Σ γ n f l).
  Proof.
    intros Hn Ea Ei O Sh Ro Cs XP.
    assert (Hb : forall m g, fibers (set_life Σ γ n f l) m = Some g ->
              exists g0, fibers γ m = Some g0 /\ fcomp g = fcomp g0 /\ fparent g = fparent g0 /\
                acc_of Σ (life g) = acc_of Σ (life g0) /\
                (is_installed Σ (life g) = true -> is_installed Σ (life g0) = true)).
    { intros m g H; unfold set_life in H; apply (fibers_set_fiber_inv Σ) in H as [[-> ->]|[_ H]].
      - exists f; cbn; repeat split; auto.
      - exists g; repeat split; auto. }
    split; [|split; [|split; [|split]]].
    - intros m g k p t gg Hm Hin k' b Hbd Ep.
      destruct (Hb m g Hm) as (g0 & H0 & _ & _ & E & _); rewrite E in Hin.
      exact (O m g0 k p t gg H0 Hin k' b Hbd Ep).
    - intros m g Hm Hp Hi; destruct (Hb m g Hm) as (g0 & H0 & Ec & Ep & _ & EI).
      rewrite Ec; rewrite Ep in Hp; exact (Sh m g0 H0 Hp (EI Hi)).
    - intros m g Hm; destruct (Hb m g Hm) as (g0 & H0 & Ec & Ep & _).
      rewrite Ec, Ep; exact (Ro m g0 H0).
    - intros m g q gq Hm Hp Hq y Hy.
      destruct (Hb m g Hm) as (g0 & H0 & Ec & Ep & _), (Hb q gq Hq) as (gq0 & Hq0 & Ecq & _).
      rewrite Ecq; rewrite Ec in Hy; rewrite Ep in Hp; exact (Cs m g0 q gq0 H0 Hp Hq0 y Hy).
    - intros x g m gm Hx Hu Hm.
      destruct (Hb x g Hx) as (g0 & H0 & Ec & _ & E & _), (Hb m gm Hm) as (gm0 & Hm0 & Ecm & _).
      rewrite Ec, Ecm; rewrite E in Hu; exact (XP x g0 m gm0 H0 Hu Hm0).
  Qed.

  Lemma oci_forced (γ : KState) n f acc w :
    OCI γ -> fibers γ n = Some f -> ((exists P, life f = Loading Σ P acc w) \/ life f = Active Σ acc w) ->
    OCI (set_life Σ γ n f (Unloading Σ acc w None)).
  Proof.
    intros [[I O Sh Ro] [XP Cs]] Hn Hl.
    set (rs := rsP γ).
    destruct (forced_step N_eq_dec Σ oprog rs γ n f acc w Hn Hl) as (l' & _ & St).
    pose proof (ki_wf _ _ _ _ I) as W.
    destruct (kinv_core4 N_eq_dec Σ (cdec N_eq_dec C_eq_dec) (T rs) γ _ l' I St) as (W' & P' & U' & KX).
    assert (NL : forall P acc' w', (Unloading Σ acc w None : @Life Key Σ XC) <> Loading Σ P acc' w') by discriminate.
    assert (S' : SI N_eq_dec Σ (T rs) (set_life Σ γ n f (Unloading Σ acc w None))).
    { apply (si_shape N_eq_dec Σ (T rs) γ _ n None W (ki_si _ _ _ _ I) W'
               (shape_life Σ γ γ n f _ eq_refl (le_n _) Hn)).
      - intros nf E; discriminate E.
      - exact (loadok_set_life N_eq_dec Σ (T rs) γ _ n f _ NL). }
    assert (Ea : acc_of Σ (life f) = acc_of Σ (Unloading Σ acc w None : @Life Key Σ XC))
      by (destruct Hl as [[P E]|E]; rewrite E; reflexivity).
    assert (Ei : is_installed Σ (life f) = true) by (destruct Hl as [[P E]|E]; rewrite E; reflexivity).
    destruct (keep_relife γ n f _ Hn Ea Ei O Sh Ro Cs XP) as (O' & Sh' & Ro' & Cs' & _).
    apply (oci_after rs _ (rsP_ok N_eq_dec Σ C_eq_dec oprog Sp Sp_reacts γ XP)); [|exact Cs'].
    split; [split | exact O' | exact Sh' | exact Ro']; assumption.
  Qed.

  Lemma fst_pairs (F : N -> Scope) (l : list N) : map fst (map (fun y => (y, F y)) l) = l.
  Proof. induction l as [|y l IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

  Lemma assoc_fst y (e : Env) s : Scoped.assoc N_eq_dec y e = Some s -> In y (map fst e).
  Proof.
    induction e as [|[y' s'] e IH]; cbn; [discriminate|].
    unfold neqb; destruct (N_eq_dec y y') as [->|]; [intros _; left; reflexivity | intros H; right; exact (IH H)].
  Qed.

  (** An installed fiber's selection names its exported dependencies. *)
  Lemma sel_fst rs (γ : KState) m g :
    Preservation.WF kdec Σ (Scoped.prog' N_eq_dec Σ (T rs)) γ -> SI N_eq_dec Σ (T rs) γ -> RootShaped Σ X' γ ->
    fibers γ m = Some g -> is_installed Σ (life g) = true ->
    map fst (sel (fcomp g)) = Scoped.globals Σ X' (base (fcomp g)).
  Proof.
    intros W S Sh Hm Hi; destruct (fparent g) as [q|] eqn:Hp.
    - destruct (wf_parent _ _ _ _ W m g q Hm Hp) as (fq & Hq & _).
      rewrite (si_child _ _ _ _ S m g q fq Hm Hp Hq); unfold Scoped.inherit; apply fst_pairs.
    - destruct (Sh m g Hm Hp Hi) as [F EF]; rewrite EF; apply fst_pairs.
  Qed.

  Lemma oci_orecomp (γ : KState) n f :
    OCI γ -> fibers γ n = Some f -> life f = Inactive Σ None -> OCI (orecomp γ n f).
  Proof.
    intros [[I O Sh Ro] [XP Cs]] Hn Hl.
    pose proof (ki_wf _ _ _ _ I) as W; pose proof (ki_si _ _ _ _ I) as S.
    pose proof (ki_prov _ _ _ _ I) as P; pose proof (ki_pid _ _ _ _ I) as U.
    set (γ1 := orecomp γ n f).
    assert (Hb : forall m g, fibers γ1 m = Some g ->
              exists g0, fibers γ m = Some g0 /\ life g = life g0 /\ fparent g = fparent g0 /\
                scope (fcomp g) = scope (fcomp g0) /\ fst (base (fcomp g)) = fst (base (fcomp g0)) /\
                (m <> n -> g = g0) /\ (m = n -> g0 = f)).
    { intros m g H; unfold γ1 in H; rewrite (orecomp_eq N_eq_dec Σ oprog), fibers_refiber in H.
      destruct (Nat.eqb_spec m n) as [->|Ne].
      - injection H as <-; exists f; cbn; repeat split; auto; intros E; contradiction.
      - exists g; repeat split; auto; intros E; contradiction. }
    assert (W1 : Preservation.WF kdec Σ (Scoped.prog' N_eq_dec Σ (T (rsP γ1))) γ1).
    { apply (wf_K N_eq_dec Σ oprog (rsX Σ oprog)).
      exact (wf_orecomp N_eq_dec Σ oprog γ n f (wf_K N_eq_dec Σ oprog _ (rsX Σ oprog) γ W) Hn Hl). }
    assert (Ni : forall q fq, fibers γ q = Some fq -> is_installed Σ (life fq) = true -> q <> n).
    { intros q fq Hq Iq E; subst q; rewrite Hn in Hq; injection Hq as <-; rewrite Hl in Iq; discriminate. }
    split; [split; [split| | |] | split].
    - exact W1.
    - apply (prov_K N_eq_dec Σ oprog (rsP γ)); unfold γ1; rewrite (orecomp_eq N_eq_dec Σ oprog).
      exact (prov_refiber_inactive N_eq_dec Σ oprog _ γ n f _ P Hn Hl).
    - exact U.
    - apply (kspawnprov_K N_eq_dec Σ C_eq_dec oprog γ1 (rsP γ1) W1).
      intros c a Ha; apply in_or_app; right; exact Ha.
    - apply (si_K N_eq_dec Σ oprog (rsP γ)); exact (si_orecomp N_eq_dec Σ oprog Onr _ γ n f W S Hn Hl).
    - intros m g k p t gg Hm Hin k' b Hbd Ep.
      destruct (Hb m g Hm) as (g0 & H0 & El & _); rewrite El in Hin.
      exact (O m g0 k p t gg H0 Hin k' b Hbd Ep).
    - intros m g Hm Hp Hi; destruct (Hb m g Hm) as (g0 & H0 & El & Ep & _ & _ & Ne & En).
      destruct (Nat.eq_dec m n) as [->|Hne].
      + rewrite El, (En eq_refl), Hl in Hi; discriminate.
      + rewrite (Ne Hne) in Hp, Hi |- *; exact (Sh m g0 H0 Hp Hi).
    - intros m g Hm; destruct (Hb m g Hm) as (g0 & H0 & _ & Ep & Es & Ef & _).
      destruct (Ro m g0 H0) as [R1 R2]; split.
      + intros Hp; rewrite Es; rewrite Ep in Hp; rewrite (R1 Hp).
        unfold tableK; cbn [Scoped.xinst]; rewrite Ef; reflexivity.
      + intros Hp; rewrite Es; rewrite Ep in Hp; exact (R2 Hp).
    - intros x g m gm Hx Hu Hm.
      destruct (Hb x g Hx) as (g0 & Hx0 & El & _ & _ & Ex & _), (Hb m gm Hm) as (gm0 & Hm0 & _ & _ & _ & Em & _).
      rewrite Ex, Em; rewrite El in Hu; exact (XP x g0 m gm0 Hx0 Hu Hm0).
    - intros m g q gq Hm Hp Hq y Hy.
      unfold γ1 in Hm, Hq; rewrite (orecomp_eq N_eq_dec Σ oprog), fibers_refiber in Hm, Hq.
      destruct (Nat.eqb_spec m n) as [->|Hmn].
      + injection Hm as <-; cbn [Calculus.parent] in Hp.
        destruct (wf_parent _ _ _ _ W n f q Hn Hp) as (fq & Hfq & Iq & _).
        destruct (Nat.eqb_spec q n) as [E|_]; [exact (False_ind _ (Ni q fq Hfq Iq E))|].
        rewrite Hfq in Hq; injection Hq as <-.
        cbn [ox Calculus.comp base] in Hy; rewrite globals_X in Hy.
        apply in_app_or in Hy as [Hy|Hy].
        * apply (Cs n f q fq Hn Hp Hfq y).
          destruct (base (fcomp f)) as [c S0] eqn:Eb; cbn in Hy; rewrite globals_X; apply in_or_app; left; exact Hy.
        * unfold KeysOptional.chosen in Hy; apply filter_In in Hy as [Hy _].
          unfold KeysOptional.expected in Hy; rewrite Hp in Hy; apply filter_In in Hy as [_ Hr].
          unfold KeysOptional.resolved_in, KeysOptional.parent_sel in Hr; rewrite Hp, Hfq in Hr.
          destruct (Scoped.assoc N_eq_dec y (sel (fcomp fq))) as [s|] eqn:Ea; [|discriminate].
          rewrite <- (sel_fst (rsP γ) γ q fq W S Sh Hfq Iq); exact (assoc_fst y _ s Ea).
      + destruct (wf_parent _ _ _ _ W m g q Hm Hp) as (fq & Hfq & Iq & _).
        destruct (Nat.eqb_spec q n) as [E|_]; [exact (False_ind _ (Ni q fq Hfq Iq E))|].
        rewrite Hfq in Hq; injection Hq as <-; exact (Cs m g q fq Hm Hp Hfq y Hy).
  Qed.

  Theorem oci_step (γ γ' : KState) ℓ : OCI γ -> kostep γ ℓ = Some γ' -> OCI γ'.
  Proof.
    intros I H.
    destruct (kostep_cases' N_eq_dec Σ oprog γ γ' ℓ H)
      as [S|[(n & f & _ & Hn & Hl & S)|(n & f & acc & w & Hn & _ & Hl & ->)]].
    - exact (oci_kstep γ γ' _ I S).
    - exact (oci_kstep _ γ' _ (oci_orecomp γ n f I Hn Hl) S).
    - apply (oci_forced γ n f acc w I Hn).
      destruct Hl as [(P & Hl & _)|(Hl & _)]; [left; exists P; exact Hl | right; exact Hl].
  Qed.

  (** ** Presence on the two sides *)

  (** What is visible to the optional extension is what resolves with a
      unique winner. *)
  Lemma present_eq (γk : KState) (γo : BState) c :
    KW N_eq_dec Σ X' γk -> R Σ γk γo -> kpresent γk c = Optional.present Σ oxp γo c.
  Proof.
    intros K Rr; unfold KeysOptional.present, Optional.present; cbn [oxp Optional.xopt].
    apply filter_ext; intros y.
    assert (Hv : Optional.is_visible Σ γo y = match visible Σ γo y with Some _ => true | None => false end)
      by reflexivity.
    rewrite Hv; unfold Scoped.selected.
    destruct (visible Σ γo y) as [p|] eqn:V.
    - destruct (select_vis N_eq_dec Σ X' NoPrivX γk γo y p K Rr V) as (b & fo & _ & _ & Es & _).
      rewrite Es; reflexivity.
    - rewrite (select_novis N_eq_dec Σ X' γk γo y K Rr V); reflexivity.
  Qed.

  (** A fiber agrees when the presence the composition expects is what
      resolves now. A root always does; a child may not. *)
  Definition AgreeAt (γ : KState) (n : nat) : Prop :=
    forall f, fibers γ n = Some f -> expected γ f = kpresent γ (fst (base (fcomp f))).

  Definition Agree (γ : KState) (ℓ : @Label C) : Prop :=
    match ℓ with
    | LBegin n | LStep n | LDivert n | LLeave n => AgreeAt γ n
    | _ => True
    end.

  Lemma expected_root (γ : KState) f :
    fparent f = None -> expected γ f = kpresent γ (fst (base (fcomp f))).
  Proof. intros Hp; unfold KeysOptional.expected; rewrite Hp; reflexivity. Qed.

  Definition agreeb (γ : KState) (ℓ : @Label C) : bool :=
    let at_ n := match fibers γ n with
                 | Some f => if list_eq_dec N_eq_dec (expected γ f) (kpresent γ (fst (base (fcomp f))))
                             then true else false
                 | None => true
                 end in
    match ℓ with
    | LBegin n | LStep n | LDivert n | LLeave n => at_ n
    | _ => true
    end.

  Lemma agreeb_spec (γ : KState) ℓ : agreeb γ ℓ = true -> Agree γ ℓ.
  Proof.
    assert (G : forall n, (match fibers γ n with
                           | Some f => if list_eq_dec N_eq_dec (expected γ f) (kpresent γ (fst (base (fcomp f))))
                                       then true else false
                           | None => true
                           end) = true -> AgreeAt γ n).
    { intros n H f Hn; rewrite Hn in H.
      destruct (list_eq_dec _ _ _) as [E|]; [exact E | discriminate]. }
    destruct ℓ; cbn [agreeb Agree]; first [exact (G _) | intros _; exact Logic.I].
  Qed.

  Lemma fresh_eq (γk : KState) (γo : BState) n f :
    KW N_eq_dec Σ X' γk -> R Σ γk γo -> fibers γk n = Some f -> AgreeAt γk n ->
    ofresh γk f = Optional.fresh N_eq_dec Σ oxp γo (pfib Σ f).
  Proof.
    intros K Rr Hn Ag; unfold KeysOptional.ofresh, Optional.fresh; cbn [pfib Calculus.comp].
    rewrite (Ag f Hn), (present_eq γk γo _ K Rr); reflexivity.
  Qed.

  (** ** One step *)
  Lemma wf_bprog (γo : BState) : BWF γo -> Preservation.WF N_eq_dec Σ (bprog Σ X') γo.
  Proof. rewrite bprog_oxp; exact (fun W => W). Qed.

  Theorem kosim (γk : KState) (γo : BState) ℓ :
    OCI γk -> BWF γo -> R Σ γk γo -> ok N_eq_dec Σ X' γk γo (olab ℓ) = true -> Agree γk ℓ ->
    ORel Σ (kostep γk ℓ) (xstep γo ℓ).
  Proof.
    intros I Wb Rr Ok Ag.
    pose proof (oci_kw γk I) as K.
    assert (Sim : forall (γk0 : KState) (γo0 : BState) ℓ', KW N_eq_dec Σ X' γk0 -> BWF γo0 -> R Σ γk0 γo0 ->
                    ok N_eq_dec Σ X' γk0 γo0 ℓ' = true -> ORel Σ (kstepX γk0 ℓ') (bstep γo0 ℓ')).
    { intros γk0 γo0 ℓ' K0 W0 R0 O0.
      pose proof (sim N_eq_dec Σ X' NoPrivX NoLocalX γk0 γo0 ℓ' K0 (wf_bprog γo0 W0) R0 O0) as S.
      rewrite bprog_oxp in S; exact S. }
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [olab] in Ok; cbn [Agree] in Ag;
      cbn [KeysOptional.kostep Optional.xstep olab Optional.xlab];
      try exact (Sim γk γo _ K Wb Rr Ok);
      unfold Optional.C', KeysOptional.C' in *.
    - (* LBegin *)
      rewrite (r_fib Σ _ _ Rr n); destruct (fibers γk n) as [f|] eqn:Hn; [|exact Logic.I].
      cbn [option_map]; change (life (pfib Σ f)) with (plife Σ (life f)).
      destruct (life f) as [[z|]| | |] eqn:Hl; cbn [plife]; try exact Logic.I.
      assert (Hn' : fibers γo n = Some (pfib Σ f)) by (rewrite (r_fib Σ _ _ Rr n), Hn; reflexivity).
      assert (E : Optional.recomp Σ oxp γo n (pfib Σ f) =
                  set_fiber Σ γo n (pfib Σ (mkFiber Σ (ox N_eq_dec Σ oprog γk f) (fparent f) (disposed f) (life f)))).
      { unfold Optional.recomp, pfib; cbn [Calculus.comp Calculus.parent Calculus.disposed Calculus.life ox base].
        rewrite (Ag f Hn), (present_eq γk γo _ K Rr), Hl; reflexivity. }
      rewrite E.
      apply Sim; [exact (oci_kw _ (oci_orecomp γk n f I Hn Hl)) | | | reflexivity].
      + rewrite <- E; apply Optional.wf_recomp; [exact Wb | exact Hn' | cbn [pfib Calculus.life]; rewrite Hl; reflexivity].
      + rewrite (orecomp_eq N_eq_dec Σ oprog); exact (R_set_fiber Σ γk γo n f (mkFiber Σ (ox N_eq_dec Σ oprog γk f) (fparent f) (disposed f) (life f))
                       Rr Hn eq_refl).
    - (* LStep *)
      rewrite (r_fib Σ _ _ Rr n); destruct (fibers γk n) as [f|] eqn:Hn; [|exact Logic.I].
      cbn [option_map]; pose proof (fresh_eq γk γo n f K Rr Hn Ag) as Ef.
      unfold Optional.C', KeysOptional.C' in Ef; rewrite <- Ef.
      destruct (ofresh γk f); [exact (Sim γk γo _ K Wb Rr Ok) | exact Logic.I].
    - (* LDivert *)
      rewrite (r_fib Σ _ _ Rr n); destruct (fibers γk n) as [f|] eqn:Hn; [|exact Logic.I].
      cbn [option_map]; pose proof (fresh_eq γk γo n f K Rr Hn Ag) as Ef.
      unfold Optional.C', KeysOptional.C' in Ef; rewrite <- Ef.
      destruct (ofresh γk f); [exact (Sim γk γo _ K Wb Rr Ok)|].
      change (life (pfib Σ f)) with (plife Σ (life f)).
      destruct (life f) as [|P acc w| |] eqn:Hl; cbn [plife]; try exact Logic.I.
      exact (R_set_life Σ γk γo n f (Unloading Σ acc w None) Rr Hn).
    - (* LLeave *)
      rewrite (r_fib Σ _ _ Rr n); destruct (fibers γk n) as [f|] eqn:Hn; [|exact Logic.I].
      cbn [option_map]; pose proof (fresh_eq γk γo n f K Rr Hn Ag) as Ef.
      unfold Optional.C', KeysOptional.C' in Ef; rewrite <- Ef.
      destruct (ofresh γk f); [exact (Sim γk γo _ K Wb Rr Ok)|].
      change (life (pfib Σ f)) with (plife Σ (life f)).
      destruct (life f) as [| |acc w|] eqn:Hl; cbn [plife]; try exact Logic.I.
      exact (R_set_life Σ γk γo n f (Unloading Σ acc w None) Rr Hn).
  Qed.

  (** Every step of the composition that keeps [Disj], at a fiber that
      agrees, is a step of the optional extension. *)
  Theorem ko_back (γk γk' : KState) (γo : BState) ℓ :
    OCI γk -> BWF γo -> R Σ γk γo -> kostep γk ℓ = Some γk' -> Disj N_eq_dec Σ X' γk' -> Agree γk ℓ ->
    exists γo', xstep γo ℓ = Some γo' /\ R Σ γk' γo'.
  Proof.
    intros I Wb Rr H D Ag.
    pose proof (oci_kw γk I) as K.
    assert (Back : forall ℓ', kstepX γk ℓ' = Some γk' -> exists γo', bstep γo ℓ' = Some γo' /\ R Σ γk' γo').
    { intros ℓ' H'.
      pose proof (sim_back N_eq_dec Σ X' NoPrivX NoLocalX γk γk' γo ℓ' K (wf_bprog γo Wb) Rr H' D) as S.
      rewrite bprog_oxp in S; exact S. }
    assert (Via : ok N_eq_dec Σ X' γk γo (olab ℓ) = true -> exists γo', xstep γo ℓ = Some γo' /\ R Σ γk' γo').
    { intros Ok; pose proof (kosim γk γo ℓ I Wb Rr Ok Ag) as S; rewrite H in S.
      destruct (xstep γo ℓ) as [γo'|]; [exists γo'; split; [reflexivity | exact S] | contradiction]. }
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; try (apply Via; reflexivity).
    - cbn [KeysOptional.kostep olab] in H; cbn [Optional.xstep Optional.xlab]; exact (Back _ H).
    - cbn [KeysOptional.kostep] in H; cbn [Optional.xstep]; cbn [Agree] in Ag.
      destruct (fibers γk n) as [f|] eqn:Hn; [|discriminate].
      destruct (ofresh γk f) eqn:Fr; [|discriminate].
      pose proof (r_fib Σ _ _ Rr n) as Eo; rewrite Hn in Eo; cbn [option_map] in Eo.
      pose proof (fresh_eq γk γo n f K Rr Hn Ag) as Ef.
      unfold Optional.C', KeysOptional.C' in *.
      rewrite Eo, <- Ef, Fr; exact (Back _ H).
    - cbn [KeysOptional.kostep olab] in H; cbn [Optional.xstep Optional.xlab]; exact (Back _ H).
  Qed.

  (** Every step of the optional extension but the excluded ones, at a
      fiber that agrees, is a step of the composition. *)
  Theorem ko_fwd (γk : KState) (γo γo' : BState) ℓ :
    OCI γk -> BWF γo -> R Σ γk γo -> xstep γo ℓ = Some γo' ->
    excluded N_eq_dec Σ X' γo (olab ℓ) = false -> Agree γk ℓ ->
    exists γk', kostep γk ℓ = Some γk' /\ R Σ γk' γo'.
  Proof.
    intros I Wb Rr H Ex Ag.
    pose proof (oci_kw γk I) as K.
    assert (Fwd : forall ℓ', bstep γo ℓ' = Some γo' -> excluded N_eq_dec Σ X' γo ℓ' = false ->
                  exists γk', kstepX γk ℓ' = Some γk' /\ R Σ γk' γo').
    { intros ℓ' H' E'; rewrite <- bprog_oxp in H'.
      exact (sim_fwd N_eq_dec Σ X' NoPrivX NoLocalX γk γo γo' ℓ' K (wf_bprog γo Wb) Rr H' E'). }
    assert (Via : ok N_eq_dec Σ X' γk γo (olab ℓ) = true -> exists γk', kostep γk ℓ = Some γk' /\ R Σ γk' γo').
    { intros Ok; pose proof (kosim γk γo ℓ I Wb Rr Ok Ag) as S; rewrite H in S.
      destruct (kostep γk ℓ) as [γk'|]; [exists γk'; split; [reflexivity | exact S] | contradiction]. }
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; try (apply Via; reflexivity).
    - cbn [Optional.xstep Optional.xlab] in H; cbn [KeysOptional.kostep olab]; exact (Fwd _ H Ex).
    - cbn [Optional.xstep] in H; cbn [KeysOptional.kostep]; cbn [Agree] in Ag.
      pose proof (r_fib Σ _ _ Rr n) as Eo.
      destruct (fibers γk n) as [f|] eqn:Hn.
      + cbn [option_map] in Eo.
        pose proof (fresh_eq γk γo n f K Rr Hn Ag) as Ef.
        unfold Optional.C', KeysOptional.C' in *.
        rewrite Eo, <- Ef in H.
        destruct (ofresh γk f); [exact (Fwd _ H Ex) | discriminate].
      + cbn [option_map] in Eo; unfold Optional.C', KeysOptional.C' in *; rewrite Eo in H; discriminate.
    - cbn [Optional.xstep Optional.xlab] in H; cbn [KeysOptional.kostep olab]; exact (Fwd _ H Ex).
  Qed.

  (** ** Along executions *)

  (** An execution of the composition that steps only at fibers that
      agree and keeps every state disjoint. *)
  Fixpoint korund (γ : KState) (ls : list (@Label C)) : option KState :=
    match ls with
    | [] => Some γ
    | ℓ :: ls' =>
        if agreeb γ ℓ then
          match kostep γ ℓ with
          | Some γ' => if disjb N_eq_dec Σ X' γ' then korund γ' ls' else None
          | None => None
          end
        else None
    end.

  Lemma oci_disj (γ : KState) : OCI γ -> disjb N_eq_dec Σ X' γ = true -> Disj N_eq_dec Σ X' γ.
  Proof. intros I Db; destruct (oci_kw γ I) as [W _ _ _ _ _]; exact (disjb_spec N_eq_dec Σ X' γ W Db). Qed.

  Theorem koback_run (γk : KState) ls :
    korund (@init Key Σ XC) ls = Some γk ->
    exists γo, Optional.xrun N_eq_dec Σ oxp (@init N Σ CC) ls = Some γo /\ R Σ γk γo.
  Proof.
    assert (G : forall (γk0 : KState) (γo0 : BState), OCI γk0 -> BWF γo0 -> R Σ γk0 γo0 ->
                korund γk0 ls = Some γk ->
                exists γo, Optional.xrun N_eq_dec Σ oxp γo0 ls = Some γo /\ R Σ γk γo).
    { induction ls as [|ℓ ls IH]; cbn; intros γk0 γo0 I0 W0 R0 H.
      - injection H as <-; exists γo0; auto.
      - destruct (agreeb γk0 ℓ) eqn:Ab; [|discriminate].
        destruct (kostep γk0 ℓ) as [γk1|] eqn:Hs; [|discriminate].
        destruct (disjb N_eq_dec Σ X' γk1) eqn:Db; [|discriminate].
        pose proof (oci_step γk0 γk1 ℓ I0 Hs) as I1.
        destruct (ko_back γk0 γk1 γo0 ℓ I0 W0 R0 Hs (oci_disj γk1 I1 Db) (agreeb_spec γk0 ℓ Ab)) as (γo1 & Hb & R1).
        rewrite Hb.
        exact (IH γk1 γo1 I1 (Optional.xpreservation N_eq_dec Σ oxp γo0 γo1 ℓ W0 Hb) R1 H). }
    intros H; exact (G _ _ oci_init (wf_init N_eq_dec Σ OP) (R_init Σ) H).
  Qed.

  (** ** When children declare no optional name *)
  Definition ChildPlain : Prop := forall c d, Sp c d -> oopt Σ (oprog d) = [].

  Lemma agree_plain (CP : ChildPlain) (γ : KState) ℓ : OCI γ -> Agree γ ℓ.
  Proof.
    intros [[I _ _ _] [XP _]].
    assert (G : forall n, AgreeAt γ n).
    { intros n f Hn; destruct (fparent f) as [q|] eqn:Hp; [|exact (expected_root γ f Hp)].
      destruct (wf_parent _ _ _ _ (ki_wf _ _ _ _ I) n f q Hn Hp) as (fq & Hq & _ & Uq).
      pose proof (CP _ _ (XP q fq n f Hq Uq Hn)) as E.
      unfold KeysOptional.expected, KeysOptional.present; rewrite Hp; cbv zeta; rewrite E; reflexivity. }
    destruct ℓ; cbn [Agree]; first [exact (G _) | exact Logic.I].
  Qed.

  (** An execution of the composition that keeps every state disjoint. *)
  Fixpoint korunj (γ : KState) (ls : list (@Label C)) : option KState :=
    match ls with
    | [] => Some γ
    | ℓ :: ls' => match kostep γ ℓ with
                  | Some γ' => if disjb N_eq_dec Σ X' γ' then korunj γ' ls' else None
                  | None => None
                  end
    end.

  (** An execution of the optional extension that avoids the excluded
      moves of [ScopedCons]. *)
  Fixpoint xrunx (γ : BState) (ls : list (@Label C)) : option BState :=
    match ls with
    | [] => Some γ
    | ℓ :: ls' => if excluded N_eq_dec Σ X' γ (olab ℓ) then None
                  else match xstep γ ℓ with
                       | Some γ' => xrunx γ' ls'
                       | None => None
                       end
    end.

  Theorem koback_run_plain (CP : ChildPlain) (γk : KState) ls :
    korunj (@init Key Σ XC) ls = Some γk ->
    exists γo, Optional.xrun N_eq_dec Σ oxp (@init N Σ CC) ls = Some γo /\ R Σ γk γo.
  Proof.
    assert (G : forall (γk0 : KState) (γo0 : BState), OCI γk0 -> BWF γo0 -> R Σ γk0 γo0 ->
                korunj γk0 ls = Some γk ->
                exists γo, Optional.xrun N_eq_dec Σ oxp γo0 ls = Some γo /\ R Σ γk γo).
    { induction ls as [|ℓ ls IH]; cbn; intros γk0 γo0 I0 W0 R0 H.
      - injection H as <-; exists γo0; auto.
      - destruct (kostep γk0 ℓ) as [γk1|] eqn:Hs; [|discriminate].
        destruct (disjb N_eq_dec Σ X' γk1) eqn:Db; [|discriminate].
        pose proof (oci_step γk0 γk1 ℓ I0 Hs) as I1.
        destruct (ko_back γk0 γk1 γo0 ℓ I0 W0 R0 Hs (oci_disj γk1 I1 Db) (agree_plain CP γk0 ℓ I0))
          as (γo1 & Hb & R1).
        rewrite Hb.
        exact (IH γk1 γo1 I1 (Optional.xpreservation N_eq_dec Σ oxp γo0 γo1 ℓ W0 Hb) R1 H). }
    intros H; exact (G _ _ oci_init (wf_init N_eq_dec Σ OP) (R_init Σ) H).
  Qed.

  Theorem kofwd_run (CP : ChildPlain) (γo : BState) ls :
    xrunx (@init N Σ CC) ls = Some γo ->
    exists γk, korun N_eq_dec Σ oprog (@init Key Σ XC) ls = Some γk /\ R Σ γk γo.
  Proof.
    assert (G : forall (γk0 : KState) (γo0 : BState), OCI γk0 -> BWF γo0 -> R Σ γk0 γo0 ->
                xrunx γo0 ls = Some γo ->
                exists γk, korun N_eq_dec Σ oprog γk0 ls = Some γk /\ R Σ γk γo).
    { induction ls as [|ℓ ls IH]; cbn; intros γk0 γo0 I0 W0 R0 H.
      - injection H as <-; exists γk0; auto.
      - destruct (excluded N_eq_dec Σ X' γo0 (olab ℓ)) eqn:Ex; [discriminate|].
        destruct (xstep γo0 ℓ) as [γo1|] eqn:Hb; [|discriminate].
        destruct (ko_fwd γk0 γo0 γo1 ℓ I0 W0 R0 Hb Ex (agree_plain CP γk0 ℓ I0)) as (γk1 & Hs & R1).
        rewrite Hs.
        exact (IH γk1 γo1 (oci_step γk0 γk1 ℓ I0 Hs) (Optional.xpreservation N_eq_dec Σ oxp γo0 γo1 ℓ W0 Hb) R1 H). }
    intros H; exact (G _ _ oci_init (wf_init N_eq_dec Σ OP) (R_init Σ) H).
  Qed.
End KeysOptionalCons.
