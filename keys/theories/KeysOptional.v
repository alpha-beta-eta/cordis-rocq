(** * Hygienic keys with optional dependencies (keys/DESIGN.md, section 7)

    An optional dependency is on an exported name: the component uses it
    when the name resolves and does not wait for it. A name is present
    when its resolution has a unique winner ([Scoped.select]); with no
    candidate, or with a tie, it reads as absent, which is how
    edsl/runtime/rt.js composes the two. The program is chosen by which
    optional names are present when the fiber begins ([obody S]), and a
    present name is resolved like any exported dependency.

    Both extensions reduce to the core by putting a choice into the
    fiber's component and checking it is still current; the composition
    puts both choices there. A fiber's base component is the pair
    [(c, S)], [S] the optional names present at its last begin, and the
    keys table [xprog'] reads [(c, S)] as [c] with a [Global] dependency
    on each name of [S] and the variant [obody c (∈ S)] as its body. The
    selection of those names lives where the keys extension keeps every
    selection ([sel]). Then:

    - [X-Begin n]: re-choose [S] ([orecomp]); a child, which inherits the
      selection of its required exported dependencies only, also takes
      the current resolution of its present optional names. Then the keys
      rule [X-Begin], which for a root chooses the whole selection and for
      a child checks it is current;
    - [X-Step], [X-Divert], [X-Leave]: the keys rule while the presence is
      current ([ofresh]), otherwise the forced move to Unloading, as in
      the optional extension;
    - every other label: the keys rule.

    Results:
    - [kostep_cases]: every step is a keys step, a keys [X-Begin] after
      re-choosing presence, or the forced reload, which is a core step;
    - [kopreservation], [kowf_reachable]: the core invariant [WF] holds
      along every execution, through the keys extension's safety;
    - [kostep_conservative]: with no optional dependency anywhere, the
      step is the keys step of [xprog'], and [xprog'] is the keys table of
      the components (the keys extension is a fragment of the
      composition, with the same steps). The other side, the composition
      against the optional extension alone, is [KeysOptionalCons.v].

    Termination and progress are in [KeysOptionalLive.v]; confluence in
    [KeysOptionalConf.v] (no spawn) and [KeysOptionalSpawn.v] (spawned and
    reaction components declare no optional name). Nothing in the core
    imports this file. *)

From Stdlib Require Import List PeanoNat Bool.
From Cordis Require Import Prelude Service Calculus Preservation Progress CatalogExtension.
From CordisKeys Require Import Scoped.
Import ListNotations.

Section KeysOptional.
  Context {N : Type} (N_eq_dec : forall x y : N, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type}.

  (** ** Components with optional exported dependencies *)
  Record OComponent : Type := mkO {
    odeps : list (@Dep N);                (* required, private or exported *)
    oopt : list N;                        (* optional, exported names *)
    oprivs : list N;
    oexports : list N;
    oprio : N -> nat;
    obody : (N -> bool) -> @Prog N Σ C;   (* by presence of the optional names *)
    oreacts : list C;
    oinst : nat
  }.

  Context (oprog : C -> OComponent).

  (** A base component and the optional names present at its last begin. *)
  Definition C' : Type := (C * list N)%type.

  (** Spawned children and reaction children start with no optional name
      chosen; their own begin chooses. *)
  Fixpoint olift (P : @Prog N Σ C) : @Prog N Σ C' :=
    match P with
    | PDone => PDone
    | PFail => PFail
    | POp y a κ => POp y a (fun o => olift (κ o))
    | PProvide y st Q => PProvide y st (olift Q)
    | PSpawn c Q => PSpawn (c, []) (olift Q)
    end.

  (** Only declared optional names count. *)
  Definition chosen (c : C) (S : list N) : list N := filter (fun y => nmem N_eq_dec y (oopt (oprog c))) S.

  Definition xprog' (x : C') : @Scoped.XComponent N Σ C' :=
    let o := oprog (fst x) in
    Scoped.mkX Σ (odeps o ++ map Global (chosen (fst x) (snd x))) (oprivs o) (oexports o) (oprio o)
               (olift (obody o (fun y => nmem N_eq_dec y (snd x))))
               (map (fun c => (c, [])) (oreacts o)) (oinst o).

  Local Notation XC := (@Scoped.XC N C').
  Local Notation Key := (@Scoped.Key N).
  Local Notation State := (@State Key Σ XC).
  Local Notation Fiber := (@Fiber Key Σ XC).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation fparent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation kstep := (Scoped.kstep N_eq_dec Σ xprog').
  Local Notation select := (Scoped.select N_eq_dec Σ xprog').
  Local Notation selected := (Scoped.selected N_eq_dec Σ xprog').
  Local Notation WF := (WF (key_eq_dec N_eq_dec) Σ (Scoped.prog' N_eq_dec Σ xprog')).
  Local Notation step := (Calculus.step (key_eq_dec N_eq_dec) Σ (Scoped.prog' N_eq_dec Σ xprog')).

  (** ** Presence *)

  (** The optional names of [c] that resolve now, in declared order. *)
  Definition present (γ : State) (c : C) : list N := filter (selected γ) (oopt (oprog c)).

  (** A child never chooses, for optional names as for required ones (the
      keys rule): it takes what its parent's selection says. The parent's
      selection does not change while it is installed, so neither does
      this. A name the parent does not resolve reads as absent; the static
      obligation [kSub], which counts optional names, asks the parent to
      declare every exported name its children depend on. *)
  Definition parent_sel (γ : State) (f : Fiber) : Scoped.Env :=
    match fparent f with
    | Some p => match fibers γ p with Some fp => sel (fcomp fp) | None => [] end
    | None => []
    end.

  Definition resolved_in (e : Scoped.Env) (y : N) : bool :=
    match Scoped.assoc N_eq_dec y e with Some (_ :: _) => true | _ => false end.

  (** The presence fiber [f] should have: the current resolution for a root,
      its parent's for a child. *)
  Definition expected (γ : State) (f : Fiber) : list N :=
    let c := fst (base (fcomp f)) in
    match fparent f with
    | Some _ => filter (resolved_in (parent_sel γ f)) (oopt (oprog c))
    | None => present γ c
    end.

  (** The presence chosen at the last begin is still the expected one. *)
  Definition ofresh (γ : State) (f : Fiber) : bool :=
    if list_eq_dec N_eq_dec (expected γ f) (snd (base (fcomp f))) then true else false.

  Definition scope_of (γ : State) (y : N) : Scoped.Scope := match select γ y with Some s => s | None => [] end.

  (** Re-choose the presence of fiber [n]. A child keeps the selection it
      inherited for its required exported dependencies, drops what it took
      for optional names at an earlier begin, and takes its parent's
      selection for its present optional names; a root's whole selection
      is chosen by the keys rule right after. (Optional names are assumed
      not to be required dependencies too; a child declaring both would
      not begin, which is safe.) *)
  Definition orecomp (γ : State) (n : nat) (f : Fiber) : State :=
    let x := fcomp f in
    let c := fst (base x) in
    let S := expected γ f in
    let sel' := match fparent f with
                | Some _ => filter (fun p => negb (nmem N_eq_dec (fst p) (oopt (oprog c)))) (sel x)
                            ++ map (fun y => (y, Scoped.assoc_or N_eq_dec y (parent_sel γ f))) (chosen c S)
                | None => sel x
                end in
    set_fiber Σ γ n (mkFiber Σ (mkXC (c, S) (scope x) (env x) sel' (tick x))
                             (fparent f) (disposed f) (life f)).

  (** ** Rules *)
  Definition olab (ℓ : @Calculus.Label C) : @Calculus.Label C' :=
    match ℓ with
    | OInsert c => OInsert (c, [])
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

  Definition kostep (γ : State) (ℓ : @Calculus.Label C) : option State :=
    match ℓ with
    | LBegin n =>
        match fibers γ n with
        | Some f =>
            match life f with
            | Inactive _ None => kstep (orecomp γ n f) (LBegin n)
            | _ => None
            end
        | None => None
        end
    | LStep n =>
        match fibers γ n with
        | Some f => if ofresh γ f then kstep γ (LStep n) else None
        | None => None
        end
    | LDivert n =>
        match fibers γ n with
        | Some f =>
            if ofresh γ f then kstep γ (LDivert n)
            else match life f with
                 | Loading _ _ acc w => Some (set_life Σ γ n f (Unloading Σ acc w None))
                 | _ => None
                 end
        | None => None
        end
    | LLeave n =>
        match fibers γ n with
        | Some f =>
            if ofresh γ f then kstep γ (LLeave n)
            else match life f with
                 | Active _ acc w => Some (set_life Σ γ n f (Unloading Σ acc w None))
                 | _ => None
                 end
        | None => None
        end
    | _ => kstep γ (olab ℓ)
    end.

  Fixpoint korun (γ : State) (ls : list (@Calculus.Label C)) : option State :=
    match ls with
    | [] => Some γ
    | ℓ :: ls' => match kostep γ ℓ with Some γ' => korun γ' ls' | None => None end
    end.

  Definition KOReachable (γ : State) : Prop := exists ls, korun (@init Key Σ XC) ls = Some γ.

  (** ** Correspondence *)

  (** The forced reload is a core step: [L-Divert] / [L-Leave] for a
      disposed fiber (its core target is ⊥), [O-Restart] otherwise. *)
  Lemma forced_core (γ : State) n f l' :
    fibers γ n = Some f ->
    (forall P acc w, life f = Loading Σ P acc w -> l' = LDivert n) ->
    (forall acc w, life f = Active Σ acc w -> l' = LLeave n) ->
    forall acc w, (exists P, life f = Loading Σ P acc w) \/ life f = Active Σ acc w ->
    step γ l' = Some (set_life Σ γ n f (Unloading Σ acc w None)) \/
    step γ (ORestart n) = Some (set_life Σ γ n f (Unloading Σ acc w None)).
  Proof.
    intros Hn HL HA acc w Hl.
    destruct (disposed f) eqn:Hd.
    - left; destruct Hl as [[P Hl]|Hl].
      + rewrite (HL P acc w Hl); cbn [Calculus.step]; rewrite Hn, Hl.
        unfold target_is; rewrite (Scoped.target_disposed N_eq_dec Σ xprog' γ n f Hn Hd); reflexivity.
      + rewrite (HA acc w Hl); cbn [Calculus.step]; rewrite Hn, Hl.
        unfold target_is; rewrite (Scoped.target_disposed N_eq_dec Σ xprog' γ n f Hn Hd); reflexivity.
    - right; cbn [Calculus.step]; rewrite Hn, Hd.
      destruct Hl as [[P Hl]|Hl]; rewrite Hl; reflexivity.
  Qed.

  Theorem kostep_cases (γ γ' : State) ℓ :
    kostep γ ℓ = Some γ' ->
    kstep γ (olab ℓ) = Some γ' \/
    (exists n f, ℓ = LBegin n /\ fibers γ n = Some f /\ life f = Inactive Σ None /\
                 kstep (orecomp γ n f) (LBegin n) = Some γ') \/
    (exists l', step γ l' = Some γ').
  Proof.
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [kostep olab]; intros H;
      try (left; exact H).
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [[z|]| | |] eqn:Hl; try discriminate.
      right; left; exists n, f; auto.
    - destruct (fibers γ n) as [f|]; [|discriminate].
      destruct (ofresh γ f); [left; exact H | discriminate].
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (ofresh γ f); [left; exact H|].
      destruct (life f) as [|P acc w| |] eqn:Hl; try discriminate.
      injection H as <-; right; right.
      destruct (forced_core γ n f (LDivert n) Hn (fun _ _ _ _ => eq_refl)
                  (fun acc' w' E => ltac:(congruence)) acc w (or_introl (ex_intro _ P Hl)))
        as [S|S]; eexists; exact S.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (ofresh γ f); [left; exact H|].
      destruct (life f) as [| |acc w|] eqn:Hl; try discriminate.
      injection H as <-; right; right.
      destruct (forced_core γ n f (LLeave n) Hn (fun P acc' w' E => ltac:(congruence))
                  (fun _ _ _ => eq_refl) acc w (or_intror Hl))
        as [S|S]; eexists; exact S.
  Qed.

  (** ** Safety *)

  (** Re-choosing presence changes only an Inactive fiber's component, and
      keeps the keys it provides. *)
  Lemma wf_orecomp (γ : State) n f :
    WF γ -> fibers γ n = Some f -> life f = Inactive Σ None -> WF (orecomp γ n f).
  Proof.
    intros W Hn Hl; unfold orecomp.
    apply (Scoped.wf_recomp_gen N_eq_dec Σ xprog' γ n f); [exact W | exact Hn | reflexivity |].
    rewrite Hl; discriminate.
  Qed.

  Theorem kopreservation (γ γ' : State) ℓ : WF γ -> kostep γ ℓ = Some γ' -> WF γ'.
  Proof.
    intros W H.
    destruct (kostep_cases γ γ' ℓ H) as [S|[(n & f & _ & Hn & Hl & S)|(l' & S)]].
    - exact (Scoped.kpreservation N_eq_dec Σ xprog' γ γ' _ W S).
    - exact (Scoped.kpreservation N_eq_dec Σ xprog' _ γ' _ (wf_orecomp γ n f W Hn Hl) S).
    - exact (preservation (key_eq_dec N_eq_dec) Σ _ γ γ' l' W S).
  Qed.

  Theorem kowf_reachable (γ : State) : KOReachable γ -> WF γ.
  Proof.
    intros [ls H].
    assert (G : forall γ0, WF γ0 -> korun γ0 ls = Some γ -> WF γ).
    { clear H; induction ls as [|ℓ ls IH]; cbn; intros γ0 W0 H0.
      - injection H0 as <-; exact W0.
      - destruct (kostep γ0 ℓ) as [γ1|] eqn:Hs; [|discriminate].
        exact (IH γ1 (kopreservation γ0 γ1 ℓ W0 Hs) H0). }
    exact (G _ (wf_init (key_eq_dec N_eq_dec) Σ _) H).
  Qed.

  (** ** Conservativity: no optional dependency *)
  Definition NoOptional : Prop := forall c, oopt (oprog c) = [].

  (** Every fiber has chosen no optional name. *)
  Definition Unchosen (γ : State) : Prop := forall n f, fibers γ n = Some f -> snd (base (fcomp f)) = [].

  Lemma present_noopt (γ : State) c : NoOptional -> present γ c = [].
  Proof. intros H; unfold present; rewrite H; reflexivity. Qed.

  Lemma expected_noopt (γ : State) f : NoOptional -> expected γ f = [].
  Proof. intros H; unfold expected, present; rewrite H; destruct (fparent f); reflexivity. Qed.

  Lemma ofresh_noopt (γ : State) n f :
    NoOptional -> Unchosen γ -> fibers γ n = Some f -> ofresh γ f = true.
  Proof.
    intros H U Hn; unfold ofresh; rewrite expected_noopt by exact H; rewrite (U n f Hn).
    destruct (list_eq_dec N_eq_dec [] []) as [_|Q]; [reflexivity | contradiction Q; reflexivity].
  Qed.

  Lemma filter_keep (l : Scoped.Env) :
    filter (fun p => negb (nmem N_eq_dec (fst p) [])) l = l.
  Proof. induction l as [|p l IH]; [reflexivity | cbn [filter]; rewrite IH; reflexivity]. Qed.

  Lemma orecomp_noopt (γ : State) n f :
    NoOptional -> Unchosen γ -> fibers γ n = Some f -> orecomp γ n f = γ.
  Proof.
    intros H U Hn; unfold orecomp; rewrite expected_noopt by exact H.
    assert (E : base (fcomp f) = (fst (base (fcomp f)), [])).
    { rewrite <- (U n f Hn); destruct (base (fcomp f)); reflexivity. }
    destruct γ as [nx F B ol il]; cbn in *; unfold set_fiber, with_fibers; cbn.
    f_equal; apply functional_extensionality; intros m.
    unfold fupd; destruct (Nat.eqb_spec m n) as [->|]; [|reflexivity].
    rewrite Hn; destruct f as [[[c S] s e sl t] q d l]; cbn in *.
    injection E as ->; unfold chosen; rewrite (H c); cbn.
    destruct q; [|reflexivity].
    rewrite filter_keep, app_nil_r; reflexivity.
  Qed.

  Theorem kostep_conservative (γ : State) ℓ :
    NoOptional -> Unchosen γ -> kostep γ ℓ = kstep γ (olab ℓ).
  Proof.
    intros H U.
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [kostep olab]; try reflexivity.
    - destruct (fibers γ n) as [f|] eqn:Hn.
      + destruct (life f) as [[z|]| | |] eqn:Hl.
        * cbn [Scoped.kstep]; rewrite Hn, Hl; reflexivity.
        * rewrite (orecomp_noopt γ n f H U Hn); reflexivity.
        * cbn [Scoped.kstep]; rewrite Hn, Hl; reflexivity.
        * cbn [Scoped.kstep]; rewrite Hn, Hl; reflexivity.
        * cbn [Scoped.kstep]; rewrite Hn, Hl; reflexivity.
      + cbn [Scoped.kstep]; rewrite Hn; reflexivity.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|cbn [Scoped.kstep]; rewrite Hn; reflexivity].
      rewrite (ofresh_noopt γ n f H U Hn); reflexivity.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|cbn [Scoped.kstep]; rewrite Hn; reflexivity].
      rewrite (ofresh_noopt γ n f H U Hn); reflexivity.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|cbn [Scoped.kstep]; rewrite Hn; reflexivity].
      rewrite (ofresh_noopt γ n f H U Hn); reflexivity.
  Qed.

  (** With no optional dependency, [xprog' (c, [])] is the keys component
      whose body is [obody c] at "nothing present". *)
  Lemma xprog'_noopt c :
    NoOptional ->
    xprog' (c, []) = Scoped.mkX Σ (odeps (oprog c)) (oprivs (oprog c)) (oexports (oprog c)) (oprio (oprog c))
                                (olift (obody (oprog c) (fun _ => false)))
                                (map (fun c => (c, [])) (oreacts (oprog c))) (oinst (oprog c)).
  Proof. intros _; unfold xprog', chosen; cbn; rewrite app_nil_r; reflexivity. Qed.

  (** ** Conservativity along executions *)

  (** Every component the table can create has chosen nothing: spawned
      children and handlers start as [(c, [])], whatever their parent
      chose. *)
  Definition Unc (x : XC) : Prop := snd (base x) = [].

  Local Notation lift := (Scoped.lift N_eq_dec Σ xprog').
  Local Notation prog' := (Scoped.prog' N_eq_dec Σ xprog').
  Local Notation CS := (catalog_state Σ Unc).

  Lemma spawnin_lift x j P d : SpawnIn Σ d (lift x j (olift P)) -> Unc d.
  Proof.
    revert j; induction P as [| |y a κ IH|y st Q IH|c Q IH]; intros j H; cbn in H;
      inversion H; subst.
    - eapply IH; eassumption.
    - eapply IH; eassumption.
    - reflexivity.
    - eapply IH; eassumption.
  Qed.

  Lemma handlers_unc x i cs d :
    In d (Scoped.handlers N_eq_dec Σ xprog' x i (map (fun c => (c, [])) cs)) -> Unc d.
  Proof.
    revert i; induction cs as [|c cs IH]; intros i H; cbn in H; [destruct H|].
    destruct H as [<-|H]; [reflexivity | exact (IH (S i) H)].
  Qed.

  Lemma unc_closed : forall x d, Unc x -> Spawns Σ prog' x d -> Unc d.
  Proof.
    intros x d _ [H|H]; cbn in H.
    - exact (spawnin_lift x 0 _ d H).
    - exact (handlers_unc x 0 _ d H).
  Qed.

  Lemma cs_unchosen (γ : State) : CS γ -> Unchosen γ.
  Proof. intros H n f Hn; exact (proj1 (H n f Hn)). Qed.

  (** Re-stamping a fiber's selection or tick keeps its base and life. *)
  Lemma cs_refiber (γ : State) n f x' :
    CS γ -> fibers γ n = Some f -> base x' = base (fcomp f) ->
    CS (set_fiber Σ γ n (mkFiber Σ x' (fparent f) (disposed f) (life f))).
  Proof.
    intros H Hn E; apply catalog_set_fiber; [exact H|].
    destruct (H n f Hn) as [Hc Hl]; split; [unfold Unc; cbn; rewrite E; exact Hc | exact Hl].
  Qed.

  (** Every keys step of a lifted label keeps the invariant, whatever
      optional names are declared. *)
  Local Ltac destruct_if S := match type of S with context [if ?b then _ else _] => destruct b end.

  Lemma cs_kstep (γ γ' : State) ℓ : CS γ -> kstep γ (olab ℓ) = Some γ' -> CS γ'.
  Proof.
    intros H S.
    pose proof (fun γ0 γ1 l => catalog_step_preserved (key_eq_dec N_eq_dec) Σ prog' Unc unc_closed γ0 γ1 l)
      as Pres.
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [olab Scoped.kstep] in S;
      try (refine (Pres γ γ' _ H _ S); exact I).
    - destruct_if S; [discriminate|].
      refine (Pres γ γ' _ H _ S); unfold catalog_label, Unc; cbn; reflexivity.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [[z|]| | |]; try discriminate.
      destruct (fparent f).
      + destruct_if S; [refine (Pres γ γ' _ H _ S); exact I | discriminate].
      + destruct_if S; [|discriminate].
        unfold Scoped.recomp in S;
        refine (Pres _ γ' _ _ _ S); [apply cs_refiber; [exact H | exact Hn | reflexivity] | exact I].
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct_if S; [refine (Pres γ γ' _ H _ S); exact I | discriminate].
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct_if S; [refine (Pres γ γ' _ H _ S); exact I|].
      destruct (life f); try discriminate; injection S as <-.
      apply catalog_set_life; [exact H | exact (proj1 (H n f Hn)) | exact I].
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct_if S; [refine (Pres γ γ' _ H _ S); exact I|].
      destruct (life f); try discriminate; injection S as <-.
      apply catalog_set_life; [exact H | exact (proj1 (H n f Hn)) | exact I].
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f); try discriminate.
      unfold Scoped.retick in S;
      refine (Pres _ γ' _ _ _ S); [apply cs_refiber; [exact H | exact Hn | reflexivity] | exact I].
  Qed.

  (** With no optional dependency, the composition runs a word exactly as
      the keys extension runs it, from every state of the invariant. *)
  Theorem korun_conservative (γ : State) ls :
    NoOptional -> CS γ -> korun γ ls = Scoped.krun N_eq_dec Σ xprog' γ (map olab ls).
  Proof.
    intros No; revert γ; induction ls as [|ℓ ls IH]; intros γ H; [reflexivity|]; cbn.
    rewrite (kostep_conservative γ ℓ No (cs_unchosen γ H)).
    destruct (kstep γ (olab ℓ)) as [γ'|] eqn:S; [|reflexivity].
    exact (IH γ' (cs_kstep γ γ' ℓ H S)).
  Qed.

  Corollary korun_conservative_init ls :
    NoOptional -> korun (@init Key Σ XC) ls = Scoped.krun N_eq_dec Σ xprog' (@init Key Σ XC) (map olab ls).
  Proof. intros No; exact (korun_conservative _ ls No (catalog_state_init Σ Unc)). Qed.

  (** [Unchosen] holds along every execution of a program without optional
      dependencies, so [kostep_conservative] applies at every step. *)
  Theorem unchosen_reachable (γ : State) : NoOptional -> KOReachable γ -> Unchosen γ.
  Proof.
    intros No [ls H]; apply cs_unchosen.
    assert (G : forall γ0, CS γ0 -> korun γ0 ls = Some γ -> CS γ).
    { clear H; induction ls as [|ℓ ls IH]; cbn; intros γ0 C0 H0.
      - injection H0 as <-; exact C0.
      - rewrite (kostep_conservative γ0 ℓ No (cs_unchosen γ0 C0)) in H0.
        destruct (kstep γ0 (olab ℓ)) as [γ1|] eqn:S; [|discriminate].
        exact (IH γ1 (cs_kstep γ0 γ1 ℓ C0 S) H0). }
    exact (G _ (catalog_state_init Σ Unc) H).
  Qed.
End KeysOptional.
