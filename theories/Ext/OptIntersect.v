(** * Optional dependencies with intersection lifetimes (edsl/EDSL.md, section 17)

    A component may have both optional dependencies ([Optional.v]: its
    program is chosen by which optional keys are present, and it reloads
    when that changes) and handler families [E -> C] ([Intersect.v]:
    [I-React n i e] runs the [i]-th handler's instance at [e]).

    Both extensions build core tables and differ from the core only in a
    few rules, so they compose by composing the constructions:
    [xtab x] is the optional-dependency table with handlers instantiated
    at [x] (none for [None]); [I-React n i e] is the optional extension's
    [O-React n i] under [xtab (Some e)], and every other label is the
    optional extension's rule under [xtab None]. The tables differ only in
    their handler lists, which no rule but [O-React] reads
    ([xstep_tables]), as in [Intersect.step_tables].

    Results:
    - [oireact_core], [oistep_core]: every step is a core step of one of
      the tables [prog' (xtab x)], a core [L-Begin] after re-choosing
      presence, or a core [O-Restart];
    - [oipreservation], [oiwf_reachable]: the core invariant [WF] holds
      along every execution;
    - [oi_contained]: containment as in [ExtSummary.isum_wf]: an installed
      fiber lives within its parent and every provider it resolves, and
      while a fiber still resolves a provision of an Unloading owner, the
      owner undoes nothing and retires no child;
    - [oi_of_optional]: with handlers that do not look at the payload, the
      composition is the optional extension;
      [oi_of_intersect]: at a state whose fibers all still see the
      presence they chose (in particular, with no optional key, a state
      whose fibers chose none), a step is the intersection extension's
      step over the same component type.

    Liveness and recovery are not re-proved for the composition: they hold
    for each extension alone ([ExtSummary] sections 1 and 3), and neither
    proof transfers by a change of tables, since reaction children are
    created by a rule the optional extension does not have, and presence
    is re-chosen by a rule the intersection extension does not have.
    Confluence is not covered, as in the core.

    Nothing in the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool FunctionalExtensionality.
From Cordis Require Import Prelude Service Calculus Preservation Ordering.
From Cordis Require Ext.Optional Ext.Intersect.
Import ListNotations.

Section OptIntersect.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} {E : Type}.

  (** ** Components with optional dependencies and handler families *)
  Record OIComponent : Type := mkOI {
    odeps : list K;
    oopt : list K;
    oprovs : list K;
    obody : (K -> bool) -> @Prog K Σ C;
    oreacts : list (E -> C)
  }.

  Context (oprog : C -> OIComponent).

  Local Notation C' := (@Optional.C' K C).
  Local Notation State := (@State K Σ C').
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).

  (** The optional-dependency table with handlers instantiated at [x]. *)
  Definition xtab (x : option E) (c : C) : @Optional.XComponent K Σ C :=
    let oc := oprog c in
    Optional.mkX Σ (odeps oc) (oopt oc) (oprovs oc) (obody oc)
      (match x with Some e => map (fun h => h e) (oreacts oc) | None => [] end).

  Local Notation progX x := (Optional.prog' K_eq_dec Σ (xtab x)).
  Local Notation xstepX x := (Optional.xstep K_eq_dec Σ (xtab x)).
  Local Notation WF := (WF K_eq_dec Σ (progX None)).

  Inductive OILabel : Type :=
  | OICore (ℓ : @Calculus.Label C)    (* an optional-extension label; [O-React] has no handler *)
  | OIReact (n i : nat) (e : E).      (* the i-th handler of [n], at payload [e] *)

  Definition oistep (γ : State) (ℓ : OILabel) : option State :=
    match ℓ with
    | OICore ℓ => xstepX None γ ℓ
    | OIReact n i e => xstepX (Some e) γ (OReact n i)
    end.

  Fixpoint oirun (γ : State) (ls : list OILabel) : option State :=
    match ls with
    | [] => Some γ
    | ℓ :: ls' => match oistep γ ℓ with Some γ' => oirun γ' ls' | None => None end
    end.

  Definition OIReachable (γ : State) : Prop := exists ls, oirun (@init K Σ C') ls = Some γ.

  (** ** Tables that agree but for their handler lists *)

  (** Rules other than [O-React] do not read handler lists: presence,
      freshness and re-choosing read only the optional keys, and the core
      rules other than [O-React] read only dependencies, provisions and
      programs. *)
  Lemma xstep_tables x y (γ : State) ℓ :
    (forall n i, ℓ <> OReact n i) -> xstepX x γ ℓ = xstepX y γ ℓ.
  Proof. intros H; destruct ℓ; try reflexivity; exfalso; eapply H; reflexivity. Qed.

  Lemma wf_tables x y (γ : State) :
    Preservation.WF K_eq_dec Σ (progX x) γ -> Preservation.WF K_eq_dec Σ (progX y) γ.
  Proof. intros W; destruct W; split; assumption. Qed.

  (** A reaction is the core [O-React] under the table whose handlers are
      instantiated at its payload. *)
  Lemma oireact_core (γ : State) n i e :
    oistep γ (OIReact n i e) = step K_eq_dec Σ (progX (Some e)) γ (OReact n i).
  Proof. reflexivity. Qed.

  (** Every step is a core step of one of the tables, a core [L-Begin]
      after re-choosing presence, or a core [O-Restart]. *)
  Theorem oistep_core (γ γ' : State) ℓ :
    oistep γ ℓ = Some γ' ->
    exists x,
      (exists ℓ0, step K_eq_dec Σ (progX x) γ ℓ0 = Some γ') \/
      (exists n f, fibers γ n = Some f /\ life f = Inactive Σ None /\
         step K_eq_dec Σ (progX x) (Optional.recomp Σ (xtab x) γ n f) (LBegin n) = Some γ').
  Proof.
    destruct ℓ as [ℓ|n i e]; cbn [oistep]; intros H.
    - exists None; destruct (Optional.xstep_core K_eq_dec Σ (xtab None) γ γ' ℓ H)
        as [S|[(n & f & _ & Hn & Hl & S)|(n & S)]].
      + left; eexists; exact S.
      + right; exists n, f; auto.
      + left; eexists; exact S.
    - exists (Some e); left; eexists; exact H.
  Qed.

  (** ** Safety *)
  Theorem oipreservation (γ γ' : State) ℓ : WF γ -> oistep γ ℓ = Some γ' -> WF γ'.
  Proof.
    intros W; destruct ℓ as [ℓ|n i e]; cbn [oistep]; intros H.
    - exact (Optional.xpreservation K_eq_dec Σ (xtab None) γ γ' ℓ W H).
    - apply (wf_tables (Some e) None).
      exact (Optional.xpreservation K_eq_dec Σ (xtab (Some e)) γ γ' _ (wf_tables None (Some e) γ W) H).
  Qed.

  Theorem oiwf_reachable (γ : State) : OIReachable γ -> WF γ.
  Proof.
    intros [ls H].
    assert (G : forall γ0, WF γ0 -> oirun γ0 ls = Some γ -> WF γ).
    { clear H; induction ls as [|ℓ ls IH]; cbn; intros γ0 W0 H0.
      - injection H0 as <-; exact W0.
      - destruct (oistep γ0 ℓ) as [γ1|] eqn:Hs; [|discriminate].
        exact (IH γ1 (oipreservation γ0 γ1 ℓ W0 Hs) H0). }
    exact (G _ (wf_init K_eq_dec Σ (progX None)) H).
  Qed.

  (** ** Containment *)
  Theorem oi_contained (γ : State) :
    OIReachable γ ->
    (forall x fx, fibers γ x = Some fx ->
       (forall q, Calculus.parent Σ fx = Some q ->
          exists fq, fibers γ q = Some fq /\ is_installed Σ (life fq) = true) /\
       (forall k p, In (k, p) (view_of Σ (life fx)) ->
          exists b fo, binds Σ γ k = Some b /\ pid Σ b = p /\ owner Σ b <> x /\
                       fibers γ (owner Σ b) = Some fo /\ is_installed Σ (life fo) = true)) /\
    (forall n f acc w z k p m fm k',
       fibers γ n = Some f -> life f = Unloading Σ acc w z ->
       In (UProv Σ k p) acc -> m <> n -> fibers γ m = Some fm ->
       In (k', p) (view_of Σ (life fm)) ->
       oistep γ (OICore (LUndo n)) = None /\ oistep γ (OICore (LRetireChild n)) = None).
  Proof.
    intros R; pose proof (oiwf_reachable γ R) as W; split.
    - intros x fx Hx; split.
      + intros q Hq; destruct (wf_parent K_eq_dec Σ (progX None) γ W x fx q Hx Hq) as (fq & Hfq & Iq & _).
        exists fq; auto.
      + intros k p Hin; exact (provider_outlives K_eq_dec Σ (progX None) γ x fx k p W Hx Hin).
    - intros n f acc w z k p m fm k' Hn Hl Hu Hmn Hm Hv.
      exact (unload_blocked K_eq_dec Σ (progX None) γ n f acc w z k p m fm k' W Hn Hl Hu Hmn Hm Hv).
  Qed.

  (** ** Conservativity *)

  (** At a state whose fibers all still see the presence they chose
      ([Optional.AllFresh]), a step is the intersection extension's step
      over the same component type; with no optional key, every state
      whose fibers chose none is such a state ([Optional.plain_allfresh]). *)
  Definition itab (x : C') : @Intersect.IComponent K Σ C' E :=
    let c := progX None x in
    Intersect.mkI Σ (deps Σ c) (provs Σ c) (body Σ c)
      (map (fun h e => (h e, @nil K)) (oreacts (oprog (fst x)))).

  Lemma itab_tables x : Intersect.progE Σ itab x = progX x.
  Proof.
    apply functional_extensionality; intros [c S].
    unfold Intersect.progE, Optional.prog', itab, xtab; cbn.
    destruct x as [e|]; [|reflexivity].
    rewrite !map_map; reflexivity.
  Qed.

  Theorem oi_of_intersect (γ : State) :
    Optional.AllFresh K_eq_dec Σ (xtab None) γ ->
    (forall ℓ, oistep γ (OICore ℓ) = Intersect.istep K_eq_dec Σ itab γ (Intersect.ICore (Optional.xlab ℓ))) /\
    (forall n i e, oistep γ (OIReact n i e) = Intersect.istep K_eq_dec Σ itab γ (Intersect.IReact n i e)).
  Proof.
    intros AF; split.
    - intros ℓ; cbn [oistep Intersect.istep].
      rewrite (Optional.xstep_conservative K_eq_dec Σ (xtab None) γ ℓ AF).
      rewrite (itab_tables None); reflexivity.
    - intros n i e; cbn [oistep Intersect.istep]; rewrite (itab_tables (Some e)); reflexivity.
  Qed.

  Section Stable.
    (** Handlers that do not look at the payload: an optional-extension
        table [xp] read as one with handler families. *)
    Context (xp : C -> @Optional.XComponent K Σ C) (e0 : E).

    Hypothesis Hxp : forall c,
      oprog c = mkOI (Optional.xdeps Σ (xp c)) (Optional.xopt Σ (xp c)) (Optional.xprovs Σ (xp c))
                     (Optional.xbody Σ (xp c)) (map (fun c' (_ : E) => c') (Optional.xreacts Σ (xp c))).

    Lemma xtab_stable e : xtab (Some e) = xp.
    Proof.
      apply functional_extensionality; intros c; unfold xtab; rewrite Hxp; cbn.
      rewrite map_map, map_id; destruct (xp c); reflexivity.
    Qed.

    (** The optional extension's labels: a reaction fires at any payload. *)
    Definition embed (ℓ : @Calculus.Label C) : OILabel :=
      match ℓ with OReact n i => OIReact n i e0 | _ => OICore ℓ end.

    Theorem oi_of_optional (γ : State) ℓ :
      oistep γ (embed ℓ) = Optional.xstep K_eq_dec Σ xp γ ℓ.
    Proof.
      rewrite <- (xtab_stable e0).
      destruct ℓ; cbn [embed oistep]; try reflexivity;
        apply xstep_tables; intros ? ? ?; discriminate.
    Qed.
  End Stable.
End OptIntersect.

Print Assumptions oiwf_reachable.
Print Assumptions oi_contained.
Print Assumptions oi_of_intersect.
Print Assumptions oi_of_optional.
