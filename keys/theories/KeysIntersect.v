(** * Hygienic keys with intersection lifetimes (keys/DESIGN.md, section 7)

    The intersection-lifetime extension ([Ext/Intersect.v]) gives a
    component handler families [E -> C]: [I-React n i e] fires the [i]-th
    handler of [n] at payload [e], and the child it creates depends on the
    entry of the instance [e] names (an agent), so the effect goes when
    either the plugin or the agent ends. It is the core [O-React] under the
    table whose handlers are instantiated at [e].

    With hygienic keys an instance's entry is an exported name, and a
    child never chooses its exported dependencies: it inherits its
    parent's selection ([Scoped.inherit]). The parent cannot declare the
    entry of an agent that does not exist yet, so the reaction child would
    inherit nothing for it and never begin. The composition therefore lets
    a reaction child choose for itself what it did not inherit, which is
    how edsl/runtime/rt.js composes the two: at its begin, a fiber whose
    scope is a reaction scope ([Re i t :: s]) takes the current resolution
    of every exported dependency its parent left unresolved ([own]).
    Spawned children keep the keys rule. Inherited entries are never
    re-chosen, so the effect of the reaction still sees the parent's
    selection for what the parent declared.

    The rules:
    - [K-React n i e]: the keys [X-React] under the table whose handlers
      are instantiated at [e] ([tableE (Some e)]);
    - [K-Begin n]: [own] (for a reaction child), then the keys [X-Begin];
    - every other label: the keys rule, under the table with no handlers.

    Results:
    - [kistep_cases]: every step is a keys step of one of the tables,
      possibly after [own];
    - [kipreservation], [kiwf_reachable]: the core invariant [WF] holds
      along every execution;
    - [kistep_conservative]: when no fiber has an unresolved inherited
      entry (the parent declares everything its reaction children use,
      which the keys extension's link check asks) and handlers do not look
      at the payload, a step is the keys step of the one table
      ([kstep_tablesE]: no rule but the reaction reads handlers).

    Containment, recovery and liveness ([effect_within], [irecovery],
    [itermination] of the intersection extension) are not re-proved for
    the composition. Nothing in the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool.
From Cordis Require Import Prelude Service Calculus Preservation.
From CordisKeys Require Import Scoped.
Import ListNotations.

Section KeysIntersect.
  Context {N : Type} (N_eq_dec : forall x y : N, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} {E : Type}.

  (** ** Components with handler families *)
  Record IComponent : Type := mkI {
    ideps : list (@Dep N);
    iprivs : list N;
    iexports : list N;
    iprio : N -> nat;
    ibody : @Prog N Σ C;
    ireacts : list (E -> C);
    iinst : nat
  }.

  Context (iprog : C -> IComponent).

  (** The keys table with handlers instantiated at [e], or with none. *)
  Definition tableE (x : option E) (c : C) : @Scoped.XComponent N Σ C :=
    let ic := iprog c in
    Scoped.mkX Σ (ideps ic) (iprivs ic) (iexports ic) (iprio ic) (ibody ic)
               (match x with Some e => map (fun h => h e) (ireacts ic) | None => [] end) (iinst ic).

  Local Notation XC := (@Scoped.XC N C).
  Local Notation Key := (@Scoped.Key N).
  Local Notation State := (@State Key Σ XC).
  Local Notation Fiber := (@Fiber Key Σ XC).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation fparent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation kstepE x := (Scoped.kstep N_eq_dec Σ (tableE x)).
  Local Notation tableN := (tableE None).
  Local Notation WF := (WF (key_eq_dec N_eq_dec) Σ (Scoped.prog' N_eq_dec Σ tableN)).

  (** ** Reaction children choose what they did not inherit *)
  Definition reaction_scope (s : Scoped.Scope) : bool :=
    match s with Re _ _ :: _ => true | _ => false end.

  (** An inherited entry the parent had no selection for reads as the
      empty scope, which no fiber has ([Scoped.assoc_or]). *)
  Definition unresolved (p : N * Scoped.Scope) : bool :=
    match snd p with [] => true | _ => false end.

  Definition own_sel (γ : State) (s : Scoped.Env) : Scoped.Env :=
    map (fun p => if unresolved p
                  then (fst p, match Scoped.select N_eq_dec Σ tableN γ (fst p) with Some sc => sc | None => [] end)
                  else p) s.

  Definition own (γ : State) (n : nat) (f : Fiber) : State :=
    let x := fcomp f in
    if reaction_scope (scope x) then
      set_fiber Σ γ n (mkFiber Σ (mkXC (base x) (scope x) (env x) (own_sel γ (sel x)) (tick x))
                               (fparent f) (disposed f) (life f))
    else γ.

  (** ** Rules *)
  Inductive KILabel : Type :=
  | KCore (ℓ : @Label C)
  | KReact (n i : nat) (e : E).

  Definition kistep (γ : State) (ℓ : KILabel) : option State :=
    match ℓ with
    | KCore (LBegin n) =>
        match fibers γ n with
        | Some f =>
            match life f with
            | Inactive _ None => kstepE None (own γ n f) (LBegin n)
            | _ => None
            end
        | None => None
        end
    | KCore ℓ => kstepE None γ ℓ
    | KReact n i e => kstepE (Some e) γ (OReact n i)
    end.

  Fixpoint kirun (γ : State) (ls : list KILabel) : option State :=
    match ls with
    | [] => Some γ
    | ℓ :: ls' => match kistep γ ℓ with Some γ' => kirun γ' ls' | None => None end
    end.

  Definition KIReachable (γ : State) : Prop := exists ls, kirun (@init Key Σ XC) ls = Some γ.

  (** ** Tables that agree but for their handlers *)

  (** [WF] reads dependencies and provisions only. *)
  Lemma wf_tablesE x y (γ : State) :
    Preservation.WF (key_eq_dec N_eq_dec) Σ (Scoped.prog' N_eq_dec Σ (tableE x)) γ ->
    Preservation.WF (key_eq_dec N_eq_dec) Σ (Scoped.prog' N_eq_dec Σ (tableE y)) γ.
  Proof. intros W; destruct W; split; assumption. Qed.

  Theorem kistep_cases (γ γ' : State) ℓ :
    kistep γ ℓ = Some γ' ->
    (exists x l, kstepE x γ l = Some γ') \/
    (exists n f, fibers γ n = Some f /\ life f = Inactive Σ None /\ kstepE None (own γ n f) (LBegin n) = Some γ').
  Proof.
    destruct ℓ as [ℓ|n i e]; cbn [kistep]; intros H.
    - destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n];
        try (left; exists None; eexists; exact H).
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [[z|]| | |] eqn:Hl; try discriminate.
      right; exists n, f; auto.
    - left; exists (Some e); eexists; exact H.
  Qed.

  (** Rules other than the reaction do not read handlers. *)
  Lemma kstep_tablesE x y (γ : State) ℓ :
    (forall n i, ℓ <> OReact n i) -> kstepE x γ ℓ = kstepE y γ ℓ.
  Proof. intros H; destruct ℓ; try reflexivity; exfalso; eapply H; reflexivity. Qed.

  (** ** Safety *)
  Lemma wf_own (γ : State) n f :
    WF γ -> fibers γ n = Some f -> life f = Inactive Σ None -> WF (own γ n f).
  Proof.
    intros W Hn Hl; unfold own.
    destruct (reaction_scope (scope (fcomp f))); [|exact W].
    apply (Scoped.wf_recomp_gen N_eq_dec Σ tableN γ n f); [exact W | exact Hn | reflexivity |].
    rewrite Hl; discriminate.
  Qed.

  Theorem kipreservation (γ γ' : State) ℓ : WF γ -> kistep γ ℓ = Some γ' -> WF γ'.
  Proof.
    intros W H.
    destruct (kistep_cases γ γ' ℓ H) as [(x & l & S)|(n & f & Hn & Hl & S)].
    - apply (wf_tablesE x None).
      exact (Scoped.kpreservation N_eq_dec Σ (tableE x) γ γ' l (wf_tablesE None x γ W) S).
    - exact (Scoped.kpreservation N_eq_dec Σ tableN _ γ' _ (wf_own γ n f W Hn Hl) S).
  Qed.

  Theorem kiwf_reachable (γ : State) : KIReachable γ -> WF γ.
  Proof.
    intros [ls H].
    assert (G : forall γ0, WF γ0 -> kirun γ0 ls = Some γ -> WF γ).
    { clear H; induction ls as [|ℓ ls IH]; cbn; intros γ0 W0 H0.
      - injection H0 as <-; exact W0.
      - destruct (kistep γ0 ℓ) as [γ1|] eqn:Hs; [|discriminate].
        exact (IH γ1 (kipreservation γ0 γ1 ℓ W0 Hs) H0). }
    exact (G _ (wf_init (key_eq_dec N_eq_dec) Σ _) H).
  Qed.

  (** ** Conservativity *)

  (** Every inherited entry is resolved. *)
  Definition Resolved (γ : State) : Prop :=
    forall n f, fibers γ n = Some f -> forallb (fun p => negb (unresolved p)) (sel (fcomp f)) = true.

  Lemma own_sel_resolved (γ : State) s :
    forallb (fun p => negb (unresolved p)) s = true -> own_sel γ s = s.
  Proof.
    unfold own_sel; induction s as [|p s IH]; cbn [map forallb]; [reflexivity|].
    intros H; apply andb_true_iff in H as [Hp Hs].
    destruct (unresolved p); [discriminate|].
    rewrite (IH Hs); reflexivity.
  Qed.

  Lemma own_resolved (γ : State) n f :
    Resolved γ -> fibers γ n = Some f -> own γ n f = γ.
  Proof.
    intros Rs Hn; unfold own.
    destruct (reaction_scope (scope (fcomp f))); [|reflexivity].
    rewrite (own_sel_resolved γ _ (Rs n f Hn)).
    destruct γ as [nx F B ol il]; cbn in *; unfold set_fiber, with_fibers; cbn.
    f_equal; apply functional_extensionality; intros m.
    unfold fupd; destruct (Nat.eqb_spec m n) as [->|]; [|reflexivity].
    rewrite Hn; destruct f as [[c s e S t] q d l]; reflexivity.
  Qed.

  (** Handlers that do not look at the payload: a keys table [t] whose
      handlers are those of [tableE (Some e)] for every [e]. *)
  Context (t : C -> @Scoped.XComponent N Σ C).
  Hypothesis t_agrees : forall e, tableE (Some e) = t.

  Lemma kistep_core_resolved (γ : State) ℓ :
    Resolved γ -> kistep γ (KCore ℓ) = Scoped.kstep N_eq_dec Σ tableN γ ℓ.
  Proof.
    intros Rs.
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [kistep]; try reflexivity.
    destruct (fibers γ n) as [f|] eqn:Hn.
    - rewrite (own_resolved γ n f Rs Hn).
      destruct (life f) as [[z|]| | |] eqn:Hl; [| |cbn [Scoped.kstep]; rewrite Hn, Hl; reflexivity ..].
      + cbn [Scoped.kstep]; rewrite Hn, Hl; reflexivity.
      + reflexivity.
    - cbn [Scoped.kstep]; rewrite Hn; reflexivity.
  Qed.

  (** Given any payload [e0] (the type of payloads is inhabited), every
      step of the keys calculus over [t] is a step of the composition: a
      reaction at any payload, and every other label as it is. *)
  Theorem kistep_conservative (e0 : E) (γ : State) ℓ :
    Resolved γ ->
    ((forall n i, ℓ <> OReact n i) -> kistep γ (KCore ℓ) = Scoped.kstep N_eq_dec Σ t γ ℓ) /\
    (forall n i e, ℓ = OReact n i -> kistep γ (KReact n i e) = Scoped.kstep N_eq_dec Σ t γ (OReact n i)).
  Proof.
    intros Rs; split.
    - intros NR; rewrite (kistep_core_resolved γ ℓ Rs), <- (t_agrees e0).
      exact (kstep_tablesE None (Some e0) γ ℓ NR).
    - intros n i e ->; cbn [kistep]; rewrite (t_agrees e); reflexivity.
  Qed.
End KeysIntersect.
