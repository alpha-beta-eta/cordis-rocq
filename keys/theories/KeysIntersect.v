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
    - [resolved_reachable], [kirun_conservative_init]: under the link
      condition [Linked] (what a component spawns, and its handlers at any
      payload, depend through the exported namespace only on names it
      declares), every reachable state is [Resolved]; so with handlers that
      do not look at the payload, the composition runs every word of the
      keys calculus as the keys calculus does, refusal included. The
      invariant is the guarded slice of [CatalogExtension.v]: a root is
      inserted with nothing selected and only becomes ready at its begin.

    Termination and progress of the composition are in
    [KeysIntersectLive.v]; containment and recovery ([effect_within],
    [irecovery] of the intersection extension) are not re-proved for it. Nothing in the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool.
From Cordis Require Import Prelude Service Calculus Preservation Progress CatalogExtension.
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

  (** ** [Resolved] along executions *)

  (** [Resolved] does not hold by itself: a child inherits [[]] for an
      exported name its parent does not declare. The link condition: what
      a component spawns, and what its handlers become at any payload,
      depends through the exported namespace only on names the component
      declares itself (the keys extension's [kSub], for handlers too). *)
  Local Notation gl := (Scoped.globals Σ tableN).

  Definition Linked : Prop :=
    (forall c d, SpawnIn Σ d (ibody (iprog c)) -> incl (gl d) (gl c)) /\
    (forall c h e, In h (ireacts (iprog c)) -> incl (gl (h e)) (gl c)).

  Definition rsel (s : Scoped.Env) : Prop := forallb (fun p => negb (unresolved p)) s = true.

  (** The slice: every entry of the selection is resolved, and the scope is
      not empty (a fiber's scope never is). Ready: the selection names
      every exported dependency, which holds from the first begin on. *)
  Definition rold (x : XC) : Prop := rsel (sel x) /\ scope x <> [].
  Definition rready (x : XC) : Prop := incl (gl (base x)) (map fst (sel x)).

  Local Notation RS := (gstate Σ rold rready).

  Lemma globals_tableE xo c : Scoped.globals Σ (tableE xo) c = gl c.
  Proof. reflexivity. Qed.

  Lemma lift_spawn xo x d Q :
    SpawnIn Σ d Q -> forall j P, Q = Scoped.lift N_eq_dec Σ (tableE xo) x j P ->
    exists s c, d = Scoped.child N_eq_dec Σ (tableE xo) x s c /\ SpawnIn Σ c P.
  Proof.
    induction 1; intros j P0 Eq; destruct P0; cbn in Eq; try discriminate; injection Eq; intros; subst.
    - eexists _, _; split; [reflexivity | apply spi_here].
    - edestruct (IHSpawnIn j _ eq_refl) as (s & c' & -> & Hc).
      exists s, c'; split; [reflexivity | eapply spi_op; exact Hc].
    - edestruct (IHSpawnIn j _ eq_refl) as (s & c' & -> & Hc).
      exists s, c'; split; [reflexivity | apply spi_prov; exact Hc].
    - edestruct (IHSpawnIn (S j) _ eq_refl) as (s & c' & -> & Hc).
      exists s, c'; split; [reflexivity | apply spi_spawn; exact Hc].
  Qed.

  Lemma handlers_spawn xo x i cs d :
    In d (Scoped.handlers N_eq_dec Σ (tableE xo) x i cs) ->
    exists s c, d = Scoped.child N_eq_dec Σ (tableE xo) x s c /\ In c cs.
  Proof.
    revert i; induction cs as [|c cs IH]; intros i H; cbn in H; [destruct H|].
    destruct H as [<-|H].
    - exists (Re i (tick x)), c; split; [reflexivity | left; reflexivity].
    - destruct (IH (S i) H) as (s & c' & -> & Hc); exists s, c'; split; [reflexivity | right; exact Hc].
  Qed.

  Lemma assoc_resolved y e :
    rsel e -> In y (map fst e) -> exists s, Scoped.assoc N_eq_dec y e = Some s /\ s <> [].
  Proof.
    unfold rsel; induction e as [|[y0 s0] e IH]; cbn; [intros _ []|].
    intros H Hin; apply andb_true_iff in H as [H0 He].
    unfold Scoped.neqb; destruct (N_eq_dec y y0) as [->|Ne].
    - exists s0; split; [reflexivity|]. intros ->; discriminate.
    - apply IH; [exact He|]. destruct Hin as [->|Hin]; [contradiction Ne; reflexivity | exact Hin].
  Qed.

  (** A child of a ready component in the slice is in the slice and ready. *)
  Lemma child_rold xo x s c :
    rold x -> rready x -> incl (gl c) (gl (base x)) ->
    rold (Scoped.child N_eq_dec Σ (tableE xo) x s c) /\ rready (Scoped.child N_eq_dec Σ (tableE xo) x s c).
  Proof.
    intros [Rx _] Hx Hc; unfold Scoped.child, Scoped.inherit, rold, rready; cbn [sel scope base].
    rewrite globals_tableE.
    split; [split; [|discriminate]|].
    - unfold rsel; apply forallb_forall; intros p Hp.
      apply in_map_iff in Hp as (y & <- & Hy).
      destruct (assoc_resolved y (sel x) Rx (Hx y (Hc y Hy))) as (s0 & Ey & Ns).
      cbn; unfold Scoped.assoc_or; rewrite Ey; destruct s0; [contradiction Ns; reflexivity | reflexivity].
    - rewrite map_map, map_id; apply incl_refl.
  Qed.

  Lemma rclosed (L : Linked) xo :
    forall c d, rold c -> rready c -> Spawns Σ (Scoped.prog' N_eq_dec Σ (tableE xo)) c d -> rold d /\ rready d.
  Proof.
    intros x d Ox Rx [H|H]; cbn in H.
    - destruct (lift_spawn xo x d _ H 0 _ eq_refl) as (s & c & -> & Hc).
      exact (child_rold xo x s c Ox Rx (proj1 L _ _ Hc)).
    - destruct (handlers_spawn xo x 0 _ d H) as (s & c & -> & Hc).
      apply child_rold; [exact Ox | exact Rx|].
      destruct xo as [e|]; [|destruct Hc].
      apply in_map_iff in Hc as (h & <- & Hh); exact (proj2 L _ h e Hh).
  Qed.

  Lemma omap_In' {A B : Type} (g : A -> option B) l b :
    In b (Scoped.omap g l) -> exists a, In a l /\ g a = Some b.
  Proof.
    induction l as [|a l IH]; cbn; [intros []|].
    destruct (g a) as [b'|] eqn:Eg.
    - intros [<-|H]; [exists a; auto | destruct (IH H) as (a' & ? & ?); exists a'; auto].
    - intros H; destruct (IH H) as (a' & ? & ?); exists a'; auto.
  Qed.

  (** A selected scope is some fiber's scope. *)
  Lemma select_scope xo (γ : State) y s :
    Scoped.select N_eq_dec Σ (tableE xo) γ y = Some s ->
    exists m f, fibers γ m = Some f /\ scope (fcomp f) = s.
  Proof.
    unfold Scoped.select; cbv zeta; intros H.
    match type of H with context [match filter ?p ?l with _ => _ end] =>
      destruct (filter p l) as [|[s0 p0] [|q r]] eqn:Ef; try discriminate; injection H; intros; subst;
      assert (Hin : In (s, p0) (filter p l)) by (rewrite Ef; left; reflexivity) end.
    apply filter_In in Hin as [Hin _].
    apply omap_In' in Hin as (m & _ & Hm).
    unfold Scoped.candidate in Hm.
    destruct (fibers γ m) as [f|] eqn:Hf; [|discriminate].
    destruct (Scoped.nmem _ _ _); [|discriminate].
    destruct (visible _ _ _); [|discriminate].
    injection Hm; intros; subst; exists m, f; auto.
  Qed.

  Lemma rs_resolved (γ : State) : RS γ -> Resolved γ.
  Proof. intros H n f Hn; exact (proj1 (proj1 (H n f Hn))). Qed.

  (** A root's chosen selection is resolved and names every exported
      dependency. *)
  Lemma choose_ok xo (γ : State) c :
    RS γ -> Scoped.all_selected N_eq_dec Σ (tableE xo) γ c = true ->
    rsel (Scoped.choose N_eq_dec Σ (tableE xo) γ c) /\
    incl (gl c) (map fst (Scoped.choose N_eq_dec Σ (tableE xo) γ c)).
  Proof.
    intros H A; unfold Scoped.choose; split.
    - unfold rsel; apply forallb_forall; intros p Hp.
      apply in_map_iff in Hp as (y & <- & Hy).
      unfold Scoped.all_selected in A; rewrite forallb_forall in A.
      specialize (A y Hy); unfold Scoped.selected in A.
      destruct (Scoped.select N_eq_dec Σ (tableE xo) γ y) as [s|] eqn:Es; [|discriminate].
      destruct (select_scope xo γ y s Es) as (m & f & Hf & <-).
      destruct (H m f Hf) as ((_ & Ns) & _).
      cbn; destruct (scope (fcomp f)); [contradiction Ns; reflexivity | reflexivity].
    - rewrite map_map, map_id; apply incl_refl.
  Qed.

  Lemma rs_refiber (γ : State) n f x' :
    RS γ -> fibers γ n = Some f -> rold x' -> rready x' ->
    RS (set_fiber Σ γ n (mkFiber Σ x' (fparent f) (disposed f) (life f))).
  Proof.
    intros H Hn O R; apply gset_fiber; [exact H|].
    destruct (H n f Hn) as (_ & _ & Hl); split; [exact O | split; [left; exact R | exact Hl]].
  Qed.

  Lemma rs_ready (γ : State) n f :
    RS γ -> fibers γ n = Some f -> (forall z, life f <> Inactive Σ z) -> rready (fcomp f).
  Proof. intros H Hn Hz; exact (gready Σ rold rready f (H n f Hn) Hz). Qed.

  Local Ltac destruct_if S := match type of S with context [if ?b then _ else _] => destruct b eqn:? end.

  (** Every keys step, under either table, keeps the slice. *)
  Lemma rs_kstep (L : Linked) xo (γ γ' : State) ℓ : RS γ -> kstepE xo γ ℓ = Some γ' -> RS γ'.
  Proof.
    intros H S.
    pose proof (fun γ0 γ1 l => gstep_preserved (key_eq_dec N_eq_dec) Σ (Scoped.prog' N_eq_dec Σ (tableE xo))
                                 rold rready (rclosed L xo) γ0 γ1 l) as Pres.
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [Scoped.kstep] in S;
      try (refine (Pres γ γ' _ H _ S); exact I).
    - destruct_if S; [discriminate|].
      refine (Pres γ γ' _ H _ S); cbn; split; [reflexivity | discriminate].
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [[z|]| | |] eqn:Hl; try discriminate.
      destruct (fparent f) as [q|] eqn:Hp.
      + destruct_if S; [|discriminate].
        refine (Pres γ γ' _ H _ S); cbn; intros f0 Ef; rewrite Hn in Ef; injection Ef as <-.
        destruct (H n f Hn) as (_ & [R|(Np & _)] & _); [exact R | congruence].
      + destruct (Scoped.all_selected N_eq_dec Σ (tableE xo) γ (base (fcomp f))) eqn:A; [|discriminate].
        destruct (choose_ok xo γ _ H A) as [Cs Ci].
        unfold Scoped.recomp in S; refine (Pres _ γ' _ _ _ S).
        * apply rs_refiber; [exact H | exact Hn | split; [exact Cs | exact (proj2 (proj1 (H n f Hn)))] | exact Ci].
        * cbn; unfold fupd; rewrite Nat.eqb_refl; intros f0 Ef; injection Ef as <-; exact Ci.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct_if S; [refine (Pres γ γ' _ H _ S); exact I | discriminate].
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct_if S; [refine (Pres γ γ' _ H _ S); exact I|].
      destruct (life f) eqn:Hl; try discriminate; injection S as <-.
      apply gset_life; [exact H | exact (proj1 (H n f Hn)) | | exact I].
      apply (rs_ready γ n f H Hn); intros z Ez; congruence.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct_if S; [refine (Pres γ γ' _ H _ S); exact I|].
      destruct (life f) eqn:Hl; try discriminate; injection S as <-.
      apply gset_life; [exact H | exact (proj1 (H n f Hn)) | | exact I].
      apply (rs_ready γ n f H Hn); intros z Ez; congruence.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) eqn:Hl; try discriminate.
      unfold Scoped.retick in S; refine (Pres _ γ' _ _ _ S); [|exact I].
      apply rs_refiber; [exact H | exact Hn | exact (proj1 (H n f Hn)) |].
      apply (rs_ready γ n f H Hn); intros z Ez; congruence.
  Qed.

  Lemma rs_kistep (L : Linked) (γ γ' : State) ℓ : RS γ -> kistep γ ℓ = Some γ' -> RS γ'.
  Proof.
    intros H S.
    destruct (kistep_cases γ γ' ℓ S) as [(x & l & S')|(n & f & Hn & _ & S')].
    - exact (rs_kstep L x γ γ' l H S').
    - rewrite (own_resolved γ n f (rs_resolved γ H) Hn) in S'.
      exact (rs_kstep L None γ γ' _ H S').
  Qed.

  (** Under the link condition, [Resolved] holds along every execution, so
      [kistep_conservative] applies at every step. *)
  Theorem resolved_reachable (γ : State) : Linked -> KIReachable γ -> Resolved γ.
  Proof.
    intros L [ls H]; apply rs_resolved.
    assert (G : forall γ0, RS γ0 -> kirun γ0 ls = Some γ -> RS γ).
    { clear H; induction ls as [|ℓ ls IH]; cbn; intros γ0 R0 H0.
      - injection H0 as <-; exact R0.
      - destruct (kistep γ0 ℓ) as [γ1|] eqn:S; [|discriminate].
        exact (IH γ1 (rs_kistep L γ0 γ1 ℓ R0 S) H0). }
    exact (G _ (gstate_init Σ rold rready) H).
  Qed.

  (** A keys label as a label of the composition: a reaction at payload
      [e0], every other label as it is. *)
  Definition kembed (e0 : E) (ℓ : @Label C) : KILabel :=
    match ℓ with
    | OReact n i => KReact n i e0
    | _ => KCore ℓ
    end.

  (** Under the link condition, with handlers that do not look at the
      payload, the composition runs every word of the keys calculus over
      [t] as [t] runs it: the same result, refusal included. *)
  Theorem kirun_conservative (e0 : E) (γ : State) ls :
    Linked -> RS γ -> kirun γ (map (kembed e0) ls) = Scoped.krun N_eq_dec Σ t γ ls.
  Proof.
    intros L; revert γ; induction ls as [|ℓ ls IH]; intros γ H; [reflexivity|]; cbn [map kirun Scoped.krun].
    assert (Eq : kistep γ (kembed e0 ℓ) = Scoped.kstep N_eq_dec Σ t γ ℓ).
    { destruct (kistep_conservative e0 γ ℓ (rs_resolved γ H)) as [A B].
      destruct ℓ; cbn [kembed]; try (apply A; intros ? ? ?; discriminate).
      apply B; reflexivity. }
    rewrite <- Eq. destruct (kistep γ (kembed e0 ℓ)) as [γ'|] eqn:S; [|reflexivity].
    exact (IH γ' (rs_kistep L γ γ' _ H S)).
  Qed.

  Corollary kirun_conservative_init (e0 : E) ls :
    Linked -> kirun (@init Key Σ XC) (map (kembed e0) ls) = Scoped.krun N_eq_dec Σ t (@init Key Σ XC) ls.
  Proof. intros L; exact (kirun_conservative e0 _ ls L (gstate_init Σ rold rready)). Qed.
End KeysIntersect.
