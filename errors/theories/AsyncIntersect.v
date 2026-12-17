(** * External reads with intersection lifetimes (docs/EDSL.md, section 17)

    Both extensions reduce to the core by building core tables, so they
    compose by composing the constructions, as [OptionalAsync.v] does for
    optional dependencies. A component here has an extended program
    ([Async.EProg]: it may ask the world before it operates, provides or
    spawns) and handler families [P -> C] indexed by the event payload.

    - unfold first: unfold the program against the world of its component
      ([Async.unfold]), which gives an ordinary component with handler
      families ([table_u]); the intersection extension runs it
      ([Intersect.istep], under [progE x] for [x] the payload of a
      reaction or none);
    - lift first: for each [x], the component with its handlers
      instantiated at [x] is an ordinary external-read component
      ([atable x]); the external-read construction gives a core table
      ([Async.prog']).

    [ai_tables]: for every [x] the two give the same core table, so every
    step of the composition is a core step of an external-read table, and
    every theorem of the external-read extension holds for it; the
    intersection extension's theorems hold for [table_u] as it is
    ([ExtSummary] section 3). The obligations are stated on extended
    programs, for every world ([ai_obligations]); [ai_wf], [ai_live],
    [ai_recovery] are the three tiers of [ExtSummary] for the
    composition. Confluence is not covered, as in the core.

    Nothing in the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool.
From Cordis Require Import Prelude Service Calculus Summary.
From Cordis Require Preservation Progress Recovery.
From Cordis Require Ext.Intersect Ext.IntersectLive Ext.ExtSummary.
From CordisErr Require Async.
Import ListNotations.

Section AsyncIntersect.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Context (P Q R : Type).   (* event payloads; requests and answers of the world *)

  Local Notation EProg := (@Async.EProg K Σ C Q R).

  Record AIComponent : Type := mkAI {
    adeps : list K;
    aprovs : list K;
    abody : EProg;
    areacts : list (P -> C)
  }.

  Context (aprog : C -> AIComponent).
  Context (world : C -> Q -> option R).

  (** ** Unfold first: a table with handler families *)
  Definition table_u (c : C) : @Intersect.IComponent K Σ C P :=
    let a := aprog c in
    Intersect.mkI Σ (adeps a) (aprovs a) (Async.unfold Σ Q R (world c) (abody a)) (areacts a).

  (** ** Lift first: for each payload, an external-read table *)
  Definition atable (x : option P) (c : C) : @Async.XComponent K Σ C Q R :=
    let a := aprog c in
    Async.mkX Σ Q R (adeps a) (aprovs a) (abody a)
              (match x with Some e => map (fun h => h e) (areacts a) | None => [] end).

  Theorem ai_tables x : Async.prog' Σ Q R (atable x) world = Intersect.progE Σ table_u x.
  Proof. apply functional_extensionality; intros c; reflexivity. Qed.

  (** Every step of the composition is a core step of an external-read table. *)
  Corollary ai_step γ ℓ :
    Intersect.istep K_eq_dec Σ table_u γ ℓ =
    match ℓ with
    | Intersect.ICore ℓ => step K_eq_dec Σ (Async.prog' Σ Q R (atable None) world) γ ℓ
    | Intersect.IReact n i e => step K_eq_dec Σ (Async.prog' Σ Q R (atable (Some e)) world) γ (OReact n i)
    end.
  Proof. destruct ℓ; cbn [Intersect.istep]; rewrite ai_tables; reflexivity. Qed.

  (** ** Obligations, for every world *)
  Definition AIAbove (c c' : C) : Prop :=
    (exists k, In k (aprovs (aprog c)) /\ In k (adeps (aprog c'))) \/
    Async.ESpawnIn Σ Q R c' (abody (aprog c)) \/
    (exists h e, In h (areacts (aprog c)) /\ c' = h e).

  Lemma ai_above c c' : IntersectLive.IAbove Σ table_u c c' -> AIAbove c c'.
  Proof.
    intros [HP|[HS|HR]]; [left; exact HP| |right; right; exact HR].
    right; left; exact (Async.spawn_unfold Σ Q R _ c' _ HS).
  Qed.

  Theorem ai_obligations Kb rank Rb :
    (forall c, Async.EBounded Σ Q R Kb (abody (aprog c))) ->
    (forall c c', AIAbove c c' -> rank c < rank c') ->
    (forall c, rank c <= Rb) ->
    ExtSummary.IObligations Σ table_u Kb rank Rb.
  Proof.
    intros HK Hrank Hbnd; split; [|split].
    - intros c; exact (Async.ebounded_unfold Σ Q R _ _ _ (HK c)).
    - intros c c' H; exact (Hrank c c' (ai_above c c' H)).
    - exact Hbnd.
  Qed.

  (** ** The tiers of the extended summary, for the composition *)
  Local Notation progN := (Intersect.progE Σ table_u None).

  Theorem ai_wf (γ : @State K Σ C) :
    Intersect.IReachable K_eq_dec Σ table_u γ -> Preservation.WF K_eq_dec Σ progN γ.
  Proof. intros Rc; exact (proj1 (ExtSummary.isum_wf K_eq_dec Σ table_u γ Rc)). Qed.

  Theorem ai_live Kb rank Rb (γ : @State K Σ C) :
    (forall c, Async.EBounded Σ Q R Kb (abody (aprog c))) ->
    (forall c c', AIAbove c c' -> rank c < rank c') ->
    (forall c, rank c <= Rb) ->
    Intersect.IReachable K_eq_dec Σ table_u γ ->
    IntersectLive.INoInfiniteRun K_eq_dec Σ table_u γ /\
    (quiet K_eq_dec Σ progN γ -> Progress.settled Σ progN γ).
  Proof.
    intros HK Hrank Hbnd.
    exact (ExtSummary.isum_live K_eq_dec Σ C_eq_dec table_u Kb rank Rb γ (ai_obligations Kb rank Rb HK Hrank Hbnd)).
  Qed.

  Theorem ai_recovery G n ls (γ : @State K Σ C) σ :
    Revertible Σ G -> Covers Σ progN G ->
    Intersect.ishadow_run K_eq_dec Σ table_u n (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
    match fibers Σ γ n with Some f => is_installed Σ (life Σ f) = false | None => True end ->
    forall k, match binds Σ γ k, σ k with
              | Some b, Some s => bst Σ b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof. exact (ExtSummary.isum_recovery K_eq_dec Σ table_u G n ls γ σ). Qed.
End AsyncIntersect.

Print Assumptions ai_tables.
Print Assumptions ai_live.
Print Assumptions ai_recovery.
