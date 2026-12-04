(** * The three extensions at once: termination and progress

    [KeysTriple] composes optional dependencies, handler families and keys.
    A lifecycle step of the composition is a step of [KeysOptional] over
    the components with no handler ([oprogE None]) at every state where
    every inherited entry is resolved ([ktstep_core_kostep]): there [own]
    is the identity. So the results of [KeysOptionalLive] apply, with the
    spawn relation [TSpawns] (a component spawns what its body spawns under
    any presence, and every instance of its handler families); a reaction
    at payload [e] is a keys reaction on a table whose handler lists extend
    the instances at [e] by the present children, as in
    [KeysIntersectLive].

    The invariant [TTInv]: the invariant [KeysOptionalLive.OKInv] for
    [oprogE None] and [TSpawns], and the guarded slice of [KeysIntersect]
    (every inherited entry resolved). It holds along every execution under
    the link condition [TLinked] and [OptNotReq] ([ttinv_reachable]).

    Results, under [TLinked], [OptNotReq] and the rank obligation
    ([OAbove] for [oprogE None] and [TSpawns]):
    - [kttermination], [kttermination_reachable], [ktno_infinite_run]:
      lifecycle steps of the composition alone terminate;
    - [ktquiet_settled], [ktquiet_settled_reachable]: a state where no
      lifecycle step of the composition applies is settled in the sense of
      [KeysOptionalLive.kosettled]; [TLinked] gives the static obligation
      [OSub].

    Confluence is not covered: the intersection extension does not cover
    it, and neither does [KeysOptionalLive]. Nothing in the core imports
    this file. *)

From Stdlib Require Import List PeanoNat Bool.
From Cordis Require Import Prelude Service Calculus Preservation Progress Termination CatalogExtension.
From CordisKeys Require Import Scoped ScopedTerm KeysOptional KeysIntersect KeysTriple KeysOptionalLive.
Import ListNotations.

Section KeysTripleLive.
  Context {N : Type} (N_eq_dec : forall x y : N, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}) {E : Type}.
  Context (tprog : C -> @TComponent N Σ C E).

  Local Notation CC := (@C' N C).
  Local Notation XC := (@XC N CC).
  Local Notation Key := (@Key N).
  Local Notation State := (@State Key Σ XC).
  Local Notation Fiber := (@Fiber Key Σ XC).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation oN := (oprogE Σ tprog None).
  Local Notation ktstep := (KeysTriple.ktstep N_eq_dec Σ tprog).
  Local Notation RS := (gstate Σ (@rold N CC) (rready Σ (iprogT N_eq_dec Σ tprog))).
  Local Notation tableK := (tableK N_eq_dec Σ oN).
  Local Notation kidsB := (kidsB N_eq_dec Σ C_eq_dec).

  (** ** Spawning, handler instances included *)
  Definition TSpawns (c d : C) : Prop :=
    (exists T, SpawnIn Σ d (tbody Σ (tprog c) T)) \/ exists h e, In h (treacts Σ (tprog c)) /\ d = h e.

  Lemma tsp_body c T d : SpawnIn Σ d (obody Σ (oN c) T) -> TSpawns c d.
  Proof. intros H; left; exists T; exact H. Qed.

  Lemma tsp_reacts c d : In d (oreacts Σ (oN c)) -> TSpawns c d.
  Proof. cbn; intros []. Qed.

  (** ** Lifecycle steps are steps of [KeysOptional] *)
  Lemma ktstep_core_kostep (γ : State) ℓ :
    Resolved Σ γ -> ktstep γ (TCore ℓ) = kostep N_eq_dec Σ oN γ ℓ.
  Proof.
    intros Rs; destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; try reflexivity.
    cbn [KeysTriple.ktstep KeysOptional.kostep].
    destruct (fibers γ n) as [f|] eqn:Hn; [|reflexivity].
    destruct (life f) as [[z|]| | |]; try reflexivity.
    destruct (fibers_orecomp N_eq_dec Σ tprog γ n f) as (f1 & H1 & _); rewrite H1.
    rewrite (own_resolved N_eq_dec Σ (iprogT N_eq_dec Σ tprog) _ n f1
               (resolved_orecomp N_eq_dec Σ tprog γ n f Rs Hn) H1); reflexivity.
  Qed.

  (** ** The invariant *)
  Variable Kb : nat.
  Hypothesis tHK : forall c T, Termination.Bounded Σ Kb (tbody Σ (tprog c) T).

  Definition TTInv (γ : State) : Prop := OKInv N_eq_dec Σ C_eq_dec oN TSpawns Kb γ /\ RS γ.

  Lemma ttinv_init : TTInv (@init Key Σ XC).
  Proof. split; [exact (okinv_init N_eq_dec Σ C_eq_dec oN TSpawns Kb) | exact (gstate_init Σ _ _)]. Qed.

  Theorem ttinv_step (L : TLinked Σ tprog) (Onr : KeysTriple.OptNotReq Σ tprog) (γ γ' : State) ℓ :
    TTInv γ -> ktstep γ ℓ = Some γ' -> TTInv γ'.
  Proof.
    intros [I R] H; split; [|exact (rs_ktstep N_eq_dec Σ tprog L Onr γ γ' ℓ R H)].
    destruct ℓ as [ℓ|n i e].
    - rewrite (ktstep_core_kostep γ ℓ (rs_resolved Σ _ γ R)) in H.
      exact (okinv_step N_eq_dec Σ C_eq_dec oN TSpawns tsp_body tsp_reacts Kb tHK Onr γ γ' ℓ I H).
    - cbn [KeysTriple.ktstep] in H.
      set (oE := oprogE Σ tprog (Some e)).
      assert (H1 : Scoped.kstep N_eq_dec Σ (tableK (rsX Σ oE)) γ (OReact n i) = Some γ') by exact H.
      set (rs := fun x => rsX Σ oE x ++ kidsB γ x).
      pose proof (react_K N_eq_dec Σ oN (rsX Σ oE) rs γ γ' n i (fun c => ex_intro _ (kidsB γ c) eq_refl) H1) as H2.
      destruct I as [T XP].
      assert (T0 : KTInv N_eq_dec Σ (tableK rs) Kb γ).
      { apply (ktinv_K N_eq_dec Σ oN Kb (rsP N_eq_dec Σ C_eq_dec oN γ) rs γ T).
        apply (kspawnprov_K N_eq_dec Σ C_eq_dec oN γ rs); [exact (wf_K N_eq_dec Σ oN _ rs γ (ki_wf _ _ _ _ (proj1 T))) |].
        intros c a Ha; apply in_or_app; right; exact Ha. }
      assert (Ok : RsOK TSpawns rs).
      { intros x y Hy; apply in_app_or in Hy as [Hy|Hy].
        - unfold rsX in Hy; cbn in Hy; rewrite map_map in Hy.
          apply in_map_iff in Hy as (h & <- & Hh); right; exists h, e; split; [exact Hh | reflexivity].
        - exact (kidsB_spawns N_eq_dec Σ C_eq_dec TSpawns γ x y XP Hy). }
      apply (okinv_after N_eq_dec Σ C_eq_dec oN TSpawns tsp_body Kb rs γ' Ok).
      exact (ktinv_step N_eq_dec Σ (cdec N_eq_dec C_eq_dec) (tableK rs) Kb (HK_K N_eq_dec Σ oN Kb tHK rs)
               γ γ' (OReact n i) T0 H2).
  Qed.

  Theorem ttinv_reachable (L : TLinked Σ tprog) (Onr : KeysTriple.OptNotReq Σ tprog) (γ : State) :
    KTReachable N_eq_dec Σ tprog γ -> TTInv γ.
  Proof.
    intros [ls H].
    assert (G : forall γ0, TTInv γ0 -> ktrun N_eq_dec Σ tprog γ0 ls = Some γ -> TTInv γ).
    { clear H; induction ls as [|ℓ ls IH]; cbn; intros γ0 I0 H0.
      - injection H0 as <-; exact I0.
      - destruct (ktstep γ0 ℓ) as [γ1|] eqn:Hs; [|discriminate].
        exact (IH γ1 (ttinv_step L Onr γ0 γ1 ℓ I0 Hs) H0). }
    exact (G _ ttinv_init H).
  Qed.

  (** ** Termination *)
  Variable orank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c d, OAbove Σ oN TSpawns c d -> orank c < orank d.
  Hypothesis Hbnd : forall c, orank c <= Rb.
  Hypothesis L : TLinked Σ tprog.
  Hypothesis Onr : KeysTriple.OptNotReq Σ tprog.

  Definition KTLStepRel (γ' γ : State) : Prop :=
    TTInv γ /\ exists n ℓ, In ℓ (@lifecycle_labels C n) /\ ktstep γ (TCore ℓ) = Some γ'.

  Theorem kttermination (γ : State) : TTInv γ -> Acc KTLStepRel γ.
  Proof.
    intros I.
    pose proof (kotermination N_eq_dec Σ C_eq_dec oN TSpawns tsp_body tsp_reacts Kb tHK orank Rb Hrank Hbnd Onr
                  γ (proj1 I)) as A.
    assert (G : forall γ1, Acc (KOLStepRel N_eq_dec Σ C_eq_dec oN TSpawns Kb) γ1 -> TTInv γ1 -> Acc KTLStepRel γ1).
    { intros γ1 A1; induction A1 as [γ1 _ IH]; intros I1.
      constructor; intros γ2 [_ (n & ℓ & Hin & H)].
      apply IH; [| exact (ttinv_step L Onr γ1 γ2 _ I1 H)].
      split; [exact (proj1 I1)|]; exists n, ℓ; split; [exact Hin|].
      rewrite <- (ktstep_core_kostep γ1 ℓ (rs_resolved Σ _ γ1 (proj2 I1))); exact H. }
    exact (G γ A I).
  Qed.

  Corollary kttermination_reachable (γ : State) : KTReachable N_eq_dec Σ tprog γ -> Acc KTLStepRel γ.
  Proof. intros R; exact (kttermination γ (ttinv_reachable L Onr γ R)). Qed.

  Corollary ktno_infinite_run (γ : State) :
    TTInv γ ->
    ~ exists g : nat -> State, g 0 = γ /\
        forall i, exists n ℓ, In ℓ (@lifecycle_labels C n) /\ ktstep (g i) (TCore ℓ) = Some (g (S i)).
  Proof.
    intros I (g & G0 & Gs).
    assert (Inv : forall i, TTInv (g i)).
    { induction i as [|i IH]; [rewrite G0; exact I|].
      destruct (Gs i) as (n & ℓ & _ & H); exact (ttinv_step L Onr _ _ _ IH H). }
    assert (A : forall x, Acc KTLStepRel x -> forall i, g i = x -> False).
    { intros x Hx; induction Hx as [x _ IHx]; intros i Ei.
      refine (IHx (g (S i)) _ (S i) eq_refl).
      rewrite <- Ei; split; [exact (Inv i) | exact (Gs i)]. }
    exact (A γ (kttermination γ I) 0 G0).
  Qed.

  (** ** No deadlock *)
  Definition ktquiet (γ : State) : Prop :=
    forall n ℓ, In ℓ (@lifecycle_labels C n) -> ktstep γ (TCore ℓ) = None.

  Lemma osub_T : OSub Σ oN TSpawns.
  Proof.
    intros c d [(T & Hs)|(h & e & Hh & ->)] y Hy.
    - exact (proj1 L c T d Hs y Hy).
    - exact (proj2 L c h e Hh y Hy).
  Qed.

  Theorem ktquiet_settled (γ : State) : TTInv γ -> ktquiet γ -> kosettled N_eq_dec Σ oN γ.
  Proof.
    intros I Q.
    assert (Q' : koquiet N_eq_dec Σ oN γ).
    { intros n ℓ Hin; rewrite <- (ktstep_core_kostep γ ℓ (rs_resolved Σ _ γ (proj2 I))); exact (Q n ℓ Hin). }
    exact (koquiet_settled N_eq_dec Σ C_eq_dec oN TSpawns tsp_body tsp_reacts Kb orank Rb Hrank Hbnd Onr osub_T
             γ (proj1 I) Q').
  Qed.

  Corollary ktquiet_settled_reachable (γ : State) :
    KTReachable N_eq_dec Σ tprog γ -> ktquiet γ -> kosettled N_eq_dec Σ oN γ.
  Proof. intros R; exact (ktquiet_settled γ (ttinv_reachable L Onr γ R)). Qed.
End KeysTripleLive.
