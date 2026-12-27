(** * Emitting fibers: orchestration from inside the calculus
    (docs/extensions/EXTENSIONS.md, section 2.5)

    [Ext/Orchestrator.v] models an orchestrator as a source of inputs
    ([Dynamic.Input]) outside the calculus: who issues them is not said, so
    O4 (no self-restart in one's own startup) and O5 (no uncontrolled
    orchestration) stay outside the model. Here the issuer is a fiber.

    - The persistent configuration is a record of inputs: those already
      taken ([h], the history) followed by those written but not yet taken
      ([p], the pending queue). The queue is first in, first out, and the
      head is taken when its rule applies, interleaved with lifecycle steps
      in any way. An input that cannot be taken yet (an insertion whose
      provision still meets a fiber that is unloading; cordis#358, open at
      8dece7f, where Cordis fails such an insertion, packages/core/src/reflect.ts:352-354) waits at
      the head; it is not dropped.
    - The user writes any input to the queue ([er_write]).
    - A fiber that is Active and not retired may react to an event [e] by
      writing the inputs [emit c e (h ++ p)] to the queue ([er_emit]),
      where [c] is its component. [emit] reads the record, which is what a
      plugin market or a group reads when it reads its configuration file.

    What is now by construction:
    - O1: inputs name roots only (as before);
    - O4: emission is a reaction of an Active fiber; a startup program has
      no primitive that emits;
    - O5: the only means of orchestration are the four inputs.
    What remains an obligation, now stated of [emit]: O2 (finitely many
    emissions) and O3 (the survivors of the final record).

    Results:
    - [erun_drun]: an execution with emitting fibers is an orchestrated
      execution ([Dynamic.DRun]) of its history, and the record only grows
      by appending; tiers 0–2 carry over ([emit_wf], [emit_live],
      [emit_recovery]);
    - [emit_agree]: two such executions whose histories leave the same
      survivors, in any order, agree up to renaming.
    [Ext/Reconcile.v] gives an emitter that meets O3 by construction. *)

From Stdlib Require Import List PeanoNat Bool Lia Permutation.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode StateConf SpawnConf Dynamic Compose Summary.
From Cordis Require Import Ext.Orchestrator.
Import ListNotations.

Section Emit.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Input := (@Input C).
  Local Notation S := (St Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation DRun := (DRun K_eq_dec Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).

  (** Events a fiber may react to, and what it writes in reaction. *)
  Variable E : Type.
  Variable emit : C -> E -> list Input -> list Input.

  (** [ERun γ rs h p γ' rs' h' p']: from state [γ], with roots [rs],
      history [h] and pending queue [p], to [γ'], [rs'], [h'], [p']. *)
  Inductive ERun : State -> list nat -> list Input -> list Input ->
                   State -> list nat -> list Input -> list Input -> Prop :=
  | er_nil γ rs h p : ERun γ rs h p γ rs h p
  | er_life γ rs h p ℓ γ1 γ2 rs2 h2 p2 :
      is_lifecycle ℓ -> step γ ℓ = Some γ1 -> ERun γ1 rs h p γ2 rs2 h2 p2 ->
      ERun γ rs h p γ2 rs2 h2 p2
  | er_write γ rs h p x γ2 rs2 h2 p2 :
      ERun γ rs h (p ++ [x]) γ2 rs2 h2 p2 -> ERun γ rs h p γ2 rs2 h2 p2
  | er_emit γ rs h p n f e γ2 rs2 h2 p2 :
      fibers γ n = Some f -> is_active Σ (life f) = true -> disposed f = false ->
      ERun γ rs h (p ++ emit (fcomp f) e (h ++ p)) γ2 rs2 h2 p2 ->
      ERun γ rs h p γ2 rs2 h2 p2
  | er_take γ rs h x p ℓ γ1 γ2 rs2 h2 p2 :
      olabel rs x = Some ℓ -> step γ ℓ = Some γ1 ->
      ERun γ1 (radd Σ rs γ x) (h ++ [x]) p γ2 rs2 h2 p2 ->
      ERun γ rs h (x :: p) γ2 rs2 h2 p2.

  (** ** An emitting execution is an orchestrated one *)
  Theorem erun_drun (γ : State) rs h p γ' rs' h' p' :
    ERun γ rs h p γ' rs' h' p' ->
    exists ins, h' = h ++ ins /\ DRun γ rs ins γ' rs' /\
                exists more, h' ++ p' = h ++ p ++ more.
  Proof.
    induction 1 as [γ rs h p
                   |γ rs h p ℓ γ1 γ2 rs2 h2 p2 Hl Hs _ (ins & Eh & R & more & Em)
                   |γ rs h p x γ2 rs2 h2 p2 _ (ins & Eh & R & more & Em)
                   |γ rs h p n f e γ2 rs2 h2 p2 _ _ _ _ (ins & Eh & R & more & Em)
                   |γ rs h x p ℓ γ1 γ2 rs2 h2 p2 Ho Hs _ (ins & Eh & R & more & Em)].
    - exists []; split; [rewrite app_nil_r; reflexivity|]; split; [constructor|].
      exists []; rewrite app_nil_r; reflexivity.
    - exists ins; split; [exact Eh|]; split; [eapply dr_life; eassumption|]; exists more; exact Em.
    - exists ins; split; [exact Eh|]; split; [exact R|].
      exists (x :: more); rewrite Em, <- !app_assoc; reflexivity.
    - exists ins; split; [exact Eh|]; split; [exact R|].
      exists (emit (fcomp f) e (h ++ p) ++ more); rewrite Em, <- !app_assoc; reflexivity.
    - exists (x :: ins); split; [rewrite Eh, <- app_assoc; reflexivity|].
      split; [eapply dr_orch; eassumption|].
      exists more; rewrite Em, <- !app_assoc; reflexivity.
  Qed.

  Lemma erun_init (γ : State) rs h p :
    ERun (@init K Σ C) [] [] [] γ rs h p -> DRun (@init K Σ C) [] h γ rs.
  Proof. intros R; destruct (erun_drun _ _ _ _ _ _ _ _ R) as (ins & -> & D & _); exact D. Qed.

  (** ** Tiers 0–2 *)
  Theorem emit_wf (γ : State) rs h p :
    ERun (@init K Σ C) [] [] [] γ rs h p -> WF K_eq_dec Σ prog γ.
  Proof. intros R; exact (orch_wf K_eq_dec Σ prog h γ rs (erun_init γ rs h p R)). Qed.

  Theorem emit_live rank Rb (γ : State) rs h p :
    Obligations Σ prog rank Rb -> ERun (@init K Σ C) [] [] [] γ rs h p ->
    NoInfiniteRun K_eq_dec Σ prog γ /\ (quiet K_eq_dec Σ prog γ -> settled Σ prog γ).
  Proof. intros O R; exact (orch_live K_eq_dec Σ prog rank Rb h γ rs O (erun_init γ rs h p R)). Qed.

  Theorem emit_recovery G n (γ : State) rs h p :
    Revertible Σ G -> Covers Σ prog G -> ERun (@init K Σ C) [] [] [] γ rs h p ->
    match fibers γ n with Some f => is_installed Σ (life f) = false | None => True end ->
    (exists ls σ, shadow_run K_eq_dec Σ prog n (@init K Σ C) ls (fun _ => None) = Some (γ, σ)) /\
    forall ls σ,
      shadow_run K_eq_dec Σ prog n (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
      forall k, match binds Σ γ k, σ k with
                | Some b, Some s => bst Σ b ≃ s
                | None, None => True
                | _, _ => False
                end.
  Proof. intros Rv Cv R; exact (orch_recovery K_eq_dec Σ prog G n h γ rs (revertible_u Σ prog G Rv) Cv (erun_init γ rs h p R)). Qed.

  (** ** Tier 3: O3, stated of the histories *)
  Section Agree.
    Variable rank : C -> nat.
    Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
    Hypothesis Hwb : forall a t, WellBehaved (Σ := Σ) a t.
    Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
      run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
    Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : S),
      match run a t s, run a t' s with
      | None, None => True
      | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ s1 s2 /\ o1 = o2
      | _, _ => False
      end.
    Hypothesis HRI : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : S -> S), CoPair Σ prog k a b -> ta <> tb ->
      yields (Σ := Σ) a ta g ->
      forall x, After (CoPair Σ prog k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
    Hypothesis HCom : forall (k : K) (a b : Op Σ) (ta tb : nat), CoPair Σ prog k a b -> ta <> tb ->
      Commute (Σ := Σ) a ta b tb.

    Theorem emit_agree (γ1 γ2 : State) rs1 rs2 h1 h2 p1 p2 :
      ERun (@init K Σ C) [] [] [] γ1 rs1 h1 p1 -> ERun (@init K Σ C) [] [] [] γ2 rs2 h2 p2 ->
      SameOutcome h1 h2 ->
      quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
      exists π : nat -> nat, (forall x y, π x = π y -> x = y) /\ AgreeL Σ (slab rs1 h1) (fun n => π (slab rs2 h2 n)) γ1 γ2.
    Proof.
      intros R1 R2 SO.
      exact (dynamic_agree_perm K_eq_dec Σ prog rank Hrank (fun a t _ => Hwb a t)
               (fun a t s1 s2 s1' s2' g1 g2 o1 o2 _ => HUI a t s1 s2 s1' s2' g1 g2 o1 o2)
               (fun a t t' s _ => HTI a t t' s) HRI HCom
               h1 h2 γ1 γ2 rs1 rs2 (erun_init _ _ _ _ R1) (erun_init _ _ _ _ R2) SO).
    Qed.
  End Agree.
End Emit.
