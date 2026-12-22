(** * Event delivery, E4: emitted reactions and Theorems A and B
    (docs/properties/PROPERTIES.md, P3)

    The bus of [Events] ([EventBus.RegBus]) has only registrations; an
    emit is the list of reactions [Events.emit_labels].

    - Theorem B applies: [ReactSurv.react_survival] asks nothing of the
      service, only that [Above] be well-founded ([bus_react_survival]).
      The conditions [StateInv] asks of a service also hold for the bus
      outright ([bus_wb], [bus_ui], [bus_ri]), so with [TotalProv] the
      state invariant holds along every run ([bus_sinv_run]).
    - Theorem A does not. It asks that the token not be seen
      ([ReactConf.react_agree]'s HTI); the bus keeps each hook under its
      token, so two tokens give two states ([bus_not_token_irrelevant]).
      Its commutation condition fails too ([EventBus.regbus_not_commute]):
      the order of hooks is observable.
    - An emitted reaction, once its upstream is settled, survives to any
      quiet end exactly when no later label hits it; the rest of the emit
      never does, since it is reactions only ([emit_survival]).
    - Emitted at a quiet reachable state, every reaction of the emit is
      delivered upstream-settled, so that premise goes
      ([emit_survival_quiet], through [ReactTwo.AU]). *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Recovery
  Termination Progress Confluence StateInv ReactSurv EventBus Events.
From Cordis Require ReactTwo.
Import ListNotations.

Section EventsSurv.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Local Notation Bus := (RegBus nat Nat.eq_dec).
  Context {C : Type} (prog : C -> @Component K Bus C).

  Local Notation State := (@State K Bus C).
  Local Notation S := (St Bus).
  Local Notation step := (step K_eq_dec Bus prog).
  Local Notation run := (run_labels K_eq_dec Bus prog).

  (** ** The bus meets Theorem B's conditions on the service *)
  Lemma bus_wb : forall (a : Op Bus) t, WellBehaved a t.
  Proof. exact (regbus_well_behaved nat Nat.eq_dec). Qed.

  Lemma bus_ui : forall (a : Op Bus) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Bus),
    Service.run a t s1 = Some (s1', g1, o1) -> Service.run a t s2 = Some (s2', g2, o2) -> fun_eq g1 g2.
  Proof. exact (regbus_inv_uniform nat Nat.eq_dec). Qed.

  Lemma bus_ri : forall (k : K) (a b : Op Bus) (ta tb : nat) (g : S -> S),
    CoPair Bus prog k a b -> ta <> tb -> yields a ta g ->
    forall x, After (CoPair Bus prog k a) a ta x ->
      shifted_ok g (Service.run b tb x) (Service.run b tb (g x)).
  Proof. intros k a b ta tb g _ Hne Hg x _; exact (regbus_shifted nat Nat.eq_dec a ta b tb g Hne Hg x). Qed.

  (** ** Theorem A's token irrelevance fails *)
  Theorem bus_not_token_irrelevant :
    ~ (forall (a : Op Bus) (t t' : nat) (s : S),
         match Service.run a t s with
         | Some (s1, _, o1) =>
             match Service.run a t' s with
             | Some (s2, _, o2) => st_eq s1 s2 /\ o1 = o2
             | None => False
             end
         | None => match Service.run a t' s with Some _ => False | None => True end
         end).
  Proof. intros H; specialize (H (ROn nat 0) 0 1 []); cbn in H; destruct H as [H _]; discriminate. Qed.

  Section SInvRun.
    Hypothesis Total : forall c k, In k (provs Bus (prog c)) -> AllDoneProv Bus k (body Bus (prog c)).

    Local Notation SInv := (SInv K_eq_dec Bus prog).

    Lemma bus_sinv_run (γ γ' : State) ls : SInv γ -> run γ ls = Some γ' -> SInv γ'.
    Proof.
      revert γ; induction ls as [|ℓ ls IH]; cbn; intros γ I H; [congruence|].
      destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      exact (IH γ1 (sinv_step K_eq_dec Bus prog Total (wb_all _ bus_wb) (ui_all _ bus_ui) bus_ri γ γ1 ℓ I Hs) H).
    Qed.
  End SInvRun.

  (** ** Theorem B and the emit: only well-foundedness of [Above] *)
  Section Surv.
    Hypothesis HwfA : well_founded (fun c' c : C => Above Bus prog c c').

    Local Notation TInvW := (TInvW K_eq_dec Bus prog).

    Lemma bus_tinvw_run (γ γ' : State) ls : TInvW γ -> run γ ls = Some γ' -> TInvW γ'.
    Proof.
      revert γ; induction ls as [|ℓ ls IH]; cbn; intros γ I H; [congruence|].
      destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      exact (IH γ1 (tinvw_step K_eq_dec Bus prog γ γ1 ℓ I Hs) H).
    Qed.

    (** Theorem B for the bus: nothing is asked of the service. *)
    Theorem bus_react_survival (γ0 γ1 : State) n i :
      TInvW γ0 -> step γ0 (OReact n i) = Some γ1 ->
      (forall x, ReactSurv.Cone Bus prog γ1 n x ->
         exists f acc w, fibers Bus γ1 x = Some f /\ life Bus f = Calculus.Active Bus acc w /\ target Bus prog γ1 x = Some w) ->
      forall (γ : State) ls, run γ1 ls = Some γ -> quiet K_eq_dec Bus prog γ ->
        (exists fm, fibers Bus γ (next Bus γ0) = Some fm) <->
        (forall ℓ, In ℓ ls -> ~ ReactSurv.Hit Bus prog γ0 γ1 n ℓ).
    Proof. exact (react_survival K_eq_dec Bus prog HwfA γ0 γ1 n i). Qed.

    (** An emit is reactions only. *)
    Lemma emit_labels_react (γ : State) k ℓ : In ℓ (emit_labels K_eq_dec γ k) -> exists n i, ℓ = OReact n i.
    Proof.
      unfold emit_labels; destruct (binds Bus γ k) as [b|]; [|intros []].
      intros Hin; apply in_flat_map in Hin as (h & _ & Hin); unfold deliver in Hin.
      destruct (holder K_eq_dec γ k (fst h)) as [m|]; [|destruct Hin].
      destruct (fibers Bus γ m) as [f|]; [|destruct Hin].
      destruct (is_active Bus (life Bus f) && negb (disposed Bus f)); [|destruct Hin].
      destruct Hin as [<-|[]]; eauto.
    Qed.

    (** E4. Emitting at [k] from a reachable state runs the reactions
        [pre], then [OReact n i], then [post]. If the reacting fiber's
        upstream is settled when it reacts, its child survives to a quiet
        end exactly when nothing after the emit hits it: the rest of the
        emit never does. *)
    Theorem emit_survival ls0 (γ0 γa γb γ : State) k pre n i post ls :
      run (@init K Bus C) ls0 = Some γ0 ->
      emit_labels K_eq_dec γ0 k = pre ++ OReact n i :: post ->
      run γ0 pre = Some γa -> step γa (OReact n i) = Some γb ->
      (forall x, ReactSurv.Cone Bus prog γb n x ->
         exists f acc w, fibers Bus γb x = Some f /\ life Bus f = Calculus.Active Bus acc w /\ target Bus prog γb x = Some w) ->
      run γb (post ++ ls) = Some γ -> quiet K_eq_dec Bus prog γ ->
        (exists fm, fibers Bus γ (next Bus γa) = Some fm) <->
        (forall ℓ, In ℓ ls -> ~ ReactSurv.Hit Bus prog γa γb n ℓ).
    Proof.
      intros H0 E Ha Hb Up Hr Hq.
      assert (Sa : TInvW γa) by exact (bus_tinvw_run γ0 γa pre (tinvw_reachable K_eq_dec Bus prog ls0 γ0 H0) Ha).
      rewrite (bus_react_survival γa γb n i Sa Hb Up γ _ Hr Hq).
      assert (Npost : forall ℓ, In ℓ post -> ~ ReactSurv.Hit Bus prog γa γb n ℓ).
      { intros ℓ Hin Hh.
        assert (Hin' : In ℓ (emit_labels K_eq_dec γ0 k)) by (rewrite E; apply in_or_app; right; right; exact Hin).
        destruct (emit_labels_react γ0 k ℓ Hin') as (m & j & ->).
        destruct Hh as [(x & _ & [Ed|Ed])|Ed]; discriminate. }
      split.
      - intros H ℓ Hin; apply H, in_or_app; right; exact Hin.
      - intros H ℓ Hin; apply in_app_or in Hin as [Hin|Hin]; [exact (Npost ℓ Hin)|exact (H ℓ Hin)].
    Qed.
    (** Reactions only, from a state where every installed fiber is Active
        under its target, keep it so. *)
    Lemma au_reacts (γ γ' : State) ls :
      TInvW γ -> ReactTwo.AU Bus prog γ -> (forall ℓ, In ℓ ls -> exists m j, ℓ = OReact m j) ->
      run γ ls = Some γ' -> ReactTwo.AU Bus prog γ'.
    Proof.
      revert γ; induction ls as [|ℓ ls IH]; cbn; intros γ I A Hr H; [injection H as <-; exact A|].
      destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      destruct (Hr ℓ (or_introl eq_refl)) as (m & j & ->).
      apply (IH γ1); [exact (tinvw_step K_eq_dec Bus prog γ γ1 _ I Hs)
                     | exact (ReactTwo.au_react K_eq_dec Bus prog γ γ1 m j (tw_wf K_eq_dec Bus prog γ I) A Hs)
                     | intros ℓ' Hin; exact (Hr ℓ' (or_intror Hin)) | exact H].
    Qed.

    (** E4 without [Up]: emitting at a quiet reachable state, every reaction
        of the emit is delivered upstream-settled, those before it in the
        emit notwithstanding. Its child survives to a quiet end exactly
        when nothing after the emit hits it. *)
    Theorem emit_survival_quiet ls0 (γ0 γa γb γ : State) k pre n i post ls :
      run (@init K Bus C) ls0 = Some γ0 -> quiet K_eq_dec Bus prog γ0 ->
      emit_labels K_eq_dec γ0 k = pre ++ OReact n i :: post ->
      run γ0 pre = Some γa -> step γa (OReact n i) = Some γb ->
      run γb (post ++ ls) = Some γ -> quiet K_eq_dec Bus prog γ ->
        (exists fm, fibers Bus γ (next Bus γa) = Some fm) <->
        (forall ℓ, In ℓ ls -> ~ ReactSurv.Hit Bus prog γa γb n ℓ).
    Proof.
      intros H0 Q0 E Ha Hb Hr Hq.
      assert (S0 : TInvW γ0) by exact (tinvw_reachable K_eq_dec Bus prog ls0 γ0 H0).
      assert (Sa : TInvW γa) by exact (bus_tinvw_run γ0 γa pre S0 Ha).
      assert (Aa : ReactTwo.AU Bus prog γa).
      { apply (au_reacts γ0 γa pre S0 (ReactTwo.au_quiet K_eq_dec Bus prog HwfA γ0 S0 Q0)); [|exact Ha].
        intros ℓ Hin; apply (emit_labels_react γ0 k); rewrite E; apply in_or_app; left; exact Hin. }
      exact (emit_survival ls0 γ0 γa γb γ k pre n i post ls H0 E Ha Hb
               (ReactTwo.up_au K_eq_dec Bus prog γa γb n i (tw_wf K_eq_dec Bus prog γa Sa) Aa Hb) Hr Hq).
    Qed.
  End Surv.
End EventsSurv.
