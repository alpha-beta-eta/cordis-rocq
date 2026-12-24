(** * An emit runs to the end: handlers asked only where registered

    [Events.emit_runs_reachable] asks every handler of every component to
    provide nothing ([forall c c', In c (reacts (prog c')) -> provs (prog
    c) = []]). An emit only runs handlers that some fiber registered, and
    a registration is made by an operation of that fiber's body
    ([Events.OpSrc]). So it is enough that the handlers named by a
    registration in its own component's body provide nothing
    ([RegQuiet]); a handler that no body registers may provide keys.

    - [emit_reg]: every reaction an emit triggers at a reachable state
      names a handler index registered by an operation of the reactor's
      own body.
    - [emit_runs_reg]: from [init], under [HandlersNamed] and
      [RegQuiet], every emit runs to the end.
    - [regquiet_of]: the old premise gives [RegQuiet], so
      [emit_runs_reachable] is a corollary. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Recovery EventBus Events.
Import ListNotations.

Section EventsReg.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Local Notation Bus := (RegBus nat Nat.eq_dec).
  Context {C : Type} (prog : C -> @Component K Bus C).

  Local Notation State := (@State K Bus C).
  Local Notation run := (run_labels K_eq_dec Bus prog).

  (** Handlers named by a registration in a body provide nothing. *)
  Definition RegQuiet : Prop :=
    forall c a i c', Recovery.OpIn Bus a (body Bus (prog c)) -> IsReg a i ->
      nth_error (reacts Bus (prog c)) i = Some c' -> provs Bus (prog c') = [].

  Lemma regquiet_of :
    (forall c c', In c (reacts Bus (prog c')) -> provs Bus (prog c) = []) -> RegQuiet.
  Proof. intros Hh c a i c' _ _ Hc; exact (Hh c' c (nth_error_In _ _ Hc)). Qed.

  (** The handler index of a reaction an emit triggers was registered by
      an operation of the reactor's body. *)
  Lemma emit_reg (γ : State) k :
    EInv K_eq_dec prog γ -> OpSrc prog γ ->
    forall n f i, In (OReact n i) (emit_labels K_eq_dec γ k) -> fibers Bus γ n = Some f ->
      exists a, Recovery.OpIn Bus a (body Bus (prog (comp Bus f))) /\ IsReg a i.
  Proof.
    intros I O n f i Hin Hf.
    destruct (binds Bus γ k) as [b|] eqn:Hb; [|unfold emit_labels in Hin; rewrite Hb in Hin; destruct Hin].
    destruct (emit_exact K_eq_dec prog γ k b I Hb) as (L & E & _ & HL).
    rewrite E in Hin; apply in_map_iff in Hin as (((t, n'), i') & Eq & HinL); cbn in Eq.
    injection Eq as -> ->.
    destruct (proj1 (HL t n i) HinL) as ((g & a & Hops & Hlog & Hr) & _).
    unfold opsAt in Hops; rewrite Hf in Hops; apply ops_of_in in Hops.
    destruct (O n f _ _ _ _ Hf Hops) as (a' & Hlog' & Hsrc).
    rewrite Hlog in Hlog'; injection Hlog' as <-.
    exists a; auto.
  Qed.

  (** From the components alone: at a reachable state, when every
      registration names a handler of its component and the handlers so
      named provide nothing, every emit runs to the end. *)
  Theorem emit_runs_reg
      (HE : forall c k s P, Sub Bus (@PProvide K Bus C k s P) (body Bus (prog c)) -> s = [])
      ls (γ : State) k :
    run (@init K Bus C) ls = Some γ ->
    RegQuiet -> HandlersNamed prog ->
    exists γ', EmitStep K_eq_dec prog γ k γ'.
  Proof.
    intros H Hq HN.
    pose proof (einv_run K_eq_dec prog HE _ γ ls (einv_init K_eq_dec prog) H) as I.
    pose proof (osrc_run K_eq_dec prog _ γ ls (wf_init K_eq_dec Bus prog) (prov_init Bus prog) (osrc_init prog) H) as O.
    apply (emit_runs K_eq_dec prog γ k (proj1 I)).
    intros n f i Hin Hf.
    destruct (emit_reg γ k I O n f i Hin Hf) as (a & Ha & Hr).
    pose proof (HN _ a i Ha Hr) as Hn.
    destruct (nth_error (reacts Bus (prog (comp Bus f))) i) as [c|] eqn:Hc; [|contradiction].
    exists c; split; [reflexivity | exact (Hq _ a i c Ha Hr Hc)].
  Qed.

  (** The old statement, from the new one. *)
  Corollary emit_runs_reachable_of
      (HE : forall c k s P, Sub Bus (@PProvide K Bus C k s P) (body Bus (prog c)) -> s = [])
      ls (γ : State) k :
    run (@init K Bus C) ls = Some γ ->
    (forall c c', In c (reacts Bus (prog c')) -> provs Bus (prog c) = []) ->
    HandlersNamed prog ->
    exists γ', EmitStep K_eq_dec prog γ k γ'.
  Proof. intros H Hh HN; exact (emit_runs_reg HE ls γ k H (regquiet_of Hh) HN). Qed.
End EventsReg.
