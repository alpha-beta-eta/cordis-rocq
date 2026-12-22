(** * Each life reads a single version (P2-tvc of docs/properties/PROPERTIES.md)

    The counterpart of transactional version consistency (TVC): an
    episode is a transaction, its view the version it reads, and its
    accumulator the trace. In every reachable state, every operation in a
    fiber's accumulator on a key the fiber depends on reads the pid its
    view records for that key ([tvc_reachable]). This holds for Loading
    and Active lives and also for Unloading ones, the aborted
    transactions: an Unloading fiber keeps the view and the accumulator it
    had, and only pops items.

    - [tvc_step]: the invariant [TVC] is kept by every step, with no
      hypothesis. An operation pushed on a key in [deps] resolved the key
      through the view ([load_step]); every other change keeps the view
      and keeps or shrinks the accumulator, or starts afresh.
    - [single_version]: two operations of one life on a key the fiber
      depends on read the same pid.
    - [tvc_bound]: that pid is still the key's binding, owned by another
      fiber, aborted lives included ([WF.wf_view]).

    Nothing is assumed of the service; [Episode.EPInv] says more (each
    Loading or Active accumulator follows an ideal run) under the episode
    hypotheses, and says nothing of Unloading. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation.
Import ListNotations.

Section TVC.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Life := (@Life K Σ C).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation lookup_view := (lookup_view K_eq_dec).

  Definition TV (c : C) (l : Life) : Prop :=
    forall k p t g, In (UOp Σ k p t g) (acc_of Σ l) -> In k (deps Σ (prog c)) ->
      lookup_view k (view_of Σ l) = Some p.

  Definition TVF (F : nat -> option Fiber) : Prop :=
    forall n f, F n = Some f -> TV (comp Σ f) (life Σ f).

  Definition TVC (γ : State) : Prop := TVF (fibers Σ γ).

  Lemma kmem_true' k ks : In k ks -> kmem K_eq_dec k ks = true.
  Proof.
    intros H; unfold kmem; apply existsb_exists; exists k; split; [exact H|].
    unfold keqb; destruct (K_eq_dec k k); [reflexivity | contradiction].
  Qed.

  Local Ltac crush H :=
    cbn [Calculus.step] in H; unfold load_step, undo_step in H; cbv zeta in H;
    repeat match type of H with context [match ?e with _ => _ end] => destruct e eqn:? end;
    try discriminate; injection H as <-.

  Local Ltac eqbs H :=
    repeat match type of H with context [Nat.eqb ?a ?b] =>
      let E := fresh "E" in destruct (Nat.eqb_spec a b) as [E|E] end.

  Local Ltac tv_side I :=
    match goal with
    | E : fibers Σ _ ?x = Some ?fx |- TV (comp Σ ?fx) _ =>
        let T := fresh "T" in pose proof (I x fx E) as T;
        repeat match goal with Hl : life Σ fx = _ |- _ => rewrite Hl in T end;
        let k0 := fresh "k" in let p0 := fresh "p" in let t0 := fresh "t" in let g0 := fresh "g" in
        let Hin := fresh "Hin" in let Hd := fresh "Hd" in let Eu := fresh "Eu" in
        intros k0 p0 t0 g0 Hin Hd; cbn [acc_of view_of] in Hin |- *;
        first
          [ solve [destruct Hin]
          | exact (T _ _ _ _ Hin Hd)
          | exact (T _ _ _ _ (or_intror Hin) Hd)
          | solve [destruct Hin as [Eu|Hin]; [discriminate Eu | exact (T _ _ _ _ Hin Hd)]]
          | solve [destruct Hin as [Eu|Hin]; [injection Eu as <- <- <- <-|exact (T _ _ _ _ Hin Hd)];
            first [ assumption
                  | match goal with
                    | Hk : kmem _ _ _ = false |- _ => rewrite (kmem_true' _ _ Hd) in Hk; discriminate Hk
                    end ]] ]
    | |- TV _ (Inactive Σ _) => intros ? ? ? ? []
    end.

  Theorem tvc_step (γ γ' : State) ℓ : TVC γ -> step γ ℓ = Some γ' -> TVC γ'.
  Proof.
    intros I H; destruct ℓ; crush H; intros x fx' Hx; cbn in Hx; unfold fupd in Hx; eqbs Hx;
      subst; try congruence; try exact (I _ _ Hx);
      injection Hx as <-; cbn [comp life];
      try match goal with Hr : (if kmem ?a ?b ?c then _ else _) = Some _ |- _ => destruct (kmem a b c) eqn:? end;
      tv_side I.
  Qed.
  Lemma tvc_init : TVC (@init K Σ C).
  Proof. intros n f E; discriminate. Qed.

  (** P2-tvc. *)
  Theorem tvc_reachable (γ : State) ls n f k p t g :
    run_labels K_eq_dec Σ prog (@init K Σ C) ls = Some γ ->
    fibers Σ γ n = Some f -> In (UOp Σ k p t g) (acc_of Σ (life Σ f)) -> In k (deps Σ (prog (comp Σ f))) ->
    lookup_view k (view_of Σ (life Σ f)) = Some p.
  Proof.
    intros Hr; assert (I : TVC γ).
    { revert Hr; generalize (@init K Σ C) tvc_init; induction ls as [|ℓ ls IH]; intros γ0 I0 Hr;
        cbn [run_labels] in Hr; [injection Hr as <-; exact I0|].
      destruct (step γ0 ℓ) as [γ1|] eqn:Hs; [|discriminate]; exact (IH _ (tvc_step _ _ _ I0 Hs) Hr). }
    intros E; exact (I n f E k p t g).
  Qed.

  (** One life, one version per key it depends on. *)
  Corollary single_version (γ : State) ls n f k p p' t t' g g' :
    run_labels K_eq_dec Σ prog (@init K Σ C) ls = Some γ -> fibers Σ γ n = Some f ->
    In (UOp Σ k p t g) (acc_of Σ (life Σ f)) -> In (UOp Σ k p' t' g') (acc_of Σ (life Σ f)) ->
    In k (deps Σ (prog (comp Σ f))) -> p = p'.
  Proof.
    intros Hr E H1 H2 Hd.
    pose proof (tvc_reachable γ ls n f k p t g Hr E H1 Hd) as L1.
    pose proof (tvc_reachable γ ls n f k p' t' g' Hr E H2 Hd) as L2.
    rewrite L1 in L2; injection L2 as ->; reflexivity.
  Qed.

  Lemma lookup_view_in k w p : lookup_view k w = Some p -> In (k, p) w.
  Proof.
    induction w as [|[k' p'] w IH]; cbn; [discriminate|].
    unfold keqb; destruct (K_eq_dec k k') as [->|]; [intros [= ->]; left; reflexivity | intros H; right; auto].
  Qed.

  (** The version read is still the current binding, owned by another
      fiber, also in an aborted (Unloading) life. *)
  Corollary tvc_bound (γ : State) ls n f k p t g :
    run_labels K_eq_dec Σ prog (@init K Σ C) ls = Some γ ->
    fibers Σ γ n = Some f -> In (UOp Σ k p t g) (acc_of Σ (life Σ f)) -> In k (deps Σ (prog (comp Σ f))) ->
    exists b, binds Σ γ k = Some b /\ pid Σ b = p /\ owner Σ b <> n.
  Proof.
    intros Hr E Hin Hd.
    pose proof (lookup_view_in _ _ _ (tvc_reachable γ ls n f k p t g Hr E Hin Hd)) as Hv.
    exact (wf_view _ _ _ _ (wf_reachable K_eq_dec Σ prog γ ls Hr) n f k p E Hv).
  Qed.
End TVC.
