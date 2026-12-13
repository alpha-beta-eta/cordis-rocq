(** * Glitch freedom (P2 of docs/PROPERTIES.md)

    A glitch, in the FRP sense, is a computation that sees a new [a] with
    an old [b]. Here versions are pids, and a fiber's upstream closure is
    its view, then the views of the providers of its view, and so on.

    - [closure_bound] (P2c): in every well-formed state, hence in every
      reachable one ([glitch_free]), each key in the upstream closure of
      any fiber carries a single pid, and that pid is the key's current
      binding, owned by an installed fiber. So no fiber's upstream mixes
      two versions of a key, under any schedule and any inputs in flight.
      It says nothing about currency: the whole closure may be old.
    - [view_coherent]: two fibers that resolved the same key resolved it to
      the same pid.
    - [settled_current] (P2b): once settled, every key in the closure of an
      Active fiber is visible under the pid recorded, and every fiber on
      the way is Active with target equal to its view.
    - [activation_current] (P2a): a fiber becomes Active only with its
      view equal to its target, every key of it visible.
    - [inactive_missing]: in a settled state, a live fiber that has not
      begun misses one of its dependencies outright. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering.
From Cordis Require Progress.
Import ListNotations.

Section Glitch.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation life := (life Σ).
  Local Notation view_of := (view_of Σ).
  Local Notation is_installed := (is_installed Σ).
  Local Notation is_active := (is_active Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).

  (** [Up γ n k p]: [k] resolves to [p] somewhere upstream of [n]. *)
  Inductive Up (γ : State) : nat -> K -> nat -> Prop :=
  | up_view n f k p :
      fibers γ n = Some f -> In (k, p) (view_of (life f)) -> Up γ n k p
  | up_trans n f k' b k p :
      fibers γ n = Some f -> In (k', pid b) (view_of (life f)) ->
      binds γ k' = Some b -> Up γ (owner b) k p -> Up γ n k p.

  (** P2c. *)
  Theorem closure_bound (γ : State) n k p :
    WF K_eq_dec Σ prog γ -> Up γ n k p ->
    exists b fo, binds γ k = Some b /\ pid b = p /\
                 fibers γ (owner b) = Some fo /\ is_installed (life fo) = true.
  Proof.
    intros W H; induction H as [n f k p Hn Hin|n f k' b k p Hn Hin Hb H IH].
    - destruct (provider_outlives K_eq_dec Σ prog γ n f k p W Hn Hin)
        as (b & fo & Hb & Hp & _ & Hfo & Hi).
      exists b, fo; auto.
    - exact IH.
  Qed.

  (** Every upstream chain passes through installed fibers only. *)
  Lemma up_provider_installed (γ : State) n f k' b :
    WF K_eq_dec Σ prog γ -> fibers γ n = Some f -> In (k', pid b) (view_of (life f)) ->
    binds γ k' = Some b ->
    exists fo, fibers γ (owner b) = Some fo /\ is_installed (life fo) = true.
  Proof.
    intros W Hn Hin Hb.
    destruct (provider_outlives K_eq_dec Σ prog γ n f k' (pid b) W Hn Hin)
      as (b' & fo & Hb' & Hp & _ & Hfo & Hi).
    rewrite Hb in Hb'; injection Hb' as <-; exists fo; auto.
  Qed.

  (** The closure is a function, across all fibers at once. *)
  Corollary closure_coherent (γ : State) n m k p p' :
    WF K_eq_dec Σ prog γ -> Up γ n k p -> Up γ m k p' -> p = p'.
  Proof.
    intros W H1 H2.
    destruct (closure_bound γ n k p W H1) as (b1 & _ & Hb1 & Hp1 & _).
    destruct (closure_bound γ m k p' W H2) as (b2 & _ & Hb2 & Hp2 & _).
    rewrite Hb1 in Hb2; injection Hb2 as <-; congruence.
  Qed.

  Corollary view_coherent (γ : State) n m fn fm k p p' :
    WF K_eq_dec Σ prog γ ->
    fibers γ n = Some fn -> In (k, p) (view_of (life fn)) ->
    fibers γ m = Some fm -> In (k, p') (view_of (life fm)) -> p = p'.
  Proof.
    intros W Hn Hp Hm Hp'.
    exact (closure_coherent γ n m k p p' W (up_view γ n fn k p Hn Hp) (up_view γ m fm k p' Hm Hp')).
  Qed.

  (** P2c on every reachable state. *)
  Corollary glitch_free ls (γ : State) n m k p p' :
    run_labels K_eq_dec Σ prog (@init K Σ C) ls = Some γ ->
    Up γ n k p -> Up γ m k p' ->
    p = p' /\ exists b, binds γ k = Some b /\ pid b = p.
  Proof.
    intros Hr H1 H2.
    pose proof (wf_reachable K_eq_dec Σ prog γ ls Hr) as W.
    split; [exact (closure_coherent γ n m k p p' W H1 H2)|].
    destruct (closure_bound γ n k p W H1) as (b & _ & Hb & Hp & _); eauto.
  Qed.

  (** ** Currency *)

  Lemma resolve_visible (γ : State) ks w k p :
    resolve Σ γ ks = Some w -> In (k, p) w -> visible Σ γ k = Some p.
  Proof.
    revert w; induction ks as [|k0 ks IH]; cbn; intros w H Hin.
    - injection H as <-; destruct Hin.
    - destruct (visible Σ γ k0) as [p0|] eqn:Hv; [|discriminate].
      destruct (resolve Σ γ ks) as [w0|] eqn:Hw; [|discriminate].
      injection H as <-; destruct Hin as [[= <- <-]|Hin]; [exact Hv|].
      exact (IH w0 eq_refl Hin).
  Qed.

  Lemma target_visible (γ : State) n w k p :
    target Σ prog γ n = Some w -> In (k, p) w -> visible Σ γ k = Some p.
  Proof.
    unfold target; destruct (fibers γ n) as [f|]; [|discriminate].
    destruct (Calculus.disposed Σ f); [discriminate|].
    apply resolve_visible.
  Qed.

  Lemma visible_owner (γ : State) k p :
    visible Σ γ k = Some p ->
    exists b fo, binds γ k = Some b /\ pid b = p /\
                 fibers γ (owner b) = Some fo /\ is_active (life fo) = true.
  Proof.
    unfold visible; destruct (binds γ k) as [b|]; [|discriminate].
    destruct (fibers γ (owner b)) as [fo|] eqn:Hfo; [|discriminate].
    destruct (is_active (life fo)) eqn:Ha; [|discriminate].
    intros [= <-]; exists b, fo; auto.
  Qed.

  Lemma active_view (l : @Life K Σ C) :
    is_active l = true -> exists acc w, l = Active Σ acc w /\ view_of l = w.
  Proof. destruct l; cbn; try discriminate; intros _; eauto. Qed.

  (** P2b: settled means current all the way up. *)
  Theorem settled_current (γ : State) n k p :
    Progress.settled Σ prog γ -> Up γ n k p ->
    (exists f, fibers γ n = Some f /\ is_active (life f) = true) ->
    visible Σ γ k = Some p /\
    exists b fo, binds γ k = Some b /\ pid b = p /\ fibers γ (owner b) = Some fo /\
      is_active (life fo) = true /\ target Σ prog γ (owner b) = Some (view_of (life fo)).
  Proof.
    intros Hs H; induction H as [n f k p Hn Hin|n f k' b k p Hn Hin Hb H IH];
      intros (f0 & Hn0 & Ha).
    - rewrite Hn in Hn0; injection Hn0 as <-.
      destruct (active_view _ Ha) as (acc & w & Hl & Hw).
      pose proof (Hs n f Hn) as Hsf; unfold Progress.settled_fiber in Hsf; rewrite Hl in Hsf.
      rewrite Hw in Hin.
      pose proof (target_visible γ n w k p Hsf Hin) as Hv; split; [exact Hv|].
      destruct (visible_owner γ k p Hv) as (b & fo & Hb & Hp & Hfo & Hao); exists b, fo.
      repeat split; auto.
      destruct (active_view _ Hao) as (acc' & w' & Hl' & Hw').
      pose proof (Hs (owner b) fo Hfo) as Hso; unfold Progress.settled_fiber in Hso;
        rewrite Hl' in Hso; rewrite Hw'; exact Hso.
    - rewrite Hn in Hn0; injection Hn0 as <-.
      destruct (active_view _ Ha) as (acc & w & Hl & Hw).
      pose proof (Hs n f Hn) as Hsf; unfold Progress.settled_fiber in Hsf; rewrite Hl in Hsf.
      rewrite Hw in Hin.
      destruct (visible_owner γ k' (pid b) (target_visible γ n w k' (pid b) Hsf Hin))
        as (b' & fo & Hb' & _ & Hfo & Hao).
      rewrite Hb in Hb'; injection Hb' as <-.
      apply IH; exists fo; auto.
  Qed.

  (** P2a: activation happens only against the current world. *)
  Theorem activation_current (γ γ' : State) n f acc w :
    fibers γ n = Some f -> life f = Loading Σ PDone acc w ->
    step K_eq_dec Σ prog γ (LStep n) = Some γ' ->
    target Σ prog γ n = Some w /\
    (forall k p, In (k, p) w -> visible Σ γ k = Some p) /\
    exists f', fibers γ' n = Some f' /\ life f' = Active Σ acc w.
  Proof.
    intros Hn Hl Hs; cbn [step] in Hs; rewrite Hn, Hl in Hs; cbn [may_step] in Hs.
    destruct (target_is K_eq_dec Σ prog γ n w) eqn:Ht; [|discriminate].
    injection Hs as <-.
    assert (Tw : target Σ prog γ n = Some w).
    { unfold target_is in Ht; destruct (target Σ prog γ n) as [w'|]; [|discriminate].
      destruct (view_eq_dec K_eq_dec w w') as [<-|]; [reflexivity|discriminate]. }
    split; [exact Tw|split].
    - intros k p; apply (target_visible γ n w k p Tw).
    - cbn [load_step]; rewrite fibers_set_life, Nat.eqb_refl.
      eexists; split; reflexivity.
  Qed.

  (** ** Why a fiber stays inactive

      In a settled state, a live fiber that has not begun misses some
      dependency outright: no binding at all, not merely an unready
      provider. Following the providers of that key gives the chain of
      missing keys. *)
  Lemma resolve_none (γ : State) ks :
    resolve Σ γ ks = None -> exists k, In k ks /\ visible Σ γ k = None.
  Proof.
    induction ks as [|k ks IH]; cbn; [discriminate|].
    destruct (visible Σ γ k) as [p|] eqn:Hv; [|intros _; exists k; auto].
    destruct (resolve Σ γ ks) as [w|]; [discriminate|].
    intros _; destruct (IH eq_refl) as (k' & Hin & Hv'); exists k'; auto.
  Qed.

  Theorem inactive_missing (γ : State) n f :
    WF K_eq_dec Σ prog γ -> Progress.settled Σ prog γ ->
    fibers γ n = Some f -> life f = Inactive Σ None -> Calculus.disposed Σ f = false ->
    exists k, In k (deps Σ (prog (Calculus.comp Σ f))) /\ binds γ k = None.
  Proof.
    intros W Hs Hn Hl Hd.
    pose proof (Hs n f Hn) as Hsf; unfold Progress.settled_fiber in Hsf; rewrite Hl in Hsf.
    destruct Hsf as [_ Ht]; unfold target in Ht; rewrite Hn, Hd in Ht.
    destruct (resolve_none γ _ Ht) as (k & Hin & Hv); exists k; split; [exact Hin|].
    unfold visible in Hv; destruct (binds γ k) as [b|] eqn:Hb; [|reflexivity].
    destruct (wf_bind K_eq_dec Σ prog γ W k b Hb) as (fo & Hfo & Hi & _).
    rewrite Hfo in Hv; pose proof (Hs (owner b) fo Hfo) as Hso.
    unfold Progress.settled_fiber in Hso.
    destruct (life fo); cbn in Hi, Hv; try discriminate; contradiction.
  Qed.
End Glitch.
