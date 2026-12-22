(** * Hygienic keys: no deadlock

    Counterpart of [Progress.quiet_settled]: at an extended state where no
    extended lifecycle rule applies, every fiber is settled
    ([kquiet_settled]):
    - an Inactive fiber with an error is not disposed;
    - an Inactive fiber without one is not disposed and would get no target
      by choosing its selection ([bt = None]); the reason is an exported
      dependency without a unique candidate (none, or a tie, reported by
      [tied]) or a dependency key that is not visible ([bt_none_reason]);
    - an Active fiber's target is its view and its selection is current;
    - no fiber is Loading or Unloading.

    The core theorem cannot be applied as it stands: X-Begin may be
    blocked where the core [L-Begin] would fire (a stale selection still
    resolves), so the extended state need not be quiet in the core sense.
    It is an instance of [Ext/Reselect.v]'s [rquiet_settled], which reads
    the Inactive fibers through [bt]; no bound on the rank is needed.

    Nothing in the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool Lia Wf_nat.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress Ext.Reselect.
From CordisKeys Require Import Scoped ScopedSafety ScopedTerm.
Import ListNotations.

Section ScopedProgress.
  Context {N : Type} (N_eq_dec : forall x y : N, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Context (xprog : C -> @XComponent N Σ C).

  Local Notation XC := (@XC N C).
  Local Notation Key := (@Key N).
  Local Notation State := (@State Key Σ XC).
  Local Notation Fiber := (@Fiber Key Σ XC).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation fparent := (Calculus.parent Σ).
  Local Notation kdec := (key_eq_dec N_eq_dec).
  Local Notation prog' := (prog' N_eq_dec Σ xprog).
  Local Notation step := (step kdec Σ prog').
  Local Notation kstep := (kstep N_eq_dec Σ xprog).
  Local Notation recomp := (recomp N_eq_dec Σ xprog).
  Local Notation fresh := (fresh N_eq_dec Σ xprog).
  Local Notation select := (select N_eq_dec Σ xprog).
  Local Notation all_selected := (all_selected N_eq_dec Σ xprog).
  Local Notation choose := (choose N_eq_dec Σ xprog).
  Local Notation globals := (globals Σ xprog).
  Local Notation target := (target Σ prog').
  Local Notation bt := (bt N_eq_dec Σ xprog).
  Local Notation rcomp := (rcomp N_eq_dec Σ xprog).
  Local Notation KInv := (KInv N_eq_dec Σ xprog).

  Variable xrank : C -> nat.
  Hypothesis Hrank : forall c c', KAbove Σ xprog c c' -> xrank c < xrank c'.
  (** A parent declares every exported name its children depend on. *)
  Hypothesis kSub : forall c c', KSpawns Σ xprog c c' -> forall y, In y (globals c') -> In y (globals c).

  Local Notation frank f := (xrank (base (fcomp f))).

  Definition kquiet (γ : State) : Prop :=
    forall n ℓ, In ℓ (@lifecycle_labels C n) -> kstep γ ℓ = None.

  Definition ksettled_fiber (γ : State) n (f : Fiber) : Prop :=
    match life f with
    | Inactive _ (Some _) => disposed f = false
    | Inactive _ None => disposed f = false /\ bt γ n = None
    | Active _ _ w => target γ n = Some w /\ fresh γ f = true
    | _ => False
    end.

  Definition ksettled (γ : State) : Prop :=
    forall n f, fibers γ n = Some f -> ksettled_fiber γ n f.

  (** A child of a fiber whose selection is current has a current
      selection too: it inherited it, and its parent declares all its
      exported names. *)
  Lemma child_fresh (γ : State) m fm q fq :
    KInv γ -> fibers γ m = Some fm -> fparent fm = Some q -> fibers γ q = Some fq -> fresh γ fq = true ->
    fresh γ fm = true.
  Proof.
    intros [W _ _ X S0] Hm Hp Hq Fq.
    destruct (wf_parent kdec Σ prog' γ W m fm q Hm Hp) as (fq0 & Hq0 & _ & Hu).
    rewrite Hq in Hq0; injection Hq0 as <-.
    pose proof (X q fq m fm Hq Hu Hm) as Ks.
    pose proof (si_child _ _ _ _ S0 m fm q fq Hm Hp Hq) as Ei.
    unfold Scoped.fresh in Fq |- *; apply andb_true_iff in Fq as [Aq Eq].
    destruct (list_eq_dec (ns_eq_dec N_eq_dec) (sel (fcomp fq)) (choose γ (base (fcomp fq)))) as [Eq'|];
      [|discriminate].
    assert (Hsel : forall y, In y (globals (base (fcomp fm))) -> In y (globals (base (fcomp fq))))
      by (intros y; apply kSub; exact Ks).
    apply andb_true_iff; split.
    - unfold Scoped.all_selected in Aq |- *; rewrite forallb_forall in Aq |- *.
      intros y Hy; apply Aq, Hsel, Hy.
    - assert (E : sel (fcomp fm) = choose γ (base (fcomp fm))).
      { rewrite Ei; unfold Scoped.inherit; unfold Scoped.choose; apply map_ext_in; intros y Hy.
        unfold Scoped.assoc_or; rewrite Eq'; unfold Scoped.choose.
        rewrite (assoc_map N_eq_dec _ _ y (Hsel y Hy)); reflexivity. }
      destruct (list_eq_dec _ _ _) as [_|Q']; [reflexivity | contradiction].
  Qed.

  (** The rank rises along the static [Above] of [prog']. *)
  Lemma above_k (x y : XC) : Above Σ prog' x y -> xrank (base x) < xrank (base y).
  Proof.
    intros [(k & Hp & Hd)|[Hs|Hr]]; apply Hrank.
    - left; exists (snd k); split.
      + cbn [Scoped.prog' provs] in Hp; apply in_map_iff in Hp as (y0 & <- & Hy0); exact Hy0.
      + exact (deps_keyof N_eq_dec Σ xprog _ k Hd).
    - right; left; cbn [body Scoped.prog'] in Hs; eapply spawnin_lift; exact Hs.
    - right; right; cbn [Scoped.prog' reacts] in Hr; eapply handlers_in; exact Hr.
  Qed.

  (** ** Stuck extended states are settled

      An instance of [Reselect.rquiet_settled]: preparing is [kprep], the
      target after choosing is [bt]. A root's
      [kprep] fails exactly when it cannot choose ([bt = None]); a child's
      cannot fail at a quiet state, since its parent is Active and current
      ([child_fresh]). *)
  Theorem kquiet_settled (γ : State) : KInv γ -> kquiet γ -> ksettled γ.
  Proof.
    intros KI Q.
    refine (rquiet_settled kdec Σ prog' fresh (kprep N_eq_dec Σ xprog) bt (fun x => xrank (base x)) KInv
              (fun γ I => ki_wf _ _ _ _ I) (fun γ I => ki_pid _ _ _ _ I) (fun γ _ => above_k)
              (fun γ x f m fm I Hx Hu Hm => Hrank _ _ (or_intror (ki_spawn _ _ _ _ I x f m fm Hx Hu Hm)))
              _ _ γ KI _).
    - intros γ0 γ1 n f _ Hn Hl E; unfold ScopedTerm.kprep in E.
      destruct (fparent f) as [q|] eqn:Hp.
      + destruct (fresh γ0 f) eqn:F; [|discriminate]; injection E as <-.
        exists f; split; [exact Hn|]; split; [reflexivity|].
        exact (bt_fresh N_eq_dec Σ xprog γ0 n f Hn F).
      + destruct (all_selected γ0 (base (fcomp f))) eqn:A; [|discriminate]; injection E as <-.
        eexists; split; [unfold Scoped.recomp; rewrite fibers_refiber, Nat.eqb_refl; reflexivity|].
        split; [reflexivity|].
        symmetry; exact (bt_recomp N_eq_dec Σ xprog γ0 n f Hn A).
    - intros γ0 n f I QR Hn Hl Hd E; unfold ScopedTerm.kprep in E.
      destruct (fparent f) as [q|] eqn:Hp.
      + destruct (fresh γ0 f) eqn:F; [discriminate|exfalso].
        destruct (wf_parent kdec Σ prog' γ0 (ki_wf _ _ _ _ I) n f q Hn Hp) as (fq & Hq & Iq & _).
        pose proof (QR q fq Hq) as Rq.
        destruct (life fq) eqn:Lq; try discriminate Iq; try contradiction.
        rewrite (child_fresh γ0 n f q fq I Hn Hp Hq Rq) in F; discriminate.
      + destruct (all_selected γ0 (base (fcomp f))) eqn:A; [discriminate|].
        unfold ScopedTerm.bt; rewrite Hn, A; destruct (disposed f); reflexivity.
    - intros n ℓ Hin; destruct (lc_klab Σ xprog γ n ℓ Hin) as (ℓ0 & Hin0 & ->).
      rewrite <- (kstep_rl N_eq_dec Σ xprog γ n ℓ0 Hin0); exact (Q n ℓ0 Hin0).
  Qed.

  (** ** Why an Inactive fiber gets no target *)

  Lemma top_attained (cs : list (Scope * nat)) :
    cs <> [] -> exists c, In c cs /\ snd c = fold_right (fun c m => Nat.max (snd c) m) 0 cs.
  Proof.
    induction cs as [|c cs IH]; [contradiction|]; intros _; cbn.
    destruct cs as [|c' cs'].
    - exists c; split; [left; reflexivity | cbn; lia].
    - destruct (IH ltac:(discriminate)) as (c0 & Hin & E).
      destruct (Nat.le_ge_cases (snd c) (fold_right (fun c m => Nat.max (snd c) m) 0 (c' :: cs'))).
      + exists c0; split; [right; exact Hin | lia].
      + exists c; split; [left; reflexivity | lia].
  Qed.

  (** An exported name is unresolved because it has no candidate, or
      because the highest priority is tied. *)
  Lemma select_none (γ : State) y :
    select γ y = None -> candidates N_eq_dec Σ xprog γ y = [] \/ tied N_eq_dec Σ xprog γ y = true.
  Proof.
    unfold Scoped.select, Scoped.tied; intros E.
    remember (candidates N_eq_dec Σ xprog γ y) as cs eqn:Hcs; clear Hcs.
    destruct cs as [|c0 cs0]; [left; reflexivity|right].
    destruct (top_attained (c0 :: cs0) ltac:(discriminate)) as (c & Hin & Ec).
    assert (Hf : In c (filter (fun c => Nat.eqb (snd c) (fold_right (fun c m => Nat.max (snd c) m) 0 (c0 :: cs0))) (c0 :: cs0)))
      by (apply filter_In; split; [exact Hin | apply Nat.eqb_eq; exact Ec]).
    destruct (filter (fun c => Nat.eqb (snd c) (fold_right (fun c m => Nat.max (snd c) m) 0 (c0 :: cs0))) (c0 :: cs0))
      as [|[s p] [|c2 l]].
    - destruct Hf.
    - discriminate E.
    - cbn; reflexivity.
  Qed.

  Lemma resolve_none_ex (γ : State) ks :
    resolve Σ γ ks = None -> exists k, In k ks /\ visible Σ γ k = None.
  Proof.
    induction ks as [|k ks IH]; cbn; [discriminate|].
    destruct (visible Σ γ k) eqn:Hv; [|intros _; exists k; auto].
    destruct (resolve Σ γ ks); [discriminate|].
    intros _; destruct (IH eq_refl) as (k' & ? & ?); exists k'; auto.
  Qed.

  (** A settled Inactive fiber waits because an exported dependency has no
      candidate or is tied, or because a dependency key is not visible. *)
  Theorem bt_none_reason (γ : State) n f :
    fibers γ n = Some f -> disposed f = false -> bt γ n = None ->
    (exists y, In y (globals (base (fcomp f))) /\
       (candidates N_eq_dec Σ xprog γ y = [] \/ tied N_eq_dec Σ xprog γ y = true)) \/
    (exists k, In k (deps Σ (prog' (rcomp γ (fcomp f)))) /\ visible Σ γ k = None).
  Proof.
    intros Hn Hd; unfold ScopedTerm.bt; rewrite Hn, Hd.
    destruct (all_selected γ (base (fcomp f))) eqn:A.
    - intros E; right; exact (resolve_none_ex γ _ E).
    - intros _; left.
      unfold Scoped.all_selected in A.
      apply Bool.not_true_iff_false in A.
      destruct (existsb (fun y => negb (Scoped.selected N_eq_dec Σ xprog γ y)) (globals (base (fcomp f)))) eqn:Ex.
      + apply existsb_exists in Ex as (y & Hy & Ey).
        exists y; split; [exact Hy|]; apply select_none.
        unfold Scoped.selected in Ey; destruct (select γ y); [discriminate | reflexivity].
      + exfalso; apply A; apply forallb_forall; intros y Hy.
        destruct (Scoped.selected N_eq_dec Σ xprog γ y) eqn:Es; [reflexivity|].
        assert (existsb (fun y => negb (Scoped.selected N_eq_dec Σ xprog γ y)) (globals (base (fcomp f))) = true)
          by (apply existsb_exists; exists y; rewrite Es; auto).
        congruence.
  Qed.

  (** ** Along extended executions *)
  Lemma kinv_step (γ γ' : State) ℓ : KInv γ -> kstep γ ℓ = Some γ' -> KInv γ'.
  Proof.
    intros I H.
    pose proof (si_kstep N_eq_dec Σ xprog γ γ' ℓ (ki_wf _ _ _ _ I) (ki_si _ _ _ _ I) H) as S'.
    assert (Core : forall γ0, KInv γ0 -> forall ℓ0, step γ0 ℓ0 = Some γ' -> KInv γ').
    { intros γ0 I0 ℓ0 St; destruct (kinv_core4 N_eq_dec Σ C_eq_dec xprog γ0 γ' ℓ0 I0 St) as (W' & P' & U' & X').
      split; auto. }
    destruct (kstep_core N_eq_dec Σ xprog γ γ' ℓ H)
      as [St|[(m & f & _ & Hm & Hl & _ & Hp & St)|[(m & St)|(m & i & f & _ & Hm & St)]]].
    - exact (Core γ I _ St).
    - exact (Core _ (kinv_recomp N_eq_dec Σ xprog γ m f I Hm Hl Hp) _ St).
    - exact (Core γ I _ St).
    - destruct (life f) as [| |acc w|] eqn:Hl;
        try (cbn [Calculus.step] in St; unfold Scoped.retick in St; rewrite fibers_refiber, Nat.eqb_refl in St;
             cbn [Calculus.life] in St; rewrite Hl in St; discriminate St).
      exact (Core _ (kinv_retick N_eq_dec Σ xprog γ m f acc w I Hm Hl) _ St).
  Qed.

  Theorem kinv_reachable (γ : State) : KReachable N_eq_dec Σ xprog γ -> KInv γ.
  Proof.
    intros [ls H].
    assert (G : forall γ0, KInv γ0 -> krun N_eq_dec Σ xprog γ0 ls = Some γ -> KInv γ).
    { clear H; induction ls as [|ℓ ls IH]; cbn; intros γ0 I0 H0.
      - injection H0 as <-; exact I0.
      - destruct (kstep γ0 ℓ) as [γ1|] eqn:Hs; [|discriminate].
        exact (IH γ1 (kinv_step γ0 γ1 ℓ I0 Hs) H0). }
    exact (G _ (kinv_init N_eq_dec Σ xprog) H).
  Qed.

  Corollary kquiet_settled_reachable (γ : State) :
    KReachable N_eq_dec Σ xprog γ -> kquiet γ -> ksettled γ.
  Proof. intros R; exact (kquiet_settled γ (kinv_reachable γ R)). Qed.
End ScopedProgress.
