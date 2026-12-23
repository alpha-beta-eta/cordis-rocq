(** * L4 under hygienic keys: patient schedules that wait for exporters

    [ReachPatient.reach_L4_patient] (core, with spawn): a patient schedule,
    which takes [L-Begin] only where no other lifecycle step applies,
    begins each fiber at most once. Under hygienic keys this fails
    ([Counter.twice]): a dependent of an exported name begins while a
    higher-priority exporter of that name is still on its way up, selects
    a lower one, and when the higher one becomes Active its selection is
    stale, so it leaves and begins again. Waiting only for a
    higher-priority exporter that could begin now (EDSL's first fix,
    [providersFirst] in edsl/runtime/rt.js) is not enough either: in
    [Counter.twice] that exporter is waiting for its own provider.

    [KPatient] adds a condition to [L-Begin n]: the fiber [n] and every
    Active fiber are guarded ([Guarded]): for each exported name [y] they
    depend on, every fiber that may still become Active (not Active, not
    failed: [Pending]), and every component it may spawn ([KReach]), either
    does not export [y] or exports it with a priority strictly below some
    present candidate ([Unthreat]). Then every [KPatient] lifecycle run
    begins each fiber at most once ([kreach_L4_patient]).

    The proof reuses [ReachPatient]'s invariant [PInv], instantiated at
    each step with the table [ScopedTerm.progG] of the current state, and
    adds [KProt]: every Active or Loading fiber has a current selection and
    is guarded. Under [KProt] the candidates only grow, and a new candidate
    is a pending fiber becoming Active, so below the top: no selection goes
    stale, the extended step is the core step (after choosing the
    selection, at a root's [X-Begin]), and [PInv] carries over.

    The condition is for safety only. A pending exporter that never
    becomes Active (its own dependency is missing) keeps the names it
    exports unguarded, and [KPatient] then never begins their dependents;
    see docs/properties/LOCALITY.md, section 3.2. *)

From Stdlib Require Import List PeanoNat Bool Lia Relations.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Progress Termination.
From Cordis Require Dynamic ReachOnce ReachPatient.
From CordisKeys Require Import Scoped ScopedSafety ScopedTerm.
From CordisKeys Require Examples.
Import ListNotations.

(** ** Selection over a list of candidates *)

Section Top.
  Context {S : Type}.

  Definition topf (cs : list (S * nat)) : nat := fold_right (fun c m => Nat.max (snd c) m) 0 cs.

  Lemma topf_cons a cs : topf (a :: cs) = Nat.max (snd a) (topf cs).
  Proof. reflexivity. Qed.

  Lemma topf_ge cs c : In c cs -> snd c <= topf cs.
  Proof.
    induction cs as [|a cs IH]; [intros []|]; rewrite topf_cons.
    intros [->|H]; [lia|specialize (IH H); lia].
  Qed.

  Lemma topf_le cs t : (forall c, In c cs -> snd c <= t) -> topf cs <= t.
  Proof.
    induction cs as [|a cs IH]; intros H; [cbn; lia|rewrite topf_cons].
    pose proof (H a (or_introl eq_refl)); pose proof (IH (fun c h => H c (or_intror h))); lia.
  Qed.

  Lemma in_omap {A} (g : A -> option (S * nat)) l c : In c (omap g l) <-> exists a, In a l /\ g a = Some c.
  Proof.
    induction l as [|a l IH]; cbn; [split; [intros []|intros (? & [] & _)]|].
    destruct (g a) as [b|] eqn:E; split.
    - intros [<-|H]; [exists a; auto|apply IH in H as (a' & ? & ?); exists a'; auto].
    - intros (a' & [<-|H] & Hg); [left; congruence|right; apply IH; eauto].
    - intros H; apply IH in H as (a' & ? & ?); exists a'; auto.
    - intros (a' & [<-|H] & Hg); [congruence|apply IH; eauto].
  Qed.

  (** [g] extends [f] on [l] by entries below [t] only. *)
  Lemma omap_filter {A} (f g : A -> option (S * nat)) l t :
    (forall a, In a l -> g a = f a \/ (f a = None /\ forall v, g a = Some v -> snd v < t)) ->
    filter (fun c => Nat.eqb (snd c) t) (omap g l) = filter (fun c => Nat.eqb (snd c) t) (omap f l).
  Proof.
    induction l as [|a l IH]; intros H; [reflexivity|]; cbn [omap].
    specialize (IH (fun a' h => H a' (or_intror h))).
    destruct (H a (or_introl eq_refl)) as [E|[E1 E2]].
    - rewrite E; destruct (f a) as [v|]; cbn [filter]; rewrite IH; reflexivity.
    - rewrite E1; destruct (g a) as [v|]; cbn [filter]; [|exact IH].
      specialize (E2 v eq_refl); destruct (Nat.eqb_spec (snd v) t); [lia|exact IH].
  Qed.
End Top.

Section KeysPatient.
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
  Local Notation next := (Calculus.next Σ).
  Local Notation kdec := (key_eq_dec N_eq_dec).
  Local Notation prog' := (prog' N_eq_dec Σ xprog).
  Local Notation progG := (progG N_eq_dec Σ C_eq_dec xprog).
  Local Notation step := (step kdec Σ prog').
  Local Notation kstep := (kstep N_eq_dec Σ xprog).
  Local Notation recomp := (recomp N_eq_dec Σ xprog).
  Local Notation fresh := (fresh N_eq_dec Σ xprog).
  Local Notation select := (select N_eq_dec Σ xprog).
  Local Notation candidate := (candidate N_eq_dec Σ xprog).
  Local Notation candidates := (candidates N_eq_dec Σ xprog).
  Local Notation all_selected := (all_selected N_eq_dec Σ xprog).
  Local Notation choose := (choose N_eq_dec Σ xprog).
  Local Notation globals := (globals Σ xprog).
  Local Notation target := (target Σ prog').
  Local Notation KTInv := (KTInv N_eq_dec Σ xprog).
  Local Notation nmem := (nmem N_eq_dec).
  Local Notation fbase f := (base (fcomp f)).

  (** ** Selection is kept when the candidates only grow below the top *)

  Lemma omap_app {A B} (g : A -> option B) l1 l2 : omap g (l1 ++ l2) = omap g l1 ++ omap g l2.
  Proof. induction l1 as [|a l1 IH]; cbn; [reflexivity|destruct (g a); rewrite IH; reflexivity]. Qed.

  Lemma omap_nil {A B} (g : A -> option B) l : (forall a, In a l -> g a = None) -> omap g l = [].
  Proof. induction l as [|a l IH]; cbn; intros H; [reflexivity|rewrite H by auto; apply IH; auto]. Qed.

  (** The new entries of [γ'] lie strictly below some old candidate. *)
  Definition Grows (γ γ' : State) (y : N) : Prop :=
    next γ <= next γ' /\
    forall m, candidate γ' y m = candidate γ y m \/
      (candidate γ y m = None /\
       forall v, candidate γ' y m = Some v -> exists c, In c (candidates γ y) /\ snd v < snd c).

  Lemma cand_beyond (γ : State) y m : next γ <= m -> WF kdec Σ prog' γ -> candidate γ y m = None.
  Proof.
    intros Hm W; unfold Scoped.candidate.
    destruct (fibers γ m) as [f|] eqn:Hf; [|reflexivity].
    pose proof (wf_names _ _ _ _ W m f Hf); lia.
  Qed.

  Lemma select_grows (γ γ' : State) y :
    WF kdec Σ prog' γ -> Grows γ γ' y ->
    select γ' y = select γ y /\ (forall c, In c (candidates γ y) -> In c (candidates γ' y)).
  Proof.
    intros W [Hn G].
    set (f := candidate γ y); set (g := candidate γ' y).
    assert (Ec : candidates γ y = omap f (seq 0 (next γ'))).
    { unfold Scoped.candidates, names.
      replace (next γ') with (next γ + (next γ' - next γ)) by lia.
      rewrite seq_app, omap_app, (omap_nil f (seq (0 + next γ) _)), app_nil_r; [reflexivity|].
      intros a Ha; apply in_seq in Ha; apply cand_beyond; [lia|exact W]. }
    assert (Ec' : candidates γ' y = omap g (seq 0 (next γ'))) by reflexivity.
    set (t := topf (candidates γ y)).
    assert (Hp : forall a, In a (seq 0 (next γ')) -> g a = f a \/ (f a = None /\ forall v, g a = Some v -> snd v < t)).
    { intros a _; destruct (G a) as [E|[E1 E2]]; [left; exact E|right; split; [exact E1|]].
      intros v Hv; destruct (E2 v Hv) as (c & Hc & Hlt); pose proof (topf_ge _ c Hc); unfold t; lia. }
    assert (Hsub : forall c, In c (candidates γ y) -> In c (candidates γ' y)).
    { intros c Hc; rewrite Ec in Hc; rewrite Ec'.
      apply in_omap in Hc as (a & Ha & Hfa); apply in_omap; exists a; split; [exact Ha|].
      destruct (Hp a Ha) as [E|[E _]]; [rewrite E; exact Hfa|congruence]. }
    assert (Ht : topf (candidates γ' y) = t).
    { apply Nat.le_antisymm.
      - apply topf_le; intros c Hc; rewrite Ec' in Hc; apply in_omap in Hc as (a & Ha & Hga).
        destruct (Hp a Ha) as [E|[_ E]].
        + apply topf_ge; rewrite Ec; apply in_omap; exists a; split; [exact Ha|congruence].
        + specialize (E c Hga); lia.
      - apply topf_le; intros c Hc; apply topf_ge, Hsub, Hc. }
    split; [|exact Hsub].
    unfold Scoped.select; cbv zeta.
    change (fold_right (fun c m => Nat.max (snd c) m) 0 (candidates γ' y)) with (topf (candidates γ' y)).
    change (fold_right (fun c m => Nat.max (snd c) m) 0 (candidates γ y)) with (topf (candidates γ y)).
    rewrite Ht; fold t; rewrite Ec', Ec, (omap_filter f g _ t Hp); reflexivity.
  Qed.

  Lemma forallb_ext_in' {A} (p q : A -> bool) l : (forall a, In a l -> p a = q a) -> forallb p l = forallb q l.
  Proof. induction l as [|a l IH]; cbn; intros H; [reflexivity|rewrite H, IH; auto]. Qed.

  (** [fresh] reads the selection only through [select]. *)
  Lemma fresh_same (γ γ' : State) f :
    (forall y, In y (globals (fbase f)) -> select γ' y = select γ y) -> fresh γ' f = fresh γ f.
  Proof.
    intros H; unfold Scoped.fresh, Scoped.all_selected, Scoped.choose, Scoped.selected.
    rewrite (forallb_ext_in' _ _ _ (fun y h => f_equal (fun o => match o with Some _ => true | None => false end) (H y h))).
    assert (Em : map (fun y => (y, match select γ' y with Some s => s | None => [] end)) (globals (fbase f)) =
                 map (fun y => (y, match select γ y with Some s => s | None => [] end)) (globals (fbase f)))
      by (apply map_ext_in; intros y h; rewrite (H y h); reflexivity).
    rewrite Em.
    reflexivity.
  Qed.

  (** ** Guards *)

  (** May still become Active: not Active and not failed. *)
  Definition Pending (f : Fiber) : Prop :=
    match life f with
    | Active _ _ _ | Inactive _ (Some _) | Unloading _ _ _ (Some _) => False
    | _ => True
    end.

  Definition AL (f : Fiber) : Prop :=
    match life f with Active _ _ _ | Loading _ _ _ _ => True | _ => False end.

  (** The components a component may come to spawn. *)
  Definition KReach : C -> C -> Prop := clos_refl_trans C (KSpawns Σ xprog).

  (** [y] cannot change hands: every component a pending fiber is or may
      spawn exports [y], if at all, strictly below some candidate. *)
  Definition Unthreat (γ : State) (y : N) : Prop :=
    forall m fm c, fibers γ m = Some fm -> Pending fm -> KReach (fbase fm) c ->
      nmem y (xexports Σ (xprog c)) = true ->
      exists s p, In (s, p) (candidates γ y) /\ xprio Σ (xprog c) y < p.

  Definition Guarded (γ : State) (f : Fiber) : Prop :=
    forall y, In y (globals (fbase f)) -> Unthreat γ y.

  (** Every Active or Loading fiber is current and guarded. *)
  Definition KProt (γ : State) : Prop :=
    forall m fm, fibers γ m = Some fm -> AL fm -> fresh γ fm = true /\ Guarded γ fm.

  (** ** Candidates are Active fibers owning their key *)

  Lemma kmem_fst (x : XC) k : kmem kdec k (provs Σ (prog' x)) = true -> fst k = scope x.
  Proof. intros H; exact (kmem_provs N_eq_dec Σ xprog (scope x) (base x) k H). Qed.

  (** Two present fibers that provide one key are the same. *)
  Lemma prov_same (γ : State) m fm n fn k :
    SI N_eq_dec Σ xprog γ -> fibers γ m = Some fm -> fibers γ n = Some fn ->
    kmem kdec k (provs Σ (prog' (fcomp fm))) = true -> fst k = scope (fcomp fn) -> m = n.
  Proof.
    intros S Hm Hn Hk E; apply (si_uniq _ _ _ _ S m n fm fn Hm Hn).
    rewrite <- (kmem_fst _ k Hk); exact E.
  Qed.

  Lemma cand_owner (γ : State) y m v :
    WF kdec Σ prog' γ -> SI N_eq_dec Σ xprog γ -> candidate γ y m = Some v ->
    exists fm b, fibers γ m = Some fm /\ is_active Σ (life fm) = true /\
      nmem y (xexports Σ (xprog (fbase fm))) = true /\
      v = (scope (fcomp fm), xprio Σ (xprog (fbase fm)) y) /\
      binds γ (scope (fcomp fm), y) = Some b /\ owner Σ b = m.
  Proof.
    intros W S H; unfold Scoped.candidate in H.
    destruct (fibers γ m) as [fm|] eqn:Hm; [|discriminate].
    destruct (nmem y _) eqn:Hx; [|discriminate].
    destruct (visible Σ γ (scope (fcomp fm), y)) as [p|] eqn:Hv; [|discriminate].
    injection H as <-; unfold Calculus.visible in Hv.
    destruct (binds γ (scope (fcomp fm), y)) as [b|] eqn:Hb; [|discriminate].
    destruct (fibers γ (owner Σ b)) as [fo|] eqn:Ho; [|discriminate].
    destruct (is_active Σ (life fo)) eqn:Ha; [|discriminate].
    destruct (wf_bind _ _ _ _ W _ b Hb) as (fo' & Ho' & _ & Hk & _).
    rewrite Ho in Ho'; injection Ho' as <-.
    assert (E : owner Σ b = m) by exact (prov_same γ (owner Σ b) fo m fm _ S Ho Hm Hk eq_refl).
    rewrite E in Ho; rewrite Hm in Ho; injection Ho as <-.
    exists fm, b; repeat split; auto.
  Qed.

  (** ** Choosing a root's selection changes no candidate *)

  Lemma vis_recomp (γ : State) n f k :
    fibers γ n = Some f -> visible Σ (recomp γ n f) k = visible Σ γ k.
  Proof.
    intros Hn; unfold Calculus.visible.
    change (binds (recomp γ n f)) with (binds γ).
    destruct (binds γ k) as [b|]; [|reflexivity].
    unfold Scoped.recomp; rewrite fibers_refiber.
    destruct (Nat.eqb_spec (owner Σ b) n) as [->|]; [rewrite Hn|]; reflexivity.
  Qed.

  Lemma cand_recomp (γ : State) n f y m :
    fibers γ n = Some f -> candidate (recomp γ n f) y m = candidate γ y m.
  Proof.
    intros Hn; unfold Scoped.candidate.
    replace (fibers (recomp γ n f) m) with
      (if Nat.eqb m n then Some (mkFiber Σ (mkXC (fbase f) (scope (fcomp f)) (env (fcomp f))
                                  (choose γ (fbase f)) (tick (fcomp f))) (fparent f) (disposed f) (life f))
       else fibers γ m) by reflexivity.
    destruct (Nat.eqb_spec m n) as [->|]; [rewrite Hn|destruct (fibers γ m)];
      cbn [Calculus.comp base scope]; cbv zeta; try reflexivity;
      rewrite (vis_recomp γ n f _ Hn); reflexivity.
  Qed.

  Lemma select_recomp (γ : State) n f y : fibers γ n = Some f -> select (recomp γ n f) y = select γ y.
  Proof.
    intros Hn; unfold Scoped.select, Scoped.candidates, names.
    replace (omap (candidate (recomp γ n f) y) (seq 0 (next (recomp γ n f))))
      with (omap (candidate γ y) (seq 0 (next γ))); [reflexivity|].
    change (next (recomp γ n f)) with (next γ).
    induction (seq 0 (next γ)) as [|a l IH]; cbn; [reflexivity|].
    rewrite (cand_recomp γ n f y a Hn), IH; reflexivity.
  Qed.

  (** ** One core lifecycle step under [PInv] *)

  Variable xrank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c c', KAbove Σ xprog c c' -> xrank c < xrank c'.
  Hypothesis Hbnd : forall c, xrank c <= Rb.

  Local Notation rank' := (fun x : XC => xrank (base x)).

  (** [ReachPatient]'s invariant over the table of [γ0]. *)
  Definition PI (γ0 γ : State) : Prop := ReachPatient.PInv kdec Σ (progG γ0) γ.

  Section CoreStep.
    Variables (γ0 γ' : State) (x : nat) (ℓ : @Label XC) (fx : Fiber).
    Hypothesis H0 : KTInv γ0.
    Hypothesis HP : PI γ0 γ0.
    Hypothesis H1 : KTInv γ'.
    Hypothesis Hin : In ℓ (lifecycle_labels x).
    Hypothesis Hs : step γ0 ℓ = Some γ'.
    Hypothesis Hx : fibers γ0 x = Some fx.

    Let G := progG γ0.
    Let HsG : Calculus.step kdec Σ G γ0 ℓ = Some γ' := step_G_lc N_eq_dec Σ C_eq_dec xprog γ0 γ0 γ' ℓ Hs.
    Let Hr0 := HrG N_eq_dec Σ C_eq_dec xprog xrank Hrank γ0 (ki_spawn _ _ _ _ (proj1 H0)).
    Let Eff := lstep_effects_w kdec Σ G rank' Hr0 γ0 γ' x ℓ fx (tg N_eq_dec Σ C_eq_dec xprog γ0 H0) Hin HsG Hx.
    Let W0 := ki_wf _ _ _ _ (proj1 H0).
    Let S0 := ki_si _ _ _ _ (proj1 H0).
    Let W1 := ki_wf _ _ _ _ (proj1 H1).
    Let S1 := ki_si _ _ _ _ (proj1 H1).

    (** What the stepper's life becomes. *)
    Lemma x_after fx' :
      fibers γ' x = Some fx' ->
      (life fx = Inactive Σ None /\ ℓ = LBegin x /\ exists P w, life fx' = Loading Σ P [] w) \/
      (exists P acc w, life fx = Loading Σ P acc w) \/
      (exists acc w z, life fx = Unloading Σ acc w z /\
         ((exists acc' w', life fx' = Unloading Σ acc' w' z) \/ life fx' = Inactive Σ z)).
    Proof.
      intros H.
      destruct (life fx) as [z|P acc w|acc w|acc w z] eqn:Hl.
      - destruct (ReachOnce.inactive_step kdec Σ G γ0 γ' x fx z ℓ Hx Hl Hin HsG)
          as [(E & w & Ez & _ & Eg)|(_ & _ & Hn)]; [|congruence].
        subst γ' z; rewrite fibers_set_life, Nat.eqb_refl in H; injection H as <-.
        cbn [Calculus.life]; left; repeat split; [exact E|eexists; eexists; reflexivity].
      - right; left; eauto.
      - exfalso; exact (ReachPatient.active_stuck kdec Σ G γ0 γ' x fx acc w ℓ HP Hx Hl Hin HsG).
      - right; right; exists acc, w, z; split; [reflexivity|].
        destruct (ReachOnce.unloading_step2 kdec Σ G γ0 γ' x fx acc w z ℓ Hx Hl Hin HsG)
          as [(u & acc' & _ & _ & Hu)|[(m & acc' & g & _ & Hg & Eg)|(_ & Eg)]].
        + destruct (Ordering.undo_step_shape kdec Σ γ0 γ' x fx u acc' w z Hu) as (γ1 & -> & _).
          rewrite fibers_set_life, Nat.eqb_refl in H; injection H as <-; cbn [Calculus.life]; left; eauto.
        + subst γ'; apply fibers_set_fiber_inv in H as [(-> & ->)|(_ & H)].
          * rewrite Hx in Hg; injection Hg as <-; cbn [Calculus.life]; rewrite Hl; left; eauto.
          * rewrite Hx in H; injection H as <-; rewrite Hl; left; eauto.
        + subst γ'; rewrite fibers_set_life, Nat.eqb_refl in H; injection H as <-; cbn [Calculus.life]; right; reflexivity.
    Qed.

    Lemma x_pending_back fx' : fibers γ' x = Some fx' -> Pending fx' -> Pending fx.
    Proof.
      intros H Hp; unfold Pending in *.
      destruct (x_after fx' H) as [(-> & _)|[(P & acc & w & ->)|(acc & w & z & -> & [(acc' & w' & E)|E])]];
        try exact I; rewrite E in Hp; exact Hp.
    Qed.

    Lemma x_al_back fx' : fibers γ' x = Some fx' -> AL fx' -> AL fx \/ (ℓ = LBegin x /\ life fx = Inactive Σ None).
    Proof.
      intros H Ha; unfold AL in *.
      destruct (x_after fx' H) as [(E & E' & _)|[(P & acc & w & ->)|(acc & w & z & _ & [(acc' & w' & E)|E])]].
      - right; auto.
      - left; exact I.
      - rewrite E in Ha; contradiction.
      - rewrite E in Ha; contradiction.
    Qed.

    Lemma x_active_back fx' : fibers γ' x = Some fx' -> is_active Σ (life fx') = true ->
      exists P acc w, life fx = Loading Σ P acc w.
    Proof.
      intros H Ha.
      destruct (x_after fx' H) as [(_ & _ & P & w & E)|[Hl|(acc & w & z & _ & [(acc' & w' & E)|E])]];
        try (rewrite E in Ha; discriminate); exact Hl.
    Qed.
    (** A new fiber is a child the Loading stepper spawns. *)
    Lemma new_loading m fm' :
      fibers γ0 m = None -> fibers γ' m = Some fm' -> exists P acc w, life fx = Loading Σ P acc w.
    Proof.
      intros Hy Hy'.
      assert (Hxy : m <> x) by (intros ->; congruence).
      assert (SL : forall γ1 l, fibers γ1 = fibers γ0 -> γ' = set_life Σ γ1 x fx l -> False).
      { intros γ1 l E E'; subst γ'; rewrite fibers_set_life in Hy'.
        destruct (Nat.eqb_spec m x); [contradiction|rewrite E in Hy'; congruence]. }
      destruct (life fx) as [z|P acc w|acc w|acc w z] eqn:Hl.
      - pose proof HsG as Hs'.
        destruct (ReachOnce.inactive_step kdec Σ G γ0 γ' x fx z ℓ Hx Hl Hin HsG)
          as [(_ & w & _ & _ & E)|(E & _ & _)]; [exfalso; exact (SL γ0 _ eq_refl E)|].
        subst ℓ; cbn [Calculus.step] in Hs'; rewrite Hx, Hl in Hs'; cbv beta iota in Hs'.
        match type of Hs' with context [if ?b then _ else _] => destruct b end; [|discriminate].
        injection Hs' as Hs'; subst γ'; cbn in Hy'; unfold fupd in Hy'.
        destruct (Nat.eqb_spec m x); [discriminate|congruence].
      - eauto.
      - exfalso; exact (ReachPatient.active_stuck kdec Σ G γ0 γ' x fx acc w ℓ HP Hx Hl Hin HsG).
      - destruct (ReachOnce.unloading_step2 kdec Σ G γ0 γ' x fx acc w z ℓ Hx Hl Hin HsG)
          as [(u & acc' & _ & _ & Hu)|[(m' & acc' & g & _ & Hg & E)|(_ & E)]].
        + destruct (Ordering.undo_step_shape kdec Σ γ0 γ' x fx u acc' w z Hu) as (γ1 & E & Hf).
          exfalso; exact (SL γ1 _ Hf E).
        + subst γ'; apply fibers_set_fiber_inv in Hy' as [(-> & _)|(_ & H)]; congruence.
        + exfalso; exact (SL γ0 _ eq_refl E).
    Qed.

    (** Another fiber afterwards: the same component and life as before,
        or new, idle, and spawned by the stepper. *)
    Lemma other_back m fm' :
      m <> x -> fibers γ' m = Some fm' ->
      (exists fm, fibers γ0 m = Some fm /\ fcomp fm' = fcomp fm /\ life fm' = life fm) \/
      (fibers γ0 m = None /\ life fm' = Inactive Σ None /\ KSpawns Σ xprog (fbase fx) (fbase fm') /\
       exists P acc w, life fx = Loading Σ P acc w).
    Proof.
      intros Hne H; destruct Eff as (E1 & E2 & _).
      destruct (fibers γ0 m) as [fm|] eqn:Hm.
      - left; exists fm; destruct (E1 m fm Hne Hm) as [E|[E _]]; rewrite H in E; injection E as ->; cbn [Calculus.comp Calculus.life];
          repeat split; first [exact Hm|reflexivity].
      - right; split; [reflexivity|split; [exact (ReachPatient.lstep_new kdec Σ G γ0 γ' x ℓ m fm' Hin HsG Hm H)|]].
        split; [|exact (new_loading m fm' Hm H)].
        destruct (E2 m fm' Hm H) as (_ & Hsp).
        left; exact (spawnin_lift N_eq_dec Σ xprog (fcomp fx) (fcomp fm') 0 _ Hsp).
    Qed.

    (** A key bound by another fiber, whose life is unchanged, is as
        visible as before. *)
    Lemma vis_back m fm fm' k b :
      m <> x -> fibers γ0 m = Some fm -> fibers γ' m = Some fm' -> fcomp fm' = fcomp fm ->
      life fm' = life fm -> binds γ' k = Some b -> owner Σ b = m -> visible Σ γ' k = visible Σ γ0 k.
    Proof.
      intros Hne Hm Hm' Ec El Hb Ho.
      destruct (wf_bind _ _ _ _ W1 k b Hb) as (fo & Hfo & _ & Hk & _).
      rewrite Ho, Hm' in Hfo; injection Hfo as <-.
      pose proof (kmem_fst _ k Hk) as Ek; rewrite Ec in Ek.
      destruct Eff as (_ & _ & _ & _ & E5).
      unfold Calculus.visible.
      destruct (E5 k) as [Hk'|[(b0 & b' & Hb0 & Hb' & Hp & Ho')|Hm0]].
      - rewrite Hk'; rewrite Hk' in Hb; rewrite Hb, Ho, Hm, Hm', El; reflexivity.
      - rewrite Hb, Hb0; rewrite Hb in Hb'; injection Hb' as <-.
        rewrite <- Ho', Ho, Hm, Hm', El, Hp; reflexivity.
      - exfalso; apply Hne; symmetry; exact (prov_same γ0 x fx m fm k S0 Hx Hm Hm0 Ek).
    Qed.

    Lemma cand_eq m fm fm' y :
      fibers γ0 m = Some fm -> fibers γ' m = Some fm' -> fcomp fm' = fcomp fm ->
      visible Σ γ' (scope (fcomp fm), y) = visible Σ γ0 (scope (fcomp fm), y) ->
      candidate γ' y m = candidate γ0 y m.
    Proof.
      intros Hm Hm' Ec Ev; unfold Scoped.candidate; rewrite Hm, Hm', Ec; cbv zeta.
      destruct (nmem _ _); [rewrite Ev|]; reflexivity.
    Qed.

    (** Candidates stay; the only new one is the stepper, which was
        pending. *)
    Lemma cand_step y m :
      candidate γ' y m = candidate γ0 y m \/
      (m = x /\ candidate γ0 y x = None /\ Pending fx /\
       forall v, candidate γ' y x = Some v ->
         exists fx', fibers γ' x = Some fx' /\ fbase fx' = fbase fx /\
           v = (scope (fcomp fx'), xprio Σ (xprog (fbase fx)) y) /\
           nmem y (xexports Σ (xprog (fbase fx))) = true).
    Proof.
      destruct (candidate γ0 y m) as [v|] eqn:C0.
      - left; destruct (cand_owner γ0 y m v W0 S0 C0) as (fm & b & Hm & Ha & _ & _ & Hb & Ho).
        assert (Hne : m <> x).
        { intros ->; rewrite Hx in Hm; injection Hm as <-.
          destruct (life fx) as [| |acc w|] eqn:Hl; try discriminate.
          exact (ReachPatient.active_stuck kdec Σ G γ0 γ' x fx acc w ℓ HP Hx Hl Hin HsG). }
        destruct Eff as (E1 & _).
        assert (Hm' : exists fm', fibers γ' m = Some fm' /\ fcomp fm' = fcomp fm /\ life fm' = life fm)
          by (destruct (E1 m fm Hne Hm) as [E|[E _]]; eexists; split; [exact E| |exact E|]; split; reflexivity).
        destruct Hm' as (fm' & Hm' & Ec & El).
        rewrite <- C0.
        apply (cand_eq m fm fm' y Hm Hm' Ec).
        unfold Scoped.candidate in C0; rewrite Hm in C0; cbv zeta in C0.
        destruct (nmem _ _); [|discriminate].
        destruct (visible Σ γ0 (scope (fcomp fm), y)) as [p|] eqn:Hv; [|discriminate].
        rewrite (ReachPatient.vis_keep kdec Σ G rank' Hr0 γ0 γ' x ℓ _ p HP Hin HsG Hv); reflexivity.
      - destruct (candidate γ' y m) as [v|] eqn:C1; [|left; reflexivity].
        destruct (cand_owner γ' y m v W1 S1 C1) as (fm' & b & Hm' & Ha & Hxp & Ev & Hb & Ho).
        destruct (Nat.eq_dec m x) as [->|Hne].
        + right; split; [reflexivity|split; [exact C0|]].
          destruct (x_active_back fm' Hm' Ha) as (P & acc & w & Hl).
          split; [unfold Pending; rewrite Hl; exact I|].
          intros v' Hv'; rewrite C1 in Hv'; injection Hv' as Hvv; subst v'.
          destruct Eff as (_ & _ & E3 & _); destruct (E3 fm' Hm') as (Ec & _).
          exists fm'; split; [exact Hm'|split; [rewrite Ec; reflexivity|split]].
          -- rewrite Ev, Ec; reflexivity.
          -- rewrite <- Ec; exact Hxp.
        + exfalso.
          destruct (other_back m fm' Hne Hm') as [(fm & Hm & Ec & El)|(_ & El & _)].
          * pose proof (vis_back m fm fm' _ b Hne Hm Hm' Ec El Hb Ho) as Ev'.
            rewrite <- (cand_eq m fm fm' y Hm Hm' Ec) in C0; [congruence|].
            rewrite Ec in Ev'; exact Ev'.
          * rewrite El in Ha; discriminate.
    Qed.

    Lemma next_le : next γ0 <= next γ'.
    Proof. exact (Dynamic.step_next kdec Σ prog' γ0 γ' ℓ Hs). Qed.

    Lemma cands_sub y c : In c (candidates γ0 y) -> In c (candidates γ' y).
    Proof.
      unfold Scoped.candidates, names; intros H; apply in_omap in H as (a & Ha & Hc).
      apply in_omap; exists a; split.
      - apply in_seq in Ha; apply in_seq; pose proof next_le; lia.
      - destruct (cand_step y a) as [E|(-> & E & _)]; [rewrite E; exact Hc|congruence].
    Qed.

    Lemma grows_step y : Unthreat γ0 y -> Grows γ0 γ' y.
    Proof.
      intros U; split; [exact next_le|]; intros m.
      destruct (cand_step y m) as [E|(-> & E & Hp & Hv)]; [left; exact E|right; split; [exact E|]].
      intros v H; destruct (Hv v H) as (fx' & _ & _ & -> & Hxp).
      destruct (U x fx (fbase fx) Hx Hp (rt_refl _ _ _) Hxp) as (s & p & Hc & Hlt).
      exists (s, p); split; [exact Hc|exact Hlt].
    Qed.

    Lemma select_step y : Unthreat γ0 y -> select γ' y = select γ0 y.
    Proof. intros U; exact (proj1 (select_grows γ0 γ' y W0 (grows_step y U))). Qed.

    Lemma unthreat_step y : Unthreat γ0 y -> Unthreat γ' y.
    Proof.
      intros U m fm' c Hm' Hp Hr Hxp.
      assert (Tr : forall s p, In (s, p) (candidates γ0 y) -> xprio Σ (xprog c) y < p ->
                   exists s p, In (s, p) (candidates γ' y) /\ xprio Σ (xprog c) y < p)
        by (intros s p Hc Hlt; exists s, p; split; [exact (cands_sub y _ Hc)|exact Hlt]).
      destruct (Nat.eq_dec m x) as [->|Hne].
      - destruct Eff as (_ & _ & E3 & _); destruct (E3 fm' Hm') as (Ec & _).
        rewrite Ec in Hr.
        destruct (U x fx c Hx (x_pending_back fm' Hm' Hp) Hr Hxp)
          as (s & p & Hc & Hlt); exact (Tr s p Hc Hlt).
      - destruct (other_back m fm' Hne Hm') as [(fm & Hm & Ec & El)|(_ & _ & Ks & P & acc & w & Hl)].
        + assert (Pm : Pending fm) by (unfold Pending in *; rewrite <- El; exact Hp).
          rewrite Ec in Hr.
          destruct (U m fm c Hm Pm Hr Hxp) as (s & p & Hc & Hlt); exact (Tr s p Hc Hlt).
        + assert (Px : Pending fx) by (unfold Pending; rewrite Hl; exact I).
          destruct (U x fx c Hx Px (rt_trans _ _ _ _ _ (rt_step _ _ _ _ Ks) Hr) Hxp)
            as (s & p & Hc & Hlt); exact (Tr s p Hc Hlt).
    Qed.

    Lemma fresh_comp (γ : State) f g : fcomp f = fcomp g -> fresh γ f = fresh γ g.
    Proof. intros E; unfold Scoped.fresh; rewrite E; reflexivity. Qed.

    (** [KProt] carries over, given that a fiber that begins is current
        and guarded. *)
    Lemma kprot_core :
      KProt γ0 -> (ℓ = LBegin x -> fresh γ0 fx = true /\ Guarded γ0 fx) -> KProt γ'.
    Proof.
      intros KP HB m fm' Hm' Ha.
      assert (Old : exists fm, fcomp fm' = fcomp fm /\ fresh γ0 fm = true /\ Guarded γ0 fm).
      { destruct (Nat.eq_dec m x) as [->|Hne].
        - destruct Eff as (_ & _ & E3 & _); destruct (E3 fm' Hm') as (Ec & _).
          exists fx; split; [exact Ec|].
          destruct (x_al_back fm' Hm' Ha) as [A|(E & _)];
            [exact (KP x fx Hx A)|exact (HB E)].
        - destruct (other_back m fm' Hne Hm') as [(fm & Hm & Ec & El)|(_ & El & _)].
          + exists fm; split; [exact Ec|apply (KP m fm Hm); unfold AL in *; rewrite <- El; exact Ha].
          + unfold AL in Ha; rewrite El in Ha; contradiction. }
      destruct Old as (fm & Ec & Fr & Gd).
      assert (Gd' : Guarded γ' fm')
        by (intros y Hy; rewrite Ec in Hy; exact (unthreat_step y (Gd y Hy))).
      split; [|exact Gd'].
      rewrite (fresh_same γ0 γ' fm' (fun y Hy => select_step y (Gd y ltac:(rewrite <- Ec; exact Hy)))).
      rewrite (fresh_comp γ0 fm' fm Ec); exact Fr.
    Qed.

  End CoreStep.

  (** ** Moving [PI] to the next table; choosing a root's selection *)

  Lemma pinv_move (γ0 γ : State) : KTInv γ -> PI γ0 γ -> PI γ γ.
  Proof.
    intros K [T A L U]; constructor; [exact (tg N_eq_dec Σ C_eq_dec xprog γ K)|exact A|exact L|exact U].
  Qed.

  Section Recomp.
    Variables (γ : State) (n : nat) (f : Fiber).
    Hypothesis Hn : fibers γ n = Some f.
    Hypothesis Hl : life f = Inactive Σ None.
    Hypothesis Hp : fparent f = None.

    Let γr := recomp γ n f.
    Let fr := mkFiber Σ (mkXC (fbase f) (scope (fcomp f)) (env (fcomp f)) (choose γ (fbase f)) (tick (fcomp f)))
                        (fparent f) (disposed f) (life f).

    Lemma fibers_r m : fibers γr m = if Nat.eqb m n then Some fr else fibers γ m.
    Proof. reflexivity. Qed.

    (** A fiber of [γr]: [fr] at [n], otherwise the fiber of [γ]. *)
    Lemma fibers_r_inv m fm :
      fibers γr m = Some fm -> (m = n /\ fm = fr) \/ (m <> n /\ fibers γ m = Some fm).
    Proof.
      rewrite fibers_r; destruct (Nat.eqb_spec m n) as [->|]; [intros [= <-]; left; auto|right; auto].
    Qed.

    Lemma resolve_r ks : resolve Σ γr ks = resolve Σ γ ks.
    Proof.
      unfold γr; induction ks as [|k ks IH]; cbn [resolve]; [reflexivity|].
      rewrite (vis_recomp γ n f k Hn), IH; reflexivity.
    Qed.

    Lemma target_r m : m <> n -> target γr m = target γ m.
    Proof.
      intros Hne; unfold Calculus.target; rewrite fibers_r.
      destruct (Nat.eqb_spec m n); [contradiction|].
      destruct (fibers γ m); [|reflexivity]; rewrite resolve_r; reflexivity.
    Qed.

    Lemma kids_r acc : ReachPatient.Kids Σ γ acc -> ReachPatient.Kids Σ γr acc.
    Proof.
      intros KD m fm Hu Hm; apply fibers_r_inv in Hm as [(-> & ->)|(_ & Hm)];
        [exists None; exact Hl|exact (KD m fm Hu Hm)].
    Qed.

    Lemma pi_recomp : KTInv γ -> PI γ γ -> PI γr γr.
    Proof.
      intros K [T A L U].
      pose proof (ktinv_recomp N_eq_dec Σ xprog γ n f K Hn Hl Hp) as Kr.
      constructor; [exact (tg N_eq_dec Σ C_eq_dec xprog γr Kr)| | |].
      - intros y fy acc w Hy Hly; apply fibers_r_inv in Hy as [(-> & ->)|(Hne & Hy)];
          [cbn in Hly; rewrite Hl in Hly; discriminate|].
        change (target γr y = Some w); rewrite (target_r y Hne); exact (A y fy acc w Hy Hly).
      - intros y fy P acc w Hy Hly; apply fibers_r_inv in Hy as [(-> & ->)|(Hne & Hy)];
          [cbn in Hly; rewrite Hl in Hly; discriminate|].
        change (target γr y = Some w /\ ReachPatient.Kids Σ γr acc); rewrite (target_r y Hne).
        destruct (L y fy P acc w Hy Hly) as [H1 H2]; split; [exact H1|exact (kids_r acc H2)].
      - intros y fy acc w z Hy Hly; apply fibers_r_inv in Hy as [(-> & ->)|(Hne & Hy)];
          [cbn in Hly; rewrite Hl in Hly; discriminate|].
        destruct (U y fy acc w z Hy Hly) as [H1 H2]; split; [exact H1|exact (kids_r acc H2)].
    Qed.

    Lemma calm_recomp : ReachPatient.Calm Σ γ -> ReachPatient.Calm Σ γr.
    Proof.
      intros Cm y fy Hy; apply fibers_r_inv in Hy as [(-> & ->)|(_ & Hy)];
        [cbn; rewrite Hl; exact I|exact (Cm y fy Hy)].
    Qed.

    Lemma cands_r y : candidates γr y = candidates γ y.
    Proof.
      unfold γr, Scoped.candidates, names; change (next (recomp γ n f)) with (next γ).
      induction (seq 0 (next γ)) as [|a l IH]; cbn; [reflexivity|].
      rewrite (cand_recomp γ n f y a Hn), IH; reflexivity.
    Qed.

    Lemma unthreat_r y : Unthreat γ y -> Unthreat γr y.
    Proof.
      intros U m fm c Hm Hpd Hr Hx; rewrite cands_r.
      apply fibers_r_inv in Hm as [(-> & ->)|(_ & Hm)]; [|exact (U m fm c Hm Hpd Hr Hx)].
      exact (U n f c Hn Hpd Hr Hx).
    Qed.

    Lemma kprot_recomp : KProt γ -> KProt γr.
    Proof.
      intros KP m fm Hm Ha; apply fibers_r_inv in Hm as [(-> & ->)|(_ & Hm)];
        [unfold AL in Ha; cbn in Ha; rewrite Hl in Ha; contradiction|].
      destruct (KP m fm Hm Ha) as [Fr Gd]; split.
      - rewrite (fresh_same γ γr fm (fun y _ => select_recomp γ n f y Hn)); exact Fr.
      - intros y Hy; exact (unthreat_r y (Gd y Hy)).
    Qed.

    (** The chosen selection is current. *)
    Lemma fresh_r : all_selected γ (fbase f) = true -> fresh γr fr = true.
    Proof.
      intros Ha; rewrite (fresh_same γ γr fr (fun y _ => select_recomp γ n f y Hn)).
      unfold fr, Scoped.fresh; cbn [Calculus.comp base sel]; rewrite Ha.
      destruct (list_eq_dec _ _ _) as [_|Q]; [reflexivity|contradiction].
    Qed.

    Lemma guarded_r : Guarded γ f -> Guarded γr fr.
    Proof. intros Gd y Hy; exact (unthreat_r y (Gd y Hy)). Qed.
  End Recomp.

  (** ** Extended lifecycle steps under [KProt] *)

  Local Notation klab := (@Scoped.klab N Σ C xprog).
  Local Notation LabelC := (@Calculus.Label C).

  Lemma klab_lc (γ : State) x (ℓ : LabelC) :
    In ℓ (lifecycle_labels x) ->
    In (klab γ ℓ) (lifecycle_labels x) /\ (forall n, klab γ ℓ = LBegin n -> ℓ = LBegin n) /\
    (ℓ = LBegin x -> klab γ ℓ = LBegin x).
  Proof.
    intros Hin; cbn in Hin;
      repeat (destruct Hin as [<-|Hin]; [split; [cbn; tauto|split; [intros ? E; cbn in E; congruence|intros E; cbn; congruence]]|]);
      contradiction.
  Qed.

  (** No selection is stale, so the extended step is the core step,
      after choosing the selection at a root's [X-Begin]. *)
  Lemma kstep_cases (γ γ' : State) x (ℓ : LabelC) :
    KProt γ -> In ℓ (lifecycle_labels x) -> kstep γ ℓ = Some γ' ->
    (step γ (klab γ ℓ) = Some γ' /\ (ℓ = LBegin x -> forall f, fibers γ x = Some f -> fresh γ f = true)) \/
    (exists f, ℓ = LBegin x /\ fibers γ x = Some f /\ life f = Inactive Σ None /\ fparent f = None /\
       all_selected γ (fbase f) = true /\ step (recomp γ x f) (LBegin x) = Some γ').
  Proof.
    intros KP Hin H; cbn in Hin.
    repeat (destruct Hin as [<-|Hin];
            [cbn [Scoped.kstep] in H; cbn [Scoped.klab]|]); try contradiction.
    - destruct (fibers γ x) as [f|] eqn:Hf; [|discriminate].
      destruct (life f) as [[z|]| | |] eqn:Hl; try discriminate.
      destruct (fparent f) as [q|] eqn:Hp.
      + destruct (fresh γ f) eqn:Fr; [|discriminate].
        left; split; [exact H|intros _ f' Hf'; try rewrite Hf in Hf'; injection Hf' as <-; exact Fr].
      + destruct (all_selected γ (fbase f)) eqn:Ha; [|discriminate].
        right; exists f; repeat split; auto.
    - destruct (fibers γ x) as [f|] eqn:Hf; [|discriminate].
      destruct (fresh γ f); [left; split; [exact H|discriminate]|discriminate].
    - destruct (fibers γ x) as [f|] eqn:Hf; [|discriminate].
      destruct (fresh γ f) eqn:Fr; [left; split; [exact H|discriminate]|].
      destruct (life f) eqn:Hl; try discriminate.
      exfalso; assert (A : AL f) by (unfold AL; rewrite Hl; exact I).
      rewrite (proj1 (KP x f Hf A)) in Fr; discriminate.
    - destruct (fibers γ x) as [f|] eqn:Hf; [|discriminate].
      destruct (fresh γ f) eqn:Fr; [left; split; [exact H|discriminate]|].
      destruct (life f) eqn:Hl; try discriminate.
      exfalso; assert (A : AL f) by (unfold AL; rewrite Hl; exact I).
      rewrite (proj1 (KP x f Hf A)) in Fr; discriminate.
    - left; split; [exact H|discriminate].
    - left; split; [exact H|discriminate].
    - left; split; [exact H|discriminate].
    - left; split; [exact H|discriminate].
  Qed.

  (** No extended lifecycle step but [X-Begin] applies. *)
  Definition kDownStuck (γ : State) : Prop :=
    forall n (ℓ : LabelC), In ℓ (lifecycle_labels n) -> ℓ <> LBegin n -> kstep γ ℓ = None.

  Lemma kdown_fresh (γ : State) : kDownStuck γ -> forall m fm, fibers γ m = Some fm -> AL fm -> fresh γ fm = true.
  Proof.
    intros KD m fm Hm A; destruct (fresh γ fm) eqn:Fr; [reflexivity|exfalso].
    unfold AL in A; destruct (life fm) eqn:Hl; try contradiction.
    - assert (Hk : kstep γ (LDivert m) = None) by (apply (KD m); [cbn; tauto|discriminate]).
      cbn [Scoped.kstep] in Hk; rewrite Hm, Fr, Hl in Hk; discriminate.
    - assert (Hk : kstep γ (LLeave m) = None) by (apply (KD m); [cbn; tauto|discriminate]).
      cbn [Scoped.kstep] in Hk; rewrite Hm, Fr, Hl in Hk; discriminate.
  Qed.

  Lemma kdown_core (γ : State) : kDownStuck γ -> DownStuck kdec Σ (progG γ) γ.
  Proof.
    intros KD n ℓ Hin Hne.
    rewrite (step_G N_eq_dec Σ C_eq_dec xprog γ γ ℓ)
      by (intros m i E; subst ℓ; cbn in Hin; intuition discriminate).
    assert (KS : forall l : LabelC, In l (lifecycle_labels n) -> l <> LBegin n -> kstep γ l = None)
      by (intros l h e; exact (KD n l h e)).
    cbn in Hin; repeat (destruct Hin as [<-|Hin]); try contradiction; try (exfalso; exact (Hne eq_refl)).
    - destruct (fibers γ n) as [f|] eqn:Hf; [|cbn [Calculus.step]; rewrite Hf; reflexivity].
      destruct (fresh γ f) eqn:Fr.
      + specialize (KS (LStep n) ltac:(cbn; tauto) ltac:(discriminate)).
        cbn [Scoped.kstep] in KS; rewrite Hf, Fr in KS; exact KS.
      + cbn [Calculus.step]; rewrite Hf; destruct (life f) eqn:Hl; try reflexivity.
        exfalso; rewrite (kdown_fresh γ KD n f Hf ltac:(unfold AL; rewrite Hl; exact I)) in Fr; discriminate.
    - destruct (fibers γ n) as [f|] eqn:Hf; [|cbn [Calculus.step]; rewrite Hf; reflexivity].
      destruct (fresh γ f) eqn:Fr.
      + specialize (KS (LDivert n) ltac:(cbn; tauto) ltac:(discriminate)).
        cbn [Scoped.kstep] in KS; rewrite Hf, Fr in KS; exact KS.
      + cbn [Calculus.step]; rewrite Hf; destruct (life f) eqn:Hl; try reflexivity.
        exfalso; rewrite (kdown_fresh γ KD n f Hf ltac:(unfold AL; rewrite Hl; exact I)) in Fr; discriminate.
    - destruct (fibers γ n) as [f|] eqn:Hf; [|cbn [Calculus.step]; rewrite Hf; reflexivity].
      destruct (fresh γ f) eqn:Fr.
      + specialize (KS (LLeave n) ltac:(cbn; tauto) ltac:(discriminate)).
        cbn [Scoped.kstep] in KS; rewrite Hf, Fr in KS; exact KS.
      + cbn [Calculus.step]; rewrite Hf; destruct (life f) eqn:Hl; try reflexivity.
        exfalso; rewrite (kdown_fresh γ KD n f Hf ltac:(unfold AL; rewrite Hl; exact I)) in Fr; discriminate.
    - exact (KS (LUndo n) ltac:(cbn; tauto) ltac:(discriminate)).
    - exact (KS (LRetireChild n) ltac:(cbn; tauto) ltac:(discriminate)).
    - exact (KS (LUnloaded n) ltac:(cbn; tauto) ltac:(discriminate)).
    - exact (KS (LRemove n) ltac:(cbn; tauto) ltac:(discriminate)).
  Qed.

  (** ** One guarded patient step *)

  Definition KPI (γ : State) : Prop := KTInv γ /\ PI γ γ /\ KProt γ.

  Let HrS (γ : State) (K : KTInv γ) := HrG N_eq_dec Σ C_eq_dec xprog xrank Hrank γ (ki_spawn _ _ _ _ (proj1 K)).

  Lemma lc_begin x (ℓ : LabelC) n : In ℓ (lifecycle_labels x) -> ℓ = LBegin n -> n = x.
  Proof. intros Hin ->; cbn in Hin; intuition congruence. Qed.

  Lemma kpi_step (γ γ' : State) x (ℓ : LabelC) fx :
    KPI γ -> In ℓ (lifecycle_labels x) -> kstep γ ℓ = Some γ' -> fibers γ x = Some fx ->
    (ℓ = LBegin x -> ReachPatient.Calm Σ γ /\ Guarded γ fx) ->
    KPI γ' /\ (forall fx', fibers γ' x = Some fx' -> life fx' <> Inactive Σ None).
  Proof.
    intros (K & P & KP) Hin H Hx HB.
    pose proof (ktinv_step N_eq_dec Σ C_eq_dec xprog γ γ' ℓ K H) as K'.
    destruct (klab_lc γ x ℓ Hin) as (Hin' & Hb & _).
    destruct (kstep_cases γ γ' x ℓ KP Hin H) as [(Hs & Fr)|(f & -> & Hf & Hl & Hp & Ha & Hs)].
    - assert (HC : forall n, klab γ ℓ = LBegin n -> ReachPatient.Calm Σ γ).
      { intros n E; pose proof (Hb n E) as E'; pose proof (lc_begin x ℓ n Hin E') as ->.
        exact (proj1 (HB E')). }
      destruct (ReachPatient.pinv_step kdec Σ (progG γ) rank' (HrS γ K) γ γ' x (klab γ ℓ) fx P Hin'
                  (step_G_lc N_eq_dec Σ C_eq_dec xprog γ γ γ' _ Hs) Hx HC) as [P' NI].
      split; [|exact NI].
      split; [exact K'|split; [exact (pinv_move γ γ' K' P')|]].
      apply (kprot_core γ γ' x (klab γ ℓ) fx K P K' Hin' Hs Hx KP).
      intros E; pose proof (Hb x E) as E'; split; [exact (Fr E' fx Hx)|exact (proj2 (HB E'))].
    - rewrite Hx in Hf; injection Hf as <-.
      pose proof (ktinv_recomp N_eq_dec Σ xprog γ x fx K Hx Hl Hp) as Kr.
      pose proof (pi_recomp γ x fx Hx Hl Hp K P) as Pr.
      pose proof (kprot_recomp γ x fx Hx Hl KP) as KPr.
      destruct (HB eq_refl) as [Cm Gd].
      assert (Hin2 : In (@LBegin XC x) (lifecycle_labels x)) by (cbn; tauto).
      assert (Hxr := fibers_r γ x fx x); rewrite Nat.eqb_refl in Hxr.
      destruct (ReachPatient.pinv_step kdec Σ (progG (recomp γ x fx)) rank' (HrS _ Kr) _ γ' x (LBegin x) _ Pr Hin2
                  (step_G_lc N_eq_dec Σ C_eq_dec xprog _ _ γ' _ Hs) Hxr
                  (fun _ _ => calm_recomp γ x fx Hl Cm)) as [P' NI].
      split; [|exact NI].
      split; [exact K'|split; [exact (pinv_move _ γ' K' P')|]].
      apply (kprot_core _ γ' x (LBegin x) _ Kr Pr K' Hin2 Hs Hxr KPr).
      intros _; split; [exact (fresh_r γ x fx Hx Ha)|exact (guarded_r γ x fx Hx Gd)].
  Qed.

  Lemma kstep_present (γ γ' : State) x (ℓ : LabelC) :
    KPI γ -> In ℓ (lifecycle_labels x) -> kstep γ ℓ = Some γ' -> exists fx, fibers γ x = Some fx.
  Proof.
    intros (_ & _ & KP) Hin H.
    destruct (kstep_cases γ γ' x ℓ KP Hin H) as [(Hs & _)|(f & _ & Hf & _)]; [|exists f; exact Hf].
    exact (ReachPatient.lstep_present kdec Σ prog' γ γ' x _ (proj1 (klab_lc γ x ℓ Hin)) Hs).
  Qed.

  (** What a step at [x] does to another fiber. *)
  Lemma kother (γ γ' : State) x (ℓ : LabelC) fx y :
    KPI γ -> In ℓ (lifecycle_labels x) -> kstep γ ℓ = Some γ' -> fibers γ x = Some fx -> y <> x ->
    next γ <= next γ' /\
    (fibers γ' y = fibers γ y \/
     (exists fy, fibers γ y = Some fy /\ fibers γ' y = Some (mkFiber Σ (fcomp fy) (fparent fy) true (life fy))) \/
     (fibers γ y = None /\ y = next γ /\ exists f', fibers γ' y = Some f' /\ life f' = Inactive Σ None)).
  Proof.
    intros (K & P & KP) Hin H Hx Hne.
    destruct (klab_lc γ x ℓ Hin) as (Hin' & _).
    destruct (kstep_cases γ γ' x ℓ KP Hin H) as [(Hs & _)|(f & -> & Hf & Hl & Hp & _ & Hs)].
    - split; [exact (Dynamic.step_next kdec Σ prog' γ γ' _ Hs)|].
      destruct (ReachPatient.other_eff kdec Σ (progG γ) rank' (HrS γ K) γ γ' x (klab γ ℓ) fx y
                  (tg N_eq_dec Σ C_eq_dec xprog γ K) Hin' (step_G_lc N_eq_dec Σ C_eq_dec xprog γ γ γ' _ Hs) Hx Hne)
        as [E|[(fy & Hfy & E & _)|(E1 & E2 & E3)]]; [left; exact E|right; left; eauto|right; right; auto].
    - pose proof (ktinv_recomp N_eq_dec Σ xprog γ x f K Hf Hl Hp) as Kr.
      assert (Hin2 : In (@LBegin XC x) (lifecycle_labels x)) by (cbn; tauto).
      assert (Hxr := fibers_r γ x f x); rewrite Nat.eqb_refl in Hxr.
      assert (Ey : fibers (recomp γ x f) y = fibers γ y)
        by (rewrite fibers_r; destruct (Nat.eqb_spec y x); [contradiction|reflexivity]).
      split; [exact (Dynamic.step_next kdec Σ prog' _ γ' _ Hs)|].
      destruct (ReachPatient.other_eff kdec Σ (progG (recomp γ x f)) rank' (HrS _ Kr) _ γ' x (LBegin x) _ y
                  (tg N_eq_dec Σ C_eq_dec xprog _ Kr) Hin2 (step_G_lc N_eq_dec Σ C_eq_dec xprog _ _ γ' _ Hs) Hxr Hne)
        as [E|[(fy & Hfy & E & _)|(E1 & E2 & E3)]]; rewrite Ey in *;
        [left; exact E|right; left; eauto|right; right; auto].
  Qed.

  Lemma kbegin_inactive (γ γ' : State) n f :
    kstep γ (LBegin n) = Some γ' -> fibers γ n = Some f -> life f = Inactive Σ None.
  Proof.
    intros H Hf; cbn [Scoped.kstep] in H; rewrite Hf in H.
    destruct (life f) as [[z|]| | |]; try discriminate; reflexivity.
  Qed.

  (** ** Guarded patient runs *)

  (** [X-Begin n] waits until no other extended lifecycle step applies,
      and until [n] and every Active fiber are guarded. *)
  Definition KBeginOK (γ : State) (n : nat) : Prop :=
    kDownStuck γ /\
    forall m fm, fibers γ m = Some fm -> m = n \/ is_active Σ (life fm) = true -> Guarded γ fm.

  Inductive KPatient : State -> list LabelC -> Prop :=
  | kp_nil γ : KPatient γ []
  | kp_cons γ ℓ γ1 ls :
      kstep γ ℓ = Some γ1 -> (forall n, ℓ = LBegin n -> KBeginOK γ n) -> KPatient γ1 ls ->
      KPatient γ (ℓ :: ls).

  Definition KAvail (γ : State) (n : nat) : Prop := @ReachOnce.idle Key Σ XC γ n \/ next γ <= n.

  Lemma kbegin_calm (γ : State) n : KTInv γ -> KBeginOK γ n -> ReachPatient.PInv kdec Σ (progG γ) γ /\ ReachPatient.Calm Σ γ.
  Proof.
    intros K [KD _].
    exact (ReachPatient.stuck_pinv kdec Σ (progG γ) rank' Rb (HrS γ K) (fun c => Hbnd (base c)) γ
             (tg N_eq_dec Σ C_eq_dec xprog γ K) (kdown_core γ KD)).
  Qed.

  Lemma kp_count γ ls n :
    KPI γ -> KPatient γ ls -> ReachOnce.Lifecycle ls ->
    ReachOnce.begins n ls <= 1 /\ (ReachOnce.begins n ls = 1 -> KAvail γ n).
  Proof.
    intros U H; revert U; induction H as [γ|γ ℓ γa ls Hs HB H IH]; intros U Hl;
      [cbn; split; [lia|discriminate]|].
    destruct (Hl ℓ (or_introl eq_refl)) as [x Hin].
    destruct (kstep_present γ γa x ℓ U Hin Hs) as [fx Hfx].
    assert (HC : ℓ = LBegin x -> ReachPatient.Calm Σ γ /\ Guarded γ fx).
    { intros E; split; [exact (proj2 (kbegin_calm γ x (proj1 U) (HB x E)))|].
      exact (proj2 (HB x E) x fx Hfx (or_introl eq_refl)). }
    destruct (kpi_step γ γa x ℓ fx U Hin Hs Hfx HC) as [Ua Hnx].
    destruct (IH Ua (fun ℓ' H' => Hl ℓ' (or_intror H'))) as [IH1 IH2].
    pose proof (wf_names _ _ _ _ (ki_wf _ _ _ _ (proj1 (proj1 U))) x fx Hfx) as Hxl.
    assert (Hav : KAvail γa n -> KAvail γ n /\ n <> x).
    { intros [(f & Hf & Hlf)|Hge].
      - destruct (Nat.eq_dec n x) as [->|Hnx']; [exfalso; exact (Hnx f Hf Hlf)|].
        split; [|exact Hnx'].
        destruct (kother γ γa x ℓ fx n U Hin Hs Hfx Hnx') as (_ & [E|[(fy & Hfy & E)|(_ & En & _)]]).
        + left; exists f; rewrite <- E; auto.
        + left; exists fy; rewrite Hf in E; injection E as ->; auto.
        + right; lia.
      - destruct (kother γ γa x ℓ fx (next γ) U Hin Hs Hfx ltac:(lia)) as [Hn _].
        split; [right; lia|intros ->; lia]. }
    destruct ℓ as [c|m|m|m|m|m|m|m|m|m|m|m i|m]; cbn [ReachOnce.begins];
      try (split; [exact IH1|intros E; exact (proj1 (Hav (IH2 E)))]).
    destruct (Nat.eqb_spec m n) as [->|Hmn].
    - assert (x = n) as -> by (cbn in Hin; intuition congruence).
      pose proof (kbegin_inactive γ γa n fx Hs Hfx) as Hli.
      assert (Hz : ReachOnce.begins n ls = 0).
      { destruct (ReachOnce.begins n ls) as [|[|k]] eqn:E; [reflexivity| |lia].
        exfalso; destruct (Hav (IH2 eq_refl)) as [_ Hne]; exact (Hne eq_refl). }
      rewrite Hz; split; [lia|intros _; left; exists fx; auto].
    - cbn [Nat.add]; split; [exact IH1|intros E; exact (proj1 (Hav (IH2 E)))].
  Qed.

  (** L4 under hygienic keys: every guarded patient lifecycle run, from
      any state meeting [KTInv] (every reachable state does,
      [ScopedTerm.ktinv_reachable]), begins each fiber at most once. *)
  Theorem kreach_L4_patient γ ls n :
    KTInv γ -> KPatient γ ls -> ReachOnce.Lifecycle ls -> ReachOnce.begins n ls <= 1.
  Proof.
    intros K H; revert K; induction H as [γ|γ ℓ γa ls Hs HB H IH]; intros K Hl; [cbn; lia|].
    destruct ℓ as [c|m|m|m|m|m|m|m|m|m|m|m i|m];
      try (cbn [ReachOnce.begins]; apply (IH (ktinv_step N_eq_dec Σ C_eq_dec xprog γ γa _ K Hs));
           intros ℓ' H'; exact (Hl ℓ' (or_intror H'))).
    destruct (kbegin_calm γ m K (HB m eq_refl)) as [P Cm].
    destruct (HB m eq_refl) as [KD Gd].
    assert (KP : KProt γ).
    { intros m' fm Hm A; split; [exact (kdown_fresh γ KD m' fm Hm A)|].
      apply (Gd m' fm Hm); right.
      pose proof (Cm m' fm Hm) as Cf; unfold AL in A.
      destruct (life fm); try contradiction; reflexivity. }
    exact (proj1 (kp_count γ (LBegin m :: ls) n (conj K (conj P KP)) (kp_cons γ (LBegin m) γa ls Hs HB H) Hl)).
  Qed.
  (** ** Checking a run by computation

      When no component spawns, [KReach] is equality and the guards are
      decidable; [kpatient_b] checks a whole run. *)

  Definition pending_b (f : Fiber) : bool :=
    match life f with
    | Active _ _ _ | Inactive _ (Some _) | Unloading _ _ _ (Some _) => false
    | _ => true
    end.

  Definition unthreat_b (γ : State) (y : N) : bool :=
    forallb (fun m => match fibers γ m with
                      | Some fm =>
                          if pending_b fm && nmem y (xexports Σ (xprog (fbase fm)))
                          then existsb (fun c => Nat.ltb (xprio Σ (xprog (fbase fm)) y) (snd c)) (candidates γ y)
                          else true
                      | None => true
                      end) (names Σ γ).

  Definition guard_b (γ : State) (f : Fiber) : bool := forallb (unthreat_b γ) (globals (fbase f)).

  Definition kdown_b (γ : State) : bool :=
    forallb (fun n => forallb (fun ℓ : LabelC => match kstep γ ℓ with None => true | Some _ => false end)
                              [LStep n; LDivert n; LLeave n; LUndo n; LRetireChild n; LUnloaded n; LRemove n])
            (names Σ γ).

  Definition kbegin_b (γ : State) (n : nat) : bool :=
    kdown_b γ &&
    forallb (fun m => match fibers γ m with
                      | Some fm => if Nat.eqb m n || is_active Σ (life fm) then guard_b γ fm else true
                      | None => true
                      end) (names Σ γ).

  Fixpoint kpatient_b (γ : State) (ls : list LabelC) : bool :=
    match ls with
    | [] => true
    | ℓ :: ls' =>
        match kstep γ ℓ with
        | Some γ1 => (match ℓ with LBegin n => kbegin_b γ n | _ => true end) && kpatient_b γ1 ls'
        | None => false
        end
    end.

  Section Check.
    Hypothesis NoSpawn : forall c c', KSpawns Σ xprog c c' -> False.

    Lemma kreach_eq c c' : KReach c c' -> c = c'.
    Proof.
      induction 1 as [c c' H| |c1 c2 c3 _ IH1 _ IH2];
        [exfalso; exact (NoSpawn c c' H)|reflexivity|congruence].
    Qed.

    Lemma in_names (γ : State) m fm : WF kdec Σ prog' γ -> fibers γ m = Some fm -> In m (names Σ γ).
    Proof. intros W Hm; apply in_seq; pose proof (wf_names _ _ _ _ W m fm Hm); lia. Qed.

    Lemma unthreat_b_sound (γ : State) y : WF kdec Σ prog' γ -> unthreat_b γ y = true -> Unthreat γ y.
    Proof.
      intros W B m fm c Hm Hp Hr Hx; apply kreach_eq in Hr; subst c.
      unfold unthreat_b in B; rewrite forallb_forall in B.
      specialize (B m (in_names γ m fm W Hm)); rewrite Hm in B.
      assert (Pb : pending_b fm = true) by (unfold Pending, pending_b in *; destruct (life fm) as [[e|]|P acc w|acc w|acc w [e|]]; first [reflexivity|contradiction]).
      rewrite Pb, Hx in B; cbn in B.
      apply existsb_exists in B as ((s, p) & Hc & Hlt); apply Nat.ltb_lt in Hlt.
      exists s, p; split; [exact Hc|exact Hlt].
    Qed.

    Lemma kdown_b_sound (γ : State) : WF kdec Σ prog' γ -> kdown_b γ = true -> kDownStuck γ.
    Proof.
      intros W B n ℓ Hin Hne.
      destruct (fibers γ n) as [f|] eqn:Hf.
      - unfold kdown_b in B; rewrite forallb_forall in B.
        specialize (B n (in_names γ n f W Hf)); rewrite forallb_forall in B.
        assert (Hl : In ℓ [LStep n; LDivert n; LLeave n; LUndo n; LRetireChild n; LUnloaded n; LRemove n])
          by (cbn in Hin |- *; intuition congruence).
        specialize (B ℓ Hl); destruct (kstep γ ℓ); [discriminate|reflexivity].
      - cbn in Hin; repeat (destruct Hin as [<-|Hin]); try contradiction;
          cbn [Scoped.kstep Scoped.klab]; rewrite ?Hf; try reflexivity;
          apply (step_absent kdec Σ prog' γ n _ Hf); cbn; tauto.
    Qed.

    Lemma kbegin_b_sound (γ : State) n : WF kdec Σ prog' γ -> kbegin_b γ n = true -> KBeginOK γ n.
    Proof.
      intros W B; apply andb_true_iff in B as [B1 B2]; split; [exact (kdown_b_sound γ W B1)|].
      intros m fm Hm Hor; rewrite forallb_forall in B2.
      specialize (B2 m (in_names γ m fm W Hm)); rewrite Hm in B2.
      assert (Ht : (Nat.eqb m n || is_active Σ (life fm)) = true)
        by (destruct Hor as [ -> | -> ]; [rewrite Nat.eqb_refl|rewrite orb_true_r]; reflexivity).
      rewrite Ht in B2; unfold guard_b in B2; rewrite forallb_forall in B2.
      intros y Hy; exact (unthreat_b_sound γ y W (B2 y Hy)).
    Qed.

    Lemma kpatient_b_sound (γ : State) ls : WF kdec Σ prog' γ -> kpatient_b γ ls = true -> KPatient γ ls.
    Proof.
      revert γ; induction ls as [|ℓ ls IH]; intros γ W B; [constructor|].
      cbn [kpatient_b] in B; destruct (kstep γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      apply andb_true_iff in B as [B1 B2].
      apply (kp_cons γ ℓ γ1 ls Hs); [|exact (IH γ1 (kpreservation N_eq_dec Σ xprog γ γ1 ℓ W Hs) B2)].
      intros n ->; exact (kbegin_b_sound γ n W B1).
    Qed.
  End Check.
End KeysPatient.

(** ** The counterexamples, and a guarded run (by computation)

    Four roots: [P] (0) exports [z]; [H] (1) depends on [z] and exports
    [svc] with priority 1; [L] (2) exports [svc] with priority 0; [D] (3)
    depends on [svc]. From the settled state, where [D] selected [H],
    restart [P]: [H] and [D] go down with it. *)
Module Counter.
  Import Examples.

  Definition z : nat := 2.

  Definition xprogR (c : nat) : @XComponent nat ΣR nat :=
    match c with
    | 0 => @mkX nat ΣR nat [] [] [z] (fun _ => 0) (provide z PDone) [] 0
    | 1 => @mkX nat ΣR nat [@Global nat z] [] [svc] (fun _ => 1) (provide svc PDone) [] 1
    | 2 => @mkX nat ΣR nat [] [] [svc] (fun _ => 0) (provide svc PDone) [] 2
    | _ => @mkX nat ΣR nat [@Global nat svc] [] [] (fun _ => 0) PDone [] 3
    end.

  Local Notation XS := (@State (Key (N := nat)) ΣR (XC (N := nat) (C := nat))).
  Definition kr := krun Nat.eq_dec ΣR xprogR.
  Definition ks := kstep Nat.eq_dec ΣR xprogR.

  Definition kquiet_b (γ : XS) : bool :=
    forallb (fun n => forallb (fun ℓ => match ks γ ℓ with None => true | Some _ => false end)
                              (@lifecycle_labels nat n)) (names ΣR γ).

  (** Patience alone: [X-Begin] only where nothing else moves. *)
  Fixpoint patient_b (γ : XS) (ls : list (@Label nat)) : bool :=
    match ls with
    | [] => true
    | ℓ :: ls' =>
        match ks γ ℓ with
        | Some γ1 => (match ℓ with LBegin _ => kdown_b Nat.eq_dec ΣR xprogR γ | _ => true end) && patient_b γ1 ls'
        | None => false
        end
    end.

  (** EDSL's first fix (rt.js [providersFirst]): a root waits while an
      exporter of one of its names, with a priority above every present
      candidate, is idle and has a target. *)
  Definition rt_ok (γ : XS) (n : nat) : bool :=
    match fibers ΣR γ n with
    | Some f =>
        match Calculus.parent ΣR f with
        | Some _ => true
        | None =>
            forallb (fun y =>
              let top := topf (candidates Nat.eq_dec ΣR xprogR γ y) in
              forallb (fun m =>
                match fibers ΣR γ m with
                | Some fm =>
                    let c := base (Calculus.comp ΣR fm) in
                    match life ΣR fm with
                    | Inactive _ None =>
                        if negb (Nat.eqb m n) && negb (Calculus.disposed ΣR fm) &&
                           nmem Nat.eq_dec y (xexports ΣR (xprogR c)) && Nat.ltb top (xprio ΣR (xprogR c) y)
                        then match target ΣR (prog' Nat.eq_dec ΣR xprogR) γ m with None => true | Some _ => false end
                        else true
                    | _ => true
                    end
                | None => true
                end) (names ΣR γ))
              (globals ΣR xprogR (base (Calculus.comp ΣR f)))
        end
    | None => true
    end.

  Fixpoint rt_b (γ : XS) (ls : list (@Label nat)) : bool :=
    match ls with
    | [] => true
    | ℓ :: ls' =>
        match ks γ ℓ with
        | Some γ1 => (match ℓ with LBegin n => rt_ok γ n | _ => true end) && rt_b γ1 ls'
        | None => false
        end
    end.

  Definition settled :=
    kr S0 [OInsert 0; OInsert 1; OInsert 2; OInsert 3;
           LBegin 0; LStep 0; LStep 0; LBegin 1; LStep 1; LStep 1;
           LBegin 2; LStep 2; LStep 2; LBegin 3; LStep 3].

  Example settled_quiet :
    match settled with Some γ => map (tag γ) [0; 1; 2; 3] = [Some 2; Some 2; Some 2; Some 2] /\ kquiet_b γ = true
                     | None => False end.
  Proof. vm_compute; split; reflexivity. Qed.

  Definition restarted : option XS := match settled with Some γ => ks γ (ORestart 0) | None => None end.

  Definition down : list (@Label nat) := [LLeave 1; LLeave 3; LUnloaded 3; LUndo 1; LUnloaded 1; LUndo 0; LUnloaded 0].

  (** [D] begins before [P]: it selects [L], and when [H] is back its
      selection is stale. *)
  Definition twice : list (@Label nat) :=
    down ++ [LBegin 3; LStep 3; LBegin 0; LStep 0; LStep 0; LBegin 1; LStep 1; LStep 1;
             LLeave 3; LUnloaded 3; LBegin 3; LStep 3].

  Example twice_patient :
    match restarted with
    | Some γ => patient_b γ twice = true /\ rt_b γ twice = true /\
                ReachOnce.begins 3 twice = 2 /\
                match kr γ twice with Some γ' => kquiet_b γ' = true | None => False end
    | None => False
    end.
  Proof. vm_compute; repeat split; reflexivity. Qed.

  (** [KPatient] refuses the first [X-Begin 3]: [H] is pending and
      exports [svc] above the only candidate [L]. *)
  Example twice_refused :
    match restarted with
    | Some γ => match kr γ down with Some γd => kbegin_b Nat.eq_dec ΣR xprogR γd 3 = false | None => False end
    | None => False
    end.
  Proof. vm_compute; reflexivity. Qed.

  (** The guarded run: [P], then [H], then [D], once each. *)
  Definition guarded : list (@Label nat) :=
    down ++ [LBegin 0; LStep 0; LStep 0; LBegin 1; LStep 1; LStep 1; LBegin 3; LStep 3].

  Example guarded_run :
    match restarted with
    | Some γ => kpatient_b Nat.eq_dec ΣR xprogR γ guarded = true /\
                match kr γ guarded with
                | Some γ' => map (tag γ') [0; 1; 2; 3] = [Some 2; Some 2; Some 2; Some 2] /\ kquiet_b γ' = true
                | None => False
                end
    | None => False
    end.
  Proof. vm_compute; repeat split; reflexivity. Qed.

  Lemma no_spawn c c' : KSpawns ΣR xprogR c c' -> False.
  Proof.
    intros [H|H]; destruct c as [|[|[|c]]]; cbn in H; try contradiction;
      repeat match goal with H : SpawnIn _ _ _ |- _ => inversion H; subst; clear H end.
  Qed.
  Definition rankR (c : nat) : nat := match c with 0 => 0 | 1 => 1 | 2 => 0 | _ => 2 end.

  Lemma rankR_ok c c' : KAbove ΣR xprogR c c' -> rankR c < rankR c'.
  Proof.
    intros [(y & Hp & Hd)|Hs]; [|exfalso; exact (no_spawn c c' Hs)].
    destruct c as [|[|[|c]]]; destruct c' as [|[|[|c']]]; cbn in Hp, Hd; unfold z, svc in *;
      intuition (subst; first [discriminate | cbn; lia]).
  Qed.

  Lemma rankR_bnd c : rankR c <= 2.
  Proof. destruct c as [|[|[|c]]]; cbn; lia. Qed.

  (** The guarded run meets every hypothesis of [kreach_L4_patient]. *)
  Theorem guarded_once :
    exists γ, restarted = Some γ /\ KPatient Nat.eq_dec ΣR xprogR γ guarded /\
              forall n, ReachOnce.begins n guarded <= 1.
  Proof.
    destruct restarted as [γ|] eqn:E; [|vm_compute in E; discriminate].
    assert (R : KReachable Nat.eq_dec ΣR xprogR γ).
    { exists [OInsert 0; OInsert 1; OInsert 2; OInsert 3;
              LBegin 0; LStep 0; LStep 0; LBegin 1; LStep 1; LStep 1;
              LBegin 2; LStep 2; LStep 2; LBegin 3; LStep 3; ORestart 0].
      rewrite <- E; vm_compute; reflexivity. }
    pose proof guarded_run as G; rewrite E in G; destruct G as [B _].
    assert (KP : KPatient Nat.eq_dec ΣR xprogR γ guarded)
      by exact (kpatient_b_sound Nat.eq_dec ΣR xprogR no_spawn γ guarded
                  (kwf_reachable Nat.eq_dec ΣR xprogR γ R) B).
    exists γ; split; [reflexivity|split; [exact KP|]].
    intros n; apply (kreach_L4_patient Nat.eq_dec ΣR Nat.eq_dec xprogR rankR 2 rankR_ok rankR_bnd γ guarded n
                       (ktinv_reachable Nat.eq_dec ΣR Nat.eq_dec xprogR γ R) KP).
    intros ℓ H; cbn in H; repeat (destruct H as [<-|H]; [eexists; cbn; tauto|]); contradiction.
  Qed.
End Counter.
