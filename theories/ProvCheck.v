(** * Checking what a program provides (research topic 1)

    [Summary.TotalProv] asks of every component that each path of its
    program reaching [Done] provide every key it may provide. Two more
    failures a component can cause by itself are left to it: providing a
    key twice or one it does not declare ([EConflict]), and operating on
    one of its own keys before providing it ([EUnresolved]). This file
    replaces the three by one syntactic judgement on programs, checked
    per component, and proves what the check buys
    (research/session-types.md topic B, research/effects-coeffects.md
    topic A):

    - [ProvOK d p S P]: [S] lists the keys already provided; an operation
      is on a declared dependency or on a key already provided; a provide
      is of a declared key not yet provided; [Done] is reached only once
      every declared key is provided;
    - [provok_total]: a table whose programs pass the check meets
      [TotalProv], so the summary theorem's confluence tier holds with the
      hypothesis replaced by the check ([summary_confluence_checked],
      [summary_static_checked]);
    - [provinv_reachable]: along every execution, the rest of each Loading
      fiber's program passes the check against the keys its accumulator has
      provided;
    - [checked_no_self_fail]: so, at every reachable state, a load step
      fails with [EConflict] only at a spawn (whose conflict is with
      another fiber and depends on the schedule), and with [EUnresolved]
      only at an operation on a declared dependency once the fiber's
      target has moved off the view it committed to: an inertial step, not
      a fault of the program.

    The EDSL analyzer runs the same check on the finite unfolding of a
    component's program (edsl/racket/sym.rkt); here the judgement
    quantifies over every operation outcome. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Progress
  Confluence SpawnConf Dynamic Compose Summary.
Import ListNotations.

Section ProvCheck.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation Prog := (@Prog K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation target := (target Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation fdeps := (fdeps Σ prog).
  Local Notation fprovs := (fprovs Σ prog).

  (** ** The judgement *)
  Inductive ProvOK (d p : list K) : list K -> Prog -> Prop :=
  | pok_done S : (forall k, In k p -> In k S) -> ProvOK d p S PDone
  | pok_fail S : ProvOK d p S PFail
  | pok_op S k a κ :
      In k d \/ In k S -> (forall o, ProvOK d p S (κ o)) -> ProvOK d p S (POp k a κ)
  | pok_prov S k s P :
      In k p -> ~ In k S -> ProvOK d p (k :: S) P -> ProvOK d p S (PProvide k s P)
  | pok_spawn S c P : ProvOK d p S P -> ProvOK d p S (PSpawn c P).

  (** Every component's program passes, starting with nothing provided. *)
  Definition Checked : Prop := forall c, ProvOK (cdeps c) (cprovs c) [] (cbody c).

  (** ** The check gives [TotalProv] *)
  Lemma provok_adp d p S P :
    ProvOK d p S P -> forall k, In k p -> ~ In k S -> AllDoneProv Σ k P.
  Proof.
    induction 1 as [S Hp|S|S k a κ _ _ IH|S k s P Hk HS _ IH|S c P _ IH]; intros k' Hk' HS'.
    - exfalso; exact (HS' (Hp k' Hk')).
    - apply adp_fail.
    - apply adp_op; intros o; exact (IH o k' Hk' HS').
    - destruct (K_eq_dec k' k) as [->|Hne]; [apply adp_here|].
      apply adp_prov, IH; [exact Hk'|]; intros [E|E]; [congruence | exact (HS' E)].
    - apply adp_spawn, IH; assumption.
  Qed.

  Theorem provok_total : Checked -> TotalProv Σ prog.
  Proof. intros H c k Hk; exact (provok_adp _ _ _ _ (H c) k Hk (fun E => E)). Qed.

  (** ** Keys an accumulator has provided *)
  Fixpoint provkeys (acc : list Undo) : list K :=
    match acc with
    | [] => []
    | UProv _ k _ :: acc' => k :: provkeys acc'
    | _ :: acc' => provkeys acc'
    end.

  Lemma provkeys_In k acc : In k (provkeys acc) -> exists p, In (UProv Σ k p) acc.
  Proof.
    induction acc as [|[k' p' t g|k' p'|m] acc IH]; cbn; [intros []| | |].
    - intros H; destruct (IH H) as [p Hp]; eauto.
    - intros [<-|H]; [exists p'; auto|]; destruct (IH H) as [p Hp]; eauto.
    - intros H; destruct (IH H) as [p Hp]; eauto.
  Qed.

  Lemma In_provkeys k p acc : In (UProv Σ k p) acc -> In k (provkeys acc).
  Proof.
    induction acc as [|[k' p' t g|k' p'|m] acc IH]; cbn; [intros []| | |];
      intros [E|H]; try discriminate; auto.
    injection E as -> ->; left; reflexivity.
  Qed.

  (** ** The invariant *)
  Definition ProvInv (γ : State) : Prop :=
    forall n f P acc w, fibers γ n = Some f -> life f = Loading Σ P acc w ->
      ProvOK (fdeps f) (fprovs f) (provkeys acc) P.

  Lemma provinv_init : ProvInv (@init K Σ C).
  Proof. intros n f P acc w H; discriminate. Qed.

  Lemma fibers_at (γ : State) n f l f' :
    fibers (set_life Σ γ n f l) n = Some f' ->
    f' = mkFiber Σ (fcomp f) (Calculus.parent Σ f) (Calculus.disposed Σ f) l.
  Proof. rewrite fibers_set_life, Nat.eqb_refl; intros [= <-]; reflexivity. Qed.

  (** A load step keeps the check on what remains. *)
  Lemma load_step_provok (γ : State) n f P acc w :
    ProvOK (fdeps f) (fprovs f) (provkeys acc) P ->
    forall f' P' acc' w', fibers (load_step K_eq_dec Σ prog γ n f P acc w) n = Some f' ->
      life f' = Loading Σ P' acc' w' -> ProvOK (fdeps f) (fprovs f) (provkeys acc') P'.
  Proof.
    intros HP f' P' acc' w' H Hl.
    destruct P as [| |k a κ|k s P0|c P0]; cbn [load_step] in H;
      repeat (match type of H with context [match ?x with _ => _ end] => destruct x end);
      apply fibers_at in H; subst f'; cbn in Hl; try discriminate;
      injection Hl as <- <- <-; inversion HP; subst; cbn; auto.
  Qed.

  (** Where a Loading fiber comes from. *)
  Lemma loading_origin (γ γ' : State) ℓ m fm' P' acc' w' :
    WF γ -> step γ ℓ = Some γ' -> fibers γ' m = Some fm' -> life fm' = Loading Σ P' acc' w' ->
    exists fm, fibers γ m = Some fm /\ fcomp fm' = fcomp fm /\
      (life fm' = life fm \/
       (P' = cbody (fcomp fm) /\ acc' = [] /\ ℓ = LBegin m /\ target γ m = Some w') \/
       (exists P acc w, life fm = Loading Σ P acc w /\
                        γ' = load_step K_eq_dec Σ prog γ m fm P acc w)).
  Proof.
    intros W H Hm' Hl'.
    destruct (fibers γ m) as [fm|] eqn:Hm.
    2: { destruct (new_fiber K_eq_dec Σ prog γ γ' ℓ m fm' W H Hm Hm') as [_ E]; congruence. }
    exists fm; split; [reflexivity|].
    destruct (fiber_step K_eq_dec Σ prog γ γ' ℓ m fm fm' W H Hm Hm') as [Hc _].
    split; [exact Hc|].
    (* A fiber other than the one a rule rewrites keeps its life. *)
    assert (Keep : forall γ1 n f l, fibers γ1 m = fibers γ m -> m <> n ->
              fibers (set_life Σ γ1 n f l) m = Some fm' -> life fm' = life fm).
    { intros γ1 n f l E Hne H1; rewrite fibers_set_life in H1.
      destruct (Nat.eqb_spec m n); [contradiction|]; rewrite E, Hm in H1; congruence. }
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [step] in H.
    - destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      cbn in Hm'; unfold fupd in Hm'.
      destruct (Nat.eqb_spec m (next Σ γ)) as [->|_].
      + pose proof (wf_names K_eq_dec Σ prog γ W _ _ Hm); lia.
      + left; congruence.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; injection H as <-.
      apply fibers_set_fiber_inv in Hm' as [[-> ->]|[_ H1]]; left; [cbn; congruence | congruence].
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [[z|]| | |]; try discriminate; injection H as <-.
      destruct (Nat.eqb_spec m n) as [->|Hne].
      + apply fibers_at in Hm'; subst fm'; discriminate.
      + left; exact (Keep γ n f _ eq_refl Hne Hm').
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [[z|]| | |] eqn:Hl; try discriminate.
      destruct (target γ n) as [w0|] eqn:Ht0; [|discriminate]; injection H as <-.
      destruct (Nat.eqb_spec m n) as [->|Hne].
      + apply fibers_at in Hm'; subst fm'; cbn in Hl' |- *.
        injection Hl' as <- <- <-; rewrite Hn in Hm; injection Hm as <-; right; left; auto.
      + left; exact (Keep γ n f _ eq_refl Hne Hm').
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (may_step K_eq_dec Σ prog γ n P w); [|discriminate]; injection H as <-.
      destruct (Nat.eqb_spec m n) as [->|Hne].
      + rewrite Hn in Hm; injection Hm as <-; right; right; exists P, acc, w; auto.
      + destruct (load_step_shape K_eq_dec Σ prog γ n f P acc w W Hn Hl)
          as (γ1 & l & E & [Hk _] & _).
        rewrite E in Hm'; rewrite fibers_set_life in Hm'.
        destruct (Nat.eqb_spec m n); [contradiction|].
        rewrite (Hk m fm Hm) in Hm'; left; congruence.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [|P acc w| |]; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ n w); [discriminate|]; injection H as <-.
      destruct (Nat.eqb_spec m n) as [->|Hne].
      + apply fibers_at in Hm'; subst fm'; discriminate.
      + left; exact (Keep γ n f _ eq_refl Hne Hm').
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [| |acc w|]; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ n w); [discriminate|]; injection H as <-.
      destruct (Nat.eqb_spec m n) as [->|Hne].
      + apply fibers_at in Hm'; subst fm'; discriminate.
      + left; exact (Keep γ n f _ eq_refl Hne Hm').
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [| | |[|u acc] w z]; try discriminate.
      unheld H.
      destruct (undo_step_shape K_eq_dec Σ γ γ' n f u acc w z H) as (γ1 & -> & E).
      destruct (Nat.eqb_spec m n) as [->|Hne].
      + apply fibers_at in Hm'; subst fm'; discriminate.
      + left; exact (Keep γ1 n f _ (f_equal (fun F => F m) E) Hne Hm').
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [| | |[|[k p t g|k p|m0] acc] w z]; try discriminate.
      destruct (fibers γ m0) as [g|] eqn:Hg; [|discriminate].
      unheld H; destruct (Calculus.disposed Σ g); [discriminate|]; injection H as <-.
      apply fibers_set_fiber_inv in Hm' as [[-> ->]|[_ H1]]; left; [cbn; congruence | congruence].
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [| | |[|u acc] w z]; try discriminate; injection H as <-.
      destruct (Nat.eqb_spec m n) as [->|Hne].
      + apply fibers_at in Hm'; subst fm'; discriminate.
      + left; exact (Keep γ n f _ eq_refl Hne Hm').
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [z| | |]; try discriminate.
      destruct (Calculus.disposed Σ f && negb (has_child Σ γ n)); [|discriminate]; injection H as <-.
      cbn in Hm'; unfold fupd in Hm'.
      destruct (Nat.eqb_spec m n); [discriminate | left; congruence].
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [| |acc w|]; try discriminate.
      destruct (nth_error (reacts Σ (prog (fcomp f))) i) as [c|]; [|discriminate].
      destruct (Calculus.disposed Σ f || conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      destruct (Nat.eqb_spec m n) as [->|Hne].
      + apply fibers_at in Hm'; subst fm'; discriminate.
      + rewrite fibers_set_life in Hm'; destruct (Nat.eqb_spec m n); [contradiction|].
        cbn in Hm'; unfold fupd in Hm'.
        destruct (Nat.eqb_spec m (next Σ γ)) as [->|_].
        * pose proof (wf_names K_eq_dec Σ prog γ W _ _ Hm); lia.
        * left; congruence.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (Calculus.disposed Σ f); [discriminate|].
      destruct (life f) as [|P acc w|acc w|]; try discriminate; injection H as <-;
        (destruct (Nat.eqb_spec m n) as [->|Hne];
         [apply fibers_at in Hm'; subst fm'; discriminate
         | left; exact (Keep γ n f _ eq_refl Hne Hm')]).
  Qed.

  Theorem provinv_step (γ γ' : State) ℓ :
    Checked -> WF γ -> ProvInv γ -> step γ ℓ = Some γ' -> ProvInv γ'.
  Proof.
    intros Ck W PI H m fm' P' acc' w' Hm' Hl'.
    destruct (loading_origin γ γ' ℓ m fm' P' acc' w' W H Hm' Hl')
      as (fm & Hm & Hc & [E|[(-> & -> & _ & _)|(P & acc & w & Hl & ->)]]).
    - rewrite Hl' in E; unfold fdeps, fprovs, Preservation.fdeps, Preservation.fprovs; rewrite Hc.
      exact (PI m fm P' acc' w' Hm (eq_sym E)).
    - unfold fdeps, fprovs, Preservation.fdeps, Preservation.fprovs; rewrite Hc; exact (Ck _).
    - unfold fdeps, fprovs, Preservation.fdeps, Preservation.fprovs; rewrite Hc.
      exact (load_step_provok γ m fm P acc w (PI m fm P acc w Hm Hl) fm' P' acc' w' Hm' Hl').
  Qed.

  Theorem provinv_reachable (γ : State) ls :
    Checked -> run_labels K_eq_dec Σ prog (@init K Σ C) ls = Some γ -> ProvInv γ.
  Proof.
    intros Ck.
    assert (G : forall γ0, WF γ0 -> ProvInv γ0 ->
              run_labels K_eq_dec Σ prog γ0 ls = Some γ -> ProvInv γ).
    { induction ls as [|ℓ ls IH]; intros γ0 W PI H; cbn in H; [injection H as <-; exact PI|].
      destruct (step γ0 ℓ) as [γ1|] eqn:Hs; [|discriminate].
      exact (IH γ1 (preservation K_eq_dec Σ prog γ0 γ1 ℓ W Hs)
                (provinv_step γ0 γ1 ℓ Ck W PI Hs) H). }
    exact (G _ (wf_init K_eq_dec Σ prog) provinv_init).
  Qed.

  (** ** No failure the program causes itself *)
  Lemma kmem_true k ks : In k ks -> kmem K_eq_dec k ks = true.
  Proof.
    intros H; unfold kmem; apply existsb_exists; exists k; split; [exact H|].
    unfold keqb; destruct (K_eq_dec k k); congruence.
  Qed.

  Lemma overlaps_true k ks1 ks2 : In k ks1 -> In k ks2 -> overlaps K_eq_dec ks1 ks2 = true.
  Proof.
    intros H1 H2; unfold overlaps; apply existsb_exists; exists k; split; [exact H1|].
    exact (kmem_true k ks2 H2).
  Qed.

  Lemma lookup_view_In k (w : @View K) p : lookup_view K_eq_dec k w = Some p -> In (k, p) w.
  Proof.
    induction w as [|[k' p'] w IH]; cbn; [discriminate|].
    unfold keqb; destruct (K_eq_dec k k') as [->|_]; [intros [= ->]; left; reflexivity|].
    intros H; right; exact (IH H).
  Qed.

  Lemma lookup_resolved (γ : State) k (w : @View K) :
    In k (map fst w) -> (forall k p, In (k, p) w -> visible Σ γ k = Some p) ->
    exists p b, lookup_view K_eq_dec k w = Some p /\ binds γ k = Some b /\ pid b = p.
  Proof.
    induction w as [|[k' p'] w IH]; intros Hin Hvis; [destruct Hin|].
    cbn; unfold keqb; destruct (K_eq_dec k k') as [->|Hne].
    - destruct (visible_spec Σ γ k' p' (Hvis k' p' (or_introl eq_refl))) as (b & _ & Hb & Hp & _).
      exists p', b; auto.
    - destruct Hin as [E|Hin]; [cbn in E; congruence|].
      apply IH; [exact Hin|]; intros k1 p1 H1; apply Hvis; right; exact H1.
  Qed.

  (** A Loading fiber whose program passes the check fails with
      [EConflict] only at a spawn, and with [EUnresolved] only at an
      operation on a declared dependency, after its target has moved off
      the committed view. *)
  Theorem provok_no_self_fail (γ : State) n f P acc w :
    WF γ -> fibers γ n = Some f -> life f = Loading Σ P acc w ->
    ProvOK (fdeps f) (fprovs f) (provkeys acc) P ->
    forall f' acc' w' z, fibers (load_step K_eq_dec Σ prog γ n f P acc w) n = Some f' ->
      life f' = Unloading Σ acc' w' (Some z) ->
      (z = EConflict -> exists c P0, P = PSpawn c P0) /\
      (z = EUnresolved -> exists k a κ, P = POp k a κ /\ In k (fdeps f) /\ target γ n <> Some w).
  Proof.
    intros W Hn Hl HP f' acc' w' z H Hl'.
    (* Close a branch where the fiber does not fail, or fails otherwise. *)
    assert (Other : forall z0, z0 <> EConflict -> z0 <> EUnresolved -> z0 = z ->
              (z = EConflict -> exists c P0, P = PSpawn c P0) /\
              (z = EUnresolved -> exists k a κ, P = POp k a κ /\ In k (fdeps f) /\ target γ n <> Some w)).
    { intros z0 H1 H2 <-; split; intros E; contradiction. }
    destruct P as [| |k a κ|k s P0|c P0]; cbn [load_step] in H.
    - apply fibers_at in H; subst f'; discriminate.
    - apply fibers_at in H; subst f'; cbn in Hl'; injection Hl' as _ _ E.
      apply (Other EUser); [discriminate | discriminate | exact E].
    - inversion HP as [| |S0 k0 a0 κ0 Hk Hκ| |]; subst.
      destruct (kmem K_eq_dec k (deps Σ (prog (fcomp f)))) eqn:Hd.
      + (* a declared dependency: it resolves while the target is the view *)
        assert (Res : target γ n = Some w ->
                  exists p b, lookup_view K_eq_dec k w = Some p /\ binds γ k = Some b /\ pid b = p).
        { intros Ht.
          destruct (resolve_spec Σ γ _ w (target_spec Σ prog γ n f w Hn Ht)) as [Hkeys Hvis].
          assert (Hin : In k (map fst w)).
          { unfold Preservation.fdeps in Hkeys; rewrite Hkeys; exact (kmem_In K_eq_dec k _ Hd). }
          exact (lookup_resolved γ k w Hin Hvis). }
        split; [intros ->|intros ->].
        * destruct (lookup_view K_eq_dec k w) as [p|]; [destruct (binds γ k) as [b|]; [destruct (Nat.eqb (pid b) p)|]|];
            try (destruct (run a (next Σ γ) (bst Σ b)) as [[[s' g] o]|]);
            apply fibers_at in H; subst f'; cbn in Hl'; try discriminate;
            injection Hl' as _ _ E; discriminate.
        * exists k, a, κ; split; [reflexivity|]; split; [exact (kmem_In K_eq_dec k _ Hd)|].
          intros Ht; destruct (Res Ht) as (p & b & Hlk & Hb & Hp).
          rewrite Hlk, Hb, Hp, Nat.eqb_refl in H.
          destruct (run a (next Σ γ) (bst Σ b)) as [[[s' g] o]|];
            apply fibers_at in H; subst f'; cbn in Hl'; discriminate.
      + (* one of its own keys: it was provided, so it is bound to this fiber *)
        assert (HS : In k (provkeys acc)).
        { destruct Hk as [Hk|Hk]; [|exact Hk].
          unfold fdeps, Preservation.fdeps in Hk; rewrite (kmem_true k _ Hk) in Hd; discriminate. }
        destruct (provkeys_In k acc HS) as [p Hp].
        destruct (wf_uprov K_eq_dec Σ prog γ W n f k p Hn ltac:(rewrite Hl; exact Hp))
          as (b & Hb & Hpb & Hob).
        rewrite Hb, Hob, Nat.eqb_refl, Nat.eqb_refl in H.
        destruct (run a (next Σ γ) (bst Σ b)) as [[[s' g] o]|];
          apply fibers_at in H; subst f'; cbn in Hl'; try discriminate.
        injection Hl' as _ _ E; apply (Other EOp); [discriminate | discriminate | exact E].
    - inversion HP as [| | |S0 k0 s0 P1 Hk HS HP0|]; subst.
      unfold fprovs, Preservation.fprovs in Hk; rewrite (kmem_true k _ Hk) in H.
      destruct (binds γ k) as [b|] eqn:Hb.
      + exfalso.
        destruct (wf_bind K_eq_dec Σ prog γ W k b Hb) as (fo & Ho & _ & Hko & Hu).
        destruct (Nat.eq_dec (owner b) n) as [E|Hne].
        * rewrite E, Hn in Ho; injection Ho as <-; rewrite Hl in Hu.
          exact (HS (In_provkeys k _ acc Hu)).
        * pose proof (wf_disjoint K_eq_dec Σ prog γ W (owner b) n fo f Hne Ho Hn) as Hdj.
          unfold Preservation.fprovs in Hdj, Hko; rewrite (overlaps_true k _ _ (kmem_In K_eq_dec k _ Hko) Hk) in Hdj; discriminate.
      + apply fibers_at in H; subst f'; discriminate.
    - destruct (conflict K_eq_dec Σ prog γ c); apply fibers_at in H; subst f'; cbn in Hl';
        [|discriminate].
      split; [intros _; exists c, P0; reflexivity | intros ->].
      injection Hl' as _ _ E; discriminate.
  Qed.

  (** At every reachable state of a checked table. *)
  Corollary checked_no_self_fail ls (γ γ' : State) n f P acc w f' acc' w' z :
    Checked -> run_labels K_eq_dec Σ prog (@init K Σ C) ls = Some γ ->
    step γ (LStep n) = Some γ' ->
    fibers γ n = Some f -> life f = Loading Σ P acc w ->
    fibers γ' n = Some f' -> life f' = Unloading Σ acc' w' (Some z) ->
    (z = EConflict -> exists c P0, P = PSpawn c P0) /\
    (z = EUnresolved -> exists k a κ, P = POp k a κ /\ In k (fdeps f) /\ target γ n <> Some w).
  Proof.
    intros Ck R H Hn Hl Hn' Hl'.
    cbn [step] in H; rewrite Hn, Hl in H.
    destruct (may_step K_eq_dec Σ prog γ n P w); [|discriminate]; injection H as <-.
    exact (provok_no_self_fail γ n f P acc w (wf_reachable K_eq_dec Σ prog γ ls R) Hn Hl
             (provinv_reachable γ ls Ck R n f P acc w Hn Hl) f' acc' w' z Hn' Hl').
  Qed.

  (** ** The summary theorem with the check in place of [TotalProv] *)
  Theorem summary_confluence_checked G Kb rank Rb ins (γ1 γ2 : State) rs1 rs2 :
    ConfHyps Σ G -> Covers Σ prog G -> Obligations Σ prog Kb rank Rb -> Checked ->
    DRun K_eq_dec Σ prog (@init K Σ C) [] ins γ1 rs1 ->
    DRun K_eq_dec Σ prog (@init K Σ C) [] ins γ2 rs2 ->
    quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    AgreeL Σ (slab rs1 ins) (slab rs2 ins) γ1 γ2.
  Proof.
    intros H HG HO Ck; exact (summary_confluence K_eq_dec Σ prog G Kb rank Rb ins γ1 γ2 rs1 rs2
                                H HG HO (provok_total Ck)).
  Qed.

  Theorem summary_static_checked G Kb rank Rb ins (γ γs : State) rs rss :
    ConfHyps Σ G -> Covers Σ prog G -> Obligations Σ prog Kb rank Rb -> Checked ->
    DRun K_eq_dec Σ prog (@init K Σ C) [] ins γ rs ->
    DRun K_eq_dec Σ prog (@init K Σ C) [] (map IIns (scomps ins)) γs rss ->
    quiet K_eq_dec Σ prog γ -> quiet K_eq_dec Σ prog γs -> NoFailed Σ γ -> NoFailed Σ γs ->
    AgreeL Σ (slab rs ins) (slab rss (map IIns (scomps ins))) γ γs.
  Proof.
    intros H HG HO Ck; exact (summary_static K_eq_dec Σ prog G Kb rank Rb ins γ γs rs rss
                                H HG HO (provok_total Ck)).
  Qed.
End ProvCheck.
