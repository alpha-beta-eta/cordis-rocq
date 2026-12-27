(** * Structure of executions: scoped lifetimes, failure locality, blame (research topic 3)

    Three statements one can quote when comparing the calculus with
    structured concurrency and supervision (docs/research/concurrency.md C1 and
    C4, docs/research/session-types.md D). Each is a corollary of the
    invariants already proved; none adds a hypothesis on services.

    - Scoped lifetimes ([installed_closed], [gone_forever]). An installed
      fiber's parent and the owners of the provisions in its view are
      installed: lifetimes nest along parent edges and along dependency
      edges, a DAG rather than a tree. A name once gone never returns, so
      a parent that has popped the [USpawn] of a child undoes the items
      below it with the child gone for good; this is the LIFO nesting of a
      nursery.
    - Failure locality ([fail_step_local], [unload_local],
      [retire_local]). The step at which a Loading fiber fails changes no
      binding and no other fiber, and no fiber's target: a Loading fiber
      was never visible. Unloading it afterwards (undoing, finishing)
      changes no target either; retiring a child changes the target of
      that child alone. So a failure reaches other fibers only through
      the children the failed fiber retires, and from them along their own
      steps: the one_for_one strategy of an Erlang/OTP supervisor (Cordis has
      none in its core: a failed fiber stays FAILED; the only supervisor at
      upstream 8dece7f is cli-cordis's, which restarts the whole worker
      process), with the
      dependents' restart (rest_for_one along dependency edges) left to
      the targets.
    - Blame ([blame_chain], [blame_chain_reachable]). At a settled state
      every fiber resting Inactive without a failure has a finite chain of
      reasons: a key it declares is provided by no present fiber, or by a
      failed one, or by one resting Inactive for a reason of its own,
      lower along [Above]. This answers "why is this plugin not running",
      and the chain is complete: under [TotalProv] no other reason
      exists. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence SpawnConf Dynamic Compose Summary.
Import ListNotations.

Section Structured.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation view_of := (view_of Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation is_installed := (is_installed Σ).
  Local Notation is_active := (is_active Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation target := (target Σ prog).
  Local Notation fdeps := (fdeps Σ prog).
  Local Notation fprovs := (fprovs Σ prog).
  Local Notation Above := (Above Σ prog).

  (** ** 1. Scoped lifetimes *)

  (** The installed fibers are closed under parents and under the owners
      of the provisions they resolve. The fiber itself need not be
      installed: every present fiber's parent and resolved providers
      are. *)
  Theorem installed_closed (γ : State) m fm :
    WF γ -> fibers γ m = Some fm ->
    (forall q, parent fm = Some q ->
       exists fq, fibers γ q = Some fq /\ is_installed (life fq) = true /\
                  In (USpawn Σ m) (acc_of (life fq))) /\
    (forall k p, In (k, p) (view_of (life fm)) ->
       exists b fo, binds γ k = Some b /\ pid b = p /\ owner b <> m /\
                    fibers γ (owner b) = Some fo /\ is_installed (life fo) = true /\
                    In (UProv Σ k p) (acc_of (life fo))).
  Proof.
    intros W Hm; split.
    - intros q Hq; exact (wf_parent K_eq_dec Σ prog γ W m fm q Hm Hq).
    - intros k p Hin.
      destruct (wf_view K_eq_dec Σ prog γ W m fm k p Hm Hin) as (b & Hb & Hp & Ho).
      destruct (wf_bind K_eq_dec Σ prog γ W k b Hb) as (fo & Hfo & Hi & _ & Hu).
      exists b, fo; subst p; repeat split; assumption.
  Qed.

  (** A name below the counter that is free stays free. *)
  Theorem gone_forever (γ γ' : State) ls m :
    WF γ -> m < next γ -> fibers γ m = None ->
    run_labels K_eq_dec Σ prog γ ls = Some γ' -> fibers γ' m = None.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ W Hlt Hm H; cbn in H.
    - injection H as <-; exact Hm.
    - destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      assert (Hm1 : fibers γ1 m = None).
      { destruct (fibers γ1 m) as [fm|] eqn:E; [|reflexivity].
        destruct (new_fiber K_eq_dec Σ prog γ γ1 ℓ m fm W Hs Hm E) as [-> _]; lia. }
      apply (IH γ1 (preservation K_eq_dec Σ prog γ γ1 ℓ W Hs)); [|exact Hm1|exact H].
      pose proof (step_next K_eq_dec Σ prog γ γ1 ℓ Hs); lia.
  Qed.

  (** Popping a child's [USpawn] needs the child gone; it stays gone. *)
  Corollary popped_child_gone (γ γ1 γ' : State) n f m acc w z ls :
    WF γ -> fibers γ n = Some f -> life f = Unloading Σ (USpawn Σ m :: acc) w z ->
    step γ (LUndo n) = Some γ1 -> run_labels K_eq_dec Σ prog γ1 ls = Some γ' ->
    fibers γ m = None /\ fibers γ' m = None.
  Proof.
    intros W Hn Hl H R.
    pose proof (wf_spawn_lt K_eq_dec Σ prog γ W n f m Hn ltac:(rewrite Hl; left; reflexivity)) as Hlt.
    pose proof (preservation K_eq_dec Σ prog γ γ1 (LUndo n) W H) as W1.
    pose proof (step_next K_eq_dec Σ prog γ γ1 (LUndo n) H) as Hnx.
    cbn [step] in H; rewrite Hn, Hl in H; unheld H; cbn [undo_step] in H.
    destruct (fibers γ m) as [g|] eqn:Hm; [discriminate|]; injection H as <-.
    split; [reflexivity|].
    apply (gone_forever _ γ' ls m W1); [lia | | exact R].
    rewrite fibers_set_life; destruct (Nat.eqb_spec m n) as [->|_]; [congruence | exact Hm].
  Qed.

  (** ** 2. Failure locality *)

  (** What targets read: presence, activity, components and disposal of
      fibers, pids and owners of bindings. *)
  Definition ActShape (γ : State) m : option bool :=
    option_map (fun f => is_active (life f)) (fibers γ m).
  Definition CompShape (γ : State) m : option (C * bool) :=
    option_map (fun f => (fcomp f, disposed f)) (fibers γ m).
  Definition BindShape (γ : State) k : option (nat * nat) :=
    option_map (fun b => (pid b, owner b)) (binds γ k).

  Lemma visible_shape (γ γ' : State) k :
    (forall m, ActShape γ' m = ActShape γ m) -> BindShape γ' k = BindShape γ k ->
    visible Σ γ' k = visible Σ γ k.
  Proof.
    intros HA HB; unfold visible, BindShape in *.
    destruct (binds γ' k) as [b'|], (binds γ k) as [b|]; cbn in HB; try discriminate; [|reflexivity].
    injection HB as Hp Ho; rewrite Ho, Hp.
    pose proof (HA (owner b)) as E; unfold ActShape in E.
    destruct (fibers γ' (owner b)), (fibers γ (owner b)); cbn in E; try discriminate; [|reflexivity].
    injection E as ->; reflexivity.
  Qed.

  Lemma target_vis (γ γ' : State) m :
    (forall k, visible Σ γ' k = visible Σ γ k) ->
    CompShape γ' m = CompShape γ m -> target γ' m = target γ m.
  Proof.
    intros HV HC; unfold target, CompShape in *.
    destruct (fibers γ' m) as [f'|], (fibers γ m) as [f|]; cbn in HC; try discriminate; [|reflexivity].
    injection HC as Hc Hd; rewrite Hc, Hd.
    destruct (disposed f); [reflexivity|].
    induction (deps Σ (prog (fcomp f))) as [|k ks IH]; cbn; [reflexivity|].
    rewrite (HV k), IH; reflexivity.
  Qed.

  Lemma target_shape (γ γ' : State) m :
    (forall m, ActShape γ' m = ActShape γ m) -> (forall k, BindShape γ' k = BindShape γ k) ->
    CompShape γ' m = CompShape γ m -> target γ' m = target γ m.
  Proof.
    intros HA HB; apply target_vis; intros k; exact (visible_shape γ γ' k HA (HB k)).
  Qed.

  Lemma shape_relife (γ : State) n f l :
    fibers γ n = Some f -> is_active (l) = is_active (life f) ->
    (forall m, ActShape (set_life Σ γ n f l) m = ActShape γ m) /\
    (forall m, CompShape (set_life Σ γ n f l) m = CompShape γ m).
  Proof.
    intros Hn Ha; split; intros m; unfold ActShape, CompShape; rewrite fibers_set_life;
      destruct (Nat.eqb_spec m n) as [->|_]; rewrite ?Hn; cbn; congruence.
  Qed.

  (** The failing step changes only the failed fiber's life (and, for a
      failed operation, the counter): no binding, no other fiber, no
      target. *)
  Theorem fail_step_local (γ γ' : State) n f P acc w f' acc' w' z :
    fibers γ n = Some f -> life f = Loading Σ P acc w ->
    step γ (LStep n) = Some γ' -> fibers γ' n = Some f' ->
    life f' = Unloading Σ acc' w' (Some z) ->
    (forall k, binds γ' k = binds γ k) /\
    (forall m, m <> n -> fibers γ' m = fibers γ m) /\
    (forall m, target γ' m = target γ m).
  Proof.
    intros Hn Hl H Hn' Hl'.
    cbn [step] in H; rewrite Hn, Hl in H.
    destruct (may_step K_eq_dec Σ prog γ n P w); [|discriminate]; injection H as <-.
    (* Each failing branch of [load_step] is [set_life γ1 n f (Unloading ..)]
       with [γ1] equal to [γ] up to the counter. *)
    assert (G : forall γ1 l, fibers γ1 = fibers γ -> binds γ1 = binds γ ->
              is_active l = false ->
              (forall k, binds (set_life Σ γ1 n f l) k = binds γ k) /\
              (forall m, m <> n -> fibers (set_life Σ γ1 n f l) m = fibers γ m) /\
              (forall m, target (set_life Σ γ1 n f l) m = target γ m)).
    { intros γ1 l EF EB Ha; split; [|split].
      - intros k; cbn; rewrite EB; reflexivity.
      - intros m Hm; rewrite fibers_set_life; destruct (Nat.eqb_spec m n); [contradiction|].
        rewrite EF; reflexivity.
      - intros m; apply target_shape.
        + intros x; unfold ActShape; rewrite fibers_set_life, EF.
          destruct (Nat.eqb_spec x n) as [->|_]; [rewrite Hn; cbn [option_map Calculus.life]; rewrite Hl, Ha; reflexivity | reflexivity].
        + intros k; unfold BindShape; cbn; rewrite EB; reflexivity.
        + unfold CompShape; rewrite fibers_set_life, EF.
          destruct (Nat.eqb_spec m n) as [->|_]; [rewrite Hn; reflexivity | reflexivity]. }
    destruct P as [| |k a κ|k s P0|c P0]; cbn [load_step] in Hn' |- *;
      repeat (match type of Hn' with context [match ?x with _ => _ end] => destruct x end);
      rewrite fibers_set_life, Nat.eqb_refl in Hn'; injection Hn' as <-; cbn in Hl';
      try discriminate; apply G; reflexivity.
  Qed.

  (** Undoing an item or finishing an unload changes no target. *)
  Theorem unload_local (γ γ' : State) n ℓ :
    WF γ -> (ℓ = LUndo n \/ ℓ = LUnloaded n) -> step γ ℓ = Some γ' ->
    forall m, target γ' m = target γ m.
  Proof.
    intros W Hℓ H m.
    destruct Hℓ as [->| ->]; cbn [step] in H.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [| | |[|u acc] w z] eqn:Hl; try discriminate.
      unheld H.
      destruct (shape_relife γ n f (Unloading Σ acc w z) Hn ltac:(rewrite Hl; reflexivity)) as [SA SC].
      destruct u as [k p t g|k p|m0]; cbn [undo_step] in H.
      + (* an operation item moves a state, not a pid or an owner *)
        destruct (binds γ k) as [b|] eqn:Hb; [destruct (Nat.eqb (pid b) p)|]; injection H as <-;
          (apply target_shape; [exact SA | | exact (SC m)]);
          intros k'; unfold BindShape; cbn; unfold bupd, keqb;
          destruct (K_eq_dec k' k) as [->|_]; rewrite ?Hb; reflexivity.
      + (* a provide item withdraws a binding of [n], which is Unloading *)
        destruct (relied Σ γ n p); [discriminate|].
        destruct (binds γ k) as [b|] eqn:Hb; [destruct (Nat.eqb_spec (pid b) p) as [Hp|Hp]|].
        2, 3: injection H as <-; (apply target_shape; [exact SA | intros k'; reflexivity | exact (SC m)]).
        injection H as <-.
        assert (Ho : owner b = n).
        { destruct (wf_uprov K_eq_dec Σ prog γ W n f k p Hn ltac:(rewrite Hl; left; reflexivity))
            as (b' & Hb' & _ & Ho'); rewrite Hb in Hb'; injection Hb' as <-; exact Ho'. }
        apply target_vis; [|exact (SC m)].
        intros k'; destruct (K_eq_dec k' k) as [->|Hne].
        * (* invisible before (its owner is Unloading) and after (unbound) *)
          unfold visible at 2; rewrite Hb, Ho, Hn, Hl; cbn.
          unfold visible; cbn; unfold bupd, keqb; destruct (K_eq_dec k k); [reflexivity|congruence].
        * apply visible_shape; [exact SA|].
          unfold BindShape; cbn; unfold bupd, keqb; destruct (K_eq_dec k' k); [contradiction|reflexivity].
      + destruct (fibers γ m0); [discriminate|]; injection H as <-.
        apply target_shape; [exact SA | intros k; reflexivity | exact (SC m)].
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [| | |[|u acc] w z] eqn:Hl; try discriminate; injection H as <-.
      destruct (shape_relife γ n f (Inactive Σ z) Hn ltac:(rewrite Hl; reflexivity)) as [SA SC].
      apply target_shape; [exact SA | intros k; reflexivity | exact (SC m)].
  Qed.

  (** Retiring a child changes the target of that child alone. *)
  Theorem retire_local (γ γ' : State) n :
    step γ (LRetireChild n) = Some γ' ->
    exists f m acc w z, fibers γ n = Some f /\ life f = Unloading Σ (USpawn Σ m :: acc) w z /\
      target γ' m = None /\ forall x, x <> m -> target γ' x = target γ x.
  Proof.
    intros H; cbn [step] in H.
    destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
    destruct (life f) as [| | |[|[k p t g|k p|m] acc] w z] eqn:Hl; try discriminate.
    destruct (fibers γ m) as [g|] eqn:Hg; [|discriminate].
    unheld H; destruct (disposed g); [discriminate|]; injection H as <-.
    exists f, m, acc, w, z; split; [reflexivity|]; split; [exact Hl|]; split.
    - unfold target; cbn; unfold fupd; rewrite Nat.eqb_refl; reflexivity.
    - intros x Hx; apply target_shape.
      + intros y; unfold ActShape; cbn; unfold fupd.
        destruct (Nat.eqb_spec y m) as [->|_]; [rewrite Hg | ]; reflexivity.
      + intros k; reflexivity.
      + unfold CompShape; cbn; unfold fupd; destruct (Nat.eqb_spec x m); [contradiction | reflexivity].
  Qed.

  (** ** 3. Blame: why a fiber is not running *)

  (** At a settled state, the reasons a fiber [n] rests Inactive with no
      failure: a key it declares has no present provider, or a failed one,
      or one that rests Inactive for a reason of its own. *)
  Inductive Blame (γ : State) : nat -> Prop :=
  | bl_missing n f k :
      fibers γ n = Some f -> In k (fdeps f) ->
      (forall o fo, fibers γ o = Some fo -> ~ In k (fprovs fo)) -> Blame γ n
  | bl_failed n f k o fo e :
      fibers γ n = Some f -> In k (fdeps f) ->
      fibers γ o = Some fo -> In k (fprovs fo) -> life fo = Inactive Σ (Some e) -> Blame γ n
  | bl_waits n f k o fo :
      fibers γ n = Some f -> In k (fdeps f) ->
      fibers γ o = Some fo -> In k (fprovs fo) -> life fo = Inactive Σ None ->
      target γ o = None -> Blame γ o -> Blame γ n.

  (** An Active fiber has bound every key it may provide: the part of
      [Confluence.ProvideInv] the chain needs; it holds under [TotalProv]. *)
  Definition ActiveBinds (γ : State) : Prop :=
    forall o fo k, fibers γ o = Some fo -> is_active (life fo) = true -> In k (fprovs fo) ->
      binds γ k <> None.

  Lemma resolve_none_ex (γ : State) ks :
    resolve Σ γ ks = None -> exists k, In k ks /\ visible Σ γ k = None.
  Proof.
    induction ks as [|k ks IH]; cbn; [discriminate|].
    destruct (visible Σ γ k) as [p|] eqn:Ev.
    - destruct (resolve Σ γ ks) as [w|]; [discriminate|].
      intros _; destruct (IH eq_refl) as (k' & Hin & Hv); eauto.
    - intros _; exists k; auto.
  Qed.

  (** Is [k] among the keys some present fiber may provide? *)
  Lemma provider_dec (γ : State) k :
    WF γ ->
    (exists o fo, fibers γ o = Some fo /\ In k (fprovs fo)) \/
    (forall o fo, fibers γ o = Some fo -> ~ In k (fprovs fo)).
  Proof.
    intros W.
    destruct (existsb (fun o => match fibers γ o with
                                | Some fo => kmem K_eq_dec k (fprovs fo)
                                | None => false end) (names Σ γ)) eqn:E.
    - left; apply existsb_exists in E as (o & _ & E).
      destruct (fibers γ o) as [fo|] eqn:Ho; [|discriminate].
      exists o, fo; split; [exact Ho | exact (kmem_In K_eq_dec k _ E)].
    - right; intros o fo Ho Hk.
      apply (proj2 (not_true_iff_false _) E), existsb_exists.
      exists o; split; [exact (in_names K_eq_dec Σ prog γ o fo W Ho)|].
      rewrite Ho; unfold kmem; apply existsb_exists; exists k; split; [exact Hk|].
      unfold keqb; destruct (K_eq_dec k k); congruence.
  Qed.

  Section Chain.
    Variable rank : C -> nat.
    Hypothesis Hrank : forall c c', Above c c' -> rank c < rank c'.

    Theorem blame_chain (γ : State) n f :
      WF γ -> settled Σ prog γ -> ActiveBinds γ ->
      fibers γ n = Some f -> life f = Inactive Σ None -> Blame γ n.
    Proof.
      intros W St AB; revert n f.
      assert (G : forall r n f, rank (fcomp f) < r -> fibers γ n = Some f ->
                life f = Inactive Σ None -> Blame γ n).
      { induction r as [|r IH]; intros n f Hr Hn Hl; [lia|].
        pose proof (St n f Hn) as Sf; unfold settled_fiber in Sf; rewrite Hl in Sf.
        destruct Sf as [Hd Ht].
        unfold target in Ht; rewrite Hn, Hd in Ht.
        destruct (resolve_none_ex γ _ Ht) as (k & Hk & Hv).
        destruct (provider_dec γ k W) as [(o & fo & Ho & Hko)|None_].
        2: { exact (bl_missing γ n f k Hn Hk None_). }
        pose proof (St o fo Ho) as So; unfold settled_fiber in So.
        destruct (life fo) as [[e|]|P acc w|acc w|acc w z] eqn:Hlo; try contradiction.
        - exact (bl_failed γ n f k o fo e Hn Hk Ho Hko Hlo).
        - destruct So as [_ Hto].
          assert (Hlt : rank (fcomp fo) < rank (fcomp f)).
          { apply Hrank; left; exists k; split; [exact Hko | exact Hk]. }
          exact (bl_waits γ n f k o fo Hn Hk Ho Hko Hlo Hto
                   (IH o fo ltac:(lia) Ho Hlo)).
        - (* an Active provider has bound [k], and the binding is its own *)
          exfalso.
          destruct (binds γ k) as [b|] eqn:Hb.
          2: { exact (AB o fo k Ho ltac:(rewrite Hlo; reflexivity) Hko Hb). }
          destruct (wf_bind K_eq_dec Σ prog γ W k b Hb) as (fo' & Ho' & _ & Hko' & _).
          destruct (Nat.eq_dec (owner b) o) as [E|Hne].
          + unfold visible in Hv; rewrite Hb, E, Ho, Hlo in Hv; discriminate.
          + pose proof (wf_disjoint K_eq_dec Σ prog γ W (owner b) o fo' fo Hne Ho' Ho) as Hdj.
            unfold Preservation.fprovs in Hdj, Hko'.
            assert (Hk2 : kmem K_eq_dec k (provs Σ (prog (fcomp fo))) = true).
            { unfold kmem; apply existsb_exists; exists k; split; [exact Hko|].
              unfold keqb; destruct (K_eq_dec k k); congruence. }
            unfold overlaps in Hdj.
            apply (proj2 (not_true_iff_false _) Hdj), existsb_exists.
            exists k; split; [exact (kmem_In K_eq_dec k _ Hko') | exact Hk2]. }
      intros n f Hn Hl; exact (G (S (rank (fcomp f))) n f (Nat.lt_succ_diag_r _) Hn Hl).
    Qed.
  End Chain.

  (** [Confluence.CInv0] holds at every reachable state of a table
      meeting [TotalProv]; bodies need not be bounded. *)
  Lemma cinv0_reachable ls (γ : State) :
    TotalProv Σ prog ->
    run_labels K_eq_dec Σ prog (@init K Σ C) ls = Some γ -> CInv0 K_eq_dec Σ prog γ.
  Proof.
    intros Total R.
    assert (G : forall γ0 ls, CInv0 K_eq_dec Σ prog γ0 ->
              run_labels K_eq_dec Σ prog γ0 ls = Some γ -> CInv0 K_eq_dec Σ prog γ).
    { intros γ0 ls0; revert γ0; induction ls0 as [|ℓ ls0 IH]; intros γ0 I H; cbn in H.
      - injection H as <-; exact I.
      - destruct (step γ0 ℓ) as [γ1|] eqn:Hs; [|discriminate].
        exact (IH γ1 (cinv0_step K_eq_dec Σ prog Total γ0 γ1 ℓ I Hs) H). }
    exact (G _ ls (cinv_0 K_eq_dec Σ prog _ (cinv_init K_eq_dec Σ prog)) R).
  Qed.

  (** At a quiet reachable state of a table with a rank and meeting
      [TotalProv], every fiber resting Inactive without failure has a
      blame chain. Neither bounded bodies nor a bound on the rank are
      needed. *)
  Corollary blame_chain_reachable rank ls (γ : State) n f :
    RankInc Σ prog rank -> TotalProv Σ prog ->
    run_labels K_eq_dec Σ prog (@init K Σ C) ls = Some γ -> quiet K_eq_dec Σ prog γ ->
    fibers γ n = Some f -> life f = Inactive Σ None -> Blame γ n.
  Proof.
    intros Hrank Total R Q Hn Hl.
    pose proof (cinv0_reachable ls γ Total R) as CI.
    apply (blame_chain rank Hrank γ n f (wf_reachable K_eq_dec Σ prog γ ls R)
             (summary_settled_r K_eq_dec Σ prog rank γ Hrank (ex_intro _ ls R) Q)).
    - intros o fo k Ho Ha Hk Hb.
      destruct (active_binds K_eq_dec Σ prog γ o fo k CI Ho Ha Hk) as (b & Hb' & _); congruence.
    - exact Hn.
    - exact Hl.
  Qed.
End Structured.
