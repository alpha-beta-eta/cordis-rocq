(** * No silent failure, recovery once the cause is gone (docs/PROMISES.md)

    Two expectations users hold that were not yet properties.

    - No silent failure ([no_silent_failure]). At a settled state every
      fiber that is not Active has a reason ([Explains]), a finite chain
      that names, link by link, a key the fiber declares and the fiber
      that would provide it, and ends at a root cause of one of four
      kinds ([Reason]):
      - [RFail m e]: fiber [m] failed, with error [e] (a refused read, a
        program failure, an operation failure, or a conflict, which the
        core reports as [EConflict] on the fiber that met it);
      - [RNoProvider m k]: no fiber at all has a component that provides
        the key [k] that [m] declares;
      - [RUnprovided m k p]: fiber [p] is Active and its component lists
        [k] among its provides, but it has not provided [k] (possible only
        without complete provision, [Total]);
      - a link [RVia m k p r]: [m] waits for [k], fiber [p] would provide
        it but is not Active, for the reason [r].
      Along the chain the rank goes down ([Hrank]: a provider ranks below
      its dependent); the chain is finite by its inductive definition, and
      the rank is what guarantees that one can always be built. The chain
      is one reason, not all of them: where several fibers could provide
      the key, it follows the first one found. Nothing about the cause is
      lost: [root_kind] reads the root cause
      off the chain, and [explain_sound] checks each kind against the
      state. The reasons are those a user can act on: insert a provider,
      reset a failed fiber, fix a component that does not provide what it
      declares.

      This generalizes [Structured.blame_chain], which gives such a chain
      for a fiber resting Inactive without failure, under [ActiveBinds]
      (every Active fiber has bound the keys it provides, which follows
      from complete provision). Here no premise on provision is needed,
      since an Active provider that has not provided becomes a root cause
      of its own ([RUnprovided]); a failed fiber is covered too; and the
      reason is a value, checked against the state by [explain_sound].
      Under [ActiveBinds] every reason of a fiber resting Inactive without
      failure gives a [Structured.Blame] chain ([explains_blame]).

    - Recovery once the cause is gone ([recover_visible]). A root that
      the user inserted and never disposed stays, under the name its
      insertion drew, with the component it was inserted with, however the
      run went ([root_stays]). At every settled state where it has not
      failed, it is Active exactly when every key it declares is visible
      (bound, its owner Active) ([active_iff_visible], [recover_visible]);
      this needs nothing of the table: no rank, no bound, no complete
      provision. So once the cause disappears (the missing provider is
      inserted, the failed provider is reset) and the provider has
      provided again, the next settled state has it Active without the
      user touching it. [recover_auto] is the corollary with "every key
      it declares has an Active provider" in place of "visible"; that
      needs complete provision ([CInv0]; bodies need not be bounded), and
      without it it is false (an Active provider that lists a key but never provides
      it).

      With complete provision and a rank, whether it runs is what
      [predict] says of the components of the fibers that are live there,
      that is present and not failed ([root_predict]; [root_predict_rank]
      without the global bound on the rank). Which fibers have failed
      depends on the history (a refused read, the order of two conflicting
      provides); given those, whether the root runs depends on nothing
      else.

      Failure is the boundary ([failed_stays]): a failed root stays failed
      under every step but its own reset or disposal, even after what made
      it fail is gone. The core does not retry; a retry is an orchestration
      input, which a supervisor may issue ([Ext/Supervisor.v],
      [Ext/Escalate.v]). The error-handling calculus of errors/ narrows
      the boundary: a failure is recorded with the view it met and is
      cleared, and the fiber retried, once that view changes
      ([ViewFail.vquiet_current]); so there a failure caused by a
      dependency does recover by itself. Upstream Cordis's hot reload
      (packages/hmr at 8dece7f) leaves a component that fails to apply
      FAILED and retries it at the next change to its file
      (packages/hmr/src/index.ts:755-758); dsh's own hot reload rolls back to
      the old plugin instead (dsh 9e7a095 packages/boot/hmr/src/index.ts:727-740).
      See docs/properties/PROPERTIES.md section 2. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence Glitch Predict Locality FailAbsent Dynamic Summary ReactSurv Structured
  ClosureLoc FailLoc.
Import ListNotations.

Section Explain.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation is_active := (is_active Σ).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation settled := (Progress.settled Σ prog).

  (** ** Reasons *)
  Inductive Reason : Type :=
  | RFail (m : nat) (e : Err)
  | RNoProvider (m : nat) (k : K)
  | RUnprovided (m : nat) (k : K) (p : nat)
  | RVia (m : nat) (k : K) (p : nat) (r : Reason).

  Inductive Explains (γ : State) : nat -> Reason -> Prop :=
  | ex_fail n f e :
      fibers γ n = Some f -> life f = Inactive Σ (Some e) ->
      Explains γ n (RFail n e)
  | ex_none n f k :
      fibers γ n = Some f -> life f = Inactive Σ None -> In k (cdeps (fcomp f)) ->
      binds γ k = None ->
      (forall p fp, fibers γ p = Some fp -> ~ In k (cprovs (fcomp fp))) ->
      Explains γ n (RNoProvider n k)
  | ex_unprov n f k p fp :
      fibers γ n = Some f -> life f = Inactive Σ None -> In k (cdeps (fcomp f)) ->
      binds γ k = None ->
      fibers γ p = Some fp -> In k (cprovs (fcomp fp)) -> is_active (life fp) = true ->
      Explains γ n (RUnprovided n k p)
  | ex_via n f k p fp r :
      fibers γ n = Some f -> life f = Inactive Σ None -> In k (cdeps (fcomp f)) ->
      binds γ k = None ->
      fibers γ p = Some fp -> In k (cprovs (fcomp fp)) -> is_active (life fp) = false ->
      Explains γ p r ->
      Explains γ n (RVia n k p r).

  (** The root cause at the end of a chain. *)
  Fixpoint root (r : Reason) : Reason :=
    match r with RVia _ _ _ r' => root r' | _ => r end.

  (** ** Every fiber that is not Active is explained *)
  Definition provb (γ : State) (k : K) (p : nat) : bool :=
    match fibers γ p with
    | Some fp => kmem K_eq_dec k (cprovs (fcomp fp))
    | None => false
    end.

  Variable rank : C -> nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.

  Lemma explain_rank (γ : State) :
    WF γ -> settled γ ->
    forall r n f, rank (fcomp f) < r -> fibers γ n = Some f -> is_active (life f) = false ->
    exists x, Explains γ n x.
  Proof.
    intros W Hs r; induction r as [|r IH]; intros n f Hr Hn Ha; [lia|].
    pose proof (Hs n f Hn) as Hsf; unfold Progress.settled_fiber in Hsf.
    destruct (life f) as [[e|]|P acc w|acc w|acc w z] eqn:Hl; cbn in Ha; try discriminate;
      try contradiction.
    - exists (RFail n e); exact (ex_fail γ n f e Hn Hl).
    - destruct (inactive_missing K_eq_dec Σ prog γ n f W Hs Hn Hl (proj1 Hsf)) as (k & Hk & Hb).
      destruct (find (provb γ k) (names Σ γ)) as [p|] eqn:Hf.
      + apply find_some in Hf as [_ Hp]; unfold provb in Hp.
        destruct (fibers γ p) as [fp|] eqn:Hfp; [|discriminate].
        apply (kmem_In K_eq_dec) in Hp.
        destruct (is_active (life fp)) eqn:Hap.
        * exists (RUnprovided n k p); exact (ex_unprov γ n f k p fp Hn Hl Hk Hb Hfp Hp Hap).
        * assert (Hlt : rank (fcomp fp) < rank (fcomp f))
            by (apply Hrank; left; exists k; split; assumption).
          destruct (IH p fp ltac:(lia) Hfp Hap) as [x Hx].
          exists (RVia n k p x); exact (ex_via γ n f k p fp x Hn Hl Hk Hb Hfp Hp Hap Hx).
      + exists (RNoProvider n k); apply (ex_none γ n f k Hn Hl Hk Hb).
        intros p fp Hfp Hin.
        pose proof (find_none _ _ Hf p (in_names K_eq_dec Σ prog γ p fp W Hfp)) as Hp.
        unfold provb in Hp; rewrite Hfp in Hp.
        rewrite (In_kmem K_eq_dec k _ Hin) in Hp; discriminate.
  Qed.

  Theorem no_silent_failure (γ : State) n f :
    WF γ -> settled γ -> fibers γ n = Some f -> is_active (life f) = false ->
    exists r, Explains γ n r.
  Proof. intros W Hs Hn Ha; exact (explain_rank γ W Hs (S (rank (fcomp f))) n f ltac:(lia) Hn Ha). Qed.

  (** ** What the root cause says *)
  Definition RootSays (γ : State) (r : Reason) : Prop :=
    match r with
    | RFail m e => exists fm, fibers γ m = Some fm /\ life fm = Inactive Σ (Some e)
    | RNoProvider m k =>
        (exists fm, fibers γ m = Some fm /\ In k (cdeps (fcomp fm))) /\
        binds γ k = None /\ forall p fp, fibers γ p = Some fp -> ~ In k (cprovs (fcomp fp))
    | RUnprovided m k p =>
        (exists fm, fibers γ m = Some fm /\ In k (cdeps (fcomp fm))) /\
        binds γ k = None /\
        exists fp, fibers γ p = Some fp /\ In k (cprovs (fcomp fp)) /\ is_active (life fp) = true
    | RVia _ _ _ _ => False
    end.

  Theorem explain_sound (γ : State) n r : Explains γ n r -> RootSays γ (root r).
  Proof.
    induction 1 as [n f e Hn Hl|n f k Hn Hl Hk Hb Hno|n f k p fp Hn Hl Hk Hb Hp Hin Ha
                   |n f k p fp r Hn Hl Hk Hb Hp Hin Ha Hx IH]; cbn.
    - exists f; auto.
    - repeat split; [exists f; auto | exact Hb | exact Hno].
    - repeat split; [exists f; auto | exact Hb | exists fp; auto].
    - exact IH.
  Qed.

  (** Every link of a chain is a fiber that is not Active and that waits
      for a key no binding holds. *)
  Lemma explains_inactive (γ : State) n r :
    Explains γ n r -> exists f, fibers γ n = Some f /\ is_active (life f) = false.
  Proof. destruct 1; eexists; split; eauto; rewrite H0; reflexivity. Qed.

  Corollary no_silent_failure_root (γ : State) n f :
    WF γ -> settled γ -> fibers γ n = Some f -> is_active (life f) = false ->
    exists r, Explains γ n r /\ RootSays γ (root r).
  Proof.
    intros W Hs Hn Ha; destruct (no_silent_failure γ n f W Hs Hn Ha) as [r Hr].
    exists r; split; [exact Hr | exact (explain_sound γ n r Hr)].
  Qed.

  (** [Explains] generalizes [Structured.Blame]: under [ActiveBinds], a
      reason for a fiber resting Inactive without failure gives a [Blame]
      chain (the root [RUnprovided] cannot occur there). *)
  Lemma explains_blame (γ : State) n r :
    settled γ -> ActiveBinds Σ prog γ -> Explains γ n r ->
    (exists f, fibers γ n = Some f /\ life f = Inactive Σ None) ->
    Blame Σ prog γ n.
  Proof.
    intros St AB.
    unfold fdeps, fprovs in *.
    induction 1 as [n f e Hn Hl|n f k Hn Hl Hk Hb Hno|n f k p fp Hn Hl Hk Hb Hp Hin Ha
                   |n f k p fp r Hn Hl Hk Hb Hp Hin Ha Hx IH]; intros (g & Hg & Hlg).
    - rewrite Hn in Hg; injection Hg as <-; congruence.
    - eapply bl_missing; [exact Hn | exact Hk | exact Hno].
    - exfalso; exact (AB p fp k Hp Ha Hin Hb).
    - pose proof (St p fp Hp) as Sp; unfold Progress.settled_fiber in Sp.
      destruct (life fp) as [[e|]| | |] eqn:Hlp; try discriminate; try contradiction.
      + eapply bl_failed; [exact Hn | exact Hk | exact Hp | exact Hin | exact Hlp].
      + eapply bl_waits; [exact Hn | exact Hk | exact Hp | exact Hin | exact Hlp | exact (proj2 Sp)
                         | exact (IH (ex_intro _ fp (conj Hp Hlp)))].
  Qed.
  (** ** A root stays under its name *)
  Local Notation DRun := (DRun K_eq_dec Σ prog).
  Local Notation Inv0 := (Inv0 K_eq_dec Σ prog).

  Theorem root_stays ins (γ : State) rs i n :
    DRun (@init K Σ C) [] ins γ rs -> nth_error rs i = Some n -> ~ In (IDis i) ins ->
    exists f, fibers γ n = Some f /\ parent Σ f = None /\
              nth_error (icomps ins) i = Some (fcomp f) /\ disposed f = false.
  Proof.
    intros R Hi Hd.
    destruct (drun_inv0 K_eq_dec Σ prog _ _ _ _ _ [] R (ledger_init (K := K) Σ) (inv0_init K_eq_dec Σ prog))
      as [L _]; cbn in L.
    destruct (lg_at Σ γ rs ins L i n Hi) as [[_ Hin]|(f & Hf & Hp & Hc & Hdis)]; [contradiction|].
    exists f; repeat split; auto.
    destruct (disposed f) eqn:E; [exfalso; apply Hd; apply Hdis; reflexivity | reflexivity].
  Qed.

  (** ** Whether it runs: every declared key visible *)

  (** At a settled state, a fiber that has not failed is Active exactly
      when every key it declares is visible. No rank, no bound, no
      complete provision, not even [WF]. *)
  Lemma active_iff_visible (γ : State) n f :
    settled γ -> fibers γ n = Some f -> failedb Σ f = false ->
    (is_active (life f) = true <->
     forall k, In k (cdeps (fcomp f)) -> exists p, visible Σ γ k = Some p).
  Proof.
    intros St Hn NF.
    destruct (settled_shape_nf Σ prog γ n f St Hn NF) as [Hd [[Hl Ht]|(acc & w & Hl & Ht)]].
    - split; [rewrite Hl; discriminate|].
      intros Hv; destruct (Confluence.resolve_some Σ γ _ Hv) as [w Hw].
      unfold Calculus.target in Ht; rewrite Hn, Hd in Ht; congruence.
    - split; [intros _|rewrite Hl; reflexivity].
      intros k Hk; unfold Calculus.target in Ht; rewrite Hn, Hd in Ht.
      exact (ReactSurv.resolve_some Σ γ _ w k Ht Hk).
  Qed.

  (** A root that has not failed is Active at a settled state exactly
      when every key it declares is visible: the same fiber, under the
      same name, with no input of the user's. *)
  Theorem recover_visible ins (γ : State) rs i n :
    DRun (@init K Σ C) [] ins γ rs -> settled γ ->
    nth_error rs i = Some n -> ~ In (IDis i) ins ->
    exists f, fibers γ n = Some f /\ nth_error (icomps ins) i = Some (fcomp f) /\
      (failedb Σ f = false ->
       (is_active (life f) = true <->
        forall k, In k (cdeps (fcomp f)) -> exists p, visible Σ γ k = Some p)).
  Proof.
    intros R St Hi Hd.
    destruct (root_stays ins γ rs i n R Hi Hd) as (f & Hf & _ & Hc & _).
    exists f; split; [exact Hf|split; [exact Hc|]].
    intros NF; exact (active_iff_visible γ n f St Hf NF).
  Qed.

  (** ** Whether it runs depends on the present components alone *)
  Variable Rb : nat.
  Hypothesis Hbnd : forall c, rank c <= Rb.

  Theorem root_predict ins (γ : State) rs i n :
    DRun (@init K Σ C) [] ins γ rs -> CInv0 K_eq_dec Σ prog γ -> settled γ ->
    nth_error rs i = Some n -> ~ In (IDis i) ins ->
    exists f, fibers γ n = Some f /\ nth_error (icomps ins) i = Some (fcomp f) /\
      (failedb Σ f = true \/
       (is_active (life f) = true <->
        Predict.predict K_eq_dec Σ prog (live_comps Σ γ) Rb (fcomp f) = true)).
  Proof.
    intros R CI St Hi Hd.
    destruct (root_stays ins γ rs i n R Hi Hd) as (f & Hf & _ & Hc & _).
    exists f; split; [exact Hf|split; [exact Hc|]].
    destruct (failedb Σ f) eqn:E; [left; reflexivity|right].
    exact (predict_failed K_eq_dec Σ prog rank Hrank Rb γ n f (Hbnd (fcomp f)) CI St Hf E).
  Qed.

  (** The same without a global bound on the rank: the fuel is the
      root's own rank ([FailLoc.predict_failed_loc] on the components
      ranked at most that). *)
  Theorem root_predict_rank ins (γ : State) rs i n :
    DRun (@init K Σ C) [] ins γ rs -> CInv0 K_eq_dec Σ prog γ -> settled γ ->
    nth_error rs i = Some n -> ~ In (IDis i) ins ->
    exists f, fibers γ n = Some f /\ nth_error (icomps ins) i = Some (fcomp f) /\
      (failedb Σ f = true \/
       (is_active (life f) = true <->
        Predict.predict K_eq_dec Σ prog (live_comps Σ γ) (rank (fcomp f)) (fcomp f) = true)).
  Proof.
    intros R CI St Hi Hd.
    destruct (root_stays ins γ rs i n R Hi Hd) as (f & Hf & _ & Hc & _).
    exists f; split; [exact Hf|split; [exact Hc|]].
    destruct (failedb Σ f) eqn:E; [left; reflexivity|right].
    set (ub := fun c => rank c <= rank (fcomp f)).
    assert (Hcl : forall c c' k, ub c -> In k (cdeps c) -> In k (cprovs c') -> ub c').
    { intros c c' k Hu Hk Hp; unfold ub in *.
      assert (rank c' < rank c) by (apply Hrank; left; exists k; split; assumption); lia. }
    assert (Hru : forall c c' k, ub c -> In k (cdeps c) -> In k (cprovs c') -> rank c' < rank c)
      by (intros c c' k _ Hk Hp; apply Hrank; left; exists k; split; assumption).
    assert (O : FailOK K_eq_dec Σ prog ub γ).
    { constructor.
      - exact (tw_wf K_eq_dec Σ prog γ (c0_t _ _ _ _ CI)).
      - intros m fm Hm _; exact (St m fm Hm).
      - intros m fm Hm _; exact (c0_pi _ _ _ _ CI m fm Hm). }
    exact (predict_failed_loc K_eq_dec Σ prog ub Hcl rank Hru γ n f (rank (fcomp f)) O Hf (le_n _) E (le_n _)).
  Qed.

  (** Once every key it declares has an Active provider, it is Active:
      [recover_visible] under [CInv0], where an Active provider has bound
      each key it lists. Without [CInv0] this form is false; the form
      without premises on the table is [recover_visible]. *)
  Theorem recover_auto ins (γ : State) rs i n :
    DRun (@init K Σ C) [] ins γ rs -> CInv0 K_eq_dec Σ prog γ -> settled γ ->
    nth_error rs i = Some n -> ~ In (IDis i) ins ->
    exists f, fibers γ n = Some f /\ nth_error (icomps ins) i = Some (fcomp f) /\
      (failedb Σ f = false ->
       (forall k, In k (cdeps (fcomp f)) ->
          exists m fm, fibers γ m = Some fm /\ is_active (life fm) = true /\ In k (cprovs (fcomp fm))) ->
       is_active (life f) = true).
  Proof.
    intros R CI St Hi Hd.
    destruct (recover_visible ins γ rs i n R St Hi Hd) as (f & Hf & Hc & Iff).
    exists f; split; [exact Hf|split; [exact Hc|]].
    intros E Hall; apply (proj2 (Iff E)).
    intros k Hk; destruct (Hall k Hk) as (m & fm & Hm & Ha & Hp).
    destruct (active_binds K_eq_dec Σ prog γ m fm k CI Hm Ha Hp) as (b & Hb & Ho).
    exists (pid Σ b); unfold Calculus.visible; rewrite Hb, Ho, Hm, Ha; reflexivity.
  Qed.

  (** ** A failure is not retried by the core *)
  Ltac fr := repeat match goal with
    | |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb_spec a b); [subst; try congruence; try lia|]
    end; try reflexivity.

  Lemma load_step_other (γ : State) x fx P acc w m :
    m <> x -> m <> next Σ γ ->
    fibers (load_step K_eq_dec Σ prog γ x fx P acc w) m = fibers γ m.
  Proof.
    intros Hx Hn; unfold load_step.
    destruct P; repeat match goal with |- context [match ?e with _ => _ end] => destruct e end;
      cbn; unfold fupd; fr.
  Qed.

  Lemma undo_step_other (γ γ' : State) x fx u acc w z m :
    m <> x -> undo_step K_eq_dec Σ γ x fx u acc w z = Some γ' -> fibers γ' m = fibers γ m.
  Proof.
    intros Hx H; unfold undo_step in H.
    destruct u; repeat match type of H with context [match ?e with _ => _ end] => destruct e end;
      try discriminate; injection H as <-; cbn; unfold fupd; fr.
  Qed.

  Lemma failed_step (γ γ' : State) ℓ n f e :
    WF γ -> step K_eq_dec Σ prog γ ℓ = Some γ' -> fibers γ n = Some f ->
    life f = Inactive Σ (Some e) -> disposed f = false -> ℓ <> OReset n ->
    exists f', fibers γ' n = Some f' /\ life f' = Inactive Σ (Some e) /\ fcomp f' = fcomp f.
  Proof.
    intros W H Hn Hl Hd Hr.
    pose proof (wf_names K_eq_dec Σ prog γ W n f Hn) as Hlt.
    assert (Same : fibers γ' n = fibers γ n -> exists f', fibers γ' n = Some f' /\
                     life f' = Inactive Σ (Some e) /\ fcomp f' = fcomp f)
      by (intros E; exists f; rewrite E; auto).
    destruct ℓ as [c|x|x|x|x|x|x|x|x|x|x|x i|x]; cbn [step] in H.
    - destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      apply Same; cbn; unfold fupd; fr.
    - destruct (fibers γ x) as [fx|] eqn:Hx; [|discriminate]; injection H as <-.
      destruct (Nat.eq_dec n x) as [<-|Hne].
      + rewrite Hn in Hx; injection Hx as <-.
        exists (mkFiber Σ (fcomp f) (parent Σ f) true (life f)); cbn; unfold fupd.
        rewrite Nat.eqb_refl; auto.
      + apply Same; cbn; unfold fupd; fr.
    - destruct (Nat.eq_dec n x) as [<-|Hne]; [contradiction|].
      destruct (fibers γ x) as [fx|]; [|discriminate].
      destruct (life fx) as [[?|]| | |]; try discriminate; injection H as <-.
      apply Same; cbn; unfold fupd; fr.
    - destruct (fibers γ x) as [fx|] eqn:Hx; [|discriminate].
      destruct (Nat.eq_dec n x) as [<-|Hne]; [rewrite Hn in Hx; injection Hx as <-; rewrite Hl in H; discriminate|].
      destruct (life fx) as [[?|]| | |]; try discriminate;
        destruct (target Σ prog γ x); try discriminate; injection H as <-.
      apply Same; cbn; unfold fupd; fr.
    - destruct (fibers γ x) as [fx|] eqn:Hx; [|discriminate].
      destruct (Nat.eq_dec n x) as [<-|Hne]; [rewrite Hn in Hx; injection Hx as <-; rewrite Hl in H; discriminate|].
      destruct (life fx) as [|P acc w| |]; try discriminate.
      destruct (may_step K_eq_dec Σ prog γ x P w); [|discriminate]; injection H as <-.
      apply Same; apply load_step_other; lia.
    - destruct (fibers γ x) as [fx|] eqn:Hx; [|discriminate].
      destruct (Nat.eq_dec n x) as [<-|Hne]; [rewrite Hn in Hx; injection Hx as <-; rewrite Hl in H; discriminate|].
      destruct (life fx) as [|P acc w| |]; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ x w); [discriminate|]; injection H as <-.
      apply Same; cbn; unfold fupd; fr.
    - destruct (fibers γ x) as [fx|] eqn:Hx; [|discriminate].
      destruct (Nat.eq_dec n x) as [<-|Hne]; [rewrite Hn in Hx; injection Hx as <-; rewrite Hl in H; discriminate|].
      destruct (life fx) as [| |acc w|]; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ x w); [discriminate|]; injection H as <-.
      apply Same; cbn; unfold fupd; fr.
    - destruct (fibers γ x) as [fx|] eqn:Hx; [|discriminate].
      destruct (Nat.eq_dec n x) as [<-|Hne]; [rewrite Hn in Hx; injection Hx as <-; rewrite Hl in H; discriminate|].
      destruct (life fx) as [| | |[|u acc] w z]; try discriminate.
      destruct (held Σ γ x (u :: acc)); [discriminate|].
      apply Same; exact (undo_step_other γ γ' x fx u acc w z n Hne H).
    - destruct (fibers γ x) as [fx|] eqn:Hx; [|discriminate].
      destruct (Nat.eq_dec n x) as [<-|Hne]; [rewrite Hn in Hx; injection Hx as <-; rewrite Hl in H; discriminate|].
      destruct (life fx) as [| | |[|[| |m] acc] w z]; try discriminate.
      destruct (fibers γ m) as [g|] eqn:Hg; [|discriminate].
      destruct (held Σ γ x (USpawn Σ m :: acc) || Calculus.disposed Σ g); [discriminate|]; injection H as <-.
      destruct (Nat.eq_dec n m) as [<-|Hnm].
      + rewrite Hn in Hg; injection Hg as <-.
        exists (mkFiber Σ (fcomp f) (parent Σ f) true (life f)); cbn; unfold fupd.
        rewrite Nat.eqb_refl; auto.
      + apply Same; cbn; unfold fupd; fr.
    - destruct (fibers γ x) as [fx|] eqn:Hx; [|discriminate].
      destruct (Nat.eq_dec n x) as [<-|Hne]; [rewrite Hn in Hx; injection Hx as <-; rewrite Hl in H; discriminate|].
      destruct (life fx) as [| | |[|u acc] w z]; try discriminate; injection H as <-.
      apply Same; cbn; unfold fupd; fr.
    - destruct (fibers γ x) as [fx|] eqn:Hx; [|discriminate].
      destruct (Nat.eq_dec n x) as [<-|Hne].
      + rewrite Hn in Hx; injection Hx as <-; rewrite Hl, Hd in H; discriminate.
      + destruct (life fx); try discriminate.
        destruct (Calculus.disposed Σ fx && negb (has_child Σ γ x)); [|discriminate]; injection H as <-.
        apply Same; cbn; unfold fupd; fr.
    - destruct (fibers γ x) as [fx|] eqn:Hx; [|discriminate].
      destruct (Nat.eq_dec n x) as [<-|Hne]; [rewrite Hn in Hx; injection Hx as <-; rewrite Hl in H; discriminate|].
      destruct (life fx) as [| |acc w|]; try discriminate.
      destruct (nth_error (reacts Σ (prog (fcomp fx))) i) as [c|]; [|discriminate].
      destruct (Calculus.disposed Σ fx || conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      apply Same; cbn; unfold fupd; fr.
    - destruct (fibers γ x) as [fx|] eqn:Hx; [|discriminate].
      destruct (Nat.eq_dec n x) as [<-|Hne].
      + rewrite Hn in Hx; injection Hx as <-; rewrite Hd, Hl in H; discriminate.
      + destruct (Calculus.disposed Σ fx); [discriminate|].
        destruct (life fx); try discriminate; injection H as <-; apply Same; cbn; unfold fupd; fr.
  Qed.

  (** Along an execution: a failed root stays failed unless the user (or
      a supervisor, through an input) resets it. *)
  Theorem failed_stays (γ γ' : State) rs ins rs' done i n f e :
    DRun γ rs ins γ' rs' -> Ledger Σ γ rs done -> Inv0 γ ->
    nth_error rs i = Some n -> ~ In (IDis i) (done ++ ins) -> ~ In (IReset i) ins ->
    fibers γ n = Some f -> life f = Inactive Σ (Some e) ->
    exists f', fibers γ' n = Some f' /\ life f' = Inactive Σ (Some e) /\ fcomp f' = fcomp f.
  Proof.
    intros R; revert done f; induction R as [γ rs|γ rs ins ℓ γ1 γ2 rs2 Hl Hs R IH|γ rs x ins ℓ γ1 γ2 rs2 Ho Hs R IH];
      intros done f L I Hi Hd Hr Hn Hf.
    - exists f; auto.
    - assert (Dis : disposed f = false).
      { destruct (lg_at Σ γ rs done L i n Hi) as [[E _]|(g & Hg & _ & _ & Hdis)]; [congruence|].
        rewrite Hn in Hg; injection Hg as <-.
        destruct (disposed f) eqn:E; [exfalso; apply Hd, in_or_app; left; apply Hdis; reflexivity|reflexivity]. }
      destruct (failed_step γ γ1 ℓ n f e (Summary.i0_wf K_eq_dec Σ prog γ I) Hs Hn Hf Dis)
        as (f1 & Hf1 & Hl1 & Hc1); [intros ->; destruct Hl as (m & Hm); cbn in Hm; intuition discriminate |].
      destruct (IH done f1 (ledger_life_w K_eq_dec Σ prog γ γ1 rs done ℓ L (Summary.i0_wf K_eq_dec Σ prog γ I)
                             (Summary.i0_so K_eq_dec Σ prog γ I) Hl Hs)
                    (inv0_step K_eq_dec Σ prog γ γ1 ℓ I Hs) Hi Hd Hr Hf1 Hl1) as (f' & ? & ? & Hc).
      exists f'; split; [assumption|split; [assumption|congruence]].
    - assert (Dis : disposed f = false).
      { destruct (lg_at Σ γ rs done L i n Hi) as [[E _]|(g & Hg & _ & _ & Hdis)]; [congruence|].
        rewrite Hn in Hg; injection Hg as <-.
        destruct (disposed f) eqn:E; [exfalso; apply Hd, in_or_app; left; apply Hdis; reflexivity|reflexivity]. }
      assert (NR : ℓ <> OReset n).
      { intros ->; destruct x as [c|j|j|j]; cbn in Ho; [discriminate| | |];
          destruct (nth_error rs j) as [m|] eqn:Hj; cbn in Ho; try discriminate; injection Ho as Ho; try discriminate.
        subst m; apply Hr; left.
        pose proof (lg_nodup Σ γ rs done L) as ND.
        assert (i = j) as ->; [|reflexivity].
        apply (proj1 (NoDup_nth_error rs) ND i j); [apply nth_error_Some; congruence | congruence]. }
      destruct (failed_step γ γ1 ℓ n f e (Summary.i0_wf K_eq_dec Σ prog γ I) Hs Hn Hf Dis NR)
        as (f1 & Hf1 & Hl1 & Hc1).
      assert (Hi1 : nth_error (radd Σ rs γ x) i = Some n).
      { destruct x; cbn; try exact Hi; rewrite nth_error_app1; [exact Hi | apply nth_error_Some; congruence]. }
      destruct (IH (done ++ [x]) f1 (ledger_orch_w K_eq_dec Σ prog γ γ1 rs done x ℓ L (Summary.i0_wf K_eq_dec Σ prog γ I) Ho Hs)
                    (inv0_step K_eq_dec Σ prog γ γ1 ℓ I Hs) Hi1)
        as (f' & ? & ? & Hc);
        [rewrite <- app_assoc; exact Hd | intros Hin; apply Hr; right; exact Hin | exact Hf1 | exact Hl1 |].
      exists f'; split; [assumption|split; [assumption|congruence]].
  Qed.

End Explain.
