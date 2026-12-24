(** * Supervisors as orchestration (research topic 7; docs/research/concurrency.md C2)

    A supervisor watches the state and resets ([IReset]) or restarts
    ([IRestart]) the roots it supervises, within a budget per root (the
    counterpart of OTP's restart intensity, counted instead of timed). A
    failed root is retried by [IReset] only: [O-Restart] applies to Loading
    and Active roots, so [IRestart] restarts a running one. It is an input
    source in the sense of [Ext/Orchestrator.v]: its inputs name roots by insertion index (O1),
    and the budget makes them finitely many (O2).

    - [SRun]: an execution interleaving lifecycle steps, the user's inputs
      in order, and supervisor inputs chosen by any policy [pol] on the
      current state, each paid from the budget of the root it names;
    - [srun_drun]: every supervised execution is an orchestrated one
      ([Dynamic.DRun]) whose inputs, with the supervisor's resets and
      restarts removed ([strip]), are the user's, and which holds at most
      the budget's worth of extra resets and restarts at each root; so
      tiers 0 and 1 carry over ([sup_wf], [sup_live]);
    - [sup_agree], [sup_static]: two supervised executions whose user
      inputs leave the same survivors, ending quiet with no failed fiber,
      agree up to renaming, and agree with static assembly, however many
      times and whenever the supervisors retried. The surviving roots
      ([scomps]) read only insertions and disposals, so this is
      [Dynamic.dynamic_agree] once the supervisor's inputs are shown
      invisible to it ([scomps_strip], [slab_strip]). The exception
      "failures break confluence" shrinks to "a failure that persists after
      the retries"; [sup_agree_perm]: survivors the same up to order
      suffice, the root labels then matched through an injection;
    - [sup_rest_for_one]: at such a final state, a fiber whose declared
      keys are all provided by Active fibers is Active;
      [sup_rest_for_one_vis] asks only that the fiber has not failed and
      sees each of its keys, with [Above] well-founded (no rank, no
      [Total], no failure elsewhere). Restarting a
      provider brings its dependents back without the supervisor naming
      them: rest_for_one along dependency edges is the targets' work.

    Not covered here: escalation (disposing a root when its budget runs
    out changes the survivors) and supervising non-root fibers (O1); both
    are in [Ext/Escalate.v]. *)

From Stdlib Require Import List PeanoNat Bool Lia Permutation.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode StateConf SpawnConf Dynamic Compose
  Summary Structured FailAbsent Explain.
From Cordis Require Import Ext.Orchestrator.
Import ListNotations.

Section Supervisor.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Input := (@Input C).
  Local Notation S := (St Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation DRun := (DRun K_eq_dec Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).

  (** ** Supervisor inputs *)
  Definition IsSup (x : Input) : bool :=
    match x with IReset _ | IRestart _ => true | _ => false end.

  Definition supix (x : Input) : nat :=
    match x with IReset i | IRestart i | IDis i => i | IIns _ => 0 end.

  (** The inputs with every reset and restart removed. *)
  Definition strip (ins : list Input) : list Input := filter (fun x => negb (IsSup x)) ins.

  Definition count_sup (i : nat) (ins : list Input) : nat :=
    length (filter (fun x => IsSup x && Nat.eqb (supix x) i) ins).

  Lemma radd_sup rs (γ : State) x : IsSup x = true -> radd Σ rs γ x = rs.
  Proof. destruct x; cbn; congruence. Qed.

  (** ** The surviving roots do not see resets and restarts *)
  Lemma icomps_strip ins : icomps (strip ins) = icomps ins.
  Proof. induction ins as [|[c|i|i|i] ins IH]; cbn; [reflexivity | f_equal; exact IH | exact IH ..]. Qed.

  Lemma isdis_strip i ins : existsb (isdis i) (strip ins) = existsb (isdis i) ins.
  Proof. induction ins as [|[c|j|j|j] ins IH]; cbn; [reflexivity | exact IH | f_equal; exact IH | exact IH ..]. Qed.

  Lemma live_ix_strip ins i : live_ix (strip ins) i = live_ix ins i.
  Proof. unfold live_ix; rewrite isdis_strip; reflexivity. Qed.

  Lemma keepi_ext {A} (f g : nat -> bool) (l : list A) k :
    (forall i, f i = g i) -> keepi f l k = keepi g l k.
  Proof.
    intros E; revert k; induction l as [|a l IH]; intros k; cbn; [reflexivity|].
    rewrite E, IH; reflexivity.
  Qed.

  Lemma scomps_strip ins : scomps (strip ins) = scomps ins.
  Proof. unfold scomps; rewrite icomps_strip; apply keepi_ext; exact (live_ix_strip ins). Qed.

  Lemma sroots_strip rs ins : sroots rs (strip ins) = sroots rs ins.
  Proof. unfold sroots; apply keepi_ext; exact (live_ix_strip ins). Qed.

  Lemma slab_strip rs ins : slab rs (strip ins) = slab rs ins.
  Proof. unfold slab; rewrite sroots_strip; reflexivity. Qed.

  (** ** Supervised executions *)
  Definition dec (B : nat -> nat) (i : nat) : nat -> nat :=
    fun j => if Nat.eqb j i then pred (B i) else B j.

  Section Run.
    (** What the supervisor may do at a state: any resets and restarts. *)
    Variable pol : State -> Input -> Prop.

    Inductive SRun : State -> list nat -> list Input -> (nat -> nat) -> State -> list nat -> Prop :=
    | sr_nil γ rs B : SRun γ rs [] B γ rs
    | sr_life γ rs user B ℓ γ1 γ2 rs2 :
        is_lifecycle ℓ -> step γ ℓ = Some γ1 -> SRun γ1 rs user B γ2 rs2 ->
        SRun γ rs user B γ2 rs2
    | sr_user γ rs x user B ℓ γ1 γ2 rs2 :
        olabel rs x = Some ℓ -> step γ ℓ = Some γ1 -> SRun γ1 (radd Σ rs γ x) user B γ2 rs2 ->
        SRun γ rs (x :: user) B γ2 rs2
    | sr_sup γ rs user B x ℓ γ1 γ2 rs2 :
        pol γ x -> IsSup x = true -> 0 < B (supix x) ->
        olabel rs x = Some ℓ -> step γ ℓ = Some γ1 -> SRun γ1 rs user (dec B (supix x)) γ2 rs2 ->
        SRun γ rs user B γ2 rs2.

    Theorem srun_drun (γ : State) rs user B γ' rs' :
      SRun γ rs user B γ' rs' ->
      exists ins, DRun γ rs ins γ' rs' /\ strip ins = strip user /\
                  forall i, count_sup i ins <= count_sup i user + B i.
    Proof.
      induction 1 as [γ rs B|γ rs user B ℓ γ1 γ2 rs2 Hl Hs _ (ins & R & Es & Hc)
                     |γ rs x user B ℓ γ1 γ2 rs2 Ho Hs _ (ins & R & Es & Hc)
                     |γ rs user B x ℓ γ1 γ2 rs2 Hp Hx Hb Ho Hs _ (ins & R & Es & Hc)].
      - exists []; split; [constructor|]; split; [reflexivity|]; intros; cbn; lia.
      - exists ins; split; [eapply dr_life; eassumption|]; auto.
      - exists (x :: ins); split; [eapply dr_orch; eassumption|]; split.
        + unfold strip in *; cbn; destruct (IsSup x); cbn; [exact Es | f_equal; exact Es].
        + intros i; specialize (Hc i); unfold count_sup in *; cbn.
          destruct (IsSup x && Nat.eqb (supix x) i); cbn; lia.
      - exists (x :: ins); split.
        + eapply dr_orch; [exact Ho | exact Hs |]; rewrite (radd_sup rs γ x Hx); exact R.
        + split; [unfold strip in *; cbn; rewrite Hx; exact Es|].
          intros i; specialize (Hc i); unfold count_sup, dec in *; cbn; rewrite Hx; cbn.
          destruct (Nat.eqb_spec (supix x) i) as [<-|Hne]; cbn.
          * rewrite Nat.eqb_refl in Hc; lia.
          * destruct (Nat.eqb_spec i (supix x)); [congruence | lia].
    Qed.
  End Run.

  (** ** Tiers 0 and 1 *)
  Theorem sup_wf pol user B (γ : State) rs :
    SRun pol (@init K Σ C) [] user B γ rs -> WF K_eq_dec Σ prog γ.
  Proof.
    intros R; destruct (srun_drun pol _ _ _ _ _ _ R) as (ins & D & _).
    exact (orch_wf K_eq_dec Σ prog ins γ rs D).
  Qed.

  Theorem sup_live pol user B rank Rb (γ : State) rs :
    Obligations Σ prog rank Rb -> SRun pol (@init K Σ C) [] user B γ rs ->
    NoInfiniteRun K_eq_dec Σ prog γ /\ (quiet K_eq_dec Σ prog γ -> settled Σ prog γ).
  Proof.
    intros O R; destruct (srun_drun pol _ _ _ _ _ _ R) as (ins & D & _).
    exact (orch_live K_eq_dec Σ prog rank Rb ins γ rs O D).
  Qed.

  (** ** Tier 3: retries do not change the outcome *)
  Section Agree.
    Variable rank : C -> nat.
    Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
    Hypothesis Total : forall c k, In k (cprovs c) -> AllDoneProv Σ k (cbody c).
    (** [Hwb], [HUI], [HTI] are asked only of the operations some component body performs. *)
    Local Notation OpUsed := (Recovery.OpUsed Σ prog).
    Hypothesis Hwb : forall a t, OpUsed a -> WellBehaved (Σ := Σ) a t.
    Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
      OpUsed a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
    Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : S),
      OpUsed a -> match run a t s, run a t' s with
      | None, None => True
      | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ s1 s2 /\ o1 = o2
      | _, _ => False
      end.
    Hypothesis HRI : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : S -> S), CoPair Σ prog k a b -> ta <> tb ->
      yields (Σ := Σ) a ta g ->
      forall x, After (CoPair Σ prog k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
    Hypothesis HCom : forall (k : K) (a b : Op Σ) (ta tb : nat), CoPair Σ prog k a b -> ta <> tb ->
      Commute (Σ := Σ) a ta b tb.

    Lemma sup_scomps ins user : strip ins = strip user -> scomps ins = scomps user.
    Proof. intros E; rewrite <- (scomps_strip ins), E, scomps_strip; reflexivity. Qed.

    Lemma sup_slab rs ins user : strip ins = strip user -> slab rs ins = slab rs user.
    Proof. intros E; rewrite <- (slab_strip rs ins), E, slab_strip; reflexivity. Qed.

    Theorem sup_agree pol1 pol2 user1 user2 B1 B2 (γ1 γ2 : State) rs1 rs2 :
      SRun pol1 (@init K Σ C) [] user1 B1 γ1 rs1 -> SRun pol2 (@init K Σ C) [] user2 B2 γ2 rs2 ->
      scomps user1 = scomps user2 ->
      quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
      AgreeL Σ (slab rs1 user1) (slab rs2 user2) γ1 γ2.
    Proof.
      intros R1 R2 Es Q1 Q2 NF1 NF2.
      destruct (srun_drun pol1 _ _ _ _ _ _ R1) as (ins1 & D1 & E1 & _).
      destruct (srun_drun pol2 _ _ _ _ _ _ R2) as (ins2 & D2 & E2 & _).
      rewrite <- (sup_slab rs1 ins1 user1 E1), <- (sup_slab rs2 ins2 user2 E2).
      apply (dynamic_agree K_eq_dec Σ prog rank Hrank Hwb HUI HTI HRI HCom
               ins1 ins2 γ1 γ2 rs1 rs2 D1 D2); try assumption.
      rewrite (sup_scomps ins1 user1 E1), (sup_scomps ins2 user2 E2); exact Es.
    Qed.

    (** The users' surviving components need only be a permutation of
        each other; the root labels then correspond through an injection. *)
    Theorem sup_agree_perm pol1 pol2 user1 user2 B1 B2 (γ1 γ2 : State) rs1 rs2 :
      SRun pol1 (@init K Σ C) [] user1 B1 γ1 rs1 -> SRun pol2 (@init K Σ C) [] user2 B2 γ2 rs2 ->
      Permutation (scomps user1) (scomps user2) ->
      quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
      exists π : nat -> nat, (forall x y, π x = π y -> x = y) /\
        AgreeL Σ (slab rs1 user1) (fun n => π (slab rs2 user2 n)) γ1 γ2.
    Proof.
      intros R1 R2 Es Q1 Q2 NF1 NF2.
      destruct (srun_drun pol1 _ _ _ _ _ _ R1) as (ins1 & D1 & E1 & _).
      destruct (srun_drun pol2 _ _ _ _ _ _ R2) as (ins2 & D2 & E2 & _).
      rewrite <- (sup_slab rs1 ins1 user1 E1), <- (sup_slab rs2 ins2 user2 E2).
      apply (dynamic_agree_perm K_eq_dec Σ prog rank Hrank Hwb HUI HTI HRI HCom
               ins1 ins2 γ1 γ2 rs1 rs2 D1 D2); try assumption.
      unfold SameOutcome; rewrite (sup_scomps ins1 user1 E1), (sup_scomps ins2 user2 E2); exact Es.
    Qed.

    Corollary sup_static pol user B (γ γs : State) rs rss :
      SRun pol (@init K Σ C) [] user B γ rs ->
      DRun (@init K Σ C) [] (map IIns (scomps user)) γs rss ->
      quiet K_eq_dec Σ prog γ -> quiet K_eq_dec Σ prog γs -> NoFailed Σ γ -> NoFailed Σ γs ->
      AgreeL Σ (slab rs user) (slab rss (map IIns (scomps user))) γ γs.
    Proof.
      intros R Rs Q Qs NF NFs.
      destruct (srun_drun pol _ _ _ _ _ _ R) as (ins & D & E & _).
      rewrite <- (sup_slab rs ins user E).
      rewrite <- (sup_scomps ins user E) in Rs |- *.
      exact (static_assembly K_eq_dec Σ prog rank Hrank Hwb HUI HTI HRI HCom
               ins γ γs rs rss D Rs Q Qs NF NFs).
    Qed.

    (** rest_for_one: at a final state with no failure, a fiber whose keys
        are all provided by Active fibers is Active. *)
    Theorem sup_rest_for_one pol user B (γ : State) rs n f :
      SRun pol (@init K Σ C) [] user B γ rs ->
      quiet K_eq_dec Σ prog γ -> NoFailed Σ γ -> fibers γ n = Some f ->
      (forall k, In k (deps Σ (prog (fcomp f))) ->
         exists m fm, fibers γ m = Some fm /\ is_active Σ (life fm) = true /\ In k (cprovs (fcomp fm))) ->
      is_active Σ (life f) = true.
    Proof.
      intros R Q NF Hn Hall.
      destruct (srun_drun pol _ _ _ _ _ _ R) as (ins & D & _).
      destruct (drun_labels K_eq_dec Σ prog _ _ _ _ _ D) as (ls & Hls).
      pose proof (cinv0_reachable K_eq_dec Σ prog ls γ Total Hls) as CI.
      assert (St : settled Σ prog γ).
      { exact (summary_settled_r K_eq_dec Σ prog rank γ Hrank (ex_intro _ ls Hls) Q). }
      exact (proj2 (active_iff K_eq_dec Σ prog γ n f CI St NF Hn) Hall).
    Qed.
  End Agree.

  (** rest_for_one by visibility: at a quiet state reached by a supervised
      execution, a fiber that has not failed and sees every key it
      declares is Active. Only [Above] well-founded is needed: no rank, no
      [Total], and no failure elsewhere. This holds at every quiet
      reachable state, supervised or not. *)
  Theorem sup_rest_for_one_vis pol user B (γ : State) rs n f :
    well_founded (fun c' c => Above Σ prog c c') ->
    SRun pol (@init K Σ C) [] user B γ rs ->
    quiet K_eq_dec Σ prog γ -> fibers γ n = Some f -> failedb Σ f = false ->
    (forall k, In k (deps Σ (prog (fcomp f))) -> exists p, visible Σ γ k = Some p) ->
    is_active Σ (life f) = true.
  Proof.
    intros Hwf R Q Hn Hf Hall.
    destruct (srun_drun pol _ _ _ _ _ _ R) as (ins & D & _).
    destruct (drun_labels K_eq_dec Σ prog _ _ _ _ _ D) as (ls & Hls).
    pose proof (summary_settled K_eq_dec Σ prog γ Hwf (ex_intro _ ls Hls) Q) as St.
    exact (proj2 (active_iff_visible Σ prog γ n f St Hn Hf) Hall).
  Qed.
End Supervisor.
