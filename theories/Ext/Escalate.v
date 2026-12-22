(** * Escalation and supervising non-root fibers (research topic 7, continued; docs/research/concurrency.md C2)

    [Ext/Supervisor.v] left two things out: what a supervisor does when a
    root's budget runs out (escalation), and supervising a fiber that is not
    a root. Both are covered here by one kind of execution, [ERun].

    A supervisor acts on the state it observes, so it names a fiber by the
    name it has in that state, not by insertion index: obligation O1 (an
    input names a root) is about inputs fixed in advance, and a supervisor's
    actions are not. Its actions are of two kinds:
    - a fix ([EFix a j]): [O-Reset] or [O-Restart] of any fiber, a root or a
      child, paid from the budget of a cost centre [j] (a node of the
      supervision tree). [Dynamic.sl_reset] and [sl_restart] hold for every
      fiber, and the root ledger does not move when a fiber keeps its
      component, parent and disposal flag ([ledger_keep]), so no new ledger
      is needed: the risk noted in docs/research/concurrency.md C2 (canonical
      names of children changing mid-run) does not arise for a supervisor
      that names fibers in the state it acts on;
    - giving up ([EGive i]): [O-Dispose] of the [i]-th inserted root, which
      is the only action that changes the survivors.

    Escalation in the sense of OTP (a supervisor whose restart intensity is
    exceeded terminates and leaves the failure to its own supervisor) is a
    policy on these actions ([OTP] below): a fix on a fiber is paid by the
    first node of its supervision chain that still has budget, and may
    restart an ancestor fiber instead of the failed one (the upper node
    restarting the whole subtree, which retires and respawns its children);
    only when every node of the chain is exhausted is the root given up.
    The policy is broader than OTP: in [otp_fix] the node that pays and the
    level that is restarted are not tied (a child node with budget left may
    pay for restarting the root, and an upper node may pay for resetting
    only the failed child), whereas in OTP the node that pays is the one
    whose subtree is restarted. Requiring the restarted fiber's component to
    be supervised by the paying node ([sv (comp g) = j]) would match OTP.
    The theorems on [ERun] hold for any policy; [child_escalates] uses the
    combination that matches OTP.

    Results:
    - [erun_wf], [erun_live], [erun_recovery]: tiers 0–2 hold as they are,
      since every [ERun] is an execution of the calculus ([erun_labels]);
    - [erun_budget]: the fixes are at most the sum of the budgets;
    - [esc_agree], [esc_static]: two supervised executions agree up to
      renaming, and agree with a static installation, as soon as the user's
      inputs together with the given-up roots ([eff]) leave the same
      survivors ([esc_scomps] computes them: the user's survivors minus the
      given-up indices). Fixes at any level, on roots or children, and the
      intermediate escalations of a supervision tree, are invisible;
      only the top-level decision to give up a root is visible;
      [esc_same_gives]: same user inputs and the same set of given-up roots
      suffice; [esc_agree_perm]: survivors the same up to order suffice,
      the root labels then matched through an injection;
    - [otp_acts_only_on_failure]: under the OTP policy the supervisor acts
      only when a state the run passes through has a failed fiber; this
      holds for any program and any run. [otp_no_fail] is the global form:
      if no reachable state of the program has a failed fiber, the
      supervisor takes no action. Its premise covers every input and every
      schedule, not this run, so it is false as soon as the program can
      fail at all, and then says nothing (on [EscalateEx.Schedule] it is
      false although the run [runa] meets no failure:
      [otp_no_fail_premise_false]).

    What decides the set of given-up roots: the failures. A root is given
    up when its fibers keep failing until the budgets of its chain run out.
    The core's confluence theorems are stated for ends with no failed fiber,
    and say nothing about whether a failure happens; where it depends on the
    schedule, so does escalation. [Ext/EscalateEx.v] computes such a case
    ([gives_depend_on_schedule]): with the same user inputs, the same OTP
    policy and the same budget, one schedule ends with nothing given up and
    the dependent Active, the other gives it up. The failure there comes
    from operations that do not commute, so the confluence tier's [HCom]
    fails for that table ([schedule_not_HCom]). Under the confluence tier
    the answer is still negative: [gives_depend_on_schedule_conf] satisfies
    every confluence premise of [esc_agree] (a service with no operations),
    and the given-up set is [[1]] in one schedule and [[0]] in the other.
    The failure there is a spawn conflict, decided first come first served
    ([load_step]'s [PSpawn] case fails with [EConflict]), and has nothing to
    do with operations commuting. A positive result would have to exclude
    spawn conflicts too (e.g. spawned components providing keys disjoint
    from every component that may be present at the same time), which is
    beyond the confluence tier. [EscalateEx.v] also
    gives non-vacuous instances of [esc_agree] (two executions retrying a
    failing root a different number of times and both giving it up) and of
    supervising a child (a failed child is reset, then escalated to a
    restart of its parent, then the root is given up).

    Not covered: time windows (budgets are counts, as in Supervisor.v), and
    a supervisor re-inserting a root it gave up (an insertion by the
    supervisor would shift the insertion indices the user's later inputs
    name; [Ext/Reload.v]'s plugin naming would be the way to add it). *)

From Stdlib Require Import List PeanoNat Bool Lia Permutation FinFun.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode StateConf SpawnConf Dynamic Compose
  Summary.
From Cordis Require Import Ext.Orchestrator Ext.Supervisor.
Import ListNotations.

Section Escalate.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Label := (@Label C).
  Local Notation Input := (@Input C).
  Local Notation S := (St Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation fparent := (Calculus.parent Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation DRun := (DRun K_eq_dec Σ prog).
  Local Notation Ledger := (Ledger Σ).
  Local Notation SLInv := (SLInv Σ).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).

  (** ** Supervisor actions *)
  Inductive Act : Type :=
  | AReset (n : nat)      (* O-Reset fiber n, root or child *)
  | ARestart (n : nat).   (* O-Restart fiber n, root or child *)

  Definition alab (a : Act) : Label :=
    match a with AReset n => OReset n | ARestart n => ORestart n end.

  Definition atarget (a : Act) : nat := match a with AReset n | ARestart n => n end.

  Lemma alab_not_react a : forall n i, alab a <> OReact n i.
  Proof. destruct a; discriminate. Qed.

  Inductive Ev : Type :=
  | EFix (a : Act) (j : nat)   (* a fix, paid by cost centre j *)
  | EGive (i : nat).           (* give up the i-th inserted root *)

  Fixpoint gives (log : list Ev) : list nat :=
    match log with
    | [] => []
    | EGive i :: log => i :: gives log
    | EFix _ _ :: log => gives log
    end.

  Fixpoint nfix (log : list Ev) : nat :=
    match log with
    | [] => 0
    | EFix _ _ :: log => Datatypes.S (nfix log)
    | EGive _ :: log => nfix log
    end.

  (** The inputs that decide the survivors: the user's, then the give-ups. *)
  Definition eff (user : list Input) (log : list Ev) : list Input := user ++ map IDis (gives log).

  Section Run.
    (** What the supervisor may do at a state, given the remaining budgets:
        a fix paid by centre [j], or giving up root index [i]. *)
    Variable pfix : State -> list nat -> (nat -> nat) -> Act -> nat -> Prop.
    Variable pgive : State -> list nat -> (nat -> nat) -> nat -> Prop.

    Inductive ERun : State -> list nat -> list Input -> (nat -> nat) -> State -> list nat -> list Ev -> Prop :=
    | er_nil γ rs B : ERun γ rs [] B γ rs []
    | er_life γ rs user B ℓ γ1 γ2 rs2 log :
        is_lifecycle ℓ -> step γ ℓ = Some γ1 -> ERun γ1 rs user B γ2 rs2 log ->
        ERun γ rs user B γ2 rs2 log
    | er_user γ rs x user B ℓ γ1 γ2 rs2 log :
        olabel rs x = Some ℓ -> step γ ℓ = Some γ1 -> ERun γ1 (radd Σ rs γ x) user B γ2 rs2 log ->
        ERun γ rs (x :: user) B γ2 rs2 log
    | er_fix γ rs user B a j γ1 γ2 rs2 log :
        pfix γ rs B a j -> 0 < B j -> step γ (alab a) = Some γ1 ->
        ERun γ1 rs user (dec B j) γ2 rs2 log -> ERun γ rs user B γ2 rs2 (EFix a j :: log)
    | er_give γ rs user B i n γ1 γ2 rs2 log :
        pgive γ rs B i -> nth_error rs i = Some n -> step γ (ODispose n) = Some γ1 ->
        ERun γ1 rs user B γ2 rs2 log -> ERun γ rs user B γ2 rs2 (EGive i :: log).

    Lemma rl_app (γ : State) ls1 ls2 :
      run_labels K_eq_dec Σ prog γ (ls1 ++ ls2) =
      match run_labels K_eq_dec Σ prog γ ls1 with
      | Some γ' => run_labels K_eq_dec Σ prog γ' ls2
      | None => None
      end.
    Proof.
      revert γ; induction ls1 as [|ℓ ls1 IH]; intros γ; cbn; [reflexivity|].
      destruct (step γ ℓ); [apply IH | reflexivity].
    Qed.

    (** *** An execution of the calculus *)
    Lemma erun_labels (γ : State) rs user B γ' rs' log :
      ERun γ rs user B γ' rs' log -> exists ls, run_labels K_eq_dec Σ prog γ ls = Some γ'.
    Proof.
      induction 1 as [γ rs B|γ rs user B ℓ γ1 γ2 rs2 log _ Hs _ (ls & IH)
                     |γ rs x user B ℓ γ1 γ2 rs2 log _ Hs _ (ls & IH)
                     |γ rs user B a j γ1 γ2 rs2 log _ _ Hs _ (ls & IH)
                     |γ rs user B i n γ1 γ2 rs2 log _ _ Hs _ (ls & IH)].
      - exists []; reflexivity.
      - exists (ℓ :: ls); cbn [run_labels]; rewrite Hs; exact IH.
      - exists (ℓ :: ls); cbn [run_labels]; rewrite Hs; exact IH.
      - exists (alab a :: ls); cbn [run_labels]; rewrite Hs; exact IH.
      - exists (ODispose n :: ls); cbn [run_labels]; rewrite Hs; exact IH.
    Qed.

    Lemma erun_reachable user B (γ : State) rs log :
      ERun (@init K Σ C) [] user B γ rs log -> Reachable K_eq_dec Σ prog γ.
    Proof. intros R; exact (erun_labels _ _ _ _ _ _ _ R). Qed.

    (** *** Tier 0: safety *)
    Theorem erun_wf user B (γ : State) rs log :
      ERun (@init K Σ C) [] user B γ rs log -> WF K_eq_dec Σ prog γ.
    Proof. intros R; exact (summary_wf K_eq_dec Σ prog γ (erun_reachable user B γ rs log R)). Qed.

    (** *** Tier 1: after the last action, lifecycle steps terminate *)
    Theorem erun_live rank Rb user B (γ : State) rs log :
      Obligations Σ prog rank Rb -> ERun (@init K Σ C) [] user B γ rs log ->
      NoInfiniteRun K_eq_dec Σ prog γ /\ (quiet K_eq_dec Σ prog γ -> settled Σ prog γ).
    Proof.
      intros O R; exact (summary_live K_eq_dec Σ prog rank Rb γ O (erun_reachable user B γ rs log R)).
    Qed.

    (** *** Tier 2: a fiber not installed left no trace *)
    Theorem erun_recovery G n user B (γ : State) rs log :
      RevertibleU Σ prog G -> Covers Σ prog G -> ERun (@init K Σ C) [] user B γ rs log ->
      match fibers γ n with Some f => is_installed Σ (life f) = false | None => True end ->
      (exists ls σ, shadow_run K_eq_dec Σ prog n (@init K Σ C) ls (fun _ => None) = Some (γ, σ)) /\
      forall ls σ,
        shadow_run K_eq_dec Σ prog n (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
        forall k, match binds Σ γ k, σ k with
                  | Some b, Some s => bst Σ b ≃ s
                  | None, None => True
                  | _, _ => False
                  end.
    Proof.
      intros Rv Cv R Hn; split.
      - destruct (erun_labels _ _ _ _ _ _ _ R) as (ls & Hls).
        destruct (shadow_run_total K_eq_dec Σ prog n _ ls (fun _ => None) γ Hls) as (σ & Hs).
        exists ls, σ; exact Hs.
      - intros ls σ Hs; exact (summary_recovery K_eq_dec Σ prog G n ls γ σ Rv Cv Hs Hn).
    Qed.

    (** *** The budget bounds the fixes *)
    Fixpoint bsum (B : nat -> nat) (N : nat) : nat :=
      match N with 0 => 0 | Datatypes.S N => B N + bsum B N end.

    Lemma bsum_ext B1 B2 N : (forall m, m < N -> B1 m = B2 m) -> bsum B1 N = bsum B2 N.
    Proof. induction N as [|N IH]; intros E; cbn; [reflexivity|]; rewrite (E N), IH; auto; intros; apply E; lia. Qed.

    Lemma bsum_dec B N j : j < N -> 0 < B j -> Datatypes.S (bsum (dec B j) N) = bsum B N.
    Proof.
      induction N as [|N IH]; intros Hj Hb; [lia|]; cbn.
      destruct (Nat.eq_dec N j) as [->|Hne].
      - rewrite (bsum_ext (dec B j) B j) by (intros m Hm; unfold dec; destruct (Nat.eqb_spec m j); [lia|reflexivity]).
        unfold dec at 1; rewrite Nat.eqb_refl; lia.
      - unfold dec at 1; destruct (Nat.eqb_spec N j) as [|_]; [congruence|].
        rewrite <- (IH ltac:(lia) Hb); lia.
    Qed.

    Theorem erun_budget N (γ : State) rs user B γ' rs' log :
      (forall γ0 rs0 B0 a j, pfix γ0 rs0 B0 a j -> j < N) ->
      ERun γ rs user B γ' rs' log -> nfix log <= bsum B N.
    Proof.
      intros HN R; induction R as [| | |γ rs user B a j γ1 γ2 rs2 log Hp Hb _ _ IH|]; cbn; try lia.
      pose proof (bsum_dec B N j (HN _ _ _ _ _ Hp) Hb); lia.
    Qed.
  End Run.

  (** ** The root ledger under supervisor actions *)

  (** The ledger reads [done] only through the components inserted and the
      indices disposed. *)
  Lemma ledger_ext (γ : State) rs d1 d2 :
    icomps d1 = icomps d2 -> (forall i, In (IDis i) d1 <-> In (IDis i) d2) ->
    Ledger γ rs d1 -> Ledger γ rs d2.
  Proof.
    intros Ec Ed L; split.
    - rewrite <- Ec; exact (lg_len _ _ _ _ L).
    - exact (lg_nodup _ _ _ _ L).
    - exact (lg_lt _ _ _ _ L).
    - intros i Hi; apply Ed in Hi; exact (lg_dis _ _ _ _ L i Hi).
    - intros i n Hn; destruct (lg_at _ _ _ _ L i n Hn) as [[N D]|(f & Hf & Pf & Cf & Df)].
      + left; split; [exact N | apply Ed; exact D].
      + right; exists f; split; [exact Hf|]; split; [exact Pf|]; split; [rewrite <- Ec; exact Cf|].
        rewrite Df; apply Ed.
    - exact (lg_root _ _ _ _ L).
  Qed.

  (** Rewriting a fiber, keeping its component, parent and disposal flag. *)
  Lemma ledger_keep (γ : State) rs done n f f' :
    Ledger γ rs done -> fibers γ n = Some f ->
    fcomp f' = fcomp f -> fparent f' = fparent f -> disposed Σ f' = disposed Σ f ->
    Ledger (set_fiber Σ γ n f') rs done.
  Proof.
    intros L Hf Ec Ep Ed.
    assert (F : forall m, fibers (set_fiber Σ γ n f') m = if Nat.eqb m n then Some f' else fibers γ m)
      by (intros; reflexivity).
    split; [exact (lg_len _ _ _ _ L) | exact (lg_nodup _ _ _ _ L) | exact (lg_lt _ _ _ _ L)
           | exact (lg_dis _ _ _ _ L) | |].
    - intros i m Hm; rewrite F.
      destruct (Nat.eqb_spec m n) as [->|Hne]; [|exact (lg_at _ _ _ _ L i m Hm)].
      destruct (lg_at _ _ _ _ L i n Hm) as [[N _]|(f0 & Hf0 & Pf0 & Cf0 & Df0)]; [congruence|].
      rewrite Hf in Hf0; injection Hf0 as <-.
      right; exists f'; split; [reflexivity|]; split; [congruence|]; split; [congruence|].
      rewrite Ed; exact Df0.
    - intros m fm Hm Hp; rewrite F in Hm.
      destruct (Nat.eqb_spec m n) as [->|]; [|exact (lg_root _ _ _ _ L m fm Hm Hp)].
      injection Hm as <-; apply (lg_root _ _ _ _ L n f Hf); congruence.
  Qed.

  Lemma ledger_act (γ γ' : State) rs done a :
    Ledger γ rs done -> step γ (alab a) = Some γ' -> Ledger γ' rs done.
  Proof.
    intros L H; destruct a as [n|n]; cbn [alab] in H.
    - cbn [Calculus.step] in H; destruct (fibers γ n) as [f|] eqn:Hf; [|discriminate].
      destruct (life f) as [[z|]| | |]; try discriminate; injection H as <-.
      unfold set_life; apply (ledger_keep γ rs done n f _ L Hf); reflexivity.
    - destruct (restart_shape K_eq_dec Σ prog γ γ' n H) as (f & acc & w & Hf & _ & _ & ->).
      unfold set_life; apply (ledger_keep γ rs done n f _ L Hf); reflexivity.
  Qed.

  Lemma sl_act (γ γ' : State) a : SLInv γ -> step γ (alab a) = Some γ' -> SLInv γ'.
  Proof.
    destruct a as [n|n]; cbn [alab]; [exact (sl_reset K_eq_dec Σ prog γ γ' n)
                                     | exact (sl_restart K_eq_dec Σ prog γ γ' n)].
  Qed.

  (** ** Tier 3 *)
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

    Local Notation PInv := (PInv K_eq_dec Σ prog).

    Lemma pinv_st (γ γ' : State) ℓ :
      (forall n i, ℓ <> OReact n i) -> PInv γ -> step γ ℓ = Some γ' -> PInv γ'.
    Proof.
      exact (pinv_step K_eq_dec Σ prog rank Hrank Total Hwb HUI HTI
               HRI HCom γ γ' ℓ).
    Qed.

    Lemma erun_inv pfix pgive (γ γ' : State) rs user B rs' log done :
      ERun pfix pgive γ rs user B γ' rs' log -> Ledger γ rs done -> PInv γ -> SLInv γ ->
      Ledger γ' rs' (done ++ eff user log) /\ PInv γ' /\ SLInv γ'.
    Proof.
      intros R; revert done.
      induction R as [γ rs B|γ rs user B ℓ γ1 γ2 rs2 log Hl Hs R IH
                     |γ rs x user B ℓ γ1 γ2 rs2 log Ho Hs R IH
                     |γ rs user B a j γ1 γ2 rs2 log Hp Hb Hs R IH
                     |γ rs user B i n γ1 γ2 rs2 log Hp Hn Hs R IH];
        intros done L P SL; unfold eff in *.
      - cbn; rewrite app_nil_r; auto.
      - apply IH; [exact (ledger_life K_eq_dec Σ prog γ γ1 rs done ℓ L P Hl Hs)
                  | exact (pinv_st γ γ1 ℓ (lifecycle_not_react ℓ Hl) P Hs)
                  | exact (sl_step K_eq_dec Σ prog γ γ1 ℓ P SL Hl Hs)].
      - replace (done ++ (x :: user) ++ map IDis (gives log))
          with ((done ++ [x]) ++ user ++ map IDis (gives log)) by (rewrite <- app_assoc; reflexivity).
        apply IH; [exact (ledger_orch K_eq_dec Σ prog γ γ1 rs done x ℓ L (p_s _ _ _ _ P) Ho Hs)
                  | exact (pinv_st γ γ1 ℓ (olabel_not_react rs x ℓ Ho) P Hs) |].
        destruct x as [c|i|i|i]; cbn [olabel] in Ho.
        + injection Ho as <-; exact (sl_insert K_eq_dec Σ prog γ γ1 c P SL Hs).
        + destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate]; injection Ho as <-.
          destruct (lg_at _ _ _ _ L i n Hn) as [[N _]|(f & Hf & Pf & _)].
          * cbn [Calculus.step] in Hs; rewrite N in Hs; discriminate.
          * exact (sl_dispose K_eq_dec Σ prog γ γ1 n f P SL Hf Pf Hs).
        + destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate]; injection Ho as <-.
          exact (sl_restart K_eq_dec Σ prog γ γ1 n SL Hs).
        + destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate]; injection Ho as <-.
          exact (sl_reset K_eq_dec Σ prog γ γ1 n SL Hs).
      - cbn [gives]; apply IH; [exact (ledger_act γ γ1 rs done a L Hs)
                              | exact (pinv_st γ γ1 (alab a) (alab_not_react a) P Hs)
                              | exact (sl_act γ γ1 a SL Hs)].
      - assert (Ho : olabel rs (@IDis C i) = Some (ODispose n)) by (cbn; rewrite Hn; reflexivity).
        pose proof (ledger_orch K_eq_dec Σ prog γ γ1 rs done (IDis i) _ L (p_s _ _ _ _ P) Ho Hs) as L1.
        cbn [radd] in L1.
        assert (SL1 : SLInv γ1).
        { destruct (lg_at _ _ _ _ L i n Hn) as [[N _]|(f & Hf & Pf & _)].
          - cbn [Calculus.step] in Hs; rewrite N in Hs; discriminate.
          - exact (sl_dispose K_eq_dec Σ prog γ γ1 n f P SL Hf Pf Hs). }
        destruct (IH (done ++ [IDis i]) L1 (pinv_st γ γ1 _ (olabel_not_react rs _ _ Ho) P Hs) SL1)
          as (L2 & P2 & S2).
        split; [|split; assumption].
        refine (ledger_ext γ2 rs2 _ _ _ _ L2).
        + cbn [gives map]; rewrite !icomps_app; cbn [icomps]; rewrite app_nil_r; reflexivity.
        + intros j; cbn [gives map]; rewrite !in_app_iff; cbn; tauto.
    Qed.

    (** Two final states, each with a ledger, agree when their ledgers
        leave the same survivors. *)
    Lemma agree_ledgers (γ1 γ2 : State) rs1 rs2 d1 d2 :
      Ledger γ1 rs1 d1 -> PInv γ1 -> SLInv γ1 ->
      Ledger γ2 rs2 d2 -> PInv γ2 -> SLInv γ2 ->
      scomps d1 = scomps d2 ->
      quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
      AgreeL Σ (slab rs1 d1) (slab rs2 d2) γ1 γ2.
    Proof.
      intros L1 P1 S1 L2 P2 S2 Es Q1 Q2 NF1 NF2.
      pose proof (quiet_final K_eq_dec Σ prog rank Hrank γ1 P1 S1 Q1 NF1) as F1.
      pose proof (quiet_final K_eq_dec Σ prog rank Hrank γ2 P2 S2 Q2 NF2) as F2.
      pose proof (proj1 (proj2 (proj1 F1))) as St1; pose proof (proj1 (proj2 (proj1 F2))) as St2.
      apply (final_agree K_eq_dec Σ prog rank Hrank Hwb HTI HCom);
        try assumption.
      - exact (ledger_rootinj Σ prog γ1 rs1 d1 L1 St1 NF1).
      - exact (ledger_rootinj Σ prog γ2 rs2 d2 L2 St2 NF2).
      - exact (ledger_match Σ prog γ1 γ2 rs1 rs2 d1 d2 L1 L2 Es St1 NF1).
      - exact (ledger_match Σ prog γ2 γ1 rs2 rs1 d2 d1 L2 L1 (eq_sym Es) St2 NF2).
    Qed.

    (** The same when the survivors are only a permutation of each other:
        the root labels correspond through an injection [π]. *)
    Lemma agree_ledgers_perm (γ1 γ2 : State) rs1 rs2 d1 d2 :
      Ledger γ1 rs1 d1 -> PInv γ1 -> SLInv γ1 ->
      Ledger γ2 rs2 d2 -> PInv γ2 -> SLInv γ2 ->
      Permutation (scomps d1) (scomps d2) ->
      quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
      exists π : nat -> nat, (forall x y, π x = π y -> x = y) /\
        AgreeL Σ (slab rs1 d1) (fun n => π (slab rs2 d2 n)) γ1 γ2.
    Proof.
      intros L1 P1 S1 L2 P2 S2 SO Q1 Q2 NF1 NF2.
      apply Permutation_nth_error_bis in SO as (π & Inj & Bf & Hπ).
      exists π; split; [exact Inj|].
      pose proof (quiet_final K_eq_dec Σ prog rank Hrank γ1 P1 S1 Q1 NF1) as F1.
      pose proof (quiet_final K_eq_dec Σ prog rank Hrank γ2 P2 S2 Q2 NF2) as F2.
      pose proof (proj1 (proj2 (proj1 F1))) as St1; pose proof (proj1 (proj2 (proj1 F2))) as St2.
      assert (Sur : bSurjective (length (scomps d1)) π)
        by (apply (bInjective_bSurjective Bf); intros x y _ _ E; exact (Inj x y E)).
      apply (final_agree K_eq_dec Σ prog rank Hrank Hwb HTI HCom); try assumption.
      - exact (ledger_rootinj Σ prog γ1 rs1 d1 L1 St1 NF1).
      - intros n n' f f' Hn Pn Hn' Pn' E.
        exact (ledger_rootinj Σ prog γ2 rs2 d2 L2 St2 NF2 n n' f f' Hn Pn Hn' Pn' (Inj _ _ E)).
      - intros n1 f1 Hn1 Pn1.
        destruct (final_slab Σ prog γ1 rs1 d1 n1 f1 L1 St1 NF1 Hn1 Pn1) as (_ & _ & Cs1).
        assert (Hp : slab rs1 d1 n1 < length (scomps d1)) by (apply nth_error_Some; congruence).
        destruct (Sur _ Hp) as (q & Hq & Eq).
        assert (Cs2 : nth_error (scomps d2) q = Some (fcomp f1)) by (rewrite Hπ, Eq; exact Cs1).
        destruct (root_at Σ γ2 rs2 d2 q _ L2 Cs2) as (n2 & f2 & Hf2 & Pf2 & Sl2 & Cf2).
        exists n2, f2; split; [exact Hf2|]; split; [exact Pf2|]; split; [rewrite Sl2; exact Eq | exact Cf2].
      - intros n2 f2 Hn2 Pn2.
        destruct (final_slab Σ prog γ2 rs2 d2 n2 f2 L2 St2 NF2 Hn2 Pn2) as (_ & _ & Cs2).
        rewrite Hπ in Cs2.
        destruct (root_at Σ γ1 rs1 d1 _ _ L1 Cs2) as (n1 & f1 & Hf1 & Pf1 & Sl1 & Cf1).
        exists n1, f1; split; [exact Hf1|]; split; [exact Pf1|]; split; [exact Sl1 | exact Cf1].
    Qed.

    Lemma erun_inv0 pfix pgive user B (γ : State) rs log :
      ERun pfix pgive (@init K Σ C) [] user B γ rs log ->
      Ledger γ rs (eff user log) /\ PInv γ /\ SLInv γ.
    Proof.
      intros R.
      assert (SL0 : SLInv (@init K Σ C)) by (split; intros; discriminate).
      exact (erun_inv pfix pgive _ _ _ _ _ _ _ [] R (ledger_init Σ) (pinv_init K_eq_dec Σ prog) SL0).
    Qed.

    (** Two supervised executions, under any policies and budgets, whose
        user inputs and give-ups leave the same survivors, agree. *)
    Theorem esc_agree pfix1 pgive1 pfix2 pgive2 user1 user2 B1 B2 (γ1 γ2 : State) rs1 rs2 log1 log2 :
      ERun pfix1 pgive1 (@init K Σ C) [] user1 B1 γ1 rs1 log1 ->
      ERun pfix2 pgive2 (@init K Σ C) [] user2 B2 γ2 rs2 log2 ->
      scomps (eff user1 log1) = scomps (eff user2 log2) ->
      quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
      AgreeL Σ (slab rs1 (eff user1 log1)) (slab rs2 (eff user2 log2)) γ1 γ2.
    Proof.
      intros R1 R2 Es Q1 Q2 NF1 NF2.
      destruct (erun_inv0 _ _ _ _ _ _ _ R1) as (L1 & P1 & S1).
      destruct (erun_inv0 _ _ _ _ _ _ _ R2) as (L2 & P2 & S2).
      exact (agree_ledgers γ1 γ2 rs1 rs2 _ _ L1 P1 S1 L2 P2 S2 Es Q1 Q2 NF1 NF2).
    Qed.

    (** The same when the survivors are only a permutation of each other. *)
    Theorem esc_agree_perm pfix1 pgive1 pfix2 pgive2 user1 user2 B1 B2 (γ1 γ2 : State) rs1 rs2 log1 log2 :
      ERun pfix1 pgive1 (@init K Σ C) [] user1 B1 γ1 rs1 log1 ->
      ERun pfix2 pgive2 (@init K Σ C) [] user2 B2 γ2 rs2 log2 ->
      Permutation (scomps (eff user1 log1)) (scomps (eff user2 log2)) ->
      quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
      exists π : nat -> nat, (forall x y, π x = π y -> x = y) /\
        AgreeL Σ (slab rs1 (eff user1 log1)) (fun n => π (slab rs2 (eff user2 log2) n)) γ1 γ2.
    Proof.
      intros R1 R2 Es Q1 Q2 NF1 NF2.
      destruct (erun_inv0 _ _ _ _ _ _ _ R1) as (L1 & P1 & S1).
      destruct (erun_inv0 _ _ _ _ _ _ _ R2) as (L2 & P2 & S2).
      exact (agree_ledgers_perm γ1 γ2 rs1 rs2 _ _ L1 P1 S1 L2 P2 S2 Es Q1 Q2 NF1 NF2).
    Qed.

    (** And with a plain installation of the survivors. *)
    Corollary esc_static pfix pgive user B (γ γs : State) rs rss log :
      ERun pfix pgive (@init K Σ C) [] user B γ rs log ->
      DRun (@init K Σ C) [] (map IIns (scomps (eff user log))) γs rss ->
      quiet K_eq_dec Σ prog γ -> quiet K_eq_dec Σ prog γs -> NoFailed Σ γ -> NoFailed Σ γs ->
      AgreeL Σ (slab rs (eff user log)) (slab rss (map IIns (scomps (eff user log)))) γ γs.
    Proof.
      intros R Rs Q Qs NF NFs.
      destruct (erun_inv0 _ _ _ _ _ _ _ R) as (L1 & P1 & S1).
      assert (SL0 : SLInv (@init K Σ C)) by (split; intros; discriminate).
      destruct (drun_inv K_eq_dec Σ prog rank Hrank Total Hwb HUI HTI
                  HRI HCom _ _ _ _ _ [] Rs (ledger_init Σ) (pinv_init K_eq_dec Σ prog) SL0) as (L2 & P2 & S2).
      cbn [app] in L2.
      apply (agree_ledgers γ γs rs rss _ _ L1 P1 S1 L2 P2 S2); try assumption.
      rewrite scomps_static; reflexivity.
    Qed.

    (** The survivors: the user's, less the roots given up. *)
    Lemma esc_scomps user log :
      scomps (eff user log) =
      keepi (fun i => live_ix user i && negb (existsb (Nat.eqb i) (gives log))) (icomps user) 0.
    Proof.
      unfold scomps, eff; rewrite icomps_app.
      assert (Hm : forall l : list nat, icomps (map (@IDis C) l) = []).
      { induction l; [reflexivity | exact IHl]. }
      rewrite Hm, app_nil_r; apply keepi_ext; intros i.
      unfold live_ix; rewrite existsb_app, negb_orb; f_equal; f_equal.
      induction (gives log) as [|g gs IH]; [reflexivity|]; cbn; rewrite IH; reflexivity.
    Qed.

    Corollary esc_same_gives pfix1 pgive1 pfix2 pgive2 user B1 B2 (γ1 γ2 : State) rs1 rs2 log1 log2 :
      ERun pfix1 pgive1 (@init K Σ C) [] user B1 γ1 rs1 log1 ->
      ERun pfix2 pgive2 (@init K Σ C) [] user B2 γ2 rs2 log2 ->
      (forall i, In i (gives log1) <-> In i (gives log2)) ->
      quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
      AgreeL Σ (slab rs1 (eff user log1)) (slab rs2 (eff user log2)) γ1 γ2.
    Proof.
      intros R1 R2 Eg; apply (esc_agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 R2).
      rewrite !esc_scomps; apply keepi_ext; intros i; f_equal; f_equal.
      destruct (existsb (Nat.eqb i) (gives log1)) eqn:E1, (existsb (Nat.eqb i) (gives log2)) eqn:E2;
        try reflexivity; exfalso.
      - apply existsb_exists in E1 as (x & Hx & Ex); apply Nat.eqb_eq in Ex; subst x.
        apply Eg in Hx; assert (existsb (Nat.eqb i) (gives log2) = true)
          by (apply existsb_exists; exists i; split; [exact Hx | apply Nat.eqb_refl]); congruence.
      - apply existsb_exists in E2 as (x & Hx & Ex); apply Nat.eqb_eq in Ex; subst x.
        apply Eg in Hx; assert (existsb (Nat.eqb i) (gives log1) = true)
          by (apply existsb_exists; exists i; split; [exact Hx | apply Nat.eqb_refl]); congruence.
    Qed.
  End Agree.

  (** ** OTP escalation as a policy

      Each component's fibers are in the charge of a supervision node
      ([sv]); [chain j] lists node [j] and its ancestors, up to the top. A
      fix answers a failed fiber [n]: it resets [n], or restarts [n] or one
      of its ancestor fibers (an upper node restarting the subtree), and is
      paid by the first node of [n]'s chain that still has budget. A root
      is given up only when one of its fibers has failed and every node of
      that fiber's chain is exhausted. *)
  Section OTP.
    Variable sv : C -> nat.
    Variable chain : nat -> list nat.

    Definition failed_at (γ : State) (n : nat) : Prop :=
      exists f e, fibers γ n = Some f /\ life f = Inactive Σ (Some e).

    (** [m] is [n] or an ancestor of [n]. *)
    Inductive AncEq (γ : State) : nat -> nat -> Prop :=
    | anc_refl n : AncEq γ n n
    | anc_up m n p f : fibers γ n = Some f -> fparent f = Some p -> AncEq γ m p -> AncEq γ m n.

    Definition payer (B : nat -> nat) (cs : list nat) (j : nat) : Prop :=
      exists pre post, cs = pre ++ j :: post /\ Forall (fun j' => B j' = 0) pre.

    Definition otp_fix (γ : State) (rs : list nat) (B : nat -> nat) (a : Act) (j : nat) : Prop :=
      exists n f, failed_at γ n /\ fibers γ n = Some f /\ AncEq γ (atarget a) n /\
        (a = ARestart (atarget a) \/ a = AReset n) /\ payer B (chain (sv (fcomp f))) j.

    Definition otp_give (γ : State) (rs : list nat) (B : nat -> nat) (i : nat) : Prop :=
      exists r n f, nth_error rs i = Some r /\ failed_at γ n /\ fibers γ n = Some f /\ AncEq γ r n /\
        Forall (fun j => B j = 0) (chain (sv (fcomp f))).

    Local Notation ORun := (ERun otp_fix otp_give).

    Lemma payer_in B cs j : payer B cs j -> In j cs.
    Proof. intros (pre & post & -> & _); apply in_app_iff; right; left; reflexivity. Qed.

    (** Fixes are paid by nodes of the tree, so they are at most the sum of
        the budgets of the nodes below [N]. *)
    Corollary otp_budget N (γ : State) rs user B γ' rs' log :
      (forall c j, In j (chain (sv c)) -> j < N) ->
      ORun γ rs user B γ' rs' log -> nfix log <= bsum B N.
    Proof.
      intros HN; apply erun_budget; intros γ0 rs0 B0 a j (n & f & _ & _ & _ & _ & Hp).
      exact (HN _ _ (payer_in _ _ _ Hp)).
    Qed.

    (** The supervisor acts only on failure, locally: if it acts at all, some
        state the run passes through has a failed fiber. No reachability
        from [init] and no premise on the program are needed. *)
    Theorem otp_acts_only_on_failure (γ : State) rs user B γ' rs' log :
      ORun γ rs user B γ' rs' log ->
      log <> [] ->
      exists ls γ0, run_labels K_eq_dec Σ prog γ ls = Some γ0 /\ ~ NoFailed Σ γ0.
    Proof.
      induction 1 as [γ rs B|γ rs user B ℓ γ1 γ2 rs2 log _ Hs _ IH
                     |γ rs x user B ℓ γ1 γ2 rs2 log _ Hs _ IH
                     |γ rs user B a j γ1 γ2 rs2 log Hp _ _ _ _
                     |γ rs user B i n γ1 γ2 rs2 log Hp _ _ _ _]; intros Hne.
      - congruence.
      - destruct (IH Hne) as (ls & γ0 & H & NF); exists (ℓ :: ls), γ0; cbn [run_labels]; rewrite Hs; auto.
      - destruct (IH Hne) as (ls & γ0 & H & NF); exists (ℓ :: ls), γ0; cbn [run_labels]; rewrite Hs; auto.
      - destruct Hp as (m & f & (f0 & e & Hf0 & Hl) & _).
        exists [], γ; split; [reflexivity|]; intros NF; exact (NF m f0 e Hf0 Hl).
      - destruct Hp as (r & m & f & _ & (f0 & e & Hf0 & Hl) & _).
        exists [], γ; split; [reflexivity|]; intros NF; exact (NF m f0 e Hf0 Hl).
    Qed.

    (** Without failures the supervisor never acts: the global form. Its
        premise asks every reachable state of the program, under any input
        and schedule, to have no failed fiber; it is false for any program
        that can fail (for the table of [EscalateEx.Schedule]:
        [otp_no_fail_premise_false]), and then the theorem says nothing even
        about runs that meet no failure. [otp_acts_only_on_failure] is the
        local form. *)
    Theorem otp_no_fail (γ : State) rs user B γ' rs' log ls :
      run_labels K_eq_dec Σ prog (@init K Σ C) ls = Some γ ->
      (forall γ0, Reachable K_eq_dec Σ prog γ0 -> NoFailed Σ γ0) ->
      ORun γ rs user B γ' rs' log -> log = [] /\ gives log = [].
    Proof.
      intros Hls NF R; revert ls Hls.
      induction R as [γ rs B|γ rs user B ℓ γ1 γ2 rs2 log _ Hs _ IH
                     |γ rs x user B ℓ γ1 γ2 rs2 log _ Hs _ IH
                     |γ rs user B a j γ1 γ2 rs2 log Hp _ _ _ _
                     |γ rs user B i n γ1 γ2 rs2 log Hp _ _ _ _]; intros ls Hls.
      - split; reflexivity.
      - apply (IH (ls ++ [ℓ])); rewrite (rl_app _ ls [ℓ]), Hls; cbn [run_labels]; rewrite Hs; reflexivity.
      - apply (IH (ls ++ [ℓ])); rewrite (rl_app _ ls [ℓ]), Hls; cbn [run_labels]; rewrite Hs; reflexivity.
      - exfalso; destruct Hp as (m & f & (f0 & e & Hf0 & Hl) & _).
        exact (NF γ (ex_intro _ ls Hls) m f0 e Hf0 Hl).
      - exfalso; destruct Hp as (r & m & f & _ & (f0 & e & Hf0 & Hl) & _).
        exact (NF γ (ex_intro _ ls Hls) m f0 e Hf0 Hl).
    Qed.
  End OTP.
End Escalate.
