(** * Loading does not depend on call-time references (edsl/PARTS.md, P-6)

    A plugin that declares [#:late (llm)] reads a reference, not a service:
    the payload asks the reference when it is called, and the answer is the
    service of that moment, or nothing. A resource's [acquire] is payload
    code too and may ask while the fiber loads. PARTS.md 3.2 rules that a
    reference answers nothing until the fiber it belongs to is Active, so
    that loading cannot depend on whether the service came early or late.
    This file states and proves that.

    The runtime is modelled over the core calculus as in [AsyncAcquire.v].
    An operation of a program is a payload [Pay]: it asks references, any
    number of times, and settles on an operation of the service. A step
    [RIssue] starts it, each [RGet] answers one question from the state of
    that moment (other fibers move in between), and [RCommit] performs the
    operation it settled on. What a reference answers is a parameter
    [ans], a function of the whole runtime state: no assumption is made on
    how services get into cells ([cell-set] in a child fiber, or anything
    else). References are [Own i], the [i]-th cell or view of the loading
    fiber itself, or [Foreign m i], one that belongs to fiber [m].

    Two premises:
    - [Gated ans]: a Loading fiber's own references answer [None] (the
      rule of PARTS.md 3.2; [gate_gated], [look_gated] for cells and views);
    - [OwnOnly]: an acquisition asks only its fiber's own references. The
      front end sees to it for the references it is handed (a block that
      captures one gets a view of its own); reaching one through another
      handle is a payload obligation.

    The reference semantics is the core calculus over the service [Late],
    whose operations are payloads run with every answer [None] ([blind]).

    - [rstep_core], [rrun_core]: a runtime step is a core step over [Late],
      or leaves the core state alone. So every core theorem applies, in
      particular a load fails or succeeds as the core says, where no
      reference exists;
    - [late_irrelevant]: two gated answer functions, however different,
      take the same labels to the same state;
    - [rquiet_core]: a runtime state where nothing can move has nothing in
      flight and is quiet in the core;
    - [late_confluence]: two runs with the same inputs that end quiet with
      no failed fiber agree, under any schedule and with any two gated
      answer functions.

    Both premises are needed ([Examples] at the end): with a foreign
    reference, or with an own one that is not gated, two quiet runs with
    the same inputs and no failure register different tools.

    Not covered: reactions (their acquisitions ask the outer fiber's
    references, which are open, so [OwnOnly] fails for them, and the
    confluence theorem has no reactions anyway), and what a closure does
    with the service once the fiber is Active.

    Nothing in the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery
  Progress Confluence SpawnConf Dynamic Compose Summary Services.Registry Examples.Basic.
From CordisErr Require Import AsyncAcquire.
Import ListNotations.

(** ** Payloads *)
Inductive Ref : Type :=
| Own (i : nat)
| Foreign (m i : nat).

Section LateRef.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) (V : Type) {C : Type}.

  Inductive Pay : Type :=
  | Ret (a : Op Σ)
  | Get (r : Ref) (κ : option V -> Pay).

  (** What the payload settles on if no reference ever answers. *)
  Fixpoint blind (p : Pay) : Op Σ :=
    match p with Ret a => a | Get _ κ => blind (κ None) end.

  Inductive OwnOnly : Pay -> Prop :=
  | oo_ret a : OwnOnly (Ret a)
  | oo_get i κ : (forall o, OwnOnly (κ o)) -> OwnOnly (Get (Own i) κ).

  Definition Late : Service :=
    {| St := St Σ; st_eq := @st_eq Σ; st_eq_equiv := st_eq_equiv Σ;
       Op := Pay; Out := Out Σ;
       run := fun p t s => run (blind p) t s |}.

  Context (prog : C -> @Component K Late C).

  Local Notation State := (@State K Late C).
  Local Notation Label := (@Label C).
  Local Notation fibers := (fibers Late).
  Local Notation life := (life Late).
  Local Notation step := (step K_eq_dec Late prog).
  Local Notation WF := (WF K_eq_dec Late prog).
  Local Notation Prov := (Prov Late prog).

  (** ** The runtime *)
  Definition Pend : Type := nat -> option Pay.
  Definition RState : Type := (State * Pend)%type.
  Definition Answers : Type := State -> nat -> Ref -> option V.

  Definition rinit : RState := (@init K Late C, fun _ => None).

  Definition pupd (q : Pend) (n : nat) (o : option Pay) : Pend :=
    fun m => if Nat.eqb m n then o else q m.

  Inductive RLabel : Type :=
  | RIssue (n : nat)
  | RGet (n : nat)
  | RCommit (n : nat)
  | RCore (ℓ : Label).

  (** The rule of [load_step] for an operation at [k], performing [a], the
      operation the payload [p] settled on ([load_op] says it is that
      rule). The log records the payload. *)
  Definition commit (γ : State) (n : nat) (f : @Fiber K Late C) (k : K) (p : Pay)
      (κ : Out Σ -> @Prog K Late C) (acc : list (@Undo K Late)) (w : @View K) (a : Op Σ) : State :=
    let fail z := set_life Late γ n f (Unloading Late acc w (Some z)) in
    let rp :=
      if kmem K_eq_dec k (deps Late (prog (comp Late f))) then lookup_view K_eq_dec k w
      else match binds Late γ k with
           | Some b => if Nat.eqb (owner Late b) n then Some (pid Late b) else None
           | None => None
           end in
    match rp, binds Late γ k with
    | Some x, Some b =>
        if Nat.eqb (pid Late b) x then
          match run a (next Late γ) (bst Late b) with
          | Some (s', g, o) =>
              let γ1 := bump Late (log_op Late (with_binds Late γ
                          (bupd K_eq_dec Late (binds Late γ) k
                             (Some (mkBinding Late (pid Late b) (owner Late b) s'))))
                          (next Late γ) p) in
              set_life Late γ1 n f (Loading Late (κ o) (UOp Late k x (next Late γ) g :: acc) w)
          | None => set_life Late (bump Late γ) n f (Unloading Late acc w (Some EOp))
          end
        else fail EUnresolved
    | _, _ => fail EUnresolved
    end.

  Lemma load_op (γ : State) n f k p κ acc w :
    load_step K_eq_dec Late prog γ n f (POp (Σ := Late) k p κ) acc w =
    commit γ n f k p κ acc w (blind p).
  Proof. reflexivity. Qed.

  Definition at_op (γ : State) (n : nat) : bool :=
    match fibers γ n with
    | Some f => match life f with Loading _ (POp _ _ _) _ _ => true | _ => false end
    | None => false
    end.

  Definition pending (q : Pend) (n : nat) : bool :=
    match q n with Some _ => true | None => false end.

  (** An operation goes through issue and commit; while it is in flight
      its fiber neither diverts nor restarts. *)
  Definition blocked (γ : State) (q : Pend) (ℓ : Label) : bool :=
    match ℓ with
    | LStep n => at_op γ n || pending q n
    | LDivert n | ORestart n => pending q n
    | _ => false
    end.

  Definition rstep (ans : Answers) (σ : RState) (ℓ : RLabel) : option RState :=
    let (γ, q) := σ in
    match ℓ with
    | RIssue n =>
        match q n, fibers γ n with
        | None, Some f =>
            match life f with
            | Loading _ (POp _ p _) _ _ => Some (γ, pupd q n (Some p))
            | _ => None
            end
        | _, _ => None
        end
    | RGet n =>
        match q n with
        | Some (Get r κ) => Some (γ, pupd q n (Some (κ (ans γ n r))))
        | _ => None
        end
    | RCommit n =>
        match q n, fibers γ n with
        | Some (Ret a), Some f =>
            match life f with
            | Loading _ (POp k p κ) acc w =>
                Some (commit γ n f k p κ acc w a, pupd q n None)
            | _ => None
            end
        | _, _ => None
        end
    | RCore ℓ =>
        if blocked γ q ℓ then None
        else match step γ ℓ with Some γ' => Some (γ', q) | None => None end
    end.

  Fixpoint rrun (ans : Answers) (σ : RState) (ls : list RLabel) : option RState :=
    match ls with
    | [] => Some σ
    | ℓ :: ls' => match rstep ans σ ℓ with Some σ' => rrun ans σ' ls' | None => None end
    end.

  (** ** The two premises *)
  Definition Gated (ans : Answers) : Prop :=
    forall (γ : State) n f P acc w i,
      fibers γ n = Some f -> life f = Loading Late P acc w -> ans γ n (Own i) = None.

  Hypothesis HOwn : forall c k p, OpAt Late k p (body Late (prog c)) -> OwnOnly p.

  (** Any contents at all, behind the gate, are gated. *)
  Definition active (γ : State) (n : nat) : bool :=
    match fibers γ n with Some f => is_active Late (life f) | None => false end.

  Definition gate (content : State -> nat -> nat -> option V) : Answers :=
    fun γ n r => let (m, i) := match r with Own i => (n, i) | Foreign m i => (m, i) end in
                 if active γ m then content γ m i else None.

  Lemma gate_gated content : Gated (gate content).
  Proof.
    intros γ n f P acc w i Hn Hl; unfold gate, active; rewrite Hn, Hl; reflexivity.
  Qed.

  (** Cells and views: [src γ m i] is the reference the [i]-th one of [m]
      is a view of, [None] for a cell, whose slot is [slot γ m i]. A view
      answers when the fibers of the whole chain are Active. *)
  Fixpoint look (src : State -> nat -> nat -> option (nat * nat)) (slot : State -> nat -> nat -> option V)
      (fuel : nat) (γ : State) (m i : nat) : option V :=
    if active γ m then
      match src γ m i with
      | None => slot γ m i
      | Some (m', i') => match fuel with 0 => None | S fuel' => look src slot fuel' γ m' i' end
      end
    else None.

  Lemma look_gated src slot fuel :
    Gated (fun γ n r => match r with
                        | Own i => look src slot fuel γ n i
                        | Foreign m i => look src slot fuel γ m i
                        end).
  Proof.
    intros γ n f P acc w i Hn Hl; destruct fuel; cbn [look]; unfold active; rewrite Hn, Hl; reflexivity.
  Qed.

  (** ** The invariant: an acquisition in flight has seen nothing *)
  Definition Flying (γ : State) (n : nat) (p' : Pay) : Prop :=
    exists f k p κ acc w, fibers γ n = Some f /\ life f = Loading Late (POp (Σ := Late) k p κ) acc w /\
      blind p' = blind p /\ OwnOnly p'.

  Record RInv (σ : RState) : Prop := {
    ri_wf : WF (fst σ);
    ri_prov : Prov (fst σ);
    ri_fly : forall n p', snd σ n = Some p' -> Flying (fst σ) n p'
  }.

  Lemma rinv_init : RInv rinit.
  Proof.
    split; [exact (wf_init K_eq_dec Late prog) | exact (prov_init Late prog) | intros n p' H; discriminate].
  Qed.

  Lemma flying_frame (γ γ' : State) ℓ n p' :
    WF γ -> step γ ℓ = Some γ' -> other n ℓ = true -> Flying γ n p' -> Flying γ' n p'.
  Proof.
    intros W H O (f & k & p & κ & acc & w & Hn & Hl & B & Oo).
    destruct (loading_frame K_eq_dec Late prog γ γ' ℓ n f _ acc w W H O Hn Hl) as (f' & Hn' & Hl').
    exists f', k, p, κ, acc, w; repeat split; assumption.
  Qed.

  Lemma blocked_other (γ : State) q ℓ n p' : blocked γ q ℓ = false -> q n = Some p' -> other n ℓ = true.
  Proof.
    intros B Hq; destruct ℓ; cbn in *; try reflexivity;
      apply negb_true_iff, Nat.eqb_neq; intros ->; unfold pending in B; rewrite Hq in B;
      try rewrite orb_true_r in B; discriminate.
  Qed.

  (** What a runtime step is in the core. *)
  Definition core_of (ℓ : RLabel) : option Label :=
    match ℓ with
    | RIssue _ | RGet _ => None
    | RCommit n => Some (LStep n)
    | RCore ℓ => Some ℓ
    end.

  Definition cstep (γ : State) (o : option Label) : option State :=
    match o with None => Some γ | Some ℓ => step γ ℓ end.

  (** ** Every runtime step is a core step *)
  Theorem rstep_core (ans : Answers) (σ σ' : RState) ℓ :
    RInv σ -> rstep ans σ ℓ = Some σ' -> cstep (fst σ) (core_of ℓ) = Some (fst σ').
  Proof.
    destruct σ as [γ q]; intros I H; destruct ℓ as [n|n|n|ℓ]; cbn [rstep core_of cstep fst] in *.
    - destruct (q n); [discriminate|]; destruct (fibers γ n) as [f|]; [|discriminate].
      destruct (life f) as [|[] acc w| |]; try discriminate; injection H as <-; reflexivity.
    - destruct (q n) as [[|r κ]|]; try discriminate; injection H as <-; reflexivity.
    - destruct (q n) as [[a|]|] eqn:Hq; try discriminate.
      destruct (ri_fly _ I n _ Hq) as (f & k & p & κ & acc & w & Hn & Hl & B & _); cbn [fst] in Hn.
      rewrite Hn, Hl in H; injection H as <-; cbn [fst Calculus.step].
      rewrite Hn, Hl; cbn [may_step]; rewrite load_op, <- B; reflexivity.
    - destruct (blocked γ q ℓ); [discriminate|].
      destruct (step γ ℓ); [injection H as <-; reflexivity | discriminate].
  Qed.

  Theorem rinv_step (ans : Answers) (σ σ' : RState) ℓ :
    Gated ans -> RInv σ -> rstep ans σ ℓ = Some σ' -> RInv σ'.
  Proof.
    intros HG I H; pose proof (rstep_core ans σ σ' ℓ I H) as Hc.
    destruct σ as [γ q]; pose proof I as [W PV Fl]; cbn [fst snd] in *.
    assert (Inv' : WF (fst σ') /\ Prov (fst σ')).
    { destruct (core_of ℓ) as [l|]; cbn [cstep] in Hc.
      - split; [exact (preservation K_eq_dec Late prog _ _ _ W Hc) | exact (prov_step K_eq_dec Late prog _ _ _ W PV Hc)].
      - injection Hc as <-; split; assumption. }
    destruct Inv' as [W' PV']; split; [exact W' | exact PV' |].
    intros m p' Hm; destruct ℓ as [n|n|n|ℓ]; cbn [rstep core_of cstep] in *.
    - destruct (q n) eqn:Hq; [discriminate|]; destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [|[| |k p κ| |] acc w| |] eqn:Hl; try discriminate; injection H as <-.
      cbn [fst snd] in *; unfold pupd in Hm; destruct (Nat.eqb_spec m n) as [->|_]; [|exact (Fl m p' Hm)].
      injection Hm as <-; exists f, k, p, κ, acc, w; repeat split; try assumption.
      exact (HOwn _ k p (loading_op Late prog γ n f k p κ acc w PV Hn Hl)).
    - destruct (q n) as [[|r κ]|] eqn:Hq; try discriminate; injection H as <-.
      cbn [fst snd] in *; unfold pupd in Hm; destruct (Nat.eqb_spec m n) as [->|_]; [|exact (Fl m p' Hm)].
      destruct (Fl n _ Hq) as (f & k & p & κ0 & acc & w & Hn & Hl & B & Oo).
      inversion Oo as [|i κ' Hκ E]; subst.
      injection Hm as <-; exists f, k, p, κ0, acc, w; repeat split; try assumption; [|apply Hκ].
      rewrite (HG γ n f _ acc w i Hn Hl); exact B.
    - destruct (q n) as [[a|]|] eqn:Hq; try discriminate.
      destruct (fibers γ n) as [f|]; [|discriminate].
      destruct (life f) as [|[| |k p κ| |] acc w| |]; try discriminate; injection H as <-.
      cbn [fst snd] in *; unfold pupd in Hm; destruct (Nat.eqb_spec m n) as [->|Ne]; [discriminate|].
      apply (flying_frame γ _ (LStep n) m p' W Hc); [|exact (Fl m p' Hm)].
      cbn; apply negb_true_iff, Nat.eqb_neq; intros E; exact (Ne (eq_sym E)).
    - destruct (blocked γ q ℓ) eqn:Bl; [discriminate|].
      destruct (step γ ℓ) as [γ'|] eqn:Hs; [|discriminate]; injection H as <-; cbn [fst snd] in *.
      exact (flying_frame γ γ' ℓ m p' W Hs (blocked_other γ q ℓ m p' Bl Hm) (Fl m p' Hm)).
  Qed.

  Lemma rinv_run (ans : Answers) ls : forall σ σ', Gated ans -> RInv σ -> rrun ans σ ls = Some σ' -> RInv σ'.
  Proof.
    induction ls as [|ℓ ls IH]; intros σ σ' HG I H; cbn in H; [injection H as <-; exact I|].
    destruct (rstep ans σ ℓ) as [σ1|] eqn:Hs; [|discriminate].
    exact (IH σ1 σ' HG (rinv_step ans σ σ1 ℓ HG I Hs) H).
  Qed.

  Fixpoint core_labels (ls : list RLabel) : list Label :=
    match ls with
    | [] => []
    | ℓ :: ls' => match core_of ℓ with Some l => l :: core_labels ls' | None => core_labels ls' end
    end.

  Theorem rrun_core (ans : Answers) ls : forall σ σ', Gated ans -> RInv σ -> rrun ans σ ls = Some σ' ->
    run_labels K_eq_dec Late prog (fst σ) (core_labels ls) = Some (fst σ').
  Proof.
    induction ls as [|ℓ ls IH]; intros σ σ' HG I H; cbn in H |- *; [injection H as <-; reflexivity|].
    destruct (rstep ans σ ℓ) as [σ1|] eqn:Hs; [|discriminate].
    pose proof (rstep_core ans σ σ1 ℓ I Hs) as Hc.
    pose proof (IH σ1 σ' HG (rinv_step ans σ σ1 ℓ HG I Hs) H) as Hr.
    destruct (core_of ℓ) as [l|]; cbn [cstep] in Hc; cbn [run_labels].
    - rewrite Hc; exact Hr.
    - injection Hc as ->; exact Hr.
  Qed.

  (** ** What the references answer makes no difference *)
  Lemma rstep_irrelevant (ans1 ans2 : Answers) (σ : RState) ℓ :
    Gated ans1 -> Gated ans2 -> RInv σ -> rstep ans1 σ ℓ = rstep ans2 σ ℓ.
  Proof.
    destruct σ as [γ q]; intros H1 H2 I; destruct ℓ as [n|n|n|ℓ]; try reflexivity; cbn [rstep].
    destruct (q n) as [[a|r κ]|] eqn:Hq; try reflexivity.
    destruct (ri_fly _ I n _ Hq) as (f & k & p & κ0 & acc & w & Hn & Hl & _ & Oo); cbn [fst] in Hn.
    inversion Oo as [|i κ' _ E]; subst.
    rewrite (H1 γ n f _ acc w i Hn Hl), (H2 γ n f _ acc w i Hn Hl); reflexivity.
  Qed.

  Theorem late_irrelevant (ans1 ans2 : Answers) ls :
    Gated ans1 -> Gated ans2 -> rrun ans1 rinit ls = rrun ans2 rinit ls.
  Proof.
    intros H1 H2; generalize rinv_init; generalize rinit.
    induction ls as [|ℓ ls IH]; intros σ I; cbn; [reflexivity|].
    rewrite <- (rstep_irrelevant ans1 ans2 σ ℓ H1 H2 I).
    destruct (rstep ans1 σ ℓ) as [σ1|] eqn:Hs; [|reflexivity].
    exact (IH σ1 (rinv_step ans1 σ σ1 ℓ H1 I Hs)).
  Qed.

  (** ** Nothing hangs *)
  Definition internal (ℓ : RLabel) : Prop :=
    match ℓ with RCore l => is_lifecycle l | _ => True end.

  Definition rquiet (ans : Answers) (σ : RState) : Prop :=
    forall ℓ, internal ℓ -> rstep ans σ ℓ = None.

  Theorem rquiet_core (ans : Answers) (σ : RState) :
    RInv σ -> rquiet ans σ -> (forall n, snd σ n = None) /\ quiet K_eq_dec Late prog (fst σ).
  Proof.
    destruct σ as [γ q]; intros I Q; cbn [fst snd].
    assert (N : forall n, q n = None).
    { intros n; destruct (q n) as [[a|r κ]|] eqn:Hq; [| |reflexivity]; exfalso.
      - destruct (ri_fly _ I n _ Hq) as (f & k & p & κ & acc & w & Hn & Hl & _); cbn [fst] in Hn.
        specialize (Q (RCommit n) Logic.I); cbn in Q; rewrite Hq, Hn, Hl in Q; discriminate.
      - specialize (Q (RGet n) Logic.I); cbn in Q; rewrite Hq in Q; discriminate. }
    split; [exact N|]; intros n ℓ Hin.
    assert (Bl : blocked γ q ℓ = false).
    { destruct ℓ as [| | | |m|m| | | | | | |m]; cbn; unfold pending; rewrite ?N; try reflexivity.
      rewrite orb_false_r; unfold at_op.
      destruct (fibers γ m) as [f|] eqn:Hf; [|reflexivity].
      destruct (life f) as [|[] acc w| |] eqn:Hl; try reflexivity; exfalso.
      specialize (Q (RIssue m) Logic.I); cbn in Q; rewrite N, Hf, Hl in Q; discriminate. }
    specialize (Q (RCore ℓ) (ex_intro _ n Hin)); cbn in Q; rewrite Bl in Q.
    destruct (step γ ℓ); [discriminate | reflexivity].
  Qed.

  (** ** Confluence *)

  (** Runs that take the orchestrator's inputs in order ([Dynamic.DRun]). *)
  Inductive RDRun (ans : Answers) : RState -> list nat -> list (@Input C) -> RState -> list nat -> Prop :=
  | rd_nil σ rs : RDRun ans σ rs [] σ rs
  | rd_int σ rs ins ℓ σ1 σ2 rs2 :
      internal ℓ -> rstep ans σ ℓ = Some σ1 -> RDRun ans σ1 rs ins σ2 rs2 -> RDRun ans σ rs ins σ2 rs2
  | rd_orch σ rs x ins ℓ σ1 σ2 rs2 :
      olabel rs x = Some ℓ -> rstep ans σ (RCore ℓ) = Some σ1 ->
      RDRun ans σ1 (radd Late rs (fst σ) x) ins σ2 rs2 -> RDRun ans σ rs (x :: ins) σ2 rs2.

  Lemma rd_ints (ans : Answers) ls : forall σ σ' rs,
    Forall internal ls -> rrun ans σ ls = Some σ' -> RDRun ans σ rs [] σ' rs.
  Proof.
    induction ls as [|ℓ ls IH]; intros σ σ' rs F H; cbn in H; [injection H as <-; apply rd_nil|].
    inversion F as [|? ? Hi F']; subst.
    destruct (rstep ans σ ℓ) as [σ1|] eqn:Hs; [|discriminate].
    exact (rd_int ans σ rs [] ℓ σ1 σ' rs Hi Hs (IH σ1 σ' rs F' H)).
  Qed.

  Theorem rdrun_core (ans : Answers) σ rs ins σ' rs' :
    Gated ans -> RInv σ -> RDRun ans σ rs ins σ' rs' ->
    DRun K_eq_dec Late prog (fst σ) rs ins (fst σ') rs' /\ RInv σ'.
  Proof.
    intros HG I R; induction R as [σ rs|σ rs ins ℓ σ1 σ2 rs2 Hi Hs R IH|σ rs x ins ℓ σ1 σ2 rs2 Ho Hs R IH].
    - split; [apply dr_nil | exact I].
    - destruct (IH (rinv_step ans σ σ1 ℓ HG I Hs)) as [D I']; split; [|exact I'].
      pose proof (rstep_core ans σ σ1 ℓ I Hs) as Hc; destruct ℓ as [n|n|n|l]; cbn [core_of cstep] in Hc.
      + injection Hc as ->; exact D.
      + injection Hc as ->; exact D.
      + refine (dr_life _ _ _ _ _ _ (LStep n) _ _ _ _ Hc D); exists n; cbn; auto.
      + exact (dr_life _ _ _ _ _ _ l _ _ _ Hi Hc D).
    - destruct (IH (rinv_step ans σ σ1 _ HG I Hs)) as [D I']; split; [|exact I'].
      exact (dr_orch _ _ _ _ _ _ _ ℓ _ _ _ Ho (rstep_core ans σ σ1 _ I Hs) D).
  Qed.

  (** The hypotheses are those of [summary_confluence] for the programs
      over [Late]. There an operation [p] runs as [blind p] does over [Σ],
      by definition, so they are hypotheses on the operations performed
      when no reference answers. *)
  Theorem late_confluence G rank (ans1 ans2 : Answers) ins (σ1 σ2 : RState) rs1 rs2 :
    ConfHypsU Late prog G -> Covers Late prog G -> RankInc Late prog rank ->
    Gated ans1 -> Gated ans2 ->
    RDRun ans1 rinit [] ins σ1 rs1 -> RDRun ans2 rinit [] ins σ2 rs2 ->
    rquiet ans1 σ1 -> rquiet ans2 σ2 ->
    NoFailed Late (fst σ1) -> NoFailed Late (fst σ2) ->
    AgreeL Late (slab rs1 ins) (slab rs2 ins) (fst σ1) (fst σ2).
  Proof.
    intros H HC HR G1 G2 R1 R2 Q1 Q2 N1 N2.
    destruct (rdrun_core ans1 _ _ _ _ _ G1 rinv_init R1) as [D1 I1].
    destruct (rdrun_core ans2 _ _ _ _ _ G2 rinv_init R2) as [D2 I2].
    exact (summary_confluence K_eq_dec Late prog G rank ins _ _ rs1 rs2 H HC HR D1 D2
             (proj2 (rquiet_core ans1 σ1 I1 Q1)) (proj2 (rquiet_core ans2 σ2 I2 Q2)) N1 N2).
  Qed.
End LateRef.

(** ** Both premises are needed

    Component 0 provides the registry [tools], component 1 registers tool
    7 on it, as 1 if its reference answers and as 2 if not, component 2 is
    the call-time service: it provides key 1, which nobody declares. The
    inputs insert the three in order (fibers 0, 1, 2). [early] loads the
    service before fiber 1 asks, [late] after. *)
Module Examples.
  Definition ask (r : Ref) : Pay ΣR unit :=
    Get ΣR unit r (fun o => Ret ΣR unit (Register nat nat 7 (match o with Some _ => 1 | None => 2 end))).

  Definition ΣL : Service := Late ΣR unit.

  Definition progL (r : Ref) (c : nat) : @Component nat ΣL nat :=
    match c with
    | 0 => mkComponent [] [tools] (PProvide (Σ := ΣL) tools empty_reg PDone) []
    | 1 => mkComponent [tools] [] (POp (Σ := ΣL) tools (ask r) (fun _ => PDone)) []
    | _ => mkComponent [] [1] (PProvide (Σ := ΣL) 1 empty_reg PDone) []
    end.

  (** Is the service there? *)
  Definition here (γ : @State nat ΣL nat) (m i : nat) : option unit :=
    match visible ΣL γ 1 with Some _ => Some tt | None => None end.

  Definition gated : @Answers nat ΣR unit nat := gate ΣR unit here.
  Definition ungated : @Answers nat ΣR unit nat := fun γ n _ => here γ n 0.

  Definition ins : list (@Input nat) := [IIns 0; IIns 1; IIns 2].
  Local Notation core := (@RCore nat).
  Definition insert := map core [OInsert 0; OInsert 1; OInsert 2].
  Definition provide := map core [LBegin 0; LStep 0; LStep 0].
  Definition service := map core [LBegin 2; LStep 2; LStep 2].
  Definition acquire := [core (LBegin 1); RIssue 1; RGet 1; RCommit 1; core (LStep 1)].

  Definition early := provide ++ service ++ acquire.
  Definition late := provide ++ acquire ++ service.

  Definition runL (r : Ref) (ans : @Answers nat ΣR unit nat) ls :=
    rrun Nat.eq_dec ΣR unit (progL r) ans (rinit ΣR unit) ls.

  Definition tool7 (σ : @RState nat ΣR unit nat) : option (option nat) :=
    match binds ΣL (fst σ) tools with Some b => Some (bst ΣL b 7) | None => None end.

  (** The state a run reaches. *)
  Definition after (r : Ref) (ans : @Answers nat ΣR unit nat) ls : @RState nat ΣR unit nat :=
    match runL r ans ls with Some σ => σ | None => rinit ΣR unit end.

  (** The inputs, then [rest], end quiet with no failed fiber and tool 7
      registered as [v]. *)
  Definition Ends (r : Ref) (ans : @Answers nat ΣR unit nat) rest (v : nat) : Prop :=
    let σ := after r ans (insert ++ rest) in
    RDRun Nat.eq_dec ΣR unit (progL r) ans (rinit ΣR unit) [] ins σ [0; 1; 2] /\
    rquiet Nat.eq_dec ΣR unit (progL r) ans σ /\ NoFailed ΣL (fst σ) /\ tool7 σ = Some (Some v).

  Lemma inputs_run r ans rest σ :
    Forall internal rest -> runL r ans (insert ++ rest) = Some σ ->
    RDRun Nat.eq_dec ΣR unit (progL r) ans (rinit ΣR unit) [] ins σ [0; 1; 2].
  Proof.
    intros F H.
    eapply (rd_orch Nat.eq_dec ΣR unit (progL r) ans _ _ (IIns 0) _ (OInsert 0)); [reflexivity | reflexivity|].
    eapply (rd_orch Nat.eq_dec ΣR unit (progL r) ans _ _ (IIns 1) _ (OInsert 1)); [reflexivity | reflexivity|].
    eapply (rd_orch Nat.eq_dec ΣR unit (progL r) ans _ _ (IIns 2) _ (OInsert 2)); [reflexivity | reflexivity|].
    exact (rd_ints Nat.eq_dec ΣR unit (progL r) ans rest _ _ _ F H).
  Qed.

  Lemma internal_core (n : nat) l : In l (lifecycle_labels n) -> internal (core l).
  Proof. intros H; exists n; exact H. Qed.

  Lemma rest_internal : Forall internal early /\ Forall internal late.
  Proof.
    split; repeat (apply Forall_cons; [first [exact Logic.I
      | apply (internal_core 0); cbn; tauto | apply (internal_core 1); cbn; tauto
      | apply (internal_core 2); cbn; tauto]|]); apply Forall_nil.
  Qed.

  (** Boolean forms, for [vm_compute]. *)
  Definition none {A} (o : option A) : bool := match o with Some _ => false | None => true end.
  Lemma none_eq {A} (o : option A) : none o = true -> o = None.
  Proof. destruct o; [discriminate | reflexivity]. Qed.

  Lemma after_eq r ans ls : none (runL r ans ls) = false -> runL r ans ls = Some (after r ans ls).
  Proof. unfold after; destruct (runL r ans ls); [reflexivity | discriminate]. Qed.

  Definition failed (γ : @State nat ΣL nat) (n : nat) : bool :=
    match fibers ΣL γ n with
    | Some f => match life ΣL f with Inactive _ (Some _) => true | _ => false end
    | None => false
    end.
  Lemma no_failed γ : (forall n, failed γ n = false) -> NoFailed ΣL γ.
  Proof. intros H n f e Hf Hl; specialize (H n); unfold failed in H; rewrite Hf, Hl in H; discriminate. Qed.

  (** Three fibers, so three names to look at. *)
  Ltac ends F :=
    split; [refine (inputs_run _ _ _ _ F (after_eq _ _ _ _)); vm_compute; reflexivity|];
    split; [|split; [apply no_failed; intros [|[|[|n]]]; vm_compute; reflexivity | vm_compute; reflexivity]];
    intros [n|n|n|l] Hi;
    [ | | | destruct Hi as [n Hi]; cbn in Hi;
            repeat match type of Hi with _ \/ _ => destruct Hi as [<-|Hi] end; try contradiction ];
    apply none_eq; destruct n as [|[|[|n]]]; vm_compute; reflexivity.

  (** An own reference behind the gate: the same either way. *)
  Example own_gated_early : Ends (Own 0) gated early 2.
  Proof. ends (proj1 rest_internal). Qed.
  Example own_gated_late : Ends (Own 0) gated late 2.
  Proof. ends (proj2 rest_internal). Qed.

  (** Without the gate the time the service came shows. *)
  Example own_ungated_early : Ends (Own 0) ungated early 1.
  Proof. ends (proj1 rest_internal). Qed.
  Example own_ungated_late : Ends (Own 0) ungated late 2.
  Proof. ends (proj2 rest_internal). Qed.

  (** The gate is that of the reference's fiber. Fiber 1 asks one of fiber
      0, long Active: it shows again. This is a block whose [acquire] uses
      the outer fiber's reference and not a view of its own. *)
  Example foreign_early : Ends (Foreign 0 0) gated early 1.
  Proof. ends (proj1 rest_internal). Qed.
  Example foreign_late : Ends (Foreign 0 0) gated late 2.
  Proof. ends (proj2 rest_internal). Qed.

  (** The two examples meet the premise they are meant to meet. *)
  Example own_only c k p : OpAt ΣL k p (body ΣL (progL (Own 0) c)) -> OwnOnly ΣR unit p.
  Proof.
    destruct c as [|[|c]]; cbn; intros H; inversion H; subst; try solve [inversion H1 | inversion H2].
    constructor; intros o; constructor.
  Qed.

  Example foreign_not_own : ~ OwnOnly ΣR unit (ask (Foreign 0 0)).
  Proof. intros H; inversion H. Qed.

  Example ungated_not : ~ Gated ΣR unit ungated.
  Proof.
    intros H.
    pose (σ := match runL (Own 0) ungated (insert ++ provide ++ service ++ [core (LBegin 1)]) with
               | Some σ => σ | None => rinit ΣR unit end).
    pose proof (fun f P acc w => H (fst σ) 1 f P acc w 0) as E.
    specialize (E _ _ _ _ eq_refl eq_refl); discriminate.
  Qed.
End Examples.
