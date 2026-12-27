(** * Local catch (edsl/FREER.md 22)

    A loading program may mark a choice point, [try A orelse B]: when A
    fails, the fiber need not unload completely. It undoes its items in
    stack order back to the choice point, keeps the earlier items and goes
    on with B. This file adds that to the calculus as an extension, in the
    way [Ext/Rewind.v] adds local rewind, and proves that it keeps the
    invariants of safety and recovery.

    Model. A table [alt : C -> nat -> C] gives, for a component and a
    choice point [j], the same component with the handler taken at [j]
    ([Hdeps], [Hprovs]: same declared keys). The table is about bodies only
    through the premise of [cs_catch], so a body may hold any number of
    choice points, nested or in sequence, and [alt c j] may again have
    choice points. A fiber that has failed is [Unloading acc w (Some e)];
    the core undoes its items one by one ([LUndo]). [cs_catch] stops that
    early: the fiber becomes [Loading P acc w] as [alt c j], with its error
    gone. As in [Rewind.es_done], the program [P] it goes on with is given
    by a premise: a trace [Tr] of [alt c j] reading the current view that
    produced the kept items ([Corr]). So the kept items are exactly a run
    of the handler's component up to [P]: the prefix before the choice
    point, which both components share, with nothing of [A] left. An
    implementation records the stack depth at the choice point and the
    handler's continuation; here only their correctness is stated. A
    catching fiber is not disposed; nothing else is asked of it. It may be
    a child (a reaction or a spawned fiber), keeping its parent; it may
    provide keys and hold spawn items. What the catch undid went through
    the core's [LUndo], with the core's guards: a provision is retracted
    only when no one holds it, a child is disposed before its spawn item
    goes. The kept items, provisions and spawn items included, stay where
    they are (2026-12-27; before, the fiber had to be a root providing
    nothing and holding no spawn item, as in [Ext/Rewind.v]; the proof
    needed neither: [wf_view] already says a fiber's view names no binding
    it owns, and [Rewind.sw_wf_any] keeps [wf_parent] for kept spawn
    items).

    The handler taken is not for good: a fiber that loads again starts from
    its body, choice points and all. [home c] is that component ([Hhprovs]);
    [cs_home] lets an inactive fiber take it, keeping its parent. It changes nothing but the
    record of a fiber that holds nothing.

    Statements.
    - Safety. [catch_wf_step], [catch_wf_run]: every extended step keeps
      [WF]; nothing is assumed of the table but [Hdeps] and [Hprovs].
    - Recovery. [catch_sinvw_step], [catch_no_trace]: along any extended
      run from an [SInvW] state (orchestration and reactions included),
      [INV] holds: the effect state of every binding equals the replay of
      the operations still held. The items of [A] that the catch undid are
      held nowhere, so they leave no trace; a caught failure leaves the
      bindings as if [A] had never run. Assumes what [StateInv.sinvw_step]
      assumes ([Hwb], [HUI], [HRI]).
    - Conservativity. [crun_core]: every core run is an extended run.
    - [catch_binds]: the catch step (and [cs_home]) changes no binding and no other
      fiber.

    Proof. A catch swaps one fiber's record and keeps its items. The swap
    lemmas of [Ext/Rewind.v] that do not look at bodies ([sw_wf],
    [sw_item], [sw_acc]) apply as they are. Those that do assume the body
    unchanged; here the body changes, and what they need of it, that every
    kept item's operation occurs in the body ([ProvF], [GF]), comes from
    the premise instead: [Corr] logs the item's operation in the trace and
    [Tr] runs it in the body of [alt c j] ([corr_logged], [tr_opat]).

    Not covered. Confluence and termination. A catch makes the outcome of a
    load depend on its failures; the core failures of a fixed view are
    deterministic, so confluence should carry over for program failures,
    but it is not proved here. Termination needs the table to be well
    founded (a catch takes a handler, and the handler's component must not
    lead back to the body's); an instance that only ever switches choice
    points to their handlers has that, but no measure is stated. External
    failures ([errors/]) are outside: a catch of a failure that depends on
    the world or the schedule would make the outcome depend on them too.
    Instance and executable form: [difftest/ExtractCatch.v]. *)

From Stdlib Require Import List PeanoNat Bool Lia Sorting.Sorted.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Recovery
  Termination StateInv Episode.
From Cordis Require Ext.Rewind.
Import ListNotations.

Section Catch.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Life := (@Life K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation Prog := (@Prog K Σ C).
  Local Notation View := (@View K).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation oplog := (oplog Σ).
  Local Notation inilog := (inilog Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation view_of := (view_of Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation is_installed := (is_installed Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation Tr := (Episode.Tr K_eq_dec Σ prog).
  Local Notation Corr := (Episode.Corr K_eq_dec Σ prog).
  Local Notation rho := (Episode.rho K_eq_dec Σ).

  (** ** The table: a component with the handler taken at a choice point *)
  Variable alt : C -> nat -> C.
  Hypothesis Hdeps : forall c j, cdeps (alt c j) = cdeps c.
  Hypothesis Hprovs : forall c j, cprovs (alt c j) = cprovs c.
  (** [home c]: the component whose choice points all go to their bodies,
      the one a fiber loads again from the start. *)
  Variable home : C -> C.
  Hypothesis Hhprovs : forall c, cprovs (home c) = cprovs c.

  Inductive CStep : State -> State -> Prop :=
  | cs_core γ ℓ γ' : step γ ℓ = Some γ' -> CStep γ γ'
  | cs_catch γ n f j acc w e P :
      fibers γ n = Some f -> life f = Unloading Σ acc w (Some e) -> disposed f = false ->
      (exists evs, Tr (alt (fcomp f) j) (rho γ w) evs P /\ Corr γ (alt (fcomp f) j) w acc evs) ->
      CStep γ (set_fiber Σ γ n (mkFiber Σ (alt (fcomp f) j) (parent f) false (Loading Σ P acc w)))
  | cs_home γ n f z :
      fibers γ n = Some f -> life f = Inactive Σ z ->
      CStep γ (set_fiber Σ γ n (mkFiber Σ (home (fcomp f)) (parent f) (disposed f) (Inactive Σ z))).

  Inductive CRun : State -> State -> Prop :=
  | cr_nil γ : CRun γ γ
  | cr_cons γ γ1 γ2 : CStep γ γ1 -> CRun γ1 γ2 -> CRun γ γ2.

  (** ** Conservativity *)
  Lemma crun_core γ γ' ls : run_labels K_eq_dec Σ prog γ ls = Some γ' -> CRun γ γ'.
  Proof.
    revert γ; induction ls as [|l ls IH]; cbn; intros γ H.
    - injection H as <-; constructor.
    - destruct (step γ l) as [γ1|] eqn:E; [|discriminate].
      exact (cr_cons γ γ1 γ' (cs_core γ l γ1 E) (IH γ1 H)).
  Qed.

  (** The catch step changes no binding, no log and no other fiber. *)
  Lemma catch_binds (γ : State) n (f' : Fiber) :
    binds (set_fiber Σ γ n f') = binds γ /\ oplog (set_fiber Σ γ n f') = oplog γ /\
    inilog (set_fiber Σ γ n f') = inilog γ /\ next (set_fiber Σ γ n f') = next γ /\
    (forall m, m <> n -> fibers (set_fiber Σ γ n f') m = fibers γ m).
  Proof.
    repeat split; intros m Hm; cbn [set_fiber with_fibers Calculus.fibers]; unfold fupd.
    apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity.
  Qed.

  (** ** The kept items' operations occur in the handler's body *)
  Lemma corr_logged γ c w acc evs k p t g :
    Corr γ c w acc evs -> In (UOp Σ k p t g) acc -> exists a, oplog γ t = Some a /\ In (TOp Σ k a) evs.
  Proof.
    intros H; induction H as [|k' p' t' g' a acc evs H IH Ho Hk|k' p' s acc evs H IH Hi|m c' acc evs H IH Hf];
      intros Hin.
    - destruct Hin.
    - destruct Hin as [E|Hin].
      + injection E as -> -> -> ->; exists a; split; [exact Ho | left; reflexivity].
      + destruct (IH Hin) as (a' & Ha & Hev); exists a'; split; [exact Ha | right; exact Hev].
    - destruct Hin as [E|Hin]; [discriminate|].
      destruct (IH Hin) as (a' & Ha & Hev); exists a'; split; [exact Ha | right; exact Hev].
    - destruct Hin as [E|Hin]; [discriminate|].
      destruct (IH Hin) as (a' & Ha & Hev); exists a'; split; [exact Ha | right; exact Hev].
  Qed.

  Lemma tr_opat c ρ evs P k a : Tr c ρ evs P -> In (TOp Σ k a) evs -> OpAt Σ k a (cbody c).
  Proof.
    intros H; induction H as [|evs k' a' κ s0 s1 s' g o T IH R Rp X|evs k' s P T IH|evs c' P T IH]; intros Hin.
    - destruct Hin.
    - destruct Hin as [E|Hin].
      + injection E as -> ->.
        exact (Sub_OpAt Σ k a _ _ (tr_sub K_eq_dec Σ prog c ρ evs _ T) (at_here Σ k a κ)).
      + exact (IH Hin).
    - destruct Hin as [E|Hin]; [discriminate | exact (IH Hin)].
    - destruct Hin as [E|Hin]; [discriminate | exact (IH Hin)].
  Qed.

  (** ** The swapped record *)
  Section Swap.
    Variables (γ : State) (n : nat) (f : Fiber) (j : nat) (acc : list Undo) (w : View) (e : Err) (P : Prog).
    Hypothesis Hn : fibers γ n = Some f.
    Hypothesis Hl : life f = Unloading Σ acc w (Some e).
    Variable evs : list (@Ev K Σ C).
    Hypothesis Htr : Tr (alt (fcomp f) j) (rho γ w) evs P.
    Hypothesis Hco : Corr γ (alt (fcomp f) j) w acc evs.

    Let f' : Fiber := mkFiber Σ (alt (fcomp f) j) (parent f) false (Loading Σ P acc w).
    Local Notation γ' := (set_fiber Σ γ n f').

    Lemma cw_acc : acc_of (life f') = acc_of (life f).
    Proof. cbn; rewrite Hl; reflexivity. Qed.

    Lemma cw_wf : WF γ -> WF γ'.
    Proof.
      intros W.
      refine (Rewind.sw_wf_any K_eq_dec Σ prog γ n f f' Hn cw_acc _ _ _ _ (or_intror eq_refl) W);
        [cbn; rewrite Hl; reflexivity | cbn; rewrite Hprovs; reflexivity | | ].
      - intros k p Hin; cbn in Hin.
        assert (Hin' : In (k, p) (view_of (life f))) by (rewrite Hl; exact Hin).
        exact (wf_view _ _ _ _ W n f k p Hn Hin').
      - intros _; cbn; rewrite Hdeps.
        pose proof (wf_view_keys _ _ _ _ W n f Hn) as Hk; rewrite Hl in Hk; exact (Hk eq_refl).
    Qed.

    (** Every kept item: its operation is logged, runs to its inverse, and
        occurs in the handler's body. *)
    Lemma cw_item : (forall m fm, fibers γ m = Some fm -> GF Σ prog γ fm) ->
      forall k p t g, In (UOp Σ k p t g) acc ->
      exists a, oplog γ t = Some a /\ OpAt Σ k a (cbody (alt (fcomp f) j)) /\
        exists s s' o, run a t s = Some (s', g, o).
    Proof.
      intros G k p t g Hin.
      destruct (G n f Hn) as [_ Gi].
      assert (Hu : In (k, p, t, g) (uacc Σ f)) by (unfold uacc; rewrite Hl; apply in_uops; exact Hin).
      destruct (Gi k p t g Hu) as (a & Ha & _ & Hr).
      destruct (corr_logged γ _ w acc evs k p t g Hco Hin) as (a' & Ha' & Hev).
      rewrite Ha in Ha'; injection Ha' as <-.
      exists a; split; [exact Ha|]; split; [exact (tr_opat _ _ _ _ k a Htr Hev) | exact Hr].
    Qed.

    Lemma cw_gf_other fm : GF Σ prog γ fm -> GF Σ prog γ' fm.
    Proof. intros [So Gi]; split; [exact So|]; exact Gi. Qed.

    Lemma cw_sinvw : SInvW K_eq_dec Σ prog γ -> SInvW K_eq_dec Σ prog γ'.
    Proof.
      intros [[W PV] G I].
      assert (Hit := cw_item G).
      split; [split|  |].
      - exact (cw_wf W).
      - split.
        + intros m fm; cbn [set_fiber with_fibers Calculus.fibers Calculus.next]; unfold fupd.
          destruct (Nat.eqb_spec m n) as [->|].
          * intros [= <-]; split.
            -- intros P0 acc0 w0 E; cbn in E; injection E as <- <- <-.
               exact (tr_sub K_eq_dec Σ prog _ _ _ _ Htr).
            -- intros k p t g Hin; cbn in Hin.
               destruct (proj2 (pv_fib Σ prog γ PV n f Hn) k p t g) as (Hp & Ht & _); [rewrite Hl; exact Hin|].
               destruct (Hit k p t g Hin) as (a & _ & Hat & s & s' & o & Hr).
               repeat split; [exact Hp | exact Ht |]; exists a, s, s', o; split; [exact Hat | exact Hr].
          * apply (pv_fib Σ prog γ PV).
        + intros m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t Hne H1 H2 I1 I2.
          destruct (Rewind.sw_acc Σ γ n f f' Hn cw_acc m1 f1 H1) as (f10 & H10 & E1 & _).
          destruct (Rewind.sw_acc Σ γ n f f' Hn cw_acc m2 f2 H2) as (f20 & H20 & E2 & _).
          rewrite E1 in I1; rewrite E2 in I2.
          exact (pv_tok Σ prog γ PV m1 m2 f10 f20 k1 p1 g1 k2 p2 g2 t Hne H10 H20 I1 I2).
      - intros m fm; cbn [set_fiber with_fibers Calculus.fibers]; unfold fupd.
        destruct (Nat.eqb_spec m n) as [->|].
        + intros [= <-]; destruct (G n f Hn) as [So _]; split.
          * unfold uacc in *; rewrite cw_acc; exact So.
          * intros k p t g Hin; unfold uacc in Hin; cbn in Hin; apply in_uops in Hin.
            exact (Hit k p t g Hin).
        + intros Hm; exact (cw_gf_other fm (G m fm Hm)).
      - intros k b Hb; destruct (I k b Hb) as (s0 & L & s1 & Hi & [HS HL] & Rp & Es).
        exists s0, L, s1; split; [exact Hi|]; split; [split; [exact HS|]|split; assumption].
        intros a t; split.
        + intros HIn; apply HL in HIn as [Hi1 Ho]; split; [apply (Rewind.sw_item Σ γ n f f' Hn cw_acc); exact Hi1 | exact Ho].
        + intros [Hi1 Ho]; apply HL; split; [apply (Rewind.sw_item Σ γ n f f' Hn cw_acc); exact Hi1 | exact Ho].
    Qed.
  End Swap.

  (** ** Back home: an inactive root takes its home component *)
  Section Home.
    Variables (γ : State) (n : nat) (f : Fiber) (z : option Err).
    Hypothesis Hn : fibers γ n = Some f.
    Hypothesis Hl : life f = Inactive Σ z.

    Let f' : Fiber := mkFiber Σ (home (fcomp f)) (parent f) (disposed f) (Inactive Σ z).
    Local Notation γ' := (set_fiber Σ γ n f').

    Lemma ch_acc : acc_of (life f') = acc_of (life f).
    Proof. cbn; rewrite Hl; reflexivity. Qed.

    Lemma ch_wf : WF γ -> WF γ'.
    Proof.
      intros W.
      refine (Rewind.sw_wf_any K_eq_dec Σ prog γ n f f' Hn ch_acc _ _ _ _ (or_intror eq_refl) W);
        [cbn; rewrite Hl; reflexivity | cbn; rewrite Hhprovs; reflexivity
        | intros k p []| cbn; discriminate].
    Qed.

    Lemma ch_sinvw : SInvW K_eq_dec Σ prog γ -> SInvW K_eq_dec Σ prog γ'.
    Proof.
      intros [[W PV] G I].
      split; [split| |].
      - exact (ch_wf W).
      - split.
        + intros m fm; cbn [set_fiber with_fibers Calculus.fibers Calculus.next]; unfold fupd.
          destruct (Nat.eqb_spec m n) as [->|].
          * intros [= <-]; split; [intros P0 acc0 w0 E; discriminate | intros k p t g []].
          * apply (pv_fib Σ prog γ PV).
        + intros m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t Hne H1 H2 I1 I2.
          destruct (Rewind.sw_acc Σ γ n f f' Hn ch_acc m1 f1 H1) as (f10 & H10 & E1 & _).
          destruct (Rewind.sw_acc Σ γ n f f' Hn ch_acc m2 f2 H2) as (f20 & H20 & E2 & _).
          rewrite E1 in I1; rewrite E2 in I2.
          exact (pv_tok Σ prog γ PV m1 m2 f10 f20 k1 p1 g1 k2 p2 g2 t Hne H10 H20 I1 I2).
      - intros m fm; cbn [set_fiber with_fibers Calculus.fibers]; unfold fupd.
        destruct (Nat.eqb_spec m n) as [->|].
        + intros [= <-]; split; [constructor | intros k p t g []].
        + intros Hm; destruct (G m fm Hm) as [So Gi]; split; [exact So | exact Gi].
      - intros k b Hb; destruct (I k b Hb) as (s0 & L & s1 & Hi & [HS HL] & Rp & Es).
        exists s0, L, s1; split; [exact Hi|]; split; [split; [exact HS|]|split; assumption].
        intros a t; split.
        + intros HIn; apply HL in HIn as [Hi1 Ho]; split; [apply (Rewind.sw_item Σ γ n f f' Hn ch_acc); exact Hi1 | exact Ho].
        + intros [Hi1 Ho]; apply HL; split; [apply (Rewind.sw_item Σ γ n f f' Hn ch_acc); exact Hi1 | exact Ho].
    Qed.
  End Home.

  (** ** Safety *)
  Theorem catch_wf_step γ γ' : WF γ -> CStep γ γ' -> WF γ'.
  Proof.
    intros W H; destruct H as [γ ℓ γ' H|γ n f j acc w e P Hn Hl Hd (evs & Htr & Hco)|γ n f z Hn Hl].
    - exact (preservation K_eq_dec Σ prog γ γ' ℓ W H).
    - exact (cw_wf γ n f j acc w e P Hn Hl W).
    - exact (ch_wf γ n f z Hn Hl W).
  Qed.

  Corollary catch_wf_run γ γ' : WF γ -> CRun γ γ' -> WF γ'.
  Proof. intros W R; induction R as [|γ γ1 γ2 S R IH]; [exact W | exact (IH (catch_wf_step γ γ1 W S))]. Qed.

  (** ** Recovery *)
  Section Recovery.
    Hypothesis Hwb : forall a t, OpUsed Σ prog a -> WellBehaved (Σ := Σ) a t.
    Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : St Σ) (g1 g2 : St Σ -> St Σ) (o1 o2 : Out Σ),
      OpUsed Σ prog a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq g1 g2.
    Hypothesis HRI : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : St Σ -> St Σ),
      CoPair Σ prog k a b -> ta <> tb -> yields a ta g ->
      forall x, After (CoPair Σ prog k a) a ta x -> shifted_ok g (run b tb x) (run b tb (g x)).

    Theorem catch_sinvw_step γ γ' : SInvW K_eq_dec Σ prog γ -> CStep γ γ' -> SInvW K_eq_dec Σ prog γ'.
    Proof.
      intros S0 H; destruct H as [γ ℓ γ' H|γ n f j acc w e P Hn Hl Hd (evs & Htr & Hco)|γ n f z Hn Hl].
      - exact (sinvw_step K_eq_dec Σ prog Hwb HUI HRI γ γ' ℓ S0 H).
      - exact (cw_sinvw γ n f j acc w e P Hn Hl evs Htr Hco S0).
      - exact (ch_sinvw γ n f z Hn Hl S0).
    Qed.

    (** Along any extended run, every binding's state is its initial state
        followed by exactly the operations still held: what a catch undid
        leaves no trace. *)
    Theorem catch_no_trace γ0 γ : SInvW K_eq_dec Σ prog γ0 -> CRun γ0 γ -> INV Σ γ.
    Proof.
      intros S0 R.
      assert (G : forall γa γb, CRun γa γb -> SInvW K_eq_dec Σ prog γa -> SInvW K_eq_dec Σ prog γb).
      { intros γa γb Rab; induction Rab as [|γa γ1 γ2 S Rab IH]; [auto|].
        intros Sa; exact (IH (catch_sinvw_step γa γ1 Sa S)). }
      exact (sw_inv _ _ _ _ (G _ _ R S0)).
    Qed.
  End Recovery.
End Catch.
