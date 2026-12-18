(** * Substitutability with skipped private steps (docs/PROPERTIES.md, P1, S1)

    A toy service of counters: [Incr] adds one and returns nothing (its
    output is 0), [Peek] reads the value; neither fails, and neither reads
    its token. Two increments commute, outputs included, so the service
    meets the confluent tier ([counters_confhyps]).

    A plugin works on the public key [true]. Its instrumented version also
    keeps a private counter on key [false], bumped before and after the
    work; the plain version provides the same key and never touches it.
    The two bodies have different shapes: the instrumented one takes two
    more steps, and draws two more tokens, so every later name is shifted.

    The private key is related by the full relation, the public one by
    equality, and the private key is solo ([GC]): each side's binding of
    it stands alone. Every other row stays on the public key, so each
    execution of one catalog is matched by one of the other, with the
    external steps in the same order up to renaming of names
    ([subst_counter]). In particular the public key holds the same state
    on both sides ([counter_public]) and failures coincide. The counter is
    invisible.

    S2, provides: the bare version does not even provide the private key
    ([subst_bare]). The instrumented version's provide is skipped too.

    The summary theorem's hypotheses ([SubstSummary.v]): the plain row
    passes the checks a new row owes ([plain_checks]). The bare row does
    not: it declares the private key and never provides it, so [TotalProv]
    fails for it ([bare_not_total]) and the hypotheses of confluence do not
    carry to its catalog. The conclusions do ([SubstConclude.v]): a quiet
    state of its catalog is settled, and quiet executions agree on the
    public key ([bare_conclusions]). A concrete catalog meets every
    hypothesis ([bare_instance]): a provider of the public key, the
    traced plugin incrementing it, and a second writer incrementing it.

    S2, reads: a version that peeks at its dependency before writing it,
    and one that only writes, are related as well ([subst_polled]). The
    peek is on a shared key the plugin depends on, so S1 does not cover
    it; it may be dropped because the write on the same key follows at
    once, and the two fail together when the key no longer resolves. *)

From Stdlib Require Import List PeanoNat Bool RelationClasses.
From Cordis Require Import Prelude Service Calculus SubstSkip SubstSummary.
From Cordis Require Termination Confluence Progress Summary Compose Dynamic SubstConclude.
From Cordis Require Subst Recovery.
Import ListNotations.

Inductive COp : Type :=
| Incr
| Peek.

Definition crun (a : COp) (t : Tok) (s : nat) : option (nat * (nat -> nat) * nat) :=
  match a with
  | Incr => Some (S s, pred, 0)
  | Peek => Some (s, fun x => x, s)
  end.

Definition Counters : Service := {|
  St := nat; st_eq := eq; st_eq_equiv := eq_equivalence;
  Op := COp; Out := nat; run := crun
|}.

(** ** The confluent tier

    Two increments, or two reads, may meet; a read and an increment may
    not (the read's output depends on the order). The inverse of an
    increment is [pred], which undoes a later increment only above 0;
    after an increment the counter is positive, and further increments
    keep it so ([After]). *)
Definition GI (a b : COp) : Prop := (a = Incr /\ b = Incr) \/ (a = Peek /\ b = Peek).

Lemma after_incr_pos ta x : ServiceSeq.After (Σ := Counters) (GI Incr) Incr ta x -> 0 < x.
Proof.
  induction 1 as [x x' g o H | w b tb w' h o _ _ Hb _ H]; cbn in H.
  - injection H as <- _ _; apply PeanoNat.Nat.lt_0_succ.
  - destruct Hb as [[_ ->] | [E _]]; [|discriminate].
    cbn in H; injection H as <- _ _; apply PeanoNat.Nat.lt_0_succ.
Qed.

Theorem counters_confhyps : Compose.ConfHyps Counters GI.
Proof.
  split.
  - intros a t; split.
    + intros s s' g o; destruct a; cbn; intros H; injection H as <- <- _; reflexivity.
    + intros s1 s2 E; cbn in E; subst s2; destruct a; cbn; (split; [reflexivity | split; [intros x; reflexivity | reflexivity]]).
    + intros s s' g o; destruct a; cbn; intros H; injection H as _ <- _; intros x y E; cbn in *; subst; reflexivity.
  - intros a t s1 s2 s1' s2' g1 g2 o1 o2; destruct a; cbn;
      intros H1 H2; injection H1 as _ <- _; injection H2 as _ <- _; intros x; reflexivity.
  - intros a t t' s; destruct a; cbn; auto.
  - intros a b ta tb g [[-> ->] | [-> ->]] _ (s & s' & o & Hy) x Hx; cbn in Hy; injection Hy as _ <- _; cbn.
    + pose proof (after_incr_pos ta x Hx) as P.
      destruct x as [|x]; [inversion P|]; cbn.
      split; [reflexivity | split; [intros y; reflexivity | reflexivity]].
    + split; [reflexivity | split; [intros y; reflexivity | reflexivity]].
  - intros a b ta tb [[-> ->] | [-> ->]] _ s; cbn; auto.
Qed.

Section Counter.
  Context {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).

  Local Notation Prog := (@Prog bool Counters C).
  Local Notation Component := (@Component bool Counters C).

  (** [true] public: equality; [false] private: anything. *)
  Definition RC (k : bool) (s1 s2 : nat) : Prop := if k then s1 = s2 else True.
  Definition OC (k : bool) (o1 o2 : nat) : Prop := if k then o1 = o2 else True.

  (** The private key is solo. *)
  Definition GC (k : bool) : bool := negb k.

  Lemma pub_true : Pub Counters RC OC true.
  Proof.
    split; [|split]; cbn; auto.
    intros a t1 t2 s1 s2 Hs; cbn in Hs; subst s2.
    destruct a; cbn; (split; [reflexivity | split; [intros u1 u2 Hu; cbn in Hu; subst; reflexivity | reflexivity]]).
  Qed.

  Lemma shared_true : Shared Counters RC OC GC true.
  Proof. split; [exact pub_true | reflexivity]. Qed.

  Lemma skipl_private a : SkipL Counters RC false a.
  Proof. intros t s1 s2 _; destruct a; cbn; eexists _, _, _; (split; [reflexivity|]); cbn; auto. Qed.

  (** The plugin; [work] is what it does on the public key. *)
  Definition traced (work : COp) : Prog :=
    @PProvide bool Counters C false 0
      (@POp bool Counters C false Incr (fun _ =>
         @POp bool Counters C true work (fun _ =>
           @POp bool Counters C false Incr (fun _ => PDone)))).

  Definition plain (work : COp) : Prog :=
    @PProvide bool Counters C false 0
      (@POp bool Counters C true work (fun _ => PDone)).

  Definition comp_of (P : Prog) : Component := mkComponent [true] [false] P [].

  Lemma deps_ok P k : In k (deps Counters (comp_of P)) -> GC k = false.
  Proof. intros [<-|[]]; reflexivity. Qed.

  Lemma traced_plain work :
    CompS Counters RC OC GC (comp_of (traced work)) (comp_of (plain work)).
  Proof.
    split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [cbn | apply deps_ok].
    apply PS_ProvL; [reflexivity | left; reflexivity | intros [] | exists 0; exact I |].
    apply PS_ProvR; [reflexivity | left; reflexivity | intros [] | exists 0; exact I |].
    apply PS_SkipL; [left; reflexivity | intros [E|[]]; discriminate | apply skipl_private |]; intros _.
    constructor; [reflexivity | apply pub_true |]; intros o1 o2 _.
    apply PS_SkipL; [left; reflexivity | intros [E|[]]; discriminate | apply skipl_private |]; intros _.
    constructor.
  Qed.

  (** The other rows: on the public key, depending on it alone. *)
  Definition Others (prog : C -> Component) c0 : Prop :=
    forall c, c <> c0 -> Subst.OnKeys Counters (fun k => k = true) (body Counters (prog c)) /\
                         forall k, In k (deps Counters (prog c)) -> k = true.

  Lemma others_ok prog c0 : Others prog c0 -> forall c, c <> c0 ->
    Subst.OnKeys Counters (Shared Counters RC OC GC) (body Counters (prog c)) /\
    forall k, In k (deps Counters (prog c)) -> GC k = false.
  Proof.
    intros Ho c Hc; destruct (Ho c Hc) as [Hb Hd]; split.
    - apply (Subst.onkeys_mono Counters (fun k => k = true)); [|exact Hb].
      intros k ->; exact shared_true.
    - intros k Hk; rewrite (Hd k Hk); reflexivity.
  Qed.

  Definition Both (prog prog' : C -> Component) : Prop :=
    (forall ls1 γ1, run_labels Bool.bool_dec Counters prog (@init bool Counters C) ls1 = Some γ1 ->
       exists β ls2 γ2, run_labels Bool.bool_dec Counters prog' (@init bool Counters C) ls2 = Some γ2 /\
         Rel Counters RC OC GC prog β γ1 γ2 /\ TraceR β ls1 ls2) /\
    (forall ls2 γ2, run_labels Bool.bool_dec Counters prog' (@init bool Counters C) ls2 = Some γ2 ->
       exists β ls1 γ1, run_labels Bool.bool_dec Counters prog (@init bool Counters C) ls1 = Some γ1 /\
         Rel Counters (fun k x y => RC k y x) (fun k x y => OC k y x) GC prog' β γ2 γ1 /\ TraceR β ls2 ls1).

  Theorem subst_counter (prog : C -> Component) c0 work :
    prog c0 = comp_of (traced work) -> Others prog c0 ->
    Both prog (fun c => if C_eq_dec c c0 then comp_of (plain work) else prog c).
  Proof.
    intros E Ho; apply (subst_one_skip Bool.bool_dec Counters C_eq_dec RC OC GC prog c0).
    - apply others_ok, Ho.
    - rewrite E; apply traced_plain.
  Qed.

  (** What the matched executions agree on: the public key's state, and
      whether some fiber failed. *)
  Corollary counter_public (prog : C -> Component) β γ1 γ2 :
    Rel Counters RC OC GC prog β γ1 γ2 ->
    optR (fun b1 b2 => bst Counters b1 = bst Counters b2) (binds Counters γ1 true) (binds Counters γ2 true) /\
    (Confluence.NoFailed Counters γ1 <-> Confluence.NoFailed Counters γ2).
  Proof.
    intros H; split; [|exact (rel_nofailed _ _ _ _ _ _ _ _ H)].
    pose proof (rel_bind_ng _ _ _ _ _ _ _ _ true H eq_refl) as Hb.
    destruct (binds Counters γ1 true), (binds Counters γ2 true); cbn in Hb |- *; auto.
    destruct Hb as (_ & _ & Hs); exact Hs.
  Qed.

  (** ** S2: an unused read before an operation on the same key *)
  Definition polled (work : COp) : Prog :=
    @PProvide bool Counters C false 0
      (@POp bool Counters C true Peek (fun _ =>
         @POp bool Counters C true work (fun _ => PDone))).

  Lemma peek_skip : SkipL Counters RC true Peek.
  Proof.
    intros t s1 s2 Hs; cbn in Hs |- *; subst s2.
    exists s1, (fun x => x), s1; split; [reflexivity | split; [reflexivity | auto]].
  Qed.

  Lemma polled_plain work :
    CompS Counters RC OC GC (comp_of (polled work)) (comp_of (plain work)).
  Proof.
    split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [cbn | apply deps_ok].
    apply PS_ProvL; [reflexivity | left; reflexivity | intros [] | exists 0; exact I |].
    apply PS_ProvR; [reflexivity | left; reflexivity | intros [] | exists 0; exact I |].
    apply PS_ReadL; [reflexivity | apply peek_skip|]; intros _.
    constructor; [reflexivity | apply pub_true|]; intros o1 o2 _; constructor.
  Qed.

  Theorem subst_polled (prog : C -> Component) c0 work :
    prog c0 = comp_of (polled work) -> Others prog c0 ->
    Both prog (fun c => if C_eq_dec c c0 then comp_of (plain work) else prog c).
  Proof.
    intros E Ho; apply (subst_one_skip Bool.bool_dec Counters C_eq_dec RC OC GC prog c0).
    - apply others_ok, Ho.
    - rewrite E; apply polled_plain.
  Qed.

  (** ** S2: a private provide skipped *)
  Definition bare (work : COp) : Prog := @POp bool Counters C true work (fun _ => PDone).

  Lemma traced_bare work :
    CompS Counters RC OC GC (comp_of (traced work)) (comp_of (bare work)).
  Proof.
    split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [cbn | apply deps_ok].
    apply PS_ProvL; [reflexivity | left; reflexivity | intros [] | exists 0; exact I |].
    apply PS_SkipL; [left; reflexivity | intros [E|[]]; discriminate | apply skipl_private |]; intros _.
    constructor; [reflexivity | apply pub_true |]; intros o1 o2 _.
    apply PS_SkipL; [left; reflexivity | intros [E|[]]; discriminate | apply skipl_private |]; intros _.
    constructor.
  Qed.

  Theorem subst_bare (prog : C -> Component) c0 work :
    prog c0 = comp_of (traced work) -> Others prog c0 ->
    Both prog (fun c => if C_eq_dec c c0 then comp_of (bare work) else prog c).
  Proof.
    intros E Ho; apply (subst_one_skip Bool.bool_dec Counters C_eq_dec RC OC GC prog c0).
    - apply others_ok, Ho.
    - rewrite E; apply traced_bare.
  Qed.

  (** ** What a new row checks for the summary theorem *)
  Lemma oc_surj : OSurj Counters OC.
  Proof. intros k o2; exists o2; destruct k; cbn; auto. Qed.

  Lemma plain_checks work :
    Termination.Bounded Counters 2 (body Counters (comp_of (plain work))) /\
    (forall k, In k (provs Counters (comp_of (plain work))) -> GC k = true ->
       Confluence.AllDoneProv Counters k (body Counters (comp_of (plain work)))).
  Proof.
    split.
    - cbn; apply Termination.bd_prov, Termination.bd_op; intros _; apply Termination.bd_done.
    - intros k [<-|[]] _; cbn; apply Confluence.adp_here.
  Qed.

  Lemma bare_not_total work : ~ Confluence.AllDoneProv Counters false (body Counters (comp_of (bare work))).
  Proof.
    cbn; intros H; inversion H as [|k' a' κ' Hκ| | |]; subst.
    specialize (Hκ 0); inversion Hκ.
  Qed.

  (** ** The conclusions carried back ([SubstConclude.v])

      The bare row fails [TotalProv], so the hypotheses do not carry to its
      catalog. The conclusions do: when the old catalog meets the summary
      theorem's hypotheses, a quiet state of the new one is settled, and
      two quiet executions from the same inputs agree on the shared key. *)
  Corollary bare_conclusions (prog : C -> Component) c0 work Gs Kb rank Rb :
    prog c0 = comp_of (traced work) -> Others prog c0 ->
    Compose.ConfHyps Counters Gs -> Summary.Covers Counters prog Gs ->
    Summary.Obligations Counters prog Kb rank Rb -> Summary.TotalProv Counters prog ->
    let prog' := fun c => if C_eq_dec c c0 then comp_of (bare work) else prog c in
    (forall γ, Summary.Reachable Bool.bool_dec Counters prog' γ -> quiet Bool.bool_dec Counters prog' γ ->
       Progress.settled Counters prog' γ) /\
    (forall ins γ1 γ2 rs1 rs2,
       Dynamic.DRun Bool.bool_dec Counters prog' (@init bool Counters C) [] ins γ1 rs1 ->
       Dynamic.DRun Bool.bool_dec Counters prog' (@init bool Counters C) [] ins γ2 rs2 ->
       quiet Bool.bool_dec Counters prog' γ1 -> quiet Bool.bool_dec Counters prog' γ2 ->
       Confluence.NoFailed Counters γ1 -> Confluence.NoFailed Counters γ2 ->
       SubstConclude.AgreeOn Counters (Shared Counters RC OC GC)
         (Dynamic.slab rs1 ins) (Dynamic.slab rs2 ins) γ1 γ2).
  Proof.
    intros E Ho Hch HG Hob T prog'.
    assert (Hcat : forall c, CompS Counters RC OC GC (prog c) (prog' c)).
    { apply SubstConclude.one_row; [apply others_ok, Ho | rewrite E; apply traced_bare]. }
    split.
    - intros γ; exact (SubstConclude.settled_back Bool.bool_dec Counters RC OC GC prog prog' Hcat Kb rank Rb γ Hob).
    - intros ins γ1 γ2 rs1 rs2;
        exact (SubstConclude.confluence_back Bool.bool_dec Counters RC OC GC prog prog' Hcat Gs Kb rank Rb
                 ins γ1 γ2 rs1 rs2 Hch HG Hob T).
  Qed.
End Counter.

(** ** A catalog meeting every hypothesis of [bare_conclusions]

    [CP] provides the public key, [CT] is the traced plugin incrementing
    it, [CW] a second writer incrementing it. Every operation is an
    increment, so [Covers] holds with [GI]. *)
Inductive CI : Type := CP | CT | CW.

Definition CI_eq_dec (x y : CI) : {x = y} + {x <> y}.
Proof. decide equality. Defined.

Definition progI (c : CI) : @Component bool Counters CI :=
  match c with
  | CP => mkComponent [] [true] (@PProvide bool Counters CI true 0 PDone) []
  | CT => comp_of (traced Incr)
  | CW => mkComponent [true] [] (@POp bool Counters CI true Incr (fun _ => PDone)) []
  end.

Definition rankI (c : CI) : nat := match c with CP => 0 | _ => 1 end.

Lemma progI_incr c k a : Recovery.OpAt Counters k a (body Counters (progI c)) -> a = Incr.
Proof.
  intros H; destruct c; cbn in H;
    repeat match goal with
           | H : Recovery.OpAt _ _ _ _ |- _ => inversion H; subst; clear H
           end; reflexivity.
Qed.

Lemma progI_hyps :
  Others progI CT /\ Compose.ConfHyps Counters GI /\ Summary.Covers Counters progI GI /\
  Summary.Obligations Counters progI 4 rankI 1 /\ Summary.TotalProv Counters progI.
Proof.
  split; [|split; [exact counters_confhyps|split; [|split]]].
  - intros [] Hc; [| contradiction Hc; reflexivity |]; cbn; split.
    + apply Subst.OK_Provide; [reflexivity | apply Subst.OK_Done].
    + intros k [].
    + apply Subst.OK_Op; [reflexivity | intros _; apply Subst.OK_Done].
    + intros k [<-|[]]; reflexivity.
  - intros k a b (c & c' & Ha & Hb & _); left; split; eapply progI_incr; eassumption.
  - split; [|split].
    + intros []; cbn.
      * apply Termination.bd_prov, Termination.bd_done.
      * apply Termination.bd_prov, Termination.bd_op; intros _; apply Termination.bd_op; intros _;
          apply Termination.bd_op; intros _; apply Termination.bd_done.
      * apply Termination.bd_op; intros _; apply Termination.bd_done.
    + intros c c' [(k & Hp & Hd) | [Hs | Hs]].
      * destruct c, c'; cbn in Hp, Hd; cbn;
          repeat match goal with H : _ \/ _ |- _ => destruct H as [?|H] | H : False |- _ => destruct H end;
          subst; try discriminate; exact PeanoNat.Nat.lt_0_1.
      * destruct c; cbn in Hs;
          repeat match goal with H : Progress.SpawnIn _ _ _ |- _ => inversion H; subst; clear H end.
      * destruct c; destruct Hs.
    + intros []; cbn; auto.
  - intros [] k Hk; cbn in Hk;
      repeat match goal with H : _ \/ _ |- _ => destruct H as [<-|H] | H : False |- _ => destruct H end;
      apply Confluence.adp_here.
Qed.

(** The conclusions, for the catalog with [CT]'s row bare: a quiet state
    is settled, and quiet unfailed executions from the same inputs agree
    on the public key. *)
Definition bare_instance :=
  let '(conj Ho (conj Hch (conj HG (conj Hob T)))) := progI_hyps in
  bare_conclusions CI_eq_dec progI CT Incr GI 4 rankI 1 eq_refl Ho Hch HG Hob T.

(** And the bare catalog does run: both writers increment the public key. *)
Example bare_runs :
  option_map (fun γ => option_map (bst Counters) (binds Counters γ true))
    (run_labels Bool.bool_dec Counters
       (fun c => if CI_eq_dec c CT then comp_of (bare Incr) else progI c) (@init bool Counters CI)
       [OInsert CP; OInsert CT; OInsert CW; LBegin 0; LStep 0; LStep 0;
        LBegin 1; LStep 1; LStep 1; LBegin 2; LStep 2; LStep 2])
  = Some (Some 2).
Proof. vm_compute. reflexivity. Qed.
