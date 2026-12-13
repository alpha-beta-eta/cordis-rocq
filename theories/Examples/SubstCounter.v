(** * Substitutability with skipped private steps (docs/PROPERTIES.md, P1, S1)

    A toy service of counters: [Incr] adds one, [Put n] overwrites, [Peek]
    reads; all return the old value and never fail, and none reads its
    token.

    A plugin works on the public key [true]. Its instrumented version also
    keeps a private counter on key [false], bumped before and after the
    work; the plain version provides the same key and never touches it.
    The two bodies have different shapes: the instrumented one takes two
    more steps, and draws two more tokens, so every later name is shifted.

    The private key is related by the full relation, the public one by
    equality. Every other row stays on the public key, so each execution
    of one catalog is matched by one of the other, with the external steps
    in the same order up to renaming of names ([subst_counter]). In
    particular the public key holds the same state on both sides
    ([counter_public]) and failures coincide. The counter is invisible.

    S2, reads: a version that peeks at its dependency before writing it,
    and one that only writes, are related as well ([subst_polled]). The
    peek is on a shared key the plugin depends on, so S1 does not cover
    it; it may be dropped because the write on the same key follows at
    once, and the two fail together when the key no longer resolves. *)

From Stdlib Require Import List PeanoNat Bool RelationClasses.
From Cordis Require Import Prelude Service Calculus SubstSkip.
From Cordis Require Subst Confluence.
Import ListNotations.

Inductive COp : Type :=
| Incr
| Put (n : nat)
| Peek.

Definition crun (a : COp) (t : Tok) (s : nat) : option (nat * (nat -> nat) * nat) :=
  match a with
  | Incr => Some (S s, pred, s)
  | Put n => Some (n, fun _ => s, s)
  | Peek => Some (s, fun x => x, s)
  end.

Definition Counters : Service := {|
  St := nat; st_eq := eq; st_eq_equiv := eq_equivalence;
  Op := COp; Out := nat; run := crun
|}.

Section Counter.
  Context {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).

  Local Notation Prog := (@Prog bool Counters C).
  Local Notation Component := (@Component bool Counters C).

  (** [true] public: equality; [false] private: anything. *)
  Definition RC (k : bool) (s1 s2 : nat) : Prop := if k then s1 = s2 else True.
  Definition OC (k : bool) (o1 o2 : nat) : Prop := if k then o1 = o2 else True.

  Lemma pub_true : Pub Counters RC OC true.
  Proof.
    split; [|split]; cbn; auto.
    intros a t1 t2 s1 s2 Hs; cbn in Hs; subst s2.
    destruct a; cbn; (split; [reflexivity | split; [intros u1 u2 Hu; cbn in Hu; subst; reflexivity | reflexivity]]).
  Qed.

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

  Lemma traced_plain work :
    CompS Counters RC OC (comp_of (traced work)) (comp_of (plain work)).
  Proof.
    repeat split; cbn.
    constructor; [exact I|].
    apply PS_SkipL; [left; reflexivity | intros [E|[]]; discriminate | apply skipl_private |]; intros _.
    constructor; [apply pub_true|]; intros o1 o2 _.
    apply PS_SkipL; [left; reflexivity | intros [E|[]]; discriminate | apply skipl_private |]; intros _.
    constructor.
  Qed.

  Theorem subst_counter (prog : C -> Component) c0 work :
    prog c0 = comp_of (traced work) ->
    (forall c, c <> c0 -> Subst.OnKeys Counters (fun k => k = true) (body Counters (prog c))) ->
    let prog' := fun c => if C_eq_dec c c0 then comp_of (plain work) else prog c in
    (forall ls1 γ1, run_labels Bool.bool_dec Counters prog (@init bool Counters C) ls1 = Some γ1 ->
       exists β ls2 γ2, run_labels Bool.bool_dec Counters prog' (@init bool Counters C) ls2 = Some γ2 /\
         Rel Counters RC OC prog β γ1 γ2 /\ TraceR β ls1 ls2) /\
    (forall ls2 γ2, run_labels Bool.bool_dec Counters prog' (@init bool Counters C) ls2 = Some γ2 ->
       exists β ls1 γ1, run_labels Bool.bool_dec Counters prog (@init bool Counters C) ls1 = Some γ1 /\
         Rel Counters (fun k x y => RC k y x) (fun k x y => OC k y x) prog' β γ2 γ1 /\ TraceR β ls2 ls1).
  Proof.
    intros E Ho prog'; apply (subst_one_skip Bool.bool_dec Counters C_eq_dec RC OC prog c0).
    - intros c Hc; apply (Subst.onkeys_mono Counters (fun k => k = true)); [|exact (Ho c Hc)].
      intros k ->; exact pub_true.
    - rewrite E; apply traced_plain.
  Qed.

  (** What the matched executions agree on: the public key's state, and
      whether some fiber failed. *)
  Corollary counter_public (prog : C -> Component) β γ1 γ2 :
    Rel Counters RC OC prog β γ1 γ2 ->
    optR (fun b1 b2 => bst Counters b1 = bst Counters b2) (binds Counters γ1 true) (binds Counters γ2 true) /\
    (Confluence.NoFailed Counters γ1 <-> Confluence.NoFailed Counters γ2).
  Proof.
    intros H; split; [|exact (rel_nofailed _ _ _ _ _ _ _ H)].
    pose proof (r_bind _ _ _ _ _ _ _ H true) as Hb.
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
    CompS Counters RC OC (comp_of (polled work)) (comp_of (plain work)).
  Proof.
    repeat split; cbn.
    constructor; [exact I|].
    apply PS_ReadL; [apply peek_skip|]; intros _.
    constructor; [apply pub_true|]; intros o1 o2 _; constructor.
  Qed.

  Theorem subst_polled (prog : C -> Component) c0 work :
    prog c0 = comp_of (polled work) ->
    (forall c, c <> c0 -> Subst.OnKeys Counters (fun k => k = true) (body Counters (prog c))) ->
    let prog' := fun c => if C_eq_dec c c0 then comp_of (plain work) else prog c in
    (forall ls1 γ1, run_labels Bool.bool_dec Counters prog (@init bool Counters C) ls1 = Some γ1 ->
       exists β ls2 γ2, run_labels Bool.bool_dec Counters prog' (@init bool Counters C) ls2 = Some γ2 /\
         Rel Counters RC OC prog β γ1 γ2 /\ TraceR β ls1 ls2) /\
    (forall ls2 γ2, run_labels Bool.bool_dec Counters prog' (@init bool Counters C) ls2 = Some γ2 ->
       exists β ls1 γ1, run_labels Bool.bool_dec Counters prog (@init bool Counters C) ls1 = Some γ1 /\
         Rel Counters (fun k x y => RC k y x) (fun k x y => OC k y x) prog' β γ2 γ1 /\ TraceR β ls2 ls1).
  Proof.
    intros E Ho prog'; apply (subst_one_skip Bool.bool_dec Counters C_eq_dec RC OC prog c0).
    - intros c Hc; apply (Subst.onkeys_mono Counters (fun k => k = true)); [|exact (Ho c Hc)].
      intros k ->; exact pub_true.
    - rewrite E; apply polled_plain.
  Qed.
End Counter.
