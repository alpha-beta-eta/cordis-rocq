(** * Hygienic keys with deterministic external reads (keys/DESIGN.md, section 7)

    Both extensions reduce to the core by building a core table, so they
    compose by composing the constructions. A component here has an
    extended program over names ([kbody], [Async.EProg]): it may ask the
    world before it operates, provides or spawns. Two orders give a core
    table:

    - unfold first: unfold every program against the world of its
      component ([Async.unfold]), which gives an ordinary keys component
      ([table_u]); then the keys construction ([Scoped.prog']);
    - lift first: lift the extended program to scoped keys ([elift], the
      keys renaming of [Scoped.lift] that leaves reads alone), which gives
      an ordinary external-read component over [Scope * N] ([atable]);
      then the external-read construction ([Async.prog']), against the
      world of the base component.

    [ka_tables]: the two are the same table. So every theorem of the keys
    extension (stated for [Scoped.prog'] of any table) holds for the
    composition read one way, and every theorem of the external-read
    extension (stated for any table) holds for it read the other way;
    the order of composition does not matter (docs/calculus/DIRECT-SEMANTICS.md,
    section 6, first property).

    [ka_stable]: a program without reads ([embed]) unfolds to itself under
    every world, so a keys component is a component of the composition
    with the same table (the second property: a program of the smaller
    language keeps its meaning in the larger one). [ka_bounded] and
    [ka_alldoneprov] carry the component obligations over, counting a read
    as free, for every world.

    Nothing in the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool.
From Cordis Require Import Prelude Service Calculus Termination Confluence.
From CordisKeys Require Import Scoped.
From CordisErr Require Import Async.
Import ListNotations.

Arguments EDone {K Σ C E R}.
Arguments EFail {K Σ C E R}.
Arguments EOp {K Σ C E R} k a κ.
Arguments EProvide {K Σ C E R} k s P.
Arguments ESpawn {K Σ C E R} c P.
Arguments EExt {K Σ C E R} e κ.

Section KeysAsync.
  Context {N : Type} (N_eq_dec : forall x y : N, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type}.
  Context (E R : Type).

  Local Notation Key := (@Scoped.Key N).
  Local Notation XC := (@Scoped.XC N C).
  Local Notation EProgN := (@EProg N Σ C E R).
  Local Notation EProgK := (@EProg Key Σ XC E R).

  (** ** Components of the composition *)
  Record KAComponent : Type := mkKA {
    kdeps : list (@Dep N);
    kprivs : list N;
    kexports : list N;
    kprio : N -> nat;
    kbody : EProgN;
    kreacts : list C;
    kinst : nat
  }.

  Context (kprog : C -> KAComponent).
  Context (world : C -> E -> option R).

  (** ** Unfold first: a keys table *)
  Definition table_u (c : C) : @Scoped.XComponent N Σ C :=
    let k := kprog c in
    Scoped.mkX Σ (kdeps k) (kprivs k) (kexports k) (kprio k)
               (unfold Σ E R (world c) (kbody k)) (kreacts k) (kinst k).

  (** ** Lift first: an external-read table over scoped keys *)

  (** [Scoped.lift] on extended programs: names become keys as there, a
      read is kept and its continuations are lifted. Only the declarations
      of the table are read (dependencies, private names), never bodies. *)
  Fixpoint elift (x : XC) (j : nat) (P : EProgN) : EProgK :=
    match P with
    | EDone => EDone
    | EFail => EFail
    | EOp y a κ => EOp (keyof N_eq_dec Σ table_u x y) a (fun o => elift x j (κ o))
    | EProvide y st Q => EProvide (scope x, y) st (elift x j Q)
    | ESpawn c Q => ESpawn (child N_eq_dec Σ table_u x (Sp j) c) (elift x (S j) Q)
    | EExt e κ => EExt e (fun r => elift x j (κ r))
    end.

  Definition atable (x : XC) : @Async.XComponent Key Σ XC E R :=
    let xc := table_u (base x) in
    Async.mkX Σ E R (map (dkey N_eq_dec x) (Scoped.xdeps Σ xc))
              (map (pair (scope x)) (Scoped.xprovs Σ table_u (base x)))
              (elift x 0 (kbody (kprog (base x))))
              (handlers N_eq_dec Σ table_u x 0 (Scoped.xreacts Σ xc)).

  Definition world' (x : XC) : E -> option R := world (base x).

  (** ** The two orders agree *)
  Lemma unfold_elift x ρ j P :
    unfold Σ E R ρ (elift x j P) = Scoped.lift N_eq_dec Σ table_u x j (unfold Σ E R ρ P).
  Proof.
    revert j; induction P as [| |y a κ IH|y st Q IH|c Q IH|e κ IH]; intros j; cbn.
    - reflexivity.
    - reflexivity.
    - f_equal; apply functional_extensionality; intros o; apply IH.
    - f_equal; apply IH.
    - f_equal; apply IH.
    - destruct (ρ e) as [r|]; [apply IH | reflexivity].
  Qed.

  Theorem ka_component x :
    Async.prog' Σ E R atable world' x = Scoped.prog' N_eq_dec Σ table_u x.
  Proof.
    unfold Async.prog', Scoped.prog', atable, world'; cbn.
    f_equal; apply unfold_elift.
  Qed.

  Theorem ka_tables : Async.prog' Σ E R atable world' = Scoped.prog' N_eq_dec Σ table_u.
  Proof. apply functional_extensionality; exact ka_component. Qed.

  (** So a core step of one table is a core step of the other. *)
  Corollary ka_step γ ℓ :
    step (key_eq_dec N_eq_dec) Σ (Async.prog' Σ E R atable world') γ ℓ =
    step (key_eq_dec N_eq_dec) Σ (Scoped.prog' N_eq_dec Σ table_u) γ ℓ.
  Proof. rewrite ka_tables; reflexivity. Qed.

  (** ** Obligations, for every world *)
  Lemma ka_bounded c j : EBounded Σ E R j (kbody (kprog c)) -> Bounded Σ j (Scoped.xbody Σ (table_u c)).
  Proof. intros H; apply ebounded_unfold; exact H. Qed.

  Lemma ka_alldoneprov c y :
    EAllDoneProv Σ E R y (kbody (kprog c)) -> AllDoneProv Σ y (Scoped.xbody Σ (table_u c)).
  Proof. intros H; apply eadp_unfold; exact H. Qed.
End KeysAsync.

(** ** Stable meaning: a keys component is a component of the composition *)
Section Stable.
  Context {N : Type} (N_eq_dec : forall x y : N, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type}.
  Context (E R : Type).

  Fixpoint embed (P : @Prog N Σ C) : @EProg N Σ C E R :=
    match P with
    | PDone => EDone
    | PFail => EFail
    | POp y a κ => EOp y a (fun o => embed (κ o))
    | PProvide y st Q => EProvide y st (embed Q)
    | PSpawn c Q => ESpawn c (embed Q)
    end.

  Lemma unfold_embed ρ P : unfold Σ E R ρ (embed P) = P.
  Proof.
    induction P as [| |y a κ IH|y st Q IH|c Q IH]; cbn; try reflexivity.
    - f_equal; apply functional_extensionality; intros o; apply IH.
    - f_equal; apply IH.
    - f_equal; apply IH.
  Qed.

  Definition of_keys (xprog : C -> @Scoped.XComponent N Σ C) (c : C) : KAComponent Σ E R :=
    let k := xprog c in
    mkKA Σ E R (Scoped.xdeps Σ k) (Scoped.xprivs Σ k) (Scoped.xexports Σ k) (Scoped.xprio Σ k)
         (embed (Scoped.xbody Σ k)) (Scoped.xreacts Σ k) (Scoped.xinst Σ k).

  (** Under every world, the composition of a keys table without reads is
      that keys table, so its executions are those of the keys calculus. *)
  Theorem ka_stable (xprog : C -> @Scoped.XComponent N Σ C) world :
    table_u Σ E R (of_keys xprog) world = xprog.
  Proof.
    apply functional_extensionality; intros c.
    unfold table_u, of_keys; cbn; rewrite unfold_embed.
    destruct (xprog c); reflexivity.
  Qed.
End Stable.
