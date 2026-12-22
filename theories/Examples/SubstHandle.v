(** * Substitutability with a private representation (docs/properties/PROPERTIES.md, P1)

    A toy service of handles: [Alloc d] draws the handle [d + t] from the
    token [t] and records it, [Free h] drops [h]. A plugin keeps a private
    store of handles on key [false]: it allocates a handle, does some work
    on the public key [true], and frees the handle. Two versions of the
    plugin draw handles from different offsets, [0] and [d].

    No relation that is the same on every key and asks for equal outputs
    relates them: their handles differ. Indexed by key it is direct: on
    [false] the stores are related by shifting every handle by [d], and so
    are the outputs; on [true] both are equality. Every other row stays off
    the private key, so replacing one version by the other leaves every
    execution in lockstep ([subst_handles]), and the public key's state is
    the same on both sides ([handles_public]). This is Mitchell's
    representation independence, for a plugin's private state.

    Staying off the private key is more than [subst_one] asks: an
    unchanged row need only be related to itself. [CounterSelf] gives a
    row on a key whose two sides differ (a counter stored off by one, so
    the key is not [Pub]): the row is related to itself ([counter_self])
    though it does not touch public keys only ([counter_not_pub]). *)

From Stdlib Require Import List PeanoNat Bool RelationClasses ZArith Lia.
From Cordis Require Import Prelude Service Calculus Subst.
Import ListNotations.

Inductive HOp : Type :=
| Alloc (d : nat)
| Free (h : nat).

Definition drop (h : nat) (s : list nat) : list nat := filter (fun x => negb (Nat.eqb x h)) s.

Definition hrun (a : HOp) (t : Tok) (s : list nat) : option (list nat * (list nat -> list nat) * nat) :=
  match a with
  | Alloc d => Some ((d + t) :: s, drop (d + t), d + t)
  | Free h => Some (drop h s, cons h, h)
  end.

Definition Handles : Service := {|
  St := list nat; st_eq := eq; st_eq_equiv := eq_equivalence;
  Op := HOp; Out := nat; run := hrun
|}.

Lemma eqb_add d x h : Nat.eqb (d + x) (d + h) = Nat.eqb x h.
Proof. induction d as [|d IH]; cbn; auto. Qed.

Lemma drop_shift d h s : drop (d + h) (map (Nat.add d) s) = map (Nat.add d) (drop h s).
Proof.
  unfold drop; induction s as [|x s IH]; cbn; [reflexivity|].
  rewrite eqb_add; destruct (Nat.eqb x h); cbn; rewrite IH; reflexivity.
Qed.

Section Handles.
  Context {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Context (d : nat).

  Local Notation Prog := (@Prog bool Handles C).
  Local Notation Component := (@Component bool Handles C).

  (** [true] public, [false] private: shifted by [d]. *)
  Definition RH (k : bool) (s1 s2 : list nat) : Prop :=
    if k then s1 = s2 else s2 = map (Nat.add d) s1.
  Definition OH (k : bool) (o1 o2 : nat) : Prop :=
    if k then o1 = o2 else o2 = d + o1.

  Lemma pub_true : Pub Handles RH OH true.
  Proof.
    split; [|split]; cbn; auto.
    intros a t s1 s2 Hs; cbn in Hs; subst s2.
    destruct a; cbn; (split; [reflexivity | split; [intros u1 u2 Hu; cbn in Hu; subst; reflexivity | reflexivity]]).
  Qed.

  Lemma alloc_opr : OpR Handles RH OH false (Alloc 0) (Alloc d).
  Proof.
    intros t s1 s2 Hs; cbn in Hs |- *; subst s2.
    split; [reflexivity | split; [|reflexivity]].
    intros u1 u2 Hu; cbn in Hu |- *; subst u2; apply drop_shift.
  Qed.

  Lemma free_opr h : OpR Handles RH OH false (Free h) (Free (d + h)).
  Proof.
    intros t s1 s2 Hs; cbn in Hs |- *; subst s2.
    split; [apply drop_shift | split; [|reflexivity]].
    intros u1 u2 Hu; cbn in Hu |- *; subst u2; reflexivity.
  Qed.

  (** The plugin, drawing handles from offset [off]; [work] is what it
      does on the public key while it holds the handle. *)
  Definition user (off : nat) (work : HOp) : Prog :=
    @PProvide bool Handles C false (@nil nat)
      (@POp bool Handles C false (Alloc off) (fun h : nat =>
         @POp bool Handles C true work (fun _ =>
           @POp bool Handles C false (Free h) (fun _ => PDone)))).

  Definition comp_user (off : nat) (work : HOp) : Component :=
    mkComponent [true] [false] (user off work) [].

  Lemma user_rel work : ProgR Handles RH OH (user 0 work) (user d work).
  Proof.
    constructor; [reflexivity|].
    constructor; [apply alloc_opr|]; intros h1 h2 Hh; cbn in Hh; subst h2.
    constructor; [apply pub_true|]; intros o1 o2 Ho; cbn in Ho; subst o2.
    constructor; [apply free_opr|]; intros; constructor.
  Qed.

  Theorem subst_handles (prog : C -> Component) c0 work :
    prog c0 = comp_user 0 work ->
    (forall c, c <> c0 -> OnKeys Handles (fun k => k = true) (body Handles (prog c))) ->
    let prog' := fun c => if C_eq_dec c c0 then comp_user d work else prog c in
    forall ls, optR (Rel Handles RH OH)
                 (run_labels Bool.bool_dec Handles prog (@init bool Handles C) ls)
                 (run_labels Bool.bool_dec Handles prog' (@init bool Handles C) ls).
  Proof.
    intros E Ho prog'; apply (subst_one Bool.bool_dec Handles RH OH C_eq_dec prog c0).
    - intros c Hc; apply compr_refl, (onkeys_mono Handles (fun k => k = true)); [|exact (Ho c Hc)].
      intros k ->; exact pub_true.
    - rewrite E; repeat split; apply user_rel.
  Qed.

  (** Both catalogs accept the same label lists; the public key holds the
      same state on both sides, the private key the shifted one. *)
  Corollary handles_public (prog : C -> Component) c0 work ls γ1 γ2 :
    prog c0 = comp_user 0 work ->
    (forall c, c <> c0 -> OnKeys Handles (fun k => k = true) (body Handles (prog c))) ->
    run_labels Bool.bool_dec Handles prog (@init bool Handles C) ls = Some γ1 ->
    run_labels Bool.bool_dec Handles (fun c => if C_eq_dec c c0 then comp_user d work else prog c)
      (@init bool Handles C) ls = Some γ2 ->
    optR (fun b1 b2 => bst Handles b1 = bst Handles b2) (binds Handles γ1 true) (binds Handles γ2 true) /\
    optR (fun b1 b2 => bst Handles b2 = map (Nat.add d) (bst Handles b1))
      (binds Handles γ1 false) (binds Handles γ2 false).
  Proof.
    intros E Ho E1 E2; pose proof (subst_handles prog c0 work E Ho ls) as H.
    rewrite E1, E2 in H; cbn beta iota delta [optR] in H.
    pose proof (r_bind _ _ _ _ _ H true) as Ht; pose proof (r_bind _ _ _ _ _ H false) as Hf.
    unfold BindR, RH in Ht, Hf; split.
    - destruct (binds Handles γ1 true), (binds Handles γ2 true); cbn in Ht |- *; tauto.
    - destruct (binds Handles γ1 false), (binds Handles γ2 false); cbn in Hf |- *; tauto.
  Qed.
End Handles.

(** ** An unchanged row off the public keys, related to itself *)
Module CounterSelf.
  Inductive IOp := Incr.
  Definition zrun (a : IOp) (t : Tok) (s : Z) : option (Z * (Z -> Z) * unit) :=
    Some ((s + 1)%Z, fun x => (x - 1)%Z, tt).
  Definition ZS : Service := {| St := Z; st_eq := eq; st_eq_equiv := eq_equivalence;
    Op := IOp; Out := unit; run := zrun |}.

  (** One key; the right side stores the counter one higher. *)
  Definition RZ (k : unit) (s1 s2 : Z) : Prop := s2 = (s1 + 1)%Z.
  Definition OZ (k : unit) (o1 o2 : unit) : Prop := o1 = o2.

  Definition row : @Component unit ZS unit :=
    @mkComponent unit ZS unit [] [] (@POp unit ZS unit tt Incr (fun _ => PDone)) [].

  Lemma counter_self : CompR ZS RZ OZ row row.
  Proof.
    split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|].
    constructor; [|intros; constructor].
    intros t s1 s2 H; cbn in *; unfold RZ, FunR, OZ in *; split; [lia|split; [|reflexivity]].
    intros u1 u2 Hu; lia.
  Qed.

  Lemma counter_not_pub : ~ OnKeys ZS (Pub ZS RZ OZ) (body ZS row).
  Proof.
    intros H; cbn in H; inversion H; subst.
    match goal with Hk : Pub _ _ _ _ |- _ => destruct Hk as (Hr & _) end.
    specialize (Hr 0%Z); unfold RZ in Hr; lia.
  Qed.
End CounterSelf.
