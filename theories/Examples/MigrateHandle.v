(** * Migrating the handle plugin in mid-run (docs/properties/PROPERTIES.md, R6)

    The plugin of Examples/SubstHandle.v keeps a private store of handles
    on key [false]; version 0 allocates from offset 0, version [d] from
    offset [d]. [subst_handles] replaces one by the other from the start.
    Here the switch happens after any history: the store already holds
    handles drawn from offset 0, and an episode may be halfway through,
    holding a handle it will free later.

    The migration shifts the private key by [d]: the store, the outputs,
    and the old code's operations ([Alloc off] becomes [Alloc (d + off)],
    [Free h] becomes [Free (d + h)]); the public key [true] is left alone.
    [handles_migrate]: migrating and continuing under version [d] stays in
    lockstep with continuing under version 0, and [handles_migrate_keys]:
    the public key holds the same state on both sides, the private key the
    shifted store. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Subst Migrate.
From Cordis Require Import Examples.SubstHandle.
Import ListNotations.

Section MigrateHandle.
  Context {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Context (d : nat).

  Local Notation Component := (@Component bool Handles C).

  Definition hμ (k : bool) (s : list nat) : list nat := if k then s else map (Nat.add d) s.
  Definition hν (k : bool) (s : list nat) : list nat := if k then s else map (fun x => x - d) s.
  Definition hμo (k : bool) (o : nat) : nat := if k then o else d + o.
  Definition hνo (k : bool) (o : nat) : nat := if k then o else o - d.
  Definition hμa (k : bool) (a : HOp) : HOp :=
    if k then a else match a with Alloc off => Alloc (d + off) | Free h => Free (d + h) end.

  Lemma hνμ k s : hν k (hμ k s) = s.
  Proof.
    destruct k; cbn; [reflexivity|].
    rewrite map_map; induction s as [|x s IH]; cbn; [reflexivity|].
    rewrite IH; f_equal; lia.
  Qed.

  Lemma hνμo k o : hνo k (hμo k o) = o.
  Proof. destruct k; cbn; lia. Qed.

  Local Notation RM := (RM Handles hμ).
  Local Notation OM := (OM Handles hμo).

  Lemma kept_true : Kept Handles hμ hμo true.
  Proof. split; reflexivity. Qed.

  Lemma alloc_om off off' : off' = d + off -> OpR Handles RM OM false (Alloc off) (Alloc off').
  Proof.
    intros ->; intros t s1 s2 Hs; unfold RM, Migrate.RM in Hs; cbn in Hs |- *; subst s2.
    unfold Migrate.RM, Migrate.OM; cbn.
    split; [f_equal; lia | split; [|lia]].
    intros u1 u2 Hu; cbn in Hu |- *; subst u2.
    replace (d + off + t) with (d + (off + t)) by lia; apply drop_shift.
  Qed.

  Lemma free_om h : OpR Handles RM OM false (Free h) (Free (d + h)).
  Proof.
    intros t s1 s2 Hs; unfold Migrate.RM in Hs; cbn in Hs |- *; subst s2.
    unfold Migrate.RM, Migrate.OM; cbn.
    split; [apply drop_shift | split; [|reflexivity]].
    intros u1 u2 Hu; cbn in Hu |- *; subst u2; reflexivity.
  Qed.

  Lemma hμa_opr k a : OpR Handles RM OM k a (hμa k a).
  Proof.
    destruct k; cbn [hμa].
    - exact (proj2 (proj2 (kept_pub Handles hμ hμo true kept_true)) a).
    - destruct a as [off|h]; [apply alloc_om; reflexivity | apply free_om].
  Qed.

  Lemma user_om work : ProgR (C := C) Handles RM OM (user 0 work) (user d work).
  Proof.
    constructor; [reflexivity|].
    constructor; [apply alloc_om; lia|]; intros h1 h2 Hh; unfold Migrate.OM in Hh; cbn in Hh; subst h2.
    constructor; [exact (proj2 (proj2 (kept_pub Handles hμ hμo true kept_true)) work)|].
    intros o1 o2 Ho; unfold Migrate.OM in Ho; cbn in Ho; subst o2.
    constructor; [apply free_om|]; intros; constructor.
  Qed.

  Local Notation hmigrate := (migrate (C := C) Handles hμ hν hνo hμa (fun _ => true)).

  Theorem handles_migrate (prog : C -> Component) c0 work :
    prog c0 = comp_user 0 work ->
    (forall c, c <> c0 -> OnKeys Handles (fun k => k = true) (body Handles (prog c))) ->
    let prog' := fun c => if C_eq_dec c c0 then comp_user d work else prog c in
    forall ls1 ls2 γ,
      run_labels Bool.bool_dec Handles prog (@init bool Handles C) ls1 = Some γ ->
      optR (Rel Handles RM OM)
        (run_labels Bool.bool_dec Handles prog (@init bool Handles C) (ls1 ++ ls2))
        (run_labels Bool.bool_dec Handles prog' (hmigrate γ) ls2).
  Proof.
    intros E Ho prog'.
    apply (migrate_one Bool.bool_dec Handles hμ hν hμo hνo hμa hνμ hνμo hμa_opr (fun _ => true) C_eq_dec prog c0).
    - intros c Hc; apply (onkeys_mono Handles (fun k => k = true)); [|exact (Ho c Hc)].
      intros k ->; exact kept_true.
    - rewrite E; repeat split; apply user_om.
  Qed.

  Corollary handles_migrate_keys (prog : C -> Component) c0 work ls1 ls2 γ γ1 γ2 :
    prog c0 = comp_user 0 work ->
    (forall c, c <> c0 -> OnKeys Handles (fun k => k = true) (body Handles (prog c))) ->
    run_labels Bool.bool_dec Handles prog (@init bool Handles C) ls1 = Some γ ->
    run_labels Bool.bool_dec Handles prog (@init bool Handles C) (ls1 ++ ls2) = Some γ1 ->
    run_labels Bool.bool_dec Handles (fun c => if C_eq_dec c c0 then comp_user d work else prog c)
      (hmigrate γ) ls2 = Some γ2 ->
    optR (fun b1 b2 => bst Handles b1 = bst Handles b2) (binds Handles γ1 true) (binds Handles γ2 true) /\
    optR (fun b1 b2 => bst Handles b2 = map (Nat.add d) (bst Handles b1))
      (binds Handles γ1 false) (binds Handles γ2 false).
  Proof.
    intros E Ho H0 E1 E2; pose proof (handles_migrate prog c0 work E Ho ls1 ls2 γ H0) as H.
    rewrite E1, E2 in H; cbn beta iota delta [optR] in H.
    pose proof (r_bind _ _ _ _ _ H true) as Ht; pose proof (r_bind _ _ _ _ _ H false) as Hf.
    unfold BindR, Migrate.RM, hμ in Ht, Hf; split.
    - destruct (binds Handles γ1 true), (binds Handles γ2 true); cbn in Ht |- *; intuition congruence.
    - destruct (binds Handles γ1 false), (binds Handles γ2 false); cbn in Hf |- *; tauto.
  Qed.
End MigrateHandle.
