(* AS4: the failure half of HRA cannot be dropped. On the registry, two plugins
   register the same name 7 at the provider's key. Every hypothesis of
   recovery_from_init_after holds except that HRA is weakened to shifted_ok
   (Compose.RevAfter's form), and the conclusion fails on a concrete run:
   plugin 2's Register fails in the real run (7 taken by plugin 1) but succeeds
   in the shadow, so after plugin 1 is removed the real registry has no 7 and
   the shadow has 7 -> 2.
   Reproduce from repo root: coqc -Q theories Cordis docs/review/review3/checks/recovery/FailHalf.v *)
From Stdlib Require Import List PeanoNat.
From Cordis Require Import Prelude Service ServiceSeq Calculus Recovery Termination Confluence.
From Cordis Require Import Services.Registry.
Import ListNotations.

Definition RG := Registry nat nat Nat.eq_dec.
Definition ud (x y : unit) : {x = y} + {x <> y} := left (match x, y with tt, tt => eq_refl end).

Definition P (i : nat) : @Component unit RG nat :=
  match i with
  | 0 => mkComponent [] [tt] (PProvide tt ((fun _ => None) : St RG) PDone) []
  | _ => mkComponent [tt] [] (POp tt (Register nat nat 7 i : Op RG) (fun _ => PDone)) []
  end.

Lemma P_HK : forall c, Bounded RG 2 (body RG (P c)).
Proof. intros [|i]; cbn; repeat constructor. Qed.

Lemma P_Total : forall c k, In k (provs RG (P c)) -> AllDoneProv RG k (body RG (P c)).
Proof. intros [|i] k Hk; cbn in Hk |- *; [destruct k; constructor | destruct Hk]. Qed.

Lemma P_HUI : forall (a : Op RG) (t : nat) s1 s2 s1' s2' (g1 g2 : St RG -> St RG) o1 o2,
  run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := RG) g1 g2.
Proof.
  intros [x v|x] t s1 s2 s1' s2' g1 g2 o1 o2 H1 H2; cbn in H1, H2.
  - destruct (s1 x); [discriminate|]; destruct (s2 x); [discriminate|].
    injection H1 as _ <- _; injection H2 as _ <- _; intros s y; reflexivity.
  - injection H1 as _ <- _; injection H2 as _ <- _; intros s y; reflexivity.
Qed.

(* Every operation a body performs at tt is Register 7 _. *)
Lemma opat_reg k a c : OpAt RG k a (body RG (P c)) -> exists v, a = Register nat nat 7 v.
Proof.
  destruct c as [|i]; cbn; intros H;
    repeat (match goal with H' : OpAt _ _ _ _ |- _ => inversion H'; subst; clear H' end); eauto.
Qed.

Lemma after_taken a ta x : After (CoPair RG P tt a) a ta x -> (exists v, a = Register nat nat 7 v) -> x 7 <> None.
Proof.
  induction 1 as [y y' g o Hr|w b tb w' h o Hw IH Hb _ Hr]; intros [v ->].
  - cbn in Hr; destruct (y 7); [discriminate|]; injection Hr as <- _ _; cbn; unfold upd; cbn; discriminate.
  - destruct Hb as (c & c' & _ & Hb' & _); destruct (opat_reg _ _ _ Hb') as [w0 ->].
    cbn in Hr; destruct (w 7) eqn:E; [discriminate|]; exfalso; exact (IH (ex_intro _ v eq_refl) eq_refl).
Qed.

(* HRA with shifted_ok in place of shifted: holds. *)
Lemma P_HRA_ok : forall (k : unit) (a b : Op RG) (ta tb : nat) (g : St RG -> St RG), CoPair RG P k a b -> ta <> tb ->
  yields (Σ := RG) a ta g ->
  forall x, After (CoPair RG P k a) a ta x -> shifted_ok (Σ := RG) g (run b tb x) (run b tb (g x)).
Proof.
  intros [] a b ta tb g Hc _ _ x Hx.
  destruct Hc as (c & c' & Ha & Hb & _).
  destruct (opat_reg _ _ _ Hb) as [w ->].
  pose proof (after_taken a ta x Hx (opat_reg _ _ _ Ha)) as T.
  cbn; destruct (x 7); [exact I | contradiction].
Qed.

(* The full HRA fails (the failure half). *)
Lemma P_not_HRA : ~ (forall (k : unit) (a b : Op RG) (ta tb : nat) (g : St RG -> St RG), CoPair RG P k a b -> ta <> tb ->
  yields (Σ := RG) a ta g ->
  forall x, After (CoPair RG P k a) a ta x -> shifted (Σ := RG) g (run b tb x) (run b tb (g x))).
Proof.
  intros H.
  assert (Hc : CoPair RG P tt (Register nat nat 7 1) (Register nat nat 7 2)).
  { exists 1, 2; cbn; split; [apply at_here|]; split; [apply at_here|]; intros k' []. }
  assert (Hy : yields (Σ := RG) (Register nat nat 7 1) 0 (fun s => upd nat nat Nat.eq_dec s 7 None)).
  { exists (fun _ => None), (upd nat nat Nat.eq_dec (fun _ => None) 7 (Some 1)), None; reflexivity. }
  assert (Ha : After (CoPair RG P tt (Register nat nat 7 1 : Op RG)) (Register nat nat 7 1 : Op RG) 0
                 (upd nat nat Nat.eq_dec (fun _ => None) 7 (Some 1))).
  { eapply af_run with (x := (fun _ => None) : St RG); reflexivity. }
  specialize (H tt _ _ 0 1 _ Hc ltac:(discriminate) Hy _ Ha).
  cbn in H; exact H.
Qed.

Definition obs (r : option (@State unit RG nat * (unit -> option (St RG)))) :=
  option_map (fun '(γ, σ) =>
    (option_map (fun b => bst RG b 7) (binds RG γ tt), option_map (fun s => s 7) (σ tt),
     map (fun n => match fibers RG γ n with Some f => Some (is_installed RG (life RG f)) | None => None end) [0;1;2]))
  r.

Definition ls := [OInsert 0; OInsert 1; OInsert 2;
                  LBegin 0; LStep 0; LStep 0;
                  LBegin 1; LStep 1; LStep 1;
                  LBegin 2; LStep 2;
                  ODispose 1; LLeave 1; LUndo 1; LUnloaded 1; LRemove 1].
Eval vm_compute in obs (shadow_run ud RG P 1 (@init unit RG nat) ls (fun _ => None)).

Theorem recovery_fails :
  exists γ σ, shadow_run ud RG P 1 (@init unit RG nat) ls (fun _ => None) = Some (γ, σ) /\
    fibers RG γ 1 = None /\
    ~ (forall k, match binds RG γ k, σ k with
                 | Some b, Some s => bst RG b ≃ s | None, None => True | _, _ => False end).
Proof.
  destruct (shadow_run ud RG P 1 (@init unit RG nat) ls (fun _ => None)) as [[γ σ]|] eqn:E;
    [|vm_compute in E; discriminate].
  exists γ, σ; split; [reflexivity|].
  vm_compute in E; injection E as <- <-.
  split; [reflexivity|].
  intros H; specialize (H tt); vm_compute in H; specialize (H 7); vm_compute in H; discriminate.
Qed.
Print Assumptions P_HRA_ok.
Print Assumptions P_not_HRA.
Print Assumptions recovery_fails.
