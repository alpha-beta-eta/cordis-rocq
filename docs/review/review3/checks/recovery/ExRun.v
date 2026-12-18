(* A concrete run of RecoveryAfter.ex_prog: two plugins put the same entry,
   the first is disposed and undone; real store and shadow agree. *)
From Stdlib Require Import List PeanoNat.
From Cordis Require Import Prelude Service Calculus Recovery RecoveryAfter.
From Cordis Require Import Services.FrozenContrib.
Import ListNotations.

Definition FC := FrozenContrib nat nat Nat.eq_dec.
Definition P := ex_prog nat nat Nat.eq_dec 0 7.
Definition ud (x y : unit) : {x = y} + {x <> y} := left (match x, y with tt, tt => eq_refl end).

Definition obs (r : option (@State unit FC nat * (unit -> option (St FC)))) :=
  option_map (fun '(γ, σ) =>
    (option_map (fun b => bst FC b) (binds FC γ tt), σ tt,
     map (fun n => match fibers FC γ n with Some f => Some (is_installed FC (life FC f)) | None => None end) [0;1;2]))
  r.

Definition ls1 := [OInsert 0; OInsert 1; OInsert 2;
                   LBegin 0; LStep 0; LStep 0;
                   LBegin 1; LStep 1; LStep 1;
                   LBegin 2; LStep 2; LStep 2].
Eval vm_compute in obs (shadow_run ud FC P 1 (@init unit FC nat) ls1 (fun _ => None)).

Definition ls2 := ls1 ++ [ODispose 1; LLeave 1; LUndo 1; LUnloaded 1; LRemove 1].
Eval vm_compute in obs (shadow_run ud FC P 1 (@init unit FC nat) ls2 (fun _ => None)).

(* The run reaches a state where fiber 1 did put 7 and was removed; frozen_recovery
   (the same program, with a transparent key decision) applies to it. *)
Lemma ex_run_covered : exists γ σ,
  shadow_run ud FC P 1 (@init unit FC nat) ls2 (fun _ => None) = Some (γ, σ) /\
  fibers FC γ 1 = None /\
  bst FC (match binds FC γ tt with Some b => b | None => mkBinding FC 0 0 (0, []) end) = (0, [7]) /\
  (forall k, match binds FC γ k, σ k with
             | Some b, Some s => bst FC b ≃ s | None, None => True | _, _ => False end).
Proof.
  destruct (shadow_run ud FC P 1 (@init unit FC nat) ls2 (fun _ => None)) as [[γ σ]|] eqn:E;
    [|vm_compute in E; discriminate].
  assert (Hc := frozen_recovery ud nat nat Nat.eq_dec P 1 1 ls2 γ σ
    ltac:(intros [|i]; cbn; repeat constructor)
    ltac:(intros [|i] k Hk; cbn in Hk |- *; [destruct k; constructor | destruct Hk]) E).
  exists γ, σ; split; [reflexivity|].
  pose proof E as E'; vm_compute in E'; injection E' as <- <-.
  split; [reflexivity|]; split; [reflexivity|].
  apply Hc; exact I.
Qed.
Print Assumptions ex_run_covered.
