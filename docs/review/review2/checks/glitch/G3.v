From Stdlib Require Import List PeanoNat.
From Cordis Require Import Prelude Service Calculus EventBus Events.
From Cordis Require Import Examples.EmitUnload.
Import ListNotations.
Local Notation Bus := (RegBus nat Nat.eq_dec).
(* Same components as EmitUnload; instead of restarting A, dispose it.
   A stays Active (disposed = true) until L-Leave. *)
Definition ls2 : list (@Label Comp) :=
  [OInsert CB; LBegin 0; LStep 0; LStep 0;
   OInsert CA; LBegin 2; LStep 2; LStep 2; LStep 2;
   OInsert CE; LBegin 5; LStep 5;
   ODispose 2].
Lemma emit_stuck_disposed :
  exists γ, run_labels Nat.eq_dec Bus prog (init Bus) ls2 = Some γ /\
    (exists f, fibers Bus γ 2 = Some f /\ is_active Bus (life Bus f) = true /\ disposed Bus f = true) /\
    emit_labels Nat.eq_dec γ 0 = [OReact 2 0] /\
    step Nat.eq_dec Bus prog γ (OReact 2 0) = None /\
    (forall γ', ~ EmitStep Nat.eq_dec prog γ 0 γ').
Proof.
  destruct (run_labels Nat.eq_dec Bus prog (init Bus) ls2) as [γ|] eqn:E; [|vm_compute in E; discriminate].
  vm_compute in E; injection E as <-.
  eexists; split; [reflexivity|].
  split; [eexists; split; [reflexivity|]; split; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  intros γ' H; unfold EmitStep in H; vm_compute in H; discriminate.
Qed.
Print Assumptions emit_stuck_disposed.
