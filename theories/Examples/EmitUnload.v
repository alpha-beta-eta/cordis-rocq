(** * Cordis delivers to an unloading fiber (docs/properties/PROPERTIES.md, E3)

    Fiber B provides the bus key 0. Fiber A depends on it, registers
    handler 0 on it, and provides key 1, on which fiber E depends. A
    forced restart of A puts it in Unloading; while E is installed, the
    guard [held] keeps A from undoing anything, so its hook stays.
    Cordis' dispatch, which calls every hook still registered
    ([Events.emit_targets_c]; upstream 8dece7f packages/core/src/events.ts:189-193,
    dsh 9e7a095 vendor/cordis/src/events.ts:242-247), reaches A; the model's [emit_labels]
    reaches only Active fibers ([Events.emit_only_active]). This is
    Cordis' order of teardown: effects are disposed only after every
    dependent has unloaded (upstream 8dece7f packages/core/src/fiber.ts:776-781;
    dsh 9e7a095 vendor/cordis/src/fiber.ts:735-740). *)

From Stdlib Require Import List PeanoNat.
From Cordis Require Import Prelude Service Calculus EventBus Events.
Import ListNotations.

Inductive Comp := CB | CA | CE.
Local Notation Bus := (RegBus nat Nat.eq_dec).

Definition empty : St Bus := [].

Definition prog (c : Comp) : @Component nat Bus Comp :=
  match c with
  | CB => {| deps := []; provs := [0]; body := PProvide 0 empty PDone; reacts := [] |}
  | CA => {| deps := [0]; provs := [1]; body := POp 0 (ROn nat 0 : Op Bus) (fun _ => PProvide 1 empty PDone); reacts := [CE] |}
  | CE => {| deps := [1]; provs := []; body := PDone; reacts := [] |}
  end.

Definition ls : list (@Label Comp) :=
  [OInsert CB; LBegin 0; LStep 0; LStep 0;
   OInsert CA; LBegin 2; LStep 2; LStep 2; LStep 2;
   OInsert CE; LBegin 5; LStep 5;
   ORestart 2].

Definition unloading (γ : @State nat Bus Comp) (n : nat) : bool :=
  match fibers Bus γ n with
  | Some f => match life Bus f with Unloading _ _ _ _ => true | _ => false end
  | None => false
  end.

(** E3. After the restart, A (fiber 2) is unloading, but E (fiber 5)
    still relies on the key A provides, so [held] lets A undo nothing,
    its registration included. An emit on the bus key reaches A by
    Cordis' rule; [emit_labels] sends it nothing. *)
Theorem cordis_delivers_unloading :
  exists γ, run_labels Nat.eq_dec Bus prog (init Bus) ls = Some γ /\
    unloading γ 2 = true /\
    step Nat.eq_dec Bus prog γ (LUndo 2) = None /\
    emit_targets_c Nat.eq_dec γ 0 = [(2, 0)] /\
    emit_labels Nat.eq_dec γ 0 = [].
Proof.
  destruct (run_labels Nat.eq_dec Bus prog (init Bus) ls) as [γ|] eqn:E; [|vm_compute in E; discriminate].
  exists γ; split; [reflexivity|].
  vm_compute in E; injection E as <-; vm_compute; repeat split.
Qed.
