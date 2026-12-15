(** * An in-flight event handled while its plugin unloads (docs/EVENTS.md, E6)

    The setting of [EmitUnload]: fiber B provides the bus key 0; fiber A
    depends on it, registers handlers 0 and 1 on it, and provides key 1,
    on which fiber E depends. Handler 0 ([CH]) reads nothing; handler 1
    ([CD]) reads key 1, which A provides.

    An emit while A is Active delivers both events: their handler
    children are fibers 7 and 8, in hook order. A forced restart of A
    then puts it in Unloading, and while E is installed the guard [held]
    lets A neither undo nor retire anything. In that window handler 0
    begins and becomes Active: an event delivered before A left Active
    is handled after it. Handler 1 cannot begin: key 1 is not visible
    once its owner left Active ([EventsOrder.owner_down_no_begin]). *)

From Stdlib Require Import List PeanoNat.
From Cordis Require Import Prelude Service Calculus EventBus Events.
Import ListNotations.

Inductive Comp := CB | CA | CE | CH | CD.
Local Notation Bus := (RegBus nat Nat.eq_dec).

Definition empty : St Bus := [].

Definition prog (c : Comp) : @Component nat Bus Comp :=
  match c with
  | CB => {| deps := []; provs := [0]; body := PProvide 0 empty PDone; reacts := [] |}
  | CA => {| deps := [0]; provs := [1];
             body := POp 0 (ROn nat 0 : Op Bus) (fun _ =>
                     POp 0 (ROn nat 1 : Op Bus) (fun _ => PProvide 1 empty PDone));
             reacts := [CH; CD] |}
  | CE => {| deps := [1]; provs := []; body := PDone; reacts := [] |}
  | CH => {| deps := []; provs := []; body := PDone; reacts := [] |}
  | CD => {| deps := [1]; provs := []; body := PDone; reacts := [] |}
  end.

Definition ls : list (@Label Comp) :=
  [OInsert CB; LBegin 0; LStep 0; LStep 0;
   OInsert CA; LBegin 2; LStep 2; LStep 2; LStep 2; LStep 2;
   OInsert CE; LBegin 6; LStep 6].

Definition life_tag (γ : @State nat Bus Comp) (n : nat) : nat :=
  match fibers Bus γ n with
  | Some f => match life Bus f with
              | Inactive _ _ => 1 | Loading _ _ _ _ => 2 | Calculus.Active _ _ _ => 3 | Unloading _ _ _ _ => 4
              end
  | None => 0
  end.

Theorem late_processing :
  exists γ γ1 γ2,
    run_labels Nat.eq_dec Bus prog (init Bus) ls = Some γ /\
    life_tag γ 2 = 3 /\
    emit_labels Nat.eq_dec γ 0 = [OReact 2 0; OReact 2 1] /\
    run_labels Nat.eq_dec Bus prog γ (emit_labels Nat.eq_dec γ 0 ++ [ORestart 2]) = Some γ1 /\
    life_tag γ1 2 = 4 /\ life_tag γ1 7 = 1 /\ life_tag γ1 8 = 1 /\
    step Nat.eq_dec Bus prog γ1 (LUndo 2) = None /\
    step Nat.eq_dec Bus prog γ1 (LRetireChild 2) = None /\
    step Nat.eq_dec Bus prog γ1 (LBegin 8) = None /\
    run_labels Nat.eq_dec Bus prog γ1 [LBegin 7; LStep 7] = Some γ2 /\
    life_tag γ2 7 = 3 /\ life_tag γ2 2 = 4.
Proof.
  destruct (run_labels Nat.eq_dec Bus prog (init Bus) ls) as [γ|] eqn:E; [|vm_compute in E; discriminate].
  vm_compute in E; injection E as <-.
  eexists; eexists; eexists; split; [reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  vm_compute; repeat split; reflexivity.
Qed.
