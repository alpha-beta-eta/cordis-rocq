(** * A reason, and recovery once it is gone ([Explain.v])

    Three plugins on the registry bus. A declares key 0 and provides key
    1; B declares key 1; P provides key 0. The user inserts A and B. At
    the settled state that follows, neither is Active, and the reason B
    gets is the chain "B waits for key 1, which A would provide; A waits
    for key 0, which nobody provides" ([why_b]). The user then inserts P
    and touches neither A nor B. At the next settled state B is Active,
    under the name its insertion drew, with the component it was inserted
    with ([b_recovers]). *)

From Stdlib Require Import List PeanoNat.
From Cordis Require Import Prelude Service Calculus Preservation Progress ReactRace ReachTwice
  Explain.
From Cordis Require Import Services.EventBus.
Import ListNotations.

Inductive Comp := CA | CB | CP.
Local Notation Bus := (RegBus nat Nat.eq_dec).
Local Notation State := (@State nat Bus Comp).

Definition e0 : St Bus := [].

Definition prog (c : Comp) : @Component nat Bus Comp :=
  match c with
  | CA => {| deps := [0]; provs := [1]; body := PProvide 1 e0 PDone; reacts := [] |}
  | CB => {| deps := [1]; provs := []; body := PDone; reacts := [] |}
  | CP => {| deps := []; provs := [0]; body := PProvide 0 e0 PDone; reacts := [] |}
  end.

Local Notation run := (run_labels Nat.eq_dec Bus prog).

(** Insert A (name 0) and B (name 1). *)
Definition first : list (@Label Comp) := [OInsert CA; OInsert CB].
(** Insert P (name 2); P, A and B load in turn. *)
Definition then_p : list (@Label Comp) :=
  [OInsert CP; LBegin 2; LStep 2; LStep 2; LBegin 0; LStep 0; LStep 0; LBegin 1; LStep 1].

Theorem why_b :
  exists γ1, run (init Bus) first = Some γ1 /\
    WF Nat.eq_dec Bus prog γ1 /\ settled Bus prog γ1 /\
    Explains Bus prog γ1 1 (RVia 1 1 0 (RNoProvider 0 0)).
Proof.
  destruct (run (init Bus) first) as [γ1|] eqn:E; [|vm_compute in E; discriminate].
  assert (W : WF Nat.eq_dec Bus prog γ1)
    by exact (ReactRace.run_wf Nat.eq_dec Bus prog _ _ first (wf_init Nat.eq_dec Bus prog) E).
  exists γ1; split; [reflexivity|split; [exact W|split]].
  - apply (settledb_ok Nat.eq_dec Bus prog γ1 W); vm_compute in E; injection E as <-; vm_compute; reflexivity.
  - vm_compute in E; injection E as <-.
    eapply ex_via; [reflexivity | reflexivity | cbn; auto | reflexivity
                   | reflexivity | cbn; auto | reflexivity |].
    eapply ex_none; [reflexivity | reflexivity | cbn; auto | reflexivity |].
    intros [|[|p]] fp Hp; cbn in Hp; [injection Hp as <-; cbn; intuition discriminate
                                    | injection Hp as <-; cbn; tauto | discriminate].
Qed.

Theorem b_recovers :
  exists γ1 γ2, run (init Bus) first = Some γ1 /\ run γ1 then_p = Some γ2 /\
    settled Bus prog γ2 /\
    exists f1 f2, fibers Bus γ1 1 = Some f1 /\ fibers Bus γ2 1 = Some f2 /\
      is_active Bus (life Bus f1) = false /\ is_active Bus (life Bus f2) = true /\
      comp Bus f2 = CB.
Proof.
  destruct (run (init Bus) first) as [γ1|] eqn:E1; [|vm_compute in E1; discriminate].
  destruct (run γ1 then_p) as [γ2|] eqn:E2;
    [|vm_compute in E1; injection E1 as <-; vm_compute in E2; discriminate].
  assert (W : WF Nat.eq_dec Bus prog γ2).
  { apply (ReactRace.run_wf Nat.eq_dec Bus prog γ1 γ2 then_p); [|exact E2].
    exact (ReactRace.run_wf Nat.eq_dec Bus prog _ _ first (wf_init Nat.eq_dec Bus prog) E1). }
  exists γ1, γ2; split; [reflexivity|split; [exact E2|split]].
  - apply (settledb_ok Nat.eq_dec Bus prog γ2 W).
    vm_compute in E1; injection E1 as <-; vm_compute in E2; injection E2 as <-; vm_compute; reflexivity.
  - vm_compute in E1; injection E1 as <-; vm_compute in E2; injection E2 as <-.
    eexists; eexists; repeat split; reflexivity.
Qed.
