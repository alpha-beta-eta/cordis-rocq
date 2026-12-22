(** * Data written without a restart: two quiet ends (docs/properties/PROPERTIES.md, R3)

    Plugin A reads persistent data [w] when it loads and provides key 0
    with a state chosen by it: no hook for [w = 0], one hook for [w = 1].
    A runtime write sets [w] from 0 to 1 and does not restart A. The
    world changes outside the calculus, so an execution is a run under
    [prog 0] up to the write and a run under [prog 1] after it.

    The two executions take the same inputs: insert A, restart A, write.
    In the first the restart comes after the write, and A provides by the
    new data; in the second it comes before, and A keeps providing by the
    old data. Both end quiet under the current table [prog 1], and their
    ends differ; the second also differs from a cold start under the
    current data. Data read at load and written at runtime without a
    restart therefore leaves an end that depends on whether a restart
    happened before or after the write. In the model of [Ext/Reload.v] a
    write is an update, which restarts ([update_static]). *)

From Stdlib Require Import List PeanoNat.
From Cordis Require Import Prelude Service Calculus EventBus Counterexamples.ReactRace.
Import ListNotations.

Inductive Comp := CA.
Local Notation Bus := (RegBus nat Nat.eq_dec).
Local Notation State := (@State nat Bus Comp).

(** The state A provides, by the data it read. *)
Definition st (w : nat) : St Bus := match w with 0 => [] | _ => [(7, 0)] end.

Definition prog (w : nat) (c : Comp) : @Component nat Bus Comp :=
  {| deps := []; provs := [0]; body := PProvide 0 (st w) PDone; reacts := [] |}.

Local Notation run w := (run_labels Nat.eq_dec Bus (prog w)).
Local Notation quiet w := (quiet Nat.eq_dec Bus (prog w)).

(** Insert A and let it load. *)
Definition pre : list (@Label Comp) := [OInsert CA; LBegin 0; LStep 0; LStep 0].
(** Restart A: unload it and load it again. *)
Definition rst : list (@Label Comp) := [ORestart 0; LUndo 0; LUnloaded 0; LBegin 0; LStep 0; LStep 0].

Definition provided (γ : State) : option (St Bus) := option_map (bst Bus) (binds Bus γ 0).

(** The only fiber is 0; at any other name no rule applies. *)
Lemma quiet_one w (γ : State) :
  (forall n, fibers Bus γ (S n) = None) ->
  (forall ℓ, In ℓ (lifecycle_labels 0) -> step Nat.eq_dec Bus (prog w) γ ℓ = None) ->
  quiet w γ.
Proof.
  intros Hn H0 [|n] ℓ Hin; [exact (H0 ℓ Hin)|].
  exact (step_absent Nat.eq_dec Bus (prog w) γ (S n) ℓ (Hn n) Hin).
Qed.

(** R3. Same inputs, the restart after or before the write: both end
    quiet under the current data, A provides by the new data in one and
    by the old data in the other, and a cold start under the current data
    agrees with the first only. *)
Theorem write_no_restart :
  exists γa γ1 γ2 γc,
    run 0 (init Bus) pre = Some γa /\ run 1 γa rst = Some γ1 /\
    run 0 (init Bus) (pre ++ rst) = Some γ2 /\
    run 1 (init Bus) pre = Some γc /\
    quiet 1 γ1 /\ quiet 1 γ2 /\ quiet 1 γc /\
    provided γ1 = Some [(7, 0)] /\ provided γ2 = Some [] /\ provided γc = Some [(7, 0)].
Proof.
  destruct (run 0 (init Bus) pre) as [γa|] eqn:Ea; [|vm_compute in Ea; discriminate].
  destruct (run 1 γa rst) as [γ1|] eqn:E1; [|vm_compute in Ea; injection Ea as <-; vm_compute in E1; discriminate].
  destruct (run 0 (init Bus) (pre ++ rst)) as [γ2|] eqn:E2; [|vm_compute in E2; discriminate].
  destruct (run 1 (init Bus) pre) as [γc|] eqn:Ec; [|vm_compute in Ec; discriminate].
  exists γa, γ1, γ2, γc; do 4 (split; [first [reflexivity|exact E1]|]).
  vm_compute in Ea; injection Ea as <-.
  vm_compute in E1; injection E1 as <-.
  vm_compute in E2; injection E2 as <-.
  vm_compute in Ec; injection Ec as <-.
  repeat split; try reflexivity;
    apply quiet_one; [intros n; reflexivity| intros ℓ Hin; cbn in Hin; repeat (destruct Hin as [<-|Hin]; [vm_compute; reflexivity|]); destruct Hin
                     |intros n; reflexivity| intros ℓ Hin; cbn in Hin; repeat (destruct Hin as [<-|Hin]; [vm_compute; reflexivity|]); destruct Hin
                     |intros n; reflexivity| intros ℓ Hin; cbn in Hin; repeat (destruct Hin as [<-|Hin]; [vm_compute; reflexivity|]); destruct Hin].
Qed.
