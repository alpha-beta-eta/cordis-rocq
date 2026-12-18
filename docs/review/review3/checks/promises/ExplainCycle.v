(* DS: no_silent_failure needs some acyclicity.  A declares key 0 and
   provides key 1; B declares key 1 and provides key 0.  Insert both: the
   state is well formed and settled, neither fiber is Active, and neither
   has any reason ([Explains] is inductive, so a chain must end at a root
   cause, and a cycle has none).
   coqc -Q theories Cordis docs/review/review3/checks/promises/ExplainCycle.v *)
From Stdlib Require Import List PeanoNat.
From Cordis Require Import Prelude Service Calculus Preservation Progress ReactRace ReachTwice
  Explain.
From Cordis Require Import Services.EventBus.
Import ListNotations.

Inductive Comp := CA | CB.
Local Notation Bus := (RegBus nat Nat.eq_dec).
Local Notation State := (@State nat Bus Comp).
Definition e0 : St Bus := [].

Definition prog (c : Comp) : @Component nat Bus Comp :=
  match c with
  | CA => {| deps := [0]; provs := [1]; body := PProvide 1 e0 PDone; reacts := [] |}
  | CB => {| deps := [1]; provs := [0]; body := PProvide 0 e0 PDone; reacts := [] |}
  end.

Definition labs : list (@Label Comp) := [OInsert CA; OInsert CB].
Definition g1 : State :=
  match run_labels Nat.eq_dec Bus prog (init Bus) labs with Some g => g | None => init Bus end.
Lemma E1 : run_labels Nat.eq_dec Bus prog (init Bus) labs = Some g1.
Proof. vm_compute; reflexivity. Qed.
Lemma W1 : WF Nat.eq_dec Bus prog g1.
Proof. exact (ReactRace.run_wf Nat.eq_dec Bus prog _ _ labs (wf_init Nat.eq_dec Bus prog) E1). Qed.
Lemma S1 : settled Bus prog g1.
Proof. apply (settledb_ok Nat.eq_dec Bus prog g1 W1); vm_compute; reflexivity. Qed.

Lemma present n f : fibers Bus g1 n = Some f -> (n = 0 \/ n = 1) /\ life Bus f = Inactive Bus None.
Proof.
  destruct n as [|[|n]]; vm_compute; intros H; try discriminate; injection H as <-; auto.
Qed.

Theorem no_reason n r : Explains Bus prog g1 n r -> False.
Proof.
  induction 1 as [n f e Hn Hl|n f k Hn Hl Hk Hb Hno|n f k p fp Hn Hl Hk Hb Hp Hin Ha
                 |n f k p fp r Hn Hl Hk Hb Hp Hin Ha Hx IH]; try exact IH.
  - destruct (present n f Hn) as [_ E]; congruence.
  - destruct (present n f Hn) as [[-> | ->] E]; vm_compute in Hn; injection Hn as <-;
      cbn in Hk; destruct Hk as [<-|[]].
    + apply (Hno 1 _ ltac:(vm_compute; reflexivity)); cbn; auto.
    + apply (Hno 0 _ ltac:(vm_compute; reflexivity)); cbn; auto.
  - destruct (present p fp Hp) as [_ E]; rewrite E in Ha; discriminate.
Qed.

(* All premises of no_silent_failure except the rank hold, and the
   conclusion fails, for both fibers. *)
Theorem cycle_silent :
  WF Nat.eq_dec Bus prog g1 /\ settled Bus prog g1 /\
  (exists f, fibers Bus g1 0 = Some f /\ is_active Bus (life Bus f) = false) /\
  ~ exists r, Explains Bus prog g1 0 r.
Proof.
  split; [exact W1|split; [exact S1|split]].
  - eexists; split; [vm_compute; reflexivity | reflexivity].
  - intros [r H]; exact (no_reason 0 r H).
Qed.

Print Assumptions cycle_silent.
