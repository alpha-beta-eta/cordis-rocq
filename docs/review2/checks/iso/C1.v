From Stdlib Require Import List PeanoNat Lia.
From Cordis Require Import Prelude Service Calculus Preservation Progress Termination Confluence FailAbsent ClosureLoc.
From Cordis Require Import ReachTwice.
Import ListNotations.

(* U = {4, 5}:4 提供 k1,5 依赖 k1。U 外:0 声明提供 k0 却不提供,1 失败,3 自环(从未插入,且无秩)。 *)
Definition progC (c : nat) : @Component nat ΣT nat :=
  match c with
  | 0 => mkComponent [] [0] PDone []
  | 1 => mkComponent [] [] PFail []
  | 3 => mkComponent [5] [5] PDone []
  | 4 => mkComponent [] [1] (PProvide 1 (tt : St ΣT) PDone) []
  | 5 => mkComponent [1] [] PDone []
  | _ => mkComponent [] [] PDone []
  end.
Notation runC := (Calculus.run_labels Nat.eq_dec ΣT progC).
Definition getC (o : option (@State nat ΣT nat)) := match o with Some g => g | None => @init nat ΣT nat end.
Definition LC : list (@Label nat) :=
  [OInsert 0; OInsert 1; OInsert 4; OInsert 5; LBegin 0; LStep 0; LBegin 1; LStep 1; LUnloaded 1;
   LBegin 2; LStep 2; LStep 2; LBegin 3; LStep 3].
Definition gC := getC (runC (@init nat ΣT nat) LC).
Lemma runC_ok : runC (@init nat ΣT nat) LC = Some gC.
Proof. vm_compute. reflexivity. Qed.
Compute (map (fun m => match fibers ΣT gC m with Some f => Some (comp ΣT f, life ΣT f) | None => None end) [0;1;2;3;4;5]).

Definition ub (c : nat) : Prop := c = 4 \/ c = 5.
Lemma Hclosed : forall c c' k, ub c -> In k (deps ΣT (progC c)) -> In k (provs ΣT (progC c')) -> ub c'.
Proof.
  intros c c' k [->| ->] Hk Hp; cbn in Hk; [destruct Hk|].
  destruct Hk as [<-|[]].
  unfold ub; destruct c' as [|[|[|[|[|[|c']]]]]]; cbn in Hp;
    first [left; reflexivity | right; reflexivity | exfalso; intuition discriminate].
Qed.
Definition rk (c : nat) := if Nat.eqb c 5 then 1 else 0.
Lemma HrankU : forall c c' k, ub c -> In k (deps ΣT (progC c)) -> In k (provs ΣT (progC c')) -> rk c' < rk c.
Proof.
  intros c c' k Hu Hk Hp; pose proof (Hclosed c c' k Hu Hk Hp) as Hu'.
  destruct Hu as [->| ->]; cbn in Hk; [destruct Hk|].
  destruct Hk as [<-|[]]; destruct Hu' as [->| ->]; cbn in *; [lia|exfalso; intuition discriminate].
Qed.
Lemma TotalU : forall c k, ub c -> In k (provs ΣT (progC c)) -> AllDoneProv ΣT k (body ΣT (progC c)).
Proof.
  intros c k [->| ->] Hk; cbn in Hk; [|destruct Hk].
  destruct Hk as [<-|[]]; cbn. repeat constructor.
Qed.

Lemma urest : URest ΣT progC ub gC.
Proof.
  intros n f Hn Hu.
  assert (Hw : WF Nat.eq_dec ΣT progC gC) by exact (ClosureLoc.wf_run Nat.eq_dec ΣT progC _ _ LC (wf_init Nat.eq_dec ΣT progC) runC_ok).
  assert (S : settled ΣT progC gC) by (apply (settledb_ok Nat.eq_dec ΣT progC _ Hw); vm_compute; reflexivity).
  split; [exact (S n f Hn)|].
  pose proof (wf_names Nat.eq_dec ΣT progC gC Hw n f Hn) as Hlt.
  assert (E : next ΣT gC = 5) by (vm_compute; reflexivity). rewrite E in Hlt.
  destruct n as [|[|[|[|[|[|n]]]]]]; try lia; vm_compute in Hn; try discriminate;
    injection Hn as <-; vm_compute in Hu |- *;
    first [exfalso; destruct Hu; discriminate | reflexivity].
Qed.
Print Assumptions urest.
Check (closure_agree_run Nat.eq_dec ΣT progC ub Hclosed rk HrankU TotalU LC LC gC gC
         3 _ 3 _ runC_ok runC_ok urest urest).
