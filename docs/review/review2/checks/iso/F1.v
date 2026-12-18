From Stdlib Require Import List PeanoNat Lia.
From Cordis Require Import Prelude Service Calculus Preservation Progress Termination Confluence FailAbsent.
From Cordis Require Import ReachTwice.
From Cordis Require ClosureLoc.
Import ListNotations.

(* 0: X 声明提供 k0 却不提供(违反 TotalProv),与别人无关
   1: Fl 失败
   2: Y 无依赖、无提供,完全无辜
   3: Z 自己提供自己依赖的键(表里有、从未插入):Above 3 3 *)
Definition progF (c : nat) : @Component nat ΣT nat :=
  match c with
  | 0 => mkComponent [] [0] PDone []
  | 1 => mkComponent [] [] PFail []
  | 2 => mkComponent [] [] PDone []
  | 3 => mkComponent [5] [5] PDone []
  | _ => mkComponent [] [] PDone []
  end.

Notation runF := (Calculus.run_labels Nat.eq_dec ΣT progF).
Definition getF (o : option (@State nat ΣT nat)) := match o with Some g => g | None => @init nat ΣT nat end.
Definition LF : list (@Label nat) :=
  [OInsert 0; OInsert 1; OInsert 2; LBegin 0; LStep 0; LBegin 1; LStep 1; LUnloaded 1; LBegin 2; LStep 2].
Definition gF := getF (runF (@init nat ΣT nat) LF).

Lemma runF_ok : runF (@init nat ΣT nat) LF = Some gF.
Proof. vm_compute. reflexivity. Qed.

(* 可达、落定 *)
Lemma gF_wf : WF Nat.eq_dec ΣT progF gF.
Proof. exact (ClosureLoc.wf_run Nat.eq_dec ΣT progF _ _ LF (wf_init Nat.eq_dec ΣT progF) runF_ok). Qed.

Lemma gF_settled : settled ΣT progF gF.
Proof. apply (settledb_ok Nat.eq_dec ΣT progF _ gF_wf); vm_compute; reflexivity. Qed.

(* 失败的 fiber 1、无辜的 fiber 2 *)
Compute (match fibers ΣT gF 1 with Some f => Some (life ΣT f) | None => None end).
Compute (match fibers ΣT gF 2 with Some f => Some (life ΣT f) | None => None end).
Compute (match fibers ΣT gF 0 with Some f => Some (life ΣT f) | None => None end).

(* gF 上 ProvideInv 不成立,所以 CInv0 不成立,fail_absent/fail_two 都用不上 *)
Lemma gF_not_cinv0 Kb : ~ CInv0 Nat.eq_dec ΣT progF Kb gF.
Proof.
  intros [_ PI].
  assert (H0 : exists f, fibers ΣT gF 0 = Some f) by (vm_compute; eexists; reflexivity).
  destruct H0 as [f Hf].
  pose proof (PI 0 f Hf) as P. revert P Hf. vm_compute.
  intros P Hf. injection Hf as <-. destruct (P 0 (or_introl eq_refl)) as [p Hp]; destruct Hp.
Qed.

(* 表里有一个从未插入的自环组件,全局秩就不存在,FailAbsent 的节假设 Hrank 无法满足 *)
Lemma no_rank : ~ exists rank : nat -> nat, forall c c', Above ΣT progF c c' -> rank c < rank c'.
Proof.
  intros [rank H]. specialize (H 3 3).
  assert (A : Above ΣT progF 3 3) by (left; exists 5; cbn; auto).
  specialize (H A); lia.
Qed.
