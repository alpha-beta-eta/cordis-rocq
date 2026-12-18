(* subst_midrun is parametric in R, O and puts no observation condition on them.
   With R = O = full relation on the Handles service (whose operations never fail),
   every two operations are OpR-related, so a row that allocates on the public key
   can be swapped mid-run for one that frees there.  subst_midrun applies, and the
   public key's state differs between the two runs. *)
From Stdlib Require Import List.
From Cordis Require Import Prelude Service Calculus Subst.
From Cordis Require Import Examples.SubstHandle.
Import ListNotations.

Definition RT : bool -> St Handles -> St Handles -> Prop := fun _ _ _ => True.
Definition OT : bool -> Out Handles -> Out Handles -> Prop := fun _ _ _ => True.

Lemma any_opr k a1 a2 : OpR Handles RT OT k a1 a2.
Proof.
  intros t s1 s2 _; destruct a1, a2; cbn; repeat split; intros; exact I.
Qed.

Inductive CC := A.
Definition body (a : HOp) : @Prog bool Handles CC :=
  @PProvide bool Handles CC true (@nil nat) (@POp bool Handles CC true a (fun _ => PDone)).
Definition p1 (c : CC) : @Component bool Handles CC := mkComponent [] [true] (body (Alloc 0)) [].
Definition p2 (c : CC) : @Component bool Handles CC := mkComponent [] [true] (body (Free 5)) [].

Lemma body_rel a b : ProgR Handles RT OT (body a) (body b).
Proof. constructor; [exact I|]; constructor; [apply any_opr|]; intros; constructor. Qed.

Lemma self c : CompR Handles RT OT (p1 c) (p1 c).
Proof. repeat split; apply body_rel. Qed.
Lemma swap c : CompR Handles RT OT (p1 c) (p2 c).
Proof. repeat split; apply body_rel. Qed.

Definition ls2 : list (@Label CC) := [OInsert A; LBegin 0; LStep 0; LStep 0].

Check subst_midrun Bool.bool_dec Handles RT OT p1 p2 self swap [] ls2 (init Handles) eq_refl.

Definition pub (o : option (@State bool Handles CC)) := option_map (fun γ => option_map (bst Handles) (binds Handles γ true)) o.
Compute pub (run_labels Bool.bool_dec Handles p1 (init Handles) ls2).
Compute pub (run_labels Bool.bool_dec Handles p2 (init Handles) ls2).

Lemma differ :
  pub (run_labels Bool.bool_dec Handles p1 (init Handles) ([] ++ ls2)) <>
  pub (run_labels Bool.bool_dec Handles p2 (init Handles) ls2).
Proof. vm_compute. discriminate. Qed.

(* rel_indist needs Pub, which fails here: related outputs need not be equal. *)
Lemma not_pub : ~ Pub Handles RT OT true.
Proof. intros (_ & H & _). specialize (H 0 1 I). discriminate. Qed.
Print Assumptions differ.
