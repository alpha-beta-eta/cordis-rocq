(* CS: the only use of the rank hypothesis [Hrank] in the safety part of
   Ext/Rewind.v is [frame_lc], which goes through [Termination.lstep_effects]
   (it needs a rank to rule out a fiber holding a spawn item for itself).
   [Frame] only speaks of the other fibers, so it holds from [WF] alone.
   With this lemma in place of [frame_lc], [phi_step] and hence the [PhI]
   half of [ext_tinv] need neither a rank nor [HK]. *)
From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Service Calculus Preservation Ext.Rewind.
Import ListNotations.

Section F.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Ltac other :=
    let m := fresh "m" in let Hm := fresh "Hm" in
    solve [intros m Hm; left; cbn;
           repeat (unfold fupd; cbn);
           apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity].

  Lemma frame_lc_norank (γ γ' : State Σ) n (ℓ : @Label C) :
    WF K_eq_dec Σ prog γ -> In ℓ (lifecycle_labels n) -> step K_eq_dec Σ prog γ ℓ = Some γ' ->
    @Frame K Σ C γ γ' n.
  Proof.
    intros W Hin H.
    cbn in Hin; repeat (destruct Hin as [<-|Hin]); [| | | | | | | | destruct Hin];
      cbn [step] in H; destruct (fibers Σ γ n) as [fn|] eqn:Hn; try discriminate.
    - (* LBegin *)
      destruct (life Σ fn) as [[z|]| | |]; try discriminate; destruct (target Σ prog γ n); try discriminate.
      injection H as <-; other.
    - (* LStep *)
      destruct (life Σ fn) as [|P acc w| |]; try discriminate.
      destruct (may_step K_eq_dec Σ prog γ n P w); [|discriminate]; injection H as <-.
      unfold load_step; destruct P;
        repeat match goal with
               | |- context [if ?b then _ else _] => destruct b
               | |- context [match ?x with _ => _ end] => destruct x
               end; try other.
      (* the spawn branch: a new fiber at [next γ], which was free *)
      intros m1 Hm1; cbn; unfold fupd; apply Nat.eqb_neq in Hm1 as Hm'; rewrite Hm'.
      destruct (Nat.eqb_spec m1 (next Σ γ)) as [->|]; [right; right|left; reflexivity].
      destruct (fibers Σ γ (next Σ γ)) as [fx|] eqn:E; [|reflexivity].
      pose proof (wf_names _ _ _ _ W _ _ E); lia.
    - (* LDivert *)
      destruct (life Σ fn); try discriminate; destruct (target_is _ _ _ _ _); try discriminate; injection H as <-; other.
    - (* LLeave *)
      destruct (life Σ fn); try discriminate; destruct (target_is _ _ _ _ _); try discriminate; injection H as <-; other.
    - (* LUndo *)
      destruct (life Σ fn) as [| | |[|u acc] w z]; try discriminate.
      destruct (held _ _ _ _); [discriminate|].
      unfold undo_step in H; destruct u as [k p t g|k p|m0].
      + destruct (binds Σ γ k) as [b|]; [destruct (Nat.eqb (pid Σ b) p)|]; injection H as <-; other.
      + destruct (relied _ _ _ _); [discriminate|].
        destruct (binds Σ γ k) as [b|]; [destruct (Nat.eqb (pid Σ b) p)|]; injection H as <-; other.
      + destruct (fibers Σ γ m0); [discriminate|]; injection H as <-; other.
    - (* LRetireChild: the child only changes its disposed flag *)
      destruct (life Σ fn) as [| | |[|[k p t g|k p|mm] acc] w z]; try discriminate.
      destruct (fibers Σ γ mm) as [g|] eqn:Hg; [|discriminate].
      destruct (_ || _); [discriminate|]; injection H as <-.
      intros m Hm; cbn; unfold fupd; destruct (Nat.eqb_spec m mm) as [->|].
      + right; left; exists g, true; split; [exact Hg | reflexivity].
      + left; reflexivity.
    - (* LUnloaded *)
      destruct (life Σ fn) as [| | |[|u acc] w z]; try discriminate; injection H as <-; other.
    - (* LRemove *)
      destruct (life Σ fn); try discriminate; destruct (_ && _); [|discriminate]; injection H as <-; other.
  Qed.
End F.
Print Assumptions frame_lc_norank.
