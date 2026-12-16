From Stdlib Require Import List PeanoNat Lia.
From Cordis Require Import Prelude Service ServiceSeq Calculus Recovery Progress Termination Confluence Compose Summary Registry.
From Cordis Require Tiers Unified Reach.
Import ListNotations.

Definition Reg := Registry nat nat Nat.eq_dec.
(* true: provider of key 0; false: dependent on key 0, registers name 7, provides private key 1 *)
Definition prog (c : bool) : @Component nat Reg bool :=
  if c then {| deps := []; provs := [0]; body := @PProvide nat Reg bool 0 (fun _ => None) (@PDone nat Reg bool); reacts := [] |}
  else {| deps := [0]; provs := [1];
          body := @POp nat Reg bool 0 (Register nat nat 7 7) (fun _ => @PProvide nat Reg bool 1 (fun _ => None) (@PDone nat Reg bool));
          reacts := [] |}.

Definition rank (c : bool) : nat := if c then 0 else 1.

Lemma contract : Unified.Contract Reg prog (Tiers.reg_tier nat nat) 2 rank 1.
Proof.
  split.
  - exact (Tiers.registry_revertible nat nat Nat.eq_dec).
  - exact (Tiers.registry_confluent nat nat Nat.eq_dec).
  - intros k a b (c & c' & Ha & Hb & Hd).
    assert (NP : forall k x, ~ OpAt Reg k x (body Reg (prog true))).
    { intros k0 x H; cbn in H;
        repeat (match goal with H' : OpAt _ _ _ _ |- _ => inversion H'; subst; clear H' end). }
    destruct c; [exfalso; exact (NP _ _ Ha)|].
    destruct c'; [exfalso; exact (NP _ _ Hb)|].
    exfalso; exact (Hd 1 (or_introl eq_refl) (or_introl eq_refl)).
  - split; [|split].
    + intros []; cbn.
      * apply (bd_prov Reg 1); apply bd_done.
      * apply (bd_op Reg 1); intros _; apply (bd_prov Reg 0); apply bd_done.
    + intros c c' HA; unfold Above in HA; destruct HA as [(k & Hp & Hd) | [Hs | Hs]].
      * destruct c, c'; cbn in Hp, Hd; unfold rank;
          repeat (destruct Hp as [Hp|Hp]); repeat (destruct Hd as [Hd|Hd]); subst; try lia; try discriminate; try contradiction.
      * destruct c; cbn in Hs;
          repeat (match goal with H' : SpawnIn _ _ _ |- _ => inversion H'; subst; clear H' end).
      * destruct c; cbn in Hs; contradiction.
    + intros []; cbn; lia.
  - intros [] k Hk; cbn in *; destruct Hk as [<-|[]]; repeat constructor.
Qed.

(* A run under the contract: insert both, run the lifecycle; both end Active. *)
Definition obs (γ : @State nat Reg bool) : list bool :=
  map (fun n => match fibers Reg γ n with Some f => @is_active nat Reg bool (life Reg f) | None => false end) [0;1].
Definition ls0 := [OInsert true; OInsert false; LBegin 0; LStep 0; LStep 0; LBegin 1; LStep 1; LStep 1; LStep 1].
Compute option_map obs (run_labels Nat.eq_dec Reg prog (@init nat Reg bool) ls0).

(* OneInput is satisfiable at a state with two Active fibers: dispose the provider. *)
Definition γ0 : @State nat Reg bool :=
  match run_labels Nat.eq_dec Reg prog (@init nat Reg bool) ls0 with Some γ => γ | None => @init nat Reg bool end.

Lemma one_input : exists γ1, Unified.OneInput Nat.eq_dec Reg prog γ0 (ODispose 0) 0 γ1.
Proof.
  eexists; split; [|split; [|split]].
  - exists ls0; vm_compute; reflexivity.
  - intros n f Hf; destruct n as [|[|n]]; vm_compute in Hf;
      try discriminate; injection Hf as <-; vm_compute; auto.
  - right; left; reflexivity.
  - vm_compute; reflexivity.
Qed.
Print Assumptions contract.
Print Assumptions one_input.
