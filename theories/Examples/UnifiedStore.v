(** * The unified statement over a service that meets one tier only

    A variable store ([Tiers.VStore]) is revertible for the relation
    "different variables" ([Tiers.var_tier]), but its inverse depends on
    the state, so it meets the confluence tier for no relation
    ([Tiers.store_not_confluent]). Under the earlier single premise
    ([Unified.Contract]) no table over it got any clause. With the
    premises split ([Unified.unified_clauses]) such a table gets every
    clause but confluence.

    The table: [P] provides key 0 (a store); [W1] and [W2] depend on key
    0, set variables 1 and 2 of it, and each provides a private key so
    that two instances of one writer do not pair with each other. The two
    writers do pair on key 0, and set different variables, so [Covers]
    holds for [var_tier] and is not empty. *)

From Stdlib Require Import List PeanoNat Lia.
From Cordis Require Import Prelude Service Calculus Recovery Progress Termination Summary.
From Cordis Require Tiers Unified.
Import ListNotations.

Definition VS := Tiers.VStore nat nat Nat.eq_dec.
Inductive C := P | W1 | W2.

Definition C_eq_dec (x y : C) : {x = y} + {x <> y}.
Proof. decide equality. Defined.

Definition writer (x : nat) (v : nat) (own : nat) : @Component nat VS C :=
  {| deps := [0]; provs := [own];
     body := @POp nat VS C 0 (Tiers.SetVar nat nat x v)
               (fun _ => @PProvide nat VS C own (fun _ => 0) (@PDone nat VS C));
     reacts := [] |}.

Definition prog (c : C) : @Component nat VS C :=
  match c with
  | P => {| deps := []; provs := [0];
            body := @PProvide nat VS C 0 (fun _ => 0) (@PDone nat VS C); reacts := [] |}
  | W1 => writer 1 5 1
  | W2 => writer 2 7 2
  end.

Definition rank (c : C) : nat := match c with P => 0 | _ => 1 end.

Lemma ops_of c k a : OpAt VS k a (body VS (prog c)) ->
  match c with P => False | W1 => a = Tiers.SetVar nat nat 1 5 | W2 => a = Tiers.SetVar nat nat 2 7 end.
Proof.
  intros H; destruct c; cbn in H;
    repeat (match goal with H' : OpAt _ _ _ _ |- _ => inversion H'; subst; clear H' end);
    reflexivity.
Qed.

(** The recovery tier holds, with a non-empty [Covers]. *)
Lemma store_rec_tier : Unified.RecTier VS prog (Tiers.var_tier nat nat).
Proof.
  split; [exact (Tiers.store_revertible nat nat Nat.eq_dec)|].
  intros k a b (c & c' & Ha & Hb & Hd).
  apply ops_of in Ha; apply ops_of in Hb.
  destruct c, c'; try contradiction; subst; unfold Tiers.var_tier; cbn; try discriminate;
    exfalso; apply (Hd _ (or_introl eq_refl)); left; reflexivity.
Qed.

(** The two writers do pair: [Covers] is not vacuous here. *)
Lemma writers_pair : CoPair VS prog 0 (Tiers.SetVar nat nat 1 5) (Tiers.SetVar nat nat 2 7).
Proof.
  exists W1, W2; split; [constructor|split; [constructor|]].
  intros k [<-|[]] [H|[]]; discriminate.
Qed.

Lemma store_obligations : Obligations VS prog 2 rank 1.
Proof.
  split; [|split].
  - intros []; cbn.
    + apply (bd_prov VS 1); apply bd_done.
    + apply (bd_op VS 1); intros _; apply (bd_prov VS 0); apply bd_done.
    + apply (bd_op VS 1); intros _; apply (bd_prov VS 0); apply bd_done.
  - intros c c' HA; unfold Above in HA; destruct HA as [(k & Hp & Hd) | [Hs | Hs]].
    + destruct c, c'; cbn in Hp, Hd; unfold rank;
        repeat (destruct Hp as [Hp|Hp]); repeat (destruct Hd as [Hd|Hd]); subst; try lia; try discriminate; try contradiction.
    + destruct c; cbn in Hs;
        repeat (match goal with H' : SpawnIn _ _ _ |- _ => inversion H'; subst; clear H' end).
    + destruct c; cbn in Hs; contradiction.
  - intros []; cbn; lia.
Qed.

(** The confluence tier fails for every relation, as does the earlier
    single premise. *)
Lemma store_no_conf_tier G Kb rk Rb : ~ Unified.ConfTier VS prog G Kb rk Rb.
Proof.
  intros H; exact (Tiers.store_not_confluent nat nat Nat.eq_dec 0 0 1 ltac:(discriminate) G (Unified.cf_conf _ _ _ _ _ _ H)).
Qed.

Lemma store_no_contract G Kb rk Rb : ~ Unified.Contract VS prog G Kb rk Rb.
Proof. intros H; exact (store_no_conf_tier _ _ _ _ (Unified.contract_conf _ _ _ _ _ _ H)). Qed.

(** Every clause but confluence. *)
Theorem store_clauses :
  Unified.Safety Nat.eq_dec VS prog /\ Unified.GlitchP Nat.eq_dec VS prog /\
  Unified.SubstP Nat.eq_dec VS prog /\ Unified.IsolationP Nat.eq_dec VS prog /\
  Unified.ReachP Nat.eq_dec VS prog /\ Unified.OnceP Nat.eq_dec VS prog /\
  Unified.FreshP Nat.eq_dec VS prog /\ Unified.Liveness Nat.eq_dec VS prog /\
  Unified.CleanP Nat.eq_dec VS prog /\ Unified.RecoveryP Nat.eq_dec VS prog.
Proof.
  destruct (Unified.unified_clauses Nat.eq_dec VS prog) as (Hs & Hg & Hu & Hi & Hr & Hl & Hcl & Hrec & _).
  destruct (Hr 2 rank (Unified.obligations_ranked VS prog _ _ _ store_obligations)) as (H1 & H4 & Hf).
  exact (conj Hs (conj Hg (conj Hu (conj Hi (conj H1 (conj H4 (conj Hf
           (conj (Hl _ _ _ store_obligations)
           (conj (Hcl _ _ (Unified.obligations_rankb VS prog _ _ _ store_obligations))
                 (Hrec _ store_rec_tier)))))))))).
Qed.

(** The table runs: both writers write, and the store at key 0 holds both
    values. *)
Definition ls0 := [OInsert P; OInsert W1; OInsert W2; LBegin 0; LStep 0; LStep 0;
                   LBegin 1; LStep 1; LStep 1; LStep 1; LBegin 2; LStep 2; LStep 2; LStep 2].

Example both_written :
  option_map (fun γ => match binds VS γ 0 with Some b => Some (bst VS b 1, bst VS b 2) | None => None end)
    (run_labels Nat.eq_dec VS prog (@init nat VS C) ls0) = Some (Some (5, 7)).
Proof. vm_compute. reflexivity. Qed.
