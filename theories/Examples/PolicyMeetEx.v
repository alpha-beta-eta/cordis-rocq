(** * Two policies that replace pairwise checks (docs/properties/INTEGRITY.md §4)

    - The append-only key of [KeyPolicyEx]: others may append, the
      provider may do anything. [log_rev_policy] is checked once, and
      every table in the policy has exact recovery ([log_recovery]).
      [SetBase] is not independent of itself ([setbase_clash]), which the
      policy never asks: only a provider performs it. A table in which
      two dependents set the base has no cover at all ([bad_uncovered]).
    - A tally: an integer others may add to. [tally_conf_policy] gives
      confluence for every table in the policy ([tally_confluence]),
      though the service also has an operation, [Double], that does not
      commute with [Add] ([double_clash]). *)

From Stdlib Require Import List PeanoNat Bool ZArith Lia RelationClasses.
From Cordis Require Import Prelude Service ServiceSeq Calculus Recovery Progress Confluence
  SpawnConf Dynamic Compose Summary PolicyMeet KeyPolicyEx.
Import ListNotations.

(** ** The append-only key *)

(** The provider keeps every operation. *)
Definition own (k : nat) (a : Op Log) : Prop := True.

Lemma live_drop t u s : t <> u -> live u (drop t s) = live u s.
Proof.
  intros Ne; destruct s as [l es]; unfold live, drop; cbn.
  induction es as [|[x v] es IH]; cbn; [reflexivity|].
  destruct (Nat.eqb_spec x t) as [->|]; cbn; rewrite IH; [|reflexivity].
  destruct (Nat.eqb_spec t u); [contradiction | reflexivity].
Qed.

Lemma drop_fresh t s : live t s = false -> drop t s = s.
Proof.
  destruct s as [l es]; unfold live, drop; cbn; intros H; f_equal.
  induction es as [|[x v] es IH]; cbn in *; [reflexivity|].
  destruct (Nat.eqb x t); [discriminate|]; cbn; f_equal; exact (IH H).
Qed.

Lemma drop_comm t u s : drop t (drop u s) = drop u (drop t s).
Proof.
  destruct s as [l es]; unfold drop; cbn; f_equal.
  induction es as [|[x v] es IH]; cbn; [reflexivity|].
  destruct (Nat.eqb x t) eqn:E, (Nat.eqb x u) eqn:E'; cbn; rewrite ?E, ?E'; cbn; rewrite ?IH; reflexivity.
Qed.

(** What the inverses are. *)
Lemma log_yields a t g : yields (Σ := Log) a t g ->
  match a with
  | Append _ => g = drop t
  | SetBase _ => exists l, g = fun x => (l, snd x)
  end.
Proof.
  intros (s & s' & o & H); destruct a as [v|l]; cbn in H.
  - destruct (live t s); [discriminate|]; injection H as _ <- _; reflexivity.
  - injection H as _ <- _; exists (fst s); reflexivity.
Qed.

Theorem log_rev_policy : RevPolicy Log open own.
Proof.
  split.
  - intros a t _; constructor.
    + intros s s' g o H; destruct a as [v|l]; cbn in H.
      * destruct (live t s) eqn:L; [discriminate|]; injection H as <- <- _.
        cbn; unfold drop; cbn; rewrite Nat.eqb_refl; cbn.
        exact (drop_fresh t s L).
      * injection H as <- <- _; destruct s; reflexivity.
    + intros s1 s2 ->; unfold res_eq; destruct (run a t s2) as [[[s g] o]|]; [|exact I].
      split; [reflexivity|]; split; [intros x; reflexivity | reflexivity].
    + intros s s' g o _ x y ->; reflexivity.
  - intros a b ta tb (k & HM) Ne g Hg; apply log_yields in Hg.
    assert (Hab : (exists v, a = Append v) \/ (exists v, b = Append v)) by (unfold open in HM; tauto).
    destruct a as [v|l]; [subst g | destruct Hg as [l0 ->]].
    + split.
      * intros x; destruct b as [v'|l']; cbn [Log run]; unfold shifted, lrun.
        -- rewrite (live_drop ta tb x Ne); destruct (live tb x); [exact I|].
           split; [|split; [intros y; reflexivity | reflexivity]].
           unfold drop; cbn; rewrite (proj2 (Nat.eqb_neq tb ta) (not_eq_sym Ne)); reflexivity.
        -- split; [reflexivity|]; split; [intros y; reflexivity | reflexivity].
      * intros h x Hh; apply log_yields in Hh; destruct b as [v'|l'];
          [subst h; apply drop_comm | destruct Hh as [l1 ->]; reflexivity].
    + destruct Hab as [[v E]|[v ->]]; [discriminate E|]; split.
      * intros x; cbn [Log run]; unfold shifted, lrun; change (live tb (l0, snd x)) with (live tb x); destruct (live tb x); [exact I|].
        split; [reflexivity|]; split; [intros y; reflexivity | reflexivity].
      * intros h x Hh; apply log_yields in Hh; subst h; reflexivity.
Qed.

Theorem setbase_clash : ~ RevertIndep (Σ := Log) (SetBase []) 0 (SetBase [1]) 1.
Proof.
  intros H; destruct (H (fun x => ([2], snd x))) as [H1 _].
  - exists ([2], []), ([], []), tt; reflexivity.
  - specialize (H1 ([], [])); cbn in H1; destruct H1 as [E _]; discriminate E.
Qed.

Lemma log_in_policy c : InPolicy Nat.eq_dec Log open own (prog false) c.
Proof.
  intros k a H; destruct c; cbn in H; inversion H; subst; cbn; [exists 7; reflexivity| |];
    match goal with H' : OpAt _ _ _ PDone |- _ => inversion H' end.
Qed.

Corollary log_recovery n ls γ σ :
  shadow_run Nat.eq_dec Log (prog false) n (@init nat Log bool) ls (fun _ => None) = Some (γ, σ) ->
  match fibers Log γ n with Some f => is_installed Log (life Log f) = false | None => True end ->
  forall k, match binds Log γ k, σ k with
            | Some b, Some s => bst Log b = s
            | None, None => True
            | _, _ => False
            end.
Proof. exact (policy_recovery Nat.eq_dec Log open own (prog false) log_in_policy n ls γ σ log_rev_policy). Qed.

(** Two dependents that set the base meet: no relation covers the table
    and is revert-independent. *)
Definition prog2 (c : bool) : @Component nat Log bool :=
  {| deps := [0]; provs := [];
     body := POp (Σ := Log) 0 (SetBase (if c then [] else [1])) (fun _ => PDone); reacts := [] |}.

Theorem bad_uncovered G : RevertibleU Log prog2 G -> ~ Covers Log prog2 G.
Proof.
  intros [_ HR] HC; apply setbase_clash, HR; [|discriminate].
  apply (HC 0); exists true, false; split; [constructor|]; split; [constructor|]; intros k [].
Qed.

(** ** The tally *)
Inductive TOp := Add (z : Z) | Double.

Definition Tally : Service :=
  {| St := Z; st_eq := eq; st_eq_equiv := eq_equivalence; Op := TOp; Out := unit;
     run a (_ : nat) s :=
       match a with
       | Add z => Some ((s + z)%Z, (fun x => (x - z)%Z), tt)
       | Double => Some ((2 * s)%Z, (fun x => (x / 2)%Z), tt)
       end |}.

Definition adds (k : nat) (a : Op Tally) : Prop := exists z, a = Add z.

Theorem tally_conf_policy : ConfPolicy Tally adds adds.
Proof.
  constructor.
  - intros a t (k & H); assert (Ha : exists z, a = Add z) by (destruct H; assumption).
    destruct Ha as [z ->]; constructor.
    + intros s s' g o [= <- <- _]; cbn; lia.
    + intros s1 s2 E; cbn in *; subst; repeat split; intros x; reflexivity.
    + intros s s' g o [= _ <- _] x y E; cbn in *; congruence.
  - intros a t s1 s2 s1' s2' g1 g2 o1 o2 (k & H) H1 H2.
    assert (Ha : exists z, a = Add z) by (destruct H; assumption); destruct Ha as [z ->].
    injection H1 as _ <- _; injection H2 as _ <- _; intros x; reflexivity.
  - intros a t t' s _; destruct a; cbn; split; reflexivity.
  - intros a b ta tb g (k & H) Ne Hy x _.
    assert (Hab : (exists z, a = Add z) /\ (exists z, b = Add z)) by (unfold adds in H; tauto).
    destruct Hab as [[z ->] [z' ->]]; destruct Hy as (s & s' & o & [= _ <- _]); cbn.
    split; [lia|]; split; [intros y; reflexivity | reflexivity].
  - intros a b ta tb (k & H) Ne s.
    assert (Hab : (exists z, a = Add z) /\ (exists z, b = Add z)) by (unfold adds in H; tauto).
    destruct Hab as [[z ->] [z' ->]]; cbn; split; [lia|]; split; reflexivity.
Qed.

Theorem double_clash : ~ Commute (Σ := Tally) (Add 1) 0 Double 1.
Proof. intros H; specialize (H 0%Z); cbn in H; destruct H as [E _]; discriminate E. Qed.

(** Any table whose components only add: one policy check each, no pair. *)
Corollary tally_confluence {C : Type} (prog : C -> @Component nat Tally C) rank ins γ1 γ2 rs1 rs2 :
  (forall c, InPolicy Nat.eq_dec Tally adds adds prog c) -> RankInc Tally prog rank ->
  DRun Nat.eq_dec Tally prog (@init nat Tally C) [] ins γ1 rs1 ->
  DRun Nat.eq_dec Tally prog (@init nat Tally C) [] ins γ2 rs2 ->
  quiet Nat.eq_dec Tally prog γ1 -> quiet Nat.eq_dec Tally prog γ2 ->
  NoFailed Tally γ1 -> NoFailed Tally γ2 ->
  AgreeL Tally (slab rs1 ins) (slab rs2 ins) γ1 γ2.
Proof.
  intros HP; exact (policy_confluence Nat.eq_dec Tally adds adds prog HP rank ins γ1 γ2 rs1 rs2 tally_conf_policy).
Qed.
