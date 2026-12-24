(** * Composing services, asking only of the operations used

    [Compose.sum_hyps] builds [ConfHyps] for [Sum Σ1 Σ2] from [ConfHyps]
    of each part, which asks well-behavedness, uniform inverses and
    token irrelevance of every operation of both services. The confluence
    theorems take [ConfHypsU Σ prog G], which asks the first three only
    of the operations some component body of [prog] may perform
    ([Recovery.OpUsed]). Over a sum, [prog] is one table of components
    over [Sum Σ1 Σ2]; it is not split into a table per part, so
    [ConfHypsU] of a part has no table to speak of. What a part has to
    supply is the guarded hypotheses for the operations the sum table
    uses on its side.

    - [ConfHypsP Σ P G]: the hypotheses with the first three asked only
      of operations satisfying [P]. [ConfHyps] gives it for any [P]
      ([confhyps_p]); it is [ConfHypsU Σ prog G] at [P := OpUsed Σ prog]
      ([confhypsp_u], [confhypsu_p]).
    - [sum_hyps_p]: a part's guarded hypotheses lift to the sum, the
      guard on [inl a] being the guard of [Σ1] on [a], and on [inr a]
      that of [Σ2].
    - [sum_hyps_u]: [ConfHypsU] of the sum from [ConfHypsP] of each part
      at the operations the sum table uses on that side ([UsedL], [UsedR]).
      [Compose.sum_hyps] followed by [confhyps_u] is the case where each
      part satisfies [ConfHyps] ([sum_hyps_u_of]). *)

From Stdlib Require Import RelationClasses List.
From Cordis Require Import Prelude Service ServiceSeq Calculus Recovery Compose.
Import ListNotations.

(** ** The hypotheses, guarded by a predicate on operations *)
Record ConfHypsP (Σ : Service) (P : Op Σ -> Prop) (G : Op Σ -> Op Σ -> Prop) : Prop := {
  cp_wb : forall a t, P a -> WellBehaved (Σ := Σ) a t;
  cp_ui : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : St Σ) (g1 g2 : St Σ -> St Σ) (o1 o2 : Out Σ),
    P a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) ->
    fun_eq (Σ := Σ) g1 g2;
  cp_ti : forall (a : Op Σ) (t t' : nat) (s : St Σ),
    P a ->
    match run a t s, run a t' s with
    | None, None => True
    | Some (s1, _, o1), Some (s2, _, o2) => s1 ≃ s2 /\ o1 = o2
    | _, _ => False
    end;
  cp_ri : RevAfter Σ G;
  cp_com : ComG Σ G
}.

Lemma confhyps_p (Σ : Service) (P : Op Σ -> Prop) G : ConfHyps Σ G -> ConfHypsP Σ P G.
Proof.
  intros H; split.
  - intros a t _; exact (ch_wb _ _ H a t).
  - intros a t s1 s2 s1' s2' g1 g2 o1 o2 _; exact (ch_ui _ _ H a t s1 s2 s1' s2' g1 g2 o1 o2).
  - intros a t t' s _; exact (ch_ti _ _ H a t t' s).
  - exact (ch_ri _ _ H).
  - exact (ch_com _ _ H).
Qed.

Lemma confhypsp_u {K : Type} (Σ : Service) {C : Type} (prog : C -> @Component K Σ C) G :
  ConfHypsP Σ (OpUsed Σ prog) G -> ConfHypsU Σ prog G.
Proof.
  intros [W U T R Co]; split; [exact W | exact U | exact T | exact R | exact Co].
Qed.

Lemma confhypsu_p {K : Type} (Σ : Service) {C : Type} (prog : C -> @Component K Σ C) G :
  ConfHypsU Σ prog G -> ConfHypsP Σ (OpUsed Σ prog) G.
Proof.
  intros [W U T R Co]; split; [exact W | exact U | exact T | exact R | exact Co].
Qed.

Section SumP.
  Context (Σ1 Σ2 : Service).
  Local Notation Sum := (Sum Σ1 Σ2).

  (** *** One operation at a time *)
  Lemma sum_wb_l (a : Op Σ1) t : WellBehaved (Σ := Σ1) a t -> WellBehaved (Σ := Sum) (inl a) t.
  Proof.
    intros W1; split.
    - intros x x' g o Hr; apply srun_inl in Hr as (s & s' & g1 & o1 & -> & Hr & -> & -> & ->); cbn.
      exact (wb_witness a t W1 s s' g1 o1 Hr).
    - intros [s1|s1] [s2|s2] E; cbn in E; try contradiction; cbn; [|exact I].
      pose proof (wb_respects a t W1 s1 s2 E) as R.
      destruct (run a t s1) as [[[x1 g1] o1]|], (run a t s2) as [[[x2 g2] o2]|];
        cbn in R |- *; try contradiction; try exact I.
      destruct R as (Ex & Eg & Eo); split; [exact Ex | split; [apply lift1_fun_eq; exact Eg | congruence]].
    - intros x x' g o Hr; apply srun_inl in Hr as (s & s' & g1 & o1 & -> & Hr & -> & -> & ->).
      apply lift1_respects; exact (wb_inv a t W1 s s' g1 o1 Hr).
  Qed.

  Lemma sum_wb_r (a : Op Σ2) t : WellBehaved (Σ := Σ2) a t -> WellBehaved (Σ := Sum) (inr a) t.
  Proof.
    intros W2; split.
    - intros x x' g o Hr; apply srun_inr in Hr as (s & s' & g1 & o1 & -> & Hr & -> & -> & ->); cbn.
      exact (wb_witness a t W2 s s' g1 o1 Hr).
    - intros [s1|s1] [s2|s2] E; cbn in E; try contradiction; cbn; [exact I|].
      pose proof (wb_respects a t W2 s1 s2 E) as R.
      destruct (run a t s1) as [[[x1 g1] o1]|], (run a t s2) as [[[x2 g2] o2]|];
        cbn in R |- *; try contradiction; try exact I.
      destruct R as (Ex & Eg & Eo); split; [exact Ex | split; [apply lift2_fun_eq; exact Eg | congruence]].
    - intros x x' g o Hr; apply srun_inr in Hr as (s & s' & g1 & o1 & -> & Hr & -> & -> & ->).
      apply lift2_respects; exact (wb_inv a t W2 s s' g1 o1 Hr).
  Qed.

  (** The guard of the sum: that of the part the operation belongs to. *)
  Definition sumP (P1 : Op Σ1 -> Prop) (P2 : Op Σ2 -> Prop) (a : Op Sum) : Prop :=
    match a with inl a1 => P1 a1 | inr a2 => P2 a2 end.

  Theorem sum_hyps_p P1 P2 G1 G2 :
    ConfHypsP Σ1 P1 G1 -> ConfHypsP Σ2 P2 G2 -> ConfHypsP Sum (sumP P1 P2) (sumG Σ1 Σ2 G1 G2).
  Proof.
    intros H1 H2; split.
    - intros [a|a] t Ha; cbn in Ha.
      + exact (sum_wb_l a t (cp_wb _ _ _ H1 a t Ha)).
      + exact (sum_wb_r a t (cp_wb _ _ _ H2 a t Ha)).
    - intros [a|a] t x1 x2 x1' x2' g1 g2 o1 o2 Ha R1 R2; cbn in Ha.
      + apply srun_inl in R1 as (s1 & s1' & h1 & p1 & -> & R1 & -> & -> & ->).
        apply srun_inl in R2 as (s2 & s2' & h2 & p2 & -> & R2 & -> & -> & ->).
        apply lift1_fun_eq; exact (cp_ui _ _ _ H1 a t s1 s2 s1' s2' h1 h2 p1 p2 Ha R1 R2).
      + apply srun_inr in R1 as (s1 & s1' & h1 & p1 & -> & R1 & -> & -> & ->).
        apply srun_inr in R2 as (s2 & s2' & h2 & p2 & -> & R2 & -> & -> & ->).
        apply lift2_fun_eq; exact (cp_ui _ _ _ H2 a t s1 s2 s1' s2' h1 h2 p1 p2 Ha R1 R2).
    - intros [a|a] t t' [s|s] Ha; cbn in Ha |- *; try exact I.
      + pose proof (cp_ti _ _ _ H1 a t t' s Ha) as T.
        destruct (run a t s) as [[[y1 g1] o1]|], (run a t' s) as [[[y2 g2] o2]|];
          cbn in *; try contradiction; try exact I.
        destruct T as [E Eo]; split; [exact E | congruence].
      + pose proof (cp_ti _ _ _ H2 a t t' s Ha) as T.
        destruct (run a t s) as [[[y1 g1] o1]|], (run a t' s) as [[[y2 g2] o2]|];
          cbn in *; try contradiction; try exact I.
        destruct T as [E Eo]; split; [exact E | congruence].
    - exact (sum_ri Σ1 Σ2 G1 G2 (cp_ri _ _ _ H1) (cp_ri _ _ _ H2)).
    - exact (sum_com Σ1 Σ2 G1 G2 (cp_com _ _ _ H1) (cp_com _ _ _ H2)).
  Qed.

  (** *** For one table over the sum *)
  Context {K : Type} {C : Type} (prog : C -> @Component K Sum C).

  (** The operations of each part that the table may perform. *)
  Definition UsedL (a : Op Σ1) : Prop := OpUsed Sum prog (inl a).
  Definition UsedR (a : Op Σ2) : Prop := OpUsed Sum prog (inr a).

  Theorem sum_hyps_u G1 G2 :
    ConfHypsP Σ1 UsedL G1 -> ConfHypsP Σ2 UsedR G2 -> ConfHypsU Sum prog (sumG Σ1 Σ2 G1 G2).
  Proof.
    intros H1 H2; pose proof (sum_hyps_p UsedL UsedR G1 G2 H1 H2) as [W U T R Co].
    split; [| | | exact R | exact Co].
    - intros [a|a] t Ha; [exact (W (inl a) t Ha) | exact (W (inr a) t Ha)].
    - intros [a|a] t s1 s2 s1' s2' g1 g2 o1 o2 Ha;
        [exact (U (inl a) t s1 s2 s1' s2' g1 g2 o1 o2 Ha) | exact (U (inr a) t s1 s2 s1' s2' g1 g2 o1 o2 Ha)].
    - intros [a|a] t t' s Ha; [exact (T (inl a) t t' s Ha) | exact (T (inr a) t t' s Ha)].
  Qed.

  (** The old route is the case where both parts satisfy [ConfHyps]. *)
  Corollary sum_hyps_u_of G1 G2 :
    ConfHyps Σ1 G1 -> ConfHyps Σ2 G2 -> ConfHypsU Sum prog (sumG Σ1 Σ2 G1 G2).
  Proof.
    intros H1 H2; exact (sum_hyps_u G1 G2 (confhyps_p _ _ _ H1) (confhyps_p _ _ _ H2)).
  Qed.
End SumP.
