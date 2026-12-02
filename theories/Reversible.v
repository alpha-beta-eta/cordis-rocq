(** * Recovery as causal consistency (research/reversibility.md topic 1)

    Lanese, Phillips and Ulidowski axiomatise reversible systems by a few
    properties of a labelled transition system with independence: the Loop
    Lemma (a forward step followed by its reverse returns to where it
    started), the Square Property (two independent steps can be done in
    either order and close a square), and from them causal consistency:
    causally equivalent traces from one state end in the same state.

    This file states the one direction recovery needs, up to ≃, and reads
    the service layer through it.

    - [Abstract]: a deterministic partial LTS on configurations, a partial
      equivalence [eqc], a predicate [Good] preserved by steps, and two
      axioms: [loop] for pairs declared inverse, [square] for adjacent
      steps declared independent at the state where they start. A rewrite
      ([Rew]) swaps an independent adjacent pair or cancels a step against
      its inverse; [rews_cofinal]: rewriting a trace that runs from a good
      configuration gives a trace that runs too and ends ≃.
    - [Stores]: the instance on one service. A configuration is a store and
      one undo stack per thread; a forward step runs an operation and
      pushes its inverse, a backward step pops the top inverse of a thread
      and applies it. [Witnessed] is the Loop Lemma ([store_loop]); the two
      halves of [RevertIndep] are the Square Property for a foreign forward
      step and a foreign backward step against a thread's backward step
      ([store_square]).
    - [omission_lpu]: a thread's operation, then foreign steps that do not
      touch its stack and are revert-independent of it, then its undo,
      rewrites to the foreign steps alone; so the run ends ≃ to the run
      that never performed the operation. This is [Service.omission] (and
      the shape of [Recovery.recovery_exact]) as an instance of causal
      consistency: what the shadow store computes is the end of the
      causally equivalent trace without [n]'s steps. *)

From Stdlib Require Import List PeanoNat Lia RelationClasses Morphisms.
From Cordis Require Import Prelude Service.
Import ListNotations.

(** ** The abstract framework *)
Section Abstract.
  Context {Cfg L : Type}.
  Variable tr : L -> Cfg -> option Cfg.
  Variable eqc : Cfg -> Cfg -> Prop.
  Hypothesis eqc_trans : forall c1 c2 c3, eqc c1 c2 -> eqc c2 c3 -> eqc c1 c3.
  Variable Good : Cfg -> Prop.
  Hypothesis good_tr : forall x c d, Good c -> tr x c = Some d -> Good d.
  Hypothesis eqc_refl : forall c, Good c -> eqc c c.
  (** Steps respect [eqc]. *)
  Hypothesis tr_resp : forall x c c' d, eqc c c' -> tr x c = Some d ->
    exists d', tr x c' = Some d' /\ eqc d d'.

  (** Independence and inverses, as relations on adjacent steps at a state. *)
  Variable ind : Cfg -> L -> L -> Prop.
  Variable inv : L -> L -> Prop.
  Hypothesis loop : forall x y c c1, Good c -> inv x y -> tr x c = Some c1 ->
    exists c2, tr y c1 = Some c2 /\ eqc c2 c.
  Hypothesis square : forall x y c c1 c2, Good c -> ind c x y ->
    tr x c = Some c1 -> tr y c1 = Some c2 ->
    exists c3 c4, tr y c = Some c3 /\ tr x c3 = Some c4 /\ eqc c2 c4.

  Fixpoint exec (c : Cfg) (τ : list L) : option Cfg :=
    match τ with
    | [] => Some c
    | x :: τ' => match tr x c with Some c' => exec c' τ' | None => None end
    end.

  Lemma exec_app c p q : exec c (p ++ q) = match exec c p with Some c' => exec c' q | None => None end.
  Proof. revert c; induction p as [|x p IH]; intros c; cbn; [reflexivity|]; destruct (tr x c); auto. Qed.

  Lemma exec_good c τ d : Good c -> exec c τ = Some d -> Good d.
  Proof.
    revert c; induction τ as [|x τ IH]; intros c G H; cbn in H; [congruence|].
    destruct (tr x c) as [c'|] eqn:E; [exact (IH c' (good_tr x c c' G E) H) | discriminate].
  Qed.

  Lemma exec_resp τ : forall c c' d, eqc c c' -> exec c τ = Some d ->
    exists d', exec c' τ = Some d' /\ eqc d d'.
  Proof.
    induction τ as [|x τ IH]; intros c c' d Hc H; cbn in H |- *; [injection H as <-; eauto|].
    destruct (tr x c) as [c1|] eqn:E; [|discriminate].
    destruct (tr_resp x c c' c1 Hc E) as (c1' & E' & H1); rewrite E'.
    exact (IH c1 c1' d H1 H).
  Qed.

  (** One rewrite, relative to the start of the trace. *)
  Inductive Rew (c : Cfg) : list L -> list L -> Prop :=
  | rew_swap p q x y c0 : exec c p = Some c0 -> ind c0 x y ->
      Rew c (p ++ x :: y :: q) (p ++ y :: x :: q)
  | rew_cancel p q x y : inv x y -> Rew c (p ++ x :: y :: q) (p ++ q).

  Inductive Rews (c : Cfg) : list L -> list L -> Prop :=
  | rews_refl τ : Rews c τ τ
  | rews_step τ1 τ2 τ3 : Rew c τ1 τ2 -> Rews c τ2 τ3 -> Rews c τ1 τ3.

  Lemma rew_cofinal c τ τ' d : Good c -> Rew c τ τ' -> exec c τ = Some d ->
    exists d', exec c τ' = Some d' /\ eqc d d'.
  Proof.
    intros G R H; destruct R as [p q x y c0 Hp Hi|p q x y Hi].
    - rewrite exec_app, Hp in H |- *; cbn in H |- *.
      pose proof (exec_good c p c0 G Hp) as G0.
      destruct (tr x c0) as [c1|] eqn:E1; [|discriminate].
      destruct (tr y c1) as [c2|] eqn:E2; [|discriminate].
      destruct (square x y c0 c1 c2 G0 Hi E1 E2) as (c3 & c4 & E3 & E4 & Hc).
      rewrite E3, E4.
      destruct (exec_resp q c2 c4 d Hc H) as (d' & H' & Hd); eauto.
    - rewrite exec_app in H |- *.
      destruct (exec c p) as [c0|] eqn:Hp; [|discriminate]; cbn in H.
      pose proof (exec_good c p c0 G Hp) as G0.
      destruct (tr x c0) as [c1|] eqn:E1; [|discriminate].
      destruct (loop x y c0 c1 G0 Hi E1) as (c2 & E2 & Hc); rewrite E2 in H.
      destruct (exec_resp q c2 c0 d Hc H) as (d' & H' & Hd); eauto.
  Qed.

  (** Causal consistency, the direction recovery uses: a trace rewritten by
      swaps of independent steps and cancellations of inverse pairs still
      runs, and ends ≃. *)
  Theorem rews_cofinal c τ τ' d : Good c -> Rews c τ τ' -> exec c τ = Some d ->
    exists d', exec c τ' = Some d' /\ eqc d d'.
  Proof.
    intros G R; revert d; induction R as [τ|τ1 τ2 τ3 R1 _ IH]; intros d H.
    - exists d; split; [exact H | exact (eqc_refl d (exec_good c τ d G H))].
    - destruct (rew_cofinal c τ1 τ2 d G R1 H) as (d2 & H2 & E2).
      destruct (IH d2 H2) as (d3 & H3 & E3).
      exists d3; split; [exact H3 | exact (eqc_trans d d2 d3 E2 E3)].
  Qed.
End Abstract.

(** ** The instance on one service *)
Section Stores.
  Context {Σ : Service}.
  Local Notation S := (St Σ).

  Definition Item : Type := (Op Σ * Tok * (S -> S))%type.
  Definition Stk : Type := nat -> list Item.
  Definition Cfg : Type := (S * Stk)%type.

  Definition supd (st : Stk) (i : nat) (l : list Item) : Stk :=
    fun j => if Nat.eqb j i then l else st j.

  (** A thread runs an operation, or undoes its most recent one. *)
  Inductive Lab : Type := Fw (i : nat) (a : Op Σ) (t : Tok) | Bw (i : nat).

  Definition thread (x : Lab) : nat := match x with Fw i _ _ | Bw i => i end.

  Definition str (x : Lab) (c : Cfg) : option Cfg :=
    let '(s, st) := c in
    match x with
    | Fw i a t =>
        match run a t s with
        | Some (s', g, _) => Some (s', supd st i ((a, t, g) :: st i))
        | None => None
        end
    | Bw i =>
        match st i with
        | (_, _, g) :: r => Some (g s, supd st i r)
        | [] => None
        end
    end.

  Hypothesis Hwb : forall a t, WellBehaved (Σ := Σ) a t.

  (** Stack items are inverses their operations yield; they respect ≃. *)
  Definition GoodItem (it : Item) : Prop :=
    let '(a, t, g) := it in yields (Σ := Σ) a t g /\ respects (Σ := Σ) g.
  Definition SGood (c : Cfg) : Prop := forall i, Forall GoodItem (snd c i).

  Definition ItemRel (i1 i2 : Item) : Prop :=
    let '(a1, t1, g1) := i1 in let '(a2, t2, g2) := i2 in
    a1 = a2 /\ t1 = t2 /\ fun_eq (Σ := Σ) g1 g2 /\ GoodItem i1 /\ GoodItem i2.

  Definition seqc (c1 c2 : Cfg) : Prop :=
    fst c1 ≃ fst c2 /\ forall i, Forall2 ItemRel (snd c1 i) (snd c2 i).

  Lemma itemrel_refl it : GoodItem it -> ItemRel it it.
  Proof. destruct it as [[a t] g]; cbn; intros G; repeat split; try tauto; intros x; reflexivity. Qed.

  Lemma itemrel_trans i1 i2 i3 : ItemRel i1 i2 -> ItemRel i2 i3 -> ItemRel i1 i3.
  Proof.
    destruct i1 as [[a1 t1] g1], i2 as [[a2 t2] g2], i3 as [[a3 t3] g3]; cbn.
    intros (-> & -> & E1 & G1 & _) (-> & -> & E2 & _ & G3).
    refine (conj eq_refl (conj eq_refl (conj _ (conj G1 G3)))).
    intros x; transitivity (g2 x); [apply E1 | apply E2].
  Qed.

  Lemma forall2_trans l1 l2 l3 :
    Forall2 ItemRel l1 l2 -> Forall2 ItemRel l2 l3 -> Forall2 ItemRel l1 l3.
  Proof.
    intros H; revert l3; induction H as [|x y l1 l2 Hxy _ IH]; intros l3 H3; inversion H3; subst;
      constructor; [exact (itemrel_trans _ _ _ Hxy H1) | exact (IH _ H4)].
  Qed.

  Lemma forall2_refl l : Forall GoodItem l -> Forall2 ItemRel l l.
  Proof. induction 1; constructor; [apply itemrel_refl|]; assumption. Qed.

  Lemma forall2_good_l l1 l2 : Forall2 ItemRel l1 l2 -> Forall GoodItem l1.
  Proof.
    induction 1 as [|x y l1 l2 Hxy _ IH]; [constructor|]; constructor; [|exact IH].
    destruct x as [[a t] g], y as [[b u] h]; cbn in Hxy |- *; tauto.
  Qed.

  Lemma forall2_good_r l1 l2 : Forall2 ItemRel l1 l2 -> Forall GoodItem l2.
  Proof.
    induction 1 as [|x y l1 l2 Hxy _ IH]; [constructor|]; constructor; [|exact IH].
    destruct x as [[a t] g], y as [[b u] h]; cbn in Hxy |- *; tauto.
  Qed.

  Lemma seqc_trans c1 c2 c3 : seqc c1 c2 -> seqc c2 c3 -> seqc c1 c3.
  Proof.
    intros [E1 F1] [E2 F2]; split; [transitivity (fst c2); assumption|].
    intros i; exact (forall2_trans _ _ _ (F1 i) (F2 i)).
  Qed.

  Lemma seqc_good c d : seqc c d -> SGood c /\ SGood d.
  Proof. intros [_ F]; split; intros i; [exact (forall2_good_l _ _ (F i)) | exact (forall2_good_r _ _ (F i))]. Qed.

  Lemma seqc_refl c : SGood c -> seqc c c.
  Proof. intros G; split; [reflexivity|]; intros i; exact (forall2_refl _ (G i)). Qed.

  Lemma sgood_tr x c d : SGood c -> str x c = Some d -> SGood d.
  Proof.
    destruct c as [s st]; intros G H i; destruct x as [j a t|j]; cbn in H.
    - destruct (run a t s) as [[[s' g] o]|] eqn:E; [|discriminate]; injection H as <-; cbn.
      unfold supd; destruct (Nat.eqb i j) eqn:Eij; [|exact (G i)].
      apply Nat.eqb_eq in Eij; subst; constructor; [|exact (G j)].
      split; [exists s, s', o; exact E | exact (wb_inv a t (Hwb a t) s s' g o E)].
    - destruct (st j) as [|[[a t] g] r] eqn:E; [discriminate|]; injection H as <-; cbn.
      unfold supd; destruct (Nat.eqb i j) eqn:Eij; [|exact (G i)].
      apply Nat.eqb_eq in Eij; subst; pose proof (G j) as Gj; cbn in Gj; rewrite E in Gj; inversion Gj; assumption.
  Qed.

  Lemma supd_rel st1 st2 j l1 l2 :
    (forall i, Forall2 ItemRel (st1 i) (st2 i)) -> Forall2 ItemRel l1 l2 ->
    forall i, Forall2 ItemRel (supd st1 j l1 i) (supd st2 j l2 i).
  Proof. intros H Hl i; unfold supd; destruct (Nat.eqb i j); auto. Qed.

  Lemma str_resp x c c' d : seqc c c' -> str x c = Some d ->
    exists d', str x c' = Some d' /\ seqc d d'.
  Proof.
    destruct c as [s st], c' as [s' st']; intros [Es Fs] H; cbn in Es, Fs.
    destruct x as [j a t|j]; cbn in H |- *.
    - pose proof (wb_respects a t (Hwb a t) s s' Es) as R.
      destruct (run a t s) as [[[s1 g] o]|] eqn:E; [|discriminate]; injection H as <-.
      destruct (run a t s') as [[[s1' g'] o']|] eqn:E'; cbn in R; [|contradiction].
      destruct R as (R1 & R2 & _).
      eexists; split; [reflexivity|]; split; [exact R1|]; cbn.
      apply supd_rel; [exact Fs|]; constructor; [|exact (Fs j)].
      repeat split; auto.
      + exists s, s1, o; exact E.
      + exact (wb_inv a t (Hwb a t) s s1 g o E).
      + exists s', s1', o'; exact E'.
      + exact (wb_inv a t (Hwb a t) s' s1' g' o' E').
    - pose proof (Fs j) as Fj.
      destruct (st j) as [|[[a t] g] r] eqn:E; [discriminate|]; injection H as <-.
      inversion Fj as [|x y l l' Hxy Hr E1 E2]; subst.
      destruct y as [[a' t'] g']; cbn in Hxy; destruct Hxy as (<- & <- & Eg & (_ & Rg) & _).
      eexists; split; [reflexivity|]; split; cbn.
      + transitivity (g s'); [exact (Rg s s' Es) | apply Eg].
      + apply supd_rel; [exact Fs | exact Hr].
  Qed.

  (** Inverse pairs: a forward step of thread [i] and the next backward
      step of [i]. *)
  Definition sinv (x y : Lab) : Prop := exists i a t, x = Fw i a t /\ y = Bw i.

  (** The Loop Lemma is [Witnessed]. *)
  Lemma store_loop x y c c1 : SGood c -> sinv x y -> str x c = Some c1 ->
    exists c2, str y c1 = Some c2 /\ seqc c2 c.
  Proof.
    intros G (i & a & t & -> & ->); destruct c as [s st]; cbn.
    destruct (run a t s) as [[[s' g] o]|] eqn:E; [|discriminate]; intros [= <-].
    cbn; unfold supd at 1; rewrite Nat.eqb_refl.
    eexists; split; [reflexivity|]; split; cbn.
    - exact (wb_witness a t (Hwb a t) s s' g o E).
    - intros j; unfold supd; destruct (Nat.eqb_spec j i) as [->|_]; exact (forall2_refl _ (G _)).
  Qed.

  (** Independence: a foreign step then the backward step of thread [i],
      whose top inverse comes from [a] at [ta], with [a] revert-independent
      of the foreign step's operation. *)
  Definition top (c : Cfg) (i : nat) : option Item := hd_error (snd c i).

  Definition sind (c : Cfg) (x y : Lab) : Prop :=
    exists i a ta g, y = Bw i /\ thread x <> i /\ top c i = Some (a, ta, g) /\
      match x with
      | Fw j b tb => RevertIndep (Σ := Σ) a ta b tb
      | Bw j => exists b tb h, top c j = Some (b, tb, h) /\ RevertIndep (Σ := Σ) a ta b tb
      end.

  Lemma supd_other st i j l : j <> i -> supd st i l j = st j.
  Proof. intros H; unfold supd; destruct (Nat.eqb_spec j i); [contradiction | reflexivity]. Qed.

  Lemma supd_same st i l : supd st i l i = l.
  Proof. unfold supd; rewrite Nat.eqb_refl; reflexivity. Qed.

  Lemma supd_comm st i j l m : i <> j -> forall k, supd (supd st i l) j m k = supd (supd st j m) i l k.
  Proof. intros H k; unfold supd; destruct (Nat.eqb_spec k j), (Nat.eqb_spec k i); subst; congruence. Qed.

  (** The Square Property is [RevertIndep]: its first half for a foreign
      forward step, its second half for a foreign backward step. *)
  Lemma store_square x y c c1 c2 : SGood c -> sind c x y ->
    str x c = Some c1 -> str y c1 = Some c2 ->
    exists c3 c4, str y c = Some c3 /\ str x c3 = Some c4 /\ seqc c2 c4.
  Proof.
    intros G (i & a & ta & g & -> & Hti & Htop & Hx); destruct c as [s st].
    unfold top in Htop; cbn in Htop.
    destruct (st i) as [|[[a0 t0] g0] r] eqn:Ei; cbn in Htop; [discriminate|]; injection Htop as -> -> ->.
    assert (Gi : yields (Σ := Σ) a ta g /\ respects (Σ := Σ) g)
      by (pose proof (G i) as Gi; cbn in Gi; rewrite Ei in Gi; inversion Gi; assumption).
    destruct Gi as [Yg Rg].
    destruct x as [j b tb|j]; cbn in Hti, Hx |- *.
    - destruct (Hx g Yg) as [Sh _].
      destruct (run b tb s) as [[[x1 h] ob]|] eqn:Eb; [|discriminate]; intros [= <-].
      cbn; rewrite (supd_other st j i _ (fun E => Hti (eq_sym E))), Ei; intros [= <-].
      specialize (Sh s); rewrite Eb in Sh.
      destruct (run b tb (g s)) as [[[x2 h'] ob']|] eqn:Eb'; cbn in Sh; [|contradiction].
      destruct Sh as (Hx2 & Hh & _).
      assert (Gr : Forall GoodItem r) by (pose proof (G i) as Gi; cbn in Gi; rewrite Ei in Gi; inversion Gi; assumption).
      exists (g s, supd st i r), (x2, supd (supd st i r) j ((b, tb, h') :: supd st i r j)).
      split; [reflexivity|]; split; [cbn; rewrite Eb'; reflexivity|].
      split; cbn; [symmetry; exact Hx2|].
      rewrite (supd_other st i j r Hti).
      intros k; unfold supd.
      destruct (Nat.eqb_spec k i) as [Eki|Hki], (Nat.eqb_spec k j) as [Ekj|Hkj]; [exfalso; congruence | | |].
      + subst k; exact (forall2_refl _ Gr).
      + subst k; constructor; [|exact (forall2_refl _ (G j))].
        cbn; split; [reflexivity|]; split; [reflexivity|]; split; [intros z; symmetry; apply Hh|]; split.
        * split; [exists s, x1, ob; exact Eb | exact (wb_inv b tb (Hwb b tb) s x1 h ob Eb)].
        * split; [exists (g s), x2, ob'; exact Eb' | exact (wb_inv b tb (Hwb b tb) (g s) x2 h' ob' Eb')].
      + exact (forall2_refl _ (G k)).
    - destruct Hx as (b & tb & h & Htopj & HRI).
      unfold top in Htopj; cbn in Htopj.
      destruct (st j) as [|[[b0 u0] h0] rj] eqn:Ej; cbn in Htopj; [discriminate|]; injection Htopj as -> -> ->.
      assert (Gj : yields (Σ := Σ) b tb h /\ respects (Σ := Σ) h)
        by (pose proof (G j) as Gj; cbn in Gj; rewrite Ej in Gj; inversion Gj; assumption).
      destruct Gj as [Yh Rh].
      intros [= <-]; cbn; rewrite (supd_other st j i _ (fun E => Hti (eq_sym E))), Ei; intros [= <-].
      assert (Gr : Forall GoodItem r) by (pose proof (G i) as Gi; cbn in Gi; rewrite Ei in Gi; inversion Gi; assumption).
      assert (Grj : Forall GoodItem rj) by (pose proof (G j) as Gj; cbn in Gj; rewrite Ej in Gj; inversion Gj; assumption).
      exists (g s, supd st i r), (h (g s), supd (supd st i r) j rj).
      split; [reflexivity|]; split; [cbn; rewrite (supd_other st i j r Hti), Ej; reflexivity|].
      split; cbn; [exact (proj2 (HRI g Yg) h s Yh)|].
      intros k; unfold supd.
      destruct (Nat.eqb_spec k i) as [Eki|Hki], (Nat.eqb_spec k j) as [Ekj|Hkj]; [exfalso; congruence | | |].
      + exact (forall2_refl _ Gr).
      + exact (forall2_refl _ Grj).
      + exact (forall2_refl _ (G k)).
  Qed.

  Local Notation sexec := (exec str).

  Theorem store_cofinal c τ τ' d : SGood c -> Rews str sind sinv c τ τ' -> sexec c τ = Some d ->
    exists d', sexec c τ' = Some d' /\ seqc d d'.
  Proof.
    exact (rews_cofinal str seqc seqc_trans SGood sgood_tr seqc_refl str_resp sind sinv store_loop store_square c τ τ' d).
  Qed.

  (** ** Omission as an instance *)

  (** After [n] ran [a] at [ta] (reaching [c1]), the foreign steps [σ] keep
      away from thread [n], and every operation they perform or undo is
      revert-independent of [a] at [ta]. *)
  Definition Foreign (n : nat) (a : Op Σ) (ta : Tok) (c1 : Cfg) (σ : list Lab) : Prop :=
    forall p x q c0, σ = p ++ x :: q -> sexec c1 p = Some c0 ->
      thread x <> n /\
      match x with
      | Fw j b tb => RevertIndep (Σ := Σ) a ta b tb
      | Bw j => forall b tb h, top c0 j = Some (b, tb, h) -> RevertIndep (Σ := Σ) a ta b tb
      end.

  Lemma foreign_prefix n a ta c1 σ x : Foreign n a ta c1 (σ ++ [x]) -> Foreign n a ta c1 σ.
  Proof.
    intros F p y q c0 E H; apply (F p y (q ++ [x]) c0); [rewrite E, <- app_assoc; reflexivity | exact H].
  Qed.

  Lemma foreign_threads n a ta c1 σ : Foreign n a ta c1 σ ->
    forall c, sexec c1 σ = Some c -> forall x, In x σ -> thread x <> n.
  Proof.
    intros F c H x Hin; apply in_split in Hin as (p & q & ->).
    rewrite exec_app in H; destruct (sexec c1 p) as [c0|] eqn:Ep; [|discriminate].
    exact (proj1 (F p x q c0 eq_refl Ep)).
  Qed.

  Lemma sexec_stack_other c σ d n :
    (forall x, In x σ -> thread x <> n) -> sexec c σ = Some d -> snd d n = snd c n.
  Proof.
    revert c; induction σ as [|x σ IH]; intros c Hσ H; cbn in H; [congruence|].
    destruct (str x c) as [c1|] eqn:E; [|discriminate].
    rewrite (IH c1 (fun y Hy => Hσ y (or_intror Hy)) H).
    destruct c as [s st]; pose proof (Hσ x (or_introl eq_refl)) as Hx.
    destruct x as [j b tb|j]; cbn in E, Hx.
    - destruct (run b tb s) as [[[s' h] o]|]; [|discriminate]; injection E as <-; cbn.
      exact (supd_other st j n _ (fun E => Hx (eq_sym E))).
    - destruct (st j) as [|[[b tb] h] r]; [discriminate|]; injection E as <-; cbn.
      exact (supd_other st j n _ (fun E => Hx (eq_sym E))).
  Qed.

  Lemma rews_trans c τ1 τ2 τ3 : Rews str sind sinv c τ1 τ2 -> Rews str sind sinv c τ2 τ3 ->
    Rews str sind sinv c τ1 τ3.
  Proof. induction 1; intros; [assumption | econstructor; eauto]. Qed.

  Lemma rews_app_r c τ τ' q : Rews str sind sinv c τ τ' -> Rews str sind sinv c (τ ++ q) (τ' ++ q).
  Proof.
    induction 1 as [τ|τ1 τ2 τ3 R _ IH]; [constructor|].
    econstructor; [|exact IH].
    destruct R as [p q0 x y c0 Hp Hi|p q0 x y Hi]; rewrite <- !app_assoc; cbn.
    - exact (rew_swap str sind sinv c p (q0 ++ q) x y c0 Hp Hi).
    - exact (rew_cancel str sind sinv c p (q0 ++ q) x y Hi).
  Qed.

  Lemma store_rew_cofinal c τ τ' d : SGood c -> Rew str sind sinv c τ τ' -> sexec c τ = Some d ->
    exists d', sexec c τ' = Some d' /\ seqc d d'.
  Proof.
    exact (rew_cofinal str seqc SGood sgood_tr str_resp sind sinv store_loop store_square c τ τ' d).
  Qed.

  Lemma exec_prefix c p q d : sexec c (p ++ q) = Some d -> exists c0, sexec c p = Some c0.
  Proof. rewrite exec_app; destruct (sexec c p) as [c0|]; [eauto | discriminate]. Qed.

  Lemma sinv_fb n a ta : sinv (Fw n a ta) (Bw n).
  Proof. exists n, a, ta; split; reflexivity. Qed.

  (** [Bw n] moves left through the foreign steps and cancels [Fw n a ta]. *)
  Lemma bubble s st n a ta s1 g o : SGood (s, st) -> run a ta s = Some (s1, g, o) ->
    forall σ, Foreign n a ta (s1, supd st n ((a, ta, g) :: st n)) σ ->
      (exists d, sexec (s, st) (Fw n a ta :: σ ++ [Bw n]) = Some d) ->
      Rews str sind sinv (s, st) (Fw n a ta :: σ ++ [Bw n]) σ.
  Proof.
    intros G Ea σ; set (c1 := (s1, supd st n ((a, ta, g) :: st n))).
    assert (E1 : str (Fw n a ta) (s, st) = Some c1) by (cbn; rewrite Ea; reflexivity).
    induction σ as [|x σ IH] using rev_ind; intros F (d & H).
    - econstructor; [|constructor].
      exact (rew_cancel str sind sinv (s, st) [] [] _ _ (sinv_fb n a ta)).
    - assert (L1 : Fw n a ta :: (σ ++ [x]) ++ [Bw n] = (Fw n a ta :: σ) ++ x :: Bw n :: [])
        by (cbn; rewrite <- app_assoc; reflexivity).
      assert (L2 : (Fw n a ta :: σ) ++ Bw n :: x :: [] = (Fw n a ta :: σ ++ [Bw n]) ++ [x])
        by (cbn; rewrite <- app_assoc; reflexivity).
      rewrite L1 in H |- *.
      destruct (exec_prefix _ _ _ _ H) as (c0 & Ep).
      assert (Ep1 : sexec c1 σ = Some c0) by (cbn in Ep; rewrite Ea in Ep; exact Ep).
      destruct (F σ x [] c0 eq_refl Ep1) as [Hxn Hx].
      (* the top of n's stack at c0 is still (a, ta, g) *)
      assert (Htop : top c0 n = Some (a, ta, g)).
      { unfold top; rewrite (sexec_stack_other c1 σ c0 n
                               (foreign_threads n a ta c1 σ (foreign_prefix n a ta c1 σ x F) c0 Ep1) Ep1).
        cbn; rewrite supd_same; reflexivity. }
      assert (Hrest : exists d0, sexec c0 [x; Bw n] = Some d0).
      { rewrite exec_app, Ep in H; exists d; exact H. }
      assert (Hind : sind c0 x (Bw n)).
      { exists n, a, ta, g; split; [reflexivity|]; split; [exact Hxn|]; split; [exact Htop|].
        destruct x as [j b tb|j]; [exact Hx|].
        destruct Hrest as (d0 & Hr); destruct c0 as [s0 st0]; cbn in Hr.
        destruct (st0 j) as [|[[b tb] h] r] eqn:Ej; [discriminate|].
        exists b, tb, h; split; [unfold top; cbn; rewrite Ej; reflexivity|].
        apply (Hx b tb h); unfold top; cbn; rewrite Ej; reflexivity. }
      pose proof (rew_swap str sind sinv (s, st) (Fw n a ta :: σ) [] x (Bw n) c0 Ep Hind) as Hsw.
      rewrite L2 in Hsw.
      destruct (store_rew_cofinal (s, st) _ _ d G Hsw H) as (d' & H' & _).
      destruct (exec_prefix _ _ _ _ H') as (d1 & H1).
      econstructor; [exact Hsw|].
      apply rews_app_r, IH; [exact (foreign_prefix n a ta c1 σ x F) | eauto].
  Qed.

  (** [Service.omission] as causal consistency: the run with [a] and its undo
      ends ≃ to the run of the foreign steps alone. *)
  Theorem omission_lpu s st n a ta s1 g o σ d :
    SGood (s, st) -> run a ta s = Some (s1, g, o) ->
    Foreign n a ta (s1, supd st n ((a, ta, g) :: st n)) σ ->
    sexec (s, st) (Fw n a ta :: σ ++ [Bw n]) = Some d ->
    exists d', sexec (s, st) σ = Some d' /\ seqc d d'.
  Proof.
    intros G Ea F H.
    exact (store_cofinal (s, st) _ _ d G (bubble s st n a ta s1 g o G Ea σ F (ex_intro _ d H)) H).
  Qed.
End Stores.
