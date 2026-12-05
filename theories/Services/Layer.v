(** * Layers: overwrites as contributions (docs/LAYERS.md, stage L1)

    An overwrite reads the old value, writes a new one, and on undo writes
    the old one back. That is the variable store of [Tiers.v]: revertible
    for distinct variables ([store_revertible]), confluent for no relation
    ([store_not_confluent]), because its inverse depends on the state.

    Here nobody writes the target. A plugin adds a layer, a contribution
    under the target's name, and the target's value is derived from the
    live layers by its owner. Undo removes the layer; nothing is written
    back. Two shapes of layer cover the audited overwrites:

    - a value layer ([lval]) sets the target to a value. [eff_val] takes
      the layers of greatest priority; their values, without duplicates,
      give the value if they are one, and the base otherwise (no layer, or
      a conflict, whose parties [lparties] lists in canonical order);
    - a wrap layer ([lwrap]) wraps a function. [eff_wrap] folds the chain
      ([ContribOrder.chain]) over the base, outermost first.

    Results:

    - [eff_perm]: both effective values, and the conflict parties, depend
      on the multiset of live layers alone;
    - [eff_val_absent], [eff_val_single], [eff_val_agree],
      [eff_val_conflict]: what a value layer yields; two layers asking for
      the same value do not conflict;
    - [layer_confluence], [layer_static], [layer_recovery]: the summary
      theorems read through [eff_val], [eff_wrap] and [lparties], as
      corollaries of the contribution-key results;
    - [layer_vs_store]: the motivating case. Two writers set one target,
      and the first one is undone first. The store ends at the value
      before both, not the second writer's; the layers end at the second
      writer's, as if the first had never run;
    - [cchain], [cchain_perm], [cchain_plain], [cchain_respects]: layers may
      ask to sit outside other plugins' layers (relative constraints);
      [cchain_free]: the layers that declare nothing keep the order of
      [chain] among themselves, even when a cycle is broken;
    - [eff_val_base], [eff_val_base_shows]: the base shows only when no single
      value is asked for, so external writes taken as the base never beat
      the layers;
    - [eff_local], [eff_other]: a target sees its own layers alone, so an
      object put on several targets does to each exactly its own layer;
    - [wparties], [wparties_perm], [ties_nil]: the layers whose order
      the tags decide, reported as a diagnostic (and [cparties] on a
      combine target, see L5).

    The owner that writes the derived value to the real object is the
    service's implementation, not part of the calculus; its invariant (the
    real object equals [eff] of the live layers) is checked by lockstep
    testing (stage L3). *)

From Stdlib Require Import RelationClasses List PeanoNat Bool Permutation Sorting.
From Cordis Require Import Prelude Service ServiceSeq Calculus Recovery Compose
  Confluence SpawnConf Dynamic Summary Listeners Contrib ContribConf ContribOrder Tiers.
Import ListNotations.

Section Layer.
  Context (Tag Name V : Type).
  Context (tag_eq_dec : forall x y : Tag, {x = y} + {x <> y}).
  Context (name_eq_dec : forall x y : Name, {x = y} + {x <> y}).
  Context (v_eq_dec : forall x y : V, {x = y} + {x <> y}).
  Context (public : Name -> bool) (prio : V -> nat).
  Context (ele : Entry Tag Name V -> Entry Tag Name V -> bool).
  Hypothesis ele_total : forall a b, ele a b = true \/ ele b a = true.
  Hypothesis ele_trans : forall a b c, ele a b = true -> ele b c = true -> ele a c = true.
  Hypothesis ele_antisym : forall a b, ele a b = true -> ele b a = true -> a = b.

  (** What a layer carries: the value it sets, or the wrapper it adds. *)
  Context (Val : Type) (val_eq_dec : forall x y : Val, {x = y} + {x <> y}).
  Context (lval : V -> Val).
  Context (D : Type) (lwrap : V -> D -> D).

  Local Notation CS := (Contrib Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).
  Local Notation Entry := (Entry Tag Name V).
  Local Notation edec := (entry_eq_dec Tag Name V tag_eq_dec name_eq_dec v_eq_dec).
  Local Notation rf := (remove_first Entry edec).
  Local Notation ename := (ename Tag Name V).
  Local Notation eval := (eval Tag Name V).
  Local Notation top := (top Tag Name V tag_eq_dec name_eq_dec v_eq_dec prio).
  Local Notation chain := (chain Tag Name V name_eq_dec ele).

  (** ** Effective values *)

  (** The layers on target [x]. A target is read by its owner, which sees
      every layer, so visibility does not enter. *)
  Definition on (x : Name) (s : list Entry) : list Entry :=
    filter (fun e => neqb Name name_eq_dec (ename e) x) s.

  (** The distinct values the layers of greatest priority ask for. *)
  Definition vals (s : list Entry) (x : Name) : list Val :=
    nodup val_eq_dec (map (fun e => lval (eval e)) (top (on x s))).

  Definition pick (base : Val) (l : list Val) : Val :=
    match l with [v] => v | _ => base end.

  Definition eff_val (s : list Entry) (x : Name) (base : Val) : Val :=
    pick base (vals s x).

  (** The layers in conflict, in canonical order; empty when there is none. *)
  Definition lparties (s : list Entry) (x : Name) : list Entry :=
    match vals s x with
    | _ :: _ :: _ => isort ele (top (on x s))
    | _ => []
    end.

  (** The chain wraps the base, outermost first: [l1 (l2 (... base))]. *)
  Definition eff_wrap (s : list Entry) (x : Name) (base : D) : D :=
    fold_right (fun e acc => lwrap (eval e) acc) base (chain s x).

  (** ** Depending on the multiset alone *)
  Lemma nodup_val_perm l l' :
    Permutation l l' -> Permutation (nodup val_eq_dec l) (nodup val_eq_dec l').
  Proof.
    intros P; apply NoDup_Permutation; try apply NoDup_nodup.
    intros v; rewrite !nodup_In; split; intros H;
      [exact (Permutation_in _ P H) | exact (Permutation_in _ (Permutation_sym P) H)].
  Qed.

  Lemma top_on_perm s s' x : Permutation s s' -> Permutation (top (on x s)) (top (on x s')).
  Proof. intros P; apply top_perm, filter_perm, P. Qed.

  Lemma vals_perm s s' x : Permutation s s' -> Permutation (vals s x) (vals s' x).
  Proof. intros P; apply nodup_val_perm, Permutation_map, top_on_perm, P. Qed.

  Lemma pick_perm base l l' : Permutation l l' -> pick base l = pick base l'.
  Proof.
    intros P; destruct l as [|v [|v2 r]].
    - rewrite (Permutation_nil P); reflexivity.
    - rewrite (Permutation_length_1_inv P); reflexivity.
    - pose proof (Permutation_length P) as L; cbn in L.
      destruct l' as [|a [|b r']]; cbn in L; try discriminate; reflexivity.
  Qed.

  Theorem eff_perm s s' :
    Permutation s s' ->
    (forall x base, eff_val s x base = eff_val s' x base) /\
    (forall x, lparties s x = lparties s' x) /\
    (forall x base, eff_wrap s x base = eff_wrap s' x base).
  Proof.
    intros P; split; [|split].
    - intros x base; apply pick_perm, vals_perm, P.
    - intros x; unfold lparties.
      pose proof (vals_perm s s' x P) as Pv.
      pose proof (Permutation_length Pv) as L.
      rewrite (isort_perm_eq ele ele_total ele_trans ele_antisym _ _ (top_on_perm s s' x P)).
      destruct (vals s x) as [|v [|v2 r]], (vals s' x) as [|a [|b r']];
        cbn in L; try discriminate; reflexivity.
    - intros x base; unfold eff_wrap.
      rewrite (chain_perm Tag Name V name_eq_dec ele ele_total ele_trans ele_antisym s s' x P);
        reflexivity.
  Qed.

  (** ** What a value layer yields *)
  Lemma top_nil : top [] = [].
  Proof. reflexivity. Qed.

  Theorem eff_val_absent s x base : on x s = [] -> eff_val s x base = base.
  Proof. intros H; unfold eff_val, vals; rewrite H; reflexivity. Qed.

  Lemma nodup_const (v : Val) l :
    (forall y, In y l -> y = v) -> l <> [] -> nodup val_eq_dec l = [v].
  Proof.
    induction l as [|y r IH]; intros Hc Hn; [contradiction|].
    rewrite (Hc y (or_introl eq_refl)); cbn.
    destruct r as [|z r'].
    - reflexivity.
    - assert (Hv : In v (z :: r')) by (left; exact (Hc z (or_intror (or_introl eq_refl)))).
      destruct (in_dec val_eq_dec v (z :: r')) as [_|N]; [|contradiction].
      apply IH; [intros w Hw; exact (Hc w (or_intror Hw)) | discriminate].
  Qed.

  (** Layers of greatest priority that all ask for [v] give [v]: two
      plugins wanting the same setting do not conflict. *)
  Theorem eff_val_agree s x base v :
    top (on x s) <> [] ->
    (forall e, In e (top (on x s)) -> lval (eval e) = v) ->
    eff_val s x base = v.
  Proof.
    intros Hn Hv; unfold eff_val, vals.
    rewrite (nodup_const v).
    - reflexivity.
    - intros y Hy; apply in_map_iff in Hy; destruct Hy as (e & <- & He); exact (Hv e He).
    - destruct (top (on x s)); [contradiction | discriminate].
  Qed.

  (** The base matters only when no value is set: with one value asked
      for, the effective value is that value whatever the base. An owner
      that takes external writes as the new base (docs/LAYERS.md 3.1) thus
      lets the layers keep winning over them. *)
  Theorem eff_val_base s x b1 b2 v :
    vals s x = [v] -> eff_val s x b1 = v /\ eff_val s x b2 = v.
  Proof. intros H; unfold eff_val; rewrite H; split; reflexivity. Qed.

  Theorem eff_val_base_shows s x b :
    (forall v, vals s x <> [v]) -> eff_val s x b = b.
  Proof.
    intros H; unfold eff_val, pick.
    destruct (vals s x) as [|v [|v2 r]]; [reflexivity | exfalso; exact (H v eq_refl) | reflexivity].
  Qed.

  Lemma on_single e x : ename e = x -> on x [e] = [e].
  Proof.
    intros <-; unfold on, neqb; cbn.
    destruct (name_eq_dec (ename e) (ename e)); [reflexivity | contradiction].
  Qed.

  Lemma top_single e : top [e] = [e].
  Proof.
    unfold Contrib.top; cbn; rewrite Nat.max_0_r, Nat.eqb_refl; reflexivity.
  Qed.

  Theorem eff_val_single e x base : ename e = x -> eff_val [e] x base = lval (eval e).
  Proof. intros H; unfold eff_val, vals; rewrite (on_single e x H), top_single; reflexivity. Qed.

  (** Two layers of greatest priority asking for different values: neither
      wins, the target keeps its base, and the conflict is reported. *)
  Theorem eff_val_conflict s x base e1 e2 :
    In e1 (top (on x s)) -> In e2 (top (on x s)) -> lval (eval e1) <> lval (eval e2) ->
    eff_val s x base = base /\ lparties s x = isort ele (top (on x s)).
  Proof.
    intros H1 H2 Hne.
    assert (I1 : In (lval (eval e1)) (vals s x)) by (apply nodup_In, in_map_iff; exists e1; split; [reflexivity | exact H1]).
    assert (I2 : In (lval (eval e2)) (vals s x)) by (apply nodup_In, in_map_iff; exists e2; split; [reflexivity | exact H2]).
    unfold eff_val, lparties.
    destruct (vals s x) as [|v [|v2 r]].
    - contradiction.
    - destruct I1 as [E1|[]], I2 as [E2|[]]; exfalso; apply Hne; congruence.
    - split; reflexivity.
  Qed.

  (** ** Through the summary theorems *)
  Section Summaries.
    Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
    Context {C : Type} (prog : C -> @Component K CS C).

    (** Every effective value, on one key's state. *)
    Definition LayersAgree (s1 s2 : list Entry) : Prop :=
      (forall x base, eff_val s1 x base = eff_val s2 x base) /\
      (forall x, lparties s1 x = lparties s2 x) /\
      (forall x base, eff_wrap s1 x base = eff_wrap s2 x base).

    Lemma agree_layers l1 l2 (γ1 γ2 : @State K CS C) :
      AgreeL CS l1 l2 γ1 γ2 ->
      forall k b1 b2, binds CS γ1 k = Some b1 -> binds CS γ2 k = Some b2 ->
        LayersAgree (bst CS b1) (bst CS b2).
    Proof.
      intros A k b1 b2 H1 H2.
      destruct A as (_ & _ & _ & _ & _ & _ & _ & _ & St).
      exact (eff_perm _ _ (St k b1 b2 H1 H2)).
    Qed.

    (** Two orchestrated runs set every target alike. *)
    Theorem layer_confluence Kb rank Rb ins (γ1 γ2 : @State K CS C) rs1 rs2 :
      Covers CS prog (contrib_meet Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio) ->
      Obligations CS prog Kb rank Rb -> TotalProv CS prog ->
      DRun K_eq_dec CS prog (@init K CS C) [] ins γ1 rs1 ->
      DRun K_eq_dec CS prog (@init K CS C) [] ins γ2 rs2 ->
      quiet K_eq_dec CS prog γ1 -> quiet K_eq_dec CS prog γ2 -> NoFailed CS γ1 -> NoFailed CS γ2 ->
      forall k b1 b2, binds CS γ1 k = Some b1 -> binds CS γ2 k = Some b2 ->
        LayersAgree (bst CS b1) (bst CS b2).
    Proof.
      intros HG HO HT R1 R2 Q1 Q2 N1 N2.
      exact (agree_layers _ _ γ1 γ2
               (summary_confluence K_eq_dec CS prog _ Kb rank Rb ins γ1 γ2 rs1 rs2
                  (contrib_hyps Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio)
                  HG HO HT R1 R2 Q1 Q2 N1 N2)).
    Qed.

    (** An orchestrated run sets every target as static assembly does. *)
    Theorem layer_static Kb rank Rb ins (γ γs : @State K CS C) rs rss :
      Covers CS prog (contrib_meet Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio) ->
      Obligations CS prog Kb rank Rb -> TotalProv CS prog ->
      DRun K_eq_dec CS prog (@init K CS C) [] ins γ rs ->
      DRun K_eq_dec CS prog (@init K CS C) [] (map IIns (scomps ins)) γs rss ->
      quiet K_eq_dec CS prog γ -> quiet K_eq_dec CS prog γs -> NoFailed CS γ -> NoFailed CS γs ->
      forall k b bs, binds CS γ k = Some b -> binds CS γs k = Some bs ->
        LayersAgree (bst CS b) (bst CS bs).
    Proof.
      intros HG HO HT R1 R2 Q1 Q2 N1 N2.
      exact (agree_layers _ _ γ γs
               (summary_static K_eq_dec CS prog _ Kb rank Rb ins γ γs rs rss
                  (contrib_hyps Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio)
                  HG HO HT R1 R2 Q1 Q2 N1 N2)).
    Qed.

    (** After a fiber is gone, every target is set as in the shadow
        execution that never ran it: nobody wrote an old value back. *)
    Theorem layer_recovery n ls (γ : @State K CS C) σ :
      Covers CS prog (contrib_rev Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio) ->
      shadow_run K_eq_dec CS prog n (@init K CS C) ls (fun _ => None) = Some (γ, σ) ->
      match fibers CS γ n with Some f => is_installed CS (life CS f) = false | None => True end ->
      forall k, match binds CS γ k, σ k with
                | Some b, Some s => LayersAgree (bst CS b) s
                | None, None => True
                | _, _ => False
                end.
    Proof.
      intros HG HS Hn k.
      pose proof (summary_recovery K_eq_dec CS prog _ n ls γ σ
                    (contrib_revertible Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio)
                    HG HS Hn k) as H.
      destruct (binds CS γ k), (σ k); try exact H.
      exact (eff_perm _ _ H).
    Qed.
  End Summaries.

  (** ** Against the variable store *)

  (** Writer A sets target [x], then writer B sets it, then A is undone
      first: the order two plugins unloading independently can produce.
      The shadow execution, without A, ends with [x] at B's value.

      - The store ([Tiers.VStore], with targets as variables) restores what
        [x] held before A, so it ends at the value before both writers,
        not at B's.
      - The layers remove A's layer; the target is set to B's value, as in
        the shadow, whether B is a value layer or a wrapper. *)
  Theorem layer_vs_store (x : Name) (s0 : VSt Name Val) (a b : Val) (eA eB : Entry)
      (ta tb : Tok) (base : D) :
    s0 x <> b -> ename eB = x -> lval (eval eB) = b -> eA <> eB ->
    (exists s1 gA s2 gB,
        @run (VStore Name Val name_eq_dec) (SetVar Name Val x a) ta s0 = Some (s1, gA, tt) /\
        @run (VStore Name Val name_eq_dec) (SetVar Name Val x b) tb s1 = Some (s2, gB, tt) /\
        gA s2 x = s0 x /\ gA s2 x <> vupd Name Val name_eq_dec s0 x b x) /\
    (exists s1 gA s2 gB,
        @run CS (Contribute eA) ta [] = Some (s1, gA, None) /\
        @run CS (Contribute eB) tb s1 = Some (s2, gB, None) /\
        gA s2 = [eB] /\
        eff_val (gA s2) x (s0 x) = b /\
        eff_wrap (gA s2) x base = lwrap (eval eB) base).
  Proof.
    intros Hb Hx Hv Hne; split.
    - eexists _, _, _, _; split; [reflexivity | split; [reflexivity|]].
      cbn; unfold vupd.
      destruct (name_eq_dec x x) as [_|N]; [|contradiction].
      split; [reflexivity | exact Hb].
    - eexists _, _, _, _; split; [reflexivity | split; [reflexivity|]].
      assert (E : rf eA [eB; eA] = [eB]).
      { cbn; destruct (edec eB eA) as [E|_]; [exfalso; exact (Hne (eq_sym E))|].
        destruct (edec eA eA) as [_|N]; [reflexivity | contradiction]. }
      cbn [run Contrib crun]; rewrite E.
      split; [reflexivity | split].
      + rewrite (eff_val_single eB x _ Hx); exact Hv.
      + unfold eff_wrap, ContribOrder.chain.
        change (filter _ [eB]) with (on x [eB]); rewrite (on_single eB x Hx); reflexivity.
  Qed.

  (** ** Ties: layers whose order the tags decide (research/layers-advice.md, topic A)

      [chain] breaks ties in priority by tag, so between layers of two
      plugins at the same priority, the order is fixed but nobody chose
      it. [wparties] lists the layers of the chain tied in priority with a
      layer of another tag, in chain order: what the owner reports, as
      [lparties] reports a value conflict. [ties_nil]: when nothing is
      reported, layers of different tags are ordered by priority alone. *)
  Local Notation etag := (etag Tag Name V).

  Definition tied_with (cs : list Entry) (e : Entry) : bool :=
    existsb (fun e' => Nat.eqb (prio (eval e')) (prio (eval e))
                       && (if tag_eq_dec (etag e') (etag e) then false else true)) cs.

  Definition ties (cs : list Entry) : list Entry := filter (tied_with cs) cs.

  Definition wparties (s : list Entry) (x : Name) : list Entry := ties (chain s x).

  Theorem wparties_perm s s' x : Permutation s s' -> wparties s x = wparties s' x.
  Proof.
    intros P; unfold wparties.
    rewrite (chain_perm Tag Name V name_eq_dec ele ele_total ele_trans ele_antisym s s' x P);
      reflexivity.
  Qed.

  Lemma ties_in cs e :
    In e (ties cs) <->
    In e cs /\ exists e', In e' cs /\ prio (eval e') = prio (eval e) /\ etag e' <> etag e.
  Proof.
    unfold ties; rewrite filter_In; unfold tied_with; rewrite existsb_exists.
    split.
    - intros (Hin & e' & Hin' & H); apply andb_true_iff in H; destruct H as (Hp & Ht).
      split; [exact Hin|]; exists e'; split; [exact Hin'|]; split; [exact (proj1 (Nat.eqb_eq _ _) Hp)|].
      destruct (tag_eq_dec (etag e') (etag e)); [discriminate | assumption].
    - intros (Hin & e' & Hin' & Hp & Ht); split; [exact Hin|]; exists e'; split; [exact Hin'|].
      apply andb_true_iff; split; [apply Nat.eqb_eq; exact Hp|].
      destruct (tag_eq_dec (etag e') (etag e)); [contradiction | reflexivity].
  Qed.

  (** Nothing reported: two layers of different tags differ in priority,
      so their order is the one their priorities give. *)
  Theorem ties_nil cs :
    ties cs = [] ->
    forall e1 e2, In e1 cs -> In e2 cs -> etag e1 <> etag e2 -> prio (eval e1) <> prio (eval e2).
  Proof.
    intros H e1 e2 H1 H2 Ht Hp.
    assert (I : In e1 (ties cs)) by (apply ties_in; split; [exact H1|]; exists e2; split; [exact H2|];
                                     split; [symmetry; exact Hp | intros E; exact (Ht (eq_sym E))]).
    rewrite H in I; exact I.
  Qed.

  Corollary wparties_nil s x :
    wparties s x = [] ->
    forall e1 e2, In e1 (chain s x) -> In e2 (chain s x) -> etag e1 <> etag e2 ->
      prio (eval e1) <> prio (eval e2).
  Proof. exact (ties_nil (chain s x)). Qed.

  (** ** Relative constraints (docs/LAYERS.md 2.6, research/layers-advice.md topic B)

      A layer may ask to sit outside the layers of some tags ([louter]),
      as AspectJ's [declare precedence] does, instead of picking a number.
      The chain is built from the inside out: each time, among the layers
      left that no layer left asks to sit inside of, the greatest in the
      total order goes innermost; when every layer left is asked to wait (a
      cycle), the greatest of all goes and the break is reported
      ([cbroken_at]). Built this way only the declaring layers move,
      outward, and the layers that declare nothing keep the order of
      [chain] among themselves. It is [csort] on the reversed order and
      constraints, reversed. The order depends on the live layers alone and
      nobody fails. Constraints between layers of one tag are ignored:
      those are ordered by their sequence numbers, as the author wrote
      them. *)
  Context (louter : V -> list Tag).

  Definition tmem (t : Tag) (l : list Tag) : bool :=
    existsb (fun t' => if tag_eq_dec t' t then true else false) l.

  Definition lbefore (e1 e2 : Entry) : bool :=
    (if tag_eq_dec (etag e1) (etag e2) then false else true) && tmem (etag e2) (louter (eval e1)).

  Definition rle (a b : Entry) : bool := ele b a.
  Definition rbefore (a b : Entry) : bool := lbefore b a.

  Lemma rle_total a b : rle a b = true \/ rle b a = true.
  Proof. unfold rle; destruct (ele_total b a); [left | right]; assumption. Qed.
  Lemma rle_trans a b c : rle a b = true -> rle b c = true -> rle a c = true.
  Proof. unfold rle; intros H1 H2; exact (ele_trans c b a H2 H1). Qed.
  Lemma rle_antisym a b : rle a b = true -> rle b a = true -> a = b.
  Proof. unfold rle; intros H1 H2; exact (ele_antisym a b H2 H1). Qed.

  Definition cchain (s : list Entry) (x : Name) : list Entry := rev (csort rle edec rbefore (on x s)).
  Definition cbroken_at (s : list Entry) (x : Name) : bool := cbroken rle edec rbefore (on x s).

  Definition eff_wrap_c (s : list Entry) (x : Name) (base : D) : D :=
    fold_right (fun e acc => lwrap (eval e) acc) base (cchain s x).

  Theorem cchain_perm s s' x :
    Permutation s s' -> cchain s x = cchain s' x /\ cbroken_at s x = cbroken_at s' x.
  Proof.
    intros P; unfold cchain, cbroken_at.
    destruct (csort_perm rle edec rle_total rle_trans rle_antisym rbefore
                (on x s) (on x s') (filter_perm Tag Name V _ s s' P)) as [E1 E2].
    rewrite E1, E2; split; reflexivity.
  Qed.

  Corollary eff_wrap_c_perm s s' x base :
    Permutation s s' -> eff_wrap_c s x base = eff_wrap_c s' x base.
  Proof. intros P; unfold eff_wrap_c; rewrite (proj1 (cchain_perm s s' x P)); reflexivity. Qed.

  Lemma ss_app1 (Rr : Entry -> Entry -> Prop) l x :
    StronglySorted Rr l -> (forall y, In y l -> Rr y x) -> StronglySorted Rr (l ++ [x]).
  Proof.
    induction l as [|a l IH]; intros S H; cbn.
    - constructor; [constructor | constructor].
    - destruct (StronglySorted_inv S) as [S' F].
      constructor; [apply IH; [exact S' | intros y Hy; exact (H y (or_intror Hy))]|].
      apply Forall_app; split; [exact F | constructor; [exact (H a (or_introl eq_refl)) | constructor]].
  Qed.

  Lemma ss_rev l :
    StronglySorted (fun a b => ele b a = true) l -> StronglySorted (fun a b => ele a b = true) (rev l).
  Proof.
    induction l as [|a l IH]; intros S; cbn; [constructor|].
    destruct (StronglySorted_inv S) as [S' F].
    apply ss_app1; [exact (IH S')|].
    intros y Hy; apply in_rev in Hy; exact (proj1 (Forall_forall _ _) F y Hy).
  Qed.

  (** Nobody declares anything: the chain of before. *)
  Theorem cchain_plain s x :
    (forall v, louter v = []) -> cchain s x = chain s x /\ eff_wrap_c s x = eff_wrap s x.
  Proof.
    intros H.
    assert (B : forall e1 e2, rbefore e1 e2 = false).
    { intros e1 e2; unfold rbefore, lbefore; rewrite (H (eval e2)); cbn.
      destruct (tag_eq_dec (etag e2) (etag e1)); reflexivity. }
    assert (C : cchain s x = chain s x).
    { unfold cchain; rewrite (csort_plain rle edec rle_total rle_trans rle_antisym rbefore (on x s) B).
      unfold ContribOrder.chain; change (filter _ s) with (on x s).
      apply (sort_unique ele ele_antisym).
      - apply ss_rev.
        apply (Sorted_StronglySorted (R_trans rle rle_trans)), (isort_sorted rle rle_total).
      - apply Sorted_StronglySorted; [exact (R_trans ele ele_trans) | apply isort_sorted, ele_total].
      - transitivity (isort rle (on x s)); [apply Permutation_sym, Permutation_rev|].
        transitivity (on x s); [apply isort_perm | symmetry; apply isort_perm]. }
    split; [exact C | unfold eff_wrap_c, eff_wrap; rewrite C; reflexivity].
  Qed.

  (** No cycle broken and no two equal layers: a layer that asks to sit
      outside another does. *)
  Theorem cchain_respects s x e1 e2 pre post :
    NoDup (on x s) -> cbroken_at s x = false -> lbefore e1 e2 = true -> In e1 (on x s) ->
    cchain s x = pre ++ e2 :: post -> In e1 pre.
  Proof.
    intros Nd Hb Hbe Hin Ho.
    assert (Hne : e1 <> e2).
    { intros <-; unfold lbefore in Hbe; destruct (tag_eq_dec (etag e1) (etag e1)); [discriminate | contradiction]. }
    set (c := csort rle edec rbefore (on x s)) in *.
    assert (Pc : Permutation c (on x s)) by exact (csort_permutation rle edec rle_total rle_trans rbefore (on x s)).
    assert (Ec : c = rev post ++ e2 :: rev pre).
    { unfold cchain in Ho; fold c in Ho.
      rewrite <- (rev_involutive c), Ho, rev_app_distr; cbn; rewrite <- app_assoc; reflexivity. }
    assert (Ic : In e1 c) by exact (Permutation_in _ (Permutation_sym Pc) Hin).
    rewrite Ec in Ic; apply in_app_or in Ic; destruct Ic as [I|[E|I]].
    - exfalso.
      destruct (in_split _ _ I) as (P & Q & EPQ).
      assert (E2 : In e2 P).
      { apply (csort_respects rle edec rle_total rle_trans rbefore (on x s) e2 e1 P (Q ++ e2 :: rev pre) Hb).
        - unfold rbefore; exact Hbe.
        - intros E; exact (Hne (eq_sym E)).
        - apply (Permutation_in _ Pc); fold c; rewrite Ec; apply in_or_app; right; left; reflexivity.
        - fold c; rewrite Ec, EPQ, <- app_assoc; reflexivity. }
      assert (Nc : NoDup c) by exact (Permutation_NoDup (Permutation_sym Pc) Nd).
      rewrite Ec, EPQ in Nc.
      replace ((P ++ e1 :: Q) ++ e2 :: rev pre) with ((P ++ e1 :: Q) ++ e2 :: rev pre) in Nc by reflexivity.
      apply NoDup_remove_2 in Nc; apply Nc, in_or_app; left; apply in_or_app; left; exact E2.
    - exfalso; exact (Hne (eq_sym E)).
    - apply in_rev; exact I.
  Qed.

  (** Layers that declare nothing keep the order of [chain] among
      themselves, cycle or not: of two such layers, the one [chain] puts
      first ([ele]) is outside the other. *)
  Theorem cchain_free s x e1 e2 pre post :
    louter (eval e1) = [] -> louter (eval e2) = [] -> ele e1 e2 = true -> e1 <> e2 ->
    In e1 (on x s) -> cchain s x = pre ++ e2 :: post -> In e1 pre.
  Proof.
    intros N1 N2 Hle Hne Hin Ho.
    set (c := csort rle edec rbefore (on x s)) in *.
    assert (Ec : c = rev post ++ e2 :: rev pre).
    { unfold cchain in Ho; fold c in Ho.
      rewrite <- (rev_involutive c), Ho, rev_app_distr; cbn; rewrite <- app_assoc; reflexivity. }
    assert (F : forall e, louter (eval e) = [] -> free rbefore e).
    { intros e Ne e'; unfold rbefore, lbefore; rewrite Ne; cbn.
      destruct (tag_eq_dec (etag e) (etag e')); reflexivity. }
    apply in_rev.
    exact (csort_free rle edec rle_total rle_trans rle_antisym rbefore (on x s) e2 e1 (rev post) (rev pre)
             (F e2 N2) (F e1 N1) Hle (fun E => Hne (eq_sym E)) Hin Ec).
  Qed.

  (** ** Locality: a target sees its own layers alone (docs/LAYERS.md 2.5)

      An object target puts layers on several targets at once, all with
      the same tag, priority and sequence number. The effective values of
      a target depend on the layers under its name only ([eff_local]), so
      what such a put does to one member is exactly its layer there, and
      layers put on other members change nothing ([eff_other]). Grouping
      only makes the put atomic, which is the owner's business. *)
  Lemma chain_on s s' x : on x s = on x s' -> chain s x = chain s' x.
  Proof. intros H; unfold ContribOrder.chain; unfold on in H; rewrite H; reflexivity. Qed.

  Theorem eff_local s s' x :
    on x s = on x s' ->
    (forall base, eff_val s x base = eff_val s' x base) /\ lparties s x = lparties s' x /\
    (forall base, eff_wrap s x base = eff_wrap s' x base) /\ wparties s x = wparties s' x.
  Proof.
    intros H.
    pose proof (chain_on s s' x H) as Hc.
    assert (Hv : vals s x = vals s' x) by (unfold vals; rewrite H; reflexivity).
    unfold eff_val, lparties, eff_wrap, wparties; rewrite Hv, H, Hc.
    split; [|split; [|split]]; reflexivity.
  Qed.

  Lemma on_other s es x :
    (forall e, In e es -> ename e <> x) -> on x (es ++ s) = on x s.
  Proof.
    intros Hn; induction es as [|e r IH]; [reflexivity|].
    cbn [app]; unfold on; cbn [filter]; unfold neqb.
    destruct (name_eq_dec (ename e) x) as [E|_]; [exfalso; exact (Hn e (or_introl eq_refl) E)|].
    apply IH; intros e' He'; exact (Hn e' (or_intror He')).
  Qed.

  Corollary eff_other s es x :
    (forall e, In e es -> ename e <> x) ->
    (forall base, eff_val (es ++ s) x base = eff_val s x base) /\ lparties (es ++ s) x = lparties s x /\
    (forall base, eff_wrap (es ++ s) x base = eff_wrap s x base) /\ wparties (es ++ s) x = wparties s x.
  Proof. intros Hn; exact (eff_local (es ++ s) s x (on_other s es x Hn)). Qed.

  (** ** L5: combination controlled by the owner (docs/LAYERS.md 2.3)

      A wrap layer holds [next] and may never call it, hiding every layer
      inside it and the base. On a combine target a layer takes one of five
      roles fixed by the owner and never sees [next]:

      - [RObserve] and [RAround] watch the call; they do not change it;
      - [RArgs f] rewrites the arguments, outermost layer first;
      - [RClaim p h] claims the calls for which [p] holds; among the
        claimers, those of greatest priority are taken, and exactly one of
        them runs [h] in place of the base; otherwise the base runs;
      - [RResult g] rewrites the result, innermost layer first.

      Results: [comb_perm] (the multiset alone), [comb_base_reached] and
      [comb_no_claim] (nothing but a unique claimer keeps the base from
      running; without claimers the effective function factors through the
      base), [comb_claim_unique], [comb_claim_conflict] (two claimers of
      greatest priority: the base runs, as a value-layer conflict keeps the
      base), [comb_inert] (observers do not change the effective function),
      and the summary corollaries [comb_confluence], [comb_static],
      [comb_recovery]. *)
  Section Combine.
    Context (A Rs : Type).

    Inductive Role : Type :=
    | RObserve
    | RArgs (f : A -> A)
    | RClaim (p : A -> bool) (h : A -> Rs)
    | RResult (g : A -> Rs -> Rs)
    | RAround.

    Context (lrole : V -> Role).

    Definition targ (e : Entry) (a : A) : A :=
      match lrole (eval e) with RArgs f => f a | _ => a end.

    (** Outermost first: the first layer of the chain rewrites first. *)
    Definition args_of (cs : list Entry) (a : A) : A := fold_left (fun acc e => targ e acc) cs a.

    Definition claims (a : A) (e : Entry) : bool :=
      match lrole (eval e) with RClaim p _ => p a | _ => false end.

    Definition claimers (cs : list Entry) (a : A) : list Entry := filter (claims a) cs.

    Definition run_claim (e : Entry) (a : A) (dflt : Rs) : Rs :=
      match lrole (eval e) with RClaim _ h => h a | _ => dflt end.

    Definition pick_run (cs : list Entry) (base : A -> Rs) (a : A) : Rs :=
      match top (claimers cs a) with
      | [e] => run_claim e a (base a)
      | _ => base a
      end.

    Definition tres (a : A) (e : Entry) (r : Rs) : Rs :=
      match lrole (eval e) with RResult g => g a r | _ => r end.

    (** Innermost first: the outermost layer sees the result last. *)
    Definition res_of (cs : list Entry) (a : A) (r : Rs) : Rs := fold_right (tres a) r cs.

    Definition eff_comb (s : list Entry) (x : Name) (base : A -> Rs) (a : A) : Rs :=
      let cs := chain s x in
      let a' := args_of cs a in
      res_of cs a' (pick_run cs base a').

    Theorem comb_perm s s' :
      Permutation s s' -> forall x base a, eff_comb s x base a = eff_comb s' x base a.
    Proof.
      intros P x base a; unfold eff_comb.
      rewrite (chain_perm Tag Name V name_eq_dec ele ele_total ele_trans ele_antisym s s' x P);
        reflexivity.
    Qed.

    (** Under relative constraints (2.6): the same combination over
        [cchain]. *)
    Definition eff_comb_c (s : list Entry) (x : Name) (base : A -> Rs) (a : A) : Rs :=
      let cs := cchain s x in
      let a' := args_of cs a in
      res_of cs a' (pick_run cs base a').

    Theorem comb_c_perm s s' :
      Permutation s s' -> forall x base a, eff_comb_c s x base a = eff_comb_c s' x base a.
    Proof.
      intros P x base a; unfold eff_comb_c; rewrite (proj1 (cchain_perm s s' x P)); reflexivity.
    Qed.

    Theorem comb_c_plain s x :
      (forall v, louter v = []) -> forall base a, eff_comb_c s x base a = eff_comb s x base a.
    Proof.
      intros H base a; unfold eff_comb_c, eff_comb; rewrite (proj1 (cchain_plain s x H)); reflexivity.
    Qed.

    (** Unless exactly one claimer is taken, the base runs on the rewritten
        arguments. *)
    Theorem comb_base_reached s x base a :
      (forall e, top (claimers (chain s x) (args_of (chain s x) a)) <> [e]) ->
      eff_comb s x base a
      = res_of (chain s x) (args_of (chain s x) a) (base (args_of (chain s x) a)).
    Proof.
      intros H; unfold eff_comb, pick_run.
      destruct (top (claimers (chain s x) (args_of (chain s x) a))) as [|e [|e2 r]] eqn:E;
        try reflexivity.
      exfalso; exact (H e eq_refl).
    Qed.

    Lemma chain_in s x e : In e (chain s x) -> In e (on x s).
    Proof. intros H; exact (Permutation_in _ (isort_perm ele _) H). Qed.

    (** No layer on the target claims: the effective function factors
        through the base. The rewriting of arguments and results does not
        depend on the base, so no layer can keep it from running. *)
    Theorem comb_no_claim s x :
      (forall e, In e (on x s) -> forall p h, lrole (eval e) <> RClaim p h) ->
      forall base a,
        eff_comb s x base a
        = res_of (chain s x) (args_of (chain s x) a) (base (args_of (chain s x) a)).
    Proof.
      intros Hn base a; apply comb_base_reached; intros e.
      enough (Ec : claimers (chain s x) (args_of (chain s x) a) = []) by (rewrite Ec; discriminate).
      set (a' := args_of (chain s x) a).
      assert (Hall : forall e', In e' (chain s x) -> claims a' e' = false).
      { intros e' Hin; unfold claims.
        destruct (lrole (eval e')) eqn:R; try reflexivity.
        exfalso; exact (Hn e' (chain_in s x e' Hin) p h R). }
      clearbody a'; unfold claimers; induction (chain s x) as [|y r IH]; [reflexivity|].
      cbn; rewrite (Hall y (or_introl eq_refl)).
      apply IH; intros e' Hin; exact (Hall e' (or_intror Hin)).
    Qed.

    Theorem comb_claim_unique s x base a e p h :
      top (claimers (chain s x) (args_of (chain s x) a)) = [e] -> lrole (eval e) = RClaim p h ->
      eff_comb s x base a = res_of (chain s x) (args_of (chain s x) a) (h (args_of (chain s x) a)).
    Proof.
      intros T R; unfold eff_comb, pick_run; rewrite T; unfold run_claim; rewrite R; reflexivity.
    Qed.

    (** Two claimers of greatest priority: neither takes the call. *)
    Theorem comb_claim_conflict s x base a e1 e2 :
      In e1 (top (claimers (chain s x) (args_of (chain s x) a))) ->
      In e2 (top (claimers (chain s x) (args_of (chain s x) a))) -> e1 <> e2 ->
      eff_comb s x base a
      = res_of (chain s x) (args_of (chain s x) a) (base (args_of (chain s x) a)).
    Proof.
      intros H1 H2 Hne; apply comb_base_reached; intros e E; rewrite E in H1, H2.
      destruct H1 as [<-|[]], H2 as [<-|[]]; exact (Hne eq_refl).
    Qed.

    (** Ties on a combine target: only the roles whose order matters, the
        argument rewriters and the result rewriters, each among
        themselves. Claimers tied in priority are already a conflict. *)
    Definition is_args (e : Entry) : bool := match lrole (eval e) with RArgs _ => true | _ => false end.
    Definition is_result (e : Entry) : bool := match lrole (eval e) with RResult _ => true | _ => false end.

    Definition cparties (s : list Entry) (x : Name) : list Entry :=
      ties (filter is_args (chain s x)) ++ ties (filter is_result (chain s x)).

    Theorem cparties_perm s s' x : Permutation s s' -> cparties s x = cparties s' x.
    Proof.
      intros P; unfold cparties.
      rewrite (chain_perm Tag Name V name_eq_dec ele ele_total ele_trans ele_antisym s s' x P);
        reflexivity.
    Qed.

    Theorem comb_local s s' x :
      on x s = on x s' ->
      (forall base a, eff_comb s x base a = eff_comb s' x base a) /\ cparties s x = cparties s' x.
    Proof.
      intros H; pose proof (chain_on s s' x H) as Hc.
      unfold eff_comb, cparties; rewrite Hc; split; [intros; reflexivity | reflexivity].
    Qed.

    Corollary comb_other s es x :
      (forall e, In e es -> ename e <> x) ->
      (forall base a, eff_comb (es ++ s) x base a = eff_comb s x base a) /\ cparties (es ++ s) x = cparties s x.
    Proof. intros Hn; exact (comb_local (es ++ s) s x (on_other s es x Hn)). Qed.

    (** ** Observers are inert *)
    Lemma filter_insert (p : Entry -> bool) e l :
      p e = false -> filter p (insert ele e l) = filter p l.
    Proof.
      intros He; induction l as [|y r IH]; cbn; [rewrite He; reflexivity|].
      destruct (ele e y); cbn; [rewrite He; reflexivity|].
      destruct (p y); [rewrite IH; reflexivity | exact IH].
    Qed.

    Lemma fold_left_insert {B} (f : B -> Entry -> B) e l b :
      (forall c, f c e = c) -> fold_left f (insert ele e l) b = fold_left f l b.
    Proof.
      intros He; revert b; induction l as [|y r IH]; intros b; cbn; [rewrite He; reflexivity|].
      destruct (ele e y); cbn; [rewrite He; reflexivity | apply IH].
    Qed.

    Lemma fold_right_insert {B} (f : Entry -> B -> B) e l b :
      (forall c, f e c = c) -> fold_right f b (insert ele e l) = fold_right f b l.
    Proof.
      intros He; induction l as [|y r IH]; cbn; [rewrite He; reflexivity|].
      destruct (ele e y); cbn; [rewrite He; reflexivity | rewrite IH; reflexivity].
    Qed.

    Theorem comb_inert e s :
      lrole (eval e) = RObserve \/ lrole (eval e) = RAround ->
      forall x base a, eff_comb (e :: s) x base a = eff_comb s x base a.
    Proof.
      intros Hr x base a.
      assert (Ta : forall c, targ e c = c) by (intros c; unfold targ; destruct Hr as [R|R]; rewrite R; reflexivity).
      assert (Tc : forall c, claims c e = false) by (intros c; unfold claims; destruct Hr as [R|R]; rewrite R; reflexivity).
      assert (Tr : forall c r, tres c e r = r) by (intros c r; unfold tres; destruct Hr as [R|R]; rewrite R; reflexivity).
      unfold eff_comb, ContribOrder.chain; cbn [filter].
      destruct (neqb Name name_eq_dec (ename e) x); [|reflexivity].
      cbn [isort].
      set (l := isort ele (filter (fun e0 => neqb Name name_eq_dec (ename e0) x) s)).
      unfold args_of; rewrite (fold_left_insert _ e l a Ta).
      set (a' := fold_left (fun acc e0 => targ e0 acc) l a).
      unfold pick_run, claimers; rewrite (filter_insert _ e l (Tc a')).
      unfold res_of; rewrite (fold_right_insert _ e l _ (Tr a')).
      reflexivity.
    Qed.

    (** ** Through the summary theorems *)
    Section CombSummaries.
      Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
      Context {C : Type} (prog : C -> @Component K CS C).

      Definition CombAgree (s1 s2 : list Entry) : Prop :=
        forall x base a, eff_comb s1 x base a = eff_comb s2 x base a.

      Lemma agree_comb l1 l2 (γ1 γ2 : @State K CS C) :
        AgreeL CS l1 l2 γ1 γ2 ->
        forall k b1 b2, binds CS γ1 k = Some b1 -> binds CS γ2 k = Some b2 ->
          CombAgree (bst CS b1) (bst CS b2).
      Proof.
        intros Ag k b1 b2 H1 H2.
        destruct Ag as (_ & _ & _ & _ & _ & _ & _ & _ & St).
        exact (comb_perm _ _ (St k b1 b2 H1 H2)).
      Qed.

      Theorem comb_confluence Kb rank Rb ins (γ1 γ2 : @State K CS C) rs1 rs2 :
        Covers CS prog (contrib_meet Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio) ->
        Obligations CS prog Kb rank Rb -> TotalProv CS prog ->
        DRun K_eq_dec CS prog (@init K CS C) [] ins γ1 rs1 ->
        DRun K_eq_dec CS prog (@init K CS C) [] ins γ2 rs2 ->
        quiet K_eq_dec CS prog γ1 -> quiet K_eq_dec CS prog γ2 -> NoFailed CS γ1 -> NoFailed CS γ2 ->
        forall k b1 b2, binds CS γ1 k = Some b1 -> binds CS γ2 k = Some b2 ->
          CombAgree (bst CS b1) (bst CS b2).
      Proof.
        intros HG HO HT R1 R2 Q1 Q2 N1 N2.
        exact (agree_comb _ _ γ1 γ2
                 (summary_confluence K_eq_dec CS prog _ Kb rank Rb ins γ1 γ2 rs1 rs2
                    (contrib_hyps Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio)
                    HG HO HT R1 R2 Q1 Q2 N1 N2)).
      Qed.

      Theorem comb_static Kb rank Rb ins (γ γs : @State K CS C) rs rss :
        Covers CS prog (contrib_meet Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio) ->
        Obligations CS prog Kb rank Rb -> TotalProv CS prog ->
        DRun K_eq_dec CS prog (@init K CS C) [] ins γ rs ->
        DRun K_eq_dec CS prog (@init K CS C) [] (map IIns (scomps ins)) γs rss ->
        quiet K_eq_dec CS prog γ -> quiet K_eq_dec CS prog γs -> NoFailed CS γ -> NoFailed CS γs ->
        forall k b bs, binds CS γ k = Some b -> binds CS γs k = Some bs ->
          CombAgree (bst CS b) (bst CS bs).
      Proof.
        intros HG HO HT R1 R2 Q1 Q2 N1 N2.
        exact (agree_comb _ _ γ γs
                 (summary_static K_eq_dec CS prog _ Kb rank Rb ins γ γs rs rss
                    (contrib_hyps Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio)
                    HG HO HT R1 R2 Q1 Q2 N1 N2)).
      Qed.

      Theorem comb_recovery n ls (γ : @State K CS C) σ :
        Covers CS prog (contrib_rev Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio) ->
        shadow_run K_eq_dec CS prog n (@init K CS C) ls (fun _ => None) = Some (γ, σ) ->
        match fibers CS γ n with Some f => is_installed CS (life CS f) = false | None => True end ->
        forall k, match binds CS γ k, σ k with
                  | Some b, Some s => CombAgree (bst CS b) s
                  | None, None => True
                  | _, _ => False
                  end.
      Proof.
        intros HG HS Hn k.
        pose proof (summary_recovery K_eq_dec CS prog _ n ls γ σ
                      (contrib_revertible Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio)
                      HG HS Hn k) as H.
        destruct (binds CS γ k), (σ k); try exact H.
        exact (comb_perm _ _ H).
      Qed.
    End CombSummaries.
  End Combine.
End Layer.
