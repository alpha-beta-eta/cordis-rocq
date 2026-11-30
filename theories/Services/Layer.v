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
      writer's, as if the first had never run.

    The owner that writes the derived value to the real object is the
    service's implementation, not part of the calculus; its invariant (the
    real object equals [eff] of the live layers) is checked by lockstep
    testing (stage L3). *)

From Stdlib Require Import RelationClasses List PeanoNat Bool Permutation.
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
End Layer.
