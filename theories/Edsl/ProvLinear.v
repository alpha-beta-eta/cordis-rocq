(** * I1 for EDSL programs: a checked analysis gives [AllDoneProv]

    The EDSL analyzer (edsl/racket/sym.rkt, edsl/ocaml/interp.ml) checks
    invariant I1 (edsl/REFERENCE.md 8.1): every path of a plugin's program
    that reaches its end provides each declared key exactly once. Rewinds
    of providers (Ext/Rewind.v, [TotF]) and the core's [TotalProv] rest
    on it. This file states the check over a syntax of EDSL statements and
    proves what it buys for the calculus program a statement denotes.

    - [Stmt]: the statements of the EDSL's AST (edsl/out/*/*.ast), first
      order, with expressions [E] and spawned plugins [C0] left abstract.
      A read binds one value, seen by the rest of its sequence.
    - [outs]: the analysis. It runs over every branch and every iteration
      count of a loop up to its bound, and keeps for each key of [prv]
      how often it was provided, capped at 2. [i1_errors] lists, per key,
      whether some way to the end misses it or provides it twice: the
      same verdict as the analyzer's two messages ("a path to done misses
      provide k", "... provides k twice"), which enumerates paths and
      repeats one body path [n] times in a loop. The two agree because a
      key's count at the end is a sum over the segments of a path, and
      both take the same least and greatest count from each segment
      (difftest/i1/ compares them on every plugin and on random programs).
    - [tr]: the core [Prog] a statement denotes, for any interpretation
      of values, expressions, operations and presence of optional keys
      ([Interp]). A key read is an operation on that key; an optional
      read is one when the key is present at load start, else it gives a
      value without a step; external reads and resources are fallible
      operations on a world key; [emit], [update-data], [on] and [each]
      registrations are not steps of the body; a loop fails when its list
      is missing or longer than the bound.
    - [i1_sound]: if [i1_errors prv s = []], every path of [tr env s PDone]
      to [PDone] provides each key of [prv] exactly once ([DonePath]),
      for every interpretation and environment. [i1_adp]: hence
      [AllDoneProv] for each key of [prv], i.e. [TotF] / [TotalProv] for
      a component whose body is [tr env s PDone].

    Covered: the statements whose meaning is a core [Prog] ([Core]). Local
    catch, [par] and [await] are in the analysis (and in the comparison)
    but not in the theorem: their meaning is given by Ext/Catch.v,
    Ext/Par.v and Ext/RewindOpt.v, not by a core [Prog]. The analysis
    treats [try] as "body or handler" and [par] as the branches in
    sequence, which keeps the counts at the end of each interleaving.

    Not covered: that the AST is the program the generated JS runs (both
    are renderings of the same tagless-final term, compared byte for byte
    between the two front ends, edsl/check.sh), and the other checks of
    the analyzer (declared keys, own keys before provide, I2–I5). *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Confluence.
Import ListNotations.

Section ProvLinear.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context {E C0 : Type}.

  (** ** Statements *)
  Inductive Rd : Type :=
  | RKey (k : K)          (* (read k x ...) *)
  | ROpt (k : K)          (* (read? k x ...) *)
  | RExt (e : E)          (* ext, observe, resource: fallible *)
  | RLoc (b : bool).      (* entry (true), data (false) *)

  Inductive Stmt : Type :=
  | SDone
  | SFail
  | SRead (r : Rd) (s : Stmt)
  | SPut (k : K) (e : E) (s : Stmt)
  | SEff (e : E) (s : Stmt)              (* emit, update-data *)
  | SProv (k : K) (e : E) (s : Stmt)
  | SSpawn (c : C0) (s : Stmt)           (* spawn, mount *)
  | SOn (h : Stmt) (s : Stmt)            (* on, each: h is a handler *)
  | SIf (e : E) (a b : Stmt)
  | SSeq (a b : Stmt)
  | SLoop (e : E) (n : nat) (body : Stmt)
  | STry (a b : Stmt)
  | SPar (bs : list Stmt)
  | SAwait (k : K) (s : Stmt).

  (** ** The analysis *)
  Variable prv : list K.

  Definition CSt : Type := list nat.

  Fixpoint incr (ks : list K) (k : K) (σ : CSt) : CSt :=
    match ks, σ with
    | k' :: ks', c :: σ' => if K_eq_dec k k' then Nat.min 2 (S c) :: σ' else c :: incr ks' k σ'
    | _, _ => σ
    end.

  Definition dd (l : list CSt) : list CSt := nodup (list_eq_dec Nat.eq_dec) l.

  Definition step1 (f : list CSt -> list CSt) (U : list CSt) : list CSt := dd (U ++ f U).

  Fixpoint outs (s : Stmt) (X : list CSt) : list CSt :=
    match s with
    | SDone => X
    | SFail => []
    | SRead _ s | SPut _ _ s | SEff _ s | SSpawn _ s | SOn _ s | SAwait _ s => outs s X
    | SProv k _ s => outs s (dd (map (incr prv k) X))
    | SIf _ a b | STry a b => dd (outs a X ++ outs b X)
    | SSeq a b => outs b (outs a X)
    | SLoop _ n body => Nat.iter n (step1 (outs body)) X
    | SPar bs => (fix go (bs : list Stmt) (Y : list CSt) :=
                    match bs with [] => Y | b :: bs' => go bs' (outs b Y) end) bs X
    end.

  (** The count of [k] in a state: the entry of its first occurrence in [prv]. *)
  Fixpoint cnt (ks : list K) (σ : CSt) (k : K) : nat :=
    match ks, σ with
    | k' :: ks', c :: σ' => if K_eq_dec k k' then c else cnt ks' σ' k
    | _, _ => 0
    end.

  Definition zeros : CSt := repeat 0 (length prv).

  (** [(k, false)]: some way to the end misses [k]; [(k, true)]: provides it twice. *)
  Definition i1_errors (s : Stmt) : list (K * bool) :=
    let O := outs s [zeros] in
    flat_map (fun k =>
      (if existsb (fun σ => Nat.eqb (cnt prv σ k) 0) O then [(k, false)] else []) ++
      (if existsb (fun σ => Nat.leb 2 (cnt prv σ k)) O then [(k, true)] else [])) prv.

  (** ** Properties of the analysis *)
  Lemma dd_in x l : In x (dd l) <-> In x l.
  Proof. apply nodup_In. Qed.

  Lemma incr_length ks k σ : length (incr ks k σ) = length σ.
  Proof.
    revert σ; induction ks as [|k' ks IH]; intros [|c σ]; cbn; try reflexivity.
    destruct (K_eq_dec k k'); cbn; [reflexivity | now rewrite IH].
  Qed.

  Lemma cnt_incr ks k' k σ : length σ = length ks -> In k ks ->
    cnt ks (incr ks k' σ) k = if K_eq_dec k' k then Nat.min 2 (S (cnt ks σ k)) else cnt ks σ k.
  Proof.
    revert σ; induction ks as [|a ks IH]; intros [|c σ] Hl Hk; try discriminate; [destruct Hk|].
    injection Hl as Hl.
    simpl incr; simpl cnt.
    destruct (K_eq_dec k' a) as [->|Hka]; destruct (K_eq_dec k a) as [->|Hka'].
    - simpl cnt; destruct (K_eq_dec a a) as [_|N]; [|contradiction].
      destruct (K_eq_dec a a); [reflexivity | contradiction].
    - simpl cnt; destruct (K_eq_dec k a) as [|_]; [contradiction|].
      destruct (K_eq_dec a k) as [E'|_]; [congruence | reflexivity].
    - simpl cnt; destruct (K_eq_dec a a) as [_|N]; [|contradiction].
      destruct (K_eq_dec k' a) as [|_]; [contradiction | reflexivity].
    - simpl cnt; destruct (K_eq_dec k a) as [|_]; [contradiction|].
      destruct Hk as [E'|Hk]; [congruence|].
      exact (IH σ Hl Hk).
  Qed.

  Definition addl (σ : CSt) (l : list K) : CSt := fold_left (fun σ k => incr prv k σ) l σ.

  Lemma addl_length σ l : length (addl σ l) = length σ.
  Proof.
    unfold addl; revert σ; induction l as [|k l IH]; intros σ; cbn [fold_left]; [reflexivity|].
    rewrite IH; apply incr_length.
  Qed.

  Lemma cnt_addl σ l k : length σ = length prv -> In k prv -> cnt prv σ k <= 2 ->
    cnt prv (addl σ l) k = Nat.min 2 (cnt prv σ k + count_occ K_eq_dec l k).
  Proof.
    unfold addl; revert σ; induction l as [|k' l IH]; intros σ Hl Hk Hc; cbn [fold_left count_occ].
    - lia.
    - 
      pose proof (cnt_incr prv k' k σ Hl Hk) as Ci.
      rewrite (IH (incr prv k' σ)); [| rewrite incr_length; exact Hl | exact Hk |].
      + rewrite Ci; destruct (K_eq_dec k' k); lia.
      + rewrite Ci; destruct (K_eq_dec k' k); lia.
  Qed.

  Lemma cnt_zeros k : cnt prv zeros k = 0.
  Proof. unfold zeros; induction prv as [|a ks IH]; cbn; [reflexivity|]. destruct (K_eq_dec k a); auto. Qed.


  (** ** Monotonicity of the analysis in its input *)
  Lemma step1_sub f U x : In x U -> In x (step1 f U).
  Proof. intros H; unfold step1; apply dd_in, in_or_app; left; exact H. Qed.

  Lemma iter_mono f j n x X : j <= n -> In x (Nat.iter j (step1 f) X) -> In x (Nat.iter n (step1 f) X).
  Proof.
    intros Hjn; induction Hjn as [|n Hjn IH]; intros H; [exact H|].
    cbn [Nat.iter]; apply step1_sub, IH, H.
  Qed.

  (** ** The program a statement denotes *)
  Context (Σ : Service) {C : Type}.
  Local Notation Prog := (@Prog K Σ C).

  Record Interp : Type := mkInterp {
    V : Type;
    rd : K -> Op Σ;                       (* the read operation on a key *)
    dec : Out Σ -> V;                     (* its answer *)
    present : K -> bool;                  (* optional keys present at load start *)
    absent : V;                           (* what an absent optional read gives *)
    wkey : K;                             (* the world key of external reads and resources *)
    wop : E -> list V -> Op Σ;
    decw : Out Σ -> option V;             (* None: refused, the load fails *)
    loc : bool -> list V -> V;            (* entry, data *)
    wr : K -> E -> list V -> Op Σ;        (* put *)
    ini : E -> list V -> Service.St Σ;            (* the initial state of a provide *)
    cid : C0 -> C;
    evb : E -> list V -> bool;
    evl : E -> list V -> option (list V)
  }.

  Variable I : Interp.

  Fixpoint tr (env : list (V I)) (s : Stmt) (Kp : Prog) : Prog :=
    match s with
    | SDone => Kp
    | SFail => PFail
    | SRead (RKey k) s => POp k (rd I k) (fun o => tr (dec I o :: env) s Kp)
    | SRead (ROpt k) s =>
        if present I k then POp k (rd I k) (fun o => tr (dec I o :: env) s Kp) else tr (absent I :: env) s Kp
    | SRead (RExt e) s =>
        POp (wkey I) (wop I e env) (fun o => match decw I o with Some v => tr (v :: env) s Kp | None => PFail end)
    | SRead (RLoc b) s => tr (loc I b env :: env) s Kp
    | SPut k e s => POp k (wr I k e env) (fun _ => tr env s Kp)
    | SEff _ s | SOn _ s => tr env s Kp
    | SProv k e s => PProvide k (ini I e env) (tr env s Kp)
    | SSpawn c s => PSpawn (cid I c) (tr env s Kp)
    | SIf e a b => if evb I e env then tr env a Kp else tr env b Kp
    | SSeq a b => tr env a (tr env b Kp)
    | SLoop e n body =>
        match evl I e env with
        | Some vs => if Nat.leb (length vs) n then fold_right (fun v acc => tr (v :: env) body acc) Kp vs else PFail
        | None => PFail
        end
    | STry _ _ | SPar _ | SAwait _ _ => PFail
    end.

  (** The statements whose meaning is a core program. *)
  Fixpoint Core (s : Stmt) : Prop :=
    match s with
    | SDone | SFail => True
    | SRead _ s | SPut _ _ s | SEff _ s | SProv _ _ s | SSpawn _ s | SOn _ s => Core s
    | SIf _ a b | SSeq a b => Core a /\ Core b
    | SLoop _ _ b => Core b
    | STry _ _ | SPar _ | SAwait _ _ => False
    end.

  (** The keys a path to [PDone] provides, in order. *)
  Inductive DonePath : Prog -> list K -> Prop :=
  | dp_done : DonePath PDone []
  | dp_op k a κ o l : DonePath (κ o) l -> DonePath (POp k a κ) l
  | dp_prov k s P l : DonePath P l -> DonePath (PProvide k s P) (k :: l)
  | dp_spawn c P l : DonePath P l -> DonePath (PSpawn c P) l.

  (** ** Soundness of the analysis *)
  Lemma outs_sound s : Core s -> forall env Kp l X σ, In σ X -> DonePath (tr env s Kp) l ->
    exists l1 l2, l = l1 ++ l2 /\ In (addl σ l1) (outs s X) /\ DonePath Kp l2.
  Proof.
    induction s as [| |r s IH|k e s IH|e s IH|k e s IH|c s IH|h IHh s IH|e a IHa b IHb|a IHa b IHb
                   |e n body IH|a IHa b IHb|bs|k s IH]; cbn [Core]; intros Hc env Kp l X σ Hσ D.
    - exists [], l; repeat split; assumption.
    - inversion D.
    - destruct r as [k|k|e|b]; cbn [tr outs] in D |- *.
      + inversion D; subst. exact (IH Hc _ _ _ X σ Hσ H3).
      + destruct (present I k).
        * inversion D; subst. exact (IH Hc _ _ _ X σ Hσ H3).
        * exact (IH Hc _ _ _ X σ Hσ D).
      + inversion D; subst. destruct (decw I o) as [v|]; [exact (IH Hc _ _ _ X σ Hσ H3) | inversion H3].
      + exact (IH Hc _ _ _ X σ Hσ D).
    - cbn [tr] in D; inversion D; subst. exact (IH Hc _ _ _ X σ Hσ H3).
    - exact (IH Hc _ _ _ X σ Hσ D).
    - cbn [tr] in D; inversion D; subst.
      destruct (IH Hc env Kp l0 (dd (map (incr prv k) X)) (incr prv k σ)) as (l1 & l2 & -> & Hin & D2).
      + apply dd_in, in_map, Hσ.
      + exact H3.
      + exists (k :: l1), l2; repeat split; [exact Hin | exact D2].
    - cbn [tr] in D; inversion D; subst. exact (IH Hc _ _ _ X σ Hσ H2).
    - exact (IH Hc _ _ _ X σ Hσ D).
    - destruct Hc as [Ha Hb]; cbn [tr] in D; cbn [outs].
      destruct (evb I e env).
      + destruct (IHa Ha _ _ _ X σ Hσ D) as (l1 & l2 & -> & Hin & D2).
        exists l1, l2; repeat split; [apply dd_in, in_or_app; left; exact Hin | exact D2].
      + destruct (IHb Hb _ _ _ X σ Hσ D) as (l1 & l2 & -> & Hin & D2).
        exists l1, l2; repeat split; [apply dd_in, in_or_app; right; exact Hin | exact D2].
    - destruct Hc as [Ha Hb]; cbn [tr] in D; cbn [outs].
      destruct (IHa Ha env _ l X σ Hσ D) as (l1 & lr & -> & Hin & D1).
      destruct (IHb Hb env Kp lr _ _ Hin D1) as (l1' & l2 & -> & Hin' & D2).
      exists (l1 ++ l1'), l2; repeat split.
      + apply app_assoc.
      + unfold addl in *; rewrite fold_left_app; exact Hin'.
      + exact D2.
    - cbn [tr] in D; cbn [outs].
      destruct (evl I e env) as [vs|]; [|inversion D].
      destruct (Nat.leb_spec (length vs) n) as [Hle|]; [|inversion D].
      assert (G : forall vs X σ l, In σ X -> DonePath (fold_right (fun v acc => tr (v :: env) body acc) Kp vs) l ->
                exists l1 l2, l = l1 ++ l2 /\ In (addl σ l1) (Nat.iter (length vs) (step1 (outs body)) X) /\
                              DonePath Kp l2).
      { clear vs Hle D X σ Hσ l; intros vs; induction vs as [|v vs IHv]; intros X σ l Hσ D; cbn [fold_right] in D.
        - exists [], l; repeat split; assumption.
        - destruct (IH Hc (v :: env) _ l X σ Hσ D) as (la & lr & -> & Hin & D1).
          assert (Hin1 : In (addl σ la) (step1 (outs body) X))
            by (unfold step1; apply dd_in, in_or_app; right; exact Hin).
          destruct (IHv _ _ _ Hin1 D1) as (lb & l2 & -> & Hin2 & D2).
          exists (la ++ lb), l2; repeat split.
          + apply app_assoc.
          + unfold addl in *; rewrite fold_left_app.
            cbn [length]; rewrite Nat.iter_succ_r; exact Hin2.
          + exact D2. }
      destruct (G vs X σ l Hσ D) as (l1 & l2 & -> & Hin & D2).
      exists l1, l2; repeat split; [exact (iter_mono _ _ _ _ _ Hle Hin) | exact D2].
    - contradiction.
    - contradiction.
    - contradiction.
  Qed.

  (** ** The theorem *)
  Lemma existsb_false_in {A} (f : A -> bool) l x : existsb f l = false -> In x l -> f x = false.
  Proof.
    intros H Hx; destruct (f x) eqn:Fx; [|reflexivity].
    assert (existsb f l = true) by (apply existsb_exists; exists x; auto); congruence.
  Qed.

  Theorem i1_sound s : Core s -> i1_errors s = [] ->
    forall env l, DonePath (tr env s PDone) l -> forall k, In k prv -> count_occ K_eq_dec l k = 1.
  Proof.
    intros Hc He env l D k Hk.
    destruct (outs_sound s Hc env PDone l [zeros] zeros (or_introl eq_refl) D) as (l1 & l2 & -> & Hin & D2).
    inversion D2; subst; rewrite app_nil_r in *.
    assert (Hz : length zeros = length prv) by (unfold zeros; apply repeat_length).
    pose proof (cnt_addl zeros l1 k Hz Hk ltac:(rewrite cnt_zeros; lia)) as Cn.
    rewrite cnt_zeros in Cn; cbn [Nat.add] in Cn.
    unfold i1_errors in He.
    assert (Hn : (if existsb (fun σ => Nat.eqb (cnt prv σ k) 0) (outs s [zeros]) then [(k, false)] else []) ++
                 (if existsb (fun σ => Nat.leb 2 (cnt prv σ k)) (outs s [zeros]) then [(k, true)] else []) = []).
    { apply in_split in Hk as (p1 & p2 & Ep); rewrite Ep, flat_map_app in He; cbn [flat_map] in He.
      apply app_eq_nil in He as [_ He]; apply app_eq_nil in He as [He _]; rewrite <- Ep in He; exact He. }
    apply app_eq_nil in Hn as [H0 H2].
    destruct (existsb (fun σ => Nat.eqb (cnt prv σ k) 0) (outs s [zeros])) eqn:E0; [discriminate|].
    destruct (existsb (fun σ => Nat.leb 2 (cnt prv σ k)) (outs s [zeros])) eqn:E2; [discriminate|].
    assert (N0 := existsb_false_in _ _ _ E0 Hin).
    assert (N2 := existsb_false_in _ _ _ E2 Hin).
    cbv beta in N0, N2; rewrite Cn in N0, N2.
    apply Nat.eqb_neq in N0; apply Nat.leb_gt in N2; lia.
  Qed.

  (** Exactly once on each path to [PDone] gives [AllDoneProv]: for a
      component whose body is [tr env s PDone] and whose provides are
      [prv], [TotF] (Ext/Rewind.v) and its part of [TotalProv]. *)
  Lemma adp_of_paths k P : (forall l, DonePath P l -> In k l) -> AllDoneProv Σ k P.
  Proof.
    induction P as [| |k' a κ IH|k' st P IH|c P IH]; intros H.
    - exfalso; exact (H [] dp_done).
    - apply adp_fail.
    - apply adp_op; intros o; apply IH; intros l D; exact (H l (dp_op _ _ _ o l D)).
    - destruct (K_eq_dec k' k) as [->|Hne]; [apply adp_here|].
      apply adp_prov, IH; intros l D.
      destruct (H _ (dp_prov k' st P l D)) as [E'|Hin]; [congruence | exact Hin].
    - apply adp_spawn, IH; intros l D; exact (H l (dp_spawn c P l D)).
  Qed.

  Theorem i1_adp s : Core s -> i1_errors s = [] -> forall env k, In k prv -> AllDoneProv Σ k (tr env s PDone).
  Proof.
    intros Hc He env k Hk; apply adp_of_paths; intros l D.
    pose proof (i1_sound s Hc He env l D k Hk) as C1.
    apply (count_occ_In K_eq_dec); lia.
  Qed.
End ProvLinear.

