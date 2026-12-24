(** * Guarded contributions (docs/extensions/CONTRIB.md, on top of stages E6a-E6c)

    A contribution may carry a predicate: "this route exists only if some
    tool is contributed", "this middleware runs unless an override is
    there". The predicate is data, a function of the value like [prio]
    ([guard : V -> Guard]), and it speaks about the same multiset that
    resolution reads: [GHas x] holds for an entry [e] iff some live entry
    is visible to [etag e] under [x]. The table is [resolve ∘ effective]:
    first the multiset decides which of its own entries are in effect,
    then resolution, chains and conflict parties run on those entries as
    before ([gresolve], [gchain], [gparties]).

    - Order independence survives: [effective s] is a filter of [s] by a
      predicate that depends on [s] only up to [Permutation], so
      [gresolve_perm], [gchain_perm], [gparties_perm] hold as their
      unguarded counterparts do.
    - Guards that are all [GTrue] change nothing ([gresolve_true],
      [gchain_true]).
    - Positive guards (no [GNot]) are monotone: [effective s] is the least
      fixpoint of [T_s E := filter (holds E) s] ([pos_effective_fix],
      [pos_effective_least]), and adding contributions never retracts an
      effective one ([pos_effective_mono]).
    - Negation is where order independence could be lost by other means:
      [A] unless [b], [B] unless [a] has two fixpoints and no least one
      ([neg_two_fixpoints]). Picking one would mean picking by arrival
      order. So negation is stratified, as in Datalog, but the
      stratification is computed from the live multiset, not declared:
      the nodes are [(name, tag-if-private)], an entry's guard gives edges
      from its node to the nodes of its atoms, and [rank] is the greatest
      number of negative edges on a path, capped. A node whose rank hits
      the cap is bad. That a bad node lies on, or depends on, a cycle
      through a negation is the intended reading, not a theorem; what is
      proved is the other direction (below). Strata are
      evaluated bottom up, positive fixpoint within each, and every entry
      at a good node is effective iff its guard holds in the result
      ([effective_sound]). Whenever some stratification exists, the
      computed one finds no bad node ([stratified_no_bad]).
    - A bad node is a value, not a failure: a read of it returns
      [GUnstrat], just as a collision returns [RConflict]. Contributions
      never fail, and a contribution that closes a negative cycle makes the
      reads of the nodes on it [GUnstrat] until one side goes away.
    - At the service level ([GContrib]) only [Read] changes, and the
      hypotheses of [ContribConf.v] carry over with the permutation lemma
      ([gcontrib_well_behaved], [gcontrib_hyps]). Recovery holds under
      [contrib_meet] itself, through [RecoveryAfter] ([rsvc_recovery],
      [gcontrib_recovery]): two fibers may contribute the same entry. The
      wider [ContribConf.vmeet] does not carry over: a guard, or a general
      [rd], may look at entries the read does not see. *)

From Stdlib Require Import RelationClasses List PeanoNat Bool Permutation Lia.
From Cordis Require Import Prelude Service ServiceSeq Calculus Recovery Compose
  Confluence SpawnConf Dynamic Summary RecoveryAfter Listeners Contrib ContribConf ContribOrder.
Import ListNotations.

Inductive Guard (Name : Type) : Type :=
| GTrue
| GHas (x : Name)
| GNot (g : Guard Name)
| GAnd (g h : Guard Name)
| GOr (g h : Guard Name).
Arguments GTrue {Name}.
Arguments GHas {Name} x.
Arguments GNot {Name} g.
Arguments GAnd {Name} g h.
Arguments GOr {Name} g h.

Inductive GRes (Tag V : Type) : Type :=
| GOk (r : Res Tag V)
| GUnstrat.
Arguments GOk {Tag V} r.
Arguments GUnstrat {Tag V}.

(** Guards without negation. *)
Fixpoint Pos {Name} (g : Guard Name) : Prop :=
  match g with
  | GNot _ => False
  | GAnd g h | GOr g h => Pos g /\ Pos h
  | _ => True
  end.

(** ** Generic list facts *)
Section ListFacts.
  Context {A : Type}.

  Lemma filter_len_le (P Q : A -> bool) l :
    (forall e, In e l -> P e = true -> Q e = true) ->
    length (filter P l) <= length (filter Q l).
  Proof.
    induction l as [|a l IH]; intros H; unfold list_sum in *; cbn; [lia|].
    assert (IH' := IH (fun e I => H e (or_intror I))).
    destruct (P a) eqn:Pa; [rewrite (H a (or_introl eq_refl) Pa); cbn; lia|].
    destruct (Q a); cbn; lia.
  Qed.

  Lemma filter_len_lt (P Q : A -> bool) l e :
    (forall e, In e l -> P e = true -> Q e = true) ->
    In e l -> P e = false -> Q e = true ->
    length (filter P l) < length (filter Q l).
  Proof.
    induction l as [|a l IH]; intros H I Pe Qe; [destruct I|]; cbn.
    assert (H' : forall e, In e l -> P e = true -> Q e = true) by (intros y Iy; exact (H y (or_intror Iy))).
    destruct I as [<-|I].
    - rewrite Pe, Qe; cbn; pose proof (filter_len_le P Q l H'); lia.
    - pose proof (IH H' I Pe Qe).
      destruct (P a) eqn:Pa; [rewrite (H a (or_introl eq_refl) Pa); cbn; lia|].
      destruct (Q a); cbn; lia.
  Qed.

  Lemma filter_all (f : A -> bool) l : (forall x, In x l -> f x = true) -> filter f l = l.
  Proof.
    induction l as [|a l IH]; intros H; cbn; [reflexivity|].
    rewrite (H a (or_introl eq_refl)), IH; [reflexivity | intros x I; exact (H x (or_intror I))].
  Qed.

  Lemma sum_le_pt (f g : A -> nat) l :
    (forall x, In x l -> f x <= g x) -> list_sum (map f l) <= list_sum (map g l).
  Proof.
    induction l as [|a l IH]; intros H; unfold list_sum in *; cbn; [lia|].
    pose proof (H a (or_introl eq_refl)); pose proof (IH (fun x I => H x (or_intror I))); lia.
  Qed.

  Lemma sum_lt_pt (f g : A -> nat) l x :
    (forall x, In x l -> f x <= g x) -> In x l -> f x < g x ->
    list_sum (map f l) < list_sum (map g l).
  Proof.
    induction l as [|a l IH]; intros H I Lt; [destruct I|]; unfold list_sum in *; cbn.
    assert (H' : forall x, In x l -> f x <= g x) by (intros y Iy; exact (H y (or_intror Iy))).
    destruct I as [<-|I].
    - pose proof (sum_le_pt f g l H'); unfold list_sum in *; lia.
    - pose proof (IH H' I Lt); pose proof (H a (or_introl eq_refl)); lia.
  Qed.

  Lemma sum_bound (f : A -> nat) c l :
    (forall x, In x l -> f x <= c) -> list_sum (map f l) <= length l * c.
  Proof.
    induction l as [|a l IH]; intros H; unfold list_sum in *; cbn; [lia|].
    pose proof (H a (or_introl eq_refl)); pose proof (IH (fun x I => H x (or_intror I))); lia.
  Qed.

  Lemma in_list_max k l : In k l -> k <= list_max l.
  Proof.
    intros I; apply (proj1 (Forall_forall _ _) (proj1 (list_max_le l (list_max l)) (le_n _))), I.
  Qed.

  Lemma forallb_false (f : A -> bool) l : forallb f l = false -> exists x, In x l /\ f x = false.
  Proof.
    induction l as [|a l IH]; cbn; [discriminate|].
    destruct (f a) eqn:Fa; cbn; [intros H; destruct (IH H) as (x & I & F); exists x; auto|].
    intros _; exists a; auto.
  Qed.

  (** Same members. *)
  Definition seq (E E' : list A) : Prop := forall e, In e E <-> In e E'.

  Lemma perm_seq E E' : Permutation E E' -> seq E E'.
  Proof. intros P e; split; [apply Permutation_in, P | apply Permutation_in, Permutation_sym, P]. Qed.
End ListFacts.

(** ** A contribution key with any order-independent read

    [Contrib] with [Read] returning [rd s q x] for an arbitrary [rd] that
    respects [Permutation]. The proofs are those of [Contrib.v] and
    [ContribConf.v], which only use [resolve_perm] for reads; [GContrib]
    below is the instance [rd := gresolve]. *)
Section ReadSvc.
  Context (Tag Name V : Type).
  Context (tag_eq_dec : forall x y : Tag, {x = y} + {x <> y}).
  Context (name_eq_dec : forall x y : Name, {x = y} + {x <> y}).
  Context (v_eq_dec : forall x y : V, {x = y} + {x <> y}).
  Context (R : Type) (rd : list (Entry Tag Name V) -> Tag -> Name -> R).
  Hypothesis rd_perm : forall s s' q x, Permutation s s' -> rd s q x = rd s' q x.

  Local Notation Entry := (Entry Tag Name V).
  Local Notation edec := (entry_eq_dec Tag Name V tag_eq_dec name_eq_dec v_eq_dec).
  Local Notation rf := (remove_first Entry edec).

  Definition rrun (a : COp Tag Name V) (_ : Tok) (s : list Entry)
    : option (list Entry * (list Entry -> list Entry) * option R) :=
    match a with
    | Contribute e => Some (e :: s, rf e, None)
    | Read q x => Some (s, fun s' => s', Some (rd s q x))
    end.

  Definition RSvc : Service := {|
    St := list Entry; st_eq := @Permutation Entry;
    st_eq_equiv := Permutation_Equivalence Entry;
    Op := COp Tag Name V; Out := option R; run := rrun
  |}.

  (** The relation of [ContribConf.v]: no contribution beside a read. *)
  Definition rmeet (a b : Op RSvc) : Prop :=
    match a, b with
    | Contribute _, Read _ _ | Read _ _, Contribute _ => False
    | _, _ => True
    end.

  Theorem rsvc_well_behaved a t : WellBehaved (Σ := RSvc) a t.
  Proof.
    split.
    - intros s s' g o; destruct a as [e|q x]; cbn; intros [= <- <- _];
        [rewrite rf_head; reflexivity | reflexivity].
    - intros s1 s2 P; destruct a as [e|q x]; cbn.
      + split; [apply perm_skip; exact P | split; [intros y; reflexivity | reflexivity]].
      + split; [exact P | split; [intros y; reflexivity | rewrite (rd_perm _ _ q x P); reflexivity]].
    - intros s s' g o; destruct a as [e|q x]; cbn; intros [= _ <- _] y z P;
        [exact (rf_respects _ edec e y z P) | exact P].
  Qed.

  Lemma rsvc_inverse_uniform : UniformInv RSvc.
  Proof. intros a t s1 s2 s1' s2' g1 g2 o1 o2; destruct a; cbn; intros [= _ <- _] [= _ <- _] y; reflexivity. Qed.

  Lemma rsvc_token_irrelevant : TokIrr RSvc.
  Proof. intros a t t' s; destruct a; cbn; split; reflexivity. Qed.

  Lemma rsvc_after_in (Good : Op RSvc -> Prop) e ta x :
    After (Σ := RSvc) Good (Contribute e) ta x -> In e x.
  Proof.
    intros H; induction H as [x x' g o Hr|w b tb w' h o Hw IH Gb Ht Hr].
    - cbn in Hr; injection Hr as <- _ _; left; reflexivity.
    - destruct b as [e'|q y]; cbn in Hr; injection Hr as <- _ _; [right|]; exact IH.
  Qed.

  Lemma rsvc_inv_contribute e t g : yields (Σ := RSvc) (Contribute e) t g -> g = rf e.
  Proof. intros (s & s' & o & H); cbn in H; injection H as _ <- _; reflexivity. Qed.

  Lemma rsvc_inv_read q x t g : yields (Σ := RSvc) (Read q x) t g -> g = fun s => s.
  Proof. intros (s & s' & o & H); cbn in H; injection H as _ <- _; reflexivity. Qed.

  Lemma rsvc_revert_after : RevAfter RSvc rmeet.
  Proof.
    intros a b ta tb g Hab _ Hy x Hx.
    destruct a as [e|q y].
    - rewrite (rsvc_inv_contribute e ta g Hy).
      destruct b as [e'|q y]; cbn in Hab; [|contradiction].
      pose proof (rsvc_after_in _ e ta x Hx) as Hin; cbn.
      split; [symmetry; exact (rf_cons_in _ edec e e' x Hin) | split; [intros z; reflexivity | reflexivity]].
    - rewrite (rsvc_inv_read q y ta g Hy).
      destruct b as [e'|q' y']; cbn; (split; [reflexivity | split; [intros z; reflexivity | reflexivity]]).
  Qed.

  Lemma rsvc_com : ComG RSvc rmeet.
  Proof.
    intros a b ta tb Hab _.
    destruct a as [e|q x], b as [e'|q' x']; cbn in Hab; try contradiction; intros s; cbn.
    - split; [apply perm_swap | split; reflexivity].
    - split; [reflexivity | split; reflexivity].
  Qed.

  Theorem rsvc_hyps : ConfHyps RSvc rmeet.
  Proof.
    split; [exact rsvc_well_behaved | exact rsvc_inverse_uniform | exact rsvc_token_irrelevant
           | exact rsvc_revert_after | exact rsvc_com].
  Qed.

  (** Revertible tier, with distinct entries as in [ContribConf.v] (not
      needed by [rsvc_recovery]). *)
  Definition rrev (a b : Op RSvc) : Prop :=
    match a, b with
    | Contribute e, Contribute e' => e <> e'
    | Contribute _, Read _ _ | Read _ _, Contribute _ => False
    | _, _ => True
    end.

  Theorem rsvc_revertible : Revertible RSvc rrev.
  Proof.
    split; [exact rsvc_well_behaved|].
    intros a b ta tb Hab _ g Hy.
    destruct a as [e|q y].
    - rewrite (rsvc_inv_contribute e ta g Hy).
      destruct b as [e'|q y]; cbn in Hab; [|contradiction].
      split.
      + intros x; cbn [run RSvc rrun shifted].
        rewrite (rf_skip Tag Name V tag_eq_dec name_eq_dec v_eq_dec e' e x (fun E => Hab (eq_sym E))).
        split; [reflexivity | split; [intros z; reflexivity | reflexivity]].
      + intros h x Hh; rewrite (rsvc_inv_contribute e' tb h Hh); cbn.
        rewrite rf_comm; reflexivity.
    - rewrite (rsvc_inv_read q y ta g Hy); split.
      + intros x; destruct b as [e'|q' y']; cbn;
          (split; [reflexivity | split; [intros z; reflexivity | reflexivity]]).
      + intros h x _; reflexivity.
  Qed.

  Section Cover.
    Context {K : Type} {C : Type} (prog : C -> @Component K RSvc C).

  End Cover.

  (** Through the summary theorem, as [contrib_confluence]. *)
  Section Summaries.
    Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
    Context {C : Type} (prog : C -> @Component K RSvc C).

    Theorem rsvc_confluence rank ins (γ1 γ2 : @State K RSvc C) rs1 rs2 :
      Covers RSvc prog rmeet -> RankInc RSvc prog rank ->
      DRun K_eq_dec RSvc prog (@init K RSvc C) [] ins γ1 rs1 ->
      DRun K_eq_dec RSvc prog (@init K RSvc C) [] ins γ2 rs2 ->
      quiet K_eq_dec RSvc prog γ1 -> quiet K_eq_dec RSvc prog γ2 -> NoFailed RSvc γ1 -> NoFailed RSvc γ2 ->
      forall k b1 b2, binds RSvc γ1 k = Some b1 -> binds RSvc γ2 k = Some b2 ->
        forall q x, rd (bst RSvc b1) q x = rd (bst RSvc b2) q x.
    Proof.
      intros HG HO R1 R2 Q1 Q2 N1 N2 k b1 b2 H1 H2 q x.
      pose proof (summary_confluence K_eq_dec RSvc prog rmeet rank ins γ1 γ2 rs1 rs2
                    (confhyps_u RSvc prog _ rsvc_hyps) HG HO R1 R2 Q1 Q2 N1 N2) as A.
      apply rd_perm.
      destruct A as (_ & _ & _ & _ & _ & _ & _ & _ & St); exact (St k b1 b2 H1 H2).
    Qed.

    (** Recovery under [rmeet], through [RecoveryAfter]: contributions
        never fail, so [RevAfter] is enough. *)
    Theorem rsvc_recovery n ls (γ : @State K RSvc C) σ :
      Covers RSvc prog rmeet ->
      shadow_run K_eq_dec RSvc prog n (@init K RSvc C) ls (fun _ => None) = Some (γ, σ) ->
      match fibers RSvc γ n with Some f => is_installed RSvc (life RSvc f) = false | None => True end ->
      forall k, match binds RSvc γ k, σ k with
                | Some b, Some s => forall q x, rd (bst RSvc b) q x = rd s q x
                | None, None => True
                | _, _ => False
                end.
    Proof.
      intros HG HS Hn k.
      pose proof (summary_recovery_after K_eq_dec RSvc prog rmeet n ls γ σ
                    (fun a t _ => rsvc_well_behaved a t)
                    (fun a t s1 s2 s1' s2' g1 g2 o1 o2 _ => rsvc_inverse_uniform a t s1 s2 s1' s2' g1 g2 o1 o2)
                    (revafter_full_total _ _ rsvc_revert_after
                       (fun a t s => match a with Contribute e => ltac:(discriminate) | Read q x => ltac:(discriminate) end))
                    HG HS Hn k) as H.
      destruct (binds RSvc γ k), (σ k); try exact H.
      intros q x; apply rd_perm; exact H.
    Qed.
  End Summaries.
End ReadSvc.

Section Guarded.
  Context (Tag Name V : Type).
  Context (tag_eq_dec : forall x y : Tag, {x = y} + {x <> y}).
  Context (name_eq_dec : forall x y : Name, {x = y} + {x <> y}).
  Context (v_eq_dec : forall x y : V, {x = y} + {x <> y}).
  Context (public : Name -> bool) (prio : V -> nat) (guard : V -> Guard Name).

  Local Notation Entry := (Entry Tag Name V).
  Local Notation etag := (etag Tag Name V).
  Local Notation ename := (ename Tag Name V).
  Local Notation eval := (eval Tag Name V).
  Local Notation edec := (entry_eq_dec Tag Name V tag_eq_dec name_eq_dec v_eq_dec).
  Local Notation visible_to := (visible_to Tag Name V tag_eq_dec name_eq_dec public).
  Local Notation resolve := (resolve Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).
  Local Notation Res := (Res Tag V).
  Local Notation Guard := (Guard Name).

  (** ** Guards *)
  Definition eguard (e : Entry) : Guard := guard (eval e).

  Fixpoint holds (E : list Entry) (t : Tag) (g : Guard) : bool :=
    match g with
    | GTrue => true
    | GHas x => existsb (visible_to t x) E
    | GNot g => negb (holds E t g)
    | GAnd g h => holds E t g && holds E t h
    | GOr g h => holds E t g || holds E t h
    end.

  Definition flip (a : bool * Name) : bool * Name := (negb (fst a), snd a).

  (** Atoms with their polarity, [true] for positive. *)
  Fixpoint atoms (g : Guard) : list (bool * Name) :=
    match g with
    | GTrue => []
    | GHas x => [(true, x)]
    | GNot g => map flip (atoms g)
    | GAnd g h | GOr g h => atoms g ++ atoms h
    end.

  (** ** Nodes *)
  Definition Node : Type := (Name * option Tag)%type.

  Definition node_eq_dec : forall m n : Node, {m = n} + {m <> n}.
  Proof.
    intros [x a] [y b]; destruct (name_eq_dec x y) as [->|N].
    - destruct a as [a|], b as [b|].
      + destruct (tag_eq_dec a b) as [->|N]; [left; reflexivity | right; congruence].
      + right; congruence.
      + right; congruence.
      + left; reflexivity.
    - right; congruence.
  Defined.

  Definition nodeb (m n : Node) : bool := if node_eq_dec m n then true else false.

  Definition node_of_atom (t : Tag) (x : Name) : Node := (x, if public x then None else Some t).
  Definition enode (e : Entry) : Node := node_of_atom (etag e) (ename e).
  Definition anodes (e : Entry) : list Node :=
    map (fun a => node_of_atom (etag e) (snd a)) (atoms (eguard e)).

  Definition nodes (s : list Entry) : list Node :=
    nodup node_eq_dec (map enode s ++ flat_map anodes s).

  (** The rank cap, one more than the number of nodes. *)
  Definition cap (s : list Entry) : nat := S (length (nodes s)).

  Definition dlt (p : bool) : nat := if p then 0 else 1.

  (** ** Ranks *)
  Definition succs (s : list Entry) (r : Node -> nat) (n : Node) : list nat :=
    flat_map (fun e => if nodeb (enode e) n
                       then map (fun a => r (node_of_atom (etag e) (snd a)) + dlt (fst a)) (atoms (eguard e))
                       else []) s.

  Definition rstep (s : list Entry) (r : Node -> nat) (n : Node) : nat :=
    Nat.min (cap s) (list_max (succs s r n)).

  Fixpoint riter (s : list Entry) (k : nat) : Node -> nat :=
    match k with
    | 0 => fun _ => 0
    | S k => rstep s (riter s k)
    end.

  Definition fuel (s : list Entry) : nat := cap s * cap s + 1.

  (** The same iteration on a table, as it is computed. *)
  Fixpoint lookup (tbl : list (Node * nat)) (n : Node) : nat :=
    match tbl with
    | [] => 0
    | (m, k) :: r => if node_eq_dec m n then k else lookup r n
    end.

  (** One step; [N] and [ns] are computed once per step. *)
  Definition tstep_with (N : nat) (ns : list Node) (s : list Entry) (tbl : list (Node * nat))
    : list (Node * nat) :=
    map (fun n => (n, Nat.min N (list_max (succs s (lookup tbl) n)))) ns.

  Definition tstep (s : list Entry) (tbl : list (Node * nat)) : list (Node * nat) :=
    tstep_with (cap s) (nodes s) s tbl.

  (** Iterate at most [k] more times, stopping when nothing changes. *)
  Fixpoint tconv (s : list Entry) (k : nat) (tbl : list (Node * nat)) : list (Node * nat) :=
    match k with
    | 0 => tbl
    | S k =>
        let t' := tstep s tbl in
        if list_eq_dec Nat.eq_dec (map snd t') (map snd tbl) then tbl else tconv s k t'
    end.

  (** [tstep s []] is [r_1]; [rank_riter] shows the result is [r_fuel]. *)
  Definition rank_tbl (s : list Entry) : list (Node * nat) := tconv s (fuel s) (tstep s []).
  Definition rank (s : list Entry) (n : Node) : nat := lookup (rank_tbl s) n.
  Definition bad (s : list Entry) (n : Node) : bool := Nat.eqb (rank s n) (cap s).

  (** ** Effective entries *)
  Definition memb (e : Entry) (E : list Entry) : bool := if in_dec edec e E then true else false.

  (** Stratum [k]: an entry at a good node of rank [k] whose guard holds. *)
  Definition ck (r : Node -> nat) (N k : nat) (E : list Entry) (e : Entry) : bool :=
    negb (Nat.eqb (r (enode e)) N) && Nat.eqb (r (enode e)) k && holds E (etag e) (eguard e).

  Definition sstep (s : list Entry) (c : list Entry -> Entry -> bool) (E : list Entry) : list Entry :=
    filter (fun e => memb e E || c E e) s.

  Fixpoint siter (s : list Entry) (c : list Entry -> Entry -> bool) (n : nat) (E : list Entry) : list Entry :=
    match n with
    | 0 => E
    | S n => sstep s c (siter s c n E)
    end.

  Fixpoint strata (s : list Entry) (r : Node -> nat) (N k : nat) : list Entry :=
    match k with
    | 0 => []
    | S k => siter s (ck r N k) (S (length s)) (strata s r N k)
    end.

  Definition eff_tbl (s : list Entry) (tbl : list (Node * nat)) (N : nat) : list Entry :=
    strata s (lookup tbl) N N.

  Definition effective (s : list Entry) : list Entry := eff_tbl s (rank_tbl s) (cap s).

  (** ** Derivations *)
  Definition gresolve (s : list Entry) (q : Tag) (x : Name) : GRes Tag V :=
    if bad s (node_of_atom q x) then GUnstrat else GOk (resolve (effective s) q x).

  (** The pre-fixpoints and fixpoints of [T_s E := filter (holds E) s]. *)
  Definition PreFix (s E : list Entry) : Prop :=
    forall e, In e s -> holds E (etag e) (eguard e) = true -> In e E.
  Definition IsFix (s E : list Entry) : Prop :=
    forall e, In e E <-> In e s /\ holds E (etag e) (eguard e) = true.

  (** ** Basic facts *)
  Lemma nodeb_spec m n : nodeb m n = true <-> m = n.
  Proof. unfold nodeb; destruct (node_eq_dec m n); split; congruence. Qed.

  Lemma memb_In e E : memb e E = true <-> In e E.
  Proof. unfold memb; destruct (in_dec edec e E); split; congruence || tauto. Qed.

  Lemma memb_seq e E E' : seq E E' -> memb e E = memb e E'.
  Proof.
    intros H; destruct (memb e E) eqn:M1, (memb e E') eqn:M2; try reflexivity.
    - apply memb_In, H, memb_In in M1; congruence.
    - apply memb_In, H, memb_In in M2; congruence.
  Qed.

  (** A read of [x] by [t] sees exactly the entries at [node_of_atom t x]. *)
  Lemma visible_node t x e : visible_to t x e = nodeb (enode e) (node_of_atom t x).
  Proof.
    unfold visible_to, neqb, teqb.
    destruct (nodeb (enode e) (node_of_atom t x)) eqn:Nb.
    - apply nodeb_spec in Nb; unfold enode, node_of_atom in Nb.
      injection Nb as Ex Et; subst x.
      destruct (name_eq_dec (ename e) (ename e)) as [_|C]; [|contradiction]; cbn.
      destruct (public (ename e)) eqn:P; [reflexivity|].
      injection Et as Et; destruct (tag_eq_dec (etag e) t); [reflexivity | contradiction].
    - assert (Nb' : enode e <> node_of_atom t x) by (intros H; rewrite <- nodeb_spec in H; congruence).
      destruct (name_eq_dec (ename e) x) as [<-|N]; cbn; [|reflexivity].
      destruct (public (ename e)) eqn:P; cbn.
      + exfalso; apply Nb'; unfold enode, node_of_atom; rewrite P; reflexivity.
      + destruct (tag_eq_dec (etag e) t) as [E|]; [exfalso; apply Nb'; unfold enode, node_of_atom; rewrite P, E; reflexivity | reflexivity].
  Qed.

  Lemma in_flip p x l : In (p, x) (map flip l) <-> In (negb p, x) l.
  Proof.
    rewrite in_map_iff; split.
    - intros ([q y] & E & I); unfold flip in E; cbn in E; injection E as <- <-.
      rewrite negb_involutive; exact I.
    - intros I; exists (negb p, x); split; [unfold flip; cbn; rewrite negb_involutive; reflexivity | exact I].
  Qed.

  (** Polarity-aware monotonicity of [holds]. *)
  Lemma holds_mono t g : forall E E',
    (forall x, In (true, x) (atoms g) -> forall e', enode e' = node_of_atom t x -> In e' E -> In e' E') ->
    (forall x, In (false, x) (atoms g) -> forall e', enode e' = node_of_atom t x -> In e' E' -> In e' E) ->
    holds E t g = true -> holds E' t g = true.
  Proof.
    induction g as [|x|g IH|g IHg h IHh|g IHg h IHh]; intros E E' Hp Hn; cbn.
    - tauto.
    - intros H; apply existsb_exists in H; destruct H as (e' & I & Hv).
      apply existsb_exists; exists e'; split; [|exact Hv].
      rewrite visible_node in Hv; apply nodeb_spec in Hv.
      exact (Hp x (or_introl eq_refl) e' Hv I).
    - intros H; apply negb_true_iff in H; apply negb_true_iff.
      destruct (holds E' t g) eqn:H'; [|reflexivity].
      rewrite <- H; symmetry; apply (IH E' E); [| |exact H'].
      + intros x I; apply Hn; cbn; apply in_flip; exact I.
      + intros x I; apply Hp; cbn; apply in_flip; exact I.
    - intros H; apply andb_true_iff in H; apply andb_true_iff; split;
        [apply (IHg E) | apply (IHh E)]; try tauto;
        intros x I; first [apply Hp | apply Hn]; cbn; apply in_or_app; tauto.
    - intros H; apply orb_true_iff in H; apply orb_true_iff;
        (destruct H as [H|H]; [left; apply (IHg E) | right; apply (IHh E)]); try exact H;
        intros x I; first [apply Hp | apply Hn]; cbn; apply in_or_app; tauto.
  Qed.

  (** [holds] reads only the entries at the nodes of its atoms. *)
  Lemma holds_local t g E E' :
    (forall p x, In (p, x) (atoms g) -> forall e', enode e' = node_of_atom t x -> (In e' E <-> In e' E')) ->
    holds E t g = holds E' t g.
  Proof.
    intros H.
    destruct (holds E t g) eqn:H1, (holds E' t g) eqn:H2; try reflexivity.
    - rewrite <- H2; symmetry; apply (holds_mono t g E E'); [| |exact H1];
        intros x I e' En; apply (H _ x I e' En).
    - rewrite <- H1; apply (holds_mono t g E' E); [| |exact H2];
        intros x I e' En; apply (H _ x I e' En).
  Qed.

  Lemma holds_seq t g E E' : seq E E' -> holds E t g = holds E' t g.
  Proof. intros S; apply holds_local; intros p x _ e' _; apply S. Qed.

  Lemma pos_atoms g p x : Pos g -> In (p, x) (atoms g) -> p = true.
  Proof.
    induction g as [|y|g IH|g IHg h IHh|g IHg h IHh]; cbn; try tauto.
    - intros _ [E|[]]; injection E as <- _; reflexivity.
    - intros [Pg Ph] I; apply in_app_or in I; destruct I; auto.
    - intros [Pg Ph] I; apply in_app_or in I; destruct I; auto.
  Qed.

  (** ** Ranks *)
  Lemma nodes_In s n : In n (nodes s) <-> In n (map enode s ++ flat_map anodes s).
  Proof. apply nodup_In. Qed.

  Lemma enode_nodes s e : In e s -> In (enode e) (nodes s).
  Proof. intros I; apply nodes_In, in_or_app; left; apply in_map, I. Qed.

  Lemma anode_nodes s e p x :
    In e s -> In (p, x) (atoms (eguard e)) -> In (node_of_atom (etag e) x) (nodes s).
  Proof.
    intros I A; apply nodes_In, in_or_app; right; apply in_flat_map; exists e; split; [exact I|].
    unfold anodes; apply in_map_iff; exists (p, x); split; [reflexivity | exact A].
  Qed.

  Lemma succs_In s r n k :
    In k (succs s r n) <->
    exists e p x, In e s /\ enode e = n /\ In (p, x) (atoms (eguard e)) /\
                  k = r (node_of_atom (etag e) x) + dlt p.
  Proof.
    unfold succs; rewrite in_flat_map; split.
    - intros (e & I & H); destruct (nodeb (enode e) n) eqn:Nb; [|destruct H].
      apply nodeb_spec in Nb; apply in_map_iff in H; destruct H as ([p x] & Ek & A).
      exists e, p, x; cbn in Ek; auto.
    - intros (e & p & x & I & En & A & ->); exists e; split; [exact I|].
      rewrite (proj2 (nodeb_spec _ _) En); apply in_map_iff; exists (p, x); split; [reflexivity | exact A].
  Qed.

  Lemma succs_ext s r r' n : (forall m, r m = r' m) -> succs s r n = succs s r' n.
  Proof.
    intros H; unfold succs; apply flat_map_ext; intros e.
    destruct (nodeb (enode e) n); [|reflexivity].
    apply map_ext; intros a; rewrite H; reflexivity.
  Qed.

  Lemma rstep_ext s r r' n : (forall m, r m = r' m) -> rstep s r n = rstep s r' n.
  Proof. intros H; unfold rstep; rewrite (succs_ext s r r' n H); reflexivity. Qed.

  Lemma succs_out s r n : ~ In n (nodes s) -> succs s r n = [].
  Proof.
    intros N; destruct (succs s r n) as [|k l] eqn:E; [reflexivity|].
    exfalso; assert (I : In k (succs s r n)) by (rewrite E; left; reflexivity).
    apply succs_In in I; destruct I as (e & p & x & I & <- & _); exact (N (enode_nodes s e I)).
  Qed.

  Lemma riter_out s k n : ~ In n (nodes s) -> riter s k n = 0.
  Proof.
    intros N; destruct k; cbn [riter]; [reflexivity|].
    unfold rstep; rewrite succs_out; [apply Nat.min_0_r | exact N].
  Qed.

  Lemma riter_le_cap s k n : riter s k n <= cap s.
  Proof. destruct k; cbn [riter]; [lia | unfold rstep; apply Nat.le_min_l]. Qed.

  Lemma rstep_mono s r r' n : (forall m, r m <= r' m) -> rstep s r n <= rstep s r' n.
  Proof.
    intros H; unfold rstep.
    assert (L : list_max (succs s r n) <= list_max (succs s r' n)).
    { apply list_max_le, Forall_forall; intros k I.
      apply succs_In in I; destruct I as (e & p & x & I & En & A & ->).
      assert (I2 : In (r' (node_of_atom (etag e) x) + dlt p) (succs s r' n))
        by (apply succs_In; exists e, p, x; auto).
      pose proof (in_list_max _ _ I2); specialize (H (node_of_atom (etag e) x)); lia. }
    lia.
  Qed.

  Lemma riter_mono s k n : riter s k n <= riter s (S k) n.
  Proof.
    revert n; induction k as [|k IH]; intros n; [cbn; lia|].
    change (rstep s (riter s k) n <= rstep s (riter s (S k)) n); apply rstep_mono, IH.
  Qed.

  Definition rstable (s : list Entry) (k : nat) : Prop := forall n, riter s (S k) n = riter s k n.

  Lemma rstable_next s k : rstable s k -> rstable s (S k).
  Proof. intros H n; change (rstep s (riter s (S k)) n = rstep s (riter s k) n); apply rstep_ext, H. Qed.

  Definition phi (s : list Entry) (k : nat) : nat := list_sum (map (riter s k) (nodes s)).

  Lemma rconv s k : rstable s k \/ k <= phi s k.
  Proof.
    induction k as [|k IH]; [right; lia|].
    destruct IH as [St|IH]; [left; apply rstable_next, St|].
    destruct (forallb (fun n => Nat.eqb (riter s (S k) n) (riter s k n)) (nodes s)) eqn:B.
    - left; apply rstable_next; intros n.
      destruct (in_dec node_eq_dec n (nodes s)) as [I|N].
      + rewrite forallb_forall in B; apply Nat.eqb_eq, B, I.
      + rewrite !riter_out by exact N; reflexivity.
    - right; destruct (forallb_false _ _ B) as (n & I & D); apply Nat.eqb_neq in D.
      assert (phi s k < phi s (S k)).
      { apply (sum_lt_pt _ _ _ n); [intros m _; apply riter_mono | exact I |].
        pose proof (riter_mono s k n); lia. }
      lia.
  Qed.

  (** The fuel suffices: the iteration has reached its fixpoint. *)
  Lemma rank_stable s : rstable s (fuel s).
  Proof.
    destruct (rconv s (fuel s)) as [H|H]; [exact H|exfalso].
    assert (B : phi s (fuel s) <= length (nodes s) * cap s)
      by (apply sum_bound; intros; apply riter_le_cap).
    unfold fuel, cap in *; nia.
  Qed.

  Lemma lookup_map_in f l m : In m l -> lookup (map (fun n => (n, f n)) l) m = f m.
  Proof.
    induction l as [|a l IH]; intros I; [destruct I|]; cbn.
    destruct (node_eq_dec a m) as [->|N]; [reflexivity|].
    destruct I as [E|I]; [contradiction | exact (IH I)].
  Qed.

  Lemma lookup_map_out f l m : ~ In m l -> lookup (map (fun n => (n, f n)) l) m = 0.
  Proof.
    induction l as [|a l IH]; intros I; cbn; [reflexivity|].
    destruct (node_eq_dec a m) as [->|N]; [exfalso; apply I; left; reflexivity|].
    apply IH; intros J; apply I; right; exact J.
  Qed.

  Lemma tstep_spec s tbl n : lookup (tstep s tbl) n = rstep s (lookup tbl) n.
  Proof.
    unfold tstep, tstep_with; destruct (in_dec node_eq_dec n (nodes s)) as [I|N].
    - rewrite lookup_map_in by exact I; reflexivity.
    - rewrite lookup_map_out by exact N; unfold rstep; rewrite succs_out by exact N.
      symmetry; apply Nat.min_0_r.
  Qed.

  Lemma tstep_keys s tbl : map fst (tstep s tbl) = nodes s.
  Proof. unfold tstep, tstep_with; rewrite map_map; cbn; apply map_id. Qed.

  Lemma pairs_eq (l l' : list (Node * nat)) :
    map fst l = map fst l' -> map snd l = map snd l' -> l = l'.
  Proof.
    revert l'; induction l as [|[a x] l IH]; intros [|[b y] l'] H1 H2; cbn in *; try discriminate;
      [reflexivity|].
    injection H1 as -> H1; injection H2 as -> H2; f_equal; apply IH; assumption.
  Qed.

  (** Once nothing changes, nothing changes again. *)
  Lemma rstable_from s j : rstable s j -> forall m n, riter s (m + j) n = riter s j n.
  Proof.
    intros H m; induction m as [|m IH]; intros n; [reflexivity|].
    change (rstep s (riter s (m + j)) n = riter s j n).
    rewrite (rstep_ext s _ (riter s j) n IH); exact (H n).
  Qed.

  Lemma riter_stable_fuel s j : rstable s j -> forall n, riter s j n = riter s (fuel s) n.
  Proof.
    intros H n.
    rewrite <- (rstable_from s j H (fuel s) n), <- (rstable_from s (fuel s) (rank_stable s) j n).
    rewrite Nat.add_comm; reflexivity.
  Qed.

  Lemma tconv_spec s k : forall i tbl, map fst tbl = nodes s -> (forall n, lookup tbl n = riter s i n) ->
    exists j, (forall n, lookup (tconv s k tbl) n = riter s j n) /\ (rstable s j \/ j = k + i).
  Proof.
    induction k as [|k IH]; intros i tbl K L; cbn [tconv].
    - exists i; split; [exact L | right; reflexivity].
    - destruct (list_eq_dec Nat.eq_dec (map snd (tstep s tbl)) (map snd tbl)) as [E|E].
      + exists i; split; [exact L | left].
        intros n; pose proof (pairs_eq _ _ (eq_trans (tstep_keys s tbl) (eq_sym K)) E) as T.
        change (rstep s (riter s i) n = riter s i n).
        rewrite <- (rstep_ext s (lookup tbl) (riter s i) n L), <- tstep_spec, T; apply L.
      + destruct (IH (S i) (tstep s tbl) (tstep_keys s tbl)) as (j & Hj & Sj).
        { intros n; rewrite tstep_spec; apply rstep_ext, L. }
        exists j; split; [exact Hj|]; destruct Sj as [Sj|Sj]; [left; exact Sj | right; lia].
  Qed.

  (** The computed table, with its early stop, is [r_fuel]. *)
  Lemma rank_riter s n : rank s n = riter s (fuel s) n.
  Proof.
    unfold rank, rank_tbl.
    destruct (tconv_spec s (fuel s) 1 (tstep s []) (tstep_keys s []))
      as (j & Hj & Sj); [intros m; rewrite tstep_spec; reflexivity|].
    rewrite Hj; destruct Sj as [Sj| ->]; [apply riter_stable_fuel, Sj|].
    rewrite Nat.add_comm; exact (rstable_from s (fuel s) (rank_stable s) 1 n).
  Qed.

  Lemma rank_fix s n : rstep s (rank s) n = rank s n.
  Proof.
    rewrite (rstep_ext s (rank s) (riter s (fuel s)) n (rank_riter s)), rank_riter.
    exact (rank_stable s n).
  Qed.

  (** Iterating from [r_0] until nothing changes gives the same ranks. *)
  Theorem rank_until_stable s j : rstable s j -> forall n, riter s j n = rank s n.
  Proof. intros H n; rewrite rank_riter; apply riter_stable_fuel, H. Qed.

  Lemma rank_le_cap s n : rank s n <= cap s.
  Proof. rewrite rank_riter; apply riter_le_cap. Qed.

  (** At a good node, every edge goes to a rank no higher, and a negative
      edge to a strictly lower one. *)
  Lemma good_edge s e p x :
    In e s -> bad s (enode e) = false -> In (p, x) (atoms (eguard e)) ->
    rank s (node_of_atom (etag e) x) + dlt p <= rank s (enode e).
  Proof.
    intros I B A; unfold bad in B; apply Nat.eqb_neq in B.
    pose proof (rank_fix s (enode e)) as F; unfold rstep in F.
    assert (J : In (rank s (node_of_atom (etag e) x) + dlt p) (succs s (rank s) (enode e)))
      by (apply succs_In; exists e, p, x; auto).
    pose proof (in_list_max _ _ J); lia.
  Qed.

  (** ** Completeness of badness: a stratification rules it out *)
  Theorem stratified_no_bad s (f : Node -> nat) :
    (forall e p x, In e s -> In (p, x) (atoms (eguard e)) ->
       if p then f (node_of_atom (etag e) x) <= f (enode e)
       else f (node_of_atom (etag e) x) < f (enode e)) ->
    forall n, bad s n = false.
  Proof.
    intros Hf.
    set (g := fun n => length (filter (fun m => Nat.ltb (f m) (f n)) (nodes s))).
    assert (Gc : forall n, g n < cap s)
      by (intros n; unfold g, cap; pose proof (filter_length_le (fun m => Nat.ltb (f m) (f n)) (nodes s)); lia).
    assert (Ge : forall e p x, In e s -> In (p, x) (atoms (eguard e)) ->
                 g (node_of_atom (etag e) x) + dlt p <= g (enode e)).
    { intros e p x I A; pose proof (Hf e p x I A) as H; unfold g.
      destruct p; cbn [dlt].
      - rewrite Nat.add_0_r; apply filter_len_le; intros m _ L.
        apply Nat.ltb_lt in L; apply Nat.ltb_lt; lia.
      - assert (length (filter (fun m => Nat.ltb (f m) (f (node_of_atom (etag e) x))) (nodes s)) <
                length (filter (fun m => Nat.ltb (f m) (f (enode e))) (nodes s))); [|lia].
        apply (filter_len_lt _ _ _ (node_of_atom (etag e) x)).
        + intros m _ L; apply Nat.ltb_lt in L; apply Nat.ltb_lt; lia.
        + exact (anode_nodes s e false x I A).
        + apply Nat.ltb_irrefl.
        + apply Nat.ltb_lt; exact H. }
    assert (R : forall k n, riter s k n <= g n).
    { induction k as [|k IH]; intros n; cbn [riter]; [lia|].
      unfold rstep.
      assert (list_max (succs s (riter s k) n) <= g n); [|lia].
      apply list_max_le, Forall_forall; intros j J.
      apply succs_In in J; destruct J as (e & p & x & I & <- & A & ->).
      pose proof (IH (node_of_atom (etag e) x)); pose proof (Ge e p x I A); lia. }
    intros n; unfold bad; apply Nat.eqb_neq; rewrite rank_riter.
    pose proof (R (fuel s) n); pose proof (Gc n); lia.
  Qed.

  Corollary stratified_gok s (f : Node -> nat) :
    (forall e p x, In e s -> In (p, x) (atoms (eguard e)) ->
       if p then f (node_of_atom (etag e) x) <= f (enode e)
       else f (node_of_atom (etag e) x) < f (enode e)) ->
    forall q x, gresolve s q x = GOk (resolve (effective s) q x).
  Proof. intros Hf q x; unfold gresolve; rewrite (stratified_no_bad s f Hf); reflexivity. Qed.

  (** Positive guards: no node is bad. *)
  Theorem pos_no_bad s : (forall e, In e s -> Pos (eguard e)) -> forall n, bad s n = false.
  Proof.
    intros H; apply (stratified_no_bad s (fun _ => 0)); intros e p x I A.
    rewrite (pos_atoms _ p x (H e I) A); lia.
  Qed.

  (** ** The iteration within a stratum *)
  Definition CExt (c : list Entry -> Entry -> bool) : Prop :=
    forall E E', seq E E' -> forall e, c E e = c E' e.

  Lemma ck_ext r N k : CExt (ck r N k).
  Proof. intros E E' S e; unfold ck; rewrite (holds_seq _ _ E E' S); reflexivity. Qed.

  Lemma sstep_sub s c E e : In e (sstep s c E) -> In e s.
  Proof. unfold sstep; rewrite filter_In; tauto. Qed.

  Lemma sstep_grow s c E : incl E s -> incl E (sstep s c E).
  Proof.
    intros H e I; unfold sstep; apply filter_In; split; [apply H, I|].
    apply memb_In in I; rewrite I; reflexivity.
  Qed.

  Lemma sstep_ext s c E E' : CExt c -> seq E E' -> sstep s c E = sstep s c E'.
  Proof.
    intros Hc S; unfold sstep; apply filter_ext; intros e.
    rewrite (memb_seq e E E' S), (Hc E E' S); reflexivity.
  Qed.

  Lemma siter_sub s c n E : incl E s -> incl (siter s c n E) s.
  Proof. destruct n; cbn [siter]; [tauto|]; intros _ e; apply sstep_sub. Qed.

  Lemma siter_grow s c n E : incl E s -> incl (siter s c n E) (siter s c (S n) E).
  Proof. intros H; cbn [siter]; apply sstep_grow, siter_sub, H. Qed.

  Lemma siter_mono s c i j E : incl E s -> i <= j -> incl (siter s c i E) (siter s c j E).
  Proof.
    intros H L; induction L as [|j L IH]; [apply incl_refl|].
    exact (incl_tran IH (siter_grow s c j E H)).
  Qed.

  Lemma siter_new s c n E e :
    In e (siter s c n E) -> In e E \/ (In e s /\ exists E', c E' e = true).
  Proof.
    induction n as [|n IH]; cbn [siter]; [tauto|].
    unfold sstep; rewrite filter_In; intros [I H]; apply orb_true_iff in H; destruct H as [H|H].
    - apply memb_In in H; exact (IH H).
    - right; split; [exact I | exists (siter s c n E); exact H].
  Qed.

  Definition meas (s E : list Entry) : nat := length (filter (fun e => memb e E) s).

  (** The fuel suffices here too: [length s + 1] steps reach a fixpoint. *)
  Lemma siter_conv s c E : CExt c -> incl E s ->
    seq (sstep s c (siter s c (S (length s)) E)) (siter s c (S (length s)) E).
  Proof.
    intros Hc HE.
    assert (St : forall n, forallb (fun e => memb e (siter s c n E)) (siter s c (S n) E) = true \/
                           n <= meas s (siter s c n E)).
    { induction n as [|n IH]; [right; lia|].
      destruct (forallb (fun e => memb e (siter s c n E)) (siter s c (S n) E)) eqn:B.
      - left.
        assert (Sq : seq (siter s c (S n) E) (siter s c n E)).
        { intros e; split; [intros I; rewrite forallb_forall in B; apply memb_In, B, I
                           | apply siter_grow, HE]. }
        assert (Eq : siter s c (S (S n)) E = siter s c (S n) E) by exact (sstep_ext s c _ _ Hc Sq).
        rewrite Eq; apply forallb_forall; intros e I; apply memb_In, I.
      - right; destruct IH as [IH|IH]; [congruence|].
        destruct (forallb_false _ _ B) as (e & I & M).
        assert (meas s (siter s c n E) < meas s (siter s c (S n) E)); [|lia].
        apply (filter_len_lt _ _ s e).
        + intros y _ My; apply memb_In, (siter_grow s c n E HE), memb_In, My.
        + exact (siter_sub s c (S n) E HE e I).
        + exact M.
        + apply memb_In, I. }
    destruct (St (S (length s))) as [B|L].
    - intros e; split; [intros I; rewrite forallb_forall in B; apply memb_In, B, I
                       | apply sstep_grow, siter_sub, HE].
    - exfalso; unfold meas in L; pose proof (filter_length_le (fun e => memb e (siter s c (S (length s)) E)) s); lia.
  Qed.

  (** Iterating until no entry is added gives the same members. *)
  Lemma siter_until_stable s c E j : CExt c ->
    seq (sstep s c (siter s c j E)) (siter s c j E) ->
    forall m, seq (siter s c (m + j) E) (siter s c j E).
  Proof.
    intros Hc H m; induction m as [|m IH]; [intros e; reflexivity|].
    change (seq (sstep s c (siter s c (m + j) E)) (siter s c j E)).
    rewrite (sstep_ext s c _ _ Hc IH); exact H.
  Qed.

  (** ** Strata *)
  Lemma strata_in s r N k e :
    In e (strata s r N k) -> In e s /\ r (enode e) <> N /\ r (enode e) < k.
  Proof.
    revert e; induction k as [|k IH]; intros e; cbn [strata]; [intros []|].
    intros I; destruct (siter_new _ _ _ _ _ I) as [H|(Is & E' & H)].
    - destruct (IH e H) as (? & ? & ?); repeat split; auto; lia.
    - unfold ck in H; apply andb_true_iff in H as [H _]; apply andb_true_iff in H as [H1 H2].
      apply negb_true_iff, Nat.eqb_neq in H1; apply Nat.eqb_eq in H2; repeat split; auto; lia.
  Qed.

  Lemma strata_sub s r N k : incl (strata s r N k) s.
  Proof. intros e I; exact (proj1 (strata_in s r N k e I)). Qed.

  Lemma strata_mono s r N k j : k <= j -> incl (strata s r N k) (strata s r N j).
  Proof.
    intros L; induction L as [|j L IH]; [apply incl_refl|].
    refine (incl_tran IH _); cbn [strata].
    exact (siter_mono s (ck r N j) 0 (S (length s)) _ (strata_sub s r N j) (Nat.le_0_l _)).
  Qed.

  (** Later strata do not change the entries of lower rank. *)
  Lemma strata_low s r N k j e :
    k <= j -> r (enode e) < k -> (In e (strata s r N j) <-> In e (strata s r N k)).
  Proof.
    intros L Lt; split; [|apply strata_mono, L].
    induction L as [|j L IH]; [tauto|].
    intros I; cbn [strata] in I; destruct (siter_new _ _ _ _ _ I) as [H|(_ & E' & H)]; [exact (IH H)|].
    unfold ck in H; apply andb_true_iff in H as [H _]; apply andb_true_iff in H as [_ H2].
    apply Nat.eqb_eq in H2; lia.
  Qed.

  Lemma effective_unfold s : effective s = strata s (rank s) (cap s) (cap s).
  Proof. reflexivity. Qed.

  Lemma effective_in s e : In e (effective s) -> In e s /\ bad s (enode e) = false.
  Proof.
    rewrite effective_unfold; intros I; destruct (strata_in _ _ _ _ _ I) as (Is & B & _).
    split; [exact Is | apply Nat.eqb_neq, B].
  Qed.

  Corollary effective_sub s : incl (effective s) s.
  Proof. intros e I; exact (proj1 (effective_in s e I)). Qed.

  (** ** Stratified soundness *)
  Theorem effective_sound s e :
    In e s -> bad s (enode e) = false ->
    (In e (effective s) <-> holds (effective s) (etag e) (eguard e) = true).
  Proof.
    intros Is B0.
    pose proof (rank_le_cap s (enode e)) as Lc.
    assert (B : rank s (enode e) <> cap s) by (apply Nat.eqb_neq, B0).
    rewrite effective_unfold.
    remember (rank s (enode e)) as k eqn:Hk.
    assert (Kn : S k <= cap s) by lia.
    set (c := ck (rank s) (cap s) k).
    set (F := S (length s)).
    set (Ek := strata s (rank s) (cap s) k).
    assert (Ek1 : strata s (rank s) (cap s) (S k) = siter s c F Ek) by reflexivity.
    split.
    - intros I.
      apply (strata_low s (rank s) (cap s) (S k) (cap s) e Kn) in I; [|lia].
      rewrite Ek1 in I.
      assert (Cl : forall i, i <= F -> forall e', In e' (siter s c i Ek) -> rank s (enode e') = k ->
                     holds (strata s (rank s) (cap s) (cap s)) (etag e') (eguard e') = true).
      { induction i as [|i IH]; intros Li e' I' Hr; cbn [siter] in I'.
        - destruct (strata_in _ _ _ _ _ I') as (_ & _ & L'); lia.
        - unfold sstep in I'; apply filter_In in I'; destruct I' as [Is' H].
          apply orb_true_iff in H; destruct H as [H|H]; [apply memb_In in H; exact (IH ltac:(lia) e' H Hr)|].
          unfold c, ck in H; apply andb_true_iff in H as [H Hh]; apply andb_true_iff in H as [Hb _].
          apply negb_true_iff in Hb.
          apply (holds_mono _ _ (siter s c i Ek)); [| |exact Hh].
          + intros x A e'' En I''.
            apply (strata_mono s (rank s) (cap s) (S k) (cap s) Kn); rewrite Ek1.
            exact (siter_mono s c i F Ek (strata_sub _ _ _ _) ltac:(lia) e'' I'').
          + intros x A e'' En I''.
            pose proof (good_edge s e' false x Is' Hb A) as G; cbn [dlt] in G.
            rewrite <- En in G.
            apply (strata_low s (rank s) (cap s) k (cap s) e'' ltac:(lia) ltac:(lia)) in I''.
            exact (siter_mono s c 0 i Ek (strata_sub _ _ _ _) (Nat.le_0_l _) e'' I''). }
      exact (Cl F (le_n _) e I (eq_sym Hk)).
    - intros H.
      assert (Hh : holds (siter s c F Ek) (etag e) (eguard e) = true).
      { rewrite <- H, <- Ek1; apply holds_local; intros p x A e' En.
        symmetry; apply strata_low; [exact Kn|].
        pose proof (good_edge s e p x Is B0 A) as G; rewrite <- En, <- Hk in G; destruct p; cbn [dlt] in G; lia. }
      apply (strata_mono s (rank s) (cap s) (S k) (cap s) Kn); rewrite Ek1.
      apply (siter_conv s c Ek (ck_ext _ _ _) (strata_sub _ _ _ _)).
      unfold sstep; apply filter_In; split; [exact Is|].
      apply orb_true_iff; right.
      change (negb (Nat.eqb (rank s (enode e)) (cap s)) && Nat.eqb (rank s (enode e)) k &&
              holds (siter s c F Ek) (etag e) (eguard e) = true).
      rewrite <- Hk, Hh, Nat.eqb_refl; cbn.
      destruct (Nat.eqb k (cap s)) eqn:E; [apply Nat.eqb_eq in E; lia | reflexivity].
  Qed.

  (** ** Positive guards: the least fixpoint, monotone in the multiset *)
  Definition PosS (s : list Entry) : Prop := forall e, In e s -> Pos (eguard e).

  Theorem pos_effective_fix s : PosS s -> IsFix s (effective s).
  Proof.
    intros P e; split.
    - intros I; destruct (effective_in s e I) as [Is B].
      split; [exact Is | apply (effective_sound s e Is B), I].
    - intros [Is H]; apply (effective_sound s e Is (pos_no_bad s P (enode e))), H.
  Qed.

  Theorem pos_effective_least s F : PosS s -> PreFix s F -> incl (effective s) F.
  Proof.
    intros P Pre; rewrite effective_unfold.
    generalize (cap s) at 2; intros k; induction k as [|k IH]; cbn [strata]; [intros e []|].
    assert (Hi : forall i, incl (siter s (ck (rank s) (cap s) k) i (strata s (rank s) (cap s) k)) F).
    { induction i as [|i IHi]; cbn [siter]; [exact IH|].
      intros e I; unfold sstep in I; apply filter_In in I; destruct I as [Is H].
      apply orb_true_iff in H; destruct H as [H|H]; [apply IHi, memb_In, H|].
      unfold ck in H; apply andb_true_iff in H as [_ H].
      apply Pre; [exact Is|].
      apply (holds_mono _ _ (siter s (ck (rank s) (cap s) k) i (strata s (rank s) (cap s) k)) F); [| |exact H].
      - intros x _ e' _ I'; exact (IHi e' I').
      - intros x A; pose proof (pos_atoms _ false x (P e Is) A); discriminate. }
    apply Hi.
  Qed.

  Theorem pos_effective_mono s s' : PosS s' -> incl s s' -> incl (effective s) (effective s').
  Proof.
    intros P L.
    apply pos_effective_least; [intros e I; exact (P e (L e I))|].
    intros e Is H; apply (pos_effective_fix s' P e); split; [exact (L e Is) | exact H].
  Qed.

  (** ** Guards that are all [GTrue] *)
  Lemma noatoms_riter s : (forall e, In e s -> atoms (eguard e) = []) -> forall k n, riter s k n = 0.
  Proof.
    intros H k n; destruct k; cbn [riter]; [reflexivity|]; unfold rstep.
    assert (Z : list_max (succs s (riter s k) n) = 0).
    { apply Nat.le_0_r, list_max_le, Forall_forall; intros j J.
      apply succs_In in J; destruct J as (e & p & x & I & _ & A & _).
      rewrite (H e I) in A; destruct A. }
    rewrite Z; apply Nat.min_0_r.
  Qed.

  Lemma sstep_full s c : sstep s c s = s.
  Proof. unfold sstep; apply filter_all; intros e I; apply memb_In in I; rewrite I; reflexivity. Qed.

  Lemma siter_full s c n E : sstep s c E = s -> siter s c (S n) E = s.
  Proof.
    intros H; induction n as [|n IH]; [exact H|].
    change (sstep s c (siter s c (S n) E) = s); rewrite IH; apply sstep_full.
  Qed.

  Theorem effective_true s : (forall e, In e s -> eguard e = GTrue) -> effective s = s.
  Proof.
    intros H.
    assert (R0 : forall n, rank s n = 0)
      by (intros n; rewrite rank_riter; apply noatoms_riter; intros e I; rewrite (H e I); reflexivity).
    rewrite effective_unfold.
    assert (Hs : forall k, strata s (rank s) (cap s) (S k) = s).
    { induction k as [|k IH].
      - cbn [strata]; apply siter_full.
        unfold sstep; apply filter_all; intros e I; unfold ck.
        rewrite R0, (H e I); unfold cap; reflexivity.
      - change (siter s (ck (rank s) (cap s) (S k)) (S (length s)) (strata s (rank s) (cap s) (S k)) = s).
        rewrite IH; apply siter_full, sstep_full. }
    exact (Hs (length (nodes s))).
  Qed.

  (** ** Order independence *)
  Lemma nodes_len_perm s s' : Permutation s s' -> length (nodes s) = length (nodes s').
  Proof.
    intros P; apply Permutation_length, NoDup_Permutation; try apply NoDup_nodup.
    assert (Q : Permutation (map enode s ++ flat_map anodes s) (map enode s' ++ flat_map anodes s'))
      by (apply Permutation_app; [apply Permutation_map | apply Permutation_flat_map]; exact P).
    intros n; rewrite !nodes_In; split;
      [apply (Permutation_in _ Q) | apply (Permutation_in _ (Permutation_sym Q))].
  Qed.

  Lemma cap_perm s s' : Permutation s s' -> cap s = cap s'.
  Proof. intros P; unfold cap; rewrite (nodes_len_perm s s' P); reflexivity. Qed.

  Lemma riter_perm s s' k n : Permutation s s' -> riter s k n = riter s' k n.
  Proof.
    intros P; revert n; induction k as [|k IH]; intros n; [reflexivity|]; cbn [riter]; unfold rstep.
    rewrite (cap_perm s s' P), (succs_ext s (riter s k) (riter s' k) n IH).
    f_equal; apply list_max_perm; unfold succs; apply Permutation_flat_map, P.
  Qed.

  Lemma rank_perm s s' n : Permutation s s' -> rank s n = rank s' n.
  Proof.
    intros P; rewrite !rank_riter; unfold fuel; rewrite (cap_perm s s' P); apply riter_perm, P.
  Qed.

  Lemma bad_perm s s' n : Permutation s s' -> bad s n = bad s' n.
  Proof. intros P; unfold bad; rewrite (rank_perm s s' n P), (cap_perm s s' P); reflexivity. Qed.

  Lemma sstep_perm s s' c c' E E' :
    Permutation s s' -> seq E E' -> (forall e, c E e = c' E' e) ->
    Permutation (sstep s c E) (sstep s' c' E').
  Proof.
    intros P S Hc; unfold sstep.
    rewrite (filter_ext (fun e => memb e E || c E e) (fun e => memb e E' || c' E' e)).
    - apply filter_perm, P.
    - intros e; rewrite (memb_seq e E E' S), Hc; reflexivity.
  Qed.

  Lemma siter_perm s s' c c' n E E' :
    Permutation s s' -> Permutation E E' ->
    (forall E E', seq E E' -> forall e, c E e = c' E' e) ->
    Permutation (siter s c n E) (siter s' c' n E').
  Proof.
    intros P PE Hc; induction n as [|n IH]; cbn [siter]; [exact PE|].
    apply sstep_perm; [exact P | apply perm_seq, IH | apply Hc, perm_seq, IH].
  Qed.

  Lemma strata_perm s s' r r' N k :
    Permutation s s' -> (forall n, r n = r' n) ->
    Permutation (strata s r N k) (strata s' r' N k).
  Proof.
    intros P Hr; induction k as [|k IH]; cbn [strata]; [constructor|].
    rewrite (Permutation_length P); apply siter_perm; [exact P | exact IH|].
    intros E E' S e; unfold ck; rewrite Hr, (holds_seq _ _ E E' S); reflexivity.
  Qed.

  Theorem effective_perm s s' : Permutation s s' -> Permutation (effective s) (effective s').
  Proof.
    intros P; rewrite !effective_unfold, (cap_perm s s' P).
    apply strata_perm; [exact P | intros n; apply rank_perm, P].
  Qed.

  Theorem gresolve_perm s s' q x : Permutation s s' -> gresolve s q x = gresolve s' q x.
  Proof.
    intros P; unfold gresolve; rewrite (bad_perm s s' _ P).
    destruct (bad s' (node_of_atom q x)); [reflexivity|].
    rewrite (resolve_perm _ _ _ _ _ _ _ _ _ _ q x (effective_perm s s' P)); reflexivity.
  Qed.

  Theorem gresolve_true s q x :
    (forall e, In e s -> eguard e = GTrue) -> gresolve s q x = GOk (resolve s q x).
  Proof.
    intros H; unfold gresolve.
    replace (bad s (node_of_atom q x)) with false.
    - rewrite (effective_true s H); reflexivity.
    - symmetry; apply (stratified_no_bad s (fun _ => 0)); intros e p y I A.
      rewrite (H e I) in A; destruct A.
  Qed.

  (** ** Chains and conflict parties on the effective entries *)
  Section GChains.
    Context (ele : Entry -> Entry -> bool).
    Hypothesis ele_total : forall a b, ele a b = true \/ ele b a = true.
    Hypothesis ele_trans : forall a b c, ele a b = true -> ele b c = true -> ele a c = true.
    Hypothesis ele_antisym : forall a b, ele a b = true -> ele b a = true -> a = b.

    Definition gchain (s : list Entry) (x : Name) : list Entry :=
      chain Tag Name V name_eq_dec ele (effective s) x.

    Definition gparties (s : list Entry) (q : Tag) (x : Name) : list Entry :=
      parties Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio ele (effective s) q x.

    Theorem gchain_perm s s' x : Permutation s s' -> gchain s x = gchain s' x.
    Proof.
      intros P; unfold gchain.
      exact (chain_perm Tag Name V name_eq_dec ele ele_total ele_trans ele_antisym _ _ x (effective_perm s s' P)).
    Qed.

    Theorem gparties_perm s s' q x : Permutation s s' -> gparties s q x = gparties s' q x.
    Proof.
      intros P; unfold gparties.
      exact (parties_perm Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio ele
               ele_total ele_trans ele_antisym _ _ q x (effective_perm s s' P)).
    Qed.

    Theorem gchain_true s x :
      (forall e, In e s -> eguard e = GTrue) ->
      gchain s x = chain Tag Name V name_eq_dec ele s x.
    Proof. intros H; unfold gchain; rewrite (effective_true s H); reflexivity. Qed.

    Theorem gparties_true s q x :
      (forall e, In e s -> eguard e = GTrue) ->
      gparties s q x = parties Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio ele s q x.
    Proof. intros H; unfold gparties; rewrite (effective_true s H); reflexivity. Qed.
  End GChains.

  (** ** Locality of private reads

      [resolve_private_local] holds as it is: a private name resolves among
      its tag's entries. Through guards it needs a condition: the guards of
      a tag's private entries name private names only ([PrivClosed]). Then
      the nodes [(y, Some q)] form a closed part of the graph, and a read
      of [(x, Some q)] is computed on [own q s], the entries at those nodes
      ([gresolve_private_local]). The ranks agree there although the caps
      differ: a smaller cap cuts the same iteration ([riter_filter]), and
      a node that is good in the whole is good in the part because the
      whole's ranks stratify it ([stratified_no_bad]). *)
  Definition onb (q : Tag) (n : Node) : bool :=
    match snd n with Some t => if tag_eq_dec t q then true else false | None => false end.

  Definition own (q : Tag) (s : list Entry) : list Entry := filter (fun e => onb q (enode e)) s.

  Definition PrivClosed (q : Tag) (s : list Entry) : Prop :=
    forall e p y, In e s -> onb q (enode e) = true -> In (p, y) (atoms (eguard e)) -> public y = false.

  Lemma onb_enode q e : onb q (enode e) = true -> etag e = q /\ public (ename e) = false.
  Proof.
    unfold onb, enode, node_of_atom; cbn [snd].
    destruct (public (ename e)); [discriminate|].
    destruct (tag_eq_dec (etag e) q); [auto | discriminate].
  Qed.

  Lemma onb_atom q e y : onb q (enode e) = true -> public y = false -> onb q (node_of_atom (etag e) y) = true.
  Proof.
    intros H Hy; destruct (onb_enode q e H) as [-> _]; unfold onb, node_of_atom; rewrite Hy; cbn.
    destruct (tag_eq_dec q q); [reflexivity | contradiction].
  Qed.

  Lemma onb_private q x : public x = false -> onb q (node_of_atom q x) = true.
  Proof.
    intros Hx; unfold onb, node_of_atom; rewrite Hx; cbn.
    destruct (tag_eq_dec q q); [reflexivity | contradiction].
  Qed.

  Lemma own_perm q s s' : Permutation s s' -> Permutation (own q s) (own q s').
  Proof. intros P; unfold own; apply filter_perm, P. Qed.

  (** *** A filter keeps fewer nodes *)
  Lemma nodes_filter_incl f s : incl (nodes (filter f s)) (nodes s).
  Proof.
    intros n I; apply nodes_In in I; apply nodes_In.
    apply in_app_or in I; apply in_or_app; destruct I as [I|I]; [left|right].
    - apply in_map_iff in I; destruct I as (e & <- & I); apply filter_In in I.
      apply in_map, (proj1 I).
    - apply in_flat_map in I; destruct I as (e & I & A); apply filter_In in I.
      apply in_flat_map; exists e; split; [exact (proj1 I) | exact A].
  Qed.

  Lemma cap_filter f s : cap (filter f s) <= cap s.
  Proof.
    unfold cap; apply le_n_S, NoDup_incl_length; [apply NoDup_nodup | apply nodes_filter_incl].
  Qed.

  (** *** A smaller cap cuts the same iteration *)
  Lemma succs_filter f s r n :
    (forall e, In e s -> enode e = n -> f e = true) -> succs (filter f s) r n = succs s r n.
  Proof.
    intros H; induction s as [|e s IH]; [reflexivity|].
    cbn [filter]; destruct (f e) eqn:F.
    - unfold succs in *; cbn [flat_map]; f_equal; apply IH; intros e' I; apply H; right; exact I.
    - unfold succs in *; cbn [flat_map].
      destruct (nodeb (enode e) n) eqn:Nb.
      + apply nodeb_spec in Nb; rewrite (H e (or_introl eq_refl) Nb) in F; discriminate.
      + cbn; apply IH; intros e' I; apply H; right; exact I.
  Qed.

  Lemma list_max_witness l : l = [] \/ In (list_max l) l.
  Proof.
    induction l as [|a l IH]; [left; reflexivity|right]; cbn [list_max fold_right].
    destruct IH as [->|IH]; cbn; [left; lia|].
    change (fold_right Nat.max 0 l) with (list_max l).
    destruct (Nat.le_ge_cases a (list_max l)) as [L|L].
    - rewrite Nat.max_r by exact L; right; exact IH.
    - rewrite Nat.max_l by exact L; left; reflexivity.
  Qed.

  Lemma succs_min N s r1 r2 n :
    (forall e p y, In e s -> enode e = n -> In (p, y) (atoms (eguard e)) ->
       r1 (node_of_atom (etag e) y) = Nat.min N (r2 (node_of_atom (etag e) y))) ->
    Nat.min N (list_max (succs s r1 n)) = Nat.min N (list_max (succs s r2 n)).
  Proof.
    intros H.
    assert (L : list_max (succs s r1 n) <= list_max (succs s r2 n)).
    { apply list_max_le, Forall_forall; intros j J.
      apply succs_In in J; destruct J as (e & p & y & I & En & A & ->).
      assert (J2 : In (r2 (node_of_atom (etag e) y) + dlt p) (succs s r2 n))
        by (apply succs_In; exists e, p, y; auto).
      pose proof (in_list_max _ _ J2); rewrite (H e p y I En A); lia. }
    destruct (list_max_witness (succs s r2 n)) as [E|J].
    - rewrite E in L |- *; cbn in L |- *; lia.
    - apply succs_In in J; destruct J as (e & p & y & I & En & A & Ej).
      assert (J1 : In (r1 (node_of_atom (etag e) y) + dlt p) (succs s r1 n))
        by (apply succs_In; exists e, p, y; auto).
      pose proof (in_list_max _ _ J1) as M; rewrite (H e p y I En A) in M; lia.
  Qed.

  Lemma riter_filter f s (P : Node -> Prop) :
    (forall e, In e s -> P (enode e) -> f e = true) ->
    (forall e p y, In e s -> P (enode e) -> In (p, y) (atoms (eguard e)) -> P (node_of_atom (etag e) y)) ->
    forall k n, P n -> riter (filter f s) k n = Nat.min (cap (filter f s)) (riter s k n).
  Proof.
    intros Hf Hc k; induction k as [|k IH]; intros n Pn; cbn [riter]; [lia|].
    unfold rstep.
    rewrite (succs_filter f s _ n) by (intros e I En; apply Hf; [exact I | rewrite En; exact Pn]).
    pose proof (cap_filter f s) as Lc.
    rewrite (succs_min (cap (filter f s)) s (riter (filter f s) k) (riter s k) n)
      by (intros e p y I En A; apply IH, (Hc e p y I); [rewrite En; exact Pn | exact A]).
    lia.
  Qed.

  Lemma rank_filter f s (P : Node -> Prop) :
    (forall e, In e s -> P (enode e) -> f e = true) ->
    (forall e p y, In e s -> P (enode e) -> In (p, y) (atoms (eguard e)) -> P (node_of_atom (etag e) y)) ->
    forall n, P n -> rank (filter f s) n = Nat.min (cap (filter f s)) (rank s n).
  Proof.
    intros Hf Hc n Pn.
    rewrite <- (rank_until_stable (filter f s) (fuel s + fuel (filter f s))),
            <- (rank_until_stable s (fuel s + fuel (filter f s))).
    - exact (riter_filter f s P Hf Hc _ n Pn).
    - intros m; rewrite Nat.add_comm.
      change (riter s (S (fuel (filter f s) + fuel s)) m = riter s (fuel (filter f s) + fuel s) m).
      rewrite <- Nat.add_succ_l, !(rstable_from s (fuel s) (rank_stable s)); reflexivity.
    - intros m.
      change (riter (filter f s) (S (fuel s + fuel (filter f s))) m = riter (filter f s) (fuel s + fuel (filter f s)) m).
      rewrite <- Nat.add_succ_l, !(rstable_from _ _ (rank_stable (filter f s))); reflexivity.
  Qed.

  (** *** Badness agrees on the closed part *)
  Section Own.
    Context (q : Tag) (s : list Entry) (Hcl : PrivClosed q s).

    Lemma rank_own n : onb q n = true -> rank (own q s) n = Nat.min (cap (own q s)) (rank s n).
    Proof.
      intros On; unfold own.
      apply (rank_filter _ s (fun m => onb q m = true)); [intros e _ H; exact H| |exact On].
      intros e p y I O A; exact (onb_atom q e y O (Hcl e p y I O A)).
    Qed.

    Lemma bad_own n : onb q n = true -> bad (own q s) n = bad s n.
    Proof.
      intros On; unfold bad.
      pose proof (rank_own n On) as Ro; pose proof (rank_le_cap s n) as Ls.
      pose proof (cap_filter (fun e => onb q (enode e)) s) as Lc; fold (own q s) in Lc.
      destruct (Nat.eqb (rank s n) (cap s)) eqn:B.
      - apply Nat.eqb_eq in B; rewrite Ro, B, Nat.min_l by exact Lc; apply Nat.eqb_refl.
      - apply Nat.eqb_neq in B; apply Nat.eqb_neq.
        (* the part of [own q s] at nodes good in [s], stratified by [rank s] *)
        set (g := fun e => Nat.ltb (rank s (enode e)) (cap s)).
        set (s2 := filter g (own q s)).
        assert (Ns : bad s2 n = false).
        { apply (stratified_no_bad s2 (rank s)); intros e p y I A.
          unfold s2, own in I; rewrite !filter_In in I; destruct I as [[I _] G].
          unfold g in G; apply Nat.ltb_lt in G.
          assert (Be : bad s (enode e) = false) by (unfold bad; apply Nat.eqb_neq; lia).
          pose proof (good_edge s e p y I Be A) as Ge; destruct p; cbn [dlt] in Ge; lia. }
        assert (R2 : rank s2 n = Nat.min (cap s2) (rank (own q s) n)).
        { unfold s2; apply (rank_filter g (own q s) (fun m => onb q m = true /\ rank s m < cap s)).
          - intros e _ [_ H]; unfold g; apply Nat.ltb_lt, H.
          - intros e p y I [O G] A; unfold own in I; apply filter_In in I; destruct I as [I _].
            split; [exact (onb_atom q e y O (Hcl e p y I O A))|].
            assert (Be : bad s (enode e) = false) by (unfold bad; apply Nat.eqb_neq; lia).
            pose proof (good_edge s e p y I Be A); lia.
          - split; [exact On | lia]. }
        unfold bad in Ns; apply Nat.eqb_neq in Ns.
        pose proof (rank_le_cap s2 n).
        pose proof (cap_filter g (own q s)) as L2; fold s2 in L2.
        lia.
    Qed.

    Lemma rank_own_good n : onb q n = true -> bad s n = false -> rank (own q s) n = rank s n.
    Proof.
      intros On B; pose proof (bad_own n On) as Bo; rewrite B in Bo.
      unfold bad in Bo; apply Nat.eqb_neq in Bo.
      pose proof (rank_own n On) as Ro; lia.
    Qed.

    (** *** The strata agree at good nodes of the closed part *)
    Definition OwnGood (e : Entry) : Prop := onb q (enode e) = true /\ bad s (enode e) = false.

    Lemma own_good_atom e p y e' :
      In e s -> OwnGood e -> In (p, y) (atoms (eguard e)) -> In e' s ->
      enode e' = node_of_atom (etag e) y -> OwnGood e'.
    Proof.
      intros I [O B] A I' En; split.
      - rewrite En; exact (onb_atom q e y O (Hcl e p y I O A)).
      - pose proof (good_edge s e p y I B A) as G.
        unfold bad in B |- *; apply Nat.eqb_neq in B; apply Nat.eqb_neq.
        pose proof (rank_le_cap s (enode e)); rewrite En; lia.
    Qed.

    Lemma own_in e : In e (own q s) <-> In e s /\ onb q (enode e) = true.
    Proof. unfold own; apply filter_In. Qed.

    Lemma strata_own k :
      forall e, In e s -> OwnGood e ->
        (In e (strata s (rank s) (cap s) k) <-> In e (strata (own q s) (rank (own q s)) (cap (own q s)) k)).
    Proof.
      induction k as [|k IH]; intros e0 I0 G0; cbn [strata]; [tauto|].
      set (cs := ck (rank s) (cap s) k); set (co := ck (rank (own q s)) (cap (own q s)) k).
      set (Es := strata s (rank s) (cap s) k); set (Eo := strata (own q s) (rank (own q s)) (cap (own q s)) k).
      assert (Ss : incl Es s) by apply strata_sub.
      assert (So : incl Eo (own q s)) by apply strata_sub.
      assert (Step : forall i e, In e s -> OwnGood e -> (In e (siter s cs i Es) <-> In e (siter (own q s) co i Eo))).
      { induction i as [|i IHi]; intros e I G; cbn [siter]; [exact (IH e I G)|].
        unfold sstep; rewrite !filter_In, own_in; cbv beta.
        assert (M : memb e (siter s cs i Es) = memb e (siter (own q s) co i Eo))
          by (apply Bool.eq_iff_eq_true; rewrite !memb_In; exact (IHi e I G)).
        assert (Cc : cs (siter s cs i Es) e = co (siter (own q s) co i Eo) e).
        { destruct G as [O B]; unfold cs, co, ck.
          pose proof (rank_own_good (enode e) O B) as Rg.
          pose proof (bad_own (enode e) O) as Bo; rewrite B in Bo; unfold bad in B, Bo; rewrite B, Bo, Rg; cbn [negb andb].
          f_equal; apply holds_local; intros p y A e' En.
          destruct (in_dec edec e' s) as [I'|N'].
          - exact (IHi e' I' (own_good_atom e p y e' I (conj O B) A I' En)).
          - split; intros H; exfalso; apply N'.
            + exact (siter_sub s cs i Es Ss e' H).
            + exact (proj1 (proj1 (own_in e') (siter_sub _ co i Eo So e' H))). }
        rewrite M, Cc; destruct G as [O _]; rewrite O; tauto. }
      pose proof (siter_until_stable s cs Es (S (length s)) (ck_ext _ _ _)
                    (siter_conv s cs Es (ck_ext _ _ _) Ss) (S (length (own q s))) e0) as Cs.
      pose proof (siter_until_stable (own q s) co Eo (S (length (own q s))) (ck_ext _ _ _)
                    (siter_conv (own q s) co Eo (ck_ext _ _ _) So) (S (length s)) e0) as Co.
      refine (iff_trans (iff_sym Cs) (iff_trans _ Co)).
      rewrite (Nat.add_comm (S (length s))); exact (Step _ e0 I0 G0).
    Qed.

    Lemma effective_own e :
      In e s -> OwnGood e -> (In e (effective s) <-> In e (effective (own q s))).
    Proof.
      intros I G; rewrite !effective_unfold; refine (iff_trans (strata_own (cap s) e I G) _).
      destruct G as [O B]; pose proof (bad_own (enode e) O) as Bo; rewrite B in Bo.
      unfold bad in Bo; apply Nat.eqb_neq in Bo.
      pose proof (rank_le_cap (own q s) (enode e)).
      pose proof (cap_filter (fun e => onb q (enode e)) s) as Lc; fold (own q s) in Lc.
      apply strata_low; lia.
    Qed.
  End Own.

  (** [strata] is a filter of [s] by membership. *)
  Lemma filter_memb_filter (f : Entry -> bool) s :
    filter (fun e => memb e (filter f s)) s = filter f s.
  Proof.
    apply filter_ext_in; intros e I.
    destruct (f e) eqn:F; apply Bool.eq_iff_eq_true; rewrite memb_In, filter_In; intuition congruence.
  Qed.

  Lemma strata_filter s r N k : strata s r N k = filter (fun e => memb e (strata s r N k)) s.
  Proof.
    destruct k as [|k]; cbn [strata siter].
    - induction s as [|e s IH]; [reflexivity|]; cbn [filter].
      change (memb e []) with false; exact IH.
    - unfold sstep; symmetry; apply filter_memb_filter.
  Qed.

  Lemma effective_filter s : effective s = filter (fun e => memb e (effective s)) s.
  Proof. rewrite effective_unfold; apply strata_filter. Qed.

  Lemma filter_filter_and (f g : Entry -> bool) l : filter g (filter f l) = filter (fun e => f e && g e) l.
  Proof.
    induction l as [|e l IH]; cbn; [reflexivity|].
    destruct (f e); cbn; [destruct (g e); [f_equal|]|]; exact IH.
  Qed.

  (** The guarded counterpart of [resolve_private_local]. *)
  Theorem gresolve_private_local s q x :
    public x = false -> PrivClosed q s -> gresolve s q x = gresolve (own q s) q x.
  Proof.
    intros Hx Hcl; unfold gresolve.
    pose proof (onb_private q x Hx) as On.
    rewrite (bad_own q s Hcl _ On).
    destruct (bad s (node_of_atom q x)) eqn:B; [reflexivity|].
    f_equal; unfold Contrib.resolve; f_equal; f_equal.
    rewrite (effective_filter s), (effective_filter (own q s)).
    unfold own; rewrite !filter_filter_and; apply filter_ext_in; intros e I; cbv beta.
    rewrite visible_node.
    destruct (nodeb (enode e) (node_of_atom q x)) eqn:Nb; [|rewrite !andb_false_r; reflexivity].
    apply nodeb_spec in Nb; rewrite Nb, On; cbn; rewrite !andb_true_r.
    assert (G : OwnGood q s e) by (split; rewrite Nb; [exact On | exact B]).
    apply Bool.eq_iff_eq_true; rewrite !memb_In; exact (effective_own q s Hcl e I G).
  Qed.

  Corollary gresolve_private_isolated s s' q x :
    public x = false -> PrivClosed q s -> PrivClosed q s' -> own q s = own q s' ->
    gresolve s q x = gresolve s' q x.
  Proof.
    intros Hx H1 H2 E; rewrite (gresolve_private_local s q x Hx H1), (gresolve_private_local s' q x Hx H2), E;
      reflexivity.
  Qed.

  (** ** The service *)
  Definition GContrib : Service :=
    RSvc Tag Name V tag_eq_dec name_eq_dec v_eq_dec (GRes Tag V) gresolve.

  Theorem gcontrib_well_behaved a t : WellBehaved (Σ := GContrib) a t.
  Proof. exact (rsvc_well_behaved _ _ _ _ _ _ _ gresolve gresolve_perm a t). Qed.

  (** The meeting relation is [contrib_meet] itself. *)
  Theorem gcontrib_hyps :
    ConfHyps GContrib (contrib_meet Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).
  Proof. exact (rsvc_hyps _ _ _ _ _ _ _ gresolve gresolve_perm). Qed.

  Theorem gcontrib_revertible :
    Revertible GContrib (contrib_rev Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).
  Proof. exact (rsvc_revertible _ _ _ _ _ _ _ gresolve gresolve_perm). Qed.

  Section GSummaries.
    Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
    Context {C : Type} (prog : C -> @Component K GContrib C).

    Theorem gcontrib_confluence rank ins (γ1 γ2 : @State K GContrib C) rs1 rs2 :
      Covers GContrib prog (contrib_meet Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio) ->
      RankInc GContrib prog rank ->
      DRun K_eq_dec GContrib prog (@init K GContrib C) [] ins γ1 rs1 ->
      DRun K_eq_dec GContrib prog (@init K GContrib C) [] ins γ2 rs2 ->
      quiet K_eq_dec GContrib prog γ1 -> quiet K_eq_dec GContrib prog γ2 ->
      NoFailed GContrib γ1 -> NoFailed GContrib γ2 ->
      forall k b1 b2, binds GContrib γ1 k = Some b1 -> binds GContrib γ2 k = Some b2 ->
        forall q x, gresolve (bst GContrib b1) q x = gresolve (bst GContrib b2) q x.
    Proof. exact (rsvc_confluence _ _ _ _ _ _ _ gresolve gresolve_perm K_eq_dec prog rank ins γ1 γ2 rs1 rs2). Qed.

    Theorem gcontrib_recovery n ls (γ : @State K GContrib C) σ :
      Covers GContrib prog (contrib_meet Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio) ->
      shadow_run K_eq_dec GContrib prog n (@init K GContrib C) ls (fun _ => None) = Some (γ, σ) ->
      match fibers GContrib γ n with Some f => is_installed GContrib (life GContrib f) = false | None => True end ->
      forall k, match binds GContrib γ k, σ k with
                | Some b, Some s => forall q x, gresolve (bst GContrib b) q x = gresolve s q x
                | None, None => True
                | _, _ => False
                end.
    Proof. exact (rsvc_recovery _ _ _ _ _ _ _ gresolve gresolve_perm K_eq_dec prog n ls γ σ). Qed.
  End GSummaries.
End Guarded.

(** ** Negation without stratification: two fixpoints, no least one

    Every name is public. [A] at [0] holds unless something is at [1];
    [B] at [1] holds unless something is at [0]. [T_s] has the fixpoints
    [[A]] and [[B]] and no least fixpoint, so no choice between them is
    determined by the multiset; both nodes are bad and reads return
    [GUnstrat]. *)
Section NegExample.
  Definition ex_guard (v : nat) : Guard nat :=
    match v with
    | 0 => GNot (GHas 1)
    | 1 => GNot (GHas 0)
    | _ => GTrue
    end.
  Definition ex_A : Entry nat nat nat := (0, 0, 0).
  Definition ex_B : Entry nat nat nat := (0, 1, 1).
  Definition ex_s : list (Entry nat nat nat) := [ex_A; ex_B].

  Local Notation XFix := (IsFix nat nat nat Nat.eq_dec Nat.eq_dec (fun _ => true) ex_guard ex_s).
  Local Notation xgres := (gresolve nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec (fun _ => true) (fun _ => 0) ex_guard).
  Local Notation xbad := (bad nat nat nat Nat.eq_dec Nat.eq_dec (fun _ => true) ex_guard).

  Lemma ex_fix_A : XFix [ex_A].
  Proof.
    intros e; split.
    - intros [<-|[]]; split; [left; reflexivity | reflexivity].
    - intros [[<-|[<-|[]]] H]; [left; reflexivity | discriminate H].
  Qed.

  Lemma ex_fix_B : XFix [ex_B].
  Proof.
    intros e; split.
    - intros [<-|[]]; split; [right; left; reflexivity | reflexivity].
    - intros [[<-|[<-|[]]] H]; [discriminate H | left; reflexivity].
  Qed.

  Theorem neg_two_fixpoints :
    XFix [ex_A] /\ XFix [ex_B] /\ [ex_A] <> [ex_B] /\
    ~ exists F, XFix F /\ forall F', XFix F' -> incl F F'.
  Proof.
    split; [exact ex_fix_A|]; split; [exact ex_fix_B|]; split; [discriminate|].
    intros (F & HF & Least).
    assert (E : F = []).
    { destruct F as [|e F]; [reflexivity|].
      pose proof (Least _ ex_fix_A e (or_introl eq_refl)) as HA.
      pose proof (Least _ ex_fix_B e (or_introl eq_refl)) as HB.
      destruct HA as [<-|[]]; destruct HB as [E|[]]; discriminate E. }
    subst F; apply (proj2 (HF ex_A)); split; [left; reflexivity | reflexivity].
  Qed.

  Theorem neg_both_bad :
    xbad ex_s (0, None) = true /\ xbad ex_s (1, None) = true /\
    (forall q, xgres ex_s q 0 = GUnstrat) /\ (forall q, xgres ex_s q 1 = GUnstrat).
  Proof. repeat split; intros; vm_compute; reflexivity. Qed.
End NegExample.
