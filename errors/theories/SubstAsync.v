(** * Substitutability with external reads (docs/properties/PROPERTIES.md, P1)

    [Async.v] lets a program read the outside world ([EExt e κ]); against
    a fixed world the extended table unfolds to an ordinary core table
    ([prog']). So substitutability is a question about extended programs:
    when do two of them unfold, against every world, to programs related
    by [SubstSkip.ProgS]?

    [EProgS] is [ProgS] on extended programs, with one more case: both
    sides read the same request and go on related for every answer
    ([ES_Ext]). Against a world both get the same answer, or both are
    refused and fail together ([eprogs_unfold]). A read on one side only
    is not allowed: the world may refuse it, and then one side fails
    while the other goes on.

    [ecomps_comps]: rows related by [ECompS] give, for every world, rows
    related by [CompS], so every result of [SubstSkip.v] and the files
    built on it holds for the two unfolded tables: executions correspond
    both ways ([asubst_skip], [asubst_skip_back]) and quiet ends match
    (and settle together, [asubst_skip_quiet]). The world is per component, the same on both
    sides: substitution changes how a component is written, not what the
    outside answers it. *)

From Stdlib Require Import List.
From Cordis Require Import Prelude Service Calculus SubstSkip.
From Cordis Require Progress.
From CordisErr Require Import Async.
Import ListNotations.

Section SAsync.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (E Ans : Type).
  Context (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop) (G : K -> bool).

  Local Notation EProg := (@EProg K Σ C E Ans).
  Local Notation ProgS := (ProgS Σ R O G).
  Local Notation unfold := (@unfold K Σ C E Ans).

  (** ** Related extended programs *)
  Inductive EProgS (D Pr : list K) : (K -> Prop) -> (K -> Prop) -> EProg -> EProg -> Prop :=
  | ES_Done H1 H2 : EProgS D Pr H1 H2 (EDone _ _ _) (EDone _ _ _)
  | ES_Fail H1 H2 : EProgS D Pr H1 H2 (EFail _ _ _) (EFail _ _ _)
  | ES_Op H1 H2 k a1 a2 κ1 κ2 :
      G k = false -> OpR Σ R O k a1 a2 -> (forall o1 o2, O k o1 o2 -> EProgS D Pr H1 H2 (κ1 o1) (κ2 o2)) ->
      EProgS D Pr H1 H2 (EOp _ _ _ k a1 κ1) (EOp _ _ _ k a2 κ2)
  | ES_Provide H1 H2 k s1 s2 P1 P2 :
      G k = false -> R k s1 s2 ->
      EProgS D Pr (fun k' => k' = k \/ H1 k') (fun k' => k' = k \/ H2 k') P1 P2 ->
      EProgS D Pr H1 H2 (EProvide _ _ _ k s1 P1) (EProvide _ _ _ k s2 P2)
  | ES_Spawn H1 H2 c P1 P2 : EProgS D Pr H1 H2 P1 P2 ->
      EProgS D Pr H1 H2 (ESpawn _ _ _ c P1) (ESpawn _ _ _ c P2)
  | ES_SkipL H1 H2 k a κ P2 :
      H1 k -> ~ In k D -> SkipL Σ R k a -> (forall o, EProgS D Pr H1 H2 (κ o) P2) ->
      EProgS D Pr H1 H2 (EOp _ _ _ k a κ) P2
  | ES_SkipR H1 H2 k a P1 κ :
      H2 k -> ~ In k D -> SkipR Σ R k a -> (forall o, EProgS D Pr H1 H2 P1 (κ o)) ->
      EProgS D Pr H1 H2 P1 (EOp _ _ _ k a κ)
  | ES_ReadL H1 H2 k a κ a2 κ2 :
      G k = false -> SkipL Σ R k a -> (forall o, EProgS D Pr H1 H2 (κ o) (EOp _ _ _ k a2 κ2)) ->
      EProgS D Pr H1 H2 (EOp _ _ _ k a κ) (EOp _ _ _ k a2 κ2)
  | ES_ReadR H1 H2 k a1 κ1 a κ :
      G k = false -> SkipR Σ R k a -> (forall o, EProgS D Pr H1 H2 (EOp _ _ _ k a1 κ1) (κ o)) ->
      EProgS D Pr H1 H2 (EOp _ _ _ k a1 κ1) (EOp _ _ _ k a κ)
  | ES_ProvL H1 H2 k s P1 P2 :
      G k = true -> In k Pr -> ~ H1 k -> (exists s2, R k s s2) ->
      EProgS D Pr (fun k' => k' = k \/ H1 k') H2 P1 P2 ->
      EProgS D Pr H1 H2 (EProvide _ _ _ k s P1) P2
  | ES_ProvR H1 H2 k s P1 P2 :
      G k = true -> In k Pr -> ~ H2 k -> (exists s1, R k s1 s) ->
      EProgS D Pr H1 (fun k' => k' = k \/ H2 k') P1 P2 ->
      EProgS D Pr H1 H2 P1 (EProvide _ _ _ k s P2)
  (** Both sides read the same request. *)
  | ES_Ext H1 H2 e κ1 κ2 : (forall r, EProgS D Pr H1 H2 (κ1 r) (κ2 r)) ->
      EProgS D Pr H1 H2 (EExt _ _ _ e κ1) (EExt _ _ _ e κ2).

  (** Against any world, related extended programs unfold to related
      programs. *)
  Theorem eprogs_unfold (ρ : E -> option Ans) D Pr H1 H2 P1 P2 :
    EProgS D Pr H1 H2 P1 P2 -> ProgS D Pr H1 H2 (unfold ρ P1) (unfold ρ P2).
  Proof.
    induction 1; cbn [Async.unfold].
    - apply PS_Done.
    - apply PS_Fail.
    - apply PS_Op; auto.
    - apply PS_Provide; auto.
    - apply PS_Spawn; auto.
    - apply PS_SkipL; auto.
    - apply PS_SkipR; auto.
    - apply PS_ReadL; auto.
    - apply PS_ReadR; auto.
    - apply PS_ProvL; auto.
    - apply PS_ProvR; auto.
    - destruct (ρ e) as [r|]; [auto | apply PS_Fail].
  Qed.

  (** A read on one side only: a world that refuses it makes that side
      fail where the other finishes, and no [ProgS] relates the two. *)
  Lemma one_sided_read D Pr H1 H2 (e : E) (κ : Ans -> EProg) :
    ~ ProgS D Pr H1 H2 (unfold (fun _ => None) (EExt _ _ _ e κ)) (unfold (fun _ => None) (EDone _ _ _)).
  Proof. cbn [Async.unfold]; intros H; inversion H. Qed.

  (** ** Rows *)
  Definition ECompS (x1 x2 : @XComponent K Σ C E Ans) : Prop :=
    xdeps _ _ _ x1 = xdeps _ _ _ x2 /\ xprovs _ _ _ x1 = xprovs _ _ _ x2 /\
    xreacts _ _ _ x1 = xreacts _ _ _ x2 /\
    EProgS (xdeps _ _ _ x1) (xprovs _ _ _ x1) (fun _ => False) (fun _ => False) (xbody _ _ _ x1) (xbody _ _ _ x2) /\
    (forall k, In k (xdeps _ _ _ x1) -> G k = false).

  Context (xprog1 xprog2 : C -> @XComponent K Σ C E Ans) (Hx : forall c, ECompS (xprog1 c) (xprog2 c)).

  Theorem ecomps_comps (world : C -> E -> option Ans) c :
    CompS Σ R O G (prog' Σ E Ans xprog1 world c) (prog' Σ E Ans xprog2 world c).
  Proof.
    destruct (Hx c) as (Hd & Hp & Hr & Hb & Hg); unfold prog'; cbn.
    split; [exact Hd|]; split; [exact Hp|]; split; [exact Hr|]; split; [|exact Hg].
    exact (eprogs_unfold (world c) _ _ _ _ _ _ Hb).
  Qed.

  (** ** Executions, world by world *)
  Section World.
    Variable world : C -> E -> option Ans.
    Local Notation p1 := (prog' Σ E Ans xprog1 world).
    Local Notation p2 := (prog' Σ E Ans xprog2 world).

    Theorem asubst_skip ls1 (γ1 : @State K Σ C) :
      run_labels K_eq_dec Σ p1 (@init K Σ C) ls1 = Some γ1 ->
      exists β ls2 γ2, run_labels K_eq_dec Σ p2 (@init K Σ C) ls2 = Some γ2 /\
        Rel Σ R O G p1 β γ1 γ2 /\ TraceR β ls1 ls2.
    Proof. exact (subst_skip K_eq_dec Σ R O G p1 p2 (ecomps_comps world) ls1 γ1). Qed.

    Theorem asubst_skip_back ls2 (γ2 : @State K Σ C) :
      run_labels K_eq_dec Σ p2 (@init K Σ C) ls2 = Some γ2 ->
      exists β ls1 γ1, run_labels K_eq_dec Σ p1 (@init K Σ C) ls1 = Some γ1 /\
        Rel Σ (fun k x y => R k y x) (fun k x y => O k y x) G p2 β γ2 γ1 /\ TraceR β ls2 ls1.
    Proof. exact (subst_skip_back K_eq_dec Σ R O G p1 p2 (ecomps_comps world) ls2 γ2). Qed.

    Theorem asubst_skip_quiet ls1 (γ1 : @State K Σ C) :
      run_labels K_eq_dec Σ p1 (@init K Σ C) ls1 = Some γ1 -> quiet K_eq_dec Σ p1 γ1 ->
      exists β ls2 γ2, run_labels K_eq_dec Σ p2 (@init K Σ C) ls2 = Some γ2 /\
        Rel Σ R O G p1 β γ1 γ2 /\ TraceR β ls1 ls2 /\ quiet K_eq_dec Σ p2 γ2 /\
        (Progress.settled Σ p1 γ1 <-> Progress.settled Σ p2 γ2).
    Proof. exact (subst_skip_quiet K_eq_dec Σ R O G p1 p2 (ecomps_comps world) ls1 γ1). Qed.
  End World.
End SAsync.
