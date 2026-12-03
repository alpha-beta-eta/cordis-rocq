(** * Hygienic keys: the end-to-end theorems on a real table

    [Examples.v] runs schedules on one component table over the Registry
    (two exporters of [svc] tied at priority 10, a third at 20, Global
    dependents, a plugin with a private name and a Local child). Here every
    hypothesis of [kdynamic_confluence] is proved for that table, and the
    theorem is applied to two real runs.

    - Static hypotheses: [Kb = 2], a rank [rk] with bound 2, complete
      provision, [kSub], and the service hypotheses. [HRI] and [HCom] hold
      because every operation of the table is [Register 7 42], after which
      a second registration always fails.
    - [e2e]: inputs [IIns 0; IIns 1; IIns 3; IIns 2; IIns 4], two
      interleavings. A loads the tied exporters first (the consumer waits
      on the tie), then exporter 2, to which the consumer binds; B loads
      exporter 2 and the consumer first. Both end quiet with no failure;
      fiber names differ; both select exporter 2 for [svc], and the
      plugin's child registered at the plugin's private key
      ([contentA], [contentB]).
    - [PrivateSelf]: a component that privately provides a name and both
      registers and looks up there. No two of its operations may meet
      ([no_copair]), so [HRI] and [HCom] hold for it trivially: a provider
      does not meet itself on its private key, even though two [XC]
      records (one fiber before and after a reselection) carry it. *)

From Stdlib Require Import List PeanoNat Lia.
From Cordis Require Import Prelude Service ServiceSeq Calculus Progress Termination Confluence Recovery
  Dynamic SpawnConf Services.Registry.
From CordisKeys Require Import Scoped ScopedTerm ScopedProgress ScopedDynamic Examples.
Import ListNotations.

(** ** The static hypotheses *)
Definition rk (c : nat) : nat :=
  match c with 0 | 1 | 2 => 0 | 3 => 1 | 5 => 2 | 6 => 0 | 7 => 1 | 8 => 1 | 9 => 2 | _ => 0 end.

Ltac cases c := destruct c as [|[|[|[|[|[|[|[|[|[|[|c]]]]]]]]]]].

Lemma ex_kHK : forall c, Termination.Bounded ΣR 2 (xbody ΣR (xprogEx c)).
Proof. intros c; cases c; cbn; repeat constructor. Qed.

Lemma ex_spawn c c' : KSpawns ΣR xprogEx c c' ->
  (c' = 5 /\ (c = 4 \/ c = 10 \/ c > 10)) \/ (c = 8 /\ c' = 9) \/ (c = 6 /\ c' = 7).
Proof.
  intros [H|H]; cases c; cbn in H;
    repeat match goal with Hs : SpawnIn _ _ _ |- _ => inversion Hs; subst; clear Hs end;
    try (destruct H as [<-|[]]); try contradiction; lia.
Qed.

Lemma ex_Hrank : forall c c', KAbove ΣR xprogEx c c' -> rk c < rk c'.
Proof.
  intros c c' [(y & Hp & Hd)|H].
  - cases c; cases c'; cbn in Hp, Hd; intuition (subst; try discriminate; cbn; lia).
  - apply ex_spawn in H; intuition (subst; cbn; try lia).
    cases c; cbn; lia.
Qed.

Lemma ex_Hbnd : forall c, rk c <= 2.
Proof. intros c; cases c; cbn; lia. Qed.

Lemma ex_kTotal : forall c y, In y (xprovs ΣR xprogEx c) -> AllDoneProv ΣR y (xbody ΣR (xprogEx c)).
Proof. intros c y H; cases c; cbn in H; intuition (subst; cbn; constructor). Qed.

Lemma ex_kSub : forall c c', KSpawns ΣR xprogEx c c' -> forall y, In y (globals ΣR xprogEx c') -> In y (globals ΣR xprogEx c).
Proof. intros c c' H y Hy; apply ex_spawn in H; intuition (subst; cbn in *; tauto). Qed.

(* every operation of the table is Register 7 42 *)
Lemma ex_ops (x : XC) k a : OpAt ΣR k a (body ΣR (prog' Nat.eq_dec ΣR xprogEx x)) -> a = Register nat nat 7 42.
Proof.
  destruct x as [c s e l t]; cbn [prog' body base]; intros H.
  cases c; cbn in H;
    repeat match goal with Ho : OpAt _ _ _ _ |- _ => inversion Ho; subst; clear Ho end; reflexivity.
Qed.

Lemma ex_Hwb : forall a t, WellBehaved (Σ := ΣR) a t.
Proof. exact (registry_well_behaved nat nat Nat.eq_dec). Qed.

Lemma ex_HUI : forall (a : Op ΣR) (t : nat) s1 s2 s1' s2' (g1 g2 : St ΣR -> St ΣR) (o1 o2 : Out ΣR),
  run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq g1 g2.
Proof.
  intros [x v|x] t s1 s2 s1' s2' g1 g2 o1 o2; cbn.
  - destruct (s1 x), (s2 x); try discriminate; intros [= _ <- _] [= _ <- _] z w; reflexivity.
  - intros [= _ <- _] [= _ <- _] z w; reflexivity.
Qed.

Lemma ex_HTI : forall (a : Op ΣR) (t t' : nat) (s : St ΣR),
  match run a t s with
  | Some (s1, _, o1) => match run a t' s with Some (s2, _, o2) => st_eq s1 s2 /\ o1 = o2 | None => False end
  | None => match run a t' s with Some _ => False | None => True end
  end.
Proof.
  intros [x v|x] t t' s; cbn; [destruct (s x)|]; cbn; try exact I; split; try reflexivity; intros z; reflexivity.
Qed.

Lemma after_taken G t x : (forall b, G b -> b = Register nat nat 7 42) ->
  After (Σ := ΣR) G (Register nat nat 7 42) t x -> x 7 <> None.
Proof.
  intros HG A; induction A as [x0 x' g o H|w b tb w' h o A IH Gb _ H].
  - cbn in H; destruct (x0 7); [discriminate|]; injection H as <- _ _.
    rewrite upd_same; discriminate.
  - rewrite (HG b Gb) in H; cbn in H; destruct (w 7); [discriminate|contradiction].
Qed.

Lemma ex_HRI : forall (k : Key) (a b : Op ΣR) (ta tb : nat) (g : St ΣR -> St ΣR),
  CoPair ΣR (prog' Nat.eq_dec ΣR xprogEx) k a b -> ta <> tb -> yields a ta g ->
  forall x, After (CoPair ΣR (prog' Nat.eq_dec ΣR xprogEx) k a) a ta x ->
  shifted_ok g (run b tb x) (run b tb (g x)).
Proof.
  intros k a b ta tb g (c1 & c2 & H1 & H2 & _) _ _ x A.
  apply ex_ops in H1, H2; subst a b.
  assert (T : x 7 <> None).
  { apply (after_taken (CoPair ΣR (prog' Nat.eq_dec ΣR xprogEx) k (Register nat nat 7 42)) ta x); [|exact A].
    intros b (d1 & d2 & _ & Hb & _); exact (ex_ops _ _ _ Hb). }
  cbn; destruct (x 7); [exact I | contradiction].
Qed.

Lemma ex_HCom : forall (k : Key) (a b : Op ΣR) (ta tb : nat),
  CoPair ΣR (prog' Nat.eq_dec ΣR xprogEx) k a b -> ta <> tb -> Commute a ta b tb.
Proof.
  intros k a b ta tb (c1 & c2 & H1 & H2 & _) _ s.
  apply ex_ops in H1, H2; subst a b; unfold seq2; cbn.
  destruct (s 7) eqn:E; [exact I|]; cbn; unfold upd; destruct (Nat.eq_dec 7 7); [exact I|congruence].
Qed.

(** ** Two runs *)
Local Notation XState := (@State (Key (N := nat)) ΣR (XC (N := nat) (C := nat))).

Definition is_life (ℓ : @Calculus.Label nat) : bool :=
  match ℓ with LBegin _ | LStep _ | LDivert _ | LLeave _ | LUndo _ | LRetireChild _ | LUnloaded _ | LRemove _ => true | _ => false end.

Lemma is_life_in ℓ : is_life ℓ = true -> exists n, In ℓ (@lifecycle_labels nat n).
Proof. destruct ℓ; cbn; try discriminate; intros _; eexists; cbn; tauto. Qed.

Fixpoint mrun (γ : XState) (rs : list nat) (ms : list (@Input nat + @Calculus.Label nat)) : option (XState * list nat) :=
  match ms with
  | [] => Some (γ, rs)
  | inl x :: ms' => match olabel rs x with
                    | Some ℓ => match kstepEx γ ℓ with Some γ1 => mrun γ1 (kradd (N := nat) ΣR (C := nat) rs γ x) ms' | None => None end
                    | None => None end
  | inr ℓ :: ms' => if is_life ℓ then match kstepEx γ ℓ with Some γ1 => mrun γ1 rs ms' | None => None end else None
  end.

Fixpoint inputs (ms : list (@Input nat + @Calculus.Label nat)) : list (@Input nat) :=
  match ms with [] => [] | inl x :: ms' => x :: inputs ms' | inr _ :: ms' => inputs ms' end.

Lemma mrun_kdrun γ rs ms γ' rs' : mrun γ rs ms = Some (γ', rs') -> KDRun Nat.eq_dec ΣR xprogEx γ rs (inputs ms) γ' rs'.
Proof.
  revert γ rs; induction ms as [|[x|ℓ] ms IH]; intros γ rs H; cbn in H.
  - injection H as <- <-; constructor.
  - destruct (olabel rs x) as [ℓ|] eqn:Ho; [|discriminate].
    destruct (kstepEx γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
    eapply kdr_orch; [exact Ho | exact Hs | exact (IH _ _ H)].
  - destruct (is_life ℓ) eqn:Hl; [|discriminate].
    destruct (kstepEx γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
    destruct (is_life_in ℓ Hl) as [n Hn].
    eapply kdr_life; [exact Hn | exact Hs | exact (IH _ _ H)].
Qed.

Definition msA : list (@Input nat + @Calculus.Label nat) :=
  [inl (IIns 0); inl (IIns 1); inl (IIns 3);
   inr (LBegin 0); inr (LStep 0); inr (LStep 0);
   inr (LBegin 1); inr (LStep 1); inr (LStep 1);
   inl (IIns 2);
   inr (LBegin 5); inr (LStep 5); inr (LStep 5);
   inr (LBegin 2); inr (LStep 2); inr (LStep 2); inl (IIns 4); inr (LBegin 8); inr (LStep 8); inr (LStep 8); inr (LStep 8); inr (LBegin 10); inr (LStep 10); inr (LStep 10)].
Definition msB : list (@Input nat + @Calculus.Label nat) :=
  [inl (IIns 0); inl (IIns 1); inl (IIns 3); inl (IIns 2);
   inr (LBegin 3); inr (LStep 3); inr (LStep 3);
   inr (LBegin 2); inr (LStep 2); inr (LStep 2);
   inr (LBegin 0); inr (LStep 0); inr (LStep 0);
   inr (LBegin 1); inr (LStep 1); inr (LStep 1); inl (IIns 4); inr (LBegin 8); inr (LStep 8); inr (LStep 8); inr (LStep 8); inr (LBegin 10); inr (LStep 10); inr (LStep 10)].
Definition ins : list (@Input nat) := [IIns 0; IIns 1; IIns 3; IIns 2; IIns 4].
Lemma insA : inputs msA = ins. Proof. reflexivity. Qed.
Lemma insB : inputs msB = ins. Proof. reflexivity. Qed.

Definition fstd (o : option (XState * list nat)) : XState := match o with Some (g, _) => g | None => S0 end.
Definition sndd (o : option (XState * list nat)) : list nat := match o with Some (_, r) => r | None => [] end.
Definition γA := fstd (mrun S0 [] msA).
Definition γB := fstd (mrun S0 [] msB).
Lemma runA : mrun S0 [] msA = Some (γA, sndd (mrun S0 [] msA)). Proof. vm_compute; reflexivity. Qed.
Lemma runB : mrun S0 [] msB = Some (γB, sndd (mrun S0 [] msB)). Proof. vm_compute; reflexivity. Qed.

(* the content: all four Active, svc resolved to exporter 2's scope, the
   consumer registered at that key; the tied pair is not a failure *)
Example contentA : (tags (Some γA) [0;1;2;5;8;10], select Nat.eq_dec ΣR xprogEx γA svc, tool (Some γA) ([Rt 2], svc), tool (Some γA) ([Rt 4], state))
  = (Some [Some 2; Some 2; Some 2; Some 2; Some 2; Some 2], Some [Rt 2], Some (Some 42), Some (Some 42)).
Proof. vm_compute; reflexivity. Qed.
Example contentB : (tags (Some γB) [0;1;2;3;8;10], select Nat.eq_dec ΣR xprogEx γB svc, tool (Some γB) ([Rt 2], svc), tool (Some γB) ([Rt 4], state))
  = (Some [Some 2; Some 2; Some 2; Some 2; Some 2; Some 2], Some [Rt 2], Some (Some 42), Some (Some 42)).
Proof. vm_compute; reflexivity. Qed.

Lemma noneA n : fibers ΣR γA (11 + n) = None. Proof. vm_compute; reflexivity. Qed.
Lemma noneB n : fibers ΣR γB (11 + n) = None. Proof. vm_compute; reflexivity. Qed.

Ltac quiet_big Hn :=
  intros ℓ Hl; cbn in Hl; intuition (subst; unfold kstepEx; cbn [Scoped.kstep klab Calculus.step]; rewrite ?Hn; reflexivity).

Ltac small := intros ℓ Hl; cbn in Hl; intuition (subst; vm_compute; reflexivity).
Lemma quietA : kquiet Nat.eq_dec ΣR xprogEx γA.
Proof.
  intros n. do 11 (destruct n as [|n]; [small|]).
  pose proof (noneA n) as Hn; cbn [Nat.add] in Hn; quiet_big Hn.
Qed.
Lemma quietB : kquiet Nat.eq_dec ΣR xprogEx γB.
Proof.
  intros n. do 11 (destruct n as [|n]; [small|]).
  pose proof (noneB n) as Hn; cbn [Nat.add] in Hn; quiet_big Hn.
Qed.
Lemma nfA : NoFailed ΣR γA.
Proof.
  intros n f e H. do 11 (destruct n as [|n]; [vm_compute in H; try discriminate; injection H as <-; discriminate|]).
  pose proof (noneA n) as Hn; cbn [Nat.add] in Hn; congruence.
Qed.
Lemma nfB : NoFailed ΣR γB.
Proof.
  intros n f e H. do 11 (destruct n as [|n]; [vm_compute in H; try discriminate; injection H as <-; discriminate|]).
  pose proof (noneB n) as Hn; cbn [Nat.add] in Hn; congruence.
Qed.

Theorem e2e :
  SpawnConf.AgreeL ΣR (slab (sndd (mrun S0 [] msA)) ins) (slab (sndd (mrun S0 [] msB)) ins)
         (ScopedSpawn.norm Nat.eq_dec ΣR xprogEx γA) (ScopedSpawn.norm Nat.eq_dec ΣR xprogEx γB) /\
  (forall y, select Nat.eq_dec ΣR xprogEx γA y = select Nat.eq_dec ΣR xprogEx γB y /\
             tied Nat.eq_dec ΣR xprogEx γA y = tied Nat.eq_dec ΣR xprogEx γB y).
Proof.
  pose proof (mrun_kdrun _ _ _ _ _ runA) as RA; rewrite insA in RA.
  pose proof (mrun_kdrun _ _ _ _ _ runB) as RB; rewrite insB in RB.
  exact (kdynamic_confluence Nat.eq_dec ΣR xprogEx 2 ex_kHK rk 2 ex_Hrank ex_Hbnd ex_kTotal ex_kSub
           ex_Hwb ex_HUI ex_HTI ex_HRI ex_HCom ins γA γB _ _ RA RB quietA quietB nfA nfB).
Qed.


(** ** A provider does not meet itself *)
Module PrivateSelf.
  Definition body0 : @Prog nat ΣR nat :=
    PProvide (Σ := ΣR) 1 empty_reg
      (POp (Σ := ΣR) 1 (Register nat nat 7 42) (fun _ =>
         POp (Σ := ΣR) 1 (Lookup nat nat 7) (fun _ => PDone))).

  Definition xp (c : nat) : @XComponent nat ΣR nat :=
    @mkX nat ΣR nat [] [1] [] (fun _ => 0) body0 [] c.

  (* Under the new CoPair (disjoint provisions), no two operations of this
     program meet at all, so HRI and HCom hold vacuously. *)
  Lemma opat_key (x : XC) k a : OpAt ΣR k a (body ΣR (prog' Nat.eq_dec ΣR xp x)) -> k = (scope x, 1).
  Proof.
    cbn; intros H.
    inversion H; subst; clear H.
    match goal with H : OpAt _ _ _ _ |- _ => inversion H; subst; clear H end; [reflexivity|].
    match goal with H : OpAt _ _ _ _ |- _ => inversion H; subst; clear H end; [reflexivity|].
    match goal with H : OpAt _ _ _ _ |- _ => inversion H end.
  Qed.

  Theorem no_copair k a b : ~ CoPair ΣR (prog' Nat.eq_dec ΣR xp) k a b.
  Proof.
    intros (x & x' & Ha & Hb & Hd).
    apply opat_key in Ha; apply opat_key in Hb; subst k.
    apply (Hd (scope x, 1)); cbn; [left; reflexivity|].
    left; rewrite Hb; reflexivity.
  Qed.

End PrivateSelf.
