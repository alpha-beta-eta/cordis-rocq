(** * The three extensions at once: confluence with spawn

    [KeysTriple] composes optional dependencies, handler families and keys.
    A lifecycle step of the composition is a step of [KeysOptional] over
    the components with no handler ([oprogE None]) at every state where
    every inherited entry is resolved ([KeysTripleLive.ktstep_core_kostep]),
    and that holds along every execution under [TLinked] and [OptNotReq]
    ([KeysTripleLive.ttinv_step]). So a lifecycle run of the composition
    is a lifecycle run of [KeysOptional] ([ktlrun_kolrun]), and the
    confluence of [KeysOptionalSpawnB] applies ([ktspawn_confluence]): two
    lifecycle runs from a common state that end quiet with no fiber failed
    agree up to renaming once every Inactive fiber takes what its next
    begin would choose, and every exported name is resolved alike, with
    the same ties.

    As in the core, confluence is about lifecycle runs: reactions
    ([TReact]) are not in it. The spawn relation is [TSpawns] (what a body
    spawns under any presence, and every instance of a handler family).
    The hypotheses are those of [KeysOptionalSpawnB] for [oprogE None] and
    [TSpawns]: spawned components and handler instances may declare
    optional names. The only axiom is functional extensionality, which
    [KeysTripleLive.ktstep_core_kostep] already uses. Nothing in the core
    imports this file. *)

From Stdlib Require Import List PeanoNat Bool.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Recovery Progress Termination Confluence
  StateInv Episode StateConf SpawnConf CatalogExtension.
From CordisKeys Require Import Scoped ScopedTerm ScopedConf ScopedSpawn KeysOptional KeysIntersect KeysTriple
  KeysOptionalLive KeysOptionalConf KeysOptionalSpawn KeysOptionalSpawnB KeysTripleLive.
Import ListNotations.

Section KeysTripleConf.
  Context {N : Type} (N_eq_dec : forall x y : N, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}) {E : Type}.
  Context (tprog : C -> @TComponent N Σ C E).

  Local Notation CC := (@C' N C).
  Local Notation XC := (@XC N CC).
  Local Notation Key := (@Key N).
  Local Notation State := (@State Key Σ XC).
  Local Notation S := (St Σ).
  Local Notation kdec := (key_eq_dec N_eq_dec).
  Local Notation oN := (oprogE Σ tprog None).
  Local Notation ktstep := (KeysTriple.ktstep N_eq_dec Σ tprog).
  Local Notation kostep := (KeysOptional.kostep N_eq_dec Σ oN).
  Local Notation TSpawns := (TSpawns Σ tprog).
  Local Notation T := (tableK N_eq_dec Σ oN (KeysOptionalLive.rsX Σ oN)).
  Local Notation prog' := (Scoped.prog' N_eq_dec Σ T).
  (** ** Hypotheses *)
  Variable Kb : nat.
  Hypothesis tHK : forall c T, Termination.Bounded Σ Kb (tbody Σ (tprog c) T).
  Local Notation TTInv := (TTInv N_eq_dec Σ C_eq_dec tprog Kb).
  Variable orank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c d, OAbove Σ oN TSpawns c d -> orank c < orank d.
  Hypothesis Hbnd : forall c, orank c <= Rb.
  Hypothesis L : TLinked Σ tprog.
  Hypothesis Onr : KeysTriple.OptNotReq Σ tprog.
  Hypothesis tTotal : forall c T y, In y (tprivs Σ (tprog c) ++ texports Σ (tprog c)) ->
    AllDoneProv Σ y (tbody Σ (tprog c) T).

  Hypothesis Hwb : forall a t, WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : S),
    match run a t s, run a t' s with
    | None, None => True
    | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ s1 s2 /\ o1 = o2
    | _, _ => False
    end.
  Hypothesis HRI : forall (k : Key) (a b : Op Σ) (ta tb : nat) (g : S -> S), CoPair Σ prog' k a b -> ta <> tb ->
    yields (Σ := Σ) a ta g ->
    forall x, After (CoPair Σ prog' k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Hypothesis HCom : forall (k : Key) (a b : Op Σ) (ta tb : nat), CoPair Σ prog' k a b -> ta <> tb ->
    Commute (Σ := Σ) a ta b tb.

  (** ** Lifecycle runs of the composition *)
  Inductive KTLRun : State -> State -> Prop :=
  | ktlr_nil γ : KTLRun γ γ
  | ktlr_cons γ n ℓ γ1 γ2 : In ℓ (@lifecycle_labels C n) -> ktstep γ (TCore ℓ) = Some γ1 -> KTLRun γ1 γ2 ->
                            KTLRun γ γ2.

  Lemma ktlrun_kolrun (γ0 γ : State) :
    TTInv γ0 -> KTLRun γ0 γ -> KOLRun N_eq_dec Σ oN γ0 γ /\ TTInv γ.
  Proof.
    intros I0 R; induction R as [γ|γ n ℓ γ1 γ2 Hin Hs R IH]; [split; [constructor | exact I0]|].
    pose proof (ttinv_step N_eq_dec Σ C_eq_dec tprog Kb tHK L Onr γ γ1 _ I0 Hs) as I1.
    destruct (IH I1) as [R' I2]; split; [|exact I2].
    rewrite (ktstep_core_kostep N_eq_dec Σ tprog γ ℓ (rs_resolved Σ _ γ (proj2 I0))) in Hs.
    exact (kolr_cons N_eq_dec Σ oN γ n ℓ γ1 γ2 Hin Hs R').
  Qed.

  Definition ktquiet (γ : State) : Prop :=
    forall n ℓ, In ℓ (@lifecycle_labels C n) -> ktstep γ (TCore ℓ) = None.

  Lemma ktquiet_koquiet (γ : State) : TTInv γ -> ktquiet γ -> koquiet N_eq_dec Σ oN γ.
  Proof.
    intros I Q n ℓ Hin; rewrite <- (ktstep_core_kostep N_eq_dec Σ tprog γ ℓ (rs_resolved Σ _ γ (proj2 I))).
    exact (Q n ℓ Hin).
  Qed.

  (** ** Confluence with spawn *)
  Theorem ktspawn_confluence (γ0 γ1 γ2 : State) :
    OIB N_eq_dec Σ C_eq_dec oN TSpawns Kb γ0 -> TTInv γ0 ->
    KTLRun γ0 γ1 -> KTLRun γ0 γ2 ->
    ktquiet γ1 -> ktquiet γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    Agree Σ (onormB N_eq_dec Σ oN γ1) (onormB N_eq_dec Σ oN γ2) /\
    (forall y, Scoped.select N_eq_dec Σ T γ1 y = Scoped.select N_eq_dec Σ T γ2 y /\
               tied N_eq_dec Σ T γ1 y = tied N_eq_dec Σ T γ2 y).
  Proof.
    intros O0 I0 R1 R2 Q1 Q2 NF1 NF2.
    destruct (ktlrun_kolrun γ0 γ1 I0 R1) as [R1' I1].
    destruct (ktlrun_kolrun γ0 γ2 I0 R2) as [R2' I2].
    exact (kospawn_confluenceB N_eq_dec Σ C_eq_dec oN TSpawns (tsp_body Σ tprog) (tsp_reacts Σ tprog) Kb tHK
             orank Rb Hrank Hbnd Onr (osub_T Σ tprog L) tTotal Hwb HUI HTI HRI HCom
             γ0 γ1 γ2 O0 R1' R2' (ktquiet_koquiet γ1 I1 Q1) (ktquiet_koquiet γ2 I2 Q2) NF1 NF2).
  Qed.

  (** The theorem's hypotheses on the start state hold initially. *)
  Lemma ktstart_init : OIB N_eq_dec Σ C_eq_dec oN TSpawns Kb (@init Key Σ XC) /\ TTInv (@init Key Σ XC).
  Proof.
    split; [exact (oib_init N_eq_dec Σ C_eq_dec oN TSpawns Kb) | exact (ttinv_init N_eq_dec Σ C_eq_dec tprog Kb)].
  Qed.

  Corollary ktspawn_confluence_init (γ1 γ2 : State) :
    KTLRun (@init Key Σ XC) γ1 -> KTLRun (@init Key Σ XC) γ2 ->
    ktquiet γ1 -> ktquiet γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    Agree Σ (onormB N_eq_dec Σ oN γ1) (onormB N_eq_dec Σ oN γ2) /\
    (forall y, Scoped.select N_eq_dec Σ T γ1 y = Scoped.select N_eq_dec Σ T γ2 y /\
               tied N_eq_dec Σ T γ1 y = tied N_eq_dec Σ T γ2 y).
  Proof. apply ktspawn_confluence; [exact (proj1 ktstart_init) | exact (proj2 ktstart_init)]. Qed.
End KeysTripleConf.
