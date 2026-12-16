(** * Reloading only what a new configuration changes (docs/EDSL.md 10.35)

    Configuration is part of the outside world: a component reads it with
    [EExt], and a new configuration is a new world ([Async.v]). The core
    reads a change of world as the orchestrator replacing the component by
    one built against the new world (dispose, then insert). The runtime's
    [reconfigure] asks every remembered request again and replaces only
    the components whose answers changed; the rest keep running. This file
    shows that doing so agrees with replacing every component, that is
    with a fresh start against the new world.

    Components are named in a table that holds every version ever built
    (as in [Async.v], a new world gives a new component). A change of
    world sends each surviving root [c] to its version [rep c] against the
    new world; [chg c] says whether it changed, and an unchanged component
    is its own new version ([rep c = c]). The theorems hold for any [chg]
    and any [rep] with that property (and need [NoFailed]); the world does
    not appear in them. Reading [chg c] as "the answers changed" is a
    modeling convention, which [unfold_agree] justifies: when the new
    world unfolds the program to the same core program, [rep c = c] is
    the right choice.

    - [reconfigure_outcome]: what the selective reconfiguration leaves is
      a permutation of what the full one leaves;
    - [reconfigure_agree]: two executions, one replacing the changed roots
      only, the other replacing all of them, end in states that agree up
      to renaming (from [Orchestrator.dynamic_agree_perm]);
    - [reconfigure_static]: the selective one agrees with a fresh start
      that only inserts the new versions;
    - [unfold_agree] (with functional extensionality, for the continuations
      of operations): two worlds that answer alike every request a program
      can ask unfold it to the same core program.

    What [unfold_agree] asks is more than the runtime checks: the runtime
    compares the answers to the requests that were asked, along the paths
    taken; a request on a path not taken (behind an operation's result)
    is not compared, and is asked of the new world when the path is first
    taken. The two coincide when the requests come before any operation
    whose result decides which requests follow, as reading configuration
    at the start does. *)

From Stdlib Require Import List PeanoNat Bool Lia Permutation FunctionalExtensionality.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode StateConf SpawnConf Dynamic.
From Cordis Require Import Ext.Orchestrator.
From CordisErr Require Import Async.
Import ListNotations.

Section Reconfigure.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation S := (St Σ).
  Local Notation DRun := (DRun K_eq_dec Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).

  (** ** Which roots change, and their new versions *)
  Variable chg : C -> bool.
  Variable rep : C -> C.
  Hypothesis rep_same : forall c, chg c = false -> rep c = c.

  Lemma map_rep_unchanged l : map rep (filter (fun c => negb (chg c)) l) = filter (fun c => negb (chg c)) l.
  Proof.
    induction l as [|c l IH]; cbn; [reflexivity|].
    destruct (chg c) eqn:E; cbn; [exact IH|].
    rewrite (rep_same c E), IH; reflexivity.
  Qed.

  Lemma partition_perm (l : list C) :
    Permutation l (filter (fun c => negb (chg c)) l ++ filter chg l).
  Proof.
    induction l as [|c l IH]; cbn; [reflexivity|].
    destruct (chg c); cbn.
    - apply Permutation_cons_app, IH.
    - apply perm_skip, IH.
  Qed.

  (** The selective reconfiguration leaves the unchanged survivors as they
      were and the new versions of the changed ones; the full one leaves
      the new versions of all. *)
  Theorem reconfigure_outcome (l : list C) :
    Permutation (filter (fun c => negb (chg c)) l ++ map rep (filter chg l)) (map rep l).
  Proof.
    rewrite <- map_rep_unchanged, <- map_app.
    apply Permutation_map; symmetry; apply partition_perm.
  Qed.

  (** ** Through the core *)
  Variable Kb : nat.
  Hypothesis HK : forall c, Bounded Σ Kb (cbody c).
  Variable rank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Hypothesis Hbnd : forall c, rank c <= Rb.
  Hypothesis Total : forall c k, In k (cprovs c) -> AllDoneProv Σ k (cbody c).
  Hypothesis Hwb : forall a t, WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : S),
    match run a t s, run a t' s with
    | None, None => True
    | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ s1 s2 /\ o1 = o2
    | _, _ => False
    end.
  Hypothesis HRI : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : S -> S), CoPair Σ prog k a b -> ta <> tb ->
    yields (Σ := Σ) a ta g ->
    forall x, After (CoPair Σ prog k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Hypothesis HCom : forall (k : K) (a b : Op Σ) (ta tb : nat), CoPair Σ prog k a b -> ta <> tb ->
    Commute (Σ := Σ) a ta b tb.

  (** [l] are the survivors before the change of world. [ins1] replaces
      the changed ones, [ins2] all of them; any history before and any
      interleaving of lifecycle steps. *)
  Theorem reconfigure_agree (l : list C) ins1 ins2 (γ1 γ2 : State) rs1 rs2 :
    DRun (@init K Σ C) [] ins1 γ1 rs1 -> DRun (@init K Σ C) [] ins2 γ2 rs2 ->
    scomps ins1 = filter (fun c => negb (chg c)) l ++ map rep (filter chg l) ->
    scomps ins2 = map rep l ->
    quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    exists π : nat -> nat, (forall x y, π x = π y -> x = y) /\
      AgreeL Σ (slab rs1 ins1) (fun n => π (slab rs2 ins2 n)) γ1 γ2.
  Proof.
    intros R1 R2 E1 E2.
    apply (dynamic_agree_perm K_eq_dec Σ prog Kb HK rank Rb Hrank Hbnd Total Hwb HUI HTI HRI HCom
             ins1 ins2 γ1 γ2 rs1 rs2 R1 R2).
    unfold SameOutcome; rewrite E1, E2; apply reconfigure_outcome.
  Qed.

  (** The selective reconfiguration agrees with a fresh start against the
      new world: insert the new versions of the survivors, in order. *)
  Corollary reconfigure_static (l : list C) ins1 (γ1 γs : State) rs1 rss :
    DRun (@init K Σ C) [] ins1 γ1 rs1 ->
    DRun (@init K Σ C) [] (map IIns (map rep l)) γs rss ->
    scomps ins1 = filter (fun c => negb (chg c)) l ++ map rep (filter chg l) ->
    quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γs -> NoFailed Σ γ1 -> NoFailed Σ γs ->
    exists π : nat -> nat, (forall x y, π x = π y -> x = y) /\
      AgreeL Σ (slab rs1 ins1) (fun n => π (slab rss (map IIns (map rep l)) n)) γ1 γs.
  Proof.
    intros R1 Rs E1; apply (reconfigure_agree l ins1 _ γ1 γs rs1 rss R1 Rs E1).
    apply scomps_static.
  Qed.
End Reconfigure.

(** ** When a new world leaves a program as it was *)
Section SameUnfold.
  Context {K : Type} (Σ : Service) {C E R : Type}.

  Local Notation EProg := (@EProg K Σ C E R).

  (** [ρ] and [ρ'] answer alike every request [P] can ask, following the
      answers ([ρ]'s, the same as [ρ']'s) and every operation result. *)
  Fixpoint AskAgree (ρ ρ' : E -> option R) (P : EProg) : Prop :=
    match P with
    | EDone _ _ _ | EFail _ _ _ => True
    | EOp _ _ _ _ _ κ => forall o, AskAgree ρ ρ' (κ o)
    | EProvide _ _ _ _ _ P' | ESpawn _ _ _ _ P' => AskAgree ρ ρ' P'
    | EExt _ _ _ e κ => ρ e = ρ' e /\ forall r, AskAgree ρ ρ' (κ r)
    end.

  Theorem unfold_agree ρ ρ' P : AskAgree ρ ρ' P -> unfold Σ E R ρ P = unfold Σ E R ρ' P.
  Proof.
    induction P as [| |k a κ IH|k s P IH|c P IH|e κ IH]; cbn; intros H; try reflexivity.
    - f_equal; apply functional_extensionality; intros o; exact (IH o (H o)).
    - f_equal; exact (IH H).
    - f_equal; exact (IH H).
    - destruct H as [He H]; rewrite <- He.
      destruct (ρ e) as [r|]; [exact (IH r (H r)) | reflexivity].
  Qed.
End SameUnfold.
