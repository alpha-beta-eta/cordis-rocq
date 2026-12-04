(** * Hygienic keys with external reads: termination, progress, confluence

    [KeysAsync.ka_tables]: under a world, the composition is the keys
    extension on the table [table_u kprog world] (bodies unfolded against
    the world). So every theorem of the keys extension, stated for any
    table, holds for the composition under every world. What is left is to
    discharge the obligations once for all worlds, on the extended
    programs ([kbody]):

    - [ka_rank]: the rank obligation [KAbove] of the unfolded table is
      implied by [KAAbove], read off the extended programs (a spawn under a
      read counts, whatever the world answers; [Async.spawn_unfold]);
    - [ka_sub]: the static obligation [kSub] likewise ([KASpawns]);
    - [ka_nospawn], [ka_total]: no spawn, every path to [Done] provides,
      read through reads ([Async.eadp_unfold]).

    Then, for every world: termination ([ka_termination],
    [ka_termination_reachable], [ka_no_infinite_run]), no deadlock
    ([ka_quiet_settled]), control confluence ([ka_control_confluence]) and
    confluence with spawn ([ka_spawn_confluence]; its service hypotheses
    read the table, so they are stated for the world at hand). Nothing in
    the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Recovery Progress Termination
  Confluence Episode SpawnConf.
From CordisKeys Require Import Scoped ScopedSafety ScopedTerm ScopedProgress ScopedConf ScopedSpawn KeysAsync.
From CordisErr Require Import Async.
Import ListNotations.

Section KeysAsyncLive.
  Context {N : Type} (N_eq_dec : forall x y : N, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Context (E R : Type).
  Context (kprog : C -> @KAComponent N Σ C E R).

  Local Notation tu world := (table_u Σ E R kprog world).
  Local Notation body c := (kbody Σ E R (kprog c)).
  Local Notation kglobals c :=
    (omap (fun d => match d with Global y => Some y | Local _ => None end) (kdeps Σ E R (kprog c))).

  (** ** Obligations, read off the extended programs *)
  Definition KASpawns (c c' : C) : Prop :=
    ESpawnIn Σ E R c' (body c) \/ In c' (kreacts Σ E R (kprog c)).

  Definition KAAbove (c c' : C) : Prop :=
    (exists y, In y (kprivs Σ E R (kprog c) ++ kexports Σ E R (kprog c)) /\
               In y (map dname (kdeps Σ E R (kprog c')))) \/ KASpawns c c'.

  Lemma ka_spawns world c c' : KSpawns Σ (tu world) c c' -> KASpawns c c'.
  Proof.
    intros [H|H]; [left | right; exact H].
    exact (spawn_unfold Σ E R (world c) c' _ H).
  Qed.

  Lemma ka_rank world c c' : KAbove Σ (tu world) c c' -> KAAbove c c'.
  Proof.
    intros [H|H]; [left; exact H | right; exact (ka_spawns world c c' H)].
  Qed.

  Lemma ka_globals world c : globals Σ (tu world) c = kglobals c.
  Proof. reflexivity. Qed.

  Section Obligations.
    Variable Kb : nat.
    Hypothesis EHK : forall c, EBounded Σ E R Kb (body c).
    Variable xrank : C -> nat.
    Variable Rb : nat.
    Hypothesis Hrank : forall c c', KAAbove c c' -> xrank c < xrank c'.
    Hypothesis Hbnd : forall c, xrank c <= Rb.

    Lemma ka_HK world : forall c, Termination.Bounded Σ Kb (Scoped.xbody Σ (tu world c)).
    Proof. intros c; exact (ka_bounded Σ E R kprog world c Kb (EHK c)). Qed.

    Lemma ka_Hrank world : forall c c', KAbove Σ (tu world) c c' -> xrank c < xrank c'.
    Proof. intros c c' H; exact (Hrank c c' (ka_rank world c c' H)). Qed.

    (** ** Termination, under every world *)
    Theorem ka_termination world (γ : @State (@Key N) Σ (@XC N C)) :
      KTInv N_eq_dec Σ (tu world) Kb γ -> Acc (KLStepRel N_eq_dec Σ (tu world) Kb) γ.
    Proof. exact (ktermination N_eq_dec Σ C_eq_dec (tu world) Kb (ka_HK world) xrank Rb (ka_Hrank world) Hbnd γ). Qed.

    Theorem ka_termination_reachable world (γ : @State (@Key N) Σ (@XC N C)) :
      KReachable N_eq_dec Σ (tu world) γ -> Acc (KLStepRel N_eq_dec Σ (tu world) Kb) γ.
    Proof.
      exact (ktermination_reachable N_eq_dec Σ C_eq_dec (tu world) Kb (ka_HK world) xrank Rb (ka_Hrank world) Hbnd γ).
    Qed.

    Theorem ka_no_infinite_run world (γ : @State (@Key N) Σ (@XC N C)) :
      KTInv N_eq_dec Σ (tu world) Kb γ ->
      ~ exists g : nat -> @State (@Key N) Σ (@XC N C), g 0 = γ /\
          forall i, exists n ℓ, In ℓ (@lifecycle_labels C n) /\ kstep N_eq_dec Σ (tu world) (g i) ℓ = Some (g (S i)).
    Proof. exact (kno_infinite_run N_eq_dec Σ C_eq_dec (tu world) Kb (ka_HK world) xrank Rb (ka_Hrank world) Hbnd γ). Qed.

    (** ** No deadlock, under every world *)
    Hypothesis kaSub : forall c c', KASpawns c c' -> forall y, In y (kglobals c') -> In y (kglobals c).

    Lemma ka_sub world : forall c c', KSpawns Σ (tu world) c c' ->
      forall y, In y (globals Σ (tu world) c') -> In y (globals Σ (tu world) c).
    Proof. intros c c' H; exact (kaSub c c' (ka_spawns world c c' H)). Qed.

    Theorem ka_quiet_settled world (γ : @State (@Key N) Σ (@XC N C)) :
      KInv N_eq_dec Σ (tu world) γ -> kquiet N_eq_dec Σ (tu world) γ -> ksettled N_eq_dec Σ (tu world) γ.
    Proof. exact (kquiet_settled N_eq_dec Σ (tu world) xrank Rb (ka_Hrank world) Hbnd (ka_sub world) γ). Qed.

    Theorem ka_quiet_settled_reachable world (γ : @State (@Key N) Σ (@XC N C)) :
      KReachable N_eq_dec Σ (tu world) γ -> kquiet N_eq_dec Σ (tu world) γ -> ksettled N_eq_dec Σ (tu world) γ.
    Proof.
      intros H; apply ka_quiet_settled; exact (kinv_reachable N_eq_dec Σ C_eq_dec (tu world) γ H).
    Qed.

    (** ** Control confluence, under every world *)
    Hypothesis kaNoSpawn : forall c c', ~ ESpawnIn Σ E R c' (body c).
    Hypothesis kaTotal : forall c y, In y (kprivs Σ E R (kprog c) ++ kexports Σ E R (kprog c)) ->
                                     EAllDoneProv Σ E R y (body c).

    Lemma ka_nospawn world : forall c c', ~ SpawnIn Σ c' (Scoped.xbody Σ (tu world c)).
    Proof. intros c c' H; exact (kaNoSpawn c c' (spawn_unfold Σ E R (world c) c' _ H)). Qed.

    Lemma ka_total world : forall c y, In y (Scoped.xprovs Σ (tu world) c) -> AllDoneProv Σ y (Scoped.xbody Σ (tu world c)).
    Proof. intros c y H; exact (ka_alldoneprov Σ E R kprog world c y (kaTotal c y H)). Qed.

    Theorem ka_control_confluence world (γ0 γ1 γ2 : @State (@Key N) Σ (@XC N C)) :
      KCInv N_eq_dec Σ (tu world) Kb γ0 ->
      KLRun N_eq_dec Σ (tu world) γ0 γ1 -> KLRun N_eq_dec Σ (tu world) γ0 γ2 ->
      kquiet N_eq_dec Σ (tu world) γ1 -> kquiet N_eq_dec Σ (tu world) γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
      (forall n, (exists f, fibers Σ γ1 n = Some f) <-> (exists f, fibers Σ γ2 n = Some f)) /\
      (forall n f1 f2, fibers Σ γ1 n = Some f1 -> fibers Σ γ2 n = Some f2 ->
         base (comp Σ f1) = base (comp Σ f2) /\ scope (comp Σ f1) = scope (comp Σ f2) /\
         env (comp Σ f1) = env (comp Σ f2) /\ is_active Σ (life Σ f1) = is_active Σ (life Σ f2) /\
         (is_active Σ (life Σ f1) = true -> sel (comp Σ f1) = sel (comp Σ f2))) /\
      (forall k, option_map (owner Σ) (binds Σ γ1 k) = option_map (owner Σ) (binds Σ γ2 k)) /\
      (forall y, candidates N_eq_dec Σ (tu world) γ1 y = candidates N_eq_dec Σ (tu world) γ2 y).
    Proof.
      apply (kcontrol_confluence N_eq_dec Σ (tu world) Kb (ka_HK world) xrank Rb (ka_Hrank world) Hbnd
               (ka_nospawn world) (ka_total world) (ka_sub world)).
    Qed.

    (** ** Confluence with spawn, under a world: the service hypotheses
        ([HRI], [HCom]) read the table, so they are for that world. *)
    Section Spawn.
      Variable world : C -> E -> option R.
      Hypothesis kaTotalS : forall c y, In y (kprivs Σ E R (kprog c) ++ kexports Σ E R (kprog c)) ->
                                        EAllDoneProv Σ E R y (body c).
      Hypothesis Hwb : forall a t, WellBehaved (Σ := Σ) a t.
      Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : St Σ) (g1 g2 : St Σ -> St Σ) (o1 o2 : Out Σ),
        run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
      Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : St Σ),
        match run a t s, run a t' s with
        | None, None => True
        | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ s1 s2 /\ o1 = o2
        | _, _ => False
        end.
      Hypothesis HRI : forall (k : @Key N) (a b : Op Σ) (ta tb : nat) (g : St Σ -> St Σ),
        CoPair Σ (Scoped.prog' N_eq_dec Σ (tu world)) k a b -> ta <> tb -> yields (Σ := Σ) a ta g ->
        forall x, After (CoPair Σ (Scoped.prog' N_eq_dec Σ (tu world)) k a) a ta x ->
        shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
      Hypothesis HCom : forall (k : @Key N) (a b : Op Σ) (ta tb : nat),
        CoPair Σ (Scoped.prog' N_eq_dec Σ (tu world)) k a b -> ta <> tb -> Commute (Σ := Σ) a ta b tb.

      Theorem ka_spawn_confluence (γ0 γ1 γ2 : @State (@Key N) Σ (@XC N C)) :
        PInv (key_eq_dec N_eq_dec) Σ (Scoped.prog' N_eq_dec Σ (tu world)) Kb γ0 -> SLInv Σ γ0 ->
        SI N_eq_dec Σ (tu world) γ0 ->
        KLRun N_eq_dec Σ (tu world) γ0 γ1 -> KLRun N_eq_dec Σ (tu world) γ0 γ2 ->
        kquiet N_eq_dec Σ (tu world) γ1 -> kquiet N_eq_dec Σ (tu world) γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
        Agree Σ (norm N_eq_dec Σ (tu world) γ1) (norm N_eq_dec Σ (tu world) γ2) /\
        (forall y, select N_eq_dec Σ (tu world) γ1 y = select N_eq_dec Σ (tu world) γ2 y /\
                   tied N_eq_dec Σ (tu world) γ1 y = tied N_eq_dec Σ (tu world) γ2 y).
      Proof.
        apply (kspawn_confluence N_eq_dec Σ (tu world) Kb (ka_HK world) xrank Rb (ka_Hrank world) Hbnd
                 (fun c y H => ka_alldoneprov Σ E R kprog world c y (kaTotalS c y H)) (ka_sub world)
                 Hwb HUI HTI HRI HCom).
      Qed.
    End Spawn.
  End Obligations.
End KeysAsyncLive.
