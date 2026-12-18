(** * A persistent table by key and an atomic upgrade (research/components-dsu.md C2, steps 2–4)

    [Ext/Reload.v] puts a plugin's persistent data into its component
    name and makes every write an update, which restarts. This file adds
    what C2 asks beyond that: a persistent part of each key's state that
    the running plugin writes without an inverse and without a restart,
    kept by key across unloads, read by the next life that provides the
    key, and carried to a new version by an atomic upgrade.

    ** The model, and how it narrows C2

    C2 splits the service state into Sₑ × Sₚ inside the calculus: the
    persistent part rides in the binding, its operations log no inverse,
    and [UProv] stores it into a table by key. Done that way, the
    trajectory invariants ([EPInv], [Tr]) would have to learn that an
    initial state can come from the table, and the core's metatheory
    would have to be redone over a state whose undo leaves part of it
    behind. This file keeps the core as it is and places Sₚ next to it:

    - The table [pt : K -> V] is the persistent part of every key. While
      a key is bound, its provision's persistent part and the table's
      entry coincide (a key has one provision at a time), so a write goes
      straight to the entry and the save at [UProv] is the identity: the
      entry outlives the provision and the plugin.
    - A write [PWrite k f] applies [f] to the entry. It logs no inverse
      and touches no fiber: the calculus state, accumulators included,
      does not see it ([write_invisible]). C2 lets such writes occur only
      in reactions, whose timing the schedule decides; here a write is
      entered as an input at the point it happens, so the theorems take
      the sequence of writes, hence the table, as given (C2: "合流对持久部分
      一般不成立,只能以它为输入").
    - A version [c] reads the entries of its keys [pkeys c] when it is
      inserted: the component that runs is [(c, snap pt (pkeys c))], an
      [Ext/Reload.v] component whose data is that snapshot, checked by
      the version's [ok]. A life started by the calculus itself (a
      dependency coming back, [O-Restart]) keeps its component name and
      so the snapshot it was inserted with; re-reading the table takes an
      explicit [PReload p] (an update with the current snapshot).
      Reading at insertion stands in for reading at the first provide
      (C2's design) by an argument, not a theorem: an insertion of a
      version whose keys some present fiber may provide is refused
      ([conflict]), so by the time it happens the previous provider has
      left. But the model has no writer identity, and a [PWrite] to the
      version's keys may be entered between [PIns c] and [c]'s first
      provide; after such a write the two readings differ. They coincide
      when no such write comes in between (as when writes come only from
      the provider's own reactions, C2's convention, which the model does
      not express).
    - [PUpg p c' τ] is the atomic [O-Upgrade]: if plugin [p] is live, the
      entries of [c']'s keys become [τ k (pt k)], and [p]'s root is
      disposed and [(c', snap pt' (pkeys c'))] inserted, under the same
      plugin index; if [c'] refuses the migrated snapshot, nothing at all
      happens, the table included. [PMig ks τ] is the migration alone.
      "Atomic" means the decision is all or nothing; the execution is
      not: an accepted [PUpg] compiles to [IDis j; IIns (c', ...)], exactly
      as the decomposition does, so in the calculus there is still a
      window in which neither version provides the keys (the new root's
      insertion waits for the old fiber to leave).

    Inputs are translated ([pstep]) into the inputs of [Ext/Reload.v],
    whose compiler turns them into [Dynamic] inputs; the persistent table
    is threaded alongside. So every theorem of the core about orchestrated
    runs applies to the effect part as it is.

    ** Statements

    - Tiers 0, 1 and 2, on Sₑ: [persist_wf], [persist_live],
      [persist_recovery] (the core's
      recovery exactness, for the calculus state; the table is not part of
      it). Unloading, restarts, resets and insertions leave the table as
      it was ([table_keeps]); only writes and migrations change it.
    - Hayden's Theorem 1, the counterpart for this encoding: an accepted
      [PUpg p c' τ] has the same executions as [PDis p; PMig (pkeys c') τ;
      PIns c'] — the two compile to the same [Dynamic] inputs — and ends
      with the same table and the same survivors up to a permutation
      ([upgrade_decompose]). This holds only with the upgrade as the last
      input; it is not a congruence: the atomic upgrade keeps [c'] at
      plugin index [p], the decomposition leaves [p] empty and gives [c'] a
      fresh index, so a later input naming [p] ([PDis p], [PRestart p],
      [PReload p], another [PUpg p ...]) acts differently on the two (a
      later [PDis 0] distinguishes them: [PersistEx.upg_not_congruence];
      with the index renamed they agree again: [upg_renamed]). Hayden's
      theorem is about whole executions, so a full counterpart would need
      that renaming. The two differ in a second way when [c'] refuses the
      migrated data: the atomic upgrade is a no-op ([upgrade_atomic_noop]),
      while the decomposition has already disposed of [p] and migrated the
      table ([decompose_rejected]).
    - GJB96 validity ([PValid]) as τ's obligation: with it, and an entry
      the old version accepts, the upgrade always takes effect
      ([pupgrade_valid]). That the current entry is accepted is a bare
      premise on the current table: no obligation on writes ("writes keep
      to the schema") is formalized, and the old version having accepted
      its snapshot at insertion does not imply it, since a write can move
      the entry out of what the version accepts
      ([PersistEx.write_breaks_old_ok]).
    - Confluence with the table as input: a quiet, failure-free end agrees
      with a cold start of the survivors, each with the snapshot it read
      ([persist_static]); when every survivor read the final table
      ([Fresh]), with a cold start that reads the final table
      ([persist_cold]); two histories whose survivors are the same up to a
      permutation (same versions with the same snapshots) agree
      ([persist_agree_surv]): neither needs [Fresh] and their tables may
      differ, only what the survivors read matters
      ([PersistEx.stale_but_same]); in particular two histories whose
      survivors read the same table and agree on the versions agree
      ([persist_agree]). A write after the
      last read breaks [Fresh] ([ex_stale]): the end is then a start from
      the old data, which [Examples/WriteNoRestart.v] shows can differ, on
      states, from a start from the new.

    Values of the table are compared with [=], not a coarser ≃: the
    agreement of ends compares component names exactly, so a ≃ on values
    would have to be one that [prog] cannot tell apart, i.e. a quotient of
    [V] taken beforehand. τ respects pointwise equality of tables
    ([migrate_ext]). Not covered: reads of the table by a running life
    (docs/PROPERTIES.md 4.7, R5, deferred), and persistent writes performed inside the
    calculus rather than entered as inputs. *)

From Stdlib Require Import List PeanoNat Bool Lia Permutation.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Recovery
  Termination Progress Confluence SpawnConf Dynamic Summary.
From Cordis Require Import Ext.Orchestrator Ext.Reload.
Import ListNotations.

Section Table.
  Context {K V C0 : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  (** The keys whose persistent part a version reads (its provided keys). *)
  Context (pkeys : C0 -> list K).
  Local Notation D := (list (K * V)).
  (** The check a version applies to the snapshot it reads. *)
  Context (ok : C0 -> D -> bool).

  Definition PT : Type := K -> V.

  Definition snap (pt : PT) (ks : list K) : D := map (fun k => (k, pt k)) ks.
  Definition inb (k : K) (ks : list K) : bool :=
    existsb (fun k' => if K_eq_dec k k' then true else false) ks.
  Definition migrate (ks : list K) (τ : K -> V -> V) (pt : PT) : PT :=
    fun k => if inb k ks then τ k (pt k) else pt k.
  Definition write (k : K) (f : V -> V) (pt : PT) : PT :=
    fun k' => if K_eq_dec k' k then f (pt k') else pt k'.

  Lemma snap_ext pt1 pt2 ks : (forall k, pt1 k = pt2 k) -> snap pt1 ks = snap pt2 ks.
  Proof. intros E; apply map_ext; intros k; rewrite E; reflexivity. Qed.

  (** τ respects pointwise equality of tables. *)
  Lemma migrate_ext ks τ pt1 pt2 : (forall k, pt1 k = pt2 k) -> forall k, migrate ks τ pt1 k = migrate ks τ pt2 k.
  Proof. intros E k; unfold migrate; rewrite E; reflexivity. Qed.

  Inductive PInput : Type :=
  | PIns (c : C0)
  | PDis (p : nat)
  | PRestart (p : nat)
  | PReset (p : nat)
  | PReload (p : nat)                      (* re-read the table: an update *)
  | PWrite (k : K) (f : V -> V)            (* a persistent write, no inverse *)
  | PMig (ks : list K) (τ : K -> V -> V)   (* migrate entries, alone *)
  | PUpg (p : nat) (c : C0) (τ : K -> V -> V).  (* O-Upgrade *)

  Local Notation UInput := (@UInput C0 D).
  Definition PSt : Type := (PT * list UInput)%type.

  Definition entry (us : list UInput) (p : nat) := nth_error (utab ok us) p.

  Definition pstep (s : PSt) (x : PInput) : PSt :=
    let '(pt, us) := s in
    match x with
    | PIns c => (pt, us ++ [UIns c (snap pt (pkeys c))])
    | PDis p => (pt, us ++ [UDis p])
    | PRestart p => (pt, us ++ [URestart p])
    | PReset p => (pt, us ++ [UReset p])
    | PReload p =>
        match entry us p with
        | Some (Some (_, c, _)) => (pt, us ++ [UUpd p (snap pt (pkeys c))])
        | _ => (pt, us)
        end
    | PWrite k f => (write k f pt, us)
    | PMig ks τ => (migrate ks τ pt, us)
    | PUpg p c' τ =>
        match entry us p with
        | Some (Some _) =>
            let pt' := migrate (pkeys c') τ pt in
            if ok c' (snap pt' (pkeys c'))
            then (pt', us ++ [UUpg p c' (fun _ => snap pt' (pkeys c'))])
            else (pt, us)
        | _ => (pt, us)
        end
    end.

  Context (pt0 : PT).

  Definition pfold (ins : list PInput) : PSt := fold_left pstep ins (pt0, []).
  Definition ptab (ins : list PInput) : PT := fst (pfold ins).
  Definition pcomp (ins : list PInput) : list UInput := snd (pfold ins).
  Definition pcompile (ins : list PInput) := compile ok (pcomp ins).
  Definition psurvivors (ins : list PInput) := survivors ok (pcomp ins).
  Definition pversions (ins : list PInput) : list C0 := map fst (psurvivors ins).

  Lemma pfold_app ins xs : pfold (ins ++ xs) = fold_left pstep xs (pfold ins).
  Proof. unfold pfold; apply fold_left_app. Qed.

  (** ** Writes do not reach the calculus *)
  Lemma write_invisible ins k f :
    pcomp (ins ++ [PWrite k f]) = pcomp ins /\ ptab (ins ++ [PWrite k f]) = write k f (ptab ins).
  Proof. unfold pcomp, ptab; rewrite pfold_app; destruct (pfold ins) as [pt us]; split; reflexivity. Qed.

  Corollary write_compile ins k f : pcompile (ins ++ [PWrite k f]) = pcompile ins.
  Proof. unfold pcompile; rewrite (proj1 (write_invisible ins k f)); reflexivity. Qed.

  (** ** Only writes and migrations change the table *)
  Lemma table_keeps ins x :
    (forall k f, x <> PWrite k f) -> (forall ks τ, x <> PMig ks τ) -> (forall p c τ, x <> PUpg p c τ) ->
    ptab (ins ++ [x]) = ptab ins.
  Proof.
    intros H1 H2 H3; unfold ptab; rewrite pfold_app; destruct (pfold ins) as [pt us].
    destruct x as [c|p|p|p|p|k f|ks τ|p c τ]; cbn [fold_left pstep fst]; try reflexivity.
    - destruct (entry us p) as [[[[j c] d]|]|]; reflexivity.
    - exfalso; exact (H1 k f eq_refl).
    - exfalso; exact (H2 ks τ eq_refl).
    - exfalso; exact (H3 p c τ eq_refl).
  Qed.

  (** A version reads the table as it is when it is inserted. *)
  Lemma reads_table ins c : pcomp (ins ++ [PIns c]) = pcomp ins ++ [UIns c (snap (ptab ins) (pkeys c))].
  Proof. unfold pcomp, ptab; rewrite pfold_app; destruct (pfold ins) as [pt us]; reflexivity. Qed.

  (** ** The atomic upgrade against its decomposition *)
  Local Notation optl := (fun e : Entry => match e with Some (j, c, d) => [(j, (c, d))] | None => [] end).

  Lemma pick_app (l1 l2 : list (@Entry C0 D)) : pick (l1 ++ l2) = pick l1 ++ pick l2.
  Proof. unfold pick; apply flat_map_app. Qed.

  Lemma pick_upd_perm (tab : list (@Entry C0 D)) p e :
    p < length tab -> Permutation (pick (upd tab p (Some e))) (pick (upd tab p None ++ [Some e])).
  Proof.
    revert p; induction tab as [|a tab IH]; intros [|p] Hp; cbn in Hp; try lia.
    - cbn [upd app]; destruct e as [[j c] d].
      change (pick (Some (j, c, d) :: tab)) with ((j, (c, d)) :: pick tab).
      change (pick (None :: (tab ++ [Some (j, c, d)]))) with (pick (tab ++ [Some (j, c, d)])).
      rewrite pick_app; apply Permutation_cons_append.
    - cbn [upd app]; change (pick (a :: upd tab p (Some e))) with (optl a ++ pick (upd tab p (Some e))).
      change (pick (a :: (upd tab p None ++ [Some e]))) with (optl a ++ pick (upd tab p None ++ [Some e])).
      apply Permutation_app_head, IH; lia.
  Qed.

  Lemma compile_app (us xs : list UInput) : compile ok (us ++ xs) = snd (fold_left (cstep ok) xs (cfold ok us)).
  Proof. unfold compile, cfold; rewrite fold_left_app; reflexivity. Qed.

  Lemma utab_app' (us xs : list UInput) : utab ok (us ++ xs) = fst (fst (fold_left (cstep ok) xs (cfold ok us))).
  Proof. unfold utab, cfold; rewrite fold_left_app; reflexivity. Qed.

  (** Hayden's Theorem 1 for this encoding: an accepted [O-Upgrade], as the
      last input, has the executions of dispose, migrate, insert. Not a
      congruence: the upgrade keeps plugin index [p], the decomposition
      gives [c'] a fresh index, so later inputs naming [p] tell them apart
      ([PersistEx.upg_not_congruence]). *)
  Theorem upgrade_decompose ins p j c d c' τ :
    entry (pcomp ins) p = Some (Some (j, c, d)) ->
    ok c' (snap (migrate (pkeys c') τ (ptab ins)) (pkeys c')) = true ->
    pcompile (ins ++ [PUpg p c' τ]) = pcompile (ins ++ [PDis p; PMig (pkeys c') τ; PIns c']) /\
    ptab (ins ++ [PUpg p c' τ]) = ptab (ins ++ [PDis p; PMig (pkeys c') τ; PIns c']) /\
    Permutation (psurvivors (ins ++ [PUpg p c' τ])) (psurvivors (ins ++ [PDis p; PMig (pkeys c') τ; PIns c'])).
  Proof.
    unfold pcompile, psurvivors, ptab, pcomp, entry; rewrite !pfold_app.
    destruct (pfold ins) as [pt us]; cbn [fst snd]; intros E Ok.
    cbn [fold_left pstep]; unfold entry; rewrite E, Ok; cbn [fst snd].
    set (d' := snap (migrate (pkeys c') τ pt) (pkeys c')) in *.
    unfold utab in E; unfold survivors, utab; rewrite <- app_assoc; cbn [app].
    rewrite !compile_app; unfold cfold in E |- *; rewrite !fold_left_app.
    destruct (fold_left (cstep ok) us ([], 0, [])) as [[tab m] out]; cbn [fst] in E.
    cbn [fold_left cstep]; rewrite E; cbn [cstep]; rewrite Ok; cbn [fst snd].
    split; [rewrite <- app_assoc; reflexivity|split; [reflexivity|]].
    apply Permutation_map, pick_upd_perm; exact (nth_some_lt _ _ _ E).
  Qed.

  (** The executions of the two are the same (the upgrade being the last
      input). *)
  Corollary upgrade_same_runs Kx (Σ : Service) (prog : C0 * D -> @Component Kx Σ (C0 * D))
      (Kx_eq_dec : forall x y : Kx, {x = y} + {x <> y}) ins p j c d c' τ γ rs :
    entry (pcomp ins) p = Some (Some (j, c, d)) ->
    ok c' (snap (migrate (pkeys c') τ (ptab ins)) (pkeys c')) = true ->
    Dynamic.DRun Kx_eq_dec Σ prog (@init Kx Σ (C0 * D)) [] (pcompile (ins ++ [PUpg p c' τ])) γ rs <->
    Dynamic.DRun Kx_eq_dec Σ prog (@init Kx Σ (C0 * D)) [] (pcompile (ins ++ [PDis p; PMig (pkeys c') τ; PIns c'])) γ rs.
  Proof. intros E Ok; rewrite (proj1 (upgrade_decompose ins p j c d c' τ E Ok)); reflexivity. Qed.

  (** A refused upgrade is a no-op, table included. *)
  Theorem upgrade_atomic_noop ins p c' τ :
    (forall j c d, entry (pcomp ins) p = Some (Some (j, c, d)) ->
       ok c' (snap (migrate (pkeys c') τ (ptab ins)) (pkeys c')) = false) ->
    pfold (ins ++ [PUpg p c' τ]) = pfold ins.
  Proof.
    unfold ptab, pcomp; rewrite pfold_app; destruct (pfold ins) as [pt us]; cbn [fst snd]; intros H.
    cbn [fold_left pstep]; destruct (entry us p) as [[[[j c] d]|]|] eqn:E; [|reflexivity..].
    rewrite (H j c d eq_refl); reflexivity.
  Qed.

  (** The decomposition, refused, has already lost the plugin and
      migrated the table. *)
  Theorem decompose_rejected ins p c' τ :
    ok c' (snap (migrate (pkeys c') τ (ptab ins)) (pkeys c')) = false ->
    psurvivors (ins ++ [PDis p; PMig (pkeys c') τ; PIns c']) = psurvivors (ins ++ [PDis p]) /\
    ptab (ins ++ [PDis p; PMig (pkeys c') τ; PIns c']) = migrate (pkeys c') τ (ptab ins).
  Proof.
    unfold psurvivors, ptab, pcomp; rewrite !pfold_app; destruct (pfold ins) as [pt us]; cbn [fst snd]; intros Ko.
    cbn [fold_left pstep fst snd]; split; [|reflexivity].
    unfold survivors; rewrite (utab_app' (us ++ [UDis p])); unfold cfold.
    destruct (fold_left (cstep ok) (us ++ [UDis p]) ([], 0, [])) as [[tab m] out] eqn:Ef.
    cbn [fold_left cstep]; rewrite Ko; cbn [fst].
    unfold utab, cfold; rewrite Ef; reflexivity.
  Qed.

  (** ** Validity (Gupta, Jalote and Barua) as τ's obligation *)
  Definition PValid (c c' : C0) (τ : K -> V -> V) : Prop :=
    forall pt, ok c (snap pt (pkeys c)) = true -> ok c' (snap (migrate (pkeys c') τ pt) (pkeys c')) = true.

  (** With a valid τ, and an entry the old version accepts, an upgrade
      takes effect. The second premise is on the current table as it is;
      nothing here says which writes preserve it. *)
  Corollary pupgrade_valid ins p j c d c' τ :
    entry (pcomp ins) p = Some (Some (j, c, d)) -> PValid c c' τ -> ok c (snap (ptab ins) (pkeys c)) = true ->
    ptab (ins ++ [PUpg p c' τ]) = migrate (pkeys c') τ (ptab ins) /\
    vw (utab ok (pcomp (ins ++ [PUpg p c' τ]))) =
      upd (vw (utab ok (pcomp ins))) p (Some (c', snap (migrate (pkeys c') τ (ptab ins)) (pkeys c'))).
  Proof.
    intros E Vd Oc; pose proof (Vd _ Oc) as Ok; revert E Ok.
    unfold ptab, pcomp; rewrite pfold_app; destruct (pfold ins) as [pt us]; cbn [fst snd]; intros E Ok.
    cbn [fold_left pstep]; unfold entry in E |- *; rewrite E, Ok; cbn [fst snd]; split; [reflexivity|].
    exact (upgrade_takes ok us p j c d c' (fun _ => snap (migrate (pkeys c') τ pt) (pkeys c')) E Ok).
  Qed.

  (** ** Survivors that read the final table *)
  Definition cold (pt : PT) (cs : list C0) : list (C0 * D) := map (fun c => (c, snap pt (pkeys c))) cs.

  Definition Fresh (ins : list PInput) : Prop :=
    Forall (fun x => snd x = snap (ptab ins) (pkeys (fst x))) (psurvivors ins).

  Lemma fresh_cold ins : Fresh ins -> psurvivors ins = cold (ptab ins) (pversions ins).
  Proof.
    unfold Fresh, pversions, cold; generalize (psurvivors ins); intros l F.
    induction F as [|[c d] l Hx F IH]; cbn in *; [reflexivity|rewrite <- IH, Hx; reflexivity].
  Qed.
End Table.

Section Persist.
  Context {K V C0 : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Local Notation D := (list (K * V)).
  Context (Σ : Service) (prog : C0 * D -> @Component K Σ (C0 * D)).
  Local Notation C := (C0 * D)%type.
  Local Notation State := (@State K Σ C).
  Local Notation S := (St Σ).
  Context (pkeys : C0 -> list K) (ok : C0 -> D -> bool) (pt0 : K -> V).

  Variable Kb : nat.
  Hypothesis HK : forall c, Bounded Σ Kb (body Σ (prog c)).
  Variable rank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Hypothesis Hbnd : forall c, rank c <= Rb.
  Hypothesis Total : forall c k, In k (provs Σ (prog c)) -> AllDoneProv Σ k (body Σ (prog c)).
  Hypothesis Hwb : forall a t, WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : S),
    match run a t s, run a t' s with
    | None, None => True
    | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ s1 s2 /\ o1 = o2
    | _, _ => False
    end.
  Hypothesis HRI : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : S -> S), (@CoPair K Σ C prog) k a b -> ta <> tb ->
    yields (Σ := Σ) a ta g ->
    forall x, After ((@CoPair K Σ C prog) k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Hypothesis HCom : forall (k : K) (a b : Op Σ) (ta tb : nat), (@CoPair K Σ C prog) k a b -> ta <> tb ->
    Commute (Σ := Σ) a ta b tb.

  Local Notation DRun := (Dynamic.DRun K_eq_dec Σ prog (@init K Σ C) []).
  Local Notation quiet := (quiet K_eq_dec Σ prog).
  Local Notation pcompile := (pcompile K_eq_dec pkeys ok pt0).
  Local Notation psurvivors := (psurvivors K_eq_dec pkeys ok pt0).
  Local Notation pversions := (pversions K_eq_dec pkeys ok pt0).
  Local Notation ptab := (ptab K_eq_dec pkeys ok pt0).
  Local Notation pcomp := (pcomp K_eq_dec pkeys ok pt0).
  Local Notation Fresh := (Fresh K_eq_dec pkeys ok pt0).
  Local Notation cold := (cold pkeys).

  (** A quiet, failure-free end agrees with a cold start of the
      survivors, each with the snapshot it read. *)
  Theorem persist_static ins (γ γs : State) rs rss :
    DRun (pcompile ins) γ rs -> DRun (map IIns (psurvivors ins)) γs rss ->
    quiet γ -> quiet γs -> NoFailed Σ γ -> NoFailed Σ γs ->
    exists π : nat -> nat, (forall x y, π x = π y -> x = y) /\
      AgreeL Σ (slab rs (pcompile ins)) (fun n => π (slab rss (map IIns (psurvivors ins)) n)) γ γs.
  Proof.
    exact (update_static K_eq_dec Σ prog ok Kb HK rank Rb Hrank Hbnd Total Hwb HUI HTI HRI HCom (pcomp ins) γ γs rs rss).
  Qed.

  (** When every survivor read the final table, the end is a cold start
      from the final table. *)
  Theorem persist_cold ins (γ γs : State) rs rss :
    Fresh ins ->
    DRun (pcompile ins) γ rs -> DRun (map IIns (cold (ptab ins) (pversions ins))) γs rss ->
    quiet γ -> quiet γs -> NoFailed Σ γ -> NoFailed Σ γs ->
    exists π : nat -> nat, (forall x y, π x = π y -> x = y) /\
      AgreeL Σ (slab rs (pcompile ins)) (fun n => π (slab rss (map IIns (cold (ptab ins) (pversions ins))) n)) γ γs.
  Proof. intros F; rewrite <- (fresh_cold K_eq_dec pkeys ok pt0 ins F); exact (persist_static ins γ γs rs rss). Qed.

  (** Two histories whose survivors (versions with the snapshots they
      read) are the same up to a permutation agree. No [Fresh] and no equal
      tables: the survivors may have read stale snapshots, and the tables
      may differ. *)
  Theorem persist_agree_surv ins1 ins2 (γ1 γ2 : State) rs1 rs2 :
    Permutation (psurvivors ins1) (psurvivors ins2) ->
    DRun (pcompile ins1) γ1 rs1 -> DRun (pcompile ins2) γ2 rs2 ->
    quiet γ1 -> quiet γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    exists π : nat -> nat, (forall x y, π x = π y -> x = y) /\
      AgreeL Σ (slab rs1 (pcompile ins1)) (fun n => π (slab rs2 (pcompile ins2) n)) γ1 γ2.
  Proof.
    exact (update_agree K_eq_dec Σ prog ok Kb HK rank Rb Hrank Hbnd Total Hwb HUI HTI HRI HCom (pcomp ins1) (pcomp ins2) γ1 γ2 rs1 rs2).
  Qed.

  (** Two histories whose survivors read the same table and agree on the
      versions, in any order, agree: a special case of
      [persist_agree_surv]. *)
  Theorem persist_agree ins1 ins2 (γ1 γ2 : State) rs1 rs2 :
    Fresh ins1 -> Fresh ins2 -> Permutation (pversions ins1) (pversions ins2) ->
    (forall k, ptab ins1 k = ptab ins2 k) ->
    DRun (pcompile ins1) γ1 rs1 -> DRun (pcompile ins2) γ2 rs2 ->
    quiet γ1 -> quiet γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    exists π : nat -> nat, (forall x y, π x = π y -> x = y) /\
      AgreeL Σ (slab rs1 (pcompile ins1)) (fun n => π (slab rs2 (pcompile ins2) n)) γ1 γ2.
  Proof.
    intros F1 F2 Pm Et.
    apply persist_agree_surv.
    rewrite (fresh_cold K_eq_dec pkeys ok pt0 ins1 F1), (fresh_cold K_eq_dec pkeys ok pt0 ins2 F2).
    unfold cold; rewrite (map_ext (fun c => (c, snap (ptab ins1) (pkeys c))) (fun c => (c, snap (ptab ins2) (pkeys c))))
      by (intros c; rewrite (snap_ext _ _ _ Et); reflexivity).
    apply Permutation_map, Pm.
  Qed.
End Persist.

Section Tiers.
  Context {K V C0 : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Local Notation D := (list (K * V)).
  Context (Σ : Service) (prog : C0 * D -> @Component K Σ (C0 * D)).
  Context (pkeys : C0 -> list K) (ok : C0 -> D -> bool) (pt0 : K -> V).
  Local Notation C := (C0 * D)%type.
  Local Notation State := (@State K Σ C).
  Local Notation pcompile := (pcompile K_eq_dec pkeys ok pt0).

  (** Tier 0: these runs are orchestrations; the table rides beside them. *)
  Theorem persist_wf ins (γ : State) rs :
    Dynamic.DRun K_eq_dec Σ prog (@init K Σ C) [] (pcompile ins) γ rs -> WF K_eq_dec Σ prog γ.
  Proof. exact (reload_wf K_eq_dec Σ prog ok (pcomp K_eq_dec pkeys ok pt0 ins) γ rs). Qed.

  (** Tier 1: after the last input, lifecycle steps terminate, and a state
      where none applies is settled ([orch_live] on the compiled inputs). *)
  Theorem persist_live Kb rank Rb ins (γ : State) rs :
    Obligations Σ prog Kb rank Rb ->
    Dynamic.DRun K_eq_dec Σ prog (@init K Σ C) [] (pcompile ins) γ rs ->
    NoInfiniteRun K_eq_dec Σ prog γ /\ (quiet K_eq_dec Σ prog γ -> settled Σ prog γ).
  Proof. exact (orch_live K_eq_dec Σ prog Kb rank Rb (pcompile ins) γ rs). Qed.

  (** Tier 2 on Sₑ: a fiber that is not installed left no trace in the
      calculus state; the persistent table is not part of it, and
      unloading does not change it ([table_keeps]). *)
  Theorem persist_recovery G n ins (γ : State) rs :
    Revertible Σ G -> Covers Σ prog G -> Dynamic.DRun K_eq_dec Σ prog (@init K Σ C) [] (pcompile ins) γ rs ->
    match fibers Σ γ n with Some f => is_installed Σ (life Σ f) = false | None => True end ->
    (exists ls σ, shadow_run K_eq_dec Σ prog n (@init K Σ C) ls (fun _ => None) = Some (γ, σ)) /\
    forall ls σ,
      shadow_run K_eq_dec Σ prog n (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
      forall k, match binds Σ γ k, σ k with
                | Some b, Some s => bst Σ b ≃ s
                | None, None => True
                | _, _ => False
                end.
  Proof. exact (reload_recovery K_eq_dec Σ prog ok G n (pcomp K_eq_dec pkeys ok pt0 ins) γ rs). Qed.
End Tiers.

(** ** Examples, computed

    One key 0, values in [nat], every version reads key 0. Version 1
    accepts only values below 100; the others accept everything. *)
Module PersistEx.
  Definition pk (_ : nat) : list nat := [0].
  Definition okx (c : nat) (d : list (nat * nat)) : bool :=
    match c with 1 => forallb (fun kv => snd kv <? 100) d | _ => true end.
  Definition t0 : nat -> nat := fun _ => 0.

  Local Notation pcompile := (pcompile Nat.eq_dec pk okx t0).
  Local Notation psurvivors := (psurvivors Nat.eq_dec pk okx t0).
  Local Notation ptab := (ptab Nat.eq_dec pk okx t0).

  (** Write 5 without a restart, then upgrade to version 1 multiplying by
      10: the new version starts from the migrated entry. *)
  Example ex_upgrade :
    pcompile [PIns 0; PWrite 0 (fun v => v + 5); PUpg 0 1 (fun _ v => v * 10)] =
      [IIns (0, [(0, 0)]); IDis 0; IIns (1, [(0, 50)])] /\
    ptab [PIns 0; PWrite 0 (fun v => v + 5); PUpg 0 1 (fun _ v => v * 10)] 0 = 50.
  Proof. split; reflexivity. Qed.

  (** The entry outlives the plugin: another version providing key 0
      later reads what the first one wrote. *)
  Example ex_handover :
    pcompile [PIns 0; PWrite 0 (fun v => v + 5); PDis 0; PIns 2] =
      [IIns (0, [(0, 0)]); IDis 0; IIns (2, [(0, 5)])].
  Proof. reflexivity. Qed.

  (** Version 1 refuses 200: the atomic upgrade does nothing, the old
      version keeps running and the entry stays 20; the decomposition has
      disposed of the plugin and migrated the entry. *)
  Example ex_rollback :
    let h := [PIns 0; PWrite 0 (fun v => v + 20)] in
    pcompile (h ++ [PUpg 0 1 (fun _ v => v * 10)]) = [IIns (0, [(0, 0)])] /\
    psurvivors (h ++ [PUpg 0 1 (fun _ v => v * 10)]) = [(0, [(0, 0)])] /\
    ptab (h ++ [PUpg 0 1 (fun _ v => v * 10)]) 0 = 20 /\
    pcompile (h ++ [PDis 0; PMig [0] (fun _ v => v * 10); PIns 1]) = [IIns (0, [(0, 0)]); IDis 0] /\
    psurvivors (h ++ [PDis 0; PMig [0] (fun _ v => v * 10); PIns 1]) = [] /\
    ptab (h ++ [PDis 0; PMig [0] (fun _ v => v * 10); PIns 1]) 0 = 200.
  Proof. cbn zeta; repeat split; reflexivity. Qed.

  (** A write after the last read: the survivor runs on the old entry,
      not the final one, so [Fresh] fails; a reload restores it. *)
  Example ex_stale :
    psurvivors [PIns 0; PWrite 0 S] = [(0, [(0, 0)])] /\
    cold pk (ptab [PIns 0; PWrite 0 S]) [0] = [(0, [(0, 1)])] /\
    ~ Fresh Nat.eq_dec pk okx t0 [PIns 0; PWrite 0 S] /\
    Fresh Nat.eq_dec pk okx t0 [PIns 0; PWrite 0 S; PReload 0].
  Proof.
    split; [reflexivity|split; [reflexivity|split]].
    - unfold Fresh; change (psurvivors [PIns 0; PWrite 0 S]) with [(0, [(0, 0)])].
      intros F; inversion F as [|x l Hx _ Ex]; discriminate Hx.
    - unfold Fresh; change (psurvivors [PIns 0; PWrite 0 S; PReload 0]) with [(0, [(0, 1)])].
      repeat constructor.
  Qed.

  (** [upgrade_decompose] is not a congruence: the atomic upgrade keeps
      plugin index 0, the decomposition gives version 2 the fresh index 1,
      so a later [PDis 0] disposes of the new version in one and of nothing
      in the other. *)
  Example upg_not_congruence :
    pcompile [PIns 0; PUpg 0 2 (fun _ v => v); PDis 0] =
      [IIns (0, [(0, 0)]); IDis 0; IIns (2, [(0, 0)]); IDis 1] /\
    pcompile [PIns 0; PDis 0; PMig [0] (fun _ v => v); PIns 2; PDis 0] =
      [IIns (0, [(0, 0)]); IDis 0; IIns (2, [(0, 0)])] /\
    psurvivors [PIns 0; PUpg 0 2 (fun _ v => v); PDis 0] = [] /\
    psurvivors [PIns 0; PDis 0; PMig [0] (fun _ v => v); PIns 2; PDis 0] = [(2, [(0, 0)])].
  Proof. repeat split; reflexivity. Qed.

  (** With the later input renamed to the fresh index, the two agree again. *)
  Example upg_renamed :
    pcompile [PIns 0; PDis 0; PMig [0] (fun _ v => v); PIns 2; PDis 1] =
      [IIns (0, [(0, 0)]); IDis 0; IIns (2, [(0, 0)]); IDis 1].
  Proof. reflexivity. Qed.

  (** [pupgrade_valid]'s premise that the old version accepts the current
      entry is not implied by its having accepted its snapshot: version 1
      accepted 0, a write moved the entry to 200. *)
  Example write_breaks_old_ok :
    okx 1 (snap (fun _ => 0) [0]) = true /\
    okx 1 (snap (ptab [PIns 1; PWrite 0 (fun v => v + 200)]) (pk 1)) = false.
  Proof. split; reflexivity. Qed.

  (** Two histories with different final tables, neither [Fresh], whose
      survivors read the same snapshot: [persist_agree_surv] applies to
      them, [persist_agree] does not. *)
  Example stale_but_same :
    psurvivors [PIns 0; PWrite 0 S] = psurvivors [PIns 0; PWrite 0 (fun v => v + 2)] /\
    ptab [PIns 0; PWrite 0 S] 0 <> ptab [PIns 0; PWrite 0 (fun v => v + 2)] 0 /\
    ~ Fresh Nat.eq_dec pk okx t0 [PIns 0; PWrite 0 S] /\
    ~ Fresh Nat.eq_dec pk okx t0 [PIns 0; PWrite 0 (fun v => v + 2)].
  Proof.
    split; [reflexivity|]; split; [cbv; discriminate|]; split;
      unfold Fresh; vm_compute; intros F; inversion F as [|x l Hx _ Ex]; discriminate Hx.
  Qed.
End PersistEx.
