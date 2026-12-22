(** * Hygienic keys with optional dependencies: confluence with spawn,
    children declaring optional names (keys/DESIGN.md, section 7)

    [KeysOptionalSpawn.kospawn_confluence] asks that spawned components
    and reaction components declare no optional name ([ONoOpt]). This file
    drops that: two executions of lifecycle steps of [kostep] from a
    common state that end quiet with no fiber failed agree up to renaming
    once every Inactive fiber, root or child, takes what its next begin
    would choose ([onormB]); and every exported name has the same
    resolution and the same ties ([kospawn_confluenceB]).

    With optional names on a child, its first begin re-chooses its
    presence ([orecomp]): the component [child x s (d, [])] its parent
    spawned becomes [child x s (d, S)], [S] read off the parent's
    selection, with the selection inherited for the names in [S] too. Two
    exact checks of the core no longer hold, and the proof replaces both,
    as [Ext/OptSpawn.v] does for optional dependencies alone:
    - [Progress.SpawnProv] (a child's component is one its parent's
      program spawns or a handler). At each state [γ] the core lemmas are
      applied to a table [TG [γ]] that differs from the keys program only
      in its handler lists, to which it adds the components of the
      children present in [γ] ([kidsX]); no lifecycle rule reads handler
      lists. Ranks still rise along it, since a child's base is one its
      parent's base spawns ([KeysOptionalLive.OSpawnProv]).
    - The [co_spawn] case of [Episode.Corr] (a child's component is the
      trace's spawn event). The trace invariant is read on base components
      ([ProjEpisode.v]), with [bse] dropping the presence and the
      selection of optional names ([bse_child]).

    The invariant along executions is [OIB]: [ProjEpisode.PInvB] for
    [TG [γ]], [SLInv], and [KeysOptionalLive.OKInv]. Re-choosing presence
    and selection of Inactive fibers keeps it ([oib_rf]).

    At the end every Inactive fiber is normalised: a root re-chooses both,
    a child its presence (its selection follows its parent's, which is
    current). Then every fiber's component is determined by its base, its
    parent's component, and [select] on names whose exporters have lower
    rank. The rank induction is [ProjEpisode.final_agreeG], roots matched
    by the first component of their base, scope, environment and tick:
    two matched roots get the same presence and selection from the
    correspondence below them ([fill_root]); two children of parents with
    the same component and with the same base get the same component
    without it ([fill_child]).

    The hypotheses are those of [KeysOptionalSpawn] without [ONoOpt].
    Nothing in the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses Permutation Sorted Wf_nat.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode StateConf SpawnConf Dynamic.
From Cordis Require Import ProjEpisode HandlerTables Refiber.
From CordisKeys Require Import Scoped ScopedSafety ScopedTerm ScopedProgress ScopedConf ScopedSpawn
  KeysOptional KeysOptionalLive KeysOptionalConf KeysOptionalSpawn.
Import ListNotations.

Section KeysOptionalSpawnB.
  Context {N : Type} (N_eq_dec : forall x y : N, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Context (oprog : C -> @OComponent N Σ C).

  Local Notation CC := (@C' N C).
  Local Notation XC := (@XC N CC).
  Local Notation Key := (@Key N).
  Local Notation State := (@State Key Σ XC).
  Local Notation Fiber := (@Fiber Key Σ XC).
  Local Notation Undo := (@Undo Key Σ).
  Local Notation S := (St Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation fparent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation is_active := (is_active Σ).
  Local Notation is_installed := (is_installed Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation owner := (owner Σ).
  Local Notation kdec := (key_eq_dec N_eq_dec).
  Local Notation rsX := (rsX Σ oprog).
  Local Notation T := (tableK N_eq_dec Σ oprog rsX).
  Local Notation prog' := (Scoped.prog' N_eq_dec Σ T).
  Local Notation step := (Calculus.step kdec Σ prog').
  Local Notation kostep := (KeysOptional.kostep N_eq_dec Σ oprog).
  Local Notation orecomp := (KeysOptional.orecomp N_eq_dec Σ oprog).
  Local Notation expected := (KeysOptional.expected N_eq_dec Σ oprog).
  Local Notation present := (KeysOptional.present N_eq_dec Σ oprog).
  Local Notation chosen := (KeysOptional.chosen N_eq_dec Σ oprog).
  Local Notation select := (Scoped.select N_eq_dec Σ T).
  Local Notation candidate := (Scoped.candidate N_eq_dec Σ T).
  Local Notation candidates := (Scoped.candidates N_eq_dec Σ T).
  Local Notation choose := (Scoped.choose N_eq_dec Σ T).
  Local Notation all_selected := (Scoped.all_selected N_eq_dec Σ T).
  Local Notation globals := (Scoped.globals Σ T).
  Local Notation inherit := (Scoped.inherit N_eq_dec Σ T).
  Local Notation fresh := (Scoped.fresh N_eq_dec Σ T).
  Local Notation rcomp := (ScopedTerm.rcomp N_eq_dec Σ T).
  Local Notation target := (Calculus.target Σ prog').
  Local Notation WF := (WF kdec Σ prog').
  Local Notation SI := (SI N_eq_dec Σ T).
  Local Notation oopt c := (oopt Σ (oprog c)).
  Local Notation oprovs c := (oprivs Σ (oprog c) ++ oexports Σ (oprog c)).

  (** ** Hypotheses *)
  Variable Sp : C -> C -> Prop.
  Hypothesis Sp_body : forall c T d, SpawnIn Σ d (obody Σ (oprog c) T) -> Sp c d.
  Hypothesis Sp_reacts : forall c d, In d (oreacts Σ (oprog c)) -> Sp c d.
  Variable orank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c d, OAbove Σ oprog Sp c d -> orank c < orank d.
  Hypothesis Hbnd : forall c, orank c <= Rb.
  Hypothesis Onr : OptNotReq Σ oprog.
  Hypothesis oSub : OSub Σ oprog Sp.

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

  Local Notation OKInv := (OKInv N_eq_dec Σ C_eq_dec oprog Sp).
  Local Notation koquiet := (KeysOptionalLive.koquiet N_eq_dec Σ oprog).
  Local Notation kosettled := (KeysOptionalLive.kosettled N_eq_dec Σ oprog).
  Local Notation KOLRun := (KOLRun N_eq_dec Σ oprog).
  Local Notation ox := (KeysOptionalLive.ox N_eq_dec Σ oprog).
  Local Notation osel := (KeysOptionalLive.osel N_eq_dec Σ oprog).
  Local Notation oxc := (KeysOptionalLive.oxc N_eq_dec Σ oprog).
  Local Notation obase := (KeysOptionalLive.obase N_eq_dec Σ oprog).
  Local Notation ofr := (KeysOptionalLive.ofr N_eq_dec Σ oprog rsX).
  Local Notation bt' := (KeysOptionalLive.bt' N_eq_dec Σ oprog rsX).
  Local Notation og := (KeysOptionalLive.og Σ oprog).

  Local Notation xr := (xr orank).
  Local Notation rank' := (fun x : XC => xr (base x)).

  (** ** Tables that differ from [prog'] only in their handler lists *)
  Definition xcdec (x y : XC) : {x = y} + {x <> y}.
  Proof.
    decide equality;
      first [apply Nat.eq_dec | apply (list_eq_dec (ns_eq_dec N_eq_dec)) | apply scope_eq_dec
            | apply (cdec N_eq_dec C_eq_dec)].
  Defined.

  Definition spawnedX (γ : State) (acc : list Undo) : list XC :=
    flat_map (fun u => match u with
                       | USpawn _ m => match fibers γ m with Some g => [fcomp g] | None => [] end
                       | _ => []
                       end) acc.

  (** The components of the children of fibers of component [x]. *)
  Definition kidsX (γ : State) (x : XC) : list XC :=
    flat_map (fun q => match fibers γ q with
                       | Some f => if xcdec (fcomp f) x then spawnedX γ (acc_of (life f)) else []
                       | None => []
                       end) (names Σ γ).

  Lemma kidsX_in (γ : State) x f m fm :
    WF γ -> fibers γ x = Some f -> In (USpawn Σ m) (acc_of (life f)) -> fibers γ m = Some fm ->
    In (fcomp fm) (kidsX γ (fcomp f)).
  Proof.
    intros W Hx Hu Hm; unfold kidsX; apply in_flat_map; exists x.
    split; [exact (in_names kdec Σ prog' γ x f W Hx)|].
    rewrite Hx; destruct (xcdec (fcomp f) (fcomp f)) as [_|Q]; [|contradiction Q; reflexivity].
    unfold spawnedX; apply in_flat_map; exists (USpawn Σ m); split; [exact Hu|].
    rewrite Hm; left; reflexivity.
  Qed.

  Local Notation tblR := (HandlerTables.tblR Σ prog').
  Local Notation RG := (HandlerTables.RG Σ prog' kidsX).
  Local Notation TG γs := (tblR (RG γs)).
  Local Notation step_tbl := (HandlerTables.step_tbl kdec Σ prog').
  Local Notation inv2_TG := (HandlerTables.inv2_TG kdec Σ prog' _ kidsX_in).
  Local Notation wf_of_tbl := (HandlerTables.wf_of_tbl kdec Σ prog').
  Local Notation wf_to_tbl := (HandlerTables.wf_to_tbl kdec Σ prog').
  Local Notation sinv_conv := (HandlerTables.sinv_conv kdec Σ prog').
  Local Notation tinvw_conv := (HandlerTables.tinvw_conv kdec Σ prog').
  Local Notation sinvw_conv := (HandlerTables.sinvw_conv kdec Σ prog').
  Local Notation tr_conv := (HandlerTables.tr_conv kdec Σ prog').
  Local Notation corr_conv := (HandlerTables.corr_conv kdec Σ prog').

  Lemma kidsX_sp (γ : State) x y : OSpawnProv Σ Sp γ -> In y (kidsX γ x) -> Sp (fst (base x)) (fst (base y)).
  Proof.
    intros XP H; unfold kidsX in H; apply in_flat_map in H as (q & _ & H).
    destruct (fibers γ q) as [f|] eqn:Hq; [|contradiction].
    destruct (xcdec (fcomp f) x) as [<-|]; [|contradiction].
    unfold spawnedX in H; apply in_flat_map in H as (u & Hu & H).
    destruct u as [| |m]; try contradiction.
    destruct (fibers γ m) as [g|] eqn:Hm; [|contradiction].
    destruct H as [<-|[]]; exact (XP q f m g Hq Hu Hm).
  Qed.

  Lemma above_TG γs x y :
    Forall (OSpawnProv Σ Sp) γs -> Above Σ (TG γs) x y -> rank' x < rank' y.
  Proof.
    intros XP [(k & Hp & Hd)|[Hs|Hr]].
    - apply (Hrank2 N_eq_dec Σ T xr (tRank N_eq_dec Σ oprog Sp Sp_body Sp_reacts orank Hrank) x y).
      left; exists k; split; [exact Hp | exact Hd].
    - apply (Hrank2 N_eq_dec Σ T xr (tRank N_eq_dec Σ oprog Sp Sp_body Sp_reacts orank Hrank) x y).
      right; left; exact Hs.
    - apply RG_kids in Hr as [Hr|(γ & Hγ & Hr)].
      + apply (Hrank2 N_eq_dec Σ T xr (tRank N_eq_dec Σ oprog Sp Sp_body Sp_reacts orank Hrank) x y).
        right; right; exact Hr.
      + unfold xr, KeysOptionalSpawn.xr; apply Hrank; right.
        exact (kidsX_sp γ x y (proj1 (Forall_forall _ _) XP γ Hγ) Hr).
  Qed.

  (** ** Base components: no presence, no selection of optional names *)
  Definition nonopt (c : C) (e : Scoped.Env) : Scoped.Env :=
    filter (fun p => negb (nmem N_eq_dec (fst p) (oopt c))) e.

  Definition bse (x : XC) : XC :=
    mkXC (fst (base x), []) (scope x) (env x) (nonopt (fst (base x)) (sel x)) (tick x).

  Lemma spawnin_child (x : XC) j (P : @Prog N Σ CC) d :
    SpawnIn Σ d (Scoped.lift N_eq_dec Σ T x j P) -> exists s c, d = Scoped.child N_eq_dec Σ T x s c.
  Proof.
    revert j; induction P as [| |y a κ IH|y st Q IH|c Q IH]; cbn; intros j H; inversion H; subst; eauto.
  Qed.

  Lemma nonopt_inherit (x : XC) c : nonopt c (inherit x (c, [])) = inherit x (c, []).
  Proof.
    unfold nonopt, Scoped.inherit; apply filter_map_all; intros y Hy; cbn [fst].
    rewrite (globals_K N_eq_dec Σ oprog rsX c []) in Hy; cbn [chosen KeysOptional.chosen filter] in Hy.
    rewrite app_nil_r in Hy.
    destruct (nmem N_eq_dec y (oopt c)) eqn:E; [|reflexivity].
    exfalso; exact (Onr c y Hy (nmem_In' N_eq_dec y _ E)).
  Qed.

  Lemma Hbse_T R : forall c c', SpawnIn Σ c' (body Σ (tblR R c)) -> bse c' = c'.
  Proof.
    intros c c' H; cbn [tblR body Scoped.prog'] in H.
    pose proof (KeysOptional.spawnin_lift N_eq_dec Σ oprog c 0 _ c' H) as U.
    destruct (spawnin_child c 0 _ c' H) as (s & [d Sd] & ->).
    unfold Unc in U; cbn in U; subst Sd.
    unfold bse, Scoped.child; cbn [base scope env sel tick fst].
    rewrite nonopt_inherit; reflexivity.
  Qed.

  Lemma Hbse_rank : forall c, rank' (bse c) = rank' c.
  Proof. reflexivity. Qed.

  (** The table's hypotheses. *)
  Lemma HRI_T R : forall (k : Key) (a b : Op Σ) (ta tb : nat) (g : S -> S),
    CoPair Σ (tblR R) k a b -> ta <> tb -> yields (Σ := Σ) a ta g ->
    forall x, After (CoPair Σ (tblR R) k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Proof. exact HRI. Qed.

  Lemma HCom_T R : forall (k : Key) (a b : Op Σ) (ta tb : nat), CoPair Σ (tblR R) k a b -> ta <> tb ->
    Commute (Σ := Σ) a ta b tb.
  Proof. exact HCom. Qed.

  Local Notation PInvB R := (PInvB kdec Σ (tblR R) bse).
  Local Notation pinvB_conv := (HandlerTables.pinvB_conv kdec Σ prog' bse).
  Local Notation pinvB_parts := (HandlerTables.pinvB_parts kdec Σ prog' bse).

  (** ** The invariant along executions *)
  Record OIB (γ : State) : Prop := {
    ob_p : PInvB (RG [γ]) γ;
    ob_sl : SLInv Σ γ;
    ob_k : OKInv γ
  }.

  Lemma oib_init : OIB (@init Key Σ XC).
  Proof.
    split; [exact (pinvB_init kdec Σ (TG [@init Key Σ XC]) bse) | split; cbn; intros; discriminate |].
    exact (okinv_init N_eq_dec Σ C_eq_dec oprog Sp).
  Qed.

  (** ** Changing the components of Inactive fibers, children's bases kept *)
  Definition ORFB (γ : State) (F : nat -> option Fiber) : Prop :=
    ORF Σ γ F /\
    (forall m fm fm0, F m = Some fm -> fibers γ m = Some fm0 -> fparent fm0 <> None ->
       bse (fcomp fm) = bse (fcomp fm0)).

  Lemma ospawnprov_orf (γ : State) F : OSpawnProv Σ Sp γ -> ORF Σ γ F -> OSpawnProv Σ Sp (with_fibers Σ γ F).
  Proof.
    intros XS [R1 R2] x fx m fm Hx Hu Hm; cbn [Calculus.fibers with_fibers] in Hx, Hm.
    destruct (R1 x fx Hx) as (fx0 & Hx0 & El & _ & _ & Eb & _ & _ & _ & Ei).
    assert (Ins : is_installed (life fx0) = true) by (rewrite El in Hu; exact (ScopedSpawn.acc_installed Σ _ _ Hu)).
    rewrite (Ei Ins) in Hu |- *.
    destruct (R1 m fm Hm) as (fm0 & Hm0 & _ & _ & _ & Ebm & _).
    rewrite Ebm; exact (XS x fx0 m fm0 Hx0 Hu Hm0).
  Qed.

  Lemma orf_sl (γ : State) F : SLInv Σ γ -> ORF Σ γ F -> SLInv Σ (with_fibers Σ γ F).
  Proof. intros SL R; exact (rfk_sl Σ _ γ F SL (orf_k Σ γ F R)). Qed.
  Lemma oib_rf (γ : State) F : PInvB (RG [γ]) γ -> ORFB γ F -> PInvB (RG [with_fibers Σ γ F]) (with_fibers Σ γ F).
  Proof.
    intros [[W [PF PT] I2 SO] [_ SG SI0] EP] [R Eb]; pose proof R as [R1 R2].
    set (γF := with_fibers Σ γ F).
    assert (Hacc : forall x fx u, F x = Some fx -> In u (acc_of (life fx)) -> fibers γ x = Some fx).
    { intros x fx u Hx Hu.
      destruct (R1 x fx Hx) as (fx0 & Hx0 & El & _ & _ & _ & _ & _ & _ & Ei).
      assert (Ins : is_installed (life fx0) = true) by (rewrite El in Hu; exact (ScopedSpawn.acc_installed Σ _ _ Hu)).
      rewrite (Ei Ins); exact Hx0. }
    assert (W' : WF γF) by exact (orf_wf N_eq_dec Σ oprog γ F (wf_of_tbl _ γ W) R).
    assert (U' : PidUnique Σ γF) by exact (i2_pid Σ _ γ I2).
    assert (TF : TInvW kdec Σ (TG [γF]) γF).
    { split; [exact (wf_to_tbl _ γF W')| split | exact (inv2_TG [γF] γF (or_introl eq_refl) W' U')|].
      - intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & El & _ & _ & _ & _ & _ & _ & E).
        destruct (is_installed (life fm0)) eqn:Hi.
        + rewrite (E eq_refl); exact (PF m fm0 H0).
        + destruct (life fm0) as [z| | |] eqn:L; try discriminate.
          exact (ProvF_inactive Σ (TG [γF]) _ fm z El).
      - intros m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t Hne H1 H2 I1 I2'.
        destruct (R1 m1 f1 H1) as (f1' & H1' & E1 & _), (R1 m2 f2 H2) as (f2' & H2' & Ee & _).
        rewrite E1 in I1; rewrite Ee in I2'; exact (PT m1 m2 f1' f2' k1 p1 g1 k2 p2 g2 t Hne H1' H2' I1 I2').
      - intros x fx m fm Hx Hu Hm; cbn [Calculus.fibers with_fibers] in Hx, Hm.
        pose proof (Hacc x fx _ Hx Hu) as Hx0.
        destruct (R1 m fm Hm) as (fm0 & Hm0 & _ & Ep & _).
        rewrite Ep; exact (SO x fx m fm0 Hx0 Hu Hm0). }
    split; [exact TF | split; [split; [exact (tw_wf _ _ _ _ TF) | exact (tw_prov _ _ _ _ TF)] | |] |].
    - intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & El & _ & _ & _ & _ & _ & _ & E).
      destruct (is_installed (life fm0)) eqn:Hi.
      + rewrite (E eq_refl); exact (SG m fm0 H0).
      + unfold GF, uacc; rewrite El; destruct (life fm0); try discriminate; cbn.
        split; [constructor | intros k p t g []].
    - intros k b Hb; destruct (SI0 k b Hb) as (s0 & L & s & Hi & [Hs HL] & Rp & E).
      exists s0, L, s; split; [exact Hi|]; split; [split; [exact Hs|]|split; [exact Rp | exact E]].
      intros a t; unfold γF; rewrite (HL a t); cbn [Calculus.oplog with_fibers].
      rewrite (orf_item Σ γ F k (pid Σ b) t R); reflexivity.
    - intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & El & _ & _ & _ & _ & _ & _ & E).
      destruct (is_installed (life fm0)) eqn:Hi.
      + rewrite (E eq_refl); pose proof (EP m fm0 H0) as Ep.
        assert (Hcorr : forall c w acc evs, acc = acc_of (life fm0) ->
                  Corr kdec Σ (TG [γ]) (proj Σ bse γ) c w acc evs ->
                  Corr kdec Σ (TG [γF]) (proj Σ bse γF) c w acc evs).
        { intros c w acc evs Ea Co; apply (corr_conv (RG [γ]) (RG [γF])).
          apply (corr_keepB kdec Σ (TG [γ]) bse γ γF c w acc evs Co);
            [intros; reflexivity | intros; reflexivity|].
          intros x Hx fm' Hm'; cbn [Calculus.fibers with_fibers] in Hm'.
          destruct (R1 x fm' Hm') as (fx0 & Hx0 & _).
          rewrite Ea in Hx; pose proof (SO m fm0 x fx0 H0 Hx Hx0) as Hp.
          exists fx0; split; [exact Hx0|].
          symmetry; exact (Eb x fm' fx0 Hm' Hx0 ltac:(rewrite Hp; discriminate)). }
        unfold eplB in *; destruct (life fm0) as [|P acc w|acc w|] eqn:L; try exact Logic.I;
          destruct Ep as (evs & Q & Co); exists evs;
          (split; [exact (tr_conv _ _ _ _ _ _ Q) | apply Hcorr; auto]).
      + unfold eplB; rewrite El; destruct (life fm0); try discriminate; exact Logic.I.
  Qed.

  Lemma orfb_of_rf2 (γ : State) F : RF2 Σ γ F -> ORFB γ F.
  Proof.
    intros [[R1 R2] E2]; split; [split|].
    - intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & El & Ep & Ed & Eb & Es & Ee & Et & Ei).
      exists fm0; rewrite Eb; auto 10.
    - exact R2.
    - intros m fm fm0 H H0 Hp; rewrite (E2 m fm fm0 H H0 Hp); reflexivity.
  Qed.

  Lemma filter_idem {A} (g : A -> bool) l : filter g (filter g l) = filter g l.
  Proof.
    induction l as [|a l IH]; [reflexivity|]; cbn.
    destruct (g a) eqn:E; cbn; [rewrite E, IH | rewrite IH]; reflexivity.
  Qed.

  (** Re-choosing presence keeps the base. *)
  Lemma bse_ox (γ : State) f : bse (ox γ f) = bse (fcomp f).
  Proof.
    unfold bse, KeysOptionalLive.ox, KeysOptionalLive.osel; cbn [base scope env sel tick fst].
    f_equal; destruct (fparent f); [|reflexivity].
    unfold nonopt; rewrite filter_app, filter_idem.
    rewrite filter_map_none; [apply app_nil_r|].
    intros y Hy; cbn [fst]; unfold KeysOptional.chosen in Hy; apply filter_In in Hy as [_ Hy].
    rewrite Hy; reflexivity.
  Qed.

  Lemma orfb_orecomp (γ : State) n f :
    fibers γ n = Some f -> life f = Inactive Σ None -> ORFB γ (fibers (orecomp γ n f)).
  Proof.
    intros Hn Hl; split; [split|].
    - intros m fm H; rewrite orecomp_eq, fibers_refiber in H.
      destruct (Nat.eqb_spec m n) as [->|].
      + injection H as <-; exists f; cbn; repeat split; try reflexivity; [exact Hn|].
        rewrite Hl; discriminate.
      + exists fm; repeat split; auto.
    - intros m fm0 H0; rewrite orecomp_eq, fibers_refiber; destruct (Nat.eqb_spec m n); eauto.
    - intros m fm fm0 H H0 _; rewrite orecomp_eq, fibers_refiber in H.
      destruct (Nat.eqb_spec m n) as [->|]; [|congruence].
      rewrite Hn in H0; injection H0 as <-; injection H as <-; exact (bse_ox γ f).
  Qed.

  (** ** Steps keep the invariant and the roots *)
  Lemma core_stepB (γ γ' : State) ℓ :
    PInvB (RG [γ]) γ -> SLInv Σ γ -> OSpawnProv Σ Sp γ -> is_lifecycle ℓ -> step γ ℓ = Some γ' ->
    PInvB (RG [γ']) γ' /\ SLInv Σ γ' /\ RootKeep Σ γ γ'.
  Proof.
    intros P SL XS Hlc H.
    pose proof (lifecycle_not_react _ Hlc) as NR.
    assert (HT : Calculus.step kdec Σ (TG [γ]) γ ℓ = Some γ') by (rewrite step_tbl; assumption).
    pose proof (pinv_stepB kdec Σ (TG [γ]) rank' (fun x y => above_TG [γ] x y (Forall_cons _ XS (Forall_nil _)))
                  (wb_all _ Hwb) (ui_all _ HUI) (ti_all _ HTI) (HRI_T _) (HCom_T _) bse (Hbse_T _) γ γ' ℓ NR P HT) as P'.
    destruct (pinvB_parts _ γ' P') as (W' & _ & U').
    split; [exact (pinvB_conv _ _ γ' P' (inv2_TG [γ'] γ' (or_introl eq_refl) W' U'))|].
    split; [exact (sl_stepS_w kdec Σ (TG [γ]) γ γ' ℓ (pb_t _ _ _ _ _ P) (pb_s _ _ _ _ _ P) SL Hlc HT)|].
    exact (rk_stepS_w kdec Σ (TG [γ]) γ γ' ℓ (pb_t _ _ _ _ _ P) (pb_s _ _ _ _ _ P) Hlc HT).
  Qed.

  Lemma restartB (γ γ' : State) m :
    PInvB (RG [γ]) γ -> SLInv Σ γ -> OSpawnProv Σ Sp γ -> step γ (ORestart m) = Some γ' ->
    PInvB (RG [γ']) γ' /\ SLInv Σ γ' /\ OKRootKeep Σ γ γ'.
  Proof.
    intros P SL XS H.
    assert (NR : forall a b, @ORestart XC m <> OReact a b) by (intros a b E; discriminate E).
    assert (HT : Calculus.step kdec Σ (TG [γ]) γ (ORestart m) = Some γ') by (rewrite step_tbl; assumption).
    pose proof (pinv_stepB kdec Σ (TG [γ]) rank' (fun x y => above_TG [γ] x y (Forall_cons _ XS (Forall_nil _)))
                  (wb_all _ Hwb) (ui_all _ HUI) (ti_all _ HTI) (HRI_T _) (HCom_T _) bse (Hbse_T _) γ γ' _ NR P HT) as P'.
    destruct (pinvB_parts _ γ' P') as (W' & _ & U').
    split; [exact (pinvB_conv _ _ γ' P' (inv2_TG [γ'] γ' (or_introl eq_refl) W' U'))|].
    split; [exact (sl_restart kdec Σ prog' γ γ' m SL H)|].
    exact (okrk_of Σ _ _ (krk_restart N_eq_dec Σ T γ γ' m H)).
  Qed.

  Lemma kstepB (γ γ' : State) n ℓ :
    PInvB (RG [γ]) γ -> SLInv Σ γ -> OSpawnProv Σ Sp γ -> In ℓ (@lifecycle_labels CC n) ->
    Scoped.kstep N_eq_dec Σ T γ ℓ = Some γ' ->
    PInvB (RG [γ']) γ' /\ SLInv Σ γ' /\ OKRootKeep Σ γ γ'.
  Proof.
    intros P SL XS Hin H.
    destruct (kstep_core N_eq_dec Σ T γ γ' ℓ H)
      as [St|[(m & f & _ & Hm & Hl & _ & Hpm & St)|[(m & St)|(m & i & f & E & _)]]].
    - assert (Hlc : is_lifecycle (klab Σ T γ ℓ)).
      { exists n; cbn in Hin |- *.
        destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]; cbn; tauto. }
      destruct (core_stepB γ γ' _ P SL XS Hlc St) as (P' & SL' & K).
      split; [exact P'|]; split; [exact SL'|]; exact (okrk_of Σ _ _ (krk_of Σ _ _ K)).
    - assert (Hlc : is_lifecycle (@LBegin XC m)) by (exists m; cbn; auto).
      assert (Hi : is_installed (life f) = false) by (rewrite Hl; reflexivity).
      pose proof (rf2_recomp N_eq_dec Σ T γ m f Hm Hi Hpm) as R2.
      pose proof (orfb_of_rf2 γ _ R2) as RB.
      pose proof (oib_rf γ _ P RB) as Pr; pose proof (orf_sl γ _ SL (proj1 RB)) as SLr.
      pose proof (okrk_orf Σ γ _ (proj1 RB)) as Kr; pose proof (ospawnprov_orf γ _ XS (proj1 RB)) as XSr.
      rewrite <- recomp_with in Pr, SLr, Kr, XSr.
      destruct (core_stepB _ γ' _ Pr SLr XSr Hlc St) as (P' & SL' & K).
      split; [exact P'|]; split; [exact SL'|].
      exact (okrk_trans Σ _ _ _ Kr (okrk_of Σ _ _ (krk_of Σ _ _ K))).
    - exact (restartB γ γ' m P SL XS St).
    - subst ℓ; exfalso; cbn in Hin; intuition discriminate.
  Qed.

  Lemma oib_kostep (γ γ' : State) n ℓ :
    OIB γ -> In ℓ (@lifecycle_labels C n) -> kostep γ ℓ = Some γ' -> OIB γ' /\ OKRootKeep Σ γ γ'.
  Proof.
    intros [P SL OK] Hin H.
    pose proof (okinv_step N_eq_dec Σ C_eq_dec oprog Sp Sp_body Sp_reacts Onr γ γ' ℓ OK H) as OK'.
    pose proof (proj2 OK) as XS.
    destruct (kostep_cases' N_eq_dec Σ oprog γ γ' ℓ H)
      as [St|[(q & f & _ & Hq & Hl & St)|(q & f & acc & w & Hq & _ & Hl & ->)]].
    - destruct (kstepB γ γ' n (olab ℓ) P SL XS (olab_lifecycle ℓ n Hin) St) as (P' & SL' & K).
      split; [split; assumption | exact K].
    - pose proof (orfb_orecomp γ q f Hq Hl) as RB.
      pose proof (oib_rf γ _ P RB) as Pr; pose proof (orf_sl γ _ SL (proj1 RB)) as SLr.
      pose proof (okrk_orf Σ γ _ (proj1 RB)) as Kr; pose proof (ospawnprov_orf γ _ XS (proj1 RB)) as XSr.
      rewrite <- orecomp_with in Pr, SLr, Kr, XSr.
      assert (Hin1 : In (@LBegin CC q) (lifecycle_labels q)) by (cbn; auto).
      destruct (kstepB _ γ' q _ Pr SLr XSr Hin1 St) as (P' & SL' & K).
      split; [split; assumption | exact (okrk_trans Σ _ _ _ Kr K)].
    - assert (Hl' : (exists P, life f = Loading Σ P acc w) \/ life f = Active Σ acc w)
        by (destruct Hl as [(P0 & Hl & _)|(Hl & _)]; [left; exists P0; exact Hl | right; exact Hl]).
      destruct (KeysOptional.forced_core N_eq_dec Σ oprog γ q f
                  (match life f with Loading _ _ _ _ => LDivert q | _ => LLeave q end) Hq
                  (fun P0 acc' w' E => ltac:(rewrite E; reflexivity))
                  (fun acc' w' E => ltac:(rewrite E; reflexivity)) acc w Hl') as [St|St].
      + assert (Hlc : is_lifecycle (match life f with Loading _ _ _ _ => @LDivert XC q | _ => LLeave q end))
          by (exists q; destruct (life f); cbn; tauto).
        destruct (core_stepB γ _ _ P SL XS Hlc St) as (P' & SL' & K).
        split; [split; assumption | exact (okrk_of Σ _ _ (krk_of Σ _ _ K))].
      + destruct (restartB γ _ q P SL XS St) as (P' & SL' & K).
        split; [split; assumption | exact K].
  Qed.

  Lemma kolrun_invB (γ0 γ : State) : OIB γ0 -> KOLRun γ0 γ -> OIB γ /\ OKRootKeep Σ γ0 γ.
  Proof.
    intros I0 R; induction R as [γ|γ n ℓ γ1 γ2 Hin Hs R IH].
    - split; [exact I0 | apply okrk_refl].
    - destruct (oib_kostep γ γ1 n ℓ I0 Hin Hs) as [I1 K1].
      destruct (IH I1) as [I2 K2]; split; [exact I2 | exact (okrk_trans Σ _ _ _ K1 K2)].
  Qed.

  (** ** Final states, normalised *)
  Lemma okinv_si (γ : State) : OKInv γ -> SI γ.
  Proof. intros [[K _] _]; exact (si_K N_eq_dec Σ oprog _ rsX γ (ki_si _ _ _ _ K)). Qed.

  Lemma oib_wf (γ : State) : OIB γ -> WF γ.
  Proof. intros I; exact (proj1 (pinvB_parts _ γ (ob_p γ I))). Qed.

  Lemma oib_settled (γ : State) : OIB γ -> koquiet γ -> kosettled γ.
  Proof.
    intros I Q; exact (koquiet_settled N_eq_dec Σ C_eq_dec oprog Sp Sp_body Sp_reacts orank Hrank Onr oSub γ (ob_k γ I) Q).
  Qed.

  (** An Inactive fiber takes what its next begin chooses: a root both
      presence and selection, a child its presence (and the selection of
      its present optional names, from its parent). *)
  Definition onfibB (γ : State) (f : Fiber) : Fiber :=
    if is_installed (life f) then f
    else match fparent f with
         | Some _ => mkFiber Σ (ox γ f) (fparent f) (disposed f) (life f)
         | None => mkFiber Σ (rcomp γ (oxc γ f)) (fparent f) (disposed f) (life f)
         end.

  Definition onormB (γ : State) : State :=
    with_fibers Σ γ (fun m => option_map (onfibB γ) (fibers γ m)).

  Lemma onfibB_life (γ : State) f : life (onfibB γ f) = life f.
  Proof. unfold onfibB; destruct (is_installed (life f)); [|destruct (fparent f)]; reflexivity. Qed.

  Lemma onfibB_disposed (γ : State) f : disposed (onfibB γ f) = disposed f.
  Proof. unfold onfibB; destruct (is_installed (life f)); [|destruct (fparent f)]; reflexivity. Qed.

  Lemma onfibB_parent (γ : State) f : fparent (onfibB γ f) = fparent f.
  Proof. unfold onfibB; destruct (is_installed (life f)); [|destruct (fparent f)]; reflexivity. Qed.

  Lemma onfibB_installed (γ : State) f : is_installed (life f) = true -> onfibB γ f = f.
  Proof. intros Hi; unfold onfibB; rewrite Hi; reflexivity. Qed.

  Lemma orfb_norm (γ : State) : ORFB γ (fun m => option_map (onfibB γ) (fibers γ m)).
  Proof.
    split; [split|].
    - intros m fm H; destruct (fibers γ m) as [fm0|] eqn:H0; [|discriminate].
      cbn in H; injection H as <-; exists fm0; unfold onfibB.
      destruct (is_installed (life fm0)) eqn:Hi; [repeat split; auto|].
      destruct (fparent fm0); (repeat split; try reflexivity; intros E; congruence).
    - intros m fm0 H0; rewrite H0; eexists; reflexivity.
    - intros m fm fm0 H H0 Hp; rewrite H0 in H; cbn in H; injection H as <-.
      unfold onfibB; destruct (is_installed (life fm0)); [reflexivity|].
      destruct (fparent fm0) as [q|]; [exact (bse_ox γ fm0) | contradiction].
  Qed.

  Lemma onormB_with (γ : State) : onormB γ = with_fibers Σ γ (fun m => option_map (onfibB γ) (fibers γ m)).
  Proof. reflexivity. Qed.

  (** A child's selection at its next begin: inherited from its parent
      for every exported name it then depends on. *)
  Lemma osel_child (γ : State) n f q fq :
    SI γ -> fibers γ n = Some f -> fparent f = Some q -> fibers γ q = Some fq ->
    osel γ f = inherit (fcomp fq) (obase γ f).
  Proof.
    intros S0 Hn Hq Hfq.
    pose proof (si_child _ _ _ _ S0 n f q fq Hn Hq Hfq) as Ch.
    unfold KeysOptionalLive.osel, KeysOptionalLive.obase; rewrite Hq, Ch.
    unfold KeysOptional.parent_sel; rewrite Hq, Hfq.
    destruct (base (fcomp f)) as [c S0'] eqn:Eb; cbn [fst snd].
    unfold Scoped.inherit; rewrite !(globals_K N_eq_dec Σ oprog rsX), !map_app, filter_app.
    rewrite (filter_map_all _ _ (og c)), (filter_map_none _ _ (chosen c S0')), app_nil_r; [reflexivity| |];
      intros y Hy; cbn [fst]; destruct (nmem N_eq_dec y (oopt c)) eqn:E; cbn; try reflexivity; exfalso;
      first [exact (Onr c y Hy (nmem_In' N_eq_dec y _ E))
            | unfold KeysOptional.chosen in Hy; apply filter_In in Hy as [_ Hy]; congruence].
  Qed.

  (** At a quiet state an Inactive child's next selection is current. *)
  Lemma child_osel_fresh (γ : State) n f q :
    OIB γ -> koquiet γ -> NoFailed Σ γ -> fibers γ n = Some f -> fparent f = Some q ->
    osel γ f = choose γ (obase γ f).
  Proof.
    intros I Q NF Hn Hq.
    pose proof (oib_wf γ I) as W; pose proof (okinv_si γ (ob_k γ I)) as S0.
    pose proof (oib_settled γ I Q) as St.
    destruct (wf_parent kdec Σ prog' γ W n f q Hn Hq) as (fq & Hfq & Iq & Uq).
    destruct (koshape N_eq_dec Σ oprog γ q fq St NF Hfq) as [_ [[Lq _]|(accq & wq & Lq & _ & Fq)]];
      [rewrite Lq in Iq; discriminate|].
    unfold KeysOptionalLive.ofr in Fq; apply andb_true_iff in Fq as [Fq _].
    pose proof (sel_of_fresh N_eq_dec Σ oprog γ fq Fq) as Eq.
    set (fm := mkFiber Σ (ox γ f) (fparent f) (disposed f) (life f)).
    assert (Fm : fresh γ fm = true).
    { apply (child_fresh' N_eq_dec Σ oprog γ fm fq); [exact (osel_child γ n f q fq S0 Hn Hq Hfq)| |exact Fq].
      cbn [fm Calculus.comp ox KeysOptionalLive.ox base].
      change (Scoped.globals Σ (xprog' N_eq_dec Σ oprog)) with globals.
      rewrite !(globals_K N_eq_dec Σ oprog rsX).
      destruct (base (fcomp fq)) as [cq Sq] eqn:Ebq.
      rewrite (globals_K N_eq_dec Σ oprog rsX).
      intros y Hy; apply in_app_or in Hy as [Hy|Hy].
      - apply in_or_app; left.
        pose proof (proj2 (ob_k γ I) q fq n f Hfq Uq Hn) as Hsp; rewrite Ebq in Hsp.
        exact (oSub cq _ Hsp y Hy).
      - unfold KeysOptional.chosen in Hy; apply filter_In in Hy as [Hy _].
        unfold KeysOptional.expected in Hy; rewrite Hq in Hy; apply filter_In in Hy as [_ Hy].
        unfold KeysOptional.parent_sel in Hy; rewrite Hq, Hfq in Hy.
        unfold resolved_in in Hy; destruct (Scoped.assoc N_eq_dec y (sel (fcomp fq))) as [s|] eqn:Ea;
          [|discriminate].
        pose proof (assoc_in_fst N_eq_dec y _ s Ea) as Hin.
        rewrite Eq in Hin.
        pose proof (map_fst_choose N_eq_dec Σ oprog γ (cq, Sq)) as Mf.
        change (Scoped.choose N_eq_dec Σ (xprog' N_eq_dec Σ oprog)) with choose in Mf.
        change (Scoped.globals Σ (xprog' N_eq_dec Σ oprog)) with globals in Mf.
        rewrite Mf in Hin.
        rewrite (globals_K N_eq_dec Σ oprog rsX) in Hin; exact Hin. }
    exact (sel_of_fresh N_eq_dec Σ oprog γ fm Fm).
  Qed.

  (** So every Inactive fiber of a quiet state is normalised to the
      component choosing would give. *)
  Lemma onfibB_inactive (γ : State) n f :
    OIB γ -> koquiet γ -> NoFailed Σ γ -> fibers γ n = Some f -> is_installed (life f) = false ->
    onfibB γ f = mkFiber Σ (rcomp γ (oxc γ f)) (fparent f) (disposed f) (life f).
  Proof.
    intros I Q NF Hn Hi; unfold onfibB; rewrite Hi.
    destruct (fparent f) as [q|] eqn:Hq; [|reflexivity].
    f_equal; unfold KeysOptionalLive.ox, ScopedTerm.rcomp, KeysOptionalLive.oxc; cbn [base scope env tick].
    rewrite (child_osel_fresh γ n f q I Q NF Hn Hq); reflexivity.
  Qed.

  Lemma final_onormB (γ : State) :
    OIB γ -> koquiet γ -> NoFailed Σ γ ->
    PInvB (RG [onormB γ]) (onormB γ) /\ SLInv Σ (onormB γ) /\ settled Σ prog' (onormB γ) /\
    NoFailed Σ (onormB γ).
  Proof.
    intros I Q NF; pose proof I as [P SL OK].
    pose proof (oib_wf γ I) as W; pose proof (okinv_si γ OK) as S0.
    pose proof (oib_settled γ I Q) as St.
    split; [exact (oib_rf γ _ P (orfb_norm γ))|].
    split; [exact (orf_sl γ _ SL (proj1 (orfb_norm γ)))|]; split.
    - intros n fm H; unfold onormB in H; cbn [Calculus.fibers with_fibers] in H.
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; cbn in H; injection H as <-.
      pose proof (St n f Hn) as Sf; unfold KeysOptionalLive.kosettled_fiber, settled_fiber in *.
      rewrite onfibB_life, onfibB_disposed.
      assert (Ht : Calculus.target Σ prog' (onormB γ) n =
                   if disposed f then None else resolve Σ γ (deps Σ (prog' (fcomp (onfibB γ f))))).
      { unfold Calculus.target, onormB; cbn [Calculus.fibers with_fibers]; rewrite Hn; cbn [option_map].
        rewrite onfibB_disposed; destruct (disposed f); [reflexivity|].
        apply resolve_ext; intros k; exact (visible_orf Σ γ _ k (proj1 (orfb_norm γ))). }
      rewrite Ht.
      destruct (life f) as [[z|]|P0 acc w|acc w|acc w z] eqn:Hl; try exact Sf.
      + destruct Sf as [Hd Hbt]; split; [exact Hd|]; rewrite Hd.
        rewrite (onfibB_inactive γ n f I Q NF Hn ltac:(rewrite Hl; reflexivity)); cbn [Calculus.comp].
        unfold KeysOptionalLive.bt' in Hbt; rewrite Hn, Hd in Hbt.
        destruct (all_selected γ (obase γ f)) eqn:A; [exact Hbt|].
        unfold Scoped.all_selected in A; apply Bool.not_true_iff_false in A.
        destruct (existsb (fun y => negb (Scoped.selected N_eq_dec Σ T γ y)) (globals (obase γ f))) eqn:Ex.
        * apply existsb_exists in Ex as (y & Hy & Ey).
          apply (resolve_none Σ γ ([], y)); [|exact (empty_invisible N_eq_dec Σ T γ y W S0)].
          cbn [Scoped.prog' deps]; unfold ScopedTerm.rcomp; cbn [base].
          apply in_map_iff; exists (Global y); split.
          -- unfold Scoped.dkey, Scoped.assoc_or; cbn [sel]; unfold Scoped.choose.
             rewrite (assoc_map N_eq_dec _ _ y Hy).
             unfold Scoped.selected in Ey; destruct (select γ y); [discriminate | reflexivity].
          -- unfold Scoped.globals in Hy; apply omap_In in Hy as (d & Hdd & E).
             destruct d as [y'|y']; [discriminate|]; injection E as ->; exact Hdd.
        * exfalso; apply A; apply forallb_forall; intros y Hy.
          destruct (Scoped.selected N_eq_dec Σ T γ y) eqn:Es; [reflexivity|].
          assert (existsb (fun y => negb (Scoped.selected N_eq_dec Σ T γ y)) (globals (obase γ f)) = true)
            by (apply existsb_exists; exists y; rewrite Es; auto).
          congruence.
      + destruct Sf as [Ht' _].
        unfold Calculus.target in Ht'; rewrite Hn in Ht'.
        unfold onfibB; rewrite Hl; cbn [is_installed]; exact Ht'.
    - intros n fm e H; unfold onormB in H; cbn [Calculus.fibers with_fibers] in H.
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; cbn in H; injection H as <-.
      rewrite onfibB_life; exact (NF n f e Hn).
  Qed.

  (** Every fiber's selection is current, and its presence is what it
      would choose. *)
  Definition EFresh (γ : State) : Prop :=
    forall n f, fibers γ n = Some f -> snd (base (fcomp f)) = expected γ f.

  Lemma fresh_onormB (γ : State) : OIB γ -> koquiet γ -> NoFailed Σ γ -> Fresh N_eq_dec Σ oprog (onormB γ).
  Proof.
    intros I Q NF n fm H.
    pose proof (oib_settled γ I Q) as St.
    unfold onormB in H |- *; rewrite (choose_orf N_eq_dec Σ oprog γ _ _ (proj1 (orfb_norm γ))).
    cbn [Calculus.fibers with_fibers] in H.
    destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; cbn in H; injection H as <-.
    destruct (koshape N_eq_dec Σ oprog γ n f St NF Hn) as [_ [[Hl _]|(acc & w & Hl & _ & F)]].
    - rewrite (onfibB_inactive γ n f I Q NF Hn ltac:(rewrite Hl; reflexivity)); reflexivity.
    - unfold onfibB; rewrite Hl; cbn [is_installed].
      unfold KeysOptionalLive.ofr in F; apply andb_true_iff in F as [F _]; exact (sel_of_fresh N_eq_dec Σ oprog γ f F).
  Qed.

  Lemma expected_onormB (γ : State) f :
    WF γ -> (exists n, fibers γ n = Some f) -> expected (onormB γ) (onfibB γ f) = expected γ f.
  Proof.
    intros W [n Hn]; unfold KeysOptional.expected.
    assert (Eb : fst (base (fcomp (onfibB γ f))) = fst (base (fcomp f))).
    { unfold onfibB; destruct (is_installed (life f)); [reflexivity|].
      destruct (fparent f); reflexivity. }
    rewrite Eb, onfibB_parent.
    destruct (fparent f) as [q|] eqn:Hq.
    - f_equal; unfold KeysOptional.parent_sel; rewrite onfibB_parent, Hq.
      unfold onormB; cbn [Calculus.fibers with_fibers].
      destruct (fibers γ q) as [fq|] eqn:Hfq; [|reflexivity]; cbn [option_map].
      destruct (wf_parent kdec Σ prog' γ W n f q Hn Hq) as (fq' & Hfq' & Iq & _).
      rewrite Hfq in Hfq'; injection Hfq' as <-.
      unfold onfibB; rewrite Iq; reflexivity.
    - exact (present_orf N_eq_dec Σ oprog γ _ _ (proj1 (orfb_norm γ))).
  Qed.

  Lemma efresh_onormB (γ : State) : OIB γ -> koquiet γ -> NoFailed Σ γ -> EFresh (onormB γ).
  Proof.
    intros I Q NF n fm H.
    pose proof (oib_settled γ I Q) as St; pose proof (oib_wf γ I) as W.
    unfold onormB in H; cbn [Calculus.fibers with_fibers] in H.
    destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; cbn in H; injection H as <-.
    rewrite (expected_onormB γ f W (ex_intro _ n Hn)).
    destruct (koshape N_eq_dec Σ oprog γ n f St NF Hn) as [_ [[Hl _]|(acc & w & Hl & _ & F)]].
    - rewrite (onfibB_inactive γ n f I Q NF Hn ltac:(rewrite Hl; reflexivity)); reflexivity.
    - unfold onfibB; rewrite Hl; cbn [is_installed].
      unfold KeysOptionalLive.ofr in F; apply andb_true_iff in F as [_ F].
      symmetry; exact (ofresh_expected N_eq_dec Σ oprog γ f F).
  Qed.

  Lemma si_onormB (γ : State) : OIB γ -> koquiet γ -> NoFailed Σ γ -> SI (onormB γ).
  Proof.
    intros I Q NF; pose proof (oib_wf γ I) as W; pose proof (okinv_si γ (ob_k γ I)) as S0.
    pose proof S0 as [U B Par Ld Ne Ch].
    pose proof (orfb_norm γ) as [R E2]; pose proof R as [R1 R2].
    assert (Fwd : forall m fm0, fibers γ m = Some fm0 ->
              exists fm, option_map (onfibB γ) (fibers γ m) = Some fm /\ scope (fcomp fm) = scope (fcomp fm0)).
    { intros m fm0 H0; destruct (R2 m fm0 H0) as [fm H].
      destruct (R1 m fm H) as (fm0' & H0' & _ & _ & _ & _ & Es & _).
      rewrite H0 in H0'; injection H0' as <-; eauto. }
    unfold onormB; split; cbn [Calculus.next Calculus.fibers with_fibers].
    - intros m m' fm fm' Hm Hm' E.
      destruct (R1 m fm Hm) as (fm0 & H0 & _ & _ & _ & _ & Es & _).
      destruct (R1 m' fm' Hm') as (fm0' & H0' & _ & _ & _ & _ & Es' & _).
      apply (U m m' fm0 fm0' H0 H0'); congruence.
    - intros m fm Hm; destruct (R1 m fm Hm) as (fm0 & H0 & _ & _ & _ & _ & Es & _); rewrite Es.
      exact (B m fm0 H0).
    - intros m fm j s Hm Hs; destruct (R1 m fm Hm) as (fm0 & H0 & _ & Ep & _ & _ & Es & _).
      rewrite Es in Hs; destruct (Par m fm0 j s H0 Hs) as (q & fq & Pq & Hq & Eq).
      destruct (Fwd q fq Hq) as (fq' & Hq' & Eq').
      exists q, fq'; split; [congruence|]; split; [exact Hq'|]; congruence.
    - intros m fm Hm P0 acc w L.
      destruct (R1 m fm Hm) as (fm0 & H0 & El & _ & _ & _ & _ & _ & _ & Ei).
      assert (Efm : fm = fm0) by (apply Ei; rewrite <- El, L; reflexivity); subst fm.
      destruct (Ld m fm0 H0 P0 acc w L) as (j & Q' & EP & K).
      exists j, Q'; split; [exact EP|].
      intros m' fm' j' Hm' Hs; destruct (R1 m' fm' Hm') as (fm1 & H1 & _ & _ & _ & _ & Es1 & _).
      rewrite Es1 in Hs; exact (K m' fm1 j' H1 Hs).
    - intros m fm Hm; destruct (R1 m fm Hm) as (fm0 & H0 & _ & _ & _ & _ & Es & _); rewrite Es.
      exact (Ne m fm0 H0).
    - intros m fm q fq Hm Hp Hq.
      destruct (fibers γ m) as [fm0|] eqn:H0; [|discriminate]; cbn in Hm; injection Hm as <-.
      rewrite onfibB_parent in Hp.
      destruct (wf_parent kdec Σ prog' γ W m fm0 q H0 Hp) as (fq0 & Hq0 & Iq & _).
      rewrite Hq0 in Hq; cbn in Hq; injection Hq as <-.
      rewrite (onfibB_installed γ fq0 Iq).
      unfold onfibB; destruct (is_installed (life fm0)) eqn:Hi; [exact (Ch m fm0 q fq0 H0 Hp Hq0)|].
      rewrite Hp; cbn [Calculus.comp sel].
      exact (osel_child γ m fm0 q fq0 S0 H0 Hp Hq0).
  Qed.

  (** ** Two final states, under one table *)
  Local Notation FinalSB γs := (FinalSB kdec Σ (TG γs) bse).
  Local Notation CorrespB γs := (CorrespB kdec Σ (TG γs) rank' bse).

  Lemma finalSB_of γs (γ : State) :
    In γ γs -> PInvB (RG [γ]) γ -> SLInv Σ γ -> settled Σ prog' γ -> NoFailed Σ γ -> FinalSB γs γ.
  Proof.
    intros Hin P SL St NF.
    destruct (pinvB_parts _ γ P) as (W & _ & U).
    split; [|exact SL]; split; [exact (pinvB_conv _ _ γ P (inv2_TG γs γ Hin W U))|].
    split; [exact St | exact NF].
  Qed.

  Lemma finalSB_wf γs (γ : State) : FinalSB γs γ -> WF γ.
  Proof. intros F; exact (proj1 (pinvB_parts _ γ (proj1 (proj1 F)))). Qed.

  (** *** Resolution follows the correspondence at lower ranks *)
  Lemma vis_scopeR R (γ : State) a fa y :
    CInv0 kdec Σ (tblR R) γ -> SI γ -> fibers γ a = Some fa ->
    ((exists p, visible Σ γ (scope (fcomp fa), y) = Some p) <->
     is_active (life fa) = true /\ In y (xprovs Σ T (base (fcomp fa)))).
  Proof.
    intros CI S0 Ha; pose proof (wf_of_tbl R γ (tw_wf _ _ _ _ (c0_t _ _ _ _ CI))) as W; split.
    - intros [p Hv]; unfold visible in Hv.
      destruct (binds γ (scope (fcomp fa), y)) as [b|] eqn:Hb; [|discriminate].
      destruct (fibers γ (owner b)) as [fo|] eqn:Ho; [|discriminate].
      destruct (is_active (life fo)) eqn:Hac; [|discriminate].
      destruct (wf_bind kdec Σ prog' γ W _ b Hb) as (fo' & Ho' & _ & Hk & _).
      rewrite Ho in Ho'; injection Ho' as <-.
      pose proof (provs_name N_eq_dec Σ T _ _ Hk) as Hy; cbn in Hy.
      unfold fprovs in Hk; cbn [Scoped.prog' provs] in Hk.
      apply (kmem_provs N_eq_dec Σ T) in Hk; cbn in Hk.
      pose proof (si_uniq _ _ _ _ S0 _ a fo fa Ho Ha (eq_sym Hk)) as Eo.
      rewrite Eo, Ha in Ho; injection Ho as <-; auto.
    - intros [Hac Hy].
      assert (Hk : In (scope (fcomp fa), y) (provs Σ (tblR R (fcomp fa))))
        by (cbn [tblR Scoped.prog' provs]; apply in_map; exact Hy).
      destruct (active_binds kdec Σ (tblR R) γ a fa _ CI Ha Hac Hk) as (b & Hb & Ho).
      exists (pid Σ b); unfold visible; rewrite Hb, Ho, Ha, Hac; reflexivity.
  Qed.

  (** The owner of a visible name in a fiber's own scope is that fiber. *)
  Lemma vis_own (γ : State) a fa y p :
    WF γ -> SI γ -> fibers γ a = Some fa -> visible Σ γ (scope (fcomp fa), y) = Some p ->
    exists b0, binds γ (scope (fcomp fa), y) = Some b0 /\ owner b0 = a /\ is_active (life fa) = true.
  Proof.
    intros W S0 Ha Hv; unfold visible in Hv.
    destruct (binds γ (scope (fcomp fa), y)) as [b|] eqn:Hb; [|discriminate].
    destruct (fibers γ (owner b)) as [fo|] eqn:Ho; [|discriminate].
    destruct (is_active (life fo)) eqn:Hac; [|discriminate].
    destruct (wf_bind kdec Σ prog' γ W _ b Hb) as (fo' & Ho' & _ & Hk & _).
    rewrite Ho in Ho'; injection Ho' as <-.
    unfold fprovs in Hk; cbn [Scoped.prog' provs] in Hk.
    apply (kmem_provs N_eq_dec Σ T) in Hk; cbn in Hk.
    pose proof (si_uniq _ _ _ _ S0 _ a fo fa Ho Ha (eq_sym Hk)) as Eo.
    exists b; split; [reflexivity|]; split; [exact Eo|].
    rewrite Eo, Ha in Ho; injection Ho as <-; exact Hac.
  Qed.

  (** A visible name of a fiber's scope moves to a fiber with the same
      component and the same trace ([ProjEpisode.transferB]): no
      provision invariant. *)
  Lemma vis_moveB γs (γa γb : State) a fa b fb y p :
    FinalSB γs γa -> FinalSB γs γb -> SI γa ->
    fibers γa a = Some fa -> fibers γb b = Some fb ->
    is_active (life fb) = is_active (life fa) ->
    (forall acca wa evsa accb wb evsb, life fa = Active Σ acca wa -> life fb = Active Σ accb wb ->
       Tr kdec Σ (TG γs) (fcomp fa) (rho kdec Σ γa wa) evsa PDone -> Corr kdec Σ (TG γs) (proj Σ bse γa) (fcomp fa) wa acca evsa ->
       Tr kdec Σ (TG γs) (fcomp fb) (rho kdec Σ γb wb) evsb PDone -> Corr kdec Σ (TG γs) (proj Σ bse γb) (fcomp fb) wb accb evsb ->
       evsa = evsb) ->
    visible Σ γa (scope (fcomp fa), y) = Some p ->
    exists q, visible Σ γb (scope (fcomp fa), y) = Some q.
  Proof.
    intros Fa Fb Sa Ha Hb Eact Hev Hv.
    pose proof (pinvB_parts _ γa (proj1 (proj1 Fa))) as [Wa _].
    pose proof (sinvw_wf kdec Σ (TG γs) γa (pb_s _ _ _ _ _ (proj1 (proj1 Fa)))) as Wa'.
    pose proof (sinvw_wf kdec Σ (TG γs) γb (pb_s _ _ _ _ _ (proj1 (proj1 Fb)))) as Wb'.
    destruct (vis_own γa a fa y p Wa Sa Ha Hv) as (b0 & Hb0 & Ho & Hac).
    destruct (final_fiberB kdec Σ (TG γs) bse γa a fa (proj1 Fa) Ha) as [E|(acca & wa & evsa & La & Ta & Ca)];
      [rewrite E in Hac; discriminate|].
    assert (Hbc : is_active (life fb) = true) by (rewrite Eact; exact Hac).
    destruct (final_fiberB kdec Σ (TG γs) bse γb b fb (proj1 Fb) Hb) as [E|(accb & wb & evsb & Lb & Tb & Cb)];
      [rewrite E in Hbc; discriminate|].
    pose proof (Hev acca wa evsa accb wb evsb La Lb Ta Ca Tb Cb) as <-.
    destruct (transferB kdec Σ (TG γs) bse γa γb a b fa fb acca wa accb wb evsa _ b0
                Wa' Wb' Ha Hb La Lb Ca Cb Hb0 Ho) as (bb & Hbb & Hob & _).
    exists (pid Σ bb); unfold visible; rewrite Hbb, Hob, Hb, Hbc; reflexivity.
  Qed.

  Lemma candidate_corrB γs (γa γb : State) a fa b fb y :
    FinalSB γs γa -> FinalSB γs γb -> SI γa -> SI γb ->
    fibers γa a = Some fa -> fibers γb b = Some fb -> fcomp fb = fcomp fa ->
    is_active (life fb) = is_active (life fa) ->
    (forall acca wa evsa accb wb evsb, life fa = Active Σ acca wa -> life fb = Active Σ accb wb ->
       Tr kdec Σ (TG γs) (fcomp fa) (rho kdec Σ γa wa) evsa PDone -> Corr kdec Σ (TG γs) (proj Σ bse γa) (fcomp fa) wa acca evsa ->
       Tr kdec Σ (TG γs) (fcomp fb) (rho kdec Σ γb wb) evsb PDone -> Corr kdec Σ (TG γs) (proj Σ bse γb) (fcomp fb) wb accb evsb ->
       evsa = evsb) ->
    candidate γa y a = candidate γb y b.
  Proof.
    intros Fa Fb Sa Sb Ha Hb Ec Eact Hev.
    unfold Scoped.candidate; rewrite Ha, Hb, Ec.
    destruct (nmem N_eq_dec y (xexports Σ (T (base (fcomp fa))))); [|reflexivity].
    destruct (visible Σ γa (scope (fcomp fa), y)) as [p1|] eqn:V1,
             (visible Σ γb (scope (fcomp fa), y)) as [p2|] eqn:V2; try reflexivity.
    - exfalso; destruct (vis_moveB γs γa γb a fa b fb y p1 Fa Fb Sa Ha Hb Eact Hev V1) as [q E].
      rewrite V2 in E; discriminate.
    - exfalso.
      assert (Hev' : forall accb wb evsb acca wa evsa, life fb = Active Σ accb wb -> life fa = Active Σ acca wa ->
         Tr kdec Σ (TG γs) (fcomp fb) (rho kdec Σ γb wb) evsb PDone -> Corr kdec Σ (TG γs) (proj Σ bse γb) (fcomp fb) wb accb evsb ->
         Tr kdec Σ (TG γs) (fcomp fa) (rho kdec Σ γa wa) evsa PDone -> Corr kdec Σ (TG γs) (proj Σ bse γa) (fcomp fa) wa acca evsa ->
         evsb = evsa)
        by (intros; symmetry; eapply Hev; eassumption).
      rewrite <- Ec in V2.
      destruct (vis_moveB γs γb γa b fb a fa y p2 Fb Fa Sb Hb Ha (eq_sym Eact) Hev' V2) as [q E].
      rewrite Ec, V1 in E; discriminate.
  Qed.

  Lemma select_corrB γs la lb (γa γb : State) r y :
    FinalSB γs γa -> FinalSB γs γb -> SI γa -> SI γb -> RootInj Σ la γa -> RootInj Σ lb γb ->
    CorrespB γs la lb γa γb r -> CorrespB γs lb la γb γa r ->
    (forall c', In y (xexports Σ (T c')) -> xr c' < r) ->
    select γa y = select γb y /\ tied N_eq_dec Σ T γa y = tied N_eq_dec Σ T γb y.
  Proof.
    intros Fa Fb Sa Sb RIa RIb Cab Cba HE.
    pose proof (pb_s _ _ _ _ _ (proj1 (proj1 Fa))) as SIa; pose proof (pb_s _ _ _ _ _ (proj1 (proj1 Fb))) as SIb.
    pose proof (finalSB_wf γs γa Fa) as Wa; pose proof (finalSB_wf γs γb Fb) as Wb.
    apply (select_perm N_eq_dec Σ T); unfold Scoped.candidates, names; rewrite !omap_flat.
    apply perm_concat.
    apply (perm_bij_blocks _ _ (fun a b => exists x fa, CN Σ la γa a x /\ CN Σ lb γb b x /\
                                     fibers γa a = Some fa /\ rank' (fcomp fa) < r));
      [apply seq_NoDup | apply seq_NoDup | | | | |].
    - intros a _; destruct (candidate γa y a) as [cd|] eqn:Ec; [right|left; reflexivity].
      unfold Scoped.candidate in Ec; destruct (fibers γa a) as [fa|] eqn:Ha; [|discriminate].
      destruct (nmem N_eq_dec y (xexports Σ (T (base (fcomp fa))))) eqn:Ex; [|discriminate].
      assert (Hr : rank' (fcomp fa) < r) by (apply HE; exact (nmem_In N_eq_dec y _ Ex)).
      destruct (cn_total_w kdec Σ (TG γs) la γa a fa SIa (proj2 Fa) Ha) as [x Hx].
      destruct (Cab x a fa Hx Ha Hr) as (b & fb & Hxb & Hb & _).
      exists b; split; [apply in_seq; pose proof (wf_names kdec Σ prog' γb Wb b fb Hb); lia|].
      exists x, fa; auto.
    - intros b _; destruct (candidate γb y b) as [cd|] eqn:Ec; [right|left; reflexivity].
      unfold Scoped.candidate in Ec; destruct (fibers γb b) as [fb|] eqn:Hb; [|discriminate].
      destruct (nmem N_eq_dec y (xexports Σ (T (base (fcomp fb))))) eqn:Ex; [|discriminate].
      assert (Hr : rank' (fcomp fb) < r) by (apply HE; exact (nmem_In N_eq_dec y _ Ex)).
      destruct (cn_total_w kdec Σ (TG γs) lb γb b fb SIb (proj2 Fb) Hb) as [x Hx].
      destruct (Cba x b fb Hx Hb Hr) as (a & fa & Hxa & Ha & Hc & _).
      exists a; split; [apply in_seq; pose proof (wf_names kdec Σ prog' γa Wa a fa Ha); lia|].
      exists x, fa; split; [exact Hxa|]; split; [exact Hx|]; split; [exact Ha|]; rewrite Hc; exact Hr.
    - intros a b b' (x & fa & Ha & Hb & _) (x' & fa' & Ha' & Hb' & _).
      rewrite (cn_fun Σ la γa a x x' (proj2 Fa) Ha Ha') in Hb; exact (cn_inj Σ lb γb b b' x' RIb Hb Hb').
    - intros a a' b (x & fa & Ha & Hb & _) (x' & fa' & Ha' & Hb' & _).
      rewrite (cn_fun Σ lb γb b x x' (proj2 Fb) Hb Hb') in Ha; exact (cn_inj Σ la γa a a' x' RIa Ha Ha').
    - intros a b (x & fa & Hxa & Hxb & Ha & Hr).
      destruct (Cab x a fa Hxa Ha Hr) as (b' & fb & Hxb' & Hb & Hc & Hact & Hev).
      rewrite <- (cn_inj Σ lb γb b b' x RIb Hxb Hxb') in Hb.
      rewrite (candidate_corrB γs γa γb a fa b fb y Fa Fb Sa Sb Ha Hb Hc Hact Hev); reflexivity.
  Qed.

  Local Notation tRank := (tRank N_eq_dec Σ oprog Sp Sp_body Sp_reacts orank Hrank).

  Lemma choose_corrB γs la lb (γa γb : State) r c :
    FinalSB γs γa -> FinalSB γs γb -> SI γa -> SI γb -> RootInj Σ la γa -> RootInj Σ lb γb ->
    CorrespB γs la lb γa γb r -> CorrespB γs lb la γb γa r -> xr c <= r ->
    choose γa c = choose γb c.
  Proof.
    intros Fa Fb Sa Sb RIa RIb Cab Cba Hr; unfold Scoped.choose; apply map_ext_in; intros y Hy.
    assert (HE : forall c', In y (xexports Σ (T c')) -> xr c' < r).
    { intros c' He; assert (xr c' < xr c); [|lia].
      apply tRank; left; exists y; split; [exact (exports_provs Σ T _ _ He)|].
      exact (globals_dname Σ T _ _ Hy). }
    rewrite (proj1 (select_corrB γs la lb γa γb r y Fa Fb Sa Sb RIa RIb Cab Cba HE)); reflexivity.
  Qed.

  Lemma present_corrB γs la lb (γa γb : State) r c :
    FinalSB γs γa -> FinalSB γs γb -> SI γa -> SI γb -> RootInj Σ la γa -> RootInj Σ lb γb ->
    CorrespB γs la lb γa γb r -> CorrespB γs lb la γb γa r -> orank c <= r ->
    present γa c = present γb c.
  Proof.
    intros Fa Fb Sa Sb RIa RIb Cab Cba Hr; unfold KeysOptional.present; apply filter_ext_in; intros y Hy.
    assert (HE : forall c', In y (xexports Σ (T c')) -> xr c' < r).
    { intros c' He; assert (xr c' < orank c); [|lia].
      apply Hrank; left; exists y; split; [apply in_or_app; right; exact He | right; exact Hy]. }
    unfold Scoped.selected.
    rewrite (sel_X N_eq_dec Σ oprog γa y), (sel_X N_eq_dec Σ oprog γb y).
    rewrite (proj1 (select_corrB γs la lb γa γb r y Fa Fb Sa Sb RIa RIb Cab Cba HE)).
    reflexivity.
  Qed.

  (** *** Filling in components *)
  Definition QR (x y : XC) : Prop :=
    fst (base x) = fst (base y) /\ scope x = scope y /\ env x = env y /\ tick x = tick y.

  (** Two matched roots: presence and selection from [select] below. *)
  Lemma fill_root γs la lb (γa γb : State) r :
    FinalSB γs γa -> FinalSB γs γb -> SI γa -> SI γb -> Fresh N_eq_dec Σ oprog γa -> Fresh N_eq_dec Σ oprog γb ->
    EFresh γa -> EFresh γb -> RootInj Σ la γa -> RootInj Σ lb γb ->
    CorrespB γs la lb γa γb r -> CorrespB γs lb la γb γa r -> FillRootAt Σ rank' QR γa γb r.
  Proof.
    intros Fa Fb Sa Sb Fra Frb Ea Eb RIa RIb Cab Cba na fa nb fb Ha Hb Pa Pb (E1 & E2 & E3 & E4) Hr.
    assert (Ep : snd (base (fcomp fb)) = snd (base (fcomp fa))).
    { rewrite (Ea na fa Ha), (Eb nb fb Hb), (expected_root N_eq_dec Σ oprog γa fa Pa),
              (expected_root N_eq_dec Σ oprog γb fb Pb), E1.
      symmetry; apply (present_corrB γs la lb γa γb r _ Fa Fb Sa Sb RIa RIb Cab Cba); exact Hr. }
    assert (Eb' : base (fcomp fb) = base (fcomp fa)).
    { destruct (base (fcomp fb)) as [cb Sb'], (base (fcomp fa)) as [ca Sa']; cbn in *; congruence. }
    rewrite (xc_eta (fcomp fb)), (xc_eta (fcomp fa)), (Fra na fa Ha), (Frb nb fb Hb), Eb', E2, E3, E4.
    f_equal; symmetry; exact (choose_corrB γs la lb γa γb r _ Fa Fb Sa Sb RIa RIb Cab Cba Hr).
  Qed.

  (** Two children of parents with the same component and with the same
      base: the same presence and selection, read off the parent. *)
  Lemma fill_child (γa γb : State) r :
    SI γa -> SI γb -> EFresh γa -> EFresh γb -> FillChildAt Σ rank' bse γa γb r.
  Proof.
    intros Sa Sb Ea Eb na fa pa fpa nb fb pb fpb Ha Hpa Hfpa Hb Hpb Hfpb Ep Ebse _.
    pose proof (si_child _ _ _ _ Sa na fa pa fpa Ha Hpa Hfpa) as Ca.
    pose proof (si_child _ _ _ _ Sb nb fb pb fpb Hb Hpb Hfpb) as Cb.
    pose proof (Ea na fa Ha) as Xa; pose proof (Eb nb fb Hb) as Xb.
    unfold KeysOptional.expected, KeysOptional.parent_sel in Xa, Xb.
    rewrite Hpa, Hfpa in Xa; rewrite Hpb, Hfpb, Ep in Xb.
    unfold bse in Ebse; injection Ebse as E1 E2 E3 _ E4.
    assert (Eb' : base (fcomp fb) = base (fcomp fa)).
    { destruct (base (fcomp fb)) as [cb Sb'], (base (fcomp fa)) as [ca Sa']; cbn in *; congruence. }
    rewrite (xc_eta (fcomp fb)), (xc_eta (fcomp fa)), Ca, Cb, Ep, Eb', E2, E3, E4.
    reflexivity.
  Qed.

  Lemma roots_matchB (γ0 γ1 γ2 : State) :
    OKRootKeep Σ γ0 γ1 -> OKRootKeep Σ γ0 γ2 -> settled Σ prog' γ1 -> NoFailed Σ γ1 ->
    RootsMatchG Σ QR (fun n => n) (fun n => n) γ1 γ2.
  Proof.
    intros [A1 _] [A2 B2] St NF n fa Ha Hp.
    destruct (A1 n fa Ha Hp) as (f0 & H0 & P0 & Cb0 & Cs0 & Ce0 & Ct0 & D0).
    destruct (settled_shape Σ prog' γ1 n fa St NF Ha) as [Hd _].
    destruct (B2 n f0 H0 P0 ltac:(congruence)) as (fb & Hb & Pb & _).
    destruct (A2 n fb Hb Pb) as (f0' & H0' & _ & Cb1 & Cs1 & Ce1 & Ct1 & _).
    rewrite H0 in H0'; injection H0' as <-.
    exists n, fb; split; [exact Hb|]; split; [exact Pb|]; split; [reflexivity|].
    unfold QR; repeat split; congruence.
  Qed.

  (** ** Confluence with spawn *)

  (** Two lifecycle runs of [kostep] from a common state, ending quiet with
      no failure, agree up to renaming once every Inactive fiber takes what
      its next begin would choose ([onormB] changes nothing else: bindings,
      parents, lives, the first components of base components, scopes,
      environments and ticks stay as they are, and Active fibers are
      untouched); and every exported name is resolved alike, with the same
      ties. *)
  Theorem kospawn_confluenceB (γ0 γ1 γ2 : State) :
    OIB γ0 -> KOLRun γ0 γ1 -> KOLRun γ0 γ2 ->
    koquiet γ1 -> koquiet γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    Agree Σ (onormB γ1) (onormB γ2) /\
    (forall y, select γ1 y = select γ2 y /\ tied N_eq_dec Σ T γ1 y = tied N_eq_dec Σ T γ2 y).
  Proof.
    intros I0 R1 R2 Q1 Q2 NF1 NF2.
    destruct (kolrun_invB γ0 γ1 I0 R1) as [I1 K1].
    destruct (kolrun_invB γ0 γ2 I0 R2) as [I2 K2].
    destruct (final_onormB γ1 I1 Q1 NF1) as (P1 & SL1 & St1 & NF1').
    destruct (final_onormB γ2 I2 Q2 NF2) as (P2 & SL2 & St2 & NF2').
    set (γs := [onormB γ1; onormB γ2]).
    assert (XS : Forall (OSpawnProv Σ Sp) γs).
    { constructor; [exact (ospawnprov_orf γ1 _ (proj2 (ob_k γ1 I1)) (proj1 (orfb_norm γ1)))|].
      constructor; [exact (ospawnprov_orf γ2 _ (proj2 (ob_k γ2 I2)) (proj1 (orfb_norm γ2))) | constructor]. }
    assert (F1 : FinalSB γs (onormB γ1)) by (apply finalSB_of; [left; reflexivity | assumption..]).
    assert (F2 : FinalSB γs (onormB γ2)) by (apply finalSB_of; [right; left; reflexivity | assumption..]).
    pose proof (fresh_onormB γ1 I1 Q1 NF1) as Fr1; pose proof (fresh_onormB γ2 I2 Q2 NF2) as Fr2.
    pose proof (efresh_onormB γ1 I1 Q1 NF1) as E1; pose proof (efresh_onormB γ2 I2 Q2 NF2) as E2.
    pose proof (si_onormB γ1 I1 Q1 NF1) as N1; pose proof (si_onormB γ2 I2 Q2 NF2) as N2.
    pose proof (okrk_trans Σ _ _ _ K1 (okrk_orf Σ γ1 _ (proj1 (orfb_norm γ1)))) as K1'.
    pose proof (okrk_trans Σ _ _ _ K2 (okrk_orf Σ γ2 _ (proj1 (orfb_norm γ2)))) as K2'.
    assert (RI : forall γ : State, RootInj Σ (fun n => n) γ) by (intros γ n n' f f' _ _ _ _ E; exact E).
    assert (RM12 := roots_matchB γ0 _ _ K1' K2' St1 NF1').
    assert (RM21 := roots_matchB γ0 _ _ K2' K1' St2 NF2').
    assert (HA : forall x y, Above Σ (TG γs) x y -> rank' x < rank' y) by (intros x y; exact (above_TG γs x y XS)).
    destruct (corresp_allG kdec Σ (TG γs) rank' HA (wb_all _ Hwb) bse Hbse_rank QR _ _ (onormB γ1) (onormB γ2)
                F1 F2 RM12 RM21
                (fun r C12 C21 =>
                   conj (fill_root γs _ _ _ _ r F1 F2 N1 N2 Fr1 Fr2 E1 E2 (RI _) (RI _) C12 C21)
                     (conj (fill_root γs _ _ _ _ r F2 F1 N2 N1 Fr2 Fr1 E2 E1 (RI _) (RI _) C21 C12)
                        (conj (fill_child _ _ r N1 N2 E1 E2) (fill_child _ _ r N2 N1 E2 E1))))
                (Datatypes.S Rb)) as [C12 C21].
    split.
    - exact (final_agree_corr kdec Σ (TG γs) rank' Rb (fun x => Hbnd (fst (base x))) (wb_all _ Hwb) (ti_all _ HTI) (HCom_T _) bse
               _ _ (onormB γ1) (onormB γ2) F1 F2 (RI _) (RI _) C12 C21).
    - intros y.
      assert (HE : forall c', In y (xexports Σ (T c')) -> xr c' < Datatypes.S Rb)
        by (intros c' _; pose proof (Hbnd (fst c')); unfold xr, KeysOptionalSpawn.xr; lia).
      destruct (select_corrB γs _ _ (onormB γ1) (onormB γ2) _ y F1 F2 N1 N2 (RI _) (RI _) C12 C21 HE) as [Es Et].
      unfold onormB in Es, Et.
      rewrite (select_orf N_eq_dec Σ oprog γ1 _ y (proj1 (orfb_norm γ1))),
              (select_orf N_eq_dec Σ oprog γ2 _ y (proj1 (orfb_norm γ2))) in Es.
      rewrite (tied_orf N_eq_dec Σ oprog γ1 _ y (proj1 (orfb_norm γ1))),
              (tied_orf N_eq_dec Σ oprog γ2 _ y (proj1 (orfb_norm γ2))) in Et.
      auto.
  Qed.

  (** From the initial state. *)
  Corollary kospawn_confluenceB_init (γ1 γ2 : State) :
    KOLRun (@init Key Σ XC) γ1 -> KOLRun (@init Key Σ XC) γ2 ->
    koquiet γ1 -> koquiet γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    Agree Σ (onormB γ1) (onormB γ2) /\
    (forall y, select γ1 y = select γ2 y /\ tied N_eq_dec Σ T γ1 y = tied N_eq_dec Σ T γ2 y).
  Proof. apply kospawn_confluenceB; exact oib_init. Qed.
  (** ** Control confluence without [oTotal]

      When bodies spawn nothing and no accumulator holds a spawn item at
      the start, every fiber is a root and the renaming of
      [kospawn_confluenceB] is the identity. That gives the conclusions of
      [KeysOptionalConf.kocontrol_confluence] with no [oTotal] (the
      candidate lists are replaced by what they are read for: [select] and
      [tied]), and the services' states agree as well. *)
  Section NoSpawn.
  Hypothesis oNoSpawn : forall c T d, ~ SpawnIn Σ d (obody Σ (oprog c) T).

  Lemma NSpB : forall x y, ~ SpawnIn Σ y (body Σ (prog' x)).
  Proof.
    intros x y H; cbn [Scoped.prog' body] in H.
    pose proof (ScopedTerm.spawnin_lift N_eq_dec Σ T _ _ _ _ H) as H1; cbn in H1.
    destruct (KeysOptionalLive.spawnin_olift Σ _ _ H1) as (d0 & _ & H2).
    exact (oNoSpawn _ _ _ H2).
  Qed.

  Lemma tinv_ns (γ : State) : OKInv γ -> NoSpawnInv Σ γ -> TInvW kdec Σ prog' γ.
  Proof.
    intros [[[W P U _ _] SO] _] NS; split.
    - exact (wf_K N_eq_dec Σ oprog _ rsX γ W).
    - exact (prov_K N_eq_dec Σ oprog _ rsX γ P).
    - split; [exact U|]; intros x fx m fm Hx Hu; destruct (NS x fx m Hx Hu).
    - exact SO.
  Qed.

  Lemma ns_kstep (γ γ' : State) n ℓ :
    OKInv γ -> NoSpawnInv Σ γ -> In ℓ (@lifecycle_labels CC n) ->
    Scoped.kstep N_eq_dec Σ T γ ℓ = Some γ' -> NoSpawnInv Σ γ'.
  Proof.
    intros OK NS Hin H.
    destruct (kstep_core N_eq_dec Σ T γ γ' ℓ H)
      as [St|[(m & f & _ & Hm & Hl & _ & Hpm & St)|[(m & St)|(m & i & f & E & _)]]].
    - assert (Hlc : is_lifecycle (klab Σ T γ ℓ)).
      { exists n; cbn in Hin |- *.
        destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]; cbn; tauto. }
      exact (ns_step kdec Σ prog' NSpB γ γ' _ (lifecycle_not_react _ Hlc) (tinv_ns γ OK NS) NS St).
    - assert (Hlc : is_lifecycle (@LBegin XC m)) by (exists m; cbn; auto).
      assert (OKr : OKInv (Scoped.recomp N_eq_dec Σ T γ m f)).
      { apply (okinv_after N_eq_dec Σ C_eq_dec oprog Sp Sp_body (rsP N_eq_dec Σ C_eq_dec oprog γ) _
                 (rsP_ok N_eq_dec Σ C_eq_dec oprog Sp Sp_reacts γ (proj2 OK))).
        exact (ktinv_recomp N_eq_dec Σ (tableK N_eq_dec Σ oprog (rsP N_eq_dec Σ C_eq_dec oprog γ)) γ m f
                 (proj1 OK) Hm Hl Hpm). }
      assert (NSr : NoSpawnInv Σ (Scoped.recomp N_eq_dec Σ T γ m f)).
      { intros q fq x Hq; unfold Scoped.recomp in Hq; rewrite fibers_refiber in Hq.
        destruct (Nat.eqb_spec q m) as [->|]; [injection Hq as <-; exact (NS m f x Hm) | exact (NS q fq x Hq)]. }
      exact (ns_step kdec Σ prog' NSpB _ γ' _ (lifecycle_not_react _ Hlc) (tinv_ns _ OKr NSr) NSr St).
    - assert (NR : forall a b, @ORestart XC m <> OReact a b) by (intros a b E; discriminate E).
      exact (ns_step kdec Σ prog' NSpB γ γ' _ NR (tinv_ns γ OK NS) NS St).
    - subst ℓ; exfalso; cbn in Hin; intuition discriminate.
  Qed.

  Lemma ns_kostep (γ γ' : State) n ℓ :
    OKInv γ -> NoSpawnInv Σ γ -> In ℓ (@lifecycle_labels C n) -> kostep γ ℓ = Some γ' -> NoSpawnInv Σ γ'.
  Proof.
    intros OK NS Hin H.
    destruct (kostep_cases' N_eq_dec Σ oprog γ γ' ℓ H)
      as [St|[(q & f & _ & Hq & Hl & St)|(q & f & acc & w & Hq & _ & Hl & ->)]].
    - exact (ns_kstep γ γ' n _ OK NS (olab_lifecycle ℓ n Hin) St).
    - pose proof (okinv_orecomp N_eq_dec Σ C_eq_dec oprog Sp Onr γ q f OK Hq Hl) as OK1.
      assert (NS1 : NoSpawnInv Σ (orecomp γ q f)).
      { intros m fm x Hm; rewrite orecomp_eq, fibers_refiber in Hm.
        destruct (Nat.eqb_spec m q) as [->|]; [injection Hm as <-; exact (NS q f x Hq) | exact (NS m fm x Hm)]. }
      exact (ns_kstep _ γ' q (LBegin q) OK1 NS1 ltac:(cbn; auto) St).
    - intros m fm x Hm; rewrite fibers_set_life in Hm.
      destruct (Nat.eqb_spec m q) as [->|].
      + injection Hm as <-; intros Hx; apply (NS q f x Hq).
        destruct Hl as [(P & Hl & _)|(Hl & _)]; rewrite Hl; exact Hx.
      + exact (NS m fm x Hm).
  Qed.

  Lemma kolrun_ns (γ0 γ : State) : OIB γ0 -> NoSpawnInv Σ γ0 -> KOLRun γ0 γ -> NoSpawnInv Σ γ.
  Proof.
    intros I0 N0 R; induction R as [γ|γ n ℓ γ1 γ2 Hin Hs R IH]; [exact N0|].
    destruct (oib_kostep γ γ1 n ℓ I0 Hin Hs) as [I1 _].
    exact (IH I1 (ns_kostep γ γ1 n ℓ (ob_k _ I0) N0 Hin Hs)).
  Qed.

  Lemma ns_rootB (γ : State) n f : WF γ -> NoSpawnInv Σ γ -> fibers γ n = Some f -> fparent f = None.
  Proof.
    intros W NS Hn; destruct (fparent f) as [q|] eqn:Hp; [|reflexivity].
    destruct (Preservation.wf_parent _ _ _ _ W n f q Hn Hp) as (fq & Hq & _ & Hu).
    destruct (NS q fq n Hq Hu).
  Qed.

  Lemma cn_rootsB (γ : State) n x :
    (forall m g, fibers γ m = Some g -> fparent g = None) -> CN Σ (fun n => n) γ n x -> x = CRoot n.
  Proof.
    intros Hr H; destruct H as [n f Hn Hp|n f p fp x j Hn Hp _ _ _]; [reflexivity|].
    rewrite (Hr n f Hn) in Hp; discriminate.
  Qed.

  Lemma onormB_fibers (γ : State) n g :
    fibers (onormB γ) n = Some g -> exists f, fibers γ n = Some f /\ g = onfibB γ f.
  Proof.
    intros H; cbn in H; destruct (fibers γ n) as [f|]; [|discriminate].
    injection H as <-; exists f; auto.
  Qed.

  Lemma onfibB_fields (γ : State) f :
    fparent (onfibB γ f) = fparent f /\ life (onfibB γ f) = life f /\
    fst (base (fcomp (onfibB γ f))) = fst (base (fcomp f)) /\ scope (fcomp (onfibB γ f)) = scope (fcomp f) /\
    env (fcomp (onfibB γ f)) = env (fcomp f) /\
    (is_installed (life f) = true -> onfibB γ f = f).
  Proof.
    split; [exact (onfibB_parent γ f)|]; split; [exact (onfibB_life γ f)|].
    destruct f as [x p d l]; unfold onfibB; cbn [Calculus.parent Calculus.life Calculus.comp].
    destruct (Calculus.is_installed Σ l); [repeat split; auto|].
    destruct p; (repeat split; try reflexivity; intros E; discriminate E).
  Qed.

  Theorem kocontrol_confluence_nt (γ0 γ1 γ2 : State) :
    OIB γ0 -> NoSpawnInv Σ γ0 -> KOLRun γ0 γ1 -> KOLRun γ0 γ2 ->
    koquiet γ1 -> koquiet γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    (forall n, (exists f, fibers γ1 n = Some f) <-> (exists f, fibers γ2 n = Some f)) /\
    (forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
       fst (base (fcomp f1)) = fst (base (fcomp f2)) /\ scope (fcomp f1) = scope (fcomp f2) /\
       env (fcomp f1) = env (fcomp f2) /\ is_active (life f1) = is_active (life f2) /\
       (is_active (life f1) = true -> base (fcomp f1) = base (fcomp f2) /\ sel (fcomp f1) = sel (fcomp f2))) /\
    (forall k, option_map owner (binds γ1 k) = option_map owner (binds γ2 k)) /\
    (forall k b1 b2, binds γ1 k = Some b1 -> binds γ2 k = Some b2 -> bst Σ b1 ≃ bst Σ b2) /\
    (forall y, select γ1 y = select γ2 y /\ tied N_eq_dec Σ T γ1 y = tied N_eq_dec Σ T γ2 y).
  Proof.
    intros I0 N0 R1 R2 Q1 Q2 NF1 NF2.
    destruct (kospawn_confluenceB γ0 γ1 γ2 I0 R1 R2 Q1 Q2 NF1 NF2) as [A Sel].
    destruct A as (_ & _ & _ & _ & M12 & M21 & B12 & B21 & BS).
    destruct (kolrun_invB γ0 γ1 I0 R1) as [I1 _]; destruct (kolrun_invB γ0 γ2 I0 R2) as [I2 _].
    pose proof (kolrun_ns γ0 γ1 I0 N0 R1) as N1; pose proof (kolrun_ns γ0 γ2 I0 N0 R2) as N2.
    pose proof (tw_wf _ _ _ _ (tinv_ns γ1 (ob_k _ I1) N1)) as W1.
    pose proof (tw_wf _ _ _ _ (tinv_ns γ2 (ob_k _ I2) N2)) as W2.
    assert (Rt : forall γ, WF γ -> NoSpawnInv Σ γ ->
                 forall m g, fibers (onormB γ) m = Some g -> fparent g = None).
    { intros γ W NS m g Hg; destruct (onormB_fibers γ m g Hg) as (f & Hf & ->).
      rewrite (proj1 (onfibB_fields γ f)); exact (ns_rootB γ m f W NS Hf). }
    assert (Cn : forall γ, WF γ -> NoSpawnInv Σ γ ->
                 forall m f, fibers γ m = Some f -> CN Σ (fun n => n) (onormB γ) m (CRoot m)).
    { intros γ W NS m f Hf.
      apply (cn_root Σ (fun n => n) (onormB γ) m (onfibB γ f)); [cbn; rewrite Hf; reflexivity|].
      rewrite (proj1 (onfibB_fields γ f)); exact (ns_rootB γ m f W NS Hf). }
    assert (Mt12 : forall n f1, fibers γ1 n = Some f1 -> exists f2, fibers γ2 n = Some f2 /\
               fcomp (onfibB γ2 f2) = fcomp (onfibB γ1 f1) /\ is_active (life f2) = is_active (life f1)).
    { intros n f1 H1.
      assert (H1' : fibers (onormB γ1) n = Some (onfibB γ1 f1)) by (cbn; rewrite H1; reflexivity).
      destruct (M12 (CRoot n) n _ (Cn γ1 W1 N1 n f1 H1) H1') as (n2 & g2 & C2 & G2 & Ec & Ea).
      pose proof (cn_rootsB _ n2 _ (Rt γ2 W2 N2) C2) as E; injection E as <-.
      destruct (onormB_fibers γ2 n g2 G2) as (f2 & F2 & ->).
      exists f2; split; [exact F2|]; split; [exact Ec|].
      rewrite <- (proj1 (proj2 (onfibB_fields γ2 f2))), Ea, (proj1 (proj2 (onfibB_fields γ1 f1))); reflexivity. }
    assert (Mt21 : forall n f2, fibers γ2 n = Some f2 -> exists f1, fibers γ1 n = Some f1).
    { intros n f2 H2.
      assert (H2' : fibers (onormB γ2) n = Some (onfibB γ2 f2)) by (cbn; rewrite H2; reflexivity).
      destruct (M21 (CRoot n) n _ (Cn γ2 W2 N2 n f2 H2) H2') as (n1 & g1 & C1 & G1 & _).
      pose proof (cn_rootsB _ n1 _ (Rt γ1 W1 N1) C1) as E; injection E as <-.
      destruct (onormB_fibers γ1 n g1 G1) as (f1 & F1 & _); exists f1; exact F1. }
    assert (Ins : forall l : @Calculus.Life Key Σ XC, is_active l = true -> is_installed l = true)
      by (intros [] H; first [discriminate | reflexivity]).
    split; [|split; [|split; [|split]]].
    - intros n; split; [intros [f1 H1]; destruct (Mt12 n f1 H1) as (f2 & H2 & _); exists f2; exact H2|].
      intros [f2 H2]; exact (Mt21 n f2 H2).
    - intros n f1 f2 H1 H2.
      destruct (Mt12 n f1 H1) as (f2' & H2' & Ec & Ea); rewrite H2 in H2'; injection H2' as <-.
      destruct (onfibB_fields γ1 f1) as (_ & _ & Eb1 & Es1 & Ee1 & Ei1).
      destruct (onfibB_fields γ2 f2) as (_ & _ & Eb2 & Es2 & Ee2 & Ei2).
      split; [rewrite <- Eb1, <- Eb2, Ec; reflexivity|].
      split; [rewrite <- Es1, <- Es2, Ec; reflexivity|].
      split; [rewrite <- Ee1, <- Ee2, Ec; reflexivity|].
      split; [symmetry; exact Ea|].
      intros Ha.
      rewrite <- (Ei1 (Ins _ Ha)), <- (Ei2 (Ins _ ltac:(rewrite Ea; exact Ha))), Ec; split; reflexivity.
    - intros k; destruct (binds γ1 k) as [b1|] eqn:Hb1, (binds γ2 k) as [b2|] eqn:Hb2; cbn.
      + destruct (wf_bind _ _ _ _ W1 k b1 Hb1) as (fo & Ho & _).
        destruct (B12 k b1 _ Hb1 (Cn γ1 W1 N1 _ fo Ho)) as (bb & Hbb & Cb).
        change (binds γ2 k = Some bb) in Hbb; rewrite Hb2 in Hbb; injection Hbb as <-.
        pose proof (cn_rootsB _ _ _ (Rt γ2 W2 N2) Cb) as E; injection E as E; rewrite E; reflexivity.
      + destruct (wf_bind _ _ _ _ W1 k b1 Hb1) as (fo & Ho & _).
        destruct (B12 k b1 _ Hb1 (Cn γ1 W1 N1 _ fo Ho)) as (bb & Hbb & _).
        change (binds γ2 k = Some bb) in Hbb; congruence.
      + destruct (wf_bind _ _ _ _ W2 k b2 Hb2) as (fo & Ho & _).
        destruct (B21 k b2 _ Hb2 (Cn γ2 W2 N2 _ fo Ho)) as (bb & Hbb & _).
        change (binds γ1 k = Some bb) in Hbb; congruence.
      + reflexivity.
    - exact BS.
    - exact Sel.
  Qed.
  End NoSpawn.

End KeysOptionalSpawnB.
