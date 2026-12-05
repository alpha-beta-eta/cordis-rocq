(** * Hygienic keys with optional dependencies: confluence of control states
    (keys/DESIGN.md, section 7)

    Counterpart of [ScopedConf.kcontrol_confluence] for the composition of
    [KeysOptional.v]. From a common state, two executions of lifecycle
    steps of [kostep] that end quiet with no fiber failed leave
    - the same fibers present, with the same base components (up to the
      presence chosen at the last begin), scopes and private environments;
    - the same of them Active, and every Active fiber with the same
      presence and the same selection;
    - every key bound by the same fiber;
    - the same candidates for every exported name, so the same resolution
      and the same ties.

    What [ScopedConf] cannot do as it stands: X-Begin re-chooses presence
    first ([orecomp]), which changes the fiber's base component, so the
    base is not fixed along the run ([KStatic]). Here the fixed part is the
    first component of the base ([OStatic]); the presence a fiber has at a
    quiet state is the one it would choose ([ofr], from
    [KeysOptionalLive.koquiet_settled]), and that is read off the
    resolution of its optional names, whose providers have lower rank
    ([OAbove]). So the induction on the rank of [ScopedConf] goes through
    with the target after choosing both ([bt']) in place of [bt]: at a
    quiet state with no failure a fiber is Active iff [bt'] is defined
    ([act_bt']), and [bt'] reads the visibility of keys named by required
    dependencies and optional names, and the candidates for exported and
    optional names, all with providers of lower rank.

    Scope, as for [ScopedConf]: components that spawn nothing (a reaction
    child is not a lifecycle step), from a state of [CInv] (no spawn undo
    items) whose fibers are roots. Presence of a child reads its parent's
    selection, which is not fixed along the run for an Inactive parent;
    with no spawn there is no child. The hypotheses are those of
    [KeysOptionalLive] ([OptNotReq], [OAbove], [OSub]) and of
    [ScopedConf] (bounded bodies, every path to [Done] provides).

    Nothing in the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery
  Progress Termination Confluence.
From CordisKeys Require Import Scoped ScopedSafety ScopedTerm ScopedProgress ScopedConf
  KeysOptional KeysOptionalLive.
Import ListNotations.

Section KeysOptionalConf.
  Context {N : Type} (N_eq_dec : forall x y : N, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Context (oprog : C -> @OComponent N Σ C).

  Local Notation CC := (@C' N C).
  Local Notation XC := (@XC N CC).
  Local Notation Key := (@Key N).
  Local Notation State := (@State Key Σ XC).
  Local Notation Fiber := (@Fiber Key Σ XC).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation fparent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation is_active := (is_active Σ).
  Local Notation owner := (owner Σ).
  Local Notation kdec := (key_eq_dec N_eq_dec).
  Local Notation rsX := (rsX Σ oprog).
  Local Notation T := (tableK N_eq_dec Σ oprog rsX).
  Local Notation prog' := (Scoped.prog' N_eq_dec Σ T).
  Local Notation step := (Calculus.step kdec Σ prog').
  Local Notation kstep := (Scoped.kstep N_eq_dec Σ T).
  Local Notation kostep := (KeysOptional.kostep N_eq_dec Σ oprog).
  Local Notation orecomp := (KeysOptional.orecomp N_eq_dec Σ oprog).
  Local Notation expected := (KeysOptional.expected N_eq_dec Σ oprog).
  Local Notation ofresh := (KeysOptional.ofresh N_eq_dec Σ oprog).
  Local Notation present := (KeysOptional.present N_eq_dec Σ oprog).
  Local Notation chosen := (KeysOptional.chosen N_eq_dec Σ oprog).
  Local Notation select := (Scoped.select N_eq_dec Σ T).
  Local Notation selected := (Scoped.selected N_eq_dec Σ T).
  Local Notation candidates := (Scoped.candidates N_eq_dec Σ T).
  Local Notation choose := (Scoped.choose N_eq_dec Σ T).
  Local Notation all_selected := (Scoped.all_selected N_eq_dec Σ T).
  Local Notation globals := (Scoped.globals Σ T).
  Local Notation fresh := (Scoped.fresh N_eq_dec Σ T).
  Local Notation target := (Calculus.target Σ prog').
  Local Notation WF := (WF kdec Σ prog').
  Local Notation CInv := (CInv kdec Σ prog').
  Local Notation SI := (SI N_eq_dec Σ T).
  Local Notation oopt c := (oopt Σ (oprog c)).
  Local Notation odn c := (map dname (odeps Σ (oprog c))).
  Local Notation oprovs c := (oprivs Σ (oprog c) ++ oexports Σ (oprog c)).

  (** ** Hypotheses *)
  Variable Sp : C -> C -> Prop.
  Hypothesis Sp_body : forall c T d, SpawnIn Σ d (obody Σ (oprog c) T) -> Sp c d.
  Hypothesis Sp_reacts : forall c d, In d (oreacts Σ (oprog c)) -> Sp c d.
  Variable Kb : nat.
  Hypothesis oHK : forall c T, Termination.Bounded Σ Kb (obody Σ (oprog c) T).
  Variable orank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c d, OAbove Σ oprog Sp c d -> orank c < orank d.
  Hypothesis Hbnd : forall c, orank c <= Rb.
  Hypothesis Onr : OptNotReq Σ oprog.
  Hypothesis oSub : OSub Σ oprog Sp.
  Hypothesis oNoSpawn : forall c T d, ~ SpawnIn Σ d (obody Σ (oprog c) T).
  Hypothesis oTotal : forall c T y, In y (oprovs c) -> AllDoneProv Σ y (obody Σ (oprog c) T).

  Local Notation OKInv := (OKInv N_eq_dec Σ C_eq_dec oprog Sp Kb).
  Local Notation bt' := (bt' N_eq_dec Σ oprog rsX).
  Local Notation obase := (obase N_eq_dec Σ oprog).
  Local Notation oxc := (oxc N_eq_dec Σ oprog).
  Local Notation ofr := (ofr N_eq_dec Σ oprog rsX).

  Definition xr (x : CC) : nat := orank (fst x).

  (** ** The keys hypotheses for the table [T] *)
  Lemma tHK : forall x, Termination.Bounded Σ Kb (xbody Σ (T x)).
  Proof.
    intros x; cbn.
    assert (B : forall j (P : @Prog N Σ C), Termination.Bounded Σ j P -> Termination.Bounded Σ j (@olift N Σ C P))
      by (intros j P H; induction H; cbn; constructor; auto).
    apply B, oHK.
  Qed.

  Lemma spawnin_olift' d (P : @Prog N Σ C) :
    SpawnIn Σ d (@olift N Σ C P) -> exists d0, SpawnIn Σ d0 P.
  Proof.
    induction P as [| |y a κ IH|y st Q IH|c Q IH]; cbn; intros H; inversion H; subst.
    - match goal with H' : SpawnIn Σ d (olift Σ (κ ?o)) |- _ =>
        destruct (IH o H') as [d0 Hd]; exists d0; econstructor; exact Hd end.
    - destruct (IH H1) as [d0 Hd]; exists d0; constructor; exact Hd.
    - exists c; constructor.
    - destruct (IH H1) as [d0 Hd]; exists d0; constructor; exact Hd.
  Qed.

  Lemma tNoSpawn : forall x y, ~ SpawnIn Σ y (xbody Σ (T x)).
  Proof.
    intros x y H; cbn in H.
    destruct (spawnin_olift' _ _ H) as [d0 Hd]; exact (oNoSpawn _ _ _ Hd).
  Qed.

  Lemma adp_olift y (P : @Prog N Σ C) : AllDoneProv Σ y P -> AllDoneProv Σ y (@olift N Σ C P).
  Proof. intros H; induction H; cbn; constructor; auto. Qed.

  Lemma tTotal : forall x y, In y (xprovs Σ T x) -> AllDoneProv Σ y (xbody Σ (T x)).
  Proof. intros x y H; cbn; apply adp_olift, oTotal; exact H. Qed.

  Lemma tRank : forall x y, KAbove Σ T x y -> xr x < xr y.
  Proof.
    intros x y [(z & Hp & Hd)|Hs]; unfold xr; apply Hrank.
    - left; exists z; split; [exact Hp|].
      cbn in Hd; rewrite map_app in Hd; apply in_app_or in Hd as [Hd|Hd]; [left; exact Hd | right].
      rewrite map_map in Hd; cbn in Hd; rewrite map_id in Hd.
      unfold KeysOptional.chosen in Hd; apply filter_In in Hd as [_ Hd]; exact (nmem_In' N_eq_dec _ _ Hd).
    - right; destruct Hs as [Hs|Hs].
      + exfalso; exact (tNoSpawn _ _ Hs).
      + cbn in Hs; unfold KeysOptionalLive.rsX in Hs; apply in_map_iff in Hs as (c & <- & Hc).
        exact (Sp_reacts _ _ Hc).
  Qed.

  (** ** The invariant *)
  Definition KOI (γ : State) : Prop := CInv Kb γ /\ OKInv γ.

  Lemma koi_si (γ : State) : KOI γ -> SI γ.
  Proof. intros [_ [[K _] _]]; exact (si_K N_eq_dec Σ oprog _ rsX γ (ki_si _ _ _ _ K)). Qed.

  Lemma koi_kc (γ : State) : KOI γ -> KCInv N_eq_dec Σ T Kb γ.
  Proof. intros I; split; [exact (proj1 I) | exact (koi_si γ I)]. Qed.

  Lemma koi_wf (γ : State) : KOI γ -> WF γ.
  Proof. intros I; exact (t_wf _ _ _ _ _ (c_t _ _ _ _ _ (proj1 I))). Qed.

  Lemma fibers_orecomp (γ : State) n f m :
    fibers (orecomp γ n f) m =
    if Nat.eqb m n then Some (mkFiber Σ (ox N_eq_dec Σ oprog γ f) (fparent f) (disposed f) (life f))
    else fibers γ m.
  Proof. rewrite orecomp_eq; reflexivity. Qed.

  Lemma cinv_orecomp (γ : State) n f :
    KOI γ -> fibers γ n = Some f -> life f = Inactive Σ None -> CInv Kb (orecomp γ n f).
  Proof.
    intros [CI OI] Hn Hl.
    destruct CI as [[W P [U Sp'] LB SO] PI NS].
    destruct (okinv_orecomp N_eq_dec Σ C_eq_dec oprog Sp Kb Onr γ n f OI Hn Hl) as [[[W' P' U' _ _] _] _].
    pose proof (wf_K N_eq_dec Σ oprog _ rsX _ W') as W''.
    assert (Hb : forall m fm, fibers (orecomp γ n f) m = Some fm ->
                 (m = n /\ life fm = Inactive Σ None) \/ (m <> n /\ fibers γ m = Some fm)).
    { intros m fm H; rewrite fibers_orecomp in H.
      destruct (Nat.eqb_spec m n) as [->|Hne]; [injection H as <-; left; auto|right; auto]. }
    assert (Hacc : forall m fm, fibers (orecomp γ n f) m = Some fm ->
                   exists fm0, fibers γ m = Some fm0 /\ life fm = life fm0).
    { intros m fm H; rewrite fibers_orecomp in H.
      destruct (Nat.eqb_spec m n) as [->|]; [injection H as <-; exists f; auto|eauto]. }
    split; [split|..].
    - exact W''.
    - destruct P'; split; assumption.
    - split; [exact U'|].
      intros x fx m fm Hx Hu; destruct (Hacc x fx Hx) as (fx0 & Hx0 & E).
      rewrite E in Hu; destruct (NS x fx0 m Hx0 Hu).
    - intros m fm P0 acc w Hm Hlm; destruct (Hb m fm Hm) as [[_ E]|[_ Hm0]].
      + rewrite E in Hlm; discriminate.
      + exact (LB m fm P0 acc w Hm0 Hlm).
    - intros x fx m fm Hx Hu; destruct (Hacc x fx Hx) as (fx0 & Hx0 & E).
      rewrite E in Hu; destruct (NS x fx0 m Hx0 Hu).
    - intros m fm Hm; destruct (Hb m fm Hm) as [[_ E]|[_ Hm0]].
      + unfold PIF; rewrite E; exact I.
      + exact (PI m fm Hm0).
    - intros x fx m Hx Hu; destruct (Hacc x fx Hx) as (fx0 & Hx0 & E).
      rewrite E in Hu; exact (NS x fx0 m Hx0 Hu).
  Qed.

  (** ** What stays put along a run *)
  Definition OStatic (γ0 γ : State) : Prop :=
    (forall m fm, fibers γ m = Some fm ->
       exists f0, fibers γ0 m = Some f0 /\ fst (base (fcomp fm)) = fst (base (fcomp f0)) /\
                  scope (fcomp fm) = scope (fcomp f0) /\ env (fcomp fm) = env (fcomp f0) /\
                  disposed fm = disposed f0 /\ fparent fm = fparent f0) /\
    (forall m f0, fibers γ0 m = Some f0 -> disposed f0 = false -> exists fm, fibers γ m = Some fm).

  Lemma ostatic_refl (γ : State) : OStatic γ γ.
  Proof. split; [intros m fm H; exists fm; auto 7 | intros m f0 H _; eauto]. Qed.

  Lemma ostatic_trans (γ0 γ1 γ2 : State) : OStatic γ0 γ1 -> OStatic γ1 γ2 -> OStatic γ0 γ2.
  Proof.
    intros [S1 S2] [T1 T2]; split.
    - intros m fm H; destruct (T1 m fm H) as (f1 & H1 & Hb1 & Hs1 & He1 & Hd1 & Hp1).
      destruct (S1 m f1 H1) as (f0 & H0 & Hb0 & Hs0 & He0 & Hd0 & Hp0).
      exists f0; split; [exact H0 | repeat split; congruence].
    - intros m f0 H0 Hd; destruct (S2 m f0 H0 Hd) as [f1 H1].
      destruct (S1 m f1 H1) as (f0' & H0' & _ & _ & _ & Hd1 & _).
      rewrite H0 in H0'; injection H0' as <-.
      apply (T2 m f1 H1); congruence.
  Qed.

  (** A core step keeps the parents of the fibers it keeps. *)
  Lemma ostatic_core (γ γ' : State) ℓ :
    WF γ -> step γ ℓ = Some γ' -> KStatic Σ γ γ' -> OStatic γ γ'.
  Proof.
    intros W H [K1 K2]; split; [|exact K2].
    intros m fm Hm; destruct (K1 m fm Hm) as (f0 & H0 & Hb & Hs & He & Hd).
    destruct (fiber_step kdec Σ prog' γ γ' ℓ m f0 fm W H H0 Hm) as (_ & Hp & _).
    exists f0; split; [exact H0|]; rewrite Hb; auto.
  Qed.

  Lemma ostatic_kstep (γ γ' : State) n ℓ :
    KOI γ -> In ℓ (@lifecycle_labels CC n) -> kstep γ ℓ = Some γ' -> KStatic Σ γ γ' -> OStatic γ γ'.
  Proof.
    intros I Hin H [K1 K2]; split; [|exact K2].
    pose proof (koi_wf γ I) as W.
    intros m fm Hm; destruct (K1 m fm Hm) as (f0 & H0 & Hb & Hs & He & Hd).
    exists f0; split; [exact H0|]; rewrite Hb; split; [reflexivity|]; split; [exact Hs|]; split; [exact He|].
    split; [exact Hd|].
    destruct (kstep_core N_eq_dec Σ T γ γ' ℓ H)
      as [St|[(q & f & _ & Hq & Hl & _ & Hp & St)|[(q & St)|(q & i & f & E & _)]]].
    - exact (proj1 (proj2 (fiber_step kdec Σ prog' γ γ' _ m f0 fm W St H0 Hm))).
    - set (γ1 := Scoped.recomp N_eq_dec Σ T γ q f) in St.
      assert (W1 : WF γ1) by (apply (wf_recomp N_eq_dec Σ T γ q f W Hq); rewrite Hl; reflexivity).
      assert (Hm1 : exists f1, fibers γ1 m = Some f1 /\ fparent f1 = fparent f0).
      { unfold γ1, Scoped.recomp; cbn; unfold fupd.
        destruct (Nat.eqb_spec m q) as [->|]; [rewrite Hq in H0; injection H0 as <-|]; eexists; split; eauto. }
      destruct Hm1 as (f1 & Hm1 & Ep).
      rewrite <- Ep; exact (proj1 (proj2 (fiber_step kdec Σ prog' γ1 γ' _ m f1 fm W1 St Hm1 Hm))).
    - exact (proj1 (proj2 (fiber_step kdec Σ prog' γ γ' _ m f0 fm W St H0 Hm))).
    - subst ℓ; exfalso; cbn in Hin; intuition discriminate.
  Qed.

  (** ** Lifecycle runs of [kostep] *)
  Inductive KOLRun : State -> State -> Prop :=
  | kolr_nil γ : KOLRun γ γ
  | kolr_cons γ n ℓ γ1 γ2 : In ℓ (@lifecycle_labels C n) -> kostep γ ℓ = Some γ1 -> KOLRun γ1 γ2 ->
                            KOLRun γ γ2.

  Lemma olab_lifecycle ℓ n : In ℓ (@lifecycle_labels C n) -> In (olab ℓ) (@lifecycle_labels CC n).
  Proof. cbn; intros H; repeat destruct H as [<-|H]; cbn; tauto. Qed.

  Lemma kostep_koi (γ γ' : State) n ℓ :
    KOI γ -> In ℓ (@lifecycle_labels C n) -> kostep γ ℓ = Some γ' -> KOI γ' /\ OStatic γ γ'.
  Proof.
    intros I Hin H.
    pose proof (okinv_step N_eq_dec Σ C_eq_dec oprog Sp Sp_body Sp_reacts Kb oHK Onr γ γ' ℓ (proj2 I) H) as O'.
    destruct (kostep_cases' N_eq_dec Σ oprog γ γ' ℓ H)
      as [S|[(q & f & _ & Hq & Hl & S)|(q & f & acc & w & Hq & _ & Hl & ->)]].
    - change (kstep γ (olab ℓ) = Some γ') in S.
      destruct (kstep_cinv N_eq_dec Σ T Kb tHK xr tRank tNoSpawn tTotal γ γ' n (olab ℓ) (koi_kc γ I)
                  (olab_lifecycle ℓ n Hin) S) as [[C' _] K].
      split; [split; [exact C' | exact O'] | exact (ostatic_kstep γ γ' n _ I (olab_lifecycle ℓ n Hin) S K)].
    - change (kstep (orecomp γ q f) (LBegin q) = Some γ') in S.
      assert (I1 : KOI (orecomp γ q f)).
      { split; [exact (cinv_orecomp γ q f I Hq Hl)|].
        exact (okinv_orecomp N_eq_dec Σ C_eq_dec oprog Sp Kb Onr γ q f (proj2 I) Hq Hl). }
      assert (Hin1 : In (@LBegin CC q) (lifecycle_labels q)) by (cbn; auto).
      destruct (kstep_cinv N_eq_dec Σ T Kb tHK xr tRank tNoSpawn tTotal _ γ' q _ (koi_kc _ I1) Hin1 S)
        as [[C' _] K].
      split; [split; [exact C' | exact O']|].
      apply (ostatic_trans _ (orecomp γ q f)); [|exact (ostatic_kstep _ γ' q _ I1 Hin1 S K)].
      split.
      + intros m fm Hm; rewrite fibers_orecomp in Hm.
        destruct (Nat.eqb_spec m q) as [->|]; [injection Hm as <-; exists f; cbn; auto 7|exists fm; auto 7].
      + intros m f0 H0 _; rewrite fibers_orecomp; destruct (Nat.eqb_spec m q); eauto.
    - assert (Hl' : (exists P, life f = Loading Σ P acc w) \/ life f = Active Σ acc w)
        by (destruct Hl as [(P & Hl & _)|(Hl & _)]; [left; exists P; exact Hl | right; exact Hl]).
      destruct (KeysOptional.forced_core N_eq_dec Σ oprog γ q f
                  (match life f with Loading _ _ _ _ => LDivert q | _ => LLeave q end) Hq
                  (fun P acc' w' E => ltac:(rewrite E; reflexivity))
                  (fun acc' w' E => ltac:(rewrite E; reflexivity)) acc w Hl') as [St|St].
      + assert (NR : forall a b, (match life f with Loading _ _ _ _ => @LDivert XC q | _ => LLeave q end) <> OReact a b)
          by (intros a b; destruct (life f); discriminate).
        assert (Hlc : is_lifecycle (match life f with Loading _ _ _ _ => @LDivert XC q | _ => LLeave q end))
          by (exists q; destruct (life f); cbn; tauto).
        pose proof (cinv_step kdec Σ prog' Kb (HK' N_eq_dec Σ T Kb tHK) (NoSpawn' N_eq_dec Σ T tNoSpawn)
                      (Total' N_eq_dec Σ T tTotal) γ _ _ NR (proj1 I) St) as C'.
        split; [split; [exact C' | exact O']|].
        apply (ostatic_core γ _ _ (koi_wf γ I) St).
        exact (static_k Σ γ _ (lstep_static kdec Σ prog' Kb (fun x => xr (base x)) (Hrank' N_eq_dec Σ T xr tRank tNoSpawn) (NoSpawn' N_eq_dec Σ T tNoSpawn) γ _ _ (proj1 I) Hlc St)).
      + assert (NR : forall a b, @ORestart XC q <> OReact a b) by (intros a b E; discriminate E).
        pose proof (cinv_step kdec Σ prog' Kb (HK' N_eq_dec Σ T Kb tHK) (NoSpawn' N_eq_dec Σ T tNoSpawn)
                      (Total' N_eq_dec Σ T tTotal) γ _ _ NR (proj1 I) St) as C'.
        split; [split; [exact C' | exact O']|].
        exact (ostatic_core γ _ _ (koi_wf γ I) St (kstatic_restart N_eq_dec Σ T γ _ q St)).
  Qed.

  Lemma klrun_koi (γ0 γ : State) : KOI γ0 -> KOLRun γ0 γ -> KOI γ /\ OStatic γ0 γ.
  Proof.
    intros I0 R; induction R as [γ|γ n ℓ γ1 γ2 Hin Hs R IH].
    - split; [exact I0 | apply ostatic_refl].
    - destruct (kostep_koi γ γ1 n ℓ I0 Hin Hs) as [I1 S1].
      destruct (IH I1) as [I2 S2]; split; [exact I2 | exact (ostatic_trans _ _ _ S1 S2)].
  Qed.

  (** ** Final states *)
  Local Notation koquiet := (KeysOptionalLive.koquiet N_eq_dec Σ oprog).
  Local Notation kosettled := (KeysOptionalLive.kosettled N_eq_dec Σ oprog).

  Lemma final_kosettled (γ : State) : KOI γ -> koquiet γ -> kosettled γ.
  Proof.
    intros I Q; exact (koquiet_settled N_eq_dec Σ C_eq_dec oprog Sp Sp_body Sp_reacts Kb orank Rb Hrank Hbnd
                         Onr oSub γ (proj2 I) Q).
  Qed.

  Lemma koshape (γ : State) n f :
    kosettled γ -> NoFailed Σ γ -> fibers γ n = Some f ->
    disposed f = false /\
    ((life f = Inactive Σ None /\ bt' γ n = None) \/
     (exists acc w, life f = Active Σ acc w /\ target γ n = Some w /\ ofr γ f = true)).
  Proof.
    intros St NF Hn; pose proof (St n f Hn) as Sf; unfold KeysOptionalLive.kosettled_fiber in Sf.
    destruct (life f) as [[e|]|P acc w|acc w|acc w z] eqn:Hl.
    - exfalso; exact (NF n f e Hn Hl).
    - destruct Sf as [Hd Hb]; split; [exact Hd | left; auto].
    - destruct Sf.
    - destruct Sf as [Ht F]; split.
      + unfold Calculus.target in Ht; rewrite Hn in Ht; destruct (disposed f); [discriminate | reflexivity].
      + right; exists acc, w; split; [reflexivity|]; split; [exact Ht | exact F].
    - destruct Sf.
  Qed.

  (** At a quiet state with no failure, a fiber is Active iff choosing both
      presence and selection would give it a target. *)
  Lemma act_bt' (γ : State) n f :
    KOI γ -> koquiet γ -> NoFailed Σ γ -> fibers γ n = Some f ->
    (is_active (life f) = true <-> bt' γ n <> None).
  Proof.
    intros I Q NF Hn.
    destruct (koshape γ n f (final_kosettled γ I Q) NF Hn) as [_ [[Hl Hb]|(acc & w & Hl & Ht & F)]].
    - rewrite Hl; split; [discriminate | intros E; contradiction].
    - rewrite Hl; split; [intros _ | reflexivity].
      rewrite (bt'_ofr N_eq_dec Σ oprog rsX γ n f Hn F), Ht; discriminate.
  Qed.

  (** A key is bound by [m] iff [m] is Active and may provide it. *)
  Lemma owner_ko (γ : State) k m :
    KOI γ -> koquiet γ -> NoFailed Σ γ ->
    (option_map owner (binds γ k) = Some m <->
     exists fm, fibers γ m = Some fm /\ is_active (life fm) = true /\ In k (provs Σ (prog' (fcomp fm)))).
  Proof.
    intros I Q NF.
    pose proof (koi_wf γ I) as W.
    pose proof (final_kosettled γ I Q) as St.
    split.
    - destruct (binds γ k) as [b|] eqn:Hb; cbn; [intros [= <-] | discriminate].
      destruct (wf_bind kdec Σ prog' γ W k b Hb) as (fo & Ho & Hio & Hko & _).
      exists fo; split; [exact Ho|]; split; [|exact (kmem_In kdec k _ Hko)].
      destruct (koshape γ _ fo St NF Ho) as [_ [[Hl _]|(acc & w & Hl & _)]];
        rewrite Hl in *; [discriminate | reflexivity].
    - intros (fm & Hm & Ha & Hk).
      destruct (active_provides N_eq_dec Σ T Kb γ m fm k (koi_kc γ I) Hm Ha Hk) as (b & Hb & Ho).
      rewrite Hb; cbn; congruence.
  Qed.

  (** ** What a fiber reads, from the first component of its base *)
  Lemma provs_ostatic (x1 x2 : XC) :
    fst (base x1) = fst (base x2) -> scope x1 = scope x2 -> provs Σ (prog' x1) = provs Σ (prog' x2).
  Proof.
    intros Eb Es.
    change (provs Σ (prog' x1)) with (map (pair (scope x1)) (oprovs (fst (base x1)))).
    change (provs Σ (prog' x2)) with (map (pair (scope x2)) (oprovs (fst (base x2)))).
    rewrite Eb, Es; reflexivity.
  Qed.

  Lemma provs_in (x : XC) k : In k (provs Σ (prog' x)) -> In (snd k) (oprovs (fst (base x))).
  Proof.
    change (provs Σ (prog' x)) with (map (pair (scope x)) (oprovs (fst (base x)))).
    intros H; apply in_map_iff in H as (y & <- & Hy); exact Hy.
  Qed.

  Lemma dnames_T (x : CC) y :
    In y (map dname (xdeps Σ (T x))) -> In y (odn (fst x)) \/ In y (oopt (fst x)).
  Proof.
    destruct x as [c S].
    change (xdeps Σ (T (c, S))) with (odeps Σ (oprog c) ++ map Global (chosen c S)).
    rewrite map_app; intros H; apply in_app_or in H as [H|H]; [left; exact H | right]; cbn.
    rewrite map_map in H; cbn in H; rewrite map_id in H.
    unfold KeysOptional.chosen in H; apply filter_In in H as [_ H]; exact (nmem_In' N_eq_dec _ _ H).
  Qed.

  Lemma og_odn c y : In y (KeysOptionalLive.og Σ oprog c) -> In y (odn c).
  Proof.
    unfold KeysOptionalLive.og; induction (odeps Σ (oprog c)) as [|d l IH]; cbn; [tauto|]; intros H.
    destruct d as [z|z]; cbn in H |- *.
    - right; exact (IH H).
    - destruct H as [<-|H]; [left; reflexivity | right; exact (IH H)].
  Qed.

  Lemma cand_eq (γ1 γ2 : State) y m fm1 fm2 :
    fibers γ1 m = Some fm1 -> fibers γ2 m = Some fm2 ->
    fst (base (fcomp fm1)) = fst (base (fcomp fm2)) -> scope (fcomp fm1) = scope (fcomp fm2) ->
    ((exists p, visible Σ γ1 (scope (fcomp fm1), y) = Some p) <->
     (exists p, visible Σ γ2 (scope (fcomp fm1), y) = Some p)) ->
    Scoped.candidate N_eq_dec Σ T γ1 y m = Scoped.candidate N_eq_dec Σ T γ2 y m.
  Proof.
    intros H1 H2 Eb Es E; unfold Scoped.candidate; rewrite H1, H2; cbv zeta.
    change (xexports Σ (T (base (fcomp fm1)))) with (oexports Σ (oprog (fst (base (fcomp fm1))))).
    change (xexports Σ (T (base (fcomp fm2)))) with (oexports Σ (oprog (fst (base (fcomp fm2))))).
    change (xprio Σ (T (base (fcomp fm1)))) with (oprio Σ (oprog (fst (base (fcomp fm1))))).
    change (xprio Σ (T (base (fcomp fm2)))) with (oprio Σ (oprog (fst (base (fcomp fm2))))).
    rewrite <- Eb, <- Es.
    destruct (nmem N_eq_dec y (oexports Σ (oprog (fst (base (fcomp fm1)))))); [|reflexivity].
    destruct (visible Σ γ1 (scope (fcomp fm1), y)) as [p1|] eqn:V1,
             (visible Σ γ2 (scope (fcomp fm1), y)) as [p2|] eqn:V2; try reflexivity.
    - exfalso; destruct (proj1 E (ex_intro _ p1 eq_refl)) as [p F]; discriminate.
    - exfalso; destruct (proj2 E (ex_intro _ p2 eq_refl)) as [p F]; discriminate.
  Qed.

  Lemma sel_X (γ : State) y : Scoped.select N_eq_dec Σ (xprog' N_eq_dec Σ oprog) γ y = select γ y.
  Proof. reflexivity. Qed.

  (** Every fiber a root. *)
  Definition Roots (γ : State) : Prop := forall m fm, fibers γ m = Some fm -> fparent fm = None.

  Lemma expected_root (γ : State) f :
    fparent f = None -> expected γ f = present γ (fst (base (fcomp f))).
  Proof. intros P; unfold KeysOptional.expected; cbv zeta; rewrite P; reflexivity. Qed.

  (** ** Control confluence *)
  Theorem kocontrol_confluence (γ0 γ1 γ2 : State) :
    KOI γ0 -> Roots γ0 -> KOLRun γ0 γ1 -> KOLRun γ0 γ2 ->
    koquiet γ1 -> koquiet γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    (forall n, (exists f, fibers γ1 n = Some f) <-> (exists f, fibers γ2 n = Some f)) /\
    (forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
       fst (base (fcomp f1)) = fst (base (fcomp f2)) /\ scope (fcomp f1) = scope (fcomp f2) /\
       env (fcomp f1) = env (fcomp f2) /\ is_active (life f1) = is_active (life f2) /\
       (is_active (life f1) = true -> base (fcomp f1) = base (fcomp f2) /\ sel (fcomp f1) = sel (fcomp f2))) /\
    (forall k, option_map owner (binds γ1 k) = option_map owner (binds γ2 k)) /\
    (forall y, candidates γ1 y = candidates γ2 y).
  Proof.
    intros I0 Rt R1 R2 Q1 Q2 NF1 NF2.
    destruct (klrun_koi γ0 γ1 I0 R1) as [C1 [T1 U1]].
    destruct (klrun_koi γ0 γ2 I0 R2) as [C2 [T2 U2]].
    pose proof (final_kosettled γ1 C1 Q1) as St1.
    pose proof (final_kosettled γ2 C2 Q2) as St2.
    pose proof (koi_wf γ1 C1) as W1.
    pose proof (koi_wf γ2 C2) as W2.
    (* the domain is fixed by the start state *)
    assert (Dom : forall n, (exists f, fibers γ1 n = Some f) <-> (exists f, fibers γ2 n = Some f)).
    { assert (Pres : forall γ, OStatic γ0 γ -> kosettled γ -> NoFailed Σ γ ->
                forall n, (exists f, fibers γ n = Some f) <->
                          exists f0, fibers γ0 n = Some f0 /\ disposed f0 = false).
      { intros γ [Ta Ub] St NF n; split.
        - intros [f Hf]; destruct (Ta n f Hf) as (f0 & H0 & _ & _ & _ & Hd & _).
          exists f0; split; [exact H0|].
          rewrite <- Hd; exact (proj1 (koshape γ n f St NF Hf)).
        - intros (f0 & H0 & Hd); exact (Ub n f0 H0 Hd). }
      intros n; rewrite (Pres γ1 (conj T1 U1) St1 NF1 n), (Pres γ2 (conj T2 U2) St2 NF2 n); reflexivity. }
    (* static data agree; every fiber is a root *)
    assert (Sta : forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
              fst (base (fcomp f1)) = fst (base (fcomp f2)) /\ scope (fcomp f1) = scope (fcomp f2) /\
              env (fcomp f1) = env (fcomp f2) /\ disposed f1 = disposed f2 /\
              fparent f1 = None /\ fparent f2 = None).
    { intros n f1 f2 H1 H2.
      destruct (T1 n f1 H1) as (f0 & H0 & Hb1 & Hs1 & He1 & Hd1 & Hp1).
      destruct (T2 n f2 H2) as (f0' & H0' & Hb2 & Hs2 & He2 & Hd2 & Hp2).
      rewrite H0 in H0'; injection H0' as <-.
      pose proof (Rt n f0 H0) as Hr; repeat split; congruence. }
    (* visibility of a key from the activity of its providers *)
    assert (VisFrom : forall k,
              (forall m fm1 fm2, fibers γ1 m = Some fm1 -> fibers γ2 m = Some fm2 ->
                 In (snd k) (oprovs (fst (base (fcomp fm1)))) -> is_active (life fm1) = is_active (life fm2)) ->
              ((exists p, visible Σ γ1 k = Some p) <-> (exists p, visible Σ γ2 k = Some p))).
    { intros k HA; rewrite (vis_k N_eq_dec Σ T Kb γ1 k (koi_kc γ1 C1)), (vis_k N_eq_dec Σ T Kb γ2 k (koi_kc γ2 C2)).
      split; intros (m & fm & Hm & Ha & Hk).
      - destruct (proj1 (Dom m) (ex_intro _ fm Hm)) as [fm2 Hm2].
        destruct (Sta m fm fm2 Hm Hm2) as (Eb & Es & _).
        exists m, fm2; split; [exact Hm2|]; split; [rewrite <- (HA m fm fm2 Hm Hm2 (provs_in _ k Hk)); exact Ha|].
        rewrite <- (provs_ostatic _ _ Eb Es); exact Hk.
      - destruct (proj2 (Dom m) (ex_intro _ fm Hm)) as [fm1 Hm1].
        destruct (Sta m fm1 fm Hm1 Hm) as (Eb & Es & _).
        rewrite <- (provs_ostatic _ _ Eb Es) in Hk.
        exists m, fm1; split; [exact Hm1|]; split; [rewrite (HA m fm1 fm Hm1 Hm (provs_in _ k Hk)); exact Ha|].
        exact Hk. }
    (* candidates from visibility *)
    assert (CandFrom : forall y,
              (forall s, (exists p, visible Σ γ1 (s, y) = Some p) <-> (exists p, visible Σ γ2 (s, y) = Some p)) ->
              candidates γ1 y = candidates γ2 y).
    { intros y HV.
      rewrite (candidates_ext N_eq_dec Σ T γ1 y (next Σ γ1 + next Σ γ2) W1) by lia.
      rewrite (candidates_ext N_eq_dec Σ T γ2 y (next Σ γ1 + next Σ γ2) W2) by lia.
      apply omap_ext_in; intros m _.
      destruct (fibers γ1 m) as [fm1|] eqn:H1, (fibers γ2 m) as [fm2|] eqn:H2.
      - destruct (Sta m fm1 fm2 H1 H2) as (Eb & Es & _).
        pose proof (cand_eq γ1 γ2 y m fm1 fm2 H1 H2 Eb Es (HV _)) as X; first [exact X | exact (eq_sym X) | rewrite H1, H2 in X; exact X | rewrite H1, H2 in X; exact (eq_sym X)].
      - exfalso; destruct (proj1 (Dom m) (ex_intro _ fm1 H1)) as [f F]; congruence.
      - exfalso; destruct (proj2 (Dom m) (ex_intro _ fm2 H2)) as [f F]; congruence.
      - unfold Scoped.candidate; rewrite H1, H2; reflexivity. }
    (* activity agrees, by induction on the rank *)
    assert (Act : forall r n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
              orank (fst (base (fcomp f1))) < r -> is_active (life f1) = is_active (life f2)).
    { induction r as [|r IH]; intros n f1 f2 H1 H2 Hr; [lia|].
      destruct (Sta n f1 f2 H1 H2) as (Eb & Es & Ee & Ed & P1 & P2).
      (* keys named by [n]'s required dependencies and optional names *)
      assert (VisN : forall k, In (snd k) (odn (fst (base (fcomp f1)))) \/ In (snd k) (oopt (fst (base (fcomp f1)))) ->
                ((exists p, visible Σ γ1 k = Some p) <-> (exists p, visible Σ γ2 k = Some p))).
      { intros k Hk; apply VisFrom; intros m fm1 fm2 Hm1 Hm2 Hp.
        apply (IH m fm1 fm2 Hm1 Hm2).
        assert (orank (fst (base (fcomp fm1))) < orank (fst (base (fcomp f1))))
          by (apply Hrank; left; exists (snd k); split; [exact Hp | exact Hk]).
        lia. }
      assert (SelO : forall y, In y (odn (fst (base (fcomp f1)))) \/ In y (oopt (fst (base (fcomp f1)))) ->
                select γ2 y = select γ1 y).
      { intros y Hy; unfold Scoped.select; rewrite (CandFrom y); [reflexivity|].
        intros s; exact (VisN (s, y) Hy). }
      assert (Eexp : expected γ1 f1 = expected γ2 f2).
      { rewrite (expected_root γ1 f1 P1), (expected_root γ2 f2 P2), <- Eb.
        unfold KeysOptional.present; apply filter_ext_in; intros y Hy.
        unfold Scoped.selected; rewrite (sel_X γ1 y), (sel_X γ2 y), (SelO y (or_intror Hy)); reflexivity. }
      assert (Eob : obase γ1 f1 = obase γ2 f2)
        by (unfold KeysOptionalLive.obase; rewrite Eb, Eexp; reflexivity).
      assert (SelG : forall y, In y (globals (obase γ1 f1)) -> select γ2 y = select γ1 y).
      { intros y Hy; unfold KeysOptionalLive.obase in Hy; rewrite globals_K in Hy.
        apply in_app_or in Hy as [Hy|Hy]; apply SelO; [left; exact (og_odn _ _ Hy) | right].
        unfold KeysOptional.chosen in Hy; apply filter_In in Hy as [_ Hy]; exact (nmem_In' N_eq_dec _ _ Hy). }
      assert (Ebt : bt' γ1 n <> None <-> bt' γ2 n <> None).
      { unfold KeysOptionalLive.bt'; rewrite H1, H2, <- Ed.
        destruct (disposed f1); [tauto|].
        rewrite <- Eob, (all_selected_ext N_eq_dec Σ T γ1 γ2 _ SelG).
        destruct (all_selected γ1 (obase γ1 f1)); [|tauto].
        rewrite <- (deps_rcomp_static N_eq_dec Σ T γ1 γ2 (oxc γ1 f1) (oxc γ2 f2) Eob Ee).
        - apply resolve_some_iff; intros k Hk.
          apply VisN; exact (dnames_T _ _ (deps_keyof N_eq_dec Σ T _ k Hk)).
        - change (base (oxc γ1 f1)) with (obase γ1 f1); change (base (oxc γ2 f2)) with (obase γ2 f2).
          rewrite <- Eob; symmetry; exact (choose_ext N_eq_dec Σ T γ1 γ2 _ SelG). }
      pose proof (act_bt' γ1 n f1 C1 Q1 NF1 H1) as A1.
      pose proof (act_bt' γ2 n f2 C2 Q2 NF2 H2) as A2.
      destruct (is_active (life f1)), (is_active (life f2)); try reflexivity; exfalso.
      - discriminate (proj2 A2 (proj1 Ebt (proj1 A1 eq_refl))).
      - discriminate (proj2 A1 (proj2 Ebt (proj1 A2 eq_refl))). }
    assert (ActAll : forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
              is_active (life f1) = is_active (life f2))
      by (intros n f1 f2 H1 H2; exact (Act (S (orank (fst (base (fcomp f1))))) n f1 f2 H1 H2 ltac:(lia))).
    assert (Vis : forall k, (exists p, visible Σ γ1 k = Some p) <-> (exists p, visible Σ γ2 k = Some p))
      by (intros k; apply VisFrom; intros m fm1 fm2 Hm1 Hm2 _; exact (ActAll m fm1 fm2 Hm1 Hm2)).
    assert (Cand : forall y, candidates γ1 y = candidates γ2 y)
      by (intros y; apply CandFrom; intros s; apply Vis).
    assert (SelAll : forall y, select γ1 y = select γ2 y)
      by (intros y; unfold Scoped.select; rewrite Cand; reflexivity).
    split; [exact Dom|]; split; [|split; [|exact Cand]].
    - intros n f1 f2 H1 H2.
      destruct (Sta n f1 f2 H1 H2) as (Eb & Es & Ee & _ & P1 & P2).
      pose proof (ActAll n f1 f2 H1 H2) as Ea.
      split; [exact Eb|]; split; [exact Es|]; split; [exact Ee|]; split; [exact Ea|].
      intros A1.
      destruct (koshape γ1 n f1 St1 NF1 H1) as [_ [[Hl _]|(acc1 & w1 & Hl1 & _ & F1)]];
        [rewrite Hl in A1; discriminate|].
      assert (A2 : is_active (life f2) = true) by congruence.
      destruct (koshape γ2 n f2 St2 NF2 H2) as [_ [[Hl _]|(acc2 & w2 & Hl2 & _ & F2)]];
        [rewrite Hl in A2; discriminate|].
      unfold KeysOptionalLive.ofr in F1, F2.
      apply andb_true_iff in F1 as [F1 Fo1]; apply andb_true_iff in F2 as [F2 Fo2].
      assert (Eexp : expected γ1 f1 = expected γ2 f2).
      { rewrite (expected_root γ1 f1 P1), (expected_root γ2 f2 P2), <- Eb.
        unfold KeysOptional.present; apply filter_ext; intros y.
        unfold Scoped.selected; rewrite (sel_X γ1 y), (sel_X γ2 y), SelAll; reflexivity. }
      assert (Eb' : base (fcomp f1) = base (fcomp f2)).
      { pose proof (ofresh_expected N_eq_dec Σ oprog γ1 f1 Fo1) as X1.
        pose proof (ofresh_expected N_eq_dec Σ oprog γ2 f2 Fo2) as X2.
        destruct (base (fcomp f1)) as [c1 S1], (base (fcomp f2)) as [c2 S2]; cbn in *; congruence. }
      split; [exact Eb'|].
      unfold Scoped.fresh in F1, F2; apply andb_true_iff in F1 as [_ F1]; apply andb_true_iff in F2 as [_ F2].
      destruct (list_eq_dec (Scoped.ns_eq_dec N_eq_dec) (sel (fcomp f1)) (choose γ1 (base (fcomp f1)))) as [E1|];
        [|discriminate].
      destruct (list_eq_dec (Scoped.ns_eq_dec N_eq_dec) (sel (fcomp f2)) (choose γ2 (base (fcomp f2)))) as [E2|];
        [|discriminate].
      rewrite E1, E2, <- Eb'; unfold Scoped.choose; apply map_ext; intros y; rewrite SelAll; reflexivity.
    - intros k.
      assert (O : forall m, option_map owner (binds γ1 k) = Some m <->
                            option_map owner (binds γ2 k) = Some m).
      { intros m; rewrite (owner_ko γ1 k m C1 Q1 NF1), (owner_ko γ2 k m C2 Q2 NF2).
        split; intros (fm & Hm & Ha & Hp).
        - destruct (proj1 (Dom m) (ex_intro _ fm Hm)) as [fm2 Hm2].
          destruct (Sta m fm fm2 Hm Hm2) as (Eb & Es & _).
          exists fm2; split; [exact Hm2|]; split; [rewrite <- (ActAll m fm fm2 Hm Hm2); exact Ha|].
          rewrite <- (provs_ostatic _ _ Eb Es); exact Hp.
        - destruct (proj2 (Dom m) (ex_intro _ fm Hm)) as [fm1 Hm1].
          destruct (Sta m fm1 fm Hm1 Hm) as (Eb & Es & _).
          exists fm1; split; [exact Hm1|]; split; [rewrite (ActAll m fm1 fm Hm1 Hm); exact Ha|].
          rewrite (provs_ostatic _ _ Eb Es); exact Hp. }
      destruct (option_map owner (binds γ1 k)) as [m1|] eqn:O1,
               (option_map owner (binds γ2 k)) as [m2|] eqn:O2; try reflexivity.
      + pose proof (proj1 (O m1) eq_refl) as E; congruence.
      + pose proof (proj1 (O m1) eq_refl) as E; congruence.
      + pose proof (proj2 (O m2) eq_refl) as E; congruence.
  Qed.

  (** The same resolution, and the same conflicts reported. *)
  Corollary koselect_confluence (γ0 γ1 γ2 : State) :
    KOI γ0 -> Roots γ0 -> KOLRun γ0 γ1 -> KOLRun γ0 γ2 ->
    koquiet γ1 -> koquiet γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    forall y, select γ1 y = select γ2 y /\ Scoped.tied N_eq_dec Σ T γ1 y = Scoped.tied N_eq_dec Σ T γ2 y.
  Proof.
    intros I0 Rt R1 R2 Q1 Q2 NF1 NF2 y.
    destruct (kocontrol_confluence γ0 γ1 γ2 I0 Rt R1 R2 Q1 Q2 NF1 NF2) as (_ & _ & _ & Cand).
    unfold Scoped.select, Scoped.tied; rewrite (Cand y); auto.
  Qed.
End KeysOptionalConf.
