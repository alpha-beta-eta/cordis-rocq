(** * Hygienic keys with optional dependencies: termination and progress

    The keys theorems ([ScopedTerm.ktermination],
    [ScopedProgress.kquiet_settled]) do not apply to [KeysOptional.kostep]
    as they stand: X-Begin re-chooses presence first ([orecomp]), which
    changes a fiber's base component, and X-Step, X-Divert, X-Leave also
    check that presence is current ([ofresh]). The proofs follow the keys
    ones with the freshness check [ofr] = [fresh && ofresh] and the target
    after choosing both ([bt'], read at the base [obase] the next begin
    would give). Termination is an instance of [Reselect]: X-Begin prepares
    by [obprep] (re-choose presence, then [ScopedTerm.kprep]), and the
    measure is [Reselect.muR]; no bound on bodies is assumed.

    The invariant [OKInv]: the keys invariant [KTInv] for the table of the
    state ([tableK (rsP γ)], whose handler lists are extended by the base
    components of the present children, as in [KeysIntersectLive]: a
    child's base changes at [orecomp], so no fixed table records where it
    came from), and the base-level spawn provenance [OSpawnProv] for a
    relation [Sp] that contains what bodies spawn and the handlers
    ([OSpawns] is the least one). It holds along every execution under
    [OptNotReq] ([okinv_reachable]); [si_orecomp] is where [OptNotReq] is
    used.

    Results, under [OptNotReq] and the rank obligation [OAbove] (it rises
    along provision, to required and optional dependents, and along [Sp]):
    - [kotermination], [kotermination_reachable], [kono_infinite_run]:
      lifecycle steps of [kostep] alone terminate;
    - [koquiet_settled], [koquiet_settled_reachable]: with the static
      obligation [OSub] (a parent declares the required exported names of
      what it spawns), a state where no lifecycle step applies is settled
      ([kosettled]: no fiber Loading or Unloading, an Active fiber on
      target with both choices current, an Inactive one not disposed and,
      without an error, with no target after choosing both).

    Stability of presence below the stepping fiber ([expected_stable]):
    a root's presence reads [select] on its optional names, whose
    providers have lower rank; a child's reads its parent's selection,
    which a step keeps. Re-choosing an Inactive fiber keeps every [bt']
    ([refiber_stable]). Confluence is not covered. Nothing in the core
    imports this file. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress Termination.
From Cordis Require Import Ext.Reselect.
From CordisKeys Require Import Scoped ScopedSafety ScopedTerm KeysOptional.
Import ListNotations.

Section KeysOptionalLive.
  Context {N : Type} (N_eq_dec : forall x y : N, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Context (oprog : C -> @OComponent N Σ C).

  Local Notation CC := (@C' N C).
  Local Notation XC := (@XC N CC).
  Local Notation Key := (@Key N).
  Local Notation State := (@State Key Σ XC).
  Local Notation Fiber := (@Fiber Key Σ XC).
  Local Notation Life := (@Life Key Σ XC).
  Local Notation Undo := (@Undo Key Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation fparent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation kdec := (key_eq_dec N_eq_dec).
  Local Notation X' := (xprog' N_eq_dec Σ oprog).
  Local Notation orecomp := (orecomp N_eq_dec Σ oprog).
  Local Notation expected := (expected N_eq_dec Σ oprog).
  Local Notation ofresh := (ofresh N_eq_dec Σ oprog).
  Local Notation kostep := (kostep N_eq_dec Σ oprog).
  Local Notation chosen := (chosen N_eq_dec Σ oprog).
  Local Notation oopt c := (oopt Σ (oprog c)).

  (** ** Tables that differ in their handlers only *)
  Definition tableK (rs : CC -> list CC) (x : CC) : @XComponent N Σ CC :=
    let o := oprog (fst x) in
    Scoped.mkX Σ (odeps Σ o ++ map Global (chosen (fst x) (snd x))) (oprivs Σ o) (oexports Σ o) (oprio Σ o)
               (olift Σ (obody Σ o (fun y => nmem N_eq_dec y (snd x)))) (rs x) (oinst Σ o).

  Definition rsX (x : CC) : list CC := map (fun c => (c, [])) (oreacts Σ (oprog (fst x))).

  Local Notation kstepK rs := (Scoped.kstep N_eq_dec Σ (tableK rs)).
  Local Notation progK rs := (Scoped.prog' N_eq_dec Σ (tableK rs)).

  Lemma kstep_X (γ : State) ℓ : Scoped.kstep N_eq_dec Σ X' γ ℓ = kstepK rsX γ ℓ.
  Proof. reflexivity. Qed.

  Lemma step_X (γ : State) ℓ :
    Calculus.step kdec Σ (Scoped.prog' N_eq_dec Σ X') γ ℓ = Calculus.step kdec Σ (progK rsX) γ ℓ.
  Proof. reflexivity. Qed.

  Lemma wf_K rs1 rs2 (γ : State) : WF kdec Σ (progK rs1) γ -> WF kdec Σ (progK rs2) γ.
  Proof. intros W; destruct W; split; assumption. Qed.

  Lemma prov_K rs1 rs2 (γ : State) : Prov Σ (progK rs1) γ -> Prov Σ (progK rs2) γ.
  Proof. intros P; destruct P; split; assumption. Qed.

  Lemma si_K rs1 rs2 (γ : State) : SI N_eq_dec Σ (tableK rs1) γ -> SI N_eq_dec Σ (tableK rs2) γ.
  Proof. intros S; destruct S; split; assumption. Qed.

  Lemma kstep_K rs1 rs2 (γ : State) ℓ : (forall n i, ℓ <> OReact n i) -> kstepK rs1 γ ℓ = kstepK rs2 γ ℓ.
  Proof. intros H; destruct ℓ; try reflexivity; exfalso; eapply H; reflexivity. Qed.

  Lemma step_K rs1 rs2 (γ : State) ℓ : (forall n i, ℓ <> OReact n i) ->
    Calculus.step kdec Σ (progK rs1) γ ℓ = Calculus.step kdec Σ (progK rs2) γ ℓ.
  Proof. intros H; destruct ℓ; try reflexivity; exfalso; eapply H; reflexivity. Qed.

  Lemma handlers_K rs1 rs2 x i cs :
    Scoped.handlers N_eq_dec Σ (tableK rs1) x i cs = Scoped.handlers N_eq_dec Σ (tableK rs2) x i cs.
  Proof. revert i; induction cs as [|c cs IH]; intros i; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

  Lemma handlers_app (t : CC -> @XComponent N Σ CC) x i (l1 l2 : list CC) :
    Scoped.handlers N_eq_dec Σ t x i (l1 ++ l2) =
    Scoped.handlers N_eq_dec Σ t x i l1 ++ Scoped.handlers N_eq_dec Σ t x (i + length l1) l2.
  Proof.
    revert i; induction l1 as [|c l1 IH]; intros i; cbn; [rewrite Nat.add_0_r; reflexivity|].
    rewrite IH; do 3 f_equal; lia.
  Qed.

  Lemma react_K rs1 rs2 (γ γ' : State) n i :
    (forall c, exists l, rs2 c = rs1 c ++ l) ->
    kstepK rs1 γ (OReact n i) = Some γ' -> kstepK rs2 γ (OReact n i) = Some γ'.
  Proof.
    intros Hp; cbn [Scoped.kstep].
    destruct (fibers γ n) as [f|]; [|discriminate].
    destruct (life f) as [| |acc0 w0|]; try discriminate.
    set (γr := retick Σ γ n f).
    cbn [Calculus.step]; intros H.
    destruct (fibers γr n) as [g|]; [|discriminate].
    destruct (life g) as [| |acc w|]; try discriminate.
    change (reacts Σ (progK rs1 (fcomp g))) with
      (Scoped.handlers N_eq_dec Σ (tableK rs1) (fcomp g) 0 (rs1 (base (fcomp g)))) in H.
    change (reacts Σ (progK rs2 (fcomp g))) with
      (Scoped.handlers N_eq_dec Σ (tableK rs2) (fcomp g) 0 (rs2 (base (fcomp g)))).
    destruct (nth_error (Scoped.handlers N_eq_dec Σ (tableK rs1) (fcomp g) 0 (rs1 (base (fcomp g)))) i)
      as [c|] eqn:Ec; [|discriminate].
    destruct (Hp (base (fcomp g))) as [l El]; rewrite El, handlers_app, nth_error_app1.
    - rewrite (handlers_K rs2 rs1), Ec; exact H.
    - apply nth_error_Some; rewrite (handlers_K rs2 rs1), Ec; discriminate.
  Qed.

  (** ** Spawning at the level of components *)
  Definition cdec (x y : CC) : {x = y} + {x <> y}.
  Proof.
    destruct x as [a b], y as [a' b'].
    destruct (C_eq_dec a a'); [|right; congruence].
    destruct (list_eq_dec N_eq_dec b b'); [|right; congruence].
    left; congruence.
  Defined.

  Definition OSpawns (c d : C) : Prop :=
    (exists T, SpawnIn Σ d (obody Σ (oprog c) T)) \/ In d (oreacts Σ (oprog c)).

  Lemma ospawns_body c T d : SpawnIn Σ d (obody Σ (oprog c) T) -> OSpawns c d.
  Proof. intros H; left; exists T; exact H. Qed.

  Lemma ospawns_reacts c d : In d (oreacts Σ (oprog c)) -> OSpawns c d.
  Proof. intros H; right; exact H. Qed.

  (** The results are stated for any relation [Sp] between base
      components that contains what a component spawns, under any
      presence, and its handlers; [OSpawns] is the least one. The
      composition with handler families ([KeysTripleLive.v]) takes the one
      that contains every instance of a family. *)
  Variable Sp : C -> C -> Prop.
  Hypothesis Sp_body : forall c T d, SpawnIn Σ d (obody Σ (oprog c) T) -> Sp c d.
  Hypothesis Sp_reacts : forall c d, In d (oreacts Σ (oprog c)) -> Sp c d.

  Definition OSpawnProv (γ : State) : Prop :=
    forall x f m fm, fibers γ x = Some f -> In (USpawn Σ m) (acc_of (life f)) ->
                     fibers γ m = Some fm -> Sp (fst (base (fcomp f))) (fst (base (fcomp fm))).

  Definition spawnedB (γ : State) (acc : list Undo) : list CC :=
    flat_map (fun u => match u with
                       | USpawn _ m => match fibers γ m with Some g => [base (fcomp g)] | None => [] end
                       | _ => []
                       end) acc.

  Definition kidsB (γ : State) (c : CC) : list CC :=
    flat_map (fun q => match fibers γ q with
                       | Some f => if cdec (base (fcomp f)) c then spawnedB γ (acc_of (life f)) else []
                       | None => []
                       end) (names Σ γ).

  Lemma kidsB_in (γ : State) rs x f m fm :
    WF kdec Σ (progK rs) γ -> fibers γ x = Some f -> In (USpawn Σ m) (acc_of (life f)) ->
    fibers γ m = Some fm -> In (base (fcomp fm)) (kidsB γ (base (fcomp f))).
  Proof.
    intros W Hx Hu Hm; unfold kidsB; apply in_flat_map; exists x.
    split; [exact (in_names kdec Σ (progK rs) γ x f W Hx)|].
    rewrite Hx; destruct (cdec (base (fcomp f)) (base (fcomp f))) as [_|Q]; [|contradiction Q; reflexivity].
    unfold spawnedB; apply in_flat_map; exists (USpawn Σ m); split; [exact Hu|].
    rewrite Hm; left; reflexivity.
  Qed.

  Lemma kidsB_spawns (γ : State) c c' : OSpawnProv γ -> In c' (kidsB γ c) -> Sp (fst c) (fst c').
  Proof.
    intros XP H; unfold kidsB in H; apply in_flat_map in H as (q & _ & H).
    destruct (fibers γ q) as [f|] eqn:Hq; [|contradiction].
    destruct (cdec (base (fcomp f)) c) as [<-|]; [|contradiction].
    unfold spawnedB in H; apply in_flat_map in H as (u & Hu & H).
    destruct u as [| |m]; try contradiction.
    destruct (fibers γ m) as [g|] eqn:Hm; [|contradiction].
    destruct H as [<-|[]]; exact (XP q f m g Hq Hu Hm).
  Qed.

  Lemma kspawnprov_K (γ : State) rs :
    WF kdec Σ (progK rs) γ -> (forall c, incl (kidsB γ c) (rs c)) -> KSpawnProv Σ (tableK rs) γ.
  Proof.
    intros W Hk x f m fm Hx Hu Hm; right; cbn.
    apply Hk; exact (kidsB_in γ rs x f m fm W Hx Hu Hm).
  Qed.

  Definition RsOK (rs : CC -> list CC) : Prop := forall x y, In y (rs x) -> Sp (fst x) (fst y).

  Lemma spawnin_olift d (P : @Prog N Σ C) :
    SpawnIn Σ d (@olift N Σ C P) -> exists d0, d = (d0, []) /\ SpawnIn Σ d0 P.
  Proof.
    induction P as [| |y a κ IH|y st Q IH|c Q IH]; cbn; intros H; inversion H; subst.
    - destruct (IH o H1) as (d0 & -> & Hd); exists d0; split; [reflexivity | eapply spi_op; exact Hd].
    - destruct (IH H1) as (d0 & -> & Hd); exists d0; split; [reflexivity | apply spi_prov; exact Hd].
    - exists c; split; [reflexivity | apply spi_here].
    - destruct (IH H1) as (d0 & -> & Hd); exists d0; split; [reflexivity | apply spi_spawn; exact Hd].
  Qed.

  Lemma spawns_K rs x y : RsOK rs -> KSpawns Σ (tableK rs) x y -> Sp (fst x) (fst y).
  Proof.
    intros Ok [H|H].
    - cbn in H; destruct (spawnin_olift y _ H) as (d0 & -> & Hd); exact (Sp_body _ _ _ Hd).
    - exact (Ok x y H).
  Qed.

  Lemma rsX_ok : RsOK rsX.
  Proof. intros x y H; unfold rsX in H; apply in_map_iff in H as (c & <- & Hc); exact (Sp_reacts _ _ Hc). Qed.

  Definition rsP (γ : State) (x : CC) : list CC := rsX x ++ kidsB γ x.

  Lemma rsP_ok (γ : State) : OSpawnProv γ -> RsOK (rsP γ).
  Proof.
    intros XP x y H; apply in_app_or in H as [H|H]; [exact (rsX_ok x y H) | exact (kidsB_spawns γ x y XP H)].
  Qed.

  Lemma ktinv_K rs1 rs2 (γ : State) :
    KTInv N_eq_dec Σ (tableK rs1) γ -> KSpawnProv Σ (tableK rs2) γ -> KTInv N_eq_dec Σ (tableK rs2) γ.
  Proof.
    intros [[W P U _ S] SO] X; split; [|exact SO].
    split; [exact (wf_K rs1 rs2 γ W) | exact (prov_K rs1 rs2 γ P) | exact U | exact X | exact (si_K rs1 rs2 γ S)].
  Qed.

  Lemma kstep_rsP (γ0 γ γ' : State) ℓ : kstepK rsX γ ℓ = Some γ' -> kstepK (rsP γ0) γ ℓ = Some γ'.
  Proof.
    intros H; destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n];
      try (rewrite <- (kstep_K rsX); [exact H | intros ? ? Q; discriminate Q]).
    apply (react_K rsX); [intros c; exists (kidsB γ0 c); reflexivity | exact H].
  Qed.

  (** ** The rank obligation *)
  Definition OAbove (c d : C) : Prop :=
    (exists y, In y (oprivs Σ (oprog c) ++ oexports Σ (oprog c)) /\
               (In y (map dname (odeps Σ (oprog d))) \/ In y (oopt d))) \/
    Sp c d.

  Variable orank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c d, OAbove c d -> orank c < orank d.
  Hypothesis Hbnd : forall c, orank c <= Rb.

  Definition rk (x : CC) : nat := orank (fst x).

  Lemma nmem_In' y l : nmem N_eq_dec y l = true -> In y l.
  Proof.
    unfold nmem; intros H; apply existsb_exists in H as (y' & Hy & Ey).
    unfold neqb in Ey; destruct (N_eq_dec y y') as [->|]; [exact Hy | discriminate].
  Qed.

  Lemma In_nmem y l : In y l -> nmem N_eq_dec y l = true.
  Proof.
    intros H; unfold nmem; apply existsb_exists; exists y; split; [exact H|].
    unfold neqb; destruct (N_eq_dec y y) as [_|Q]; [reflexivity | contradiction Q; reflexivity].
  Qed.

  Lemma rank_K rs : RsOK rs -> forall x y, KAbove Σ (tableK rs) x y -> rk x < rk y.
  Proof.
    intros Ok x y [(z & Hp & Hd)|H]; unfold rk; apply Hrank.
    - left; exists z; split; [exact Hp|].
      cbn in Hd; rewrite map_app in Hd; apply in_app_or in Hd as [Hd|Hd]; [left; exact Hd | right].
      rewrite map_map in Hd; cbn in Hd; rewrite map_id in Hd.
      unfold KeysOptional.chosen in Hd; apply filter_In in Hd as [_ Hd]; exact (nmem_In' _ _ Hd).
    - right; exact (spawns_K rs x y Ok H).
  Qed.

  (** ** The invariant *)
  Definition OKInv (γ : State) : Prop := KTInv N_eq_dec Σ (tableK (rsP γ)) γ /\ OSpawnProv γ.

  Lemma okinv_init : OKInv (@init Key Σ XC).
  Proof. split; [exact (ktinv_init N_eq_dec Σ (tableK (rsP _))) | intros x f m fm H; discriminate]. Qed.

  Lemma okinv_after rs (γ' : State) : RsOK rs -> KTInv N_eq_dec Σ (tableK rs) γ' -> OKInv γ'.
  Proof.
    intros Ok T; split.
    - apply (ktinv_K rs (rsP γ') γ' T).
      apply kspawnprov_K; [exact (wf_K _ _ γ' (ki_wf _ _ _ _ (proj1 T))) |].
      intros c a Ha; apply in_or_app; right; exact Ha.
    - intros q f m fm Hq Hu Hm.
      exact (spawns_K rs _ _ Ok (ki_spawn _ _ _ _ (proj1 T) q f m fm Hq Hu Hm)).
  Qed.

  Lemma okinv_kstep (γ γ' : State) ℓ : OKInv γ -> Scoped.kstep N_eq_dec Σ X' γ ℓ = Some γ' -> OKInv γ'.
  Proof.
    intros [T XP] H; rewrite kstep_X in H.
    apply (okinv_after (rsP γ) γ' (rsP_ok γ XP)).
    exact (ktinv_step N_eq_dec Σ cdec (tableK (rsP γ)) γ γ' ℓ T (kstep_rsP γ γ γ' ℓ H)).
  Qed.
  (** ** The cases of a step *)
  Theorem kostep_cases' (γ γ' : State) ℓ :
    kostep γ ℓ = Some γ' ->
    Scoped.kstep N_eq_dec Σ X' γ (olab ℓ) = Some γ' \/
    (exists n f, ℓ = LBegin n /\ fibers γ n = Some f /\ life f = Inactive Σ None /\
                 Scoped.kstep N_eq_dec Σ X' (orecomp γ n f) (LBegin n) = Some γ') \/
    (exists n f acc w, fibers γ n = Some f /\ ofresh γ f = false /\
       ((exists P, life f = Loading Σ P acc w /\ ℓ = LDivert n) \/ (life f = Active Σ acc w /\ ℓ = LLeave n)) /\
       γ' = set_life Σ γ n f (Unloading Σ acc w None)).
  Proof.
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [KeysOptional.kostep olab]; intros H;
      try (left; exact H).
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [[z|]| | |] eqn:Hl; try discriminate.
      right; left; exists n, f; auto.
    - destruct (fibers γ n) as [f|]; [|discriminate].
      destruct (ofresh γ f); [left; exact H | discriminate].
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (ofresh γ f) eqn:Fo; [left; exact H|].
      destruct (life f) as [|P acc w| |] eqn:Hl; try discriminate.
      injection H as <-; right; right; exists n, f, acc, w; split; [exact Hn|]; split; [exact Fo|].
      split; [left; exists P; auto | reflexivity].
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (ofresh γ f) eqn:Fo; [left; exact H|].
      destruct (life f) as [| |acc w|] eqn:Hl; try discriminate.
      injection H as <-; right; right; exists n, f, acc, w; split; [exact Hn|]; split; [exact Fo|].
      split; [right; auto | reflexivity].
  Qed.

  (** ** Re-choosing presence keeps the invariant *)
  Definition og (c : C) : list N :=
    omap (fun d => match d with Global y => Some y | Local _ => None end) (odeps Σ (oprog c)).

  (** Optional names are not required ones too (the assumption of
      [KeysOptional.orecomp]). *)
  Definition OptNotReq : Prop := forall c y, In y (og c) -> ~ In y (oopt c).

  Lemma omap_app2 {A B} (g : A -> option B) l1 l2 : omap g (l1 ++ l2) = omap g l1 ++ omap g l2.
  Proof. induction l1 as [|a l1 IH]; cbn; [reflexivity|]; destruct (g a); rewrite IH; reflexivity. Qed.

  Lemma globals_K rs c S : Scoped.globals Σ (tableK rs) (c, S) = og c ++ chosen c S.
  Proof.
    unfold Scoped.globals.
    change (Scoped.xdeps Σ (tableK rs (c, S))) with (odeps Σ (oprog c) ++ map Global (chosen c S)).
    rewrite omap_app2; f_equal.
    induction (chosen c S) as [|y l IH]; cbn; [reflexivity | rewrite IH; reflexivity].
  Qed.

  Definition osel (γ : State) (f : Fiber) : Env :=
    match fparent f with
    | Some _ => filter (fun p => negb (nmem N_eq_dec (fst p) (oopt (fst (base (fcomp f)))))) (sel (fcomp f))
                ++ map (fun y => (y, assoc_or N_eq_dec y (parent_sel Σ γ f))) (chosen (fst (base (fcomp f))) (expected γ f))
    | None => sel (fcomp f)
    end.

  Definition ox (γ : State) (f : Fiber) : XC :=
    mkXC (fst (base (fcomp f)), expected γ f) (scope (fcomp f)) (env (fcomp f)) (osel γ f) (tick (fcomp f)).

  Lemma orecomp_eq (γ : State) n f :
    orecomp γ n f = set_fiber Σ γ n (mkFiber Σ (ox γ f) (fparent f) (disposed f) (life f)).
  Proof. reflexivity. Qed.

  Lemma filter_map_all {A B} (p : B -> bool) (F : A -> B) l :
    (forall a, In a l -> p (F a) = true) -> filter p (map F l) = map F l.
  Proof.
    induction l as [|a l IH]; intros H; cbn; [reflexivity|].
    rewrite (H a (or_introl eq_refl)), IH; [reflexivity|]; intros; apply H; right; auto.
  Qed.

  Lemma filter_map_none {A B} (p : B -> bool) (F : A -> B) l :
    (forall a, In a l -> p (F a) = false) -> filter p (map F l) = [].
  Proof.
    induction l as [|a l IH]; intros H; cbn; [reflexivity|].
    rewrite (H a (or_introl eq_refl)), IH; [reflexivity|]; intros; apply H; right; auto.
  Qed.

  Lemma si_orecomp (Onr : OptNotReq) rs (γ : State) n f :
    WF kdec Σ (progK rs) γ -> SI N_eq_dec Σ (tableK rs) γ -> fibers γ n = Some f -> life f = Inactive Σ None ->
    SI N_eq_dec Σ (tableK rs) (orecomp γ n f).
  Proof.
    intros W S Hn Hl; rewrite orecomp_eq.
    set (f' := mkFiber Σ (ox γ f) (fparent f) (Calculus.disposed Σ f) (life f)).
    assert (NL : forall P acc w, life f <> Loading Σ P acc w) by (rewrite Hl; discriminate).
    assert (Hback : forall m fm, fibers (set_fiber Σ γ n f') m = Some fm ->
              exists fm0, fibers γ m = Some fm0 /\ scope (fcomp fm) = scope (fcomp fm0) /\
                fparent fm = fparent fm0 /\ life fm = life fm0 /\ (m <> n -> fm = fm0)).
    { intros m fm H; apply (fibers_set_fiber_inv Σ) in H as [[-> ->]|[Hm H]].
      - exists f; repeat split; auto. intros E; exfalso; apply E; reflexivity.
      - exists fm; repeat split; auto. }
    assert (Hfwd : forall m fm0, fibers γ m = Some fm0 ->
              exists fm, fibers (set_fiber Σ γ n f') m = Some fm /\ scope (fcomp fm) = scope (fcomp fm0)).
    { intros m fm0 H0; cbn; unfold fupd; destruct (Nat.eqb_spec m n) as [->|].
      - exists f'; split; [reflexivity|]; rewrite Hn in H0; injection H0 as <-; reflexivity.
      - exists fm0; auto. }
    split; cbn [Calculus.next set_fiber with_fibers].
    - intros m m' fm fm' Hm Hm' E.
      destruct (Hback m fm Hm) as (fm0 & H0 & E0 & _).
      destruct (Hback m' fm' Hm') as (fm0' & H0' & E0' & _).
      apply (si_uniq _ _ _ γ S m m' fm0 fm0' H0 H0'); congruence.
    - intros m fm Hm; destruct (Hback m fm Hm) as (fm0 & H0 & E0 & _); rewrite E0.
      exact (si_bound _ _ _ γ S m fm0 H0).
    - intros m fm j s Hm Hs; destruct (Hback m fm Hm) as (fm0 & H0 & E0 & Ep & _).
      rewrite E0 in Hs; destruct (si_parent _ _ _ γ S m fm0 j s H0 Hs) as (q & fq & Pq & Hq & Eq).
      destruct (Hfwd q fq Hq) as (fq' & Hq' & Eq').
      exists q, fq'; split; [congruence|]; split; [exact Hq'|]; congruence.
    - intros m fm Hm; destruct (Hback m fm Hm) as (fm0 & H0 & E0 & _ & El & Eq).
      destruct (Nat.eq_dec m n) as [->|Hmn].
      + rewrite Hn in H0; injection H0 as <-; apply not_loading_ok; rewrite El; exact NL.
      + rewrite (Eq Hmn); intros P acc w L.
        destruct (si_load _ _ _ γ S m fm0 H0 P acc w L) as (j & Q & EP & K).
        exists j, Q; split; [exact EP|].
        intros m' fm' j' Hm' Hs; destruct (Hback m' fm' Hm') as (fm1 & H1 & E1 & _).
        rewrite E1 in Hs; exact (K m' fm1 j' H1 Hs).
    - intros m fm Hm; destruct (Hback m fm Hm) as (fm0 & H0 & E0 & _); rewrite E0.
      exact (si_ne _ _ _ γ S m fm0 H0).
    - intros m fm q fq Hm Hp Hq.
      apply (fibers_set_fiber_inv Σ) in Hm as [[-> ->]|[Hmn Hm]];
        apply (fibers_set_fiber_inv Σ) in Hq as [[-> ->]|[Hqn Hq]]; unfold f' in *; cbn [Calculus.comp Calculus.parent] in *.
      + destruct (wf_parent _ _ _ _ W n f n Hn Hp) as (fq0 & Hq0 & Iq & _).
        rewrite Hn in Hq0; injection Hq0 as <-; rewrite Hl in Iq; discriminate.
      + pose proof (si_child _ _ _ γ S n f q fq Hn Hp Hq) as Old.
        unfold ox, osel; rewrite Hp; cbn [sel base].
        assert (Ep : parent_sel Σ γ f = sel (fcomp fq)) by (unfold parent_sel; rewrite Hp, Hq; reflexivity).
        rewrite Ep.
        destruct (base (fcomp f)) as [c S0] eqn:Eb; cbn [fst] in *.
        rewrite Old; unfold Scoped.inherit; rewrite !globals_K, !map_app, filter_app.
        rewrite (filter_map_none _ _ (chosen c S0)), app_nil_r.
        * rewrite filter_map_all; [reflexivity|].
          intros y Hy; cbn [fst]; apply negb_true_iff.
          destruct (nmem N_eq_dec y (oopt c)) eqn:Em; [|reflexivity].
          exfalso; exact (Onr c y Hy (nmem_In' _ _ Em)).
        * intros y Hy; cbn [fst]; apply negb_false_iff.
          unfold KeysOptional.chosen in Hy; apply filter_In in Hy as [_ Hy]; exact Hy.
      + destruct (wf_parent _ _ _ _ W m fm n Hm Hp) as (fq0 & Hq0 & Iq & _).
        rewrite Hn in Hq0; injection Hq0 as <-; rewrite Hl in Iq; discriminate.
      + exact (si_child _ _ _ γ S m fm q fq Hm Hp Hq).
  Qed.

  Lemma prov_refiber_inactive rs (γ : State) n f x' :
    Prov Σ (progK rs) γ -> fibers γ n = Some f -> life f = Inactive Σ None ->
    Prov Σ (progK rs) (set_fiber Σ γ n (mkFiber Σ x' (fparent f) (disposed f) (life f))).
  Proof.
    intros [PF PT] Hn Hl.
    set (f' := mkFiber Σ x' (fparent f) (disposed f) (life f)).
    assert (Hb : forall m fm, fibers (set_fiber Σ γ n f') m = Some fm ->
                 exists fm0, fibers γ m = Some fm0 /\ life fm = life fm0).
    { intros m fm H; rewrite fibers_refiber in H.
      destruct (Nat.eqb_spec m n) as [->|]; [injection H as <-; exists f; auto|].
      exists fm; auto. }
    split.
    - intros m fm H; rewrite fibers_refiber in H; cbn [Calculus.next set_fiber with_fibers].
      destruct (Nat.eqb_spec m n) as [->|]; [injection H as <-; exact (ProvF_inactive Σ _ _ f' None Hl) | exact (PF m fm H)].
    - intros m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t Hne H1 H2 I1 I2.
      destruct (Hb m1 f1 H1) as (f1' & H1' & E1), (Hb m2 f2 H2) as (f2' & H2' & E2).
      rewrite E1 in I1; rewrite E2 in I2; exact (PT m1 m2 f1' f2' k1 p1 g1 k2 p2 g2 t Hne H1' H2' I1 I2).
  Qed.

  Lemma okinv_orecomp (Onr : OptNotReq) (γ : State) n f :
    OKInv γ -> fibers γ n = Some f -> life f = Inactive Σ None -> OKInv (orecomp γ n f).
  Proof.
    intros [[[W P U _ S] SO] XP] Hn Hl.
    set (γ1 := orecomp γ n f).
    assert (W1 : WF kdec Σ (progK (rsP γ1)) γ1).
    { apply (wf_K rsX); exact (wf_orecomp N_eq_dec Σ oprog γ n f (wf_K _ rsX γ W) Hn Hl). }
    assert (Hb : forall m fm, fibers γ1 m = Some fm ->
                 exists fm0, fibers γ m = Some fm0 /\ life fm = life fm0 /\
                             fst (base (fcomp fm)) = fst (base (fcomp fm0))).
    { intros m fm H; unfold γ1 in H; rewrite orecomp_eq, fibers_refiber in H.
      destruct (Nat.eqb_spec m n) as [->|]; [injection H as <-; exists f; auto | exists fm; auto]. }
    split; [split; [split|]|].
    - exact W1.
    - apply (prov_K (rsP γ)); unfold γ1; rewrite orecomp_eq; exact (prov_refiber_inactive _ γ n f _ P Hn Hl).
    - exact U.
    - apply kspawnprov_K; [exact W1|]; intros c a Ha; apply in_or_app; right; exact Ha.
    - apply (si_K (rsP γ)); exact (si_orecomp Onr _ γ n f W S Hn Hl).
    - unfold γ1; rewrite orecomp_eq; apply so_refiber; auto.
    - intros x fx m fm Hx Hu Hm.
      destruct (Hb x fx Hx) as (fx0 & Hx0 & Elx & Ex), (Hb m fm Hm) as (fm0 & Hm0 & _ & Em).
      rewrite Ex, Em; rewrite Elx in Hu; exact (XP x fx0 m fm0 Hx0 Hu Hm0).
  Qed.

  (** ** The forced reload keeps the invariant *)
  Lemma forced_step rs (γ : State) n f acc w :
    fibers γ n = Some f -> ((exists P, life f = Loading Σ P acc w) \/ life f = Active Σ acc w) ->
    exists l', (forall m i, l' <> OReact m i) /\
               Calculus.step kdec Σ (progK rs) γ l' = Some (set_life Σ γ n f (Unloading Σ acc w None)).
  Proof.
    intros Hn Hl.
    assert (G : forall l' : @Calculus.Label XC, (forall P acc' w', life f = Loading Σ P acc' w' -> l' = LDivert n) ->
                  (forall acc' w', life f = Active Σ acc' w' -> l' = LLeave n) ->
                  (forall m i, l' <> OReact m i) -> exists l'0, (forall m i, l'0 <> OReact m i) /\
                    Calculus.step kdec Σ (progK rs) γ l'0 = Some (set_life Σ γ n f (Unloading Σ acc w None))).
    { intros l' HL HA Nr.
      destruct (forced_core N_eq_dec Σ oprog γ n f l' Hn HL HA acc w Hl) as [St|St].
      - exists l'; split; [exact Nr|]; rewrite (step_K rs rsX) by exact Nr; exact St.
      - exists (ORestart n); split; [intros ? ? Q; discriminate Q|].
        rewrite (step_K rs rsX) by (intros ? ? Q; discriminate Q); exact St. }
    destruct Hl as [[P Hl]|Hl].
    - apply (G (LDivert n)); [reflexivity | intros acc' w' E; congruence | intros ? ? Q; discriminate Q].
    - apply (G (LLeave n)); [intros P acc' w' E; congruence | reflexivity | intros ? ? Q; discriminate Q].
  Qed.

  Lemma okinv_forced (γ : State) n f acc w :
    OKInv γ -> fibers γ n = Some f -> ((exists P, life f = Loading Σ P acc w) \/ life f = Active Σ acc w) ->
    OKInv (set_life Σ γ n f (Unloading Σ acc w None)).
  Proof.
    intros [T XP] Hn Hl.
    set (rs := rsP γ).
    destruct (forced_step rs γ n f acc w Hn Hl) as (l' & _ & St).
    pose proof (ki_wf _ _ _ _ (proj1 T)) as W.
    pose proof (preservation kdec Σ (progK rs) γ _ l' W St) as W'.
    assert (NL : forall P acc' w', (Unloading Σ acc w None : Life) <> Loading Σ P acc' w') by discriminate.
    assert (S' : SI N_eq_dec Σ (tableK rs) (set_life Σ γ n f (Unloading Σ acc w None))).
    { apply (si_shape N_eq_dec Σ (tableK rs) γ _ n None W (ki_si _ _ _ _ (proj1 T)) W'
               (shape_life Σ γ γ n f _ eq_refl (le_n _) Hn)).
      - intros nf E; discriminate E.
      - exact (loadok_set_life N_eq_dec Σ (tableK rs) γ _ n f _ NL). }
    apply (okinv_after rs _ (rsP_ok γ XP)).
    exact (ktinv_core_full N_eq_dec Σ cdec (tableK rs) γ _ l' T St S').
  Qed.

  Theorem okinv_step (Onr : OptNotReq) (γ γ' : State) ℓ : OKInv γ -> kostep γ ℓ = Some γ' -> OKInv γ'.
  Proof.
    intros I H.
    destruct (kostep_cases' γ γ' ℓ H) as [S|[(n & f & _ & Hn & Hl & S)|(n & f & acc & w & Hn & _ & Hl & ->)]].
    - exact (okinv_kstep γ γ' _ I S).
    - exact (okinv_kstep _ γ' _ (okinv_orecomp Onr γ n f I Hn Hl) S).
    - apply (okinv_forced γ n f acc w I Hn).
      destruct Hl as [(P & Hl & _)|(Hl & _)]; [left; exists P; exact Hl | right; exact Hl].
  Qed.

  Theorem okinv_reachable (Onr : OptNotReq) (γ : State) : KOReachable N_eq_dec Σ oprog γ -> OKInv γ.
  Proof.
    intros [ls H].
    assert (G : forall γ0, OKInv γ0 -> korun N_eq_dec Σ oprog γ0 ls = Some γ -> OKInv γ).
    { clear H; induction ls as [|ℓ ls IH]; cbn; intros γ0 I0 H0.
      - injection H0 as <-; exact I0.
      - destruct (kostep γ0 ℓ) as [γ1|] eqn:Hs; [|discriminate].
        exact (IH γ1 (okinv_step Onr γ0 γ1 ℓ I0 Hs) H0). }
    exact (G _ okinv_init H).
  Qed.
  (** ** The measure *)
  Section Measure.
  Variable rs : CC -> list CC.
  Hypothesis Ok : RsOK rs.

  Local Notation T := (tableK rs).
  Local Notation prog' := (progK rs).
  Local Notation step := (Calculus.step kdec Σ prog').
  Local Notation fresh := (Scoped.fresh N_eq_dec Σ T).
  Local Notation select := (Scoped.select N_eq_dec Σ T).
  Local Notation all_selected := (Scoped.all_selected N_eq_dec Σ T).
  Local Notation choose := (Scoped.choose N_eq_dec Σ T).
  Local Notation globals := (Scoped.globals Σ T).
  Local Notation rcomp := (ScopedTerm.rcomp N_eq_dec Σ T).
  Local Notation target := (Calculus.target Σ prog').
  Local Notation target_is := (Calculus.target_is kdec Σ prog').
  Local Notation WF := (WF kdec Σ prog').
  Local Notation KTI := (KTInv N_eq_dec Σ T).
  Local Notation KEffects := (ScopedTerm.KEffects N_eq_dec Σ T rk).
  Local Notation HrK := (rank_K rs Ok).
  Local Notation frank f := (rk (base (fcomp f))).
  Local Notation select_stable := (ScopedTerm.select_stable N_eq_dec Σ T rk HrK).
  Local Notation resolve_stable_k := (ScopedTerm.resolve_stable_k N_eq_dec Σ T rk HrK).
  Local Notation stable_fiber := (ScopedTerm.stable_fiber N_eq_dec Σ T rk HrK).
  Local Notation deps_keyof := (ScopedTerm.deps_keyof N_eq_dec Σ T).
  Local Notation fresh_ext := (ScopedTerm.fresh_ext N_eq_dec Σ T).
  Local Notation all_selected_ext := (ScopedTerm.all_selected_ext N_eq_dec Σ T).
  Local Notation choose_ext := (ScopedTerm.choose_ext N_eq_dec Σ T).
  Local Notation globals_dname := (ScopedTerm.globals_dname Σ T).
  Local Notation ki_wf := (ScopedTerm.ki_wf N_eq_dec Σ T).

  Lemma select_TX (γ : State) y : select γ y = Scoped.select N_eq_dec Σ X' γ y.
  Proof. reflexivity. Qed.

  (** Freshness of both choices. *)
  Definition ofr (γ : State) (f : Fiber) : bool := fresh γ f && ofresh γ f.

  (** The base component the fiber would get at its next begin. *)
  Definition obase (γ : State) (f : Fiber) : CC := (fst (base (fcomp f)), expected γ f).

  Definition oxc (γ : State) (f : Fiber) : XC :=
    mkXC (obase γ f) (scope (fcomp f)) (env (fcomp f)) (sel (fcomp f)) (tick (fcomp f)).

  (** What choosing both would give as a target. *)
  Definition bt' (γ : State) (n : nat) : option View :=
    match fibers γ n with
    | Some f => if disposed f then None
                else if all_selected γ (obase γ f)
                     then resolve Σ γ (deps Σ (prog' (rcomp γ (oxc γ f)))) else None
    | None => None
    end.

  Lemma ofresh_expected (γ : State) f : ofresh γ f = true -> expected γ f = snd (base (fcomp f)).
  Proof.
    unfold KeysOptional.ofresh; destruct (list_eq_dec N_eq_dec (expected γ f) (snd (base (fcomp f)))) as [E|];
      [intros _; exact E | discriminate].
  Qed.

  Lemma oxc_fresh (γ : State) f : ofresh γ f = true -> oxc γ f = fcomp f.
  Proof.
    intros F; unfold oxc, obase; rewrite (ofresh_expected γ f F).
    destruct (fcomp f) as [[c S] s e l t]; reflexivity.
  Qed.

  Lemma bt'_ofr (γ : State) n f : fibers γ n = Some f -> ofr γ f = true -> bt' γ n = target γ n.
  Proof.
    intros Hn F; unfold ofr in F; apply andb_true_iff in F as [F Fo].
    rewrite <- (ScopedTerm.bt_fresh N_eq_dec Σ T γ n f Hn F).
    unfold bt', ScopedTerm.bt; rewrite Hn.
    replace (obase γ f) with (base (fcomp f)) by (unfold obase; rewrite (ofresh_expected γ f Fo); destruct (base (fcomp f)); reflexivity).
    rewrite (oxc_fresh γ f Fo); reflexivity.
  Qed.

  (** ** Stability below the stepping fiber *)
  Lemma parent_sel_stable (γ γ' : State) n fn fm fm' :
    KTI γ -> WF γ' -> KEffects γ γ' n fn -> fibers γ n = Some fn ->
    (exists m, fibers γ m = Some fm) -> (exists m, fibers γ' m = Some fm') -> fparent fm' = fparent fm ->
    parent_sel Σ γ' fm' = parent_sel Σ γ fm.
  Proof.
    intros I W' EF Hn [m Hm] [m' Hm'] Hp.
    pose proof EF as (E1 & _ & E3 & _ & _).
    unfold parent_sel; rewrite Hp.
    destruct (fparent fm) as [q|] eqn:Hq; [|reflexivity].
    assert (Hq1 : fparent fm = Some q) by congruence.
    assert (Hq2 : fparent fm' = Some q) by congruence.
    destruct (wf_parent _ _ _ _ (ki_wf _ (proj1 I)) m fm q Hm Hq1) as (fq & Hfq & _).
    destruct (wf_parent _ _ _ _ W' m' fm' q Hm' Hq2) as (fq' & Hfq' & _).
    rewrite Hfq, Hfq'.
    destruct (Nat.eq_dec q n) as [->|Hqn].
    - rewrite Hn in Hfq; injection Hfq as <-; destruct (E3 fq' Hfq') as [-> _]; reflexivity.
    - destruct (E1 q fq Hqn Hfq) as [H|[H _]]; rewrite H in Hfq'; injection Hfq' as <-; reflexivity.
  Qed.

  Lemma expected_stable (γ γ' : State) n fn m fm fm' :
    KTI γ -> WF γ' -> KEffects γ γ' n fn -> fibers γ n = Some fn ->
    fibers γ m = Some fm -> fibers γ' m = Some fm' ->
    fcomp fm' = fcomp fm -> fparent fm' = fparent fm -> frank fm <= frank fn ->
    expected γ' fm' = expected γ fm.
  Proof.
    intros I W' EF Hn Hm Hm' Hc Hp Hr.
    unfold KeysOptional.expected.
    rewrite (parent_sel_stable γ γ' n fn fm fm' I W' EF Hn (ex_intro _ m Hm) (ex_intro _ m Hm') Hp), Hc, Hp.
    destruct (fparent fm) as [q|] eqn:Hq; [reflexivity|]. unfold present; apply filter_ext_in; intros y Hy; unfold Scoped.selected.
      rewrite <- !select_TX.
      set (c0 := fst (base (fcomp fm))) in *.
      rewrite (select_stable γ γ' n fn (c0, oopt c0) y I W' EF Hn); [reflexivity| |].
      + cbn; rewrite map_app; apply in_or_app; right.
        rewrite map_map; cbn; rewrite map_id.
        unfold KeysOptional.chosen; apply filter_In; split; [exact Hy | exact (In_nmem _ _ Hy)].
      + exact Hr.
  Qed.

  Lemma ofresh_stable (γ γ' : State) n fn m fm fm' :
    KTI γ -> WF γ' -> KEffects γ γ' n fn -> fibers γ n = Some fn ->
    fibers γ m = Some fm -> fibers γ' m = Some fm' ->
    fcomp fm' = fcomp fm -> fparent fm' = fparent fm -> frank fm <= frank fn ->
    ofresh γ' fm' = ofresh γ fm.
  Proof.
    intros I W' EF Hn Hm Hm' Hc Hp Hr; unfold KeysOptional.ofresh.
    rewrite (expected_stable γ γ' n fn m fm fm' I W' EF Hn Hm Hm' Hc Hp Hr), Hc; reflexivity.
  Qed.

  Lemma stable_fiber' (γ γ' : State) n fn m fm fm' :
    KTI γ -> WF γ' -> KEffects γ γ' n fn -> fibers γ n = Some fn ->
    fibers γ m = Some fm -> fibers γ' m = Some fm' ->
    fcomp fm' = fcomp fm -> disposed fm' = disposed fm -> fparent fm' = fparent fm -> frank fm <= frank fn ->
    target γ' m = target γ m /\ bt' γ' m = bt' γ m /\ ofr γ' fm' = ofr γ fm.
  Proof.
    intros I W' EF Hn Hm Hm' Hc Hd Hp Hr.
    destruct (stable_fiber γ γ' n fn m fm fm' I W' EF Hn Hm Hm' Hc Hd Hr) as (Ht & _ & Hf).
    pose proof (expected_stable γ γ' n fn m fm fm' I W' EF Hn Hm Hm' Hc Hp Hr) as Ee.
    split; [exact Ht | split].
    - assert (Eb : obase γ' fm' = obase γ fm) by (unfold obase; rewrite Ee, Hc; reflexivity).
      assert (Es : forall y, In y (globals (obase γ fm)) -> select γ' y = select γ y).
      { intros y Hy; exact (select_stable γ γ' n fn (obase γ fm) y I W' EF Hn (globals_dname _ _ Hy) Hr). }
      unfold bt'; rewrite Hm, Hm', Hd.
      destruct (disposed fm); [reflexivity|].
      rewrite Eb, (all_selected_ext γ γ' _ Es).
      destruct (all_selected γ (obase γ fm)); [|reflexivity].
      assert (Ex : oxc γ' fm' = oxc γ fm) by (unfold oxc; rewrite Eb, Hc; reflexivity).
      rewrite Ex; unfold ScopedTerm.rcomp, oxc; cbn [base]; rewrite (choose_ext γ γ' _ Es).
      apply (resolve_stable_k γ γ' n fn (obase γ fm)); auto.
      intros k Hk; exact (deps_keyof _ k Hk).
    - unfold ofr; rewrite Hf, (ofresh_stable γ γ' n fn m fm fm' I W' EF Hn Hm Hm' Hc Hp Hr); reflexivity.
  Qed.
  Lemma select_refiber' (γ : State) n f (x' : XC) b y :
    fibers γ n = Some f -> fst (base x') = fst (base (fcomp f)) -> scope x' = scope (fcomp f) ->
    select (set_fiber Σ γ n (mkFiber Σ x' (fparent f) b (life f))) y = select γ y.
  Proof.
    intros Hn Eb Es; unfold Scoped.select, Scoped.candidates.
    change (names Σ (set_fiber Σ γ n (mkFiber Σ x' (fparent f) b (life f)))) with (names Σ γ).
    rewrite (omap_ext_in (Scoped.candidate N_eq_dec Σ T γ y)); [reflexivity|].
    intros m _; unfold Scoped.candidate; rewrite fibers_refiber.
    destruct (Nat.eqb_spec m n) as [->|].
    - rewrite Hn; cbv zeta; cbn [Calculus.comp].
      change (Scoped.xexports Σ (T (base x'))) with (oexports Σ (oprog (fst (base x')))).
      change (Scoped.xprio Σ (T (base x'))) with (oprio Σ (oprog (fst (base x')))).
      rewrite Eb, Es, (visible_refiber Σ γ n f x' b) by exact Hn; reflexivity.
    - destruct (fibers γ m) as [fm|]; [|reflexivity].
      rewrite (visible_refiber Σ γ n f x' b) by exact Hn; reflexivity.
  Qed.

  Lemma expected_refiber (γ : State) n f (x' : XC) (g g0 : Fiber) :
    WF γ -> fibers γ n = Some f -> is_installed Σ (life f) = false ->
    fst (base x') = fst (base (fcomp f)) -> scope x' = scope (fcomp f) ->
    (exists m, fibers γ m = Some g0) -> fparent g = fparent g0 -> fst (base (fcomp g)) = fst (base (fcomp g0)) ->
    expected (set_fiber Σ γ n (mkFiber Σ x' (fparent f) (disposed f) (life f))) g = expected γ g0.
  Proof.
    intros W Hn Ni Eb Es [m Hm] Hp Hc.
    unfold KeysOptional.expected; rewrite Hp, Hc.
    destruct (fparent g0) as [q|] eqn:Hq.
    - f_equal; f_equal; unfold parent_sel; rewrite Hp, Hq, fibers_refiber.
      destruct (Nat.eqb_spec q n) as [->|]; [|reflexivity].
      destruct (wf_parent _ _ _ _ W m g0 n Hm Hq) as (fq & Hfq & Iq & _).
      rewrite Hn in Hfq; injection Hfq as <-; congruence.
    - unfold present; apply filter_ext_in; intros y _; unfold Scoped.selected.
      rewrite <- !select_TX, (select_refiber' γ n f x' (disposed f) y Hn Eb Es); reflexivity.
  Qed.

  (** Re-choosing an Inactive fiber keeps every [bt'] and the freshness of
      the other fibers. *)
  Lemma refiber_stable (γ : State) n f (x' : XC) :
    WF γ -> fibers γ n = Some f -> life f = Inactive Σ None ->
    fst (base x') = fst (base (fcomp f)) -> scope x' = scope (fcomp f) ->
    env x' = env (fcomp f) -> tick x' = tick (fcomp f) ->
    (forall m, bt' (set_fiber Σ γ n (mkFiber Σ x' (fparent f) (disposed f) (life f))) m = bt' γ m) /\
    (forall m fm, m <> n -> fibers γ m = Some fm ->
       ofr (set_fiber Σ γ n (mkFiber Σ x' (fparent f) (disposed f) (life f))) fm = ofr γ fm).
  Proof.
    intros W Hn Hl Eb Es Ee Et.
    assert (Ni : is_installed Σ (life f) = false) by (rewrite Hl; reflexivity).
    set (γr := set_fiber Σ γ n (mkFiber Σ x' (fparent f) (disposed f) (life f))).
    assert (Hv : forall k, visible Σ γr k = visible Σ γ k)
      by (intros k; exact (visible_refiber Σ γ n f x' (disposed f) k Hn)).
    assert (Hs : forall y, select γr y = select γ y)
      by (intros y; exact (select_refiber' γ n f x' (disposed f) y Hn Eb Es)).
    assert (Hr : forall ks, resolve Σ γr ks = resolve Σ γ ks)
      by (intros ks; apply resolve_ext; exact Hv).
    assert (Hch : forall c, choose γr c = choose γ c)
      by (intros c; apply choose_ext; intros y _; apply Hs).
    assert (Has : forall c, all_selected γr c = all_selected γ c)
      by (intros c; apply all_selected_ext; intros y _; apply Hs).
    assert (Hex : forall m fm, fibers γ m = Some fm -> expected γr fm = expected γ fm)
      by (intros m fm Hm; exact (expected_refiber γ n f x' fm fm W Hn Ni Eb Es (ex_intro _ m Hm) eq_refl eq_refl)).
    split.
    - intros m; destruct (Nat.eq_dec m n) as [->|Hmn].
      + unfold bt', γr; rewrite fibers_refiber, Nat.eqb_refl, Hn; cbn [Calculus.disposed Calculus.comp].
        fold γr.
        assert (Eo : obase γr (mkFiber Σ x' (fparent f) (disposed f) (life f)) = obase γ f).
        { unfold obase, γr; cbn [Calculus.comp]; rewrite Eb.
          rewrite (expected_refiber γ n f x' (mkFiber Σ x' (fparent f) (disposed f) (life f)) f W Hn Ni Eb Es (ex_intro _ n Hn) eq_refl Eb); reflexivity. }
        destruct (disposed f); [reflexivity|].
        rewrite Eo, Has.
        destruct (all_selected γ (obase γ f)); [|reflexivity].
        unfold ScopedTerm.rcomp, oxc; cbn [base scope env tick Calculus.comp].
        rewrite Eo, Es, Ee, Et, Hch, Hr; reflexivity.
      + unfold bt', γr; rewrite fibers_refiber, (proj2 (Nat.eqb_neq m n) Hmn).
        destruct (fibers γ m) as [fm|] eqn:Hm; [|reflexivity].
        destruct (disposed fm); [reflexivity|]; fold γr.
        unfold oxc, obase; rewrite (Hex m fm Hm); fold (obase γ fm); rewrite Has.
        destruct (all_selected γ (obase γ fm)); [|reflexivity].
        unfold ScopedTerm.rcomp; cbn [base scope env tick]; rewrite Hch, Hr; reflexivity.
    - intros m fm Hmn Hm.
      unfold ofr, KeysOptional.ofresh; rewrite (Hex m fm Hm).
      rewrite (fresh_ext γ γr fm fm eq_refl (fun y _ => Hs y)); reflexivity.
  Qed.

  End Measure.
  (** ** Keys × Optional is a re-selection extension *)
  Local Notation pX := (progK rsX).
  Local Notation rkX := (fun x : XC => rk (base x)).
  Local Notation kidsX := (ScopedTerm.kids N_eq_dec Σ cdec).

  (** X-Begin prepares by re-choosing presence, then as the keys X-Begin
      does ([ScopedTerm.kprep]). *)
  Definition obprep (γ : State) (n : nat) (f : Fiber) : option State :=
    match fibers (orecomp γ n f) n with
    | Some f1 => ScopedTerm.kprep N_eq_dec Σ X' (orecomp γ n f) n f1
    | None => None
    end.

  Local Notation rlstepO := (rlstep kdec Σ pX (ofr rsX) obprep).

  Lemma tg_o (γ : State) : OKInv γ -> TInvW kdec Σ (tab Σ pX kidsX γ) γ.
  Proof.
    intros [[[W P U _ _] SO] _]; split.
    - exact (ScopedTerm.wf_G N_eq_dec Σ cdec X' γ γ (wf_K _ rsX γ W)).
    - exact (ScopedTerm.prov_G N_eq_dec Σ cdec X' γ γ (prov_K _ rsX γ P)).
    - exact (ScopedTerm.inv2_G N_eq_dec Σ cdec X' γ (wf_K _ rsX γ W) U).
    - exact SO.
  Qed.

  Lemma above_o (γ : State) : OKInv γ ->
    forall x y, Above Σ (tab Σ pX kidsX γ) x y -> rk (base x) < rk (base y).
  Proof.
    intros [[K SO] XP] x y HA.
    apply (ScopedTerm.above_G N_eq_dec Σ cdec (tableK (rsP γ)) rk (rank_K (rsP γ) (rsP_ok γ XP)) γ x y
             (ki_spawn _ _ _ _ K)).
    destruct HA as [Hp|[Hs|Hs]]; [left; exact Hp | right; left; exact Hs |].
    right; right.
    change (In y (Scoped.handlers N_eq_dec Σ (tableK rsX) x 0 (rsX (base x)) ++ kidsX γ x)) in Hs.
    change (In y (Scoped.handlers N_eq_dec Σ (tableK (rsP γ)) x 0 (rsX (base x) ++ kidsB γ (base x)) ++ kidsX γ x)).
    apply in_app_or in Hs as [Hs|Hs]; apply in_or_app; [left | right; exact Hs].
    rewrite handlers_app; apply in_or_app; left; rewrite (handlers_K _ rsX); exact Hs.
  Qed.

  Lemma stable_o (γ γ' : State) n fn m fm fm' :
    OKInv γ -> WF kdec Σ pX γ' -> REffects kdec Σ pX rkX γ γ' n fn -> fibers γ n = Some fn ->
    fibers γ m = Some fm -> fibers γ' m = Some fm' ->
    fcomp fm' = fcomp fm -> disposed fm' = disposed fm -> fparent fm' = fparent fm ->
    rk (base (fcomp fm)) <= rk (base (fcomp fn)) ->
    bt' rsX γ' m = bt' rsX γ m /\ ofr rsX γ' fm' = ofr rsX γ fm.
  Proof.
    intros [K XP] W' EF Hn Hm Hm' Hc Hd Hp Hr.
    exact (proj2 (stable_fiber' (rsP γ) (rsP_ok γ XP) γ γ' n fn m fm fm' K (wf_K rsX _ γ' W') EF
                    Hn Hm Hm' Hc Hd Hp Hr)).
  Qed.

  Lemma prep_o (Onr : OptNotReq) (γ γ2 : State) n f :
    OKInv γ -> fibers γ n = Some f -> life f = Inactive Σ None -> obprep γ n f = Some γ2 ->
    OKInv γ2 /\ Calculus.next Σ γ2 = Calculus.next Σ γ /\ Calculus.binds Σ γ2 = Calculus.binds Σ γ /\
    (forall m, m <> n -> fibers γ2 m = fibers γ m) /\
    (exists f2, fibers γ2 n = Some f2 /\ life f2 = life f /\ disposed f2 = disposed f /\
                rk (base (fcomp f2)) = rk (base (fcomp f)) /\ ofr rsX γ2 f2 = true /\ bt' rsX γ2 n = bt' rsX γ n) /\
    (forall m fm, m <> n -> fibers γ m = Some fm -> bt' rsX γ2 m = bt' rsX γ m /\ ofr rsX γ2 fm = ofr rsX γ fm).
  Proof.
    intros I Hn Hl E.
    pose proof (wf_K _ rsX γ (ki_wf _ _ _ _ (proj1 (proj1 I)))) as W.
    unfold obprep in E.
    set (γ1 := orecomp γ n f) in E.
    set (f1 := mkFiber Σ (ox γ f) (fparent f) (disposed f) (life f)).
    assert (Hn1 : fibers γ1 n = Some f1)
      by (unfold γ1; rewrite orecomp_eq, fibers_refiber, Nat.eqb_refl; reflexivity).
    assert (Hm1 : forall m, m <> n -> fibers γ1 m = fibers γ m)
      by (intros m Hmn; unfold γ1; rewrite orecomp_eq, fibers_refiber, (proj2 (Nat.eqb_neq m n) Hmn); reflexivity).
    assert (Hl1 : life f1 = Inactive Σ None) by exact Hl.
    pose proof (okinv_orecomp Onr γ n f I Hn Hl) as I1; fold γ1 in I1.
    pose proof (wf_K _ rsX γ1 (ki_wf _ _ _ _ (proj1 (proj1 I1)))) as W1.
    assert (Ni : is_installed Σ (life f) = false) by (rewrite Hl; reflexivity).
    assert (Ni1 : is_installed Σ (life f1) = false) by (rewrite Hl1; reflexivity).
    assert (B1 : forall m, bt' rsX γ1 m = bt' rsX γ m)
      by (intros m; exact (proj1 (refiber_stable rsX γ n f (ox γ f) W Hn Hl eq_refl eq_refl eq_refl eq_refl) m)).
    assert (O1 : forall m fm, m <> n -> fibers γ m = Some fm -> ofr rsX γ1 fm = ofr rsX γ fm)
      by (intros m fm; exact (proj2 (refiber_stable rsX γ n f (ox γ f) W Hn Hl eq_refl eq_refl eq_refl eq_refl) m fm)).
    assert (Ee1 : expected γ1 f1 = expected γ f).
    { unfold γ1; rewrite orecomp_eq.
      exact (expected_refiber rsX γ n f (ox γ f) f1 f W Hn Ni eq_refl eq_refl (ex_intro _ n Hn) eq_refl eq_refl). }
    assert (Fo1 : ofresh γ1 f1 = true).
    { unfold KeysOptional.ofresh; rewrite Ee1; cbn [Calculus.comp ox base snd].
      destruct (list_eq_dec N_eq_dec _ _) as [_|Q]; [reflexivity | contradiction Q; reflexivity]. }
    rewrite Hn1 in E; unfold ScopedTerm.kprep in E.
    change (fparent f1) with (fparent f) in E.
    destruct (fparent f) as [q|] eqn:Hp.
    - destruct (Scoped.fresh N_eq_dec Σ X' γ1 f1) eqn:F; [|discriminate]; injection E as <-.
      split; [exact I1|]; split; [unfold γ1; reflexivity|]; split; [unfold γ1; reflexivity|].
      split; [exact Hm1|]; split.
      + exists f1; split; [exact Hn1|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|].
        split; [unfold ofr; apply andb_true_iff; split; [exact F | exact Fo1] | exact (B1 n)].
      + intros m fm Hmn Hm; split; [exact (B1 m) | exact (O1 m fm Hmn Hm)].
    - destruct (Scoped.all_selected N_eq_dec Σ X' γ1 (base (fcomp f1))) eqn:A; [|discriminate]; injection E as <-.
      set (γ2 := Scoped.recomp N_eq_dec Σ X' γ1 n f1).
      set (x2 := ScopedTerm.rcomp N_eq_dec Σ X' γ1 (fcomp f1)).
      set (f2 := mkFiber Σ x2 (fparent f1) (disposed f1) (life f1)).
      assert (Hn2 : fibers γ2 n = Some f2)
        by (unfold γ2, Scoped.recomp; rewrite fibers_refiber, Nat.eqb_refl; reflexivity).
      assert (Hp1 : fparent f1 = None) by (unfold f1; cbn; first [exact Hp | reflexivity]).
      assert (I2 : OKInv γ2).
      { apply (okinv_after (rsP γ1) γ2 (rsP_ok γ1 (proj2 I1))).
        exact (ktinv_recomp N_eq_dec Σ (tableK (rsP γ1)) γ1 n f1 (proj1 I1) Hn1 Hl1 Hp1). }
      assert (B2 : forall m, bt' rsX γ2 m = bt' rsX γ1 m)
        by (intros m; exact (proj1 (refiber_stable rsX γ1 n f1 x2 W1 Hn1 Hl1 eq_refl eq_refl eq_refl eq_refl) m)).
      assert (O2 : forall m fm, m <> n -> fibers γ1 m = Some fm -> ofr rsX γ2 fm = ofr rsX γ1 fm)
        by (intros m fm; exact (proj2 (refiber_stable rsX γ1 n f1 x2 W1 Hn1 Hl1 eq_refl eq_refl eq_refl eq_refl) m fm)).
      assert (Es : forall y, Scoped.select N_eq_dec Σ X' γ2 y = Scoped.select N_eq_dec Σ X' γ1 y)
        by (intros y; exact (ScopedTerm.select_refiber N_eq_dec Σ X' γ1 n f1 x2 (disposed f1) y Hn1 eq_refl eq_refl)).
      assert (F2 : Scoped.fresh N_eq_dec Σ X' γ2 f2 = true).
      { unfold Scoped.fresh, f2, x2; cbn [Calculus.comp]; unfold ScopedTerm.rcomp; cbn [base sel].
        rewrite (ScopedTerm.all_selected_ext N_eq_dec Σ X' γ1 γ2 _ (fun y _ => Es y)), A.
        rewrite (ScopedTerm.choose_ext N_eq_dec Σ X' γ1 γ2 _ (fun y _ => Es y)); cbn [andb].
        destruct (list_eq_dec (Scoped.ns_eq_dec N_eq_dec) _ _) as [_|Q]; [reflexivity | contradiction Q; reflexivity]. }
      assert (Ee2 : expected γ2 f2 = expected γ1 f1)
        by exact (expected_refiber rsX γ1 n f1 x2 f2 f1 W1 Hn1 Ni1 eq_refl eq_refl (ex_intro _ n Hn1) eq_refl eq_refl).
      assert (Fo2 : ofresh γ2 f2 = true).
      { unfold KeysOptional.ofresh; rewrite Ee2, Ee1.
        cbn [Calculus.comp f2 x2 ScopedTerm.rcomp base f1 ox snd].
        destruct (list_eq_dec N_eq_dec _ _) as [_|Q]; [reflexivity | contradiction Q; reflexivity]. }
      split; [exact I2|]; split; [unfold γ2, γ1; reflexivity|]; split; [unfold γ2, γ1; reflexivity|].
      split.
      { intros m Hmn; unfold γ2, Scoped.recomp; rewrite fibers_refiber, (proj2 (Nat.eqb_neq m n) Hmn).
        exact (Hm1 m Hmn). }
      split.
      + exists f2; split; [exact Hn2|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|].
        split; [unfold ofr; apply andb_true_iff; split; [exact F2 | exact Fo2] | rewrite B2; exact (B1 n)].
      + intros m fm Hmn Hm; pose proof Hm as Hm0; rewrite <- (Hm1 m Hmn) in Hm0.
        split; [rewrite B2; exact (B1 m) | rewrite (O2 m fm Hmn Hm0); exact (O1 m fm Hmn Hm)].
  Qed.

  (** Lifecycle steps of [kostep] are re-selection steps. *)
  Lemma kostep_rl (γ : State) n ℓ :
    In ℓ (@lifecycle_labels C n) -> kostep γ ℓ = rlstepO γ (klab Σ X' γ (olab ℓ)).
  Proof.
    cbn; intros Hin; destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];
      cbn [KeysOptional.kostep olab klab Reselect.rlstep]; try reflexivity.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|reflexivity].
      destruct (life f) as [[z|]| | |] eqn:Hl; try reflexivity.
      rewrite (ScopedTerm.kstep_rl N_eq_dec Σ X' _ n (LBegin n)) by (cbn; tauto).
      unfold obprep; cbn [Reselect.rlstep klab].
      rewrite orecomp_eq, fibers_refiber, Nat.eqb_refl; cbn [Calculus.life]; rewrite Hl; reflexivity.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|reflexivity].
      cbn [Scoped.kstep]; rewrite Hn; unfold ofr.
      change (Scoped.fresh N_eq_dec Σ (tableK rsX) γ f) with (Scoped.fresh N_eq_dec Σ X' γ f).
      destruct (ofresh γ f), (Scoped.fresh N_eq_dec Σ X' γ f); reflexivity.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|reflexivity].
      cbn [Scoped.kstep]; rewrite Hn; unfold ofr.
      change (Scoped.fresh N_eq_dec Σ (tableK rsX) γ f) with (Scoped.fresh N_eq_dec Σ X' γ f).
      destruct (ofresh γ f), (Scoped.fresh N_eq_dec Σ X' γ f); reflexivity.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|reflexivity].
      cbn [Scoped.kstep]; rewrite Hn; unfold ofr.
      change (Scoped.fresh N_eq_dec Σ (tableK rsX) γ f) with (Scoped.fresh N_eq_dec Σ X' γ f).
      destruct (ofresh γ f), (Scoped.fresh N_eq_dec Σ X' γ f); reflexivity.
  Qed.

  Lemma olab_lc (γ : State) n (ℓ : @Calculus.Label C) :
    In ℓ (@lifecycle_labels C n) -> In (klab Σ X' γ (olab ℓ)) (@lifecycle_labels XC n).
  Proof.
    cbn; intros Hin; destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]; cbn; tauto.
  Qed.

  Lemma lc_olab (γ : State) n (ℓ : @Calculus.Label XC) :
    In ℓ (@lifecycle_labels XC n) ->
    exists ℓ0, In ℓ0 (@lifecycle_labels C n) /\ ℓ = klab Σ X' γ (olab ℓ0).
  Proof.
    cbn; intros Hin; destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];
      [exists (LBegin n)|exists (LStep n)|exists (LDivert n)|exists (LLeave n)
      |exists (LUndo n)|exists (LRetireChild n)|exists (LUnloaded n)|exists (LRemove n)];
      cbn; tauto.
  Qed.

  Lemma okinv_rl (Onr : OptNotReq) (γ γ' : State) n ℓ :
    OKInv γ -> In ℓ (@lifecycle_labels XC n) -> rlstepO γ ℓ = Some γ' -> OKInv γ'.
  Proof.
    intros I Hin H; destruct (lc_olab γ n ℓ Hin) as (ℓ0 & Hin0 & ->).
    rewrite <- (kostep_rl γ n ℓ0 Hin0) in H; exact (okinv_step Onr γ γ' ℓ0 I H).
  Qed.

  (** ** Termination *)
  Definition KOLStepRel (γ' γ : State) : Prop :=
    OKInv γ /\ exists n ℓ, In ℓ (@lifecycle_labels C n) /\ kostep γ ℓ = Some γ'.

  (** Lifecycle steps of the composition alone always terminate. *)
  Theorem kotermination (Onr : OptNotReq) (γ : State) : OKInv γ -> Acc KOLStepRel γ.
  Proof.
    intros I.
    refine (rtermination_by kdec Σ pX kidsX (ofr rsX) obprep (bt' rsX) OKInv rkX Rb
              (fun x => Hbnd (fst (base x))) tg_o above_o stable_o
              (fun γ n f _ Hn F => bt'_ofr rsX γ n f Hn F) (prep_o Onr) (okinv_rl Onr) KOLStepRel γ _ I).
    intros γ' γ0 [I0 (n & ℓ & Hin & H)]; split; [exact I0|].
    exists n, (klab Σ X' γ0 (olab ℓ)); split; [exact (olab_lc γ0 n ℓ Hin)|].
    rewrite <- (kostep_rl γ0 n ℓ Hin); exact H.
  Qed.

  Corollary kotermination_reachable (Onr : OptNotReq) (γ : State) :
    KOReachable N_eq_dec Σ oprog γ -> Acc KOLStepRel γ.
  Proof. intros R; exact (kotermination Onr γ (okinv_reachable Onr γ R)). Qed.

  Corollary kono_infinite_run (Onr : OptNotReq) (γ : State) :
    OKInv γ ->
    ~ exists g : nat -> State, g 0 = γ /\
        forall i, exists n ℓ, In ℓ (@lifecycle_labels C n) /\ kostep (g i) ℓ = Some (g (S i)).
  Proof.
    intros I (g & G0 & Gs).
    assert (Inv : forall i, OKInv (g i)).
    { induction i as [|i IH]; [rewrite G0; exact I|].
      destruct (Gs i) as (n & ℓ & _ & H); exact (okinv_step Onr _ _ _ IH H). }
    assert (A : forall x, Acc KOLStepRel x -> forall i, g i = x -> False).
    { intros x Hx; induction Hx as [x _ IHx]; intros i Ei.
      refine (IHx (g (S i)) _ (S i) eq_refl).
      rewrite <- Ei; split; [exact (Inv i) | exact (Gs i)]. }
    exact (A γ (kotermination Onr γ I) 0 G0).
  Qed.
  (** ** No deadlock *)
  Local Notation freshX := (Scoped.fresh N_eq_dec Σ X').
  Local Notation chooseX := (Scoped.choose N_eq_dec Σ X').
  Local Notation globalsX := (Scoped.globals Σ X').
  Local Notation targetX := (Calculus.target Σ (Scoped.prog' N_eq_dec Σ X')).
  Local Notation stepX := (Calculus.step kdec Σ (Scoped.prog' N_eq_dec Σ X')).

  (** A parent declares, as required ones, the required exported names of
      what it spawns. *)
  Definition OSub : Prop := forall c d, Sp c d -> forall y, In y (og d) -> In y (og c).

  Definition koquiet (γ : State) : Prop :=
    forall n ℓ, In ℓ (@lifecycle_labels C n) -> kostep γ ℓ = None.

  (** Settled: no fiber Loading or Unloading, an Active fiber on target
      with both choices current, an Inactive one not disposed and, without
      an error, with no target after choosing both. *)
  Definition kosettled_fiber (γ : State) n (f : Fiber) : Prop :=
    match life f with
    | Inactive _ (Some _) => disposed f = false
    | Inactive _ None => disposed f = false /\ bt' rsX γ n = None
    | Active _ _ w => targetX γ n = Some w /\ ofr rsX γ f = true
    | _ => False
    end.

  Definition kosettled (γ : State) : Prop :=
    forall n f, fibers γ n = Some f -> kosettled_fiber γ n f.

  Lemma assoc_in_fst y (e : Env) s : Scoped.assoc N_eq_dec y e = Some s -> In y (map fst e).
  Proof.
    induction e as [|[y' s'] e IH]; cbn; [discriminate|].
    unfold neqb; destruct (N_eq_dec y y') as [->|]; [intros _; left; reflexivity | intros H; right; exact (IH H)].
  Qed.

  Lemma map_fst_choose (γ : State) c : map fst (chooseX γ c) = globalsX c.
  Proof. unfold Scoped.choose; rewrite map_map; cbn; apply map_id. Qed.

  (** A component whose selection is inherited from a current parent that
      declares all its exported names has a current selection. *)
  Lemma child_fresh' (γ : State) (fm fq : Fiber) :
    sel (fcomp fm) = Scoped.inherit N_eq_dec Σ X' (fcomp fq) (base (fcomp fm)) ->
    (forall y, In y (globalsX (base (fcomp fm))) -> In y (globalsX (base (fcomp fq)))) ->
    freshX γ fq = true -> freshX γ fm = true.
  Proof.
    intros Ei Hsel Fq.
    unfold Scoped.fresh in Fq |- *; apply andb_true_iff in Fq as [Aq Eq].
    destruct (list_eq_dec (ns_eq_dec N_eq_dec) (sel (fcomp fq)) (chooseX γ (base (fcomp fq)))) as [Eq'|];
      [|discriminate].
    apply andb_true_iff; split.
    - unfold Scoped.all_selected in Aq |- *; rewrite forallb_forall in Aq |- *.
      intros y Hy; apply Aq, Hsel, Hy.
    - assert (E : sel (fcomp fm) = chooseX γ (base (fcomp fm))).
      { rewrite Ei; unfold Scoped.inherit; unfold Scoped.choose; apply map_ext_in; intros y Hy.
        unfold Scoped.assoc_or; rewrite Eq'; unfold Scoped.choose.
        rewrite (assoc_map N_eq_dec _ _ y (Hsel y Hy)); reflexivity. }
      destruct (list_eq_dec _ _ _) as [_|Q']; [reflexivity | contradiction].
  Qed.

  (** Choosing after re-choosing presence gives what [bt'] says. *)
  Lemma bt_orecomp (γ : State) n f :
    fibers γ n = Some f -> ScopedTerm.bt N_eq_dec Σ X' (orecomp γ n f) n = bt' rsX γ n.
  Proof.
    intros Hn.
    assert (Es : forall y, Scoped.select N_eq_dec Σ X' (orecomp γ n f) y = Scoped.select N_eq_dec Σ X' γ y).
    { intros y; rewrite orecomp_eq; exact (select_refiber' rsX γ n f (ox γ f) (disposed f) y Hn eq_refl eq_refl). }
    assert (Hv : forall k, visible Σ (orecomp γ n f) k = visible Σ γ k)
      by (intros k; rewrite orecomp_eq; exact (visible_refiber Σ γ n f _ (disposed f) k Hn)).
    change (bt' rsX γ n) with
      (match fibers γ n with
       | Some f => if disposed f then None
                   else if Scoped.all_selected N_eq_dec Σ X' γ (obase γ f)
                        then resolve Σ γ (deps Σ (Scoped.prog' N_eq_dec Σ X' (ScopedTerm.rcomp N_eq_dec Σ X' γ (oxc γ f))))
                        else None
       | None => None
       end).
    assert (Hn1 : fibers (orecomp γ n f) n = Some (mkFiber Σ (ox γ f) (fparent f) (disposed f) (life f)))
      by (rewrite orecomp_eq, fibers_refiber, Nat.eqb_refl; reflexivity).
    unfold ScopedTerm.bt; rewrite Hn1, Hn.
    cbn [Calculus.disposed Calculus.comp].
    destruct (disposed f); [reflexivity|].
    change (base (ox γ f)) with (obase γ f).
    rewrite (ScopedTerm.all_selected_ext N_eq_dec Σ X' γ (orecomp γ n f) _ (fun y _ => Es y)).
    destruct (Scoped.all_selected N_eq_dec Σ X' γ (obase γ f)); [|reflexivity].
    rewrite (resolve_ext Σ _ γ _ Hv).
    unfold ScopedTerm.rcomp, ox, oxc; cbn [base scope env tick].
    rewrite (ScopedTerm.choose_ext N_eq_dec Σ X' γ (orecomp γ n f) _ (fun y _ => Es y)); reflexivity.
  Qed.

  (** An instance of [Reselect.rquiet_settled]: preparing is [obprep]
      ([prep_o] gives the target after it), and where it fails the fiber
      cannot choose. A root then has an exported name without a single
      candidate. A child cannot fail at a quiet state: its parent is Active
      and current, it inherits the parent's selection, and the parent
      declares the exported names it needs ([OSub]). *)
  Theorem koquiet_settled (Onr : OptNotReq) (oSub : OSub) (γ : State) : OKInv γ -> koquiet γ -> kosettled γ.
  Proof.
    intros I Q.
    refine (rquiet_settled kdec Σ pX (ofr rsX) obprep (bt' rsX) rkX OKInv
              (fun γ I => wf_tab kdec Σ pX kidsX γ γ (tw_wf _ _ _ _ (tg_o γ I)))
              (fun γ I => ki_pid _ _ _ _ (proj1 (proj1 I)))
              (fun γ I x y HA => above_o γ I x y (above_tab Σ pX kidsX γ x y HA))
              (fun γ x f m fm I Hx Hu Hm =>
                 above_o γ I _ _ (or_intror (i2_spawn _ _ _ (tw_inv2 _ _ _ _ (tg_o γ I)) x f m fm Hx Hu Hm)))
              _ _ γ I _).
    - intros γ0 γ2 n f I0 Hn Hl E.
      destruct (prep_o Onr γ0 γ2 n f I0 Hn Hl E) as (_ & _ & _ & _ & (f2 & Hn2 & Hl2 & _ & _ & F2 & B2) & _).
      exists f2; split; [exact Hn2|]; split; [exact Hl2|].
      rewrite <- B2; exact (bt'_ofr rsX γ2 n f2 Hn2 F2).
    - intros γ0 n f I0 QR Hn Hl Hd E.
      pose proof (wf_K _ rsX γ0 (ki_wf _ _ _ _ (proj1 (proj1 I0)))) as W.
      change (WF kdec Σ (Scoped.prog' N_eq_dec Σ X') γ0) in W.
      pose proof (si_K _ rsX γ0 (ki_si _ _ _ _ (proj1 (proj1 I0)))) as S.
      pose proof (proj2 I0) as XP.
      unfold obprep in E.
      set (γ1 := orecomp γ0 n f) in E.
      set (f1 := mkFiber Σ (ox γ0 f) (fparent f) (disposed f) (life f)).
      assert (Hn1 : fibers γ1 n = Some f1)
        by (unfold γ1; rewrite orecomp_eq, fibers_refiber, Nat.eqb_refl; reflexivity).
      rewrite Hn1 in E; unfold ScopedTerm.kprep in E.
      change (fparent f1) with (fparent f) in E.
      rewrite <- (bt_orecomp γ0 n f Hn); fold γ1.
      destruct (fparent f) as [q|] eqn:Hp.
      + (* a child: its parent is Active and current, so it is current too *)
        exfalso.
        destruct (Scoped.fresh N_eq_dec Σ X' γ1 f1) eqn:F; [discriminate|].
        destruct (wf_parent _ _ _ _ W n f q Hn Hp) as (fq & Hq & Iq & Hu).
        assert (Fq : freshX γ0 fq = true /\ ofresh γ0 fq = true).
        { pose proof (QR q fq Hq) as Rq.
          destruct (life fq) eqn:Lq; try discriminate Iq; try contradiction.
          unfold ofr in Rq; apply andb_true_iff in Rq; exact Rq. }
        assert (Hqn : q <> n) by (intros ->; rewrite Hn in Hq; injection Hq as <-; rewrite Hl in Iq; discriminate).
        assert (Hq1 : fibers γ1 q = Some fq)
          by (unfold γ1; rewrite orecomp_eq, fibers_refiber, (proj2 (Nat.eqb_neq q n) Hqn); exact Hq).
        pose proof (si_orecomp Onr rsX γ0 n f W S Hn Hl) as S1; fold γ1 in S1.
        assert (Hp1 : fparent f1 = Some q) by (unfold f1; cbn; first [exact Hp | reflexivity]).
        pose proof (si_child _ _ _ γ1 S1 n f1 q fq Hn1 Hp1 Hq1) as Ei.
        assert (Fq1 : freshX γ1 fq = true).
        { rewrite (ScopedTerm.fresh_ext N_eq_dec Σ X' γ0 γ1 fq fq eq_refl); [exact (proj1 Fq)|].
          intros y _; unfold γ1; rewrite orecomp_eq; exact (select_refiber' rsX γ0 n f (ox γ0 f) (disposed f) y Hn eq_refl eq_refl). }
        assert (Esq : sel (fcomp fq) = chooseX γ0 (base (fcomp fq))).
        { pose proof (proj1 Fq) as F'; unfold Scoped.fresh in F'; apply andb_true_iff in F' as [_ F'].
          destruct (list_eq_dec _ _ _) as [E'|]; [exact E' | discriminate]. }
        assert (Hsub : forall y, In y (globalsX (base (fcomp f1))) -> In y (globalsX (base (fcomp fq)))).
        { intros y Hy; unfold f1, ox in Hy; cbn [Calculus.comp base] in Hy.
          change (globalsX (fst (base (fcomp f)), expected γ0 f)) with
            (Scoped.globals Σ (tableK rsX) (fst (base (fcomp f)), expected γ0 f)) in Hy.
          rewrite globals_K in Hy; apply in_app_or in Hy as [Hy|Hy].
          - pose proof (XP q fq n f Hq Hu Hn) as Ks.
            pose proof (oSub _ _ Ks y Hy) as Hy'.
            change (globalsX (base (fcomp fq))) with (Scoped.globals Σ (tableK rsX) (base (fcomp fq))).
            destruct (base (fcomp fq)) as [cq Sq]; rewrite globals_K; apply in_or_app; left; exact Hy'.
          - unfold KeysOptional.chosen in Hy; apply filter_In in Hy as [Hy _].
            unfold KeysOptional.expected in Hy; rewrite Hp in Hy.
            apply filter_In in Hy as [_ Hy].
            unfold resolved_in, parent_sel in Hy; rewrite Hp, Hq in Hy.
            destruct (Scoped.assoc N_eq_dec y (sel (fcomp fq))) as [[|s0 s]|] eqn:Ha; try discriminate.
            rewrite <- (map_fst_choose γ0), <- Esq; exact (assoc_in_fst _ _ _ Ha). }
        rewrite (child_fresh' γ1 f1 fq Ei Hsub Fq1) in F; discriminate.
      + destruct (Scoped.all_selected N_eq_dec Σ X' γ1 (base (fcomp f1))) eqn:A; [discriminate|].
        unfold ScopedTerm.bt; rewrite Hn1, A; destruct (disposed f1); reflexivity.
    - intros n ℓ Hin; destruct (lc_olab γ n ℓ Hin) as (ℓ0 & Hin0 & ->).
      rewrite <- (kostep_rl γ n ℓ0 Hin0); exact (Q n ℓ0 Hin0).
  Qed.

  Corollary koquiet_settled_reachable (Onr : OptNotReq) (oSub : OSub) (γ : State) :
    KOReachable N_eq_dec Σ oprog γ -> koquiet γ -> kosettled γ.
  Proof. intros R; exact (koquiet_settled Onr oSub γ (okinv_reachable Onr γ R)). Qed.
End KeysOptionalLive.
