(** * Hygienic keys with optional dependencies: termination and progress

    The keys theorems ([ScopedTerm.ktermination],
    [ScopedProgress.kquiet_settled]) do not apply to [KeysOptional.kostep]
    as they stand: X-Begin re-chooses presence first ([orecomp]), which
    changes a fiber's base component, and X-Step, X-Divert, X-Leave also
    check that presence is current ([ofresh]). The proofs follow the keys
    ones with the freshness check [ofr] = [fresh && ofresh] and the target
    after choosing both ([bt'], read at the base [obase] the next begin
    would give).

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
    which a step keeps. Re-choosing an Inactive fiber leaves the measure
    ([kophi_refiber]). Confluence is not covered. Nothing in the core
    imports this file. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress Termination.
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

  Lemma ktinv_K Kb rs1 rs2 (γ : State) :
    KTInv N_eq_dec Σ (tableK rs1) Kb γ -> KSpawnProv Σ (tableK rs2) γ -> KTInv N_eq_dec Σ (tableK rs2) Kb γ.
  Proof.
    intros [[W P U _ S] LB] X; split; [|exact LB].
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

  Variable Kb : nat.
  Hypothesis oHK : forall c T, Termination.Bounded Σ Kb (obody Σ (oprog c) T).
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

  Lemma bounded_olift j (P : @Prog N Σ C) :
    Termination.Bounded Σ j P -> Termination.Bounded Σ j (@olift N Σ C P).
  Proof. intros H; induction H; cbn; constructor; auto. Qed.

  Lemma HK_K rs : forall x, Termination.Bounded Σ Kb (Scoped.xbody Σ (tableK rs x)).
  Proof. intros x; cbn; apply bounded_olift, oHK. Qed.

  (** ** The invariant *)
  Definition OKInv (γ : State) : Prop := KTInv N_eq_dec Σ (tableK (rsP γ)) Kb γ /\ OSpawnProv γ.

  Lemma okinv_init : OKInv (@init Key Σ XC).
  Proof. split; [exact (ktinv_init N_eq_dec Σ (tableK (rsP _)) Kb) | intros x f m fm H; discriminate]. Qed.

  Lemma okinv_after rs (γ' : State) : RsOK rs -> KTInv N_eq_dec Σ (tableK rs) Kb γ' -> OKInv γ'.
  Proof.
    intros Ok T; split.
    - apply (ktinv_K Kb rs (rsP γ') γ' T).
      apply kspawnprov_K; [exact (wf_K _ _ γ' (ki_wf _ _ _ _ (proj1 T))) |].
      intros c a Ha; apply in_or_app; right; exact Ha.
    - intros q f m fm Hq Hu Hm.
      exact (spawns_K rs _ _ Ok (ki_spawn _ _ _ _ (proj1 T) q f m fm Hq Hu Hm)).
  Qed.

  Lemma okinv_kstep (γ γ' : State) ℓ : OKInv γ -> Scoped.kstep N_eq_dec Σ X' γ ℓ = Some γ' -> OKInv γ'.
  Proof.
    intros [T XP] H; rewrite kstep_X in H.
    apply (okinv_after (rsP γ) γ' (rsP_ok γ XP)).
    exact (ktinv_step N_eq_dec Σ cdec (tableK (rsP γ)) Kb (HK_K _) γ γ' ℓ T (kstep_rsP γ γ γ' ℓ H)).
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
    intros [[[W P U _ S] [LB SO]] XP] Hn Hl.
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
    - unfold γ1; rewrite orecomp_eq; apply lbso_refiber; auto; rewrite Hl; discriminate.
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
    exact (ktinv_core_full N_eq_dec Σ cdec (tableK rs) Kb (HK_K _) γ _ l' T St S').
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
  Local Notation KTI := (KTInv N_eq_dec Σ T Kb).
  Local Notation KEffects := (ScopedTerm.KEffects N_eq_dec Σ T rk).
  Local Notation HrK := (rank_K rs Ok).
  Local Notation frank f := (rk (base (fcomp f))).
  Local Notation Bm := (Termination.Bm Kb).
  Local Notation muU := (Termination.muU Σ Kb).
  Local Notation dflag := (Termination.dflag Σ).
  Local Notation Wt := (Termination.Wt Σ).
  Local Notation childflag := (Termination.childflag Σ).
  Local Notation binds := (Calculus.binds Σ).
  Local Notation next := (Calculus.next Σ).
  Local Notation keffects_core := (ScopedTerm.keffects_core N_eq_dec Σ cdec T Kb rk HrK).
  Local Notation keffects_relife := (ScopedTerm.keffects_relife N_eq_dec Σ T rk).
  Local Notation lower_same_k := (ScopedTerm.lower_same_k N_eq_dec Σ T Kb rk HrK).
  Local Notation child_rank_k := (ScopedTerm.child_rank_k N_eq_dec Σ T Kb rk HrK).
  Local Notation own_item_ne_k := (ScopedTerm.own_item_ne_k N_eq_dec Σ T Kb rk HrK).
  Local Notation select_stable := (ScopedTerm.select_stable N_eq_dec Σ T Kb rk HrK).
  Local Notation resolve_stable_k := (ScopedTerm.resolve_stable_k N_eq_dec Σ T Kb rk HrK).
  Local Notation stable_fiber := (ScopedTerm.stable_fiber N_eq_dec Σ T Kb rk HrK).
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
  Definition ktis' (γ : State) (n : nat) (f : Fiber) (w : View) : bool :=
    ofr γ f && target_is γ n w.

  Definition kmu' (γ : State) (n : nat) (f : Fiber) : nat :=
    match life f with
    | Inactive _ (Some _) => dflag f
    | Inactive _ None => match bt' γ n with Some _ => Bm | None => dflag f end
    | Loading _ _ acc w =>
        if ktis' γ n f w then 3 * Kb + 10 - length acc
        else 2 * Kb + 1 + muU γ f [] None (bt' γ n) + (Kb - length acc)
    | Active _ acc w =>
        if ktis' γ n f w then 0
        else muU γ f acc None (bt' γ n) + 1
    | Unloading _ acc _ z => muU γ f acc z (bt' γ n)
    end.

  (** ** The measure of the other fibers of rank at most that of [n] *)
  Lemma mu_other' (γ γ' : State) n fn m fm :
    KTI γ -> WF γ' -> KEffects γ γ' n fn -> fibers γ n = Some fn ->
    m <> n -> fibers γ m = Some fm -> frank fm <= frank fn ->
    fibers γ' m = Some fm /\ kmu' γ' m fm = kmu' γ m fm.
  Proof.
    intros I W' EF Hn Hmn Hm Hr.
    pose proof (lower_same_k γ γ' n fn m fm I EF Hn Hmn Hm Hr) as Hm'.
    split; [exact Hm'|].
    destruct (stable_fiber' γ γ' n fn m fm fm I W' EF Hn Hm Hm' eq_refl eq_refl eq_refl Hr) as (Ht & Hb & Hf).
    assert (Hfl : forall x, In (USpawn Σ x) (acc_of (life fm)) -> childflag γ' x = childflag γ x).
    { intros x Hx; destruct EF as (E1 & E2 & E3 & E5 & _).
      pose proof (proj2 (proj2 I)) as SO.
      unfold Termination.childflag.
      destruct (fibers γ x) as [fx|] eqn:Hfx.
      - destruct (Nat.eq_dec x n) as [->|Hxn].
        + rewrite Hn in Hfx; injection Hfx as <-.
          destruct (fibers γ' n) as [fn'|] eqn:Hn'.
          * destruct (E3 fn' eq_refl) as [_ ->]; reflexivity.
          * rewrite (E5 eq_refl); reflexivity.
        + destruct (E1 x fx Hxn Hfx) as [->|[_ Hinn]]; [reflexivity|].
          exfalso.
          pose proof (SO m fm x fx Hm Hx Hfx) as P1.
          pose proof (SO n fn x fx Hn Hinn Hfx) as P2.
          congruence.
      - destruct (fibers γ' x) as [fx'|] eqn:Hfx'; [|reflexivity].
        destruct (E2 x fx' Hfx Hfx') as [Hxe _].
        pose proof (wf_spawn_lt kdec Σ prog' γ (ki_wf _ (proj1 I)) m fm x Hm Hx); lia. }
    unfold kmu', ktis'.
    destruct (life fm) as [[e|]|P acc w|acc w|acc w z] eqn:Hl.
    - reflexivity.
    - rewrite Hb; reflexivity.
    - rewrite Hf; unfold target_is; rewrite Ht, Hb; reflexivity.
    - rewrite Hf; unfold target_is; rewrite Ht, Hb; unfold Termination.muU.
      rewrite (Wt_ext Σ γ γ' acc); [reflexivity|].
      intros x Hx; apply Hfl; exact Hx.
    - rewrite Hb; unfold Termination.muU.
      rewrite (Wt_ext Σ γ γ' acc); [reflexivity|].
      intros x Hx; apply Hfl; exact Hx.
  Qed.

  Lemma ktis_false' (γ : State) n f w : target_is γ n w = false -> ktis' γ n f w = false.
  Proof. intros H; unfold ktis'; rewrite H, andb_false_r; reflexivity. Qed.

  (** ** The measure of [n] drops at a core lifecycle step of [n] *)
  Lemma mu_drop_core' (γ γ' : State) n ℓ fn :
    KTI γ -> In ℓ (@lifecycle_labels XC n) -> step γ ℓ = Some γ' -> fibers γ n = Some fn ->
    ((ℓ = LBegin n \/ ℓ = LStep n) -> ofr γ fn = true) ->
    match fibers γ' n with Some fn' => kmu' γ' n fn' | None => 0 end < kmu' γ n fn.
  Proof.
    intros I Hin H Hn Hfr.
    pose proof (keffects_core γ γ' n ℓ fn I Hin H Hn) as EF.
    pose proof (preservation kdec Σ prog' γ γ' ℓ (ki_wf _ (proj1 I)) H) as W'.
    pose proof EF as (_ & _ & E3 & _ & _).
    assert (Hst : forall fn', fibers γ' n = Some fn' -> fparent fn' = fparent fn ->
              target γ' n = target γ n /\ bt' γ' n = bt' γ n /\ ofr γ' fn' = ofr γ fn).
    { intros fn' Hn' Hp; destruct (E3 fn' Hn') as [Hc Hd].
      exact (stable_fiber' γ γ' n fn n fn fn' I W' EF Hn Hn Hn' Hc Hd Hp (le_n _)). }
    clear W'.
    assert (Hrl : forall γ1 (l : Life), fibers (set_life Σ γ1 n fn l) n =
                    Some (mkFiber Σ (fcomp fn) (fparent fn) (disposed fn) l))
      by (intros; rewrite fibers_set_life, Nat.eqb_refl; reflexivity).
    pose proof (proj1 (proj2 I)) as LB.
    cbn in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];
      pose proof H as H0; cbn [Calculus.step] in H; rewrite Hn in H.
    - (* LBegin *)
      pose proof (Hfr (or_introl eq_refl)) as F.
      destruct (life fn) as [[z|]| | |] eqn:Hl; try discriminate.
      destruct (target γ n) as [w|] eqn:Htg; [|discriminate]; injection H as <-.
      rewrite Hrl; destruct (Hst _ (Hrl _ _) eq_refl) as (Ht & _ & Hf).
      unfold kmu', ktis'; cbn [life]; rewrite Hl, (bt'_ofr γ n fn Hn F), Htg, Hf, F.
      rewrite (proj2 (target_is_spec kdec Σ prog' _ n w) ltac:(rewrite Ht; first [exact Htg | reflexivity])); cbn; lia.
    - (* LStep *)
      pose proof (Hfr (or_intror eq_refl)) as F.
      destruct (life fn) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (may_step kdec Σ prog' γ n P w) eqn:Hms; [|discriminate]; injection H as <-.
      destruct (LB n fn P acc w Hn Hl) as [Hlen HbP].
      destruct (target_is γ n w) eqn:Hti.
      2: {
      assert (HnD : P <> PDone) by (intros ->; cbn in Hms; congruence).
      set (T := muU γ fn [] None (bt' γ n)).
      assert (Hmu : kmu' γ n fn = 2 * Kb + 1 + T + (Kb - length acc))
        by (unfold kmu', ktis'; rewrite Hl, F, Hti; reflexivity).
      rewrite Hmu.
      assert (Goal : forall γ1 (l : Life),
                (target (set_life Σ γ1 n fn l) n = target γ n /\
                 bt' (set_life Σ γ1 n fn l) n = bt' γ n /\
                 ofr (set_life Σ γ1 n fn l) (mkFiber Σ (fcomp fn) (fparent fn) (disposed fn) l) = ofr γ fn) ->
                (match l with
                 | Unloading _ acc' _ (Some _) => acc' = acc
                 | Loading _ _ acc' w' => length acc' = S (length acc) /\ w' = w /\ length acc < Kb
                 | _ => False
                 end) ->
                kmu' (set_life Σ γ1 n fn l) n (mkFiber Σ (fcomp fn) (fparent fn) (disposed fn) l)
                < 2 * Kb + 1 + T + (Kb - length acc)).
      { intros γ1 l (Ht' & Hb' & Hf') Hshape.
        unfold kmu', ktis'; cbn [life].
        destruct l as [z'|P' acc' w'|acc' w'|acc' w' [e|]]; try contradiction.
        - destruct Hshape as (Hla & -> & Hlt).
          rewrite Hf', F; unfold target_is; rewrite Ht'; fold (target_is γ n w); rewrite Hti, Hb'; cbn [andb].
          unfold T, Termination.muU, Termination.dflag; cbn [Termination.Wt disposed].
          destruct (bt' γ n); destruct (disposed fn); unfold Bm; lia.
        - subst acc'; unfold T, Termination.muU, Termination.dflag; cbn [Termination.Wt disposed].
          match goal with |- context [Termination.Wt _ ?g acc] => pose proof (Wt_le Σ g acc) end.
          destruct (bt' γ n); destruct (bt' (set_life Σ γ1 n fn (Unloading Σ acc w' (Some e))) n);
            destruct (disposed fn); unfold Bm; lia. }
      Ltac finx2 Goal Hst Hrl :=
        rewrite Hrl; apply Goal; [apply Hst; [apply Hrl | reflexivity] | cbn; repeat split; auto].
      destruct P as [| |k a κ|k s P'|c P'].
      + contradiction.
      + cbn [load_step] in Hst |- *; finx2 Goal Hst Hrl.
      + assert (Hlt : length acc < Kb) by (inversion HbP; lia).
        rewrite (load_step_op kdec Σ prog' γ n fn k a κ acc w) in Hst |- *.
        destruct (op_binding kdec Σ prog' γ n fn k w) as [b|]; [|finx2 Goal Hst Hrl].
        destruct (run a (next γ) (bst Σ b)) as [[[s' g] o]|]; finx2 Goal Hst Hrl.
      + assert (Hlt : length acc < Kb) by (inversion HbP; lia).
        cbn [load_step] in Hst |- *.
        destruct (kmem kdec k (provs Σ (prog' (fcomp fn)))); [|finx2 Goal Hst Hrl].
        destruct (binds γ k); finx2 Goal Hst Hrl.
      + assert (Hlt : length acc < Kb) by (inversion HbP; lia).
        cbn [load_step] in Hst |- *.
        destruct (conflict kdec Σ prog' γ c); finx2 Goal Hst Hrl. }
      assert (Hmu : kmu' γ n fn = 3 * Kb + 10 - length acc)
        by (unfold kmu', ktis'; rewrite Hl, F, Hti; reflexivity).
      rewrite Hmu.
      assert (Goal : forall γ1 (l : Life),
                (target (set_life Σ γ1 n fn l) n = target γ n /\
                 bt' (set_life Σ γ1 n fn l) n = bt' γ n /\
                 ofr (set_life Σ γ1 n fn l) (mkFiber Σ (fcomp fn) (fparent fn) (disposed fn) l) = ofr γ fn) ->
                (match l with
                 | Active _ acc' w' => acc' = acc /\ w' = w
                 | Unloading _ acc' _ (Some _) => acc' = acc
                 | Loading _ _ acc' w' => length acc' = S (length acc) /\ w' = w
                 | _ => False
                 end) ->
                kmu' (set_life Σ γ1 n fn l) n (mkFiber Σ (fcomp fn) (fparent fn) (disposed fn) l)
                < 3 * Kb + 10 - length acc).
      { intros γ1 l (Ht' & _ & Hf') Hshape.
        unfold kmu', ktis'; cbn [life].
        destruct l as [z'|P' acc' w'|acc' w'|acc' w' [e|]]; try contradiction.
        - destruct Hshape as [Hla ->].
          rewrite Hf', F; unfold target_is; rewrite Ht'; fold (target_is γ n w); rewrite Hti; cbn; lia.
        - destruct Hshape as [-> ->].
          rewrite Hf', F; unfold target_is; rewrite Ht'; fold (target_is γ n w); rewrite Hti; cbn; lia.
        - subst acc'; unfold Termination.muU, Termination.dflag; cbn.
          pose proof (Wt_le Σ (set_life Σ γ1 n fn (Unloading Σ acc w' (Some e))) acc).
          destruct (disposed fn); lia. }
      Ltac finx Goal Hst Hrl :=
        rewrite Hrl; apply Goal; [apply Hst; [apply Hrl | reflexivity] | cbn; auto].
      destruct P as [| |k a κ|k s P'|c P'].
      + cbn [load_step] in Hst |- *; finx Goal Hst Hrl.
      + cbn [load_step] in Hst |- *; finx Goal Hst Hrl.
      + rewrite (load_step_op kdec Σ prog' γ n fn k a κ acc w) in Hst |- *.
        destruct (op_binding kdec Σ prog' γ n fn k w) as [b|]; [|finx Goal Hst Hrl].
        destruct (run a (next γ) (bst Σ b)) as [[[s' g] o]|]; finx Goal Hst Hrl.
      + cbn [load_step] in Hst |- *.
        destruct (kmem kdec k (provs Σ (prog' (fcomp fn)))); [|finx Goal Hst Hrl].
        destruct (binds γ k); finx Goal Hst Hrl.
      + cbn [load_step] in Hst |- *.
        destruct (conflict kdec Σ prog' γ c); finx Goal Hst Hrl.
    - (* LDivert *)
      destruct (life fn) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (target_is γ n w) eqn:Hti; [discriminate|]; injection H as <-.
      rewrite Hrl; destruct (Hst _ (Hrl _ _) eq_refl) as (_ & Hb & _).
      unfold kmu'; cbn [life]; rewrite Hl, (ktis_false' γ n fn w Hti), Hb.
      destruct (LB n fn P acc w Hn Hl) as [Hlen _].
      unfold Termination.muU, Termination.dflag; cbn [Termination.Wt disposed].
      match goal with |- context [Termination.Wt _ ?g acc] => pose proof (Wt_le Σ g acc) end.
      destruct (bt' γ n); destruct (disposed fn); unfold Bm; lia.
    - (* LLeave *)
      destruct (life fn) as [| |acc w|] eqn:Hl; try discriminate.
      destruct (target_is γ n w) eqn:Hti; [discriminate|]; injection H as <-.
      rewrite Hrl; destruct (Hst _ (Hrl _ _) eq_refl) as (_ & Hb & _).
      unfold kmu'; cbn [life]; rewrite Hl, (ktis_false' γ n fn w Hti), Hb.
      unfold Termination.muU; rewrite (Wt_ext Σ γ _ acc); [unfold Termination.dflag; cbn; lia|].
      intros x Hx; apply childflag_relife; [reflexivity|].
      apply (own_item_ne_k γ n fn x I Hn); rewrite Hl; exact Hx.
    - (* LUndo *)
      destruct (life fn) as [| | |[|u acc] w z] eqn:Hl; try discriminate.
      unheld H.
      destruct (undo_step_shape kdec Σ γ γ' n fn u acc w z H) as (γ1 & -> & E).
      rewrite Hrl; destruct (Hst _ (Hrl _ _) eq_refl) as (_ & Hb & _).
      unfold kmu'; cbn [life]; rewrite Hl, Hb.
      unfold Termination.muU; cbn [Termination.Wt].
      rewrite (Wt_ext Σ γ _ acc); [unfold Termination.dflag; cbn; destruct u; cbn; lia|].
      intros x Hx; apply childflag_relife; [exact E|].
      apply (own_item_ne_k γ n fn x I Hn); rewrite Hl; right; exact Hx.
    - (* LRetireChild *)
      destruct (life fn) as [| | |[|[k p t g|k p|mm] acc] w z] eqn:Hl; try discriminate.
      destruct (fibers γ mm) as [g|] eqn:Hg; [|discriminate].
      unheld H; destruct (disposed g) eqn:Hdg; [discriminate|]; injection H as <-.
      assert (Hmn : mm <> n)
        by (apply (own_item_ne_k γ n fn mm I Hn); rewrite Hl; left; reflexivity).
      assert (Hn' : fibers (set_fiber Σ γ mm (mkFiber Σ (fcomp g) (fparent g) true (life g))) n
                    = Some fn).
      { cbn; unfold fupd; destruct (Nat.eqb_spec n mm); [congruence | exact Hn]. }
      rewrite Hn'; destruct (Hst _ Hn' eq_refl) as (_ & Hb & _).
      unfold kmu'; rewrite Hl, Hb.
      unfold Termination.muU; cbn [Termination.Wt Termination.wt].
      assert (Hf : childflag (set_fiber Σ γ mm (mkFiber Σ (fcomp g) (fparent g) true (life g))) mm = 0)
        by (unfold Termination.childflag; cbn; unfold fupd; rewrite Nat.eqb_refl; reflexivity).
      assert (Hf0 : childflag γ mm = 1) by (unfold Termination.childflag; rewrite Hg, Hdg; reflexivity).
      assert (Hm : Wt (set_fiber Σ γ mm (mkFiber Σ (fcomp g) (fparent g) true (life g))) acc
                   <= Wt γ acc).
      { apply Wt_mono; intros x _; unfold Termination.childflag; cbn; unfold fupd.
        destruct (Nat.eqb_spec x mm) as [->|_]; [rewrite Hg, Hdg; cbn; lia | apply Nat.le_refl]. }
      rewrite Hf, Hf0; lia.
    - (* LUnloaded *)
      destruct (life fn) as [| | |[|u acc] w z] eqn:Hl; try discriminate; injection H as <-.
      rewrite Hrl; destruct (Hst _ (Hrl _ _) eq_refl) as (_ & Hb & _).
      unfold kmu'; cbn [life]; rewrite Hl, Hb.
      unfold Termination.muU; cbn [Termination.Wt].
      destruct z as [e|]; cbn; [unfold Termination.dflag; cbn; lia|].
      destruct (bt' γ n); unfold Termination.dflag; cbn; lia.
    - (* LRemove *)
      destruct (life fn) as [z| | |] eqn:Hl; try discriminate.
      destruct (disposed fn) eqn:Hd; [|discriminate]; cbn in H.
      destruct (negb (has_child Σ γ n)); [|discriminate]; injection H as <-.
      cbn; unfold fupd; rewrite Nat.eqb_refl.
      unfold kmu'; rewrite Hl; unfold Termination.dflag; rewrite Hd.
      destruct z; [lia|].
      assert (Hbn : bt' γ n = None) by (unfold bt'; rewrite Hn, Hd; reflexivity).
      rewrite Hbn; lia.
  Qed.

  (** The measure of [n] drops when it reloads because its selection changed. *)
  Lemma mu_drop_restart' (γ : State) n fn acc w (l : Life) :
    KTI γ -> fibers γ n = Some fn -> ofr γ fn = false ->
    (exists P, life fn = Loading Σ P acc w \/ life fn = Active Σ acc w) ->
    l = Unloading Σ acc w None ->
    kmu' (set_life Σ γ n fn l) n (mkFiber Σ (fcomp fn) (fparent fn) (disposed fn) l) < kmu' γ n fn.
  Proof.
    intros I Hn F (P & Hl) ->.
    pose proof (keffects_relife γ n fn (Unloading Σ acc w None) Hn) as EF.
    assert (Hn' : fibers (set_life Σ γ n fn (Unloading Σ acc w None)) n =
                  Some (mkFiber Σ (fcomp fn) (fparent fn) (disposed fn) (Unloading Σ acc w None)))
      by (rewrite fibers_set_life, Nat.eqb_refl; reflexivity).
    assert (W' : WF (set_life Σ γ n fn (Unloading Σ acc w None))).
    { apply (wf_relife kdec Σ prog' γ n fn _ (ki_wf _ (proj1 I)) Hn); destruct Hl as [Hl|Hl]; rewrite Hl; reflexivity. }
    destruct (stable_fiber' γ _ n fn n fn _ I W' EF Hn Hn Hn' eq_refl eq_refl eq_refl (le_n _)) as (_ & Hb & _).
    assert (Hw : Wt (set_life Σ γ n fn (Unloading Σ acc w None)) acc = Wt γ acc).
    { apply Wt_ext; intros x Hx; apply childflag_relife; [reflexivity|].
      apply (own_item_ne_k γ n fn x I Hn); destruct Hl as [Hl|Hl]; rewrite Hl; exact Hx. }
    unfold kmu' at 1; cbn [life]; rewrite Hb.
    unfold kmu', ktis'; rewrite F; cbn [andb].
    destruct Hl as [Hl|Hl]; rewrite Hl; unfold Termination.muU; rewrite Hw; unfold Termination.dflag; cbn [Calculus.disposed].
    - destruct (proj1 (proj2 I) n fn P acc w Hn Hl) as [Hlen _].
      pose proof (Wt_le Σ γ acc); cbn [Termination.Wt].
      destruct (bt' γ n); destruct (disposed fn); unfold Bm; lia.
    - destruct (bt' γ n); lia.
  Qed.

  (** ** The measure of a state *)
  Definition kcontrib' (γ : State) (r m : nat) : nat :=
    match fibers γ m with
    | Some f => if Nat.eqb (frank f) r then kmu' γ m f else 0
    | None => 0
    end.

  Definition KOPhi (γ : State) (r : nat) : nat := sumf (kcontrib' γ r) (names Σ γ).

  Lemma KOPhi_ext (γ : State) r M :
    WF γ -> next γ <= M -> KOPhi γ r = sumf (kcontrib' γ r) (seq 0 M).
  Proof.
    intros W HM; unfold KOPhi, names.
    replace M with (next γ + (M - next γ)) by lia.
    rewrite seq_app, sumf_app.
    rewrite (sumf_zero _ (seq (0 + next γ) _)); [lia|].
    intros x Hx; apply in_seq in Hx; unfold kcontrib'.
    destruct (fibers γ x) eqn:E; [|reflexivity].
    apply (wf_names kdec Σ prog' γ W) in E; lia.
  Qed.

  Theorem phi_drop_gen' (γ γ' : State) n fn :
    KTI γ -> WF γ' -> KEffects γ γ' n fn -> fibers γ n = Some fn ->
    match fibers γ' n with Some fn' => kmu' γ' n fn' | None => 0 end < kmu' γ n fn ->
    lexR Rb (KOPhi γ') (KOPhi γ).
  Proof.
    intros I W' EF Hn Hd.
    pose proof EF as (E1 & E2 & E3 & E5 & _).
    set (r0 := frank fn).
    assert (P1 : forall r, r <= r0 -> forall m,
              kcontrib' γ' r m <= kcontrib' γ r m /\
              (m <> n \/ r < r0 -> kcontrib' γ' r m = kcontrib' γ r m)).
    { intros r Hr m; unfold kcontrib'.
      destruct (Nat.eq_dec m n) as [->|Hmn].
      - rewrite Hn.
        destruct (fibers γ' n) as [fn'|] eqn:Hn'.
        + destruct (E3 fn' eq_refl) as [Hc _]; rewrite Hc.
          destruct (Nat.eqb_spec (frank fn) r) as [Er|Er].
          * split; [lia|]; intros [Cx|Cx]; [contradiction | subst r0; lia].
          * split; [lia | intros; reflexivity].
        + destruct (Nat.eqb_spec (frank fn) r) as [Er|Er].
          * split; [lia|]; intros [Cx|Cx]; [contradiction | subst r0; lia].
          * split; [lia | intros; reflexivity].
      - destruct (fibers γ m) as [fm|] eqn:Hm.
        + destruct (Compare_dec.le_lt_dec (frank fm) r0) as [Hle|Hgt].
          * destruct (mu_other' γ γ' n fn m fm I W' EF Hn Hmn Hm Hle) as [Hm' Hmu].
            rewrite Hm', Hmu; split; [lia | auto].
          * destruct (E1 m fm Hmn Hm) as [Hm'|[Hm' _]]; rewrite Hm'; cbn [Calculus.comp];
              (destruct (Nat.eqb_spec (frank fm) r); [subst r0; lia | split; [lia | auto]]).
        + destruct (fibers γ' m) as [fm'|] eqn:Hm'; [|split; [lia | auto]].
          destruct (E2 m fm' Hm Hm') as [_ Hlt].
          destruct (Nat.eqb_spec (frank fm') r); [subst r0; lia | split; [lia | auto]]. }
    assert (P2 : kcontrib' γ' r0 n < kcontrib' γ r0 n).
    { unfold kcontrib'; rewrite Hn; subst r0; rewrite Nat.eqb_refl.
      destruct (fibers γ' n) as [fn'|] eqn:Hn'; [|exact Hd].
      destruct (E3 fn' eq_refl) as [Hc _]; rewrite Hc, Nat.eqb_refl; exact Hd. }
    set (M := next γ + next γ').
    pose proof (ki_wf _ (proj1 I)) as W.
    exists r0; split; [apply Hbnd|]; split.
    - intros i Hi.
      rewrite (KOPhi_ext γ' i M W') by lia; rewrite (KOPhi_ext γ i M W) by lia.
      apply sumf_eq; intros m _; apply (proj2 (P1 i ltac:(lia) m)); right; exact Hi.
    - rewrite (KOPhi_ext γ' r0 M W') by lia; rewrite (KOPhi_ext γ r0 M W) by lia.
      apply (sumf_lt _ _ _ n); [intros m _; exact (proj1 (P1 r0 (le_n _) m)) | | exact P2].
      apply in_seq; pose proof (wf_names kdec Σ prog' γ W n fn Hn); lia.
  Qed.


  (** ** Re-choosing an Inactive fiber leaves the measure *)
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

  Lemma kophi_refiber (γ : State) n f (x' : XC) :
    WF γ -> fibers γ n = Some f -> life f = Inactive Σ None ->
    fst (base x') = fst (base (fcomp f)) -> scope x' = scope (fcomp f) ->
    env x' = env (fcomp f) -> tick x' = tick (fcomp f) ->
    forall r, KOPhi (set_fiber Σ γ n (mkFiber Σ x' (fparent f) (disposed f) (life f))) r = KOPhi γ r.
  Proof.
    intros W Hn Hl Eb Es Ee Et r.
    assert (Ni : is_installed Σ (life f) = false) by (rewrite Hl; reflexivity).
    set (γr := set_fiber Σ γ n (mkFiber Σ x' (fparent f) (disposed f) (life f))).
    assert (Hv : forall k, visible Σ γr k = visible Σ γ k)
      by (intros k; exact (visible_refiber Σ γ n f x' (disposed f) k Hn)).
    assert (Hs : forall y, select γr y = select γ y)
      by (intros y; exact (select_refiber' γ n f x' (disposed f) y Hn Eb Es)).
    assert (Hr : forall ks, resolve Σ γr ks = resolve Σ γ ks)
      by (intros ks; apply resolve_ext; exact Hv).
    assert (Hcf : forall x, childflag γr x = childflag γ x).
    { intros x; unfold Termination.childflag, γr; rewrite fibers_refiber.
      destruct (Nat.eqb_spec x n) as [->|]; [rewrite Hn; reflexivity | reflexivity]. }
    assert (Hwt : forall l, Wt γr l = Wt γ l)
      by (intros l; apply Wt_ext; intros x _; apply Hcf).
    assert (Hch : forall c, choose γr c = choose γ c)
      by (intros c; apply choose_ext; intros y _; apply Hs).
    assert (Has : forall c, all_selected γr c = all_selected γ c)
      by (intros c; apply all_selected_ext; intros y _; apply Hs).
    assert (Hex : forall m fm, fibers γ m = Some fm -> expected γr fm = expected γ fm)
      by (intros m fm Hm; exact (expected_refiber γ n f x' fm fm W Hn Ni Eb Es (ex_intro _ m Hm) eq_refl eq_refl)).
    assert (Hbt : forall m, m <> n -> bt' γr m = bt' γ m).
    { intros m Hmn; unfold bt', γr; rewrite fibers_refiber, (proj2 (Nat.eqb_neq m n) Hmn).
      destruct (fibers γ m) as [fm|] eqn:Hm; [|reflexivity].
      destruct (disposed fm); [reflexivity|]; fold γr.
      unfold oxc, obase; rewrite (Hex m fm Hm); fold (obase γ fm); rewrite Has.
      destruct (all_selected γ (obase γ fm)); [|reflexivity].
      unfold ScopedTerm.rcomp; cbn [base scope env tick]; rewrite Hch, Hr; reflexivity. }
    unfold KOPhi; change (names Σ γr) with (names Σ γ).
    apply sumf_eq; intros m _; unfold kcontrib', γr; rewrite fibers_refiber.
    destruct (Nat.eqb_spec m n) as [->|Hmn].
    - rewrite Hn; cbn [Calculus.comp].
      assert (Er : rk (base x') = rk (base (fcomp f))) by (unfold rk; rewrite Eb; reflexivity).
      rewrite Er.
      destruct (Nat.eqb (frank f) r); [|reflexivity].
      fold γr.
      assert (Ebt : bt' γr n = bt' γ n).
      { unfold bt', γr; rewrite fibers_refiber, Nat.eqb_refl, Hn; cbn [Calculus.disposed Calculus.comp].
        fold γr.
        assert (Eo : obase γr (mkFiber Σ x' (fparent f) (disposed f) (life f)) = obase γ f).
        { unfold obase, γr; cbn [Calculus.comp]; rewrite Eb.
          rewrite (expected_refiber γ n f x' (mkFiber Σ x' (fparent f) (disposed f) (life f)) f W Hn Ni Eb Es (ex_intro _ n Hn) eq_refl Eb); reflexivity. }
        destruct (disposed f); [reflexivity|].
        rewrite Eo, Has.
        destruct (all_selected γ (obase γ f)); [|reflexivity].
        unfold ScopedTerm.rcomp, oxc; cbn [base scope env tick Calculus.comp].
        rewrite Eo, Es, Ee, Et, Hch, Hr; reflexivity. }
      unfold kmu'; cbn [life]; rewrite Hl, Ebt; reflexivity.
    - destruct (fibers γ m) as [fm|] eqn:Hm; [|reflexivity].
      destruct (Nat.eqb (frank fm) r); [|reflexivity].
      fold γr.
      assert (Etg : target γr m = target γ m).
      { unfold Calculus.target, γr; rewrite fibers_refiber, (proj2 (Nat.eqb_neq m n) Hmn), Hm.
        fold γr; rewrite Hr; reflexivity. }
      assert (Efr : ofr γr fm = ofr γ fm).
      { unfold ofr, KeysOptional.ofresh; rewrite (Hex m fm Hm).
        rewrite (fresh_ext γ γr fm fm eq_refl (fun y _ => Hs y)); reflexivity. }
      unfold kmu', ktis', target_is, Termination.muU; rewrite (Hbt m Hmn), Etg, Efr.
      destruct (life fm); rewrite ?Hwt; reflexivity.
  Qed.

  End Measure.
  (** ** Every lifecycle step of the composition decreases the measure *)

  (** The measure does not read handler lists. *)
  Definition OPhi (γ : State) : nat -> nat := KOPhi rsX γ.

  Lemma kophi_rs rs (γ : State) r : KOPhi rs γ r = OPhi γ r.
  Proof. reflexivity. Qed.

  Lemma lexR_rs rs (γ1 γ2 : State) : lexR Rb (KOPhi rs γ1) (KOPhi rs γ2) -> lexR Rb (OPhi γ1) (OPhi γ2).
  Proof.
    intros (r & Hr & He & Hl); exists r; split; [exact Hr|]; split.
    - intros i Hi; rewrite <- !(kophi_rs rs); exact (He i Hi).
    - rewrite <- !(kophi_rs rs); exact Hl.
  Qed.

  Lemma klexR_ext' R (v1 v2 v : nat -> nat) : (forall r, v2 r = v r) -> lexR R v1 v2 -> lexR R v1 v.
  Proof.
    intros E (r & Hr & Heq & Hlt); exists r; split; [exact Hr|]; split.
    - intros i Hi; rewrite <- E; apply Heq; exact Hi.
    - rewrite <- E; exact Hlt.
  Qed.

  Local Notation keffects_core rs Ok := (ScopedTerm.keffects_core N_eq_dec Σ cdec (tableK rs) Kb rk (rank_K rs Ok)).

  Theorem kophi_drop (Onr : OptNotReq) (γ γ' : State) n ℓ :
    OKInv γ -> In ℓ (@lifecycle_labels C n) -> kostep γ ℓ = Some γ' -> lexR Rb (OPhi γ') (OPhi γ).
  Proof.
    intros I Hin H.
    set (rs := rsP γ).
    pose proof (rsP_ok γ (proj2 I)) as Ok.
    pose proof (proj1 I) as T0; fold rs in T0.
    pose proof (ki_wf _ _ _ _ (proj1 T0)) as W.
    pose proof (okinv_step Onr γ γ' ℓ I H) as I'.
    assert (W'g : forall rs', WF kdec Σ (progK rs') γ') by (intros rs'; exact (wf_K _ rs' γ' (ki_wf _ _ _ _ (proj1 (proj1 I'))))).
    assert (Hs0 : forall ℓ0, (forall m i, ℓ0 <> OReact m i) ->
              Scoped.kstep N_eq_dec Σ X' γ ℓ0 = kstepK rs γ ℓ0)
      by (intros ℓ0 Nr; rewrite kstep_X; exact (kstep_K rsX rs γ ℓ0 Nr)).
    destruct (fibers γ n) as [fn|] eqn:Hn.
    2: { exfalso.
         assert (Hs : forall (ℓ0 : @Calculus.Label XC), In ℓ0 (@lifecycle_labels XC n) ->
                        Calculus.step kdec Σ (progK rs) γ ℓ0 = None)
           by (intros ℓ0 Hin0; exact (step_absent kdec Σ (progK rs) γ n ℓ0 Hn Hin0)).
         cbn in Hin; destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];
           cbn [KeysOptional.kostep olab] in H; rewrite ?Hn in H; try discriminate H;
           rewrite Hs0 in H by (intros ? ? Q; discriminate Q);
           cbn [Scoped.kstep klab] in H; rewrite Hs in H by (cbn; tauto); discriminate H. }
    assert (Core : forall ℓ', In ℓ' (@lifecycle_labels XC n) -> Calculus.step kdec Σ (progK rs) γ ℓ' = Some γ' ->
              ((ℓ' = LBegin n \/ ℓ' = LStep n) -> ofr rs γ fn = true) ->
              lexR Rb (OPhi γ') (OPhi γ)).
    { intros ℓ' Hin' St Fr; apply (lexR_rs rs).
      exact (phi_drop_gen' rs Ok γ γ' n fn T0 (W'g rs) (keffects_core rs Ok γ γ' n ℓ' fn T0 Hin' St Hn) Hn
               (mu_drop_core' rs Ok γ γ' n ℓ' fn T0 Hin' St Hn Fr)). }
    assert (Nb : forall ℓ' : @Calculus.Label XC, ℓ' <> LBegin n /\ ℓ' <> LStep n ->
              (ℓ' = LBegin n \/ ℓ' = LStep n) -> ofr rs γ fn = true)
      by (intros ℓ' [A B] [E|E]; contradiction).
    assert (Restart : forall acc w, ofr rs γ fn = false ->
              (exists P, life fn = Loading Σ P acc w \/ life fn = Active Σ acc w) ->
              lexR Rb (OPhi (set_life Σ γ n fn (Unloading Σ acc w None))) (OPhi γ)).
    { intros acc w F Hl; apply (lexR_rs rs).
      assert (Hl' : (exists P, life fn = Loading Σ P acc w) \/ life fn = Active Σ acc w)
        by (destruct Hl as (P & [Hl|Hl]); [left; exists P; exact Hl | right; exact Hl]).
      pose proof (okinv_forced γ n fn acc w I Hn Hl') as If.
      pose proof (wf_K _ rs _ (ki_wf _ _ _ _ (proj1 (proj1 If)))) as Wf.
      apply (phi_drop_gen' rs Ok γ _ n fn T0 Wf (ScopedTerm.keffects_relife N_eq_dec Σ (tableK rs) rk γ n fn _ Hn) Hn).
      rewrite fibers_set_life, Nat.eqb_refl.
      exact (mu_drop_restart' rs Ok γ n fn acc w _ T0 Hn F Hl eq_refl). }
    cbn in Hin; destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]].
    - (* X-Begin: re-choose presence, then the keys X-Begin *)
      cbn [KeysOptional.kostep] in H; rewrite Hn in H.
      destruct (life fn) as [[z|]| | |] eqn:Hl; try discriminate.
      set (γ1 := orecomp γ n fn) in H.
      set (f1 := mkFiber Σ (ox γ fn) (fparent fn) (disposed fn) (life fn)).
      assert (Hn1 : fibers γ1 n = Some f1)
        by (unfold γ1; rewrite orecomp_eq, fibers_refiber, Nat.eqb_refl; reflexivity).
      pose proof (okinv_orecomp Onr γ n fn I Hn Hl) as I1; fold γ1 in I1.
      set (rs1 := rsP γ1).
      pose proof (rsP_ok γ1 (proj2 I1)) as Ok1.
      pose proof (proj1 I1) as T1; fold rs1 in T1.
      pose proof (ki_wf _ _ _ _ (proj1 T1)) as W1.
      assert (Ni : is_installed Σ (life fn) = false) by (rewrite Hl; reflexivity).
      assert (E1 : forall r, OPhi γ1 r = OPhi γ r).
      { intros r; rewrite <- !(kophi_rs rs); unfold γ1; rewrite orecomp_eq.
        exact (kophi_refiber rs γ n fn (ox γ fn) W Hn Hl eq_refl eq_refl eq_refl eq_refl r). }
      assert (Ee1 : expected γ1 f1 = expected γ fn).
      { unfold γ1; rewrite orecomp_eq.
        exact (expected_refiber rs γ n fn (ox γ fn) f1 fn W Hn Ni eq_refl eq_refl (ex_intro _ n Hn) eq_refl eq_refl). }
      assert (Fo1 : ofresh γ1 f1 = true).
      { unfold KeysOptional.ofresh; rewrite Ee1; cbn [Calculus.comp ox base snd].
        destruct (list_eq_dec N_eq_dec _ _) as [_|Q]; [reflexivity | contradiction Q; reflexivity]. }
      rewrite kstep_X, (kstep_K rsX rs1) in H by (intros ? ? Q; discriminate Q).
      cbn [Scoped.kstep] in H; rewrite Hn1 in H; cbn [Calculus.life Calculus.parent f1] in H; rewrite Hl in H.
      assert (Hin0 : In (@LBegin XC n) (@lifecycle_labels XC n)) by (cbn; tauto).
      destruct (fparent fn) as [q|] eqn:Hp.
      + destruct (Scoped.fresh N_eq_dec Σ (tableK rs1) γ1 f1) eqn:F; [|discriminate].
        assert (Fr : ofr rs1 γ1 f1 = true) by (unfold ofr; rewrite F, Fo1; reflexivity).
        pose proof (phi_drop_gen' rs1 Ok1 γ1 γ' n f1 T1 (W'g rs1) (keffects_core rs1 Ok1 γ1 γ' n _ f1 T1 Hin0 H Hn1) Hn1
                      (mu_drop_core' rs1 Ok1 γ1 γ' n _ f1 T1 Hin0 H Hn1 (fun _ => Fr))) as D.
        exact (klexR_ext' Rb _ _ _ E1 (lexR_rs rs1 _ _ D)).
      + destruct (Scoped.all_selected N_eq_dec Σ (tableK rs1) γ1 (base (fcomp f1))) eqn:A; [|discriminate].
        set (γ2 := Scoped.recomp N_eq_dec Σ (tableK rs1) γ1 n f1) in H.
        set (x2 := ScopedTerm.rcomp N_eq_dec Σ (tableK rs1) γ1 (fcomp f1)).
        set (f2 := mkFiber Σ x2 (fparent f1) (disposed f1) (life f1)).
        assert (Hn2 : fibers γ2 n = Some f2)
          by (unfold γ2, Scoped.recomp; rewrite fibers_refiber, Nat.eqb_refl; reflexivity).
        assert (Hl1 : life f1 = Inactive Σ None) by exact Hl.
        assert (T2 : KTInv N_eq_dec Σ (tableK rs1) Kb γ2)
          by (refine (ktinv_recomp N_eq_dec Σ (tableK rs1) Kb γ1 n f1 T1 Hn1 Hl1 _); unfold f1; cbn; first [exact Hp | reflexivity]).
        assert (Ni1 : is_installed Σ (life f1) = false) by (rewrite Hl1; reflexivity).
        assert (E2 : forall r, OPhi γ2 r = OPhi γ1 r).
        { intros r; rewrite <- !(kophi_rs rs1).
          exact (kophi_refiber rs1 γ1 n f1 x2 W1 Hn1 Hl1 eq_refl eq_refl eq_refl eq_refl r). }
        assert (Es : forall y, Scoped.select N_eq_dec Σ (tableK rs1) γ2 y = Scoped.select N_eq_dec Σ (tableK rs1) γ1 y)
          by (intros y; exact (ScopedTerm.select_refiber N_eq_dec Σ (tableK rs1) γ1 n f1 x2 (disposed f1) y Hn1 eq_refl eq_refl)).
        assert (F2 : Scoped.fresh N_eq_dec Σ (tableK rs1) γ2 f2 = true).
        { unfold Scoped.fresh, f2, x2; cbn [Calculus.comp]; unfold ScopedTerm.rcomp; cbn [base sel].
          rewrite (ScopedTerm.all_selected_ext N_eq_dec Σ (tableK rs1) γ1 γ2 _ (fun y _ => Es y)), A.
          rewrite (ScopedTerm.choose_ext N_eq_dec Σ (tableK rs1) γ1 γ2 _ (fun y _ => Es y)); cbn [andb].
          destruct (list_eq_dec (Scoped.ns_eq_dec N_eq_dec) _ _) as [_|Q]; [reflexivity | contradiction Q; reflexivity]. }
        assert (Ee2 : expected γ2 f2 = expected γ1 f1).
        { exact (expected_refiber rs1 γ1 n f1 x2 f2 f1 W1 Hn1 Ni1 eq_refl eq_refl (ex_intro _ n Hn1) eq_refl eq_refl). }
        assert (Fr : ofr rs1 γ2 f2 = true).
        { unfold ofr; rewrite F2; cbn [andb]; unfold KeysOptional.ofresh; rewrite Ee2, Ee1.
          cbn [Calculus.comp f2 x2 ScopedTerm.rcomp base f1 ox snd].
          destruct (list_eq_dec N_eq_dec _ _) as [_|Q]; [reflexivity | contradiction Q; reflexivity]. }
        pose proof (phi_drop_gen' rs1 Ok1 γ2 γ' n f2 T2 (W'g rs1) (keffects_core rs1 Ok1 γ2 γ' n _ f2 T2 Hin0 H Hn2) Hn2
                      (mu_drop_core' rs1 Ok1 γ2 γ' n _ f2 T2 Hin0 H Hn2 (fun _ => Fr))) as D.
        refine (klexR_ext' Rb _ _ _ _ (lexR_rs rs1 _ _ D)).
        intros r; rewrite E2; exact (E1 r).
    - (* X-Step *)
      cbn [KeysOptional.kostep] in H; rewrite Hn in H.
      destruct (ofresh γ fn) eqn:Fo; [|discriminate].
      rewrite Hs0 in H by (intros ? ? Q; discriminate Q).
      cbn [Scoped.kstep] in H; rewrite Hn in H.
      destruct (Scoped.fresh N_eq_dec Σ (tableK rs) γ fn) eqn:F; [|discriminate].
      refine (Core _ _ H (fun _ => _)); [cbn; tauto | unfold ofr; rewrite F, Fo; reflexivity].
    - (* X-Divert *)
      cbn [KeysOptional.kostep] in H; rewrite Hn in H.
      destruct (ofresh γ fn) eqn:Fo.
      + rewrite Hs0 in H by (intros ? ? Q; discriminate Q).
        cbn [Scoped.kstep] in H; rewrite Hn in H.
        destruct (Scoped.fresh N_eq_dec Σ (tableK rs) γ fn) eqn:F.
        { refine (Core _ _ H (Nb _ _)); first [split; discriminate | cbn; tauto]. }
        destruct (life fn) as [|P acc w| |] eqn:Hl; try discriminate; injection H as <-.
        apply Restart; [unfold ofr; rewrite F; reflexivity | exists P; left; first [exact Hl | reflexivity]].
      + destruct (life fn) as [|P acc w| |] eqn:Hl; try discriminate; injection H as <-.
        apply Restart; [unfold ofr; rewrite Fo; apply andb_false_r | exists P; left; first [exact Hl | reflexivity]].
    - (* X-Leave *)
      cbn [KeysOptional.kostep] in H; rewrite Hn in H.
      destruct (ofresh γ fn) eqn:Fo.
      + rewrite Hs0 in H by (intros ? ? Q; discriminate Q).
        cbn [Scoped.kstep] in H; rewrite Hn in H.
        destruct (Scoped.fresh N_eq_dec Σ (tableK rs) γ fn) eqn:F.
        { refine (Core _ _ H (Nb _ _)); first [split; discriminate | cbn; tauto]. }
        destruct (life fn) as [| |acc w|] eqn:Hl; try discriminate; injection H as <-.
        apply Restart; [unfold ofr; rewrite F; reflexivity | exists PDone; right; first [exact Hl | reflexivity]].
      + destruct (life fn) as [| |acc w|] eqn:Hl; try discriminate; injection H as <-.
        apply Restart; [unfold ofr; rewrite Fo; apply andb_false_r | exists PDone; right; first [exact Hl | reflexivity]].
    - cbn [KeysOptional.kostep olab] in H; rewrite Hs0 in H by (intros ? ? Q; discriminate Q);
        cbn [Scoped.kstep klab] in H; refine (Core _ _ H (Nb _ _)); first [split; discriminate | cbn; tauto].
    - cbn [KeysOptional.kostep olab] in H; rewrite Hs0 in H by (intros ? ? Q; discriminate Q);
        cbn [Scoped.kstep klab] in H; refine (Core _ _ H (Nb _ _)); first [split; discriminate | cbn; tauto].
    - cbn [KeysOptional.kostep olab] in H; rewrite Hs0 in H by (intros ? ? Q; discriminate Q);
        cbn [Scoped.kstep klab] in H; refine (Core _ _ H (Nb _ _)); first [split; discriminate | cbn; tauto].
    - cbn [KeysOptional.kostep olab] in H; rewrite Hs0 in H by (intros ? ? Q; discriminate Q);
        cbn [Scoped.kstep klab] in H; refine (Core _ _ H (Nb _ _)); first [split; discriminate | cbn; tauto].
  Qed.

  (** ** Termination *)
  Definition KOLStepRel (γ' γ : State) : Prop :=
    OKInv γ /\ exists n ℓ, In ℓ (@lifecycle_labels C n) /\ kostep γ ℓ = Some γ'.

  (** Lifecycle steps of the composition alone always terminate. *)
  Theorem kotermination (Onr : OptNotReq) (γ : State) : OKInv γ -> Acc KOLStepRel γ.
  Proof.
    assert (G : forall v, Acc (lexR Rb) v ->
                forall γ, OKInv γ -> (forall r, OPhi γ r = v r) -> Acc KOLStepRel γ).
    { intros v Hacc; induction Hacc as [v _ IH]; intros γ0 I E.
      constructor; intros γ1 [I0 (n & ℓ & Hin & H)].
      pose proof (kophi_drop Onr γ0 γ1 n ℓ I0 Hin H) as D.
      apply (IH (OPhi γ1)); [| exact (okinv_step Onr γ0 γ1 ℓ I0 H) | intros; reflexivity].
      exact (klexR_ext' Rb _ _ _ E D). }
    intros I; exact (G (OPhi γ) (lexR_wf Rb _) γ I (fun _ => eq_refl)).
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

  Theorem koquiet_settled (Onr : OptNotReq) (oSub : OSub) (γ : State) : OKInv γ -> koquiet γ -> kosettled γ.
  Proof.
    intros I Q.
    pose proof (wf_K _ rsX γ (ki_wf _ _ _ _ (proj1 (proj1 I)))) as W.
    change (WF kdec Σ (Scoped.prog' N_eq_dec Σ X') γ) in W.
    pose proof (si_K _ rsX γ (ki_si _ _ _ _ (proj1 (proj1 I)))) as S.
    pose proof (ki_pid _ _ _ _ (proj1 (proj1 I))) as PU.
    pose proof (proj2 I) as XP.
    assert (NoLoad : forall m fm P acc w, fibers γ m = Some fm ->
              life fm = Loading Σ P acc w -> False).
    { intros m fm P acc w Hm Hl.
      pose proof (Q m (LStep m) ltac:(cbn; tauto)) as E1.
      pose proof (Q m (LDivert m) ltac:(cbn; tauto)) as E2.
      cbn [KeysOptional.kostep] in E1, E2; rewrite Hm in E1, E2.
      destruct (ofresh γ fm); [|rewrite Hl in E2; discriminate].
      cbn [Scoped.kstep] in E1, E2; rewrite Hm in E1, E2.
      destruct (freshX γ fm).
      - cbn [Calculus.step] in E1, E2; rewrite Hm, Hl in E1, E2.
        destruct P; cbn [may_step] in E1; try discriminate;
          destruct (target_is kdec Σ (Scoped.prog' N_eq_dec Σ X') γ m w); discriminate.
      - rewrite Hl in E2; discriminate. }
    assert (NoLeave : forall m fm acc w, fibers γ m = Some fm ->
              life fm = Active Σ acc w -> targetX γ m = Some w /\ freshX γ fm = true /\ ofresh γ fm = true).
    { intros m fm acc w Hm Hl.
      pose proof (Q m (LLeave m) ltac:(cbn; tauto)) as E.
      cbn [KeysOptional.kostep] in E; rewrite Hm in E.
      destruct (ofresh γ fm) eqn:Fo; [|rewrite Hl in E; discriminate].
      cbn [Scoped.kstep] in E; rewrite Hm in E.
      destruct (freshX γ fm) eqn:F; [|rewrite Hl in E; discriminate].
      cbn [Calculus.step] in E; rewrite Hm, Hl in E.
      destruct (target_is kdec Σ (Scoped.prog' N_eq_dec Σ X') γ m w) eqn:Et; [|discriminate].
      apply (target_is_spec kdec Σ _) in Et; auto. }
    assert (QU : forall n, stepX γ (LUndo n) = None /\ stepX γ (LRetireChild n) = None /\
                           stepX γ (LUnloaded n) = None /\ stepX γ (LRemove n) = None).
    { intros n; repeat split;
        [exact (Q n (LUndo n) ltac:(cbn; tauto)) | exact (Q n (LRetireChild n) ltac:(cbn; tauto))
        | exact (Q n (LUnloaded n) ltac:(cbn; tauto)) | exact (Q n (LRemove n) ltac:(cbn; tauto))]. }
    (* No fiber is Unloading, by induction along ranks (downwards from [Rb]). *)
    assert (NoU : forall d n f, Rb - rk (base (fcomp f)) = d -> fibers γ n = Some f ->
              forall acc w z, life f <> Unloading Σ acc w z).
    { intros d; induction d as [d IH] using (well_founded_induction Wf_nat.lt_wf).
      intros n f Ed Hn acc w z Hl.
      destruct acc as [|u acc].
      { pose proof (proj1 (proj2 (proj2 (QU n)))) as E.
        cbn [Calculus.step] in E; rewrite Hn, Hl in E; discriminate. }
      pose proof (proj1 (QU n)) as E.
      cbn [Calculus.step] in E; rewrite Hn, Hl in E.
      assert (Blocked : forall m fm, fibers γ m = Some fm -> rk (base (fcomp f)) < rk (base (fcomp fm)) ->
                targetX γ m = None -> is_installed Σ (life fm) = true -> False).
      { intros m fm Hm HA Ht Hi.
        destruct (life fm) as [z'|P acc' w'|acc' w'|acc' w' z'] eqn:Hlm.
        - discriminate.
        - exact (NoLoad m fm P acc' w' Hm Hlm).
        - destruct (NoLeave m fm acc' w' Hm Hlm) as [Ht' _]; congruence.
        - pose proof (Hbnd (fst (base (fcomp fm)))).
          exact (IH (Rb - rk (base (fcomp fm))) ltac:(unfold rk in *; lia) m fm eq_refl Hm acc' w' z' Hlm). }
      assert (NoRelied : forall k p, In (UProv Σ k p) (u :: acc) ->
                relied Σ γ n p = true -> False).
      { intros k p Hu0 Hr.
        unfold relied in Hr; apply existsb_exists in Hr as (m & _ & Hm).
        apply andb_true_iff in Hm as [Hmn Hres].
        apply negb_true_iff, Nat.eqb_neq in Hmn.
        unfold resolves in Hres.
        destruct (fibers γ m) as [fm|] eqn:Hfm; [|discriminate].
        apply andb_true_iff in Hres as [Hinst Hex].
        apply existsb_exists in Hex as ([k' p'] & Hin' & Hp'); cbn in Hp'.
        apply Nat.eqb_eq in Hp'; subst p'.
        assert (Hu : In (UProv Σ k p) (acc_of (life f))) by (rewrite Hl; exact Hu0).
        destruct (wf_uprov _ _ _ γ W n f k p Hn Hu) as (b0 & Hb0 & Hpb0 & Hob0).
        destruct (wf_view _ _ _ γ W m fm k' p Hfm Hin') as (b1 & Hb1 & Hpb1 & _).
        assert (Hkk : k' = k) by (apply (PU k' k b1 b0 Hb1 Hb0); congruence).
        subst k'.
        assert (Hkd : In k (deps Σ (Scoped.prog' N_eq_dec Σ X' (fcomp fm)))).
        { pose proof (wf_view_keys _ _ _ γ W m fm Hfm Hinst) as Hk.
          unfold fdeps in Hk; rewrite <- Hk; apply in_map_iff; exists (k, p); auto. }
        apply (Blocked m fm Hfm); [| |exact Hinst].
        + apply (rank_K rsX rsX_ok); left; exists (snd k); split; [|exact (ScopedTerm.deps_keyof N_eq_dec Σ X' _ k Hkd)].
          destruct (wf_bind _ _ _ γ W k b0 Hb0) as (fo & Ho & _ & Hko & _).
          rewrite Hob0, Hn in Ho; injection Ho as <-.
          exact (ScopedTerm.provs_name N_eq_dec Σ X' _ k Hko).
        + apply (target_none Σ _ γ m fm k Hfm Hkd).
          unfold visible; rewrite Hb0, Hob0, Hn, Hl; reflexivity. }
      assert (Hh : held Σ γ n (u :: acc) = false).
      { destruct (held Σ γ n (u :: acc)) eqn:Hh; [|reflexivity].
        exfalso; unfold held in Hh; apply existsb_exists in Hh as (u' & Hin & Hu').
        destruct u' as [k p t g|k p|m]; try discriminate.
        exact (NoRelied k p Hin Hu'). }
      rewrite Hh in E.
      destruct u as [k p t g|k p|m]; cbn [undo_step] in E.
      - destruct (Calculus.binds Σ γ k) as [b|]; [destruct (Nat.eqb (pid Σ b) p)|]; discriminate.
      - destruct (relied Σ γ n p) eqn:Hr.
        + exact (NoRelied k p (or_introl eq_refl) Hr).
        + destruct (Calculus.binds Σ γ k) as [b|]; [destruct (Nat.eqb (pid Σ b) p)|]; discriminate.
      - destruct (fibers γ m) as [fm|] eqn:Hfm; [|discriminate].
        pose proof (proj1 (proj2 (QU n))) as E4.
        cbn [Calculus.step] in E4; rewrite Hn, Hl, Hfm, Hh in E4; cbn [orb] in E4.
        destruct (disposed fm) eqn:Hd; [|discriminate].
        assert (HA : rk (base (fcomp f)) < rk (base (fcomp fm))).
        { unfold rk; apply Hrank; right.
          apply (XP n f m fm Hn); [rewrite Hl; left; reflexivity | exact Hfm]. }
        destruct (is_installed Σ (life fm)) eqn:Hi.
        + apply (Blocked m fm Hfm HA); [|exact Hi].
          unfold Calculus.target; rewrite Hfm, Hd; reflexivity.
        + destruct (life fm) as [z'| | |] eqn:Hlm; try discriminate.
          pose proof (proj2 (proj2 (proj2 (QU m)))) as E5.
          cbn [Calculus.step] in E5; rewrite Hfm, Hlm, Hd in E5.
          rewrite (has_child_inactive _ _ _ γ m fm W Hfm) in E5 by (rewrite Hlm; reflexivity).
          discriminate. }
    intros n f Hn; unfold kosettled_fiber.
    assert (Hdisp : (exists z, life f = Inactive Σ z) -> disposed f = false).
    { intros [z Hl]; destruct (disposed f) eqn:Hd; [|reflexivity].
      pose proof (proj2 (proj2 (proj2 (QU n)))) as E.
      cbn [Calculus.step] in E; rewrite Hn, Hl, Hd in E.
      rewrite (has_child_inactive _ _ _ γ n f W Hn) in E by (rewrite Hl; reflexivity).
      discriminate. }
    destruct (life f) as [[e|]|P acc w|acc w|acc w z] eqn:Hl.
    - exact (Hdisp (ex_intro _ _ eq_refl)).
    - split; [exact (Hdisp (ex_intro _ _ eq_refl))|].
      pose proof (Q n (LBegin n) ltac:(cbn; tauto)) as E.
      cbn [KeysOptional.kostep] in E; rewrite Hn, Hl in E.
      set (γ1 := orecomp γ n f) in E.
      set (f1 := mkFiber Σ (ox γ f) (fparent f) (disposed f) (life f)).
      assert (Hn1 : fibers γ1 n = Some f1)
        by (unfold γ1; rewrite orecomp_eq, fibers_refiber, Nat.eqb_refl; reflexivity).
      assert (Hl1 : life f1 = Inactive Σ None) by exact Hl.
      rewrite <- (bt_orecomp γ n f Hn); fold γ1.
      cbn [Scoped.kstep] in E; rewrite Hn1 in E; cbn [Calculus.life Calculus.parent f1] in E; rewrite Hl in E.
      destruct (fparent f) as [q|] eqn:Hp.
      { (* a child: its parent is Active and current, so it is current too *)
        destruct (wf_parent _ _ _ _ W n f q Hn Hp) as (fq & Hq & Iq & Hu).
        assert (Fq : freshX γ fq = true /\ ofresh γ fq = true).
        { destruct (life fq) as [zq|Pq accq wq|accq wq|accq wq zq] eqn:Lq; try discriminate Iq.
          - exfalso; exact (NoLoad q fq Pq accq wq Hq Lq).
          - exact (proj2 (NoLeave q fq accq wq Hq Lq)).
          - exfalso; exact (NoU _ q fq eq_refl Hq accq wq zq Lq). }
        assert (Hqn : q <> n) by (intros ->; rewrite Hn in Hq; injection Hq as <-; rewrite Hl in Iq; discriminate).
        assert (Hq1 : fibers γ1 q = Some fq)
          by (unfold γ1; rewrite orecomp_eq, fibers_refiber, (proj2 (Nat.eqb_neq q n) Hqn); exact Hq).
        pose proof (si_orecomp Onr rsX γ n f W S Hn Hl) as S1; fold γ1 in S1.
        assert (Hp1 : fparent f1 = Some q) by (unfold f1; cbn; first [exact Hp | reflexivity]).
        pose proof (si_child _ _ _ γ1 S1 n f1 q fq Hn1 Hp1 Hq1) as Ei.
        assert (Fq1 : freshX γ1 fq = true).
        { rewrite (ScopedTerm.fresh_ext N_eq_dec Σ X' γ γ1 fq fq eq_refl); [exact (proj1 Fq)|].
          intros y _; unfold γ1; rewrite orecomp_eq; exact (select_refiber' rsX γ n f (ox γ f) (disposed f) y Hn eq_refl eq_refl). }
        assert (Esq : sel (fcomp fq) = chooseX γ (base (fcomp fq))).
        { pose proof (proj1 Fq) as F; unfold Scoped.fresh in F; apply andb_true_iff in F as [_ F].
          destruct (list_eq_dec _ _ _) as [E'|]; [exact E' | discriminate]. }
        assert (Hsub : forall y, In y (globalsX (base (fcomp f1))) -> In y (globalsX (base (fcomp fq)))).
        { intros y Hy; unfold f1, ox in Hy; cbn [Calculus.comp base] in Hy.
          change (globalsX (fst (base (fcomp f)), expected γ f)) with
            (Scoped.globals Σ (tableK rsX) (fst (base (fcomp f)), expected γ f)) in Hy.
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
            rewrite <- (map_fst_choose γ), <- Esq; exact (assoc_in_fst _ _ _ Ha). }
        pose proof (child_fresh' γ1 f1 fq Ei Hsub Fq1) as Ff.
        rewrite Ff in E; cbn [Calculus.step] in E; rewrite Hn1, Hl1 in E.
        rewrite (ScopedTerm.bt_fresh N_eq_dec Σ X' γ1 n f1 Hn1 Ff).
        destruct (targetX γ1 n); [discriminate | reflexivity]. }
      destruct (Scoped.all_selected N_eq_dec Σ X' γ1 (base (fcomp f1))) eqn:A.
      + rewrite <- (ScopedTerm.bt_recomp N_eq_dec Σ X' γ1 n f1 Hn1 A).
        cbn [Calculus.step] in E.
        unfold Scoped.recomp in E at 1; rewrite fibers_refiber, Nat.eqb_refl in E.
        cbn [Calculus.life] in E; rewrite Hl1 in E.
        destruct (targetX (Scoped.recomp N_eq_dec Σ X' γ1 n f1) n); [discriminate | reflexivity].
      + unfold ScopedTerm.bt; rewrite Hn1, A; destruct (disposed f1); reflexivity.
    - exfalso; exact (NoLoad n f P acc w Hn Hl).
    - destruct (NoLeave n f acc w Hn Hl) as (Ht & F & Fo); split; [exact Ht|].
      unfold ofr; change (Scoped.fresh N_eq_dec Σ (tableK rsX) γ f) with (freshX γ f); rewrite F, Fo; reflexivity.
    - exact (NoU _ n f eq_refl Hn acc w z Hl).
  Qed.

  Corollary koquiet_settled_reachable (Onr : OptNotReq) (oSub : OSub) (γ : State) :
    KOReachable N_eq_dec Σ oprog γ -> koquiet γ -> kosettled γ.
  Proof. intros R; exact (koquiet_settled Onr oSub γ (okinv_reachable Onr γ R)). Qed.
End KeysOptionalLive.
