(** * Extension 1: termination with optional dependencies

    Extended lifecycle steps alone cannot go on for ever, from any state
    satisfying the invariant [XTInv], in particular from any state an
    extended execution reaches ([xtermination_reachable]). No bound on the
    programs and no restriction on children is needed.

    The extension is an instance of [Ext/Reselect.v]: the choice is the
    presence of the optional keys ([fresh]), [X-Begin] re-chooses it
    ([recomp]), and the target a fiber would have after re-choosing is
    [bt]. What is particular to optional dependencies is stability: a step
    of [n] changes neither the visibility of a key a fiber of rank at most
    that of [n] depends on, required or optional, nor its presence
    ([vis_stable], [present_stable]), because the rank rises along optional
    edges too.

    The core's [lstep_effects_w] and [tinvw_step] are reused through the
    table [OptProgress.progG], which satisfies the core's [Inv2] where
    [prog'] may not (a child's presence may have been re-chosen). *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress Termination.
From Cordis Require Import Ext.Optional Ext.OptProgress Ext.Reselect.
Import ListNotations.

Section OptTermination.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Context (xprog : C -> @XComponent K Σ C).

  Local Notation CC := (@Optional.C' K C).
  Local Notation State := (@State K Σ CC).
  Local Notation Fiber := (@Fiber K Σ CC).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (Calculus.next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation fparent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation owner := (owner Σ).
  Local Notation prog' := (prog' K_eq_dec Σ xprog).
  Local Notation step := (step K_eq_dec Σ prog').
  Local Notation xstep := (xstep K_eq_dec Σ xprog).
  Local Notation recomp := (recomp Σ xprog).
  Local Notation present := (present Σ xprog).
  Local Notation fresh := (fresh K_eq_dec Σ xprog).
  Local Notation target := (target Σ prog').
  Local Notation WF := (WF K_eq_dec Σ prog').
  Local Notation xdeps c := (xdeps Σ (xprog c)).
  Local Notation xopt c := (xopt Σ (xprog c)).
  Local Notation progG := (progG K_eq_dec Σ C_eq_dec xprog).
  Local Notation kids := (OptProgress.kids K_eq_dec Σ C_eq_dec).

  (** ** The invariant *)
  Definition XTInv (γ : State) : Prop := XInv K_eq_dec Σ xprog γ /\ SpawnOwn Σ γ.

  Lemma xtinv_init : XTInv (@init K Σ CC).
  Proof. split; [exact (xinv_init K_eq_dec Σ xprog)|]. intros x f m fm H; discriminate. Qed.

  Lemma tg (γ : State) : XTInv γ -> TInvW K_eq_dec Σ (progG γ) γ.
  Proof.
    intros [[W P U X] SO].
    exact (Build_TInvW _ _ _ _ (wf_G K_eq_dec Σ C_eq_dec xprog γ γ W)
             (prov_G K_eq_dec Σ C_eq_dec xprog γ γ P) (inv2_G K_eq_dec Σ C_eq_dec xprog γ W U) SO).
  Qed.

  Lemma xtinv_recomp (γ : State) n f :
    XTInv γ -> fibers γ n = Some f -> is_installed Σ (life f) = false -> XTInv (recomp γ n f).
  Proof.
    intros [XI SO] Hn Hi; split; [exact (xinv_recomp K_eq_dec Σ xprog γ n f XI Hn Hi)|].
    assert (Hb : forall m fm, fibers (recomp γ n f) m = Some fm ->
                 exists fm0, fibers γ m = Some fm0 /\ life fm = life fm0 /\ fparent fm = fparent fm0).
    { intros m fm H; rewrite fibers_recomp in H.
      destruct (Nat.eqb_spec m n) as [->|]; [injection H as <-; exists f; auto | exists fm; auto]. }
    intros x fx m fm Hx Hu Hm.
    destruct (Hb x fx Hx) as (fx0 & Hx0 & Elx & _), (Hb m fm Hm) as (fm0 & Hm0 & _ & Ep).
    rewrite Elx in Hu; rewrite Ep; exact (SO x fx0 m fm0 Hx0 Hu Hm0).
  Qed.

  Lemma xtinv_core (γ γ' : State) ℓ : XTInv γ -> step γ ℓ = Some γ' -> SpawnOwn Σ γ'.
  Proof.
    intros X H.
    exact (tw_so _ _ _ _ (tinvw_step K_eq_dec Σ (progG γ) γ γ' ℓ (tg γ X)
                            (step_G_any K_eq_dec Σ C_eq_dec xprog γ γ γ' ℓ H))).
  Qed.

  Theorem xtinv_step (γ γ' : State) ℓ : XTInv γ -> xstep γ ℓ = Some γ' -> XTInv γ'.
  Proof.
    intros X H; split; [exact (xinv_step K_eq_dec Σ C_eq_dec xprog γ γ' ℓ (proj1 X) H)|].
    destruct (xstep_core K_eq_dec Σ xprog γ γ' ℓ H) as [St|[(m & f & _ & Hm & Hl & St)|(m & St)]].
    - exact (xtinv_core γ γ' _ X St).
    - assert (Hi : is_installed Σ (life f) = false) by (rewrite Hl; reflexivity).
      exact (xtinv_core _ γ' _ (xtinv_recomp γ m f X Hm Hi) St).
    - exact (xtinv_core γ γ' _ X St).
  Qed.

  Corollary xtinv_reachable (γ : State) : XReachable K_eq_dec Σ xprog γ -> XTInv γ.
  Proof.
    intros [ls H].
    assert (G : forall γ0, XTInv γ0 -> xrun K_eq_dec Σ xprog γ0 ls = Some γ -> XTInv γ).
    { clear H; induction ls as [|ℓ ls IH]; cbn; intros γ0 I0 H0.
      - injection H0 as <-; exact I0.
      - destruct (xstep γ0 ℓ) as [γ1|] eqn:Hs; [|discriminate].
        exact (IH γ1 (xtinv_step γ0 γ1 ℓ I0 Hs) H0). }
    exact (G _ xtinv_init H).
  Qed.

  (** ** Hypotheses: a bounded rank rising along [XAbove] *)
  Variable xrank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c c', XAbove Σ xprog c c' -> xrank c < xrank c'.
  Hypothesis Hbnd : forall c, xrank c <= Rb.

  Local Notation frank f := (xrank (fst (fcomp f))).
  Local Notation rank' := (fun x : CC => xrank (fst x)).
  Local Notation XEffects := (REffects K_eq_dec Σ prog' rank').

  Lemma HrG (γ : State) : XTInv γ -> forall x y, Above Σ (progG γ) x y -> rank' x < rank' y.
  Proof. intros [[_ _ _ XP] _] x y HA; exact (above_G K_eq_dec Σ C_eq_dec xprog xrank Hrank γ x y XP HA). Qed.

  (** ** Ranks *)
  Lemma child_rank_x (γ : State) n fn x fx :
    XTInv γ -> fibers γ n = Some fn -> In (USpawn Σ x) (acc_of (life fn)) ->
    fibers γ x = Some fx -> frank fn < frank fx.
  Proof.
    intros [[_ _ _ XP] _] Hn Hin Hx; apply Hrank; right; exact (XP n fn x fx Hn Hin Hx).
  Qed.

  Lemma lower_same_x (γ γ' : State) n fn x fx :
    XTInv γ -> XEffects γ γ' n fn -> fibers γ n = Some fn ->
    x <> n -> fibers γ x = Some fx -> frank fx <= frank fn -> fibers γ' x = Some fx.
  Proof.
    intros I [E1 _] Hn Hxn Hx Hr.
    destruct (E1 x fx Hxn Hx) as [H|[_ Hin]]; [exact H|].
    pose proof (child_rank_x γ n fn x fx I Hn Hin Hx); lia.
  Qed.

  (** Keys a component reads: its required and optional dependencies. *)
  Definition KeyOf (c : C) (k : K) : Prop := In k (xdeps c) \/ In k (xopt c).

  Lemma prov_rank_x (fo : Fiber) c k :
    kmem K_eq_dec k (fprovs Σ prog' fo) = true -> KeyOf c k -> frank fo < xrank c.
  Proof.
    intros Hk Hc; apply Hrank; left; exists k; split; [|exact Hc].
    exact (kmem_In K_eq_dec k _ Hk).
  Qed.

  Lemma vis_stable (γ γ' : State) n fn c k :
    XTInv γ -> XEffects γ γ' n fn -> fibers γ n = Some fn ->
    KeyOf c k -> xrank c <= frank fn -> visible Σ γ' k = visible Σ γ k.
  Proof.
    intros I EF Hn Hk Hr.
    pose proof EF as (_ & _ & _ & _ & EB).
    pose proof (xi_wf _ _ _ _ (proj1 I)) as W.
    assert (Owner : forall b, binds γ k = Some b -> fibers γ' (owner b) = fibers γ (owner b)).
    { intros b Hb.
      destruct (wf_bind K_eq_dec Σ prog' γ W k b Hb) as (fo & Ho & _ & Hko & _).
      pose proof (prov_rank_x fo c k Hko Hk) as Hlt.
      assert (Hon : owner b <> n).
      { intros Heq; rewrite Heq, Hn in Ho; injection Ho as <-; lia. }
      rewrite Ho; exact (lower_same_x γ γ' n fn (owner b) fo I EF Hn Hon Ho ltac:(lia)). }
    destruct (EB k) as [Eq|[(b & b' & Hb & Hb' & Hp & Ho)|Hkm]].
    - unfold visible; rewrite Eq.
      destruct (binds γ k) as [b|] eqn:Hb; [|reflexivity].
      rewrite (Owner b eq_refl); reflexivity.
    - unfold visible; rewrite Hb, Hb', Ho, Hp, (Owner b Hb); reflexivity.
    - pose proof (prov_rank_x fn c k Hkm Hk); lia.
  Qed.

  Lemma present_stable (γ γ' : State) n fn c :
    XTInv γ -> XEffects γ γ' n fn -> fibers γ n = Some fn -> xrank c <= frank fn ->
    present γ' c = present γ c.
  Proof.
    intros I EF Hn Hr; unfold Optional.present; apply filter_ext_in; intros k Hk.
    unfold is_visible; rewrite (vis_stable γ γ' n fn c k I EF Hn (or_intror Hk) Hr); reflexivity.
  Qed.

  Lemma resolve_stable_x (γ γ' : State) n fn c ks :
    XTInv γ -> XEffects γ γ' n fn -> fibers γ n = Some fn -> xrank c <= frank fn ->
    (forall k, In k ks -> KeyOf c k) -> resolve Σ γ' ks = resolve Σ γ ks.
  Proof.
    intros I EF Hn Hr; induction ks as [|k ks IH]; intros Hks; cbn; [reflexivity|].
    rewrite (vis_stable γ γ' n fn c k I EF Hn (Hks k (or_introl eq_refl)) Hr).
    rewrite IH; [reflexivity|]; intros k' Hk'; apply Hks; right; exact Hk'.
  Qed.

  Lemma deps_keyof (x : CC) k : In k (deps Σ (prog' x)) -> KeyOf (fst x) k.
  Proof.
    unfold Optional.prog'; cbn [deps]; intros H; apply in_app_or in H as [H|H]; [left; exact H|].
    right; apply filter_In in H as [_ H].
    unfold kmem, keqb in H; apply existsb_exists in H as (k' & Hk' & E).
    destruct (K_eq_dec k k') as [->|]; [exact Hk' | discriminate].
  Qed.

  (** ** What re-choosing presence would give as a target *)
  Definition bt (γ : State) (n : nat) : option (@View K) :=
    match fibers γ n with
    | Some f => if disposed f then None
                else resolve Σ γ (deps Σ (prog' (fst (fcomp f), present γ (fst (fcomp f)))))
    | None => None
    end.

  Lemma bt_recomp (γ : State) n f :
    fibers γ n = Some f -> target (recomp γ n f) n = bt γ n.
  Proof.
    intros Hn; unfold Calculus.target, bt; rewrite fibers_recomp, Nat.eqb_refl, Hn; cbn.
    destruct (disposed f); [reflexivity|].
    apply resolve_ext; intros k; exact (visible_recomp Σ xprog γ n f k Hn).
  Qed.

  Lemma bt_fresh (γ : State) n f : fibers γ n = Some f -> fresh γ f = true -> bt γ n = target γ n.
  Proof.
    intros Hn Hf; unfold bt, Calculus.target; rewrite Hn.
    unfold Optional.fresh in Hf.
    destruct (list_eq_dec K_eq_dec (present γ (fst (fcomp f))) (snd (fcomp f))) as [E|]; [|discriminate].
    rewrite E, <- surjective_pairing; reflexivity.
  Qed.

  (** Stability for a fiber of rank at most that of [n]. *)
  Lemma stable_fiber (γ γ' : State) n fn m fm fm' :
    XTInv γ -> WF γ' -> XEffects γ γ' n fn -> fibers γ n = Some fn ->
    fibers γ m = Some fm -> fibers γ' m = Some fm' ->
    fcomp fm' = fcomp fm -> disposed fm' = disposed fm -> frank fm <= frank fn ->
    bt γ' m = bt γ m /\ fresh γ' fm' = fresh γ fm.
  Proof.
    intros I _ EF Hn Hm Hm' Hc Hd Hr.
    pose proof (present_stable γ γ' n fn (fst (fcomp fm)) I EF Hn Hr) as Ep.
    split.
    - unfold bt; rewrite Hm, Hm', Hd, Hc, Ep.
      destruct (disposed fm); [reflexivity|].
      apply (resolve_stable_x γ γ' n fn (fst (fcomp fm))); auto; intros k Hk; exact (deps_keyof _ k Hk).
    - unfold Optional.fresh; rewrite Hc, Ep; reflexivity.
  Qed.

  (** ** [X-Begin]: re-choosing an Inactive fiber's presence *)
  Local Notation bprep := (fun (γ : State) (n : nat) (f : Fiber) => Some (recomp γ n f)).

  Lemma prep_recomp (γ γ1 : State) n f :
    XTInv γ -> fibers γ n = Some f -> life f = Inactive Σ None -> bprep γ n f = Some γ1 ->
    XTInv γ1 /\ next γ1 = next γ /\ binds γ1 = binds γ /\
    (forall m, m <> n -> fibers γ1 m = fibers γ m) /\
    (exists f1, fibers γ1 n = Some f1 /\ life f1 = life f /\ disposed f1 = disposed f /\
                frank f1 = frank f /\ fresh γ1 f1 = true /\ bt γ1 n = bt γ n) /\
    (forall m fm, m <> n -> fibers γ m = Some fm -> bt γ1 m = bt γ m /\ fresh γ1 fm = fresh γ fm).
  Proof.
    intros I Hn Hl E; injection E as <-.
    assert (Hv : forall k, visible Σ (recomp γ n f) k = visible Σ γ k)
      by (intros k; exact (visible_recomp Σ xprog γ n f k Hn)).
    assert (Hp : forall c, present (recomp γ n f) c = present γ c)
      by (intros c; unfold Optional.present; apply filter_ext; intros k; unfold is_visible; rewrite Hv; reflexivity).
    assert (Hr : forall ks, resolve Σ (recomp γ n f) ks = resolve Σ γ ks)
      by (intros ks; apply resolve_ext; exact Hv).
    split; [apply xtinv_recomp; auto; rewrite Hl; reflexivity|].
    split; [reflexivity|]; split; [reflexivity|].
    split; [intros m Hmn; rewrite fibers_recomp, (proj2 (Nat.eqb_neq m n) Hmn); reflexivity|].
    split.
    - eexists; split; [rewrite fibers_recomp, Nat.eqb_refl; reflexivity|].
      cbn [life Calculus.disposed Calculus.comp fst snd].
      split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split.
      + unfold Optional.fresh; cbn [Calculus.comp fst snd]; rewrite Hp.
        destruct (list_eq_dec K_eq_dec _ _) as [_|N]; [reflexivity | contradiction N; reflexivity].
      + unfold bt; rewrite fibers_recomp, Nat.eqb_refl, Hn; cbn; rewrite Hp, Hr; reflexivity.
    - intros m fm Hmn Hm; split.
      + unfold bt; rewrite fibers_recomp, (proj2 (Nat.eqb_neq m n) Hmn), Hm, Hp, Hr; reflexivity.
      + unfold Optional.fresh; rewrite Hp; reflexivity.
  Qed.

  (** ** Extended lifecycle steps are re-selection steps *)
  Lemma xlab_lc n (ℓ : @Calculus.Label C) :
    In ℓ (@lifecycle_labels C n) -> In (@xlab K C ℓ) (@lifecycle_labels CC n).
  Proof.
    cbn; intros Hin; destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]; cbn; tauto.
  Qed.

  Lemma xstep_rl (γ : State) n ℓ :
    In ℓ (@lifecycle_labels C n) -> xstep γ ℓ = rlstep K_eq_dec Σ prog' fresh bprep γ (xlab ℓ).
  Proof.
    cbn; intros Hin; destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]; reflexivity.
  Qed.

  Lemma lc_xlab n (ℓ : @Calculus.Label CC) :
    In ℓ (@lifecycle_labels CC n) -> exists ℓ0, In ℓ0 (@lifecycle_labels C n) /\ ℓ = xlab ℓ0.
  Proof.
    cbn; intros Hin; destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];
      [exists (LBegin n)|exists (LStep n)|exists (LDivert n)|exists (LLeave n)
      |exists (LUndo n)|exists (LRetireChild n)|exists (LUnloaded n)|exists (LRemove n)];
      cbn; tauto.
  Qed.

  Lemma xtinv_rl (γ γ' : State) n ℓ :
    XTInv γ -> In ℓ (@lifecycle_labels CC n) ->
    rlstep K_eq_dec Σ prog' fresh bprep γ ℓ = Some γ' -> XTInv γ'.
  Proof.
    intros I Hin H; destruct (lc_xlab n ℓ Hin) as (ℓ0 & Hin0 & ->).
    rewrite <- (xstep_rl γ n ℓ0 Hin0) in H; exact (xtinv_step γ γ' ℓ0 I H).
  Qed.

  Local Notation RS := (RLStepRel K_eq_dec Σ prog' fresh bprep XTInv).

  Lemma xls_rs (γ γ' : State) n ℓ :
    XTInv γ -> In ℓ (@lifecycle_labels C n) -> xstep γ ℓ = Some γ' -> RS γ' γ.
  Proof.
    intros I Hin H; split; [exact I|].
    exists n, (xlab ℓ); split; [exact (xlab_lc n ℓ Hin)|].
    rewrite <- (xstep_rl γ n ℓ Hin); exact H.
  Qed.

  Theorem xrs_acc (γ : State) : XTInv γ -> Acc RS γ.
  Proof.
    exact (rtermination K_eq_dec Σ prog' kids fresh bprep bt XTInv rank' Rb
             (fun x => Hbnd (fst x)) tg HrG
             (fun γ γ' n fn m fm fm' I W' EF Hn Hm Hm' Hc Hd _ Hr => stable_fiber γ γ' n fn m fm fm' I W' EF Hn Hm Hm' Hc Hd Hr)
             (fun γ n f _ => bt_fresh γ n f) prep_recomp xtinv_rl γ).
  Qed.

  (** ** Termination *)
  Definition XLStepRel (γ' γ : State) : Prop :=
    XTInv γ /\ exists n ℓ, In ℓ (@lifecycle_labels C n) /\ xstep γ ℓ = Some γ'.

  (** Extended lifecycle steps alone always terminate. *)
  Theorem xtermination (γ : State) : XTInv γ -> Acc XLStepRel γ.
  Proof.
    intros I.
    assert (G : forall x, Acc RS x -> Acc XLStepRel x).
    { intros x Hx; induction Hx as [x _ IHx]; constructor; intros y (Iy & n & ℓ & Hin & H).
      apply IHx; exact (xls_rs x y n ℓ Iy Hin H). }
    exact (G γ (xrs_acc γ I)).
  Qed.

  (** There is no infinite sequence of extended lifecycle steps. *)
  Corollary xno_infinite_run (γ : State) :
    XTInv γ ->
    ~ exists g : nat -> State, g 0 = γ /\
        forall i, exists n ℓ, In ℓ (@lifecycle_labels C n) /\ xstep (g i) ℓ = Some (g (S i)).
  Proof.
    intros I (g & G0 & Gs).
    assert (Inv : forall i, XTInv (g i)).
    { induction i as [|i IH]; [rewrite G0; exact I|].
      destruct (Gs i) as (n & ℓ & _ & H); exact (xtinv_step _ _ ℓ IH H). }
    assert (A : forall x, Acc XLStepRel x -> forall i, g i = x -> False).
    { intros x Hx; induction Hx as [x _ IHx]; intros i Ei.
      refine (IHx (g (S i)) _ (S i) eq_refl).
      rewrite <- Ei; split; [exact (Inv i) | exact (Gs i)]. }
    exact (A γ (xtermination γ I) 0 G0).
  Qed.

  (** From the initial state, after any extended execution (orchestration,
      reactions and lifecycle steps in any order). *)
  Corollary xtermination_reachable (γ : State) :
    XReachable K_eq_dec Σ xprog γ -> Acc XLStepRel γ.
  Proof. intros R; exact (xtermination γ (xtinv_reachable γ R)). Qed.

  (** No infinite sequence of extended lifecycle steps from [γ], with no
      invariant attached (unlike [Acc XLStepRel γ]). *)
  Definition XNoInfiniteRun (γ : State) : Prop :=
    ~ exists g : nat -> State, g 0 = γ /\
        forall i, exists n ℓ, In ℓ (@lifecycle_labels C n) /\ xstep (g i) ℓ = Some (g (S i)).

  Corollary xno_infinite_run_reachable (γ : State) :
    XReachable K_eq_dec Σ xprog γ -> XNoInfiniteRun γ.
  Proof. intros R; exact (xno_infinite_run γ (xtinv_reachable γ R)). Qed.
End OptTermination.
