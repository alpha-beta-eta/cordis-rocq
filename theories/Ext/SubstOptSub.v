(** * Substitutability for optional dependencies: only [S ⊆ xopt]
      (Ext/SubstOptional.v, continued)

    [SubstOptional.XCompS] relates the variants [xbody _ (∈ S)] of two rows
    for every list [S]. An execution only builds fibers whose [S] is [[]]
    or the present optional keys, a sublist of [xopt]. Here the variants
    need to be related only for [S ⊆ xopt] ([XCompSub]).

    - [xcomps_sub]: when each variant reads only the optional keys of its
      row ([XLocal]: two presence tests that agree on [xopt] give the same
      program), [XCompSub] gives [XCompS], so [SubstOptional.xsubst] and
      the rest apply, [SubstOptional.xstep_sim] included.
    - Without [XLocal], [XCompSub] still suffices for the theorems about
      executions from [init]: [xsubst_sub], [xsubst_quiet_sub] (the
      counterparts of [SubstOptional.xsubst] and [xsubst_quiet]), and the
      other direction [xsubst_back_sub], [xsubst_quiet_back_sub].
      [xcomps_compsub]: [XCompS] implies [XCompSub], so these generalize
      the theorems of [SubstOptional.v]. [SubstOptional.xstep_sim] itself
      still needs [XCompS] here: it starts from any pair of related
      states, whose fibers may carry any [S].

    The second part does not touch the simulation. It normalizes each row
    ([xnorm]): the normalized variant at [T] is the original variant at
    the presence [filter T xopt], so every variant of the normalized row
    is an original variant at some [S ⊆ xopt], and normalized related rows
    satisfy [XCompS] for every [S] ([xcomps_norm]). The normalized table
    agrees with the original on every pair [(c, S)] with
    [S = filter (∈ S) xopt] ([Norm]); every fiber an execution builds
    carries such a pair ([Norm] is closed under spawns and reactions, and
    [X-Begin] chooses [present], a filter of [xopt]), so by
    [CatalogExtension] the extended steps of the two tables coincide
    along every execution ([xstep_norm], [xrun_norm]). The relation [Rel]
    reads a table only through [deps] and [provs], which normalization
    keeps ([rel_norm]). No axioms. *)

From Stdlib Require Import List PeanoNat Bool.
From Cordis Require Import Prelude Service Calculus Progress SubstSkip CatalogExtension.
From Cordis Require Optional OptProgress Ext.SubstOptional.
Import ListNotations.

Section SubstOptSub.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type}.
  Context (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop) (G : K -> bool).

  Local Notation XComponent := (@Optional.XComponent K Σ C).
  Local Notation kmem := (kmem K_eq_dec).
  Local Notation xdeps := (Optional.xdeps Σ).
  Local Notation xopt := (Optional.xopt Σ).
  Local Notation xprovs := (Optional.xprovs Σ).
  Local Notation xreacts := (Optional.xreacts Σ).
  Local Notation xbody := (Optional.xbody Σ).

  (** A row's variants read only its optional keys. *)
  Definition XLocal (x : XComponent) : Prop :=
    forall T T' : K -> bool, (forall k, In k (xopt x) -> T k = T' k) -> xbody x T = xbody x T'.

  (** [XCompS] with the variants related only for [S ⊆ xopt]. *)
  Definition XCompSub (x1 x2 : XComponent) : Prop :=
    xdeps x1 = xdeps x2 /\ xopt x1 = xopt x2 /\ xprovs x1 = xprovs x2 /\ xreacts x1 = xreacts x2 /\
    (forall S, incl S (xopt x1) ->
       ProgS Σ R O G (xdeps x1 ++ filter (fun k => kmem k (xopt x1)) S)
         (xprovs x1) (fun _ => False) (fun _ => False)
         (xbody x1 (fun k => kmem k S)) (xbody x2 (fun k => kmem k S))) /\
    (forall k, In k (xdeps x1) -> G k = false) /\
    (forall k, In k (xopt x1) -> G k = false).

  Lemma kmem_filter (p : K -> bool) k S : p k = true -> kmem k (filter p S) = kmem k S.
  Proof.
    intros Hp; unfold Calculus.kmem; induction S as [|x S IH]; cbn [filter existsb]; [reflexivity|].
    destruct (p x) eqn:Hx; cbn [existsb]; rewrite IH; [reflexivity|].
    unfold keqb; destruct (K_eq_dec k x) as [->|]; [congruence | reflexivity].
  Qed.

  Lemma filter_idem (p : K -> bool) (S : list K) : filter p (filter p S) = filter p S.
  Proof.
    induction S as [|x S IH]; cbn; [reflexivity|].
    destruct (p x) eqn:Hx; cbn; [rewrite Hx, IH | exact IH]; reflexivity.
  Qed.

  Lemma kmem_true k ks : In k ks -> kmem k ks = true.
  Proof.
    intros H; unfold Calculus.kmem; apply existsb_exists; exists k; split; [exact H|].
    unfold keqb; destruct (K_eq_dec k k); [reflexivity | contradiction].
  Qed.

  Lemma kmem_in k ks : kmem k ks = true -> In k ks.
  Proof.
    unfold Calculus.kmem; intros E; apply existsb_exists in E as (x & Hx & E).
    unfold keqb in E; destruct (K_eq_dec k x) as [->|]; [exact Hx | discriminate].
  Qed.

  Theorem xcomps_sub x1 x2 :
    XLocal x1 -> XLocal x2 -> XCompSub x1 x2 -> SubstOptional.XCompS K_eq_dec Σ R O G x1 x2.
  Proof.
    intros L1 L2 (Hd & Ho & Hp & Hr & Hb & Hg & Hgo).
    split; [exact Hd|]; split; [exact Ho|]; split; [exact Hp|]; split; [exact Hr|].
    split; [|split; [exact Hg | exact Hgo]].
    intros S.
    set (p := fun k => kmem k (xopt x1)).
    set (S' := filter p S).
    assert (Hin : incl S' (xopt x1)).
    { intros k Hk; apply filter_In in Hk as [_ Hk]; exact (kmem_in k _ Hk). }
    assert (Ag : forall k, In k (xopt x1) -> kmem k S = kmem k S').
    { intros k Hk; symmetry; apply kmem_filter; exact (kmem_true k _ Hk). }
    rewrite (L1 (fun k => kmem k S) (fun k => kmem k S') Ag).
    rewrite (L2 (fun k => kmem k S) (fun k => kmem k S') ltac:(rewrite <- Ho; exact Ag)).
    pose proof (Hb S' Hin) as HB; unfold S' in *; rewrite filter_idem in HB; exact HB.
  Qed.
End SubstOptSub.

Section Norm.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type}.

  Local Notation XComponent := (@Optional.XComponent K Σ C).
  Local Notation C' := (@Optional.C' K C).
  Local Notation State := (@State K Σ C').
  Local Notation kmem := (kmem K_eq_dec).
  Local Notation xopt := (Optional.xopt Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).

  (** The variant at [T] is the original variant at [filter T xopt]. *)
  Definition xnorm (x : XComponent) : XComponent :=
    @Optional.mkX K Σ C (Optional.xdeps Σ x) (xopt x) (Optional.xprovs Σ x)
      (fun T => Optional.xbody Σ x (fun k => kmem k (filter T (xopt x))))
      (Optional.xreacts Σ x).

  Lemma kmem_nil k : kmem k [] = false.
  Proof. reflexivity. Qed.

  Lemma filter_nil_mem (l : list K) : filter (fun k => kmem k []) l = [].
  Proof. induction l as [|a l IH]; [reflexivity|]; cbn [filter]; rewrite kmem_nil; exact IH. Qed.

  Lemma filter_mem_filter (p : K -> bool) (l : list K) :
    filter (fun k => kmem k (filter p l)) l = filter p l.
  Proof.
    apply filter_ext_in; intros a Ha.
    destruct (p a) eqn:Hp.
    - apply kmem_true; apply filter_In; auto.
    - destruct (kmem a (filter p l)) eqn:Hm; [|reflexivity].
      apply kmem_in, filter_In in Hm as [_ Hm]; congruence.
  Qed.

  Context (xprog : C -> XComponent).

  Definition xprogN (c : C) : XComponent := xnorm (xprog c).

  Local Notation P := (Optional.prog' K_eq_dec Σ xprog).
  Local Notation PN := (Optional.prog' K_eq_dec Σ xprogN).
  Local Notation xstep := (Optional.xstep K_eq_dec Σ xprog).
  Local Notation xstepN := (Optional.xstep K_eq_dec Σ xprogN).
  Local Notation xrun := (Optional.xrun K_eq_dec Σ xprog).
  Local Notation xrunN := (Optional.xrun K_eq_dec Σ xprogN).

  (** The pairs an execution builds: [S] is its own filter of [xopt]. *)
  Definition Norm (x : C') : Prop :=
    filter (fun k => kmem k (snd x)) (xopt (xprog (fst x))) = snd x.

  Lemma norm_nil c : Norm (c, []).
  Proof. unfold Norm; cbn [fst snd]; apply filter_nil_mem. Qed.

  Lemma norm_present (γ : State) c : Norm (c, Optional.present Σ xprog γ c).
  Proof. unfold Norm, Optional.present; cbn [fst snd]; apply filter_mem_filter. Qed.

  Lemma same_row x : Norm x -> P x = PN x.
  Proof.
    intros H; unfold Optional.prog', xprogN, xnorm.
    cbn [Optional.xdeps Optional.xopt Optional.xprovs Optional.xbody Optional.xreacts].
    unfold Norm in H; rewrite H; reflexivity.
  Qed.

  Lemma closed_row x d : Norm x -> Spawns Σ P x d -> Norm d.
  Proof.
    intros _ [H|H]; cbn in H.
    - pose proof (Optional.spawnin_lift Σ d _ H) as U; unfold Optional.Unc in U.
      destruct d as [c S]; cbn in U; subst S; apply norm_nil.
    - apply in_map_iff in H as (c & <- & _); apply norm_nil.
  Qed.

  Local Notation CatS := (catalog_state Σ Norm).

  Lemma fresh_norm (γ : State) f :
    Optional.fresh K_eq_dec Σ xprogN γ f = Optional.fresh K_eq_dec Σ xprog γ f.
  Proof. reflexivity. Qed.

  Lemma recomp_norm (γ : State) n f :
    Optional.recomp Σ xprogN γ n f = Optional.recomp Σ xprog γ n f.
  Proof. reflexivity. Qed.

  Lemma cat_recomp (γ : State) n f : CatS γ -> fibers γ n = Some f -> CatS (Optional.recomp Σ xprog γ n f).
  Proof.
    intros Hs E; unfold Optional.recomp; apply catalog_set_fiber; [exact Hs|].
    split; [apply norm_present|]; cbn [Calculus.life]; exact (proj2 (Hs n f E)).
  Qed.

  Lemma cat_label ℓ : catalog_label Norm ((@Optional.xlab K C) ℓ).
  Proof. destruct ℓ; cbn; try exact I; apply norm_nil. Qed.

  Local Notation cstep := (catalog_step K_eq_dec Σ P PN Norm same_row closed_row).
  Local Notation cpres := (catalog_step_preserved K_eq_dec Σ P Norm closed_row).

  Lemma xstep_norm (γ : State) ℓ : CatS γ -> xstep γ ℓ = xstepN γ ℓ.
  Proof.
    intros Hs.
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n];
      try (cbn [Optional.xstep]; exact (cstep γ _ Hs (cat_label _))).
    - cbn [Optional.xstep]; destruct (fibers γ n) as [f|] eqn:E; [|reflexivity].
      destruct (life f) as [[z|]| | |]; try reflexivity.
      rewrite recomp_norm; exact (cstep _ (LBegin n) (cat_recomp γ n f Hs E) I).
    - cbn [Optional.xstep]; destruct (fibers γ n) as [f|]; [|reflexivity].
      rewrite fresh_norm; destruct (Optional.fresh K_eq_dec Σ xprog γ f); [|reflexivity].
      exact (cstep γ (LStep n) Hs I).
    - cbn [Optional.xstep]; destruct (fibers γ n) as [f|]; [|reflexivity].
      rewrite fresh_norm; destruct (Optional.fresh K_eq_dec Σ xprog γ f); [|reflexivity].
      exact (cstep γ (LDivert n) Hs I).
    - cbn [Optional.xstep]; destruct (fibers γ n) as [f|]; [|reflexivity].
      rewrite fresh_norm; destruct (Optional.fresh K_eq_dec Σ xprog γ f); [|reflexivity].
      exact (cstep γ (LLeave n) Hs I).
  Qed.

  Lemma xstep_cat (γ γ' : State) ℓ : CatS γ -> xstep γ ℓ = Some γ' -> CatS γ'.
  Proof.
    intros Hs S.
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n];
      try (cbn [Optional.xstep] in S; exact (cpres γ γ' _ Hs (cat_label _) S)).
    - cbn [Optional.xstep] in S; destruct (fibers γ n) as [f|] eqn:E; [|discriminate].
      destruct (life f) as [[z|]| | |]; try discriminate.
      exact (cpres _ γ' (LBegin n) (cat_recomp γ n f Hs E) I S).
    - cbn [Optional.xstep] in S; destruct (fibers γ n) as [f|]; [|discriminate].
      destruct (Optional.fresh K_eq_dec Σ xprog γ f); [|discriminate].
      exact (cpres γ γ' (LStep n) Hs I S).
    - cbn [Optional.xstep] in S; destruct (fibers γ n) as [f|] eqn:E; [|discriminate].
      destruct (Optional.fresh K_eq_dec Σ xprog γ f); [exact (cpres γ γ' (LDivert n) Hs I S)|].
      destruct (life f); try discriminate; injection S as <-.
      apply catalog_set_life; [exact Hs | exact (proj1 (Hs n f E)) | exact I].
    - cbn [Optional.xstep] in S; destruct (fibers γ n) as [f|] eqn:E; [|discriminate].
      destruct (Optional.fresh K_eq_dec Σ xprog γ f); [exact (cpres γ γ' (LLeave n) Hs I S)|].
      destruct (life f); try discriminate; injection S as <-.
      apply catalog_set_life; [exact Hs | exact (proj1 (Hs n f E)) | exact I].
  Qed.

  Lemma xrun_norm ls : forall γ : State, CatS γ -> xrun γ ls = xrunN γ ls.
  Proof.
    induction ls as [|ℓ ls IH]; intros γ Hs; [reflexivity|]; cbn [Optional.xrun].
    rewrite <- (xstep_norm γ ℓ Hs).
    destruct (xstep γ ℓ) as [γ'|] eqn:S; [|reflexivity].
    exact (IH γ' (xstep_cat γ γ' ℓ Hs S)).
  Qed.

  Lemma xrun_cat ls : forall γ γ' : State, CatS γ -> xrun γ ls = Some γ' -> CatS γ'.
  Proof.
    induction ls as [|ℓ ls IH]; intros γ γ' Hs; cbn [Optional.xrun]; [intros [= <-]; exact Hs|].
    destruct (xstep γ ℓ) as [γm|] eqn:S; [|discriminate].
    exact (IH γm γ' (xstep_cat γ γm ℓ Hs S)).
  Qed.

  Lemma xrun_init_norm ls : xrun (@init K Σ C') ls = xrunN (@init K Σ C') ls.
  Proof. exact (xrun_norm ls _ (catalog_state_init Σ Norm)). Qed.

  Lemma xrun_init_cat ls (γ : State) : xrun (@init K Σ C') ls = Some γ -> CatS γ.
  Proof. exact (xrun_cat ls _ γ (catalog_state_init Σ Norm)). Qed.

  Lemma xquiet_norm (γ : State) : CatS γ ->
    (OptProgress.xquiet K_eq_dec Σ xprog γ <-> OptProgress.xquiet K_eq_dec Σ xprogN γ).
  Proof.
    intros Hs; unfold OptProgress.xquiet; split; intros Q n ℓ Hin;
      [rewrite <- (xstep_norm γ ℓ Hs) | rewrite (xstep_norm γ ℓ Hs)]; exact (Q n ℓ Hin).
  Qed.

  (** [Rel] reads the table only through [deps] and [provs]. *)
  Lemma rel_norm (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop) (G : K -> bool)
    β (γ1 γ2 : State) : Rel Σ R O G PN β γ1 γ2 -> Rel Σ R O G P β γ1 γ2.
  Proof.
    intros H; destruct H as [Hf Hi Hl Hd1 Hd2 Hfib Hb Hg1 Hg2].
    split; auto.
  Qed.
End Norm.

Section SubstOptGen.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type}.
  Context (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop) (G : K -> bool).

  Local Notation XComponent := (@Optional.XComponent K Σ C).
  Local Notation C' := (@Optional.C' K C).
  Local Notation kmem := (kmem K_eq_dec).

  Lemma progs_anti D D' Pr H1 H2 (P1 P2 : @Prog K Σ C) :
    ProgS Σ R O G D Pr H1 H2 P1 P2 -> incl D' D -> ProgS Σ R O G D' Pr H1 H2 P1 P2.
  Proof.
    intros Hp I; induction Hp.
    - constructor.
    - constructor.
    - constructor; auto.
    - constructor; auto.
    - constructor; auto.
    - apply PS_SkipL; auto.
    - apply PS_SkipR; auto.
    - apply PS_ReadL; auto.
    - apply PS_ReadR; auto.
    - apply PS_ProvL; auto.
    - apply PS_ProvR; auto.
  Qed.

  (** [XCompSub] is weaker than [XCompS]. *)
  Lemma xcomps_compsub (x1 x2 : XComponent) : SubstOptional.XCompS K_eq_dec Σ R O G x1 x2 ->
    XCompSub K_eq_dec Σ R O G x1 x2.
  Proof.
    intros (Hd & Ho & Hp & Hr & Hb & Hg & Hgo).
    split; [exact Hd|]; split; [exact Ho|]; split; [exact Hp|]; split; [exact Hr|].
    split; [intros S _; exact (Hb S) | split; [exact Hg | exact Hgo]].
  Qed.

  Lemma xcomps_norm x1 x2 : XCompSub K_eq_dec Σ R O G x1 x2 ->
    SubstOptional.XCompS K_eq_dec Σ R O G (@xnorm K K_eq_dec Σ C x1) (@xnorm K K_eq_dec Σ C x2).
  Proof.
    intros (Hd & Ho & Hp & Hr & Hb & Hg & Hgo); unfold xnorm, SubstOptional.XCompS.
    cbn [Optional.xdeps Optional.xopt Optional.xprovs Optional.xbody Optional.xreacts].
    split; [exact Hd|]; split; [exact Ho|]; split; [exact Hp|]; split; [exact Hr|].
    split; [|split; [exact Hg | exact Hgo]].
    intros S; rewrite <- Ho.
    set (S' := filter (fun k => kmem k S) (Optional.xopt Σ x1)).
    assert (Hin : incl S' (Optional.xopt Σ x1)) by (intros k Hk; apply filter_In in Hk as [Hk _]; exact Hk).
    apply (progs_anti _ _ _ _ _ _ _ (Hb S' Hin)).
    intros k Hk; apply in_app_or in Hk as [Hk|Hk]; apply in_or_app; [left; exact Hk|right].
    apply filter_In in Hk as [HS Ho']; apply filter_In; split; [|exact Ho'].
    apply filter_In; split; [exact (kmem_in K_eq_dec k _ Ho') | exact (kmem_true K_eq_dec k _ HS)].
  Qed.

  Context (xprog1 xprog2 : C -> XComponent)
          (Hx : forall c, XCompSub K_eq_dec Σ R O G (xprog1 c) (xprog2 c)).

  Local Notation N1 := (xprogN K_eq_dec Σ xprog1).
  Local Notation N2 := (xprogN K_eq_dec Σ xprog2).
  Local Notation xrun1 := (Optional.xrun K_eq_dec Σ xprog1).
  Local Notation xrun2 := (Optional.xrun K_eq_dec Σ xprog2).

  Lemma HxN : forall c, SubstOptional.XCompS K_eq_dec Σ R O G (N1 c) (N2 c).
  Proof. intros c; exact (xcomps_norm _ _ (Hx c)). Qed.

  (** Every extended execution of the left table is matched by one of the
      right, relating variants only for [S ⊆ xopt]. *)
  Theorem xsubst_sub ls1 (γ1 : @State K Σ C') :
    xrun1 (@init K Σ C') ls1 = Some γ1 ->
    exists β ls2 γ2, xrun2 (@init K Σ C') ls2 = Some γ2 /\
      Rel Σ R O G (Optional.prog' K_eq_dec Σ xprog1) β γ1 γ2 /\ TraceR β ls1 ls2.
  Proof.
    intros H; rewrite xrun_init_norm in H.
    destruct (SubstOptional.xsubst K_eq_dec Σ R O G N1 N2 HxN ls1 γ1 H) as (β & ls2 & γ2 & H2 & Hr & Ht).
    exists β, ls2, γ2; split; [rewrite xrun_init_norm; exact H2|].
    split; [exact (rel_norm K_eq_dec Σ xprog1 R O G β γ1 γ2 Hr) | exact Ht].
  Qed.

  Theorem xsubst_quiet_sub ls1 (γ1 : @State K Σ C') :
    xrun1 (@init K Σ C') ls1 = Some γ1 -> OptProgress.xquiet K_eq_dec Σ xprog1 γ1 ->
    exists β ls2 γ2, xrun2 (@init K Σ C') ls2 = Some γ2 /\
      Rel Σ R O G (Optional.prog' K_eq_dec Σ xprog1) β γ1 γ2 /\ TraceR β ls1 ls2 /\
      OptProgress.xquiet K_eq_dec Σ xprog2 γ2.
  Proof.
    intros H Q.
    pose proof (xrun_init_cat K_eq_dec Σ xprog1 ls1 γ1 H) as C1.
    rewrite xrun_init_norm in H; apply (xquiet_norm K_eq_dec Σ xprog1 γ1 C1) in Q.
    destruct (SubstOptional.xsubst_quiet K_eq_dec Σ R O G N1 N2 HxN ls1 γ1 H Q)
      as (β & ls2 & γ2 & H2 & Hr & Ht & Q2).
    rewrite <- xrun_init_norm in H2.
    exists β, ls2, γ2; split; [exact H2|].
    split; [exact (rel_norm K_eq_dec Σ xprog1 R O G β γ1 γ2 Hr)|]; split; [exact Ht|].
    apply (xquiet_norm K_eq_dec Σ xprog2 γ2 (xrun_init_cat K_eq_dec Σ xprog2 ls2 γ2 H2)); exact Q2.
  Qed.

  Local Notation fR := (fun k (x y : St Σ) => R k y x).
  Local Notation fO := (fun k (x y : Out Σ) => O k y x).

  (** Every extended execution of the right table is matched by one of
      the left. *)
  Theorem xsubst_back_sub ls2 (γ2 : @State K Σ C') :
    xrun2 (@init K Σ C') ls2 = Some γ2 ->
    exists β ls1 γ1, xrun1 (@init K Σ C') ls1 = Some γ1 /\
      Rel Σ fR fO G (Optional.prog' K_eq_dec Σ xprog2) β γ2 γ1 /\ TraceR β ls2 ls1.
  Proof.
    intros H; rewrite xrun_init_norm in H.
    destruct (SubstOptional.xsubst_back K_eq_dec Σ R O G N1 N2 HxN ls2 γ2 H) as (β & ls1 & γ1 & H1 & Hr & Ht).
    exists β, ls1, γ1; split; [rewrite xrun_init_norm; exact H1|].
    split; [exact (rel_norm K_eq_dec Σ xprog2 fR fO G β γ2 γ1 Hr) | exact Ht].
  Qed.

  Theorem xsubst_quiet_back_sub ls2 (γ2 : @State K Σ C') :
    xrun2 (@init K Σ C') ls2 = Some γ2 -> OptProgress.xquiet K_eq_dec Σ xprog2 γ2 ->
    exists β ls1 γ1, xrun1 (@init K Σ C') ls1 = Some γ1 /\
      Rel Σ fR fO G (Optional.prog' K_eq_dec Σ xprog2) β γ2 γ1 /\ TraceR β ls2 ls1 /\
      OptProgress.xquiet K_eq_dec Σ xprog1 γ1.
  Proof.
    intros H Q.
    pose proof (xrun_init_cat K_eq_dec Σ xprog2 ls2 γ2 H) as C2.
    rewrite xrun_init_norm in H; apply (xquiet_norm K_eq_dec Σ xprog2 γ2 C2) in Q.
    destruct (SubstOptional.xsubst_quiet_back K_eq_dec Σ R O G N1 N2 HxN ls2 γ2 H Q)
      as (β & ls1 & γ1 & H1 & Hr & Ht & Q1).
    rewrite <- xrun_init_norm in H1.
    exists β, ls1, γ1; split; [exact H1|].
    split; [exact (rel_norm K_eq_dec Σ xprog2 fR fO G β γ2 γ1 Hr)|]; split; [exact Ht|].
    apply (xquiet_norm K_eq_dec Σ xprog1 γ1 (xrun_init_cat K_eq_dec Σ xprog1 ls1 γ1 H1)); exact Q1.
  Qed.
End SubstOptGen.
