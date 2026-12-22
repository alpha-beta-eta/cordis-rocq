(** * The summary theorem's conclusions across related catalogs (docs/properties/PROPERTIES.md, P1)

    [SubstSummary.v] carries the summary theorem's hypotheses to the new
    catalog. Here the conclusions go across instead: every execution of
    the new catalog is traced back to one of the old ([subst_skip_back]),
    the old catalog's theorems apply there, and the result comes back
    through the relation. The new row then checks nothing of its own: no
    [Bounded], no [TotalProv], no new pairs.

    - [drun_sim]: the simulation for executions driven by inputs
      ([Dynamic.DRun]); the names insertions drew stay related.
    - [settled_back_wf]: a reachable quiet state of the new catalog is
      settled, when [Above] of the old catalog is well-founded (a bounded
      rank gives it; [settled_back] states it under the liveness
      obligations).
    - [confluence_back]: two quiet executions of the new catalog from the
      same inputs agree on the shared keys ([AgreeOn]), when the old
      catalog meets the confluence hypotheses. A solo key is outside: its
      bindings need not correspond. A shared key's states agree up to
      observation ([Observe.Indist]), not up to [≃]: the relation [R]
      sits in between. *)

From Stdlib Require Import List PeanoNat Lia.
From Cordis Require Import Prelude Service Calculus Progress Termination Confluence
  Summary SubstSkip.
From Cordis Require Compose Dynamic SpawnConf Observe Preservation Subst.
Import ListNotations.

(** ** Executions driven by inputs *)
Section DSim.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type}.
  Context (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop) (G : K -> bool).
  Context (prog1 prog2 : C -> @Component K Σ C) (Hcat : forall c, CompS Σ R O G (prog1 c) (prog2 c)).

  Local Notation State := (@State K Σ C).
  Local Notation DRun prog := (Dynamic.DRun K_eq_dec Σ prog).
  Local Notation WF prog := (Preservation.WF K_eq_dec Σ prog).
  Local Notation Rel := (Rel Σ R O G prog1).

  Lemma internal_life (ℓ : @Label C) : Internal ℓ -> is_lifecycle ℓ.
  Proof. intros (n & [-> | ->]); exists n; cbn; tauto. Qed.

  Lemma labelr_life β (ℓ1 ℓ2 : @Label C) : is_lifecycle ℓ1 -> LabelR β ℓ1 ℓ2 -> is_lifecycle ℓ2.
  Proof.
    intros (n & Hin) HL; cbn in Hin.
    repeat destruct Hin as [<- | Hin]; try contradiction;
      destruct ℓ2; cbn in HL; try contradiction; eexists; cbn; tauto.
  Qed.

  Lemma drun_pre prog (γ γm γ' : State) ls rs ins rs' : Forall is_lifecycle ls ->
    run_labels K_eq_dec Σ prog γ ls = Some γm -> DRun prog γm rs ins γ' rs' -> DRun prog γ rs ins γ' rs'.
  Proof.
    intros F; revert γ; induction F as [|ℓ ls Hl _ IH]; intros γ Hr D; cbn [run_labels] in Hr;
      [injection Hr as <-; exact D|].
    destruct (step K_eq_dec Σ prog γ ℓ) as [γx|] eqn:Hs; [|discriminate].
    eapply Dynamic.dr_life; [exact Hl | exact Hs | exact (IH _ Hr D)].
  Qed.

  Lemma drun_post prog (γ γ' γ'' : State) rs ins rs' ls : DRun prog γ rs ins γ' rs' ->
    Forall is_lifecycle ls -> run_labels K_eq_dec Σ prog γ' ls = Some γ'' -> DRun prog γ rs ins γ'' rs'.
  Proof.
    induction 1 as [γ rs|γ rs ins ℓ γ1 γ2 rs2 Hl Hs _ IH|γ rs x ins ℓ γ1 γ2 rs2 Ho Hs _ IH]; intros F Hr.
    - eapply drun_pre; [exact F | exact Hr | constructor].
    - eapply Dynamic.dr_life; [exact Hl | exact Hs | exact (IH F Hr)].
    - eapply Dynamic.dr_orch; [exact Ho | exact Hs | exact (IH F Hr)].
  Qed.

  Lemma drun_wf prog (γ γ' : State) rs ins rs' : DRun prog γ rs ins γ' rs' -> WF prog γ -> WF prog γ'.
  Proof.
    induction 1 as [|γ rs ins ℓ γ1 γ2 rs2 _ Hs _ IH|γ rs x ins ℓ γ1 γ2 rs2 _ Hs _ IH]; intros W; auto;
      apply IH; exact (Preservation.preservation _ _ _ _ _ _ W Hs).
  Qed.

  Lemma f2_nth {A B} (P : A -> B -> Prop) l1 l2 i a : Forall2 P l1 l2 -> nth_error l1 i = Some a ->
    exists b, nth_error l2 i = Some b /\ P a b.
  Proof.
    intros F; revert i; induction F as [|x y l1 l2 Hxy _ IH]; intros [|i] E; cbn in E; try discriminate;
      [injection E as <-; exists y; auto | exact (IH i E)].
  Qed.

  Lemma f2_mono (β β' : nat -> nat -> Prop) l1 l2 : Incl β β' -> Forall2 β l1 l2 -> Forall2 β' l1 l2.
  Proof. intros I F; induction F; constructor; auto. Qed.

  (** An input other than an insertion names a root already drawn. *)
  Lemma olabel_R β β' γ1 γ2 rs1 rs2 x ℓ1 ℓ2 : Incl β β' -> Rel β' γ1 γ2 -> Forall2 β rs1 rs2 ->
    Dynamic.olabel (C := C) rs1 x = Some ℓ1 -> LabelR β' ℓ1 ℓ2 -> Dynamic.olabel rs2 x = Some ℓ2.
  Proof.
    intros I H F Ho HL; destruct x as [c|i|i|i]; cbn in Ho |- *;
      [injection Ho as <-; destruct ℓ2; cbn in HL; try contradiction; subst; reflexivity|..];
      (destruct (nth_error rs1 i) as [n|] eqn:E1; [|discriminate]); injection Ho as <-;
      destruct (f2_nth _ _ _ _ _ F E1) as (m & E2 & Hm); rewrite E2; cbn;
      destruct ℓ2; cbn in HL; try contradiction;
      rewrite (r_fun _ _ _ _ _ _ _ _ H _ _ _ HL (I _ _ Hm)); reflexivity.
  Qed.

  Lemma olabel_ext rs x ℓ : Dynamic.olabel (C := C) rs x = Some ℓ -> ~ Internal ℓ.
  Proof.
    intros Ho (n & E); destruct x as [c|i|i|i]; cbn in Ho;
      [injection Ho as <-|destruct (nth_error rs i); cbn in Ho; [injection Ho as <-|discriminate]..];
      destruct E; discriminate.
  Qed.
  Lemma run_snoc prog (γ γ' : State) ls ℓ : run_labels K_eq_dec Σ prog γ (ls ++ [ℓ]) = Some γ' ->
    exists γa, run_labels K_eq_dec Σ prog γ ls = Some γa /\ step K_eq_dec Σ prog γa ℓ = Some γ'.
  Proof.
    revert γ; induction ls as [|ℓ' ls IH]; intros γ Hr; cbn [run_labels app] in Hr |- *.
    - destruct (step K_eq_dec Σ prog γ ℓ) eqn:E; [|discriminate].
      injection Hr as <-; exists γ; split; [reflexivity | exact E].
    - destruct (step K_eq_dec Σ prog γ ℓ'); [exact (IH _ Hr) | discriminate].
  Qed.

  (** Every execution of the left catalog driven by inputs is matched by
      one of the right driven by the same inputs; the roots drawn stay
      related, in order. *)
  Theorem drun_sim (γ1 γ1' : State) rs1 ins rs1' : DRun prog1 γ1 rs1 ins γ1' rs1' ->
    forall β γ2 rs2, WF prog1 γ1 -> WF prog2 γ2 -> Rel β γ1 γ2 -> Forall2 β rs1 rs2 ->
    exists β' γ2' rs2', Incl β β' /\ DRun prog2 γ2 rs2 ins γ2' rs2' /\ Rel β' γ1' γ2' /\
      Forall2 β' rs1' rs2'.
  Proof.
    induction 1 as [γ rs|γ rs ins ℓ γm γ' rs' Hl Hs _ IH|γ rs x ins ℓ γm γ' rs' Ho Hs _ IH];
      intros β γ2 rs2 W1 W2 H F.
    - exists β, γ2, rs2; split; [apply incl_refl|]; split; [constructor|]; split; assumption.
    - pose proof (Preservation.preservation _ _ _ _ _ _ W1 Hs) as W1m.
      destruct (step_sim K_eq_dec Σ R O G prog1 prog2 Hcat _ _ _ _ _ W1 W2 H Hs)
        as (β1 & ls & γ2m & I1 & Hls & Hr1 & Hc & _).
      assert (Hx : exists lsx, Forall is_lifecycle lsx /\ run_labels K_eq_dec Σ prog2 γ2 lsx = Some γ2m).
      { destruct Hc as [[_ Hc]|(ℓ2 & HL & Hc)]; [exists ls | exists (ls ++ [ℓ2])]; split; auto.
        - eapply Forall_impl; [apply internal_life | exact Hls].
        - apply Forall_app; split; [eapply Forall_impl; [apply internal_life | exact Hls]|].
          constructor; [eapply labelr_life; eauto | constructor]. }
      destruct Hx as (lsx & Fx & Hrx).
      destruct (IH β1 γ2m rs2 W1m (run_wf _ _ _ _ _ _ W2 Hrx) Hr1 (f2_mono _ _ _ _ I1 F))
        as (β' & γ2' & rs2' & I & D & Hr & F').
      exists β', γ2', rs2'; split; [eapply incl_trans; eauto|]; split; [eapply drun_pre; eauto|]; split; assumption.
    - pose proof (Preservation.preservation _ _ _ _ _ _ W1 Hs) as W1m.
      destruct x as [c|i|i|i].
      1: { cbn in Ho; injection Ho as <-.
        destruct (insert_sim K_eq_dec Σ R O G prog1 prog2 Hcat _ _ _ _ _ H Hs) as (γ2m & Hs2 & Hr1).
        assert (F1 : Forall2 (ext β (next Σ γ) (next Σ γ2)) (rs ++ [next Σ γ]) (rs2 ++ [next Σ γ2])).
        { apply Forall2_app; [apply (f2_mono β); [apply incl_ext | exact F]|].
          constructor; [right; split; reflexivity | constructor]. }
        destruct (IH _ γ2m _ W1m (Preservation.preservation _ _ _ _ _ _ W2 Hs2) Hr1 F1)
          as (β' & γ2' & rs2' & I & D & Hr & F').
        exists β', γ2', rs2'; split; [eapply incl_trans; [apply incl_ext | exact I]|]; split; [|split; assumption].
        eapply Dynamic.dr_orch; [reflexivity | exact Hs2 | exact D]. }
      all: destruct (step_sim K_eq_dec Σ R O G prog1 prog2 Hcat _ _ _ _ _ W1 W2 H Hs)
             as (β1 & ls & γ2m & I1 & Hls & Hr1 & Hc & _).
      all: destruct Hc as [[Hi _]|(ℓ2 & HL & Hc)]; [exfalso; exact (olabel_ext _ _ _ Ho Hi)|].
      all: destruct (run_snoc _ _ _ _ _ Hc) as (γ2a & Hra & Hs2).
      all: pose proof (olabel_R _ _ _ _ _ _ _ _ _ I1 Hr1 F Ho HL) as Ho2.
      all: destruct (IH β1 γ2m rs2 W1m
                       (Preservation.preservation _ _ _ _ _ _ (run_wf _ _ _ _ _ _ W2 Hra) Hs2)
                       Hr1 (f2_mono _ _ _ _ I1 F)) as (β' & γ2' & rs2' & I & D & Hr & F').
      all: exists β', γ2', rs2'; split; [eapply incl_trans; eauto|]; split; [|split; assumption].
      all: eapply drun_pre; [eapply Forall_impl; [apply internal_life | exact Hls] | exact Hra |].
      all: eapply Dynamic.dr_orch; [exact Ho2 | exact Hs2 | exact D].
  Qed.
End DSim.

(** ** Root labels through a renaming *)
Lemma pos_F2 (β : nat -> nat -> Prop) l1 l2 : Forall2 β l1 l2 ->
  (forall a b b', β a b -> β a b' -> b = b') -> (forall a a' b, β a b -> β a' b -> a = a') ->
  forall n m, β n m -> Dynamic.pos l1 n = Dynamic.pos l2 m.
Proof.
  induction 1 as [|x y l1 l2 Hxy _ IH]; intros Hf Hi n m Hnm; cbn; [reflexivity|].
  destruct (Nat.eqb_spec n x) as [->|Ne], (Nat.eqb_spec m y) as [->|Ne']; try reflexivity.
  - exfalso; apply Ne'; exact (Hf _ _ _ Hnm Hxy).
  - exfalso; apply Ne; exact (Hi _ _ _ Hnm Hxy).
  - f_equal; auto.
Qed.

Lemma keepi_F2 {A B} (P : A -> B -> Prop) f l1 l2 : Forall2 P l1 l2 ->
  forall k, Forall2 P (Dynamic.keepi f l1 k) (Dynamic.keepi f l2 k).
Proof. induction 1; intros k; cbn; [constructor|]; destruct (f k); [constructor|]; auto. Qed.

Lemma slab_F2 {C : Type} (β : nat -> nat -> Prop) rs1 rs2 (ins : list (@Dynamic.Input C)) : Forall2 β rs1 rs2 ->
  (forall a b b', β a b -> β a b' -> b = b') -> (forall a a' b, β a b -> β a' b -> a = a') ->
  forall n m, β n m -> Dynamic.slab rs1 ins n = Dynamic.slab rs2 ins m.
Proof. intros F Hf Hi; unfold Dynamic.slab, Dynamic.sroots; apply pos_F2; auto; apply keepi_F2, F. Qed.

Lemma f2_rev {A B} (P : A -> B -> Prop) l1 l2 : Forall2 P l1 l2 -> Forall2 P (rev l1) (rev l2).
Proof. induction 1; cbn; [constructor | apply Forall2_app; auto]. Qed.

Lemma f2_nth_back {A B} (P : A -> B -> Prop) l1 l2 i b : Forall2 P l1 l2 -> nth_error l2 i = Some b ->
  exists a, nth_error l1 i = Some a /\ P a b.
Proof.
  intros F; revert i; induction F as [|x y l1 l2 Hxy _ IH]; intros [|i] E; cbn in E; try discriminate;
    [injection E as <-; exists x; auto | exact (IH i E)].
Qed.

(** ** What two final states agree on, on the keys [P]

    [SpawnConf.AgreeL] with its last three conjuncts asked of the keys [P]
    alone, and the states compared by observation. *)
Section Agree.
  Context {K : Type} (Σ : Service) {C : Type}.
  Local Notation State := (@State K Σ C).
  Local Notation CN := (SpawnConf.CN (K := K) Σ (C := C)).

  Definition AgreeOn (P : K -> Prop) (l1 l2 : nat -> nat) (γ1 γ2 : State) : Prop :=
    (forall n f, fibers Σ γ1 n = Some f -> exists x, CN l1 γ1 n x) /\
    (forall n f, fibers Σ γ2 n = Some f -> exists x, CN l2 γ2 n x) /\
    (forall n x x', CN l1 γ1 n x -> CN l1 γ1 n x' -> x = x') /\
    (forall n x x', CN l2 γ2 n x -> CN l2 γ2 n x' -> x = x') /\
    (forall x n1 f1, CN l1 γ1 n1 x -> fibers Σ γ1 n1 = Some f1 ->
       exists n2 f2, CN l2 γ2 n2 x /\ fibers Σ γ2 n2 = Some f2 /\ comp Σ f2 = comp Σ f1 /\
                     is_active Σ (life Σ f2) = is_active Σ (life Σ f1)) /\
    (forall x n2 f2, CN l2 γ2 n2 x -> fibers Σ γ2 n2 = Some f2 ->
       exists n1 f1, CN l1 γ1 n1 x /\ fibers Σ γ1 n1 = Some f1 /\ comp Σ f1 = comp Σ f2 /\
                     is_active Σ (life Σ f1) = is_active Σ (life Σ f2)) /\
    (forall k b1 x, P k -> binds Σ γ1 k = Some b1 -> CN l1 γ1 (owner Σ b1) x ->
       exists b2, binds Σ γ2 k = Some b2 /\ CN l2 γ2 (owner Σ b2) x) /\
    (forall k b2 x, P k -> binds Σ γ2 k = Some b2 -> CN l2 γ2 (owner Σ b2) x ->
       exists b1, binds Σ γ1 k = Some b1 /\ CN l1 γ1 (owner Σ b1) x) /\
    (forall k b1 b2, P k -> binds Σ γ1 k = Some b1 -> binds Σ γ2 k = Some b2 ->
       Observe.Indist (bst Σ b1) (bst Σ b2)).
End Agree.

(** ** Carrying an agreement back through the relation *)
Section Transport.
  Context {K : Type} (Σ : Service) {C : Type}.
  Context (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop) (G : K -> bool).
  Context (prog1 : C -> @Component K Σ C).
  Local Notation State := (@State K Σ C).
  Local Notation Rel := (Rel Σ R O G prog1).
  Local Notation CN := (SpawnConf.CN (K := K) Σ (C := C)).

  Lemma accs_spawns β a1 a2 : AccS Σ R G β a1 a2 ->
    Forall2 β (SpawnConf.spawns Σ a1) (SpawnConf.spawns Σ a2).
  Proof.
    induction 1 as [|u1 u2 a1 a2 Hu _ IH|k p t g a1 a2 _ _ IH|k p t g a1 a2 _ _ IH|k p a1 a2 _ _ IH
                   |k p a1 a2 _ _ IH]; cbn; try exact IH; [constructor|].
    destruct u1, u2; cbn in Hu |- *; try contradiction; try exact IH; constructor; auto.
  Qed.

  Lemma lifes_acc β cp l1 l2 : LifeS Σ R O G β cp l1 l2 -> AccS Σ R G β (acc_of (C := C) Σ l1) (acc_of Σ l2).
  Proof. destruct l1, l2; cbn; intros H; try contradiction; try tauto; constructor. Qed.

  Lemma lifes_active β cp l1 l2 : LifeS Σ R O G β cp l1 l2 -> is_active (C := C) Σ l1 = is_active Σ l2.
  Proof. destruct l1, l2; cbn; intros H; try contradiction; reflexivity. Qed.

  Lemma cn_fwd rt1 rt2 β (γ1 γ2 : State) : Rel β γ1 γ2 -> (forall n m, β n m -> rt1 n = rt2 m) ->
    forall n x, CN rt1 γ1 n x -> forall m, β n m -> CN rt2 γ2 m x.
  Proof.
    intros H Hrt n x Hc; induction Hc as [n0 f Hf Hp|n0 f p fp x0 j Hf Hp Hfp _ IH Hs]; intros m Hm;
      pose proof (r_fib _ _ _ _ _ _ _ _ H _ _ Hm) as Hr; rewrite Hf in Hr;
      destruct (fibers Σ γ2 m) as [f2|] eqn:E2; cbn in Hr; try contradiction;
      destruct Hr as (_ & Hpp & _ & _); rewrite Hp in Hpp.
    - destruct (parent Σ f2) eqn:P2; cbn in Hpp; try contradiction.
      rewrite (Hrt _ _ Hm); exact (SpawnConf.cn_root Σ _ _ _ _ E2 P2).
    - destruct (parent Σ f2) as [q|] eqn:P2; cbn in Hpp; try contradiction.
      pose proof (r_fib _ _ _ _ _ _ _ _ H _ _ Hpp) as Hq; rewrite Hfp in Hq.
      destruct (fibers Σ γ2 q) as [fq|] eqn:Eq; cbn in Hq; try contradiction.
      destruct Hq as (_ & _ & _ & Hl).
      pose proof (f2_rev _ _ _ (accs_spawns _ _ _ (lifes_acc _ _ _ _ Hl))) as F.
      unfold SpawnConf.SpawnAt in Hs; destruct (f2_nth _ _ _ _ _ F Hs) as (m' & E' & Hm').
      rewrite (r_fun _ _ _ _ _ _ _ _ H _ _ _ Hm' Hm) in E'.
      exact (SpawnConf.cn_child Σ _ _ _ _ _ _ _ _ E2 P2 Eq (IH _ Hpp) E').
  Qed.

  Lemma cn_bwd rt1 rt2 β (γ1 γ2 : State) : Rel β γ1 γ2 -> (forall n m, β n m -> rt1 n = rt2 m) ->
    forall m x, CN rt2 γ2 m x -> forall n, β n m -> CN rt1 γ1 n x.
  Proof.
    intros H Hrt m x Hc; induction Hc as [m0 f Hf Hp|m0 f p fp x0 j Hf Hp Hfp _ IH Hs]; intros n Hm;
      pose proof (r_fib _ _ _ _ _ _ _ _ H _ _ Hm) as Hr; rewrite Hf in Hr;
      destruct (fibers Σ γ1 n) as [f1|] eqn:E1; cbn in Hr; try contradiction;
      destruct Hr as (_ & Hpp & _ & _); rewrite Hp in Hpp.
    - destruct (parent Σ f1) eqn:P1; cbn in Hpp; try contradiction.
      rewrite <- (Hrt _ _ Hm); exact (SpawnConf.cn_root Σ _ _ _ _ E1 P1).
    - destruct (parent Σ f1) as [q|] eqn:P1; cbn in Hpp; try contradiction.
      pose proof (r_fib _ _ _ _ _ _ _ _ H _ _ Hpp) as Hq; rewrite Hfp in Hq.
      destruct (fibers Σ γ1 q) as [fq|] eqn:Eq; cbn in Hq; try contradiction.
      destruct Hq as (_ & _ & _ & Hl).
      pose proof (f2_rev _ _ _ (accs_spawns _ _ _ (lifes_acc _ _ _ _ Hl))) as F.
      unfold SpawnConf.SpawnAt in Hs; destruct (f2_nth_back _ _ _ _ _ F Hs) as (n' & E' & Hn').
      rewrite (r_inj _ _ _ _ _ _ _ _ H _ _ _ Hn' Hm) in E'.
      exact (SpawnConf.cn_child Σ _ _ _ _ _ _ _ _ E1 P1 Eq (IH _ Hpp) E').
  Qed.
End Transport.

Section Back.
  Context {K : Type} (Σ : Service) {C : Type}.
  Context (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop) (G : K -> bool).
  Context (prog1 : C -> @Component K Σ C).
  Local Notation State := (@State K Σ C).
  Local Notation Rel := (Rel Σ R O G prog1).

  (** Two pairs of related states: an agreement of the right-hand states
      gives one of the left-hand states, on keys that are not solo and
      whose relation [R k] implies indistinguishability. *)
  Theorem agree_back (P : K -> Prop) l1 l2 d1 d2 β1 β2 (γ1 γ2 δ1 δ2 : State) :
    (forall k, P k -> G k = false) ->
    (forall k, P k -> forall s1 s2, R k s1 s2 -> Observe.Indist s1 s2) ->
    (forall s s' : St Σ, s ≃ s' -> Observe.Indist s s') ->
    Rel β1 γ1 δ1 -> Rel β2 γ2 δ2 ->
    (forall n m, β1 n m -> l1 n = d1 m) -> (forall n m, β2 n m -> l2 n = d2 m) ->
    SpawnConf.AgreeL Σ d1 d2 δ1 δ2 -> AgreeOn Σ P l1 l2 γ1 γ2.
  Proof.
    intros HG HI Hwb H1 H2 Hl1 Hl2 (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
    (* a fiber of a left state, and its partner *)
    assert (Fib : forall β γ δ n f, Rel β γ δ -> fibers Σ γ n = Some f ->
               exists m g, β n m /\ fibers Σ δ m = Some g /\ FibS Σ R O G prog1 β f g).
    { intros β γ δ n f H E; destruct (r_dom1 _ _ _ _ _ _ _ _ H _ _ E) as [m Hm].
      pose proof (r_fib _ _ _ _ _ _ _ _ H _ _ Hm) as Hr; rewrite E in Hr.
      destruct (fibers Σ δ m) as [g|] eqn:Eg; cbn in Hr; [exists m, g; split; [exact Hm | split; [exact Eg | exact Hr]] | contradiction]. }
    assert (Bif : forall β γ δ m g, Rel β γ δ -> fibers Σ δ m = Some g ->
               exists n f, β n m /\ fibers Σ γ n = Some f /\ FibS Σ R O G prog1 β f g).
    { intros β γ δ m g H E; destruct (r_dom2 _ _ _ _ _ _ _ _ H _ _ E) as [n Hn].
      pose proof (r_fib _ _ _ _ _ _ _ _ H _ _ Hn) as Hr; rewrite E in Hr.
      destruct (fibers Σ γ n) as [f|] eqn:Ef; cbn in Hr; [exists n, f; split; [exact Hn | split; [exact Ef | exact Hr]] | contradiction]. }
    assert (Bnd : forall β γ δ k b, Rel β γ δ -> P k -> binds Σ γ k = Some b ->
               exists c, binds Σ δ k = Some c /\ BindS Σ R β k b c).
    { intros β γ δ k b H Hk E; pose proof (rel_bind_ng _ _ _ _ _ _ _ _ k H (HG k Hk)) as Hb.
      rewrite E in Hb; destruct (binds Σ δ k) as [c|] eqn:Ec; cbn in Hb; [exists c; split; [first [exact Ec | reflexivity] | exact Hb] | contradiction]. }
    assert (Dnb : forall β γ δ k c, Rel β γ δ -> P k -> binds Σ δ k = Some c ->
               exists b, binds Σ γ k = Some b /\ BindS Σ R β k b c).
    { intros β γ δ k c H Hk E; pose proof (rel_bind_ng _ _ _ _ _ _ _ _ k H (HG k Hk)) as Hb.
      rewrite E in Hb; destruct (binds Σ γ k) as [b|] eqn:Eb; cbn in Hb; [exists b; split; [first [exact Eb | reflexivity] | exact Hb] | contradiction]. }
    assert (Present : forall rt γ n x, SpawnConf.CN Σ rt γ n x -> exists f, fibers (K := K) (C := C) Σ γ n = Some f)
      by (intros; eapply SpawnConf.cn_present; eauto).
    unfold AgreeOn; refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
    - intros n f E; destruct (Fib _ _ _ _ _ H1 E) as (m & g & Hm & Eg & _).
      destruct (A1 m g Eg) as [x Hx]; exists x; exact (cn_bwd _ _ _ _ _ _ _ _ _ _ H1 Hl1 _ _ Hx _ Hm).
    - intros n f E; destruct (Fib _ _ _ _ _ H2 E) as (m & g & Hm & Eg & _).
      destruct (A2 m g Eg) as [x Hx]; exists x; exact (cn_bwd _ _ _ _ _ _ _ _ _ _ H2 Hl2 _ _ Hx _ Hm).
    - intros n x x' Hx Hx'; destruct (Present _ _ _ _ Hx) as [f E].
      destruct (Fib _ _ _ _ _ H1 E) as (m & g & Hm & _ & _).
      exact (A3 m x x' (cn_fwd _ _ _ _ _ _ _ _ _ _ H1 Hl1 _ _ Hx _ Hm) (cn_fwd _ _ _ _ _ _ _ _ _ _ H1 Hl1 _ _ Hx' _ Hm)).
    - intros n x x' Hx Hx'; destruct (Present _ _ _ _ Hx) as [f E].
      destruct (Fib _ _ _ _ _ H2 E) as (m & g & Hm & _ & _).
      exact (A4 m x x' (cn_fwd _ _ _ _ _ _ _ _ _ _ H2 Hl2 _ _ Hx _ Hm) (cn_fwd _ _ _ _ _ _ _ _ _ _ H2 Hl2 _ _ Hx' _ Hm)).
    - intros x n1 f1 Hx E1; destruct (Fib _ _ _ _ _ H1 E1) as (m1 & g1 & Hm1 & Eg1 & (Hc1 & _ & _ & Hlf1)).
      destruct (A5 x m1 g1 (cn_fwd _ _ _ _ _ _ _ _ _ _ H1 Hl1 _ _ Hx _ Hm1) Eg1) as (m2 & g2 & Hx2 & Eg2 & Hc & Ha).
      destruct (Bif _ _ _ _ _ H2 Eg2) as (n2 & f2 & Hn2 & E2 & (Hc2 & _ & _ & Hlf2)).
      exists n2, f2; split; [exact (cn_bwd _ _ _ _ _ _ _ _ _ _ H2 Hl2 _ _ Hx2 _ Hn2)|]; split; [exact E2|].
      split; [congruence|].
      rewrite (lifes_active _ _ _ _ _ _ _ _ Hlf1), (lifes_active _ _ _ _ _ _ _ _ Hlf2); exact Ha.
    - intros x n2 f2 Hx E2; destruct (Fib _ _ _ _ _ H2 E2) as (m2 & g2 & Hm2 & Eg2 & (Hc2 & _ & _ & Hlf2)).
      destruct (A6 x m2 g2 (cn_fwd _ _ _ _ _ _ _ _ _ _ H2 Hl2 _ _ Hx _ Hm2) Eg2) as (m1 & g1 & Hx1 & Eg1 & Hc & Ha).
      destruct (Bif _ _ _ _ _ H1 Eg1) as (n1 & f1 & Hn1 & E1 & (Hc1 & _ & _ & Hlf1)).
      exists n1, f1; split; [exact (cn_bwd _ _ _ _ _ _ _ _ _ _ H1 Hl1 _ _ Hx1 _ Hn1)|]; split; [exact E1|].
      split; [congruence|].
      rewrite (lifes_active _ _ _ _ _ _ _ _ Hlf1), (lifes_active _ _ _ _ _ _ _ _ Hlf2); exact Ha.
    - intros k b1 x Hk E1 Hx; destruct (Bnd _ _ _ _ _ H1 Hk E1) as (c1 & Ec1 & (_ & Ho1 & _)).
      destruct (A7 k c1 x Ec1 (cn_fwd _ _ _ _ _ _ _ _ _ _ H1 Hl1 _ _ Hx _ Ho1)) as (c2 & Ec2 & Hx2).
      destruct (Dnb _ _ _ _ _ H2 Hk Ec2) as (b2 & E2 & (_ & Ho2 & _)).
      exists b2; split; [exact E2 | exact (cn_bwd _ _ _ _ _ _ _ _ _ _ H2 Hl2 _ _ Hx2 _ Ho2)].
    - intros k b2 x Hk E2 Hx; destruct (Bnd _ _ _ _ _ H2 Hk E2) as (c2 & Ec2 & (_ & Ho2 & _)).
      destruct (A8 k c2 x Ec2 (cn_fwd _ _ _ _ _ _ _ _ _ _ H2 Hl2 _ _ Hx _ Ho2)) as (c1 & Ec1 & Hx1).
      destruct (Dnb _ _ _ _ _ H1 Hk Ec1) as (b1 & E1 & (_ & Ho1 & _)).
      exists b1; split; [exact E1 | exact (cn_bwd _ _ _ _ _ _ _ _ _ _ H1 Hl1 _ _ Hx1 _ Ho1)].
    - intros k b1 b2 Hk E1 E2.
      destruct (Bnd _ _ _ _ _ H1 Hk E1) as (c1 & Ec1 & (_ & _ & Hs1)).
      destruct (Bnd _ _ _ _ _ H2 Hk E2) as (c2 & Ec2 & (_ & _ & Hs2)).
      pose proof (HI k Hk _ _ Hs1) as I1; pose proof (HI k Hk _ _ Hs2) as I2.
      pose proof (Hwb _ _ (A9 k c1 c2 Ec1 Ec2)) as I.
      intros w Hw; rewrite (I1 w Hw), (I w Hw), (I2 w Hw); reflexivity.
  Qed.
End Back.

(** ** The conclusions, carried back from the old catalog *)
Section Conclude.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type}.
  Context (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop) (G : K -> bool).
  Context (prog1 prog2 : C -> @Component K Σ C) (Hcat : forall c, CompS Σ R O G (prog1 c) (prog2 c)).

  Local Notation State := (@State K Σ C).
  Local Notation fR := (fun k (x y : St Σ) => R k y x).
  Local Notation fO := (fun k (x y : Out Σ) => O k y x).
  Local Notation W0 prog := (Preservation.wf_init K_eq_dec Σ prog).

  Lemma hback c : CompS Σ fR fO G (prog2 c) (prog1 c).
  Proof. exact (comps_flip _ _ _ _ _ _ (Hcat c)). Qed.

  Lemma run_app prog (γ : State) l1 l2 :
    run_labels K_eq_dec Σ prog γ (l1 ++ l2) =
    match run_labels K_eq_dec Σ prog γ l1 with Some γ' => run_labels K_eq_dec Σ prog γ' l2 | None => None end.
  Proof.
    revert γ; induction l1 as [|ℓ l1 IH]; intros γ; cbn [run_labels app]; [reflexivity|].
    destruct (step K_eq_dec Σ prog γ ℓ); [apply IH | reflexivity].
  Qed.

  (** Liveness, its second half: a reachable quiet state of the new
      catalog is settled. Only [Above] of the old catalog well-founded is
      used: no bound on the bodies. *)
  Theorem settled_back_wf (γ : State) :
    well_founded (fun c' c => Above Σ prog1 c c') -> Reachable K_eq_dec Σ prog2 γ ->
    quiet K_eq_dec Σ prog2 γ -> settled Σ prog2 γ.
  Proof.
    intros Hwf [ls Hr] Q.
    destruct (subst_skip_back K_eq_dec Σ R O G prog1 prog2 Hcat ls γ Hr) as (β & ls1 & δ & Hr1 & H & _).
    destruct (catch_up K_eq_dec Σ fR fO G prog2 prog1 hback β γ δ
                (run_wf _ _ _ _ _ _ (W0 prog2) Hr) (run_wf _ _ _ _ _ _ (W0 prog1) Hr1) Q H)
      as (ls' & δ' & _ & Hr' & H' & Q').
    apply (proj2 (rel_settled Σ fR fO G prog2 prog1 hback β γ δ' H')).
    assert (Hre : Reachable K_eq_dec Σ prog1 δ') by (exists (ls1 ++ ls'); rewrite run_app, Hr1; exact Hr').
    exact (summary_settled K_eq_dec Σ prog1 δ' Hwf Hre Q').
  Qed.

  Corollary settled_back rank Rb (γ : State) :
    Obligations Σ prog1 rank Rb -> Reachable K_eq_dec Σ prog2 γ ->
    quiet K_eq_dec Σ prog2 γ -> settled Σ prog2 γ.
  Proof. intros Ho; exact (settled_back_wf γ (obligations_wf Σ prog1 _ _ Ho)). Qed.

  (** An execution of the new catalog driven by inputs and ending quiet
      is traced back to one of the old, ending quiet. *)
  Lemma drun_back ins (γ : State) rs :
    Dynamic.DRun K_eq_dec Σ prog2 (@init K Σ C) [] ins γ rs -> quiet K_eq_dec Σ prog2 γ ->
    exists β δ rd, Dynamic.DRun K_eq_dec Σ prog1 (@init K Σ C) [] ins δ rd /\
      Rel Σ fR fO G prog2 β γ δ /\ Forall2 β rs rd /\ quiet K_eq_dec Σ prog1 δ.
  Proof.
    intros D Q.
    destruct (drun_sim K_eq_dec Σ fR fO G prog2 prog1 hback _ _ _ _ _ D empty (@init K Σ C) []
                (W0 prog2) (W0 prog1) (rel_init Σ fR fO G prog2) (Forall2_nil _))
      as (β & δ & rd & _ & Dd & H & F).
    destruct (catch_up K_eq_dec Σ fR fO G prog2 prog1 hback β γ δ
                (drun_wf _ _ _ _ _ _ _ _ D (W0 prog2)) (drun_wf _ _ _ _ _ _ _ _ Dd (W0 prog1)) Q H)
      as (ls & δ' & Fl & Hr & H' & Q').
    exists β, δ', rd; split; [|split; [exact H' | split; [exact F | exact Q']]].
    eapply drun_post; [exact Dd | eapply Forall_impl; [apply internal_life | exact Fl] | exact Hr].
  Qed.

  Lemma shared_indist k : Shared Σ R O G k -> forall s1 s2, fR k s1 s2 -> Observe.Indist s1 s2.
  Proof.
    intros (Hp & _) s1 s2 Hs w Hw.
    symmetry; exact (Observe.admissible_indist _ (opr_admissible Σ R O k Hp) s2 s1 Hs w Hw).
  Qed.

  (** Confluence: two quiet executions of the new catalog from the same
      inputs agree on the shared keys. The new row checks nothing. *)
  Theorem confluence_back Gs rank ins (γ1 γ2 : State) rs1 rs2 :
    Compose.ConfHyps Σ Gs -> Covers Σ prog1 Gs -> RankInc Σ prog1 rank ->
    Dynamic.DRun K_eq_dec Σ prog2 (@init K Σ C) [] ins γ1 rs1 ->
    Dynamic.DRun K_eq_dec Σ prog2 (@init K Σ C) [] ins γ2 rs2 ->
    quiet K_eq_dec Σ prog2 γ1 -> quiet K_eq_dec Σ prog2 γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    AgreeOn Σ (Shared Σ R O G) (Dynamic.slab rs1 ins) (Dynamic.slab rs2 ins) γ1 γ2.
  Proof.
    intros Hch HG Ho D1 D2 Q1 Q2 N1 N2.
    destruct (drun_back _ _ _ D1 Q1) as (β1 & δ1 & rd1 & Dd1 & H1 & F1 & Q1').
    destruct (drun_back _ _ _ D2 Q2) as (β2 & δ2 & rd2 & Dd2 & H2 & F2 & Q2').
    pose proof (proj1 (rel_nofailed _ _ _ _ _ _ _ _ H1) N1) as N1'.
    pose proof (proj1 (rel_nofailed _ _ _ _ _ _ _ _ H2) N2) as N2'.
    pose proof (summary_confluence K_eq_dec Σ prog1 Gs rank ins δ1 δ2 rd1 rd2
                  (Compose.confhyps_u Σ prog1 Gs Hch) HG Ho Dd1 Dd2 Q1' Q2' N1' N2') as A.
    apply (agree_back Σ fR fO G prog2 (Shared Σ R O G) (Dynamic.slab rs1 ins) (Dynamic.slab rs2 ins)
             (Dynamic.slab rd1 ins) (Dynamic.slab rd2 ins) β1 β2 γ1 γ2 δ1 δ2); auto.
    - intros k (_ & Hg); exact Hg.
    - exact shared_indist.
    - exact (Observe.wb_indist (Compose.ch_wb _ _ Hch)).
    - apply slab_F2; [exact F1 | exact (r_fun _ _ _ _ _ _ _ _ H1) | exact (r_inj _ _ _ _ _ _ _ _ H1)].
    - apply slab_F2; [exact F2 | exact (r_fun _ _ _ _ _ _ _ _ H2) | exact (r_inj _ _ _ _ _ _ _ _ H2)].
  Qed.
End Conclude.

(** ** One row replaced *)
Lemma one_row {K : Type} (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y})
    (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop) (G : K -> bool)
    (prog : C -> @Component K Σ C) c0 c' :
  (forall c, c <> c0 -> CompS Σ R O G (prog c) (prog c)) ->
  CompS Σ R O G (prog c0) c' ->
  forall c, CompS Σ R O G (prog c) (if C_eq_dec c c0 then c' else prog c).
Proof.
  intros Ho Hc c; destruct (C_eq_dec c c0) as [->|Hne]; [exact Hc | exact (Ho c Hne)].
Qed.
