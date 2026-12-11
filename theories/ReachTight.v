(** * The reach of a restart cannot be shrunk (docs/LOCALITY.md, L5)

    Restart a fiber [n0] at a settled state [γ0], giving [γ1]. Read the
    actual reach [ConeA] off [γ0]'s bindings and parents. It holds [n0];
    every fiber that depends on a key bound by a fiber in [ConeA]; and
    every child of a fiber in [ConeA]. Then:

    - [reach_L5]: every fiber of [ConeA] that is Active at [γ0] moves in
      every lifecycle run from [γ1] to a quiet state. No such run keeps
      its record unchanged throughout ([ConstRun]);
    - [cone_actual_in]: [ConeA] lies inside the static reach
      [Reach.ConeN] that L1 uses.

    So L1's reach is tight up to the gap between "is bound by" and
    "may provide": the static reach also counts components that only
    declare a key, or that a fiber only may spawn, and those need not
    move.

    The proof is by induction on [ConeA]. Suppose a dependent [n] keeps
    its record along a run. Then the fiber [m] it depends on cannot
    finish unloading, because [n] still resolves [m]'s provision and
    the guard [held] stops every undo of [m]. A child [n] is the
    same: its parent cannot retire it without changing it, and cannot
    undo its spawn while it is present. A quiet state is settled
    ([quiet_settled]), and an unloading or disposed fiber is not. So
    [m] never left: it too kept its record throughout, and the induction
    hypothesis says it cannot. *)

From Stdlib Require Import List Bool Lia PeanoNat.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence Dynamic Reach.
Import ListNotations.

Section ReachTight.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation view_of := (view_of Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation target := (target Σ prog).
  Local Notation visible := (@visible K Σ C).
  Local Notation resolve := (@resolve K Σ C).
  Local Notation settled_fiber := (settled_fiber Σ prog).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation relied := (@relied K Σ C).
  Local Notation held := (@held K Σ C).
  Local Notation set_fiber := (@set_fiber K Σ C).
  Local Notation mkFiber := (@mkFiber K Σ C).
  Local Notation undo_step := (@undo_step K K_eq_dec Σ C).

  Variable Kb : nat.
  Hypothesis HK : forall c, Bounded Σ Kb (cbody c).
  Variable rank : C -> nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Hypothesis Hwf : well_founded (fun c' c => Above Σ prog c c').

  Local Notation TInv := (TInv K_eq_dec Σ prog Kb).

  (** Runs of lifecycle steps along which fiber [n] keeps record [f]. *)
  Inductive ConstRun (n : nat) (f : Fiber) : State -> State -> Prop :=
  | cr_nil γ : fibers γ n = Some f -> ConstRun n f γ γ
  | cr_cons γ ℓ γa γb : fibers γ n = Some f -> (exists x, In ℓ (lifecycle_labels x)) ->
      step γ ℓ = Some γa -> ConstRun n f γa γb -> ConstRun n f γ γb.

  Lemma construn_first n f γa γb : ConstRun n f γa γb -> fibers γa n = Some f.
  Proof. intros H; destruct H; assumption. Qed.

  Lemma construn_tinv n f γa γb : ConstRun n f γa γb -> TInv γa -> TInv γb.
  Proof.
    induction 1 as [γ|γ ℓ γa γb _ _ Hs _ IH]; intros T; [exact T|].
    exact (IH (tinv_step K_eq_dec Σ prog Kb HK γ γa ℓ T Hs)).
  Qed.

  (** ** One fiber's own steps from Active and from Unloading *)

  Lemma active_step γ γ' m fm acc w ℓ :
    fibers γ m = Some fm -> life fm = Active Σ acc w -> In ℓ (lifecycle_labels m) ->
    step γ ℓ = Some γ' -> γ' = set_life Σ γ m fm (Unloading Σ acc w None).
  Proof.
    intros Hm Hl Hin Hs; cbn in Hin.
    repeat (destruct Hin as [<-|Hin];
      [cbn [step] in Hs; rewrite Hm, Hl in Hs; cbv beta iota in Hs; try discriminate|]);
      try contradiction.
    match type of Hs with context [if ?b then _ else _] => destruct b end;
      [discriminate|injection Hs as <-; reflexivity].
  Qed.

  Lemma unloading_step γ γ' m fm acc w z ℓ :
    fibers γ m = Some fm -> life fm = Unloading Σ acc w z -> In ℓ (lifecycle_labels m) ->
    step γ ℓ = Some γ' ->
    (exists u acc', acc = u :: acc' /\ held γ m acc = false /\
       undo_step γ m fm u acc' w z = Some γ') \/
    (exists x g, fibers γ x = Some g /\
       γ' = set_fiber γ x (mkFiber (fcomp g) (parent g) true (life g))) \/
    acc = [].
  Proof.
    intros Hm Hl Hin Hs; cbn in Hin.
    repeat (destruct Hin as [<-|Hin];
      [cbn [step] in Hs; rewrite Hm, Hl in Hs; cbv beta iota in Hs; try discriminate|]);
      try contradiction.
    - destruct acc as [|u acc']; [discriminate|].
      destruct (held γ m (u :: acc')) eqn:Hh; [discriminate|].
      left; exists u, acc'; auto.
    - destruct acc as [|u acc']; [discriminate|].
      destruct u as [k p t g|k p|x]; try discriminate.
      destruct (fibers γ x) as [g|] eqn:Hg; [|discriminate].
      destruct (held γ m (USpawn Σ x :: acc') || disposed g); [discriminate|].
      injection Hs as <-; right; left; exists x, g; auto.
    - destruct acc; [right; right; reflexivity|discriminate].
  Qed.

  Lemma undo_step_shape γ γ' m fm u acc w z :
    undo_step γ m fm u acc w z = Some γ' ->
    fibers γ' = fibers (set_life Σ γ m fm (Unloading Σ acc w z)) /\
    (forall x, u = USpawn Σ x -> fibers γ x = None) /\
    (forall k p, u = UProv Σ k p -> relied γ m p = false).
  Proof.
    unfold Calculus.undo_step; destruct u as [k p t g|k p|x]; intros H.
    - destruct (binds γ k) as [b|]; [destruct (Nat.eqb (pid b) p)|];
        injection H as <-; (split; [reflexivity|split; intros; discriminate]).
    - destruct (relied γ m p) eqn:Hr; [discriminate|].
      destruct (binds γ k) as [b|]; [destruct (Nat.eqb (pid b) p)|];
        injection H as <-;
        (split; [reflexivity|split; [intros; discriminate|intros k' p' E; injection E as _ <-; exact Hr]]).
    - destruct (fibers γ x) as [g|] eqn:Hx; [discriminate|]; injection H as <-.
      split; [reflexivity|split; [intros x' E; injection E as <-; exact Hx|intros; discriminate]].
  Qed.

  Lemma relied_by γ m n fn k p :
    WF K_eq_dec Σ prog γ -> fibers γ n = Some fn -> n <> m ->
    is_installed Σ (life fn) = true -> In (k, p) (view_of (life fn)) -> relied γ m p = true.
  Proof.
    intros W Hn Hnm Hi Hv; unfold Calculus.relied; apply existsb_exists; exists n; split.
    - unfold Calculus.names; apply in_seq; pose proof (wf_names _ _ _ _ W n fn Hn); lia.
    - apply andb_true_intro; split; [apply negb_true_iff, Nat.eqb_neq; exact Hnm|].
      unfold Calculus.resolves; rewrite Hn, Hi; cbn [andb].
      apply existsb_exists; exists (k, p); split; [exact Hv|apply Nat.eqb_refl].
  Qed.

  Lemma held_by γ m acc k p :
    In (UProv Σ k p) acc -> relied γ m p = true -> held γ m acc = true.
  Proof.
    intros Hin Hr; unfold Calculus.held; apply existsb_exists; exists (UProv Σ k p); split; [exact Hin|exact Hr].
  Qed.

  (** ** Pinning: a fiber that keeps a hold on [m] keeps [m] in place *)

  (** [m] has left and still carries the item [u]. *)
  Definition BadF (u : Undo) (fm : Fiber) : Prop :=
    In u (acc_of (life fm)) /\
    ((exists acc w z, life fm = Unloading Σ acc w z) \/
     (disposed fm = true /\ exists acc w, life fm = Active Σ acc w)).

  Definition GB (m : nat) (fm0 : Fiber) (u : Undo) (γ : State) : Prop :=
    exists fm, fibers γ m = Some fm /\ (fm = fm0 \/ BadF u fm).

  Definition Bad (m : nat) (u : Undo) (γ : State) : Prop :=
    exists fm, fibers γ m = Some fm /\ BadF u fm.

  Lemma bad_unsettled γ m u : settled Σ prog γ -> Bad m u γ -> False.
  Proof.
    intros Hs (fm & Hm & _ & [(acc & w & z & Hl)|(Hd & acc & w & Hl)]);
      pose proof (Hs m fm Hm) as H; unfold Progress.settled_fiber in H; rewrite Hl in H;
      [exact H|].
    unfold Calculus.target in H; rewrite Hm, Hd in H; discriminate.
  Qed.

  Section Pin.
    Variables (m : nat) (fm0 : Fiber) (acc0 : list Undo) (w0 : @View K) (u : Undo).
    Variables (n : nat) (fn0 : Fiber).
    Hypothesis Hl0 : life fm0 = Active Σ acc0 w0.
    Hypothesis Hu0 : In u acc0.
    (** While [n] keeps its record, no undo of [m] removes [u]. *)
    Hypothesis Block : forall γ fm u' acc' w z γ',
      TInv γ -> fibers γ n = Some fn0 -> fibers γ m = Some fm ->
      life fm = Unloading Σ (u' :: acc') w z -> In u (u' :: acc') ->
      held γ m (u' :: acc') = false ->
      undo_step γ m fm u' acc' w z = Some γ' -> In u acc'.

    Lemma step_m γ γ' x ℓ fm :
      TInv γ -> fibers γ n = Some fn0 -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' ->
      fibers γ m = Some fm -> fm = fm0 \/ BadF u fm ->
      exists fm', fibers γ' m = Some fm' /\ (fm' = fm \/ BadF u fm').
    Proof.
      intros T Hn Hin Hs Hm Hfm.
      destruct (Nat.eq_dec x m) as [->|Hxm].
      - destruct Hfm as [->|(Hu & [(acc & w & z & Hl)|(Hd & acc & w & Hl)])].
        + rewrite (active_step γ γ' m fm0 acc0 w0 ℓ Hm Hl0 Hin Hs).
          eexists; split; [rewrite fibers_set_life, Nat.eqb_refl; reflexivity|right].
          split; [exact Hu0|left; do 3 eexists; reflexivity].
        + destruct (unloading_step γ γ' m fm acc w z ℓ Hm Hl Hin Hs)
            as [(u' & acc' & -> & Hh & Hun)|[(y & g & Hg & ->)| ->]].
          * destruct (undo_step_shape γ γ' m fm u' acc' w z Hun) as (Hf' & _ & _).
            eexists; split; [rewrite Hf', fibers_set_life, Nat.eqb_refl; reflexivity|right].
            split; [|left; do 3 eexists; reflexivity].
            rewrite Hl in Hu; exact (Block γ fm u' acc' w z γ' T Hn Hm Hl Hu Hh Hun).
          * destruct (Nat.eq_dec m y) as [<-|Hmy].
            -- rewrite Hm in Hg; injection Hg as <-.
               eexists; split.
               ++ unfold set_fiber, with_fibers, fupd; cbn [Calculus.fibers].
                  rewrite Nat.eqb_refl; reflexivity.
               ++ right; split; [exact Hu|left; exists acc, w, z; exact Hl].
            -- exists fm; split; [|left; reflexivity].
               unfold set_fiber, with_fibers, fupd; cbn [Calculus.fibers].
               destruct (Nat.eqb_spec m y); [contradiction|exact Hm].
          * rewrite Hl in Hu; destruct Hu.
        + rewrite (active_step γ γ' m fm acc w ℓ Hm Hl Hin Hs).
          eexists; split; [rewrite fibers_set_life, Nat.eqb_refl; reflexivity|right].
          split; [rewrite Hl in Hu; exact Hu|left; do 3 eexists; reflexivity].
      - destruct (lstep_present K_eq_dec Σ prog γ γ' x ℓ Hin Hs) as [fx Hfx].
        destruct (lstep_effects K_eq_dec Σ prog Kb rank Hrank γ γ' x ℓ fx T Hin Hs Hfx)
          as (E1 & _).
        destruct (E1 m fm (fun E => Hxm (eq_sym E)) Hm) as [H|[H _]].
        + exists fm; split; [exact H|left; reflexivity].
        + eexists; split; [exact H|right].
          destruct Hfm as [->|(Hu & [Hun|(_ & Ha)])].
          * split; [cbn; rewrite Hl0; exact Hu0|right; split; [reflexivity|]].
            exists acc0, w0; exact Hl0.
          * split; [exact Hu|left; exact Hun].
          * split; [exact Hu|right; split; [reflexivity|exact Ha]].
    Qed.

    Lemma bad_persist γa γb :
      ConstRun n fn0 γa γb -> TInv γa -> Bad m u γa -> Bad m u γb.
    Proof.
      induction 1 as [γ|γ ℓ γa γb Hn [x Hin] Hs _ IH]; intros T B; [exact B|].
      apply IH; [exact (tinv_step K_eq_dec Σ prog Kb HK γ γa ℓ T Hs)|].
      destruct B as (fm & Hm & Hb).
      destruct (step_m γ γa x ℓ fm T Hn Hin Hs Hm (or_intror Hb)) as (fm' & Hm' & [->|Hb']).
      - exists fm; auto.
      - exists fm'; auto.
    Qed.

    Lemma pin γa γb :
      ConstRun n fn0 γa γb -> TInv γa -> GB m fm0 u γa -> settled Σ prog γb ->
      ConstRun m fm0 γa γb.
    Proof.
      induction 1 as [γ Hn|γ ℓ γa γb Hn [x Hin] Hs Hr IH]; intros T (fm & Hm & Hfm) Hset.
      - destruct Hfm as [->|Hb]; [constructor; exact Hm|].
        exfalso; exact (bad_unsettled γ m u Hset (ex_intro _ fm (conj Hm Hb))).
      - destruct Hfm as [->|Hb].
        + apply (cr_cons m fm0 γ ℓ γa γb Hm (ex_intro _ x Hin) Hs).
          apply IH; [exact (tinv_step K_eq_dec Σ prog Kb HK γ γa ℓ T Hs)| |exact Hset].
          destruct (step_m γ γa x ℓ fm0 T Hn Hin Hs Hm (or_introl eq_refl))
            as (fm' & Hm' & [->|Hb']).
          * exists fm0; auto.
          * exists fm'; auto.
        + exfalso; apply (bad_unsettled γb m u Hset).
          apply (bad_persist γ γb); [exact (cr_cons n fn0 γ ℓ γa γb Hn (ex_intro _ x Hin) Hs Hr)
                                    |exact T|exists fm; auto].
    Qed.
  End Pin.

  (** ** The actual reach of a restart *)

  Section Restart.
    Variables (γ0 γ1 : State) (n0 : nat).
    Hypothesis Ht0 : TInv γ0.
    Hypothesis Hset : settled Σ prog γ0.
    Hypothesis Hs : step γ0 (ORestart n0) = Some γ1.

    Inductive ConeA : nat -> Prop :=
    | ca_seed : ConeA n0
    | ca_feed m n fn k b :
        ConeA m -> fibers γ0 n = Some fn -> In k (cdeps (fcomp fn)) ->
        binds γ0 k = Some b -> owner b = m -> ConeA n
    | ca_child n m fn :
        fibers γ0 n = Some fn -> parent fn = Some m -> ConeA m -> ConeA n.

    Lemma restart_facts :
      exists f acc w, fibers γ0 n0 = Some f /\ life f = Active Σ acc w /\
        fibers γ1 n0 = Some (mkFiber (fcomp f) (parent f) (disposed f) (Unloading Σ acc w None)) /\
        forall x, x <> n0 -> fibers γ1 x = fibers γ0 x.
    Proof.
      destruct (restart_shape K_eq_dec Σ prog γ0 γ1 n0 Hs) as (f & acc & w & Hf & _ & (P & HL) & ->).
      destruct HL as [HL|HA].
      - pose proof (Hset n0 f Hf) as H; unfold Progress.settled_fiber in H; rewrite HL in H.
        contradiction.
      - exists f, acc, w; split; [exact Hf|split; [exact HA|split]].
        + rewrite fibers_set_life, Nat.eqb_refl; reflexivity.
        + intros x Hx; rewrite fibers_set_life; destruct (Nat.eqb_spec x n0); [contradiction|reflexivity].
    Qed.

    Lemma restart_keeps x f :
      fibers γ0 x = Some f -> exists f', fibers γ1 x = Some f' /\ fcomp f' = fcomp f /\ parent f' = parent f.
    Proof.
      intros Hx; destruct (restart_facts) as (g & acc & w & Hg & _ & Hg1 & Hrest).
      destruct (Nat.eq_dec x n0) as [->|Hxn].
      - rewrite Hg in Hx; injection Hx as <-; eexists; split; [exact Hg1|split; reflexivity].
      - exists f; rewrite (Hrest x Hxn); auto.
    Qed.

    (** [ConeA] lies inside the static reach of L1. *)
    Lemma cone_actual_in n : ConeA n -> ConeN Σ prog γ1 (eq n0) n.
    Proof.
      pose proof (t_wf _ _ _ _ _ Ht0) as W.
      induction 1 as [|m n fn k b _ IH Hn Hk Hb Ho|n m fn Hn Hp _ IH].
      - constructor; reflexivity.
      - destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Hfo & _ & Hko & _).
        rewrite Ho in Hfo.
        destruct (restart_keeps m fo Hfo) as (fo' & Hfo' & Hco & _).
        destruct (restart_keeps n fn Hn) as (fn' & Hfn' & Hcn & _).
        apply (cn_feed Σ prog γ1 (eq n0) m n fo' fn' IH Hfo' Hfn').
        exists (fcomp fo'), k; split; [constructor|split].
        + rewrite Hco; exact (kmem_In K_eq_dec k _ Hko).
        + rewrite Hcn; exact Hk.
      - destruct (restart_keeps n fn Hn) as (fn' & Hfn' & _ & Hpn).
        apply (cn_child Σ prog γ1 (eq n0) n m fn' Hfn'); [rewrite Hpn; exact Hp|exact IH].
    Qed.

    Lemma resolve_in γ ks w k :
      resolve γ ks = Some w -> In k ks -> exists p, visible γ k = Some p /\ In (k, p) w.
    Proof.
      revert w; induction ks as [|k0 ks IH]; intros w H Hk; [destruct Hk|].
      cbn in H; destruct (visible γ k0) as [p0|] eqn:Hv; [|discriminate].
      destruct (resolve γ ks) as [w'|]; [|discriminate]; injection H as <-.
      destruct Hk as [<-|Hk].
      - exists p0; split; [exact Hv|left; reflexivity].
      - destruct (IH w' eq_refl Hk) as (p & Hp & Hin); exists p; split; [exact Hp|right; exact Hin].
    Qed.

    (** A fiber of [ConeA] Active at [γ0] cannot keep its record through a
        run to a quiet state: the induction behind [reach_L5]. *)
    Definition Moves (n : nat) : Prop :=
      forall fn0 acc w γ, fibers γ0 n = Some fn0 -> life fn0 = Active Σ acc w ->
        quiet K_eq_dec Σ prog γ -> ConstRun n fn0 γ1 γ -> False.

    Lemma gb_init m fm0 acc0 w0 u :
      fibers γ0 m = Some fm0 -> life fm0 = Active Σ acc0 w0 -> In u acc0 -> GB m fm0 u γ1.
    Proof.
      intros Hm Hl Hu; destruct (restart_facts) as (g & acc & w & Hg & Hgl & Hg1 & Hrest).
      destruct (Nat.eq_dec m n0) as [->|Hmn].
      - rewrite Hg in Hm; injection Hm as <-; rewrite Hl in Hgl; injection Hgl as <- <-.
        eexists; split; [exact Hg1|right; split; [exact Hu|left; do 3 eexists; reflexivity]].
      - exists fm0; split; [rewrite (Hrest m Hmn); exact Hm|left; reflexivity].
    Qed.

    Lemma moves_all n : ConeA n -> Moves n.
    Proof.
      pose proof (t_wf _ _ _ _ _ Ht0) as W.
      pose proof (tinv_step K_eq_dec Σ prog Kb HK γ0 γ1 (ORestart n0) Ht0 Hs) as Ht1.
      induction 1 as [|m n fn k b _ IH Hn Hk Hb Ho|n m fn Hn Hp _ IH];
        intros fn0 accn wn γ Hn0 Hl Q Hcr;
        pose proof (quiet_settled K_eq_dec Σ prog Hwf γ
                      (t_wf _ _ _ _ _ (construn_tinv _ _ _ _ Hcr Ht1))
                      (t_inv2 _ _ _ _ _ (construn_tinv _ _ _ _ Hcr Ht1)) Q) as Sγ.
      - (* the restarted fiber is Unloading at [γ1] *)
        destruct (restart_facts) as (g & acc & w & Hg & Hgl & Hg1 & _).
        pose proof (construn_first _ _ _ _ Hcr) as H1; rewrite Hg1 in H1.
        injection H1 as H1; rewrite <- H1 in Hl; discriminate.
      - (* a dependent pins its provider *)
        rewrite Hn in Hn0; injection Hn0 as <-.
        destruct (Nat.eq_dec n m) as [->|Hnm]; [exact (IH fn accn wn γ Hn Hl Q Hcr)|].
        pose proof (Hset n fn Hn) as Sn; unfold Progress.settled_fiber in Sn; rewrite Hl in Sn.
        unfold Calculus.target in Sn; rewrite Hn in Sn.
        destruct (disposed fn); [discriminate|].
        destruct (resolve_in γ0 _ wn k Sn Hk) as (p & Hv & Hkp).
        destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Hfo & _ & _ & Hup).
        unfold Calculus.visible in Hv; rewrite Hb, Hfo in Hv.
        destruct (life fo) as [z|P acco wo|acco wo|acco wo z] eqn:Hlo; cbn in Hv; try discriminate.
        injection Hv as Hp; rewrite Ho in Hfo.
        apply (IH fo acco wo γ Hfo Hlo Q).
        apply (pin m fo acco wo (UProv Σ k (pid b)) n fn Hlo); auto.
        + intros γ' fm u' acc' w z γ'' T Hnγ Hmγ Hlm Hu Hh _; exfalso.
          rewrite (held_by γ' m (u' :: acc') k (pid b) Hu) in Hh; [discriminate|].
          apply (relied_by γ' m n fn k (pid b) (t_wf _ _ _ _ _ T) Hnγ Hnm); rewrite Hl; [reflexivity|].
          rewrite Hp; exact Hkp.
        + apply (gb_init m fo acco wo); auto.
      - (* a child pins its parent *)
        rewrite Hn in Hn0; injection Hn0 as <-.
        destruct (Nat.eq_dec n m) as [->|Hnm]; [exact (IH fn accn wn γ Hn Hl Q Hcr)|].
        destruct (wf_parent _ _ _ _ W n fn m Hn Hp) as (fq & Hq & Hi & Hsp).
        pose proof (Hset m fq Hq) as Sm; unfold Progress.settled_fiber in Sm.
        destruct (life fq) as [z|P accq wq|accq wq|accq wq z] eqn:Hlq;
          try contradiction; try discriminate Hi.
        apply (IH fq accq wq γ Hq Hlq Q).
        apply (pin m fq accq wq (USpawn Σ n) n fn Hlq); auto.
        + intros γ' fm u' acc' w z γ'' _ Hnγ _ _ Hu _ Hun.
          destruct Hu as [ -> | Hu]; [|exact Hu].
          destruct (undo_step_shape γ' γ'' m fm (USpawn Σ n) acc' w z Hun) as (_ & Hx & _).
          rewrite (Hx n eq_refl) in Hnγ; discriminate.
        + apply (gb_init m fq accq wq); auto.
    Qed.
  End Restart.

  (** L5. After a restart at a settled state, every fiber of the actual
      reach that was Active moves in every lifecycle run that ends quiet:
      no such run keeps its record throughout. *)
  Theorem reach_L5 γ0 γ1 n0 n f acc w γ :
    TInv γ0 -> settled Σ prog γ0 -> step γ0 (ORestart n0) = Some γ1 ->
    ConeA γ0 n0 n -> fibers γ0 n = Some f -> life f = Active Σ acc w ->
    quiet K_eq_dec Σ prog γ -> ~ ConstRun n f γ1 γ.
  Proof.
    intros Ht0 Hset Hs Hc Hf Hl Q Hcr.
    exact (moves_all γ0 γ1 n0 Ht0 Hset Hs n Hc f acc w γ Hf Hl Q Hcr).
  Qed.
End ReachTight.
