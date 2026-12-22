(** * Recovery for by-value contributions, through tokens (docs/research/recheck.md 3)

    [Contrib] withdraws a contribution by value: undoing [Contribute e]
    removes one copy of [e]. Two equal contributions from two fibers are
    not revert-independent ([equal_puts_not_revert_independent] in
    [FrozenContrib.v], the same for [Contrib]), so the core recovery
    theorem needs the meeting relation [contrib_rev], which keeps equal
    entries apart. [TokenContrib] withdraws by execution token and meets
    the core theorem under the full [contrib_meet]
    ([token_contrib_recovery]); erasing its tokens gives [Contrib]
    ([accepted_run_erases_to_contrib],
    [withdraw_live_token_erases_to_one_copy]).

    This file lifts that refinement from one operation to whole runs: a
    run of the calculus over [Contrib], and the same labels over
    [TokenContrib], stay related at every step, the shadow execution that
    skips a fiber included ([sim_step]). The by-value recovery theorem
    follows from the token one ([contrib_meet_recovery_tok]): [Contrib]
    gets recovery under [contrib_meet], equal contributions allowed.

    Programs are translated by keeping every operation and turning each
    provision's initial bag into an empty token list, so that route asks
    that provisions start empty ([EmptyP]): an initial entry would need a
    token that no later operation draws.

    Recovery itself no longer needs the simulation.
    [RecoveryAfter.summary_recovery_after] asks revert-independence only
    after the operation ran, which [Contrib] has under the wider
    [ContribConf.vmeet] ([ContribConf.contrib_recovery_perm]).
    [contrib_meet_recovery] and [contrib_noread_recovery] are its special
    cases, for any program, without [EmptyP]. What the simulation still
    shows is that withdrawal by token refines withdrawal by value along
    whole runs. *)

From Stdlib Require Import RelationClasses List PeanoNat Bool Permutation Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Compose Summary
  Listeners Contrib ContribConf TokenContrib.
From Cordis Require EventBus.
Import ListNotations.

Section TokenRefine.
  Context (Tag Name V : Type).
  Context (tag_eq_dec : forall x y : Tag, {x = y} + {x <> y}).
  Context (name_eq_dec : forall x y : Name, {x = y} + {x <> y}).
  Context (v_eq_dec : forall x y : V, {x = y} + {x <> y}).
  Context (public : Name -> bool) (prio : V -> nat).
  Context {K C : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).

  Local Notation E := (Entry Tag Name V).
  Local Notation CS := (Contrib Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).
  Local Notation TS := (TokenContrib Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).
  Local Notation edec := (entry_eq_dec Tag Name V tag_eq_dec name_eq_dec v_eq_dec).
  Local Notation rf := (Listeners.remove_first E edec).
  Local Notation erase := (erase_owned Tag Name V).
  Local Notation wtok := (withdraw_token Tag Name V).
  Local Notation tlive := (token_live Tag Name V).
  Local Notation tuniq := (tokens_unique Tag Name V).

  (** ** Programs *)
  Fixpoint trP (P : @Prog K CS C) : @Prog K TS C :=
    match P with
    | PDone => @PDone K TS C
    | PFail => @PFail K TS C
    | POp k a κ => @POp K TS C k a (fun o => trP (κ o))
    | PProvide k _ P' => @PProvide K TS C k [] (trP P')
    | PSpawn c P' => @PSpawn K TS C c (trP P')
    end.

  (** Provisions start empty. *)
  Inductive EmptyP : @Prog K CS C -> Prop :=
  | ep_done : EmptyP (@PDone K CS C)
  | ep_fail : EmptyP (@PFail K CS C)
  | ep_op k a κ : (forall o, EmptyP (κ o)) -> EmptyP (@POp K CS C k a κ)
  | ep_prov k P : EmptyP P -> EmptyP (@PProvide K CS C k [] P)
  | ep_spawn c P : EmptyP P -> EmptyP (@PSpawn K CS C c P).

  Context (proga : C -> @Component K CS C).
  Definition trC (c : @Component K CS C) : @Component K TS C :=
    @mkComponent K TS C (deps CS c) (provs CS c) (trP (body CS c)) (reacts CS c).
  Definition progc (c : C) : @Component K TS C := trC (proga c).

  Hypothesis Hempty : forall c, EmptyP (body CS (proga c)).

  (** ** The relation between the two states *)
  Local Notation SA := (@State K CS C).
  Local Notation SC := (@State K TS C).
  Local Notation OL := (nat -> option (COp Tag Name V)).

  Inductive URel (ol : OL) : @Undo K CS -> @Undo K TS -> Prop :=
  | ur_put k p t e : ol t = Some (Contribute e) ->
      URel ol (UOp CS k p t (rf e)) (UOp TS k p t (wtok t))
  | ur_read k p t q x : ol t = Some (Read q x) ->
      URel ol (UOp CS k p t (fun s => s)) (UOp TS k p t id)
  | ur_prov k p : URel ol (UProv CS k p) (UProv TS k p)
  | ur_spawn m : URel ol (USpawn CS m) (USpawn TS m).

  Definition LifeRel (ol : OL) (la : @Life K CS C) (lc : @Life K TS C) : Prop :=
    match la, lc with
    | Inactive _ z, Inactive _ z' => z = z'
    | Loading _ Pa acca w, Loading _ Pc accc w' =>
        Pc = trP Pa /\ EmptyP Pa /\ Forall2 (URel ol) acca accc /\ w = w'
    | Active _ acca w, Active _ accc w' => Forall2 (URel ol) acca accc /\ w = w'
    | Unloading _ acca w z, Unloading _ accc w' z' => Forall2 (URel ol) acca accc /\ w = w' /\ z = z'
    | _, _ => False
    end.

  Definition FibRel (ol : OL) (fa : @Fiber K CS C) (fc : @Fiber K TS C) : Prop :=
    comp CS fa = comp TS fc /\ parent CS fa = parent TS fc /\ disposed CS fa = disposed TS fc /\
    LifeRel ol (life CS fa) (life TS fc).

  Definition FibOpt (ol : OL) (oa : option (@Fiber K CS C)) (oc : option (@Fiber K TS C)) : Prop :=
    match oa, oc with
    | Some fa, Some fc => FibRel ol fa fc
    | None, None => True
    | _, _ => False
    end.

  Definition BindOpt (oa : option (@Binding CS)) (oc : option (@Binding TS)) : Prop :=
    match oa, oc with
    | Some ba, Some bc => pid CS ba = pid TS bc /\ owner CS ba = owner TS bc /\
                          Permutation (erase (bst TS bc)) (bst CS ba)
    | None, None => True
    | _, _ => False
    end.

  Definition StoreOpt (oa : option (St CS)) (oc : option (St TS)) : Prop :=
    match oa, oc with
    | Some sa, Some sc => Permutation (erase sc) sa
    | None, None => True
    | _, _ => False
    end.

  (** Owned states with unique tokens, all drawn before [N]. *)
  Definition OwnedOk (N : nat) (s : St TS) : Prop :=
    tuniq s /\ forall t e, In (t, e) s -> t < N.

  Fixpoint utoks (l : list (@Undo K TS)) : list nat :=
    match l with
    | [] => []
    | UOp _ _ _ t _ :: r => t :: utoks r
    | _ :: r => utoks r
    end.

  Variable n : nat.

  Record Sim (γa : SA) (γc : SC) (σa : Store CS) (σc : Store TS) : Prop := {
    sm_next : next CS γa = next TS γc;
    sm_oplog : forall t, oplog CS γa t = oplog TS γc t;
    sm_fib : forall m, FibOpt (oplog TS γc) (fibers CS γa m) (fibers TS γc m);
    sm_bind : forall k, BindOpt (binds CS γa k) (binds TS γc k);
    sm_store : forall k, StoreOpt (σa k) (σc k);
    sm_nodup : forall m f, fibers TS γc m = Some f -> NoDup (utoks (acc_of TS (life TS f)));
    sm_btok : forall k b, binds TS γc k = Some b -> OwnedOk (next TS γc) (bst TS b);
    sm_stok : forall k s, σc k = Some s -> OwnedOk (next TS γc) s;
    sm_pend : forall m f k p t e,
      fibers TS γc m = Some f -> In (UOp TS k p t (wtok t)) (acc_of TS (life TS f)) ->
      oplog TS γc t = Some (Contribute e) ->
      forall b, binds TS γc k = Some b -> pid TS b = p ->
        In (t, e) (bst TS b) /\ (m <> n -> forall s, σc k = Some s -> In (t, e) s)
  }.
  Lemma existsb_ext {A} (f g : A -> bool) l : (forall x, f x = g x) -> existsb f l = existsb g l.
  Proof. intros H; induction l as [|x l IH]; cbn; [reflexivity | rewrite H, IH; reflexivity]. Qed.

  (** ** The derived notions agree *)
  Section Derived.
    Variable ol : OL.
    Variables (γa : SA) (γc : SC).
    Hypothesis Hnext : next CS γa = next TS γc.
    Hypothesis Hfib : forall m, FibOpt ol (fibers CS γa m) (fibers TS γc m).
    Hypothesis Hbind : forall k, BindOpt (binds CS γa k) (binds TS γc k).

    Lemma life_kind_eq fa fc :
      FibRel ol fa fc ->
      is_active CS (life CS fa) = is_active TS (life TS fc) /\
      is_installed CS (life CS fa) = is_installed TS (life TS fc) /\
      view_of CS (life CS fa) = view_of TS (life TS fc).
    Proof.
      intros (_ & _ & _ & L).
      destruct (life CS fa), (life TS fc); cbn in L |- *; try contradiction;
        repeat match goal with H : _ /\ _ |- _ => destruct H end; subst; auto.
    Qed.

    Lemma visible_eq k : visible CS γa k = visible TS γc k.
    Proof.
      unfold visible; pose proof (Hbind k) as B.
      destruct (binds CS γa k) as [ba|], (binds TS γc k) as [bc|]; cbn in B; try contradiction; [|reflexivity].
      destruct B as (Ep & Eo & _); rewrite Eo.
      pose proof (Hfib (owner TS bc)) as F.
      destruct (fibers CS γa (owner TS bc)) as [fa|], (fibers TS γc (owner TS bc)) as [fc|];
        cbn in F; try contradiction; [|reflexivity].
      rewrite (proj1 (life_kind_eq fa fc F)), Ep; reflexivity.
    Qed.

    Lemma resolve_eq ks : Calculus.resolve CS γa ks = Calculus.resolve TS γc ks.
    Proof.
      induction ks as [|k ks IH]; [reflexivity|]; cbn.
      rewrite visible_eq, IH; reflexivity.
    Qed.

    Lemma target_eq m : target CS proga γa m = target TS progc γc m.
    Proof.
      unfold target; pose proof (Hfib m) as F.
      destruct (fibers CS γa m) as [fa|], (fibers TS γc m) as [fc|]; cbn in F; try contradiction; [|reflexivity].
      destruct F as (Ec & _ & Ed & _); rewrite Ed, <- Ec.
      destruct (disposed TS fc); [reflexivity|].
      apply resolve_eq.
    Qed.

    Lemma target_is_eq m w : target_is K_eq_dec CS proga γa m w = target_is K_eq_dec TS progc γc m w.
    Proof. unfold target_is; rewrite target_eq; reflexivity. Qed.

    Lemma resolves_eq m p : resolves CS γa m p = resolves TS γc m p.
    Proof.
      unfold resolves; pose proof (Hfib m) as F.
      destruct (fibers CS γa m) as [fa|], (fibers TS γc m) as [fc|]; cbn in F; try contradiction; [|reflexivity].
      destruct (life_kind_eq fa fc F) as (_ & Ei & Ev); rewrite Ei, Ev; reflexivity.
    Qed.

    Lemma names_eq : names CS γa = names TS γc.
    Proof. unfold names; rewrite Hnext; reflexivity. Qed.

    Lemma relied_eq m p : relied CS γa m p = relied TS γc m p.
    Proof.
      unfold relied; rewrite names_eq.
      apply existsb_ext; intros x; rewrite (resolves_eq x); reflexivity.
    Qed.

    Lemma held_eq m acca accc :
      Forall2 (URel ol) acca accc -> held CS γa m acca = held TS γc m accc.
    Proof.
      intros F; unfold held.
      induction F as [|ua uc acca accc U _ IH]; [reflexivity|]; cbn.
      rewrite IH; destruct U; cbn; try reflexivity.
      rewrite relied_eq; reflexivity.
    Qed.

    Lemma has_child_eq m : has_child CS γa m = has_child TS γc m.
    Proof.
      unfold has_child; rewrite names_eq; apply existsb_ext; intros x.
      pose proof (Hfib x) as F.
      destruct (fibers CS γa x) as [fa|], (fibers TS γc x) as [fc|]; cbn in F; try contradiction; [|reflexivity].
      destruct F as (_ & Ep & _); rewrite Ep; reflexivity.
    Qed.

    Lemma conflict_eq c : conflict K_eq_dec CS proga γa c = conflict K_eq_dec TS progc γc c.
    Proof.
      unfold conflict; rewrite names_eq; apply existsb_ext; intros x.
      pose proof (Hfib x) as F.
      destruct (fibers CS γa x) as [fa|], (fibers TS γc x) as [fc|]; cbn in F; try contradiction; [|reflexivity].
      destruct F as (Ec & _); rewrite Ec; reflexivity.
    Qed.

    Lemma may_step_eq m Pa w : may_step K_eq_dec CS proga γa m Pa w = may_step K_eq_dec TS progc γc m (trP Pa) w.
    Proof. destruct Pa; cbn; [apply target_is_eq | reflexivity ..]. Qed.
  End Derived.

  (** ** Lists and tokens *)
  Lemma rf_perm2 e l l' : Permutation l l' -> Permutation (rf e l) (rf e l').
  Proof.
    intros P; destruct (in_dec edec e l) as [I|N].
    - apply (Permutation_cons_inv (a := e)).
      transitivity l; [symmetry; apply Listeners.rf_perm, I|].
      transitivity l'; [exact P | apply Listeners.rf_perm, (Permutation_in _ P I)].
    - rewrite (Listeners.rf_notin E edec e l N), (Listeners.rf_notin E edec e l'); [exact P|].
      intros I; apply N, (Permutation_in _ (Permutation_sym P) I).
  Qed.

  Lemma ook_nil N : OwnedOk N [].
  Proof. split; [constructor | intros t e []]. Qed.

  Lemma ook_mono N N' s : N <= N' -> OwnedOk N s -> OwnedOk N' s.
  Proof. intros HN [U B]; split; [exact U | intros t e I; specialize (B t e I); lia]. Qed.

  Lemma ook_cons N s e : OwnedOk N s -> OwnedOk (S N) ((N, e) :: s).
  Proof.
    intros [U B]; split.
    - unfold tokens_unique in *; cbn; constructor; [|exact U].
      intros I; apply in_map_iff in I as ([t e'] & Et & I); cbn in Et; subst t.
      specialize (B N e' I); lia.
    - intros t e' [E'|I]; [injection E' as <- _; lia | specialize (B t e' I); lia].
  Qed.

  Lemma ook_wtok N s t : OwnedOk N s -> OwnedOk N (wtok t s).
  Proof.
    intros [U B]; split; [apply withdraw_preserves_unique_ownership, U|].
    intros t' e I; unfold withdraw_token, EventBus.remove_tok in I.
    apply filter_In in I as [I _]; exact (B t' e I).
  Qed.

  Lemma live_fresh N s : OwnedOk N s -> tlive N s = false.
  Proof.
    intros [_ B]; destruct (tlive N s) eqn:E; [|reflexivity].
    apply token_live_iff in E; apply in_map_iff in E as ([t e] & Et & I); cbn in Et; subst t.
    specialize (B N e I); lia.
  Qed.

  Lemma in_wtok t t' e s : t <> t' -> In (t, e) s -> In (t, e) (wtok t' s).
  Proof.
    intros Hne I; unfold withdraw_token, EventBus.remove_tok; apply filter_In; split; [exact I|].
    cbn; destruct (Nat.eqb_spec t t'); [contradiction | reflexivity].
  Qed.

  (** ** Updating the fibers *)
  Lemma fibopt_upd ol (Fa : nat -> option (@Fiber K CS C)) (Fc : nat -> option (@Fiber K TS C)) m oa oc :
    (forall x, FibOpt ol (Fa x) (Fc x)) -> FibOpt ol oa oc ->
    forall x, FibOpt ol (fupd CS Fa m oa x) (fupd TS Fc m oc x).
  Proof. intros H Ho x; unfold fupd; destruct (Nat.eqb x m); [exact Ho | apply H]. Qed.

  Lemma fibrel_life ol fa fc la lc :
    FibRel ol fa fc -> LifeRel ol la lc ->
    FibRel ol (mkFiber CS (comp CS fa) (parent CS fa) (disposed CS fa) la)
              (mkFiber TS (comp TS fc) (parent TS fc) (disposed TS fc) lc).
  Proof. intros (Ec & Ep & Ed & _) L; repeat split; cbn; auto. Qed.

  Lemma uop_utoks k p t g l : In (UOp TS k p t g) l -> In t (utoks l).
  Proof.
    induction l as [|u l IH]; intros I; [destruct I|].
    destruct I as [E'|I]; [subst u; cbn; left; reflexivity|].
    destruct u; cbn; [right|..]; exact (IH I).
  Qed.

  (** The relations read the operation log only at the tokens the
      accumulators hold. *)
  Lemma urel_ext ol ol' ua uc : URel ol ua uc ->
    (forall k p t g, uc = UOp TS k p t g -> ol' t = ol t) -> URel ol' ua uc.
  Proof.
    intros U H; destruct U as [k p t e Ho|k p t q x Ho|k p|m].
    - apply ur_put; rewrite (H k p t _ eq_refl); exact Ho.
    - eapply ur_read; rewrite (H k p t _ eq_refl); exact Ho.
    - apply ur_prov.
    - apply ur_spawn.
  Qed.

  Lemma accrel_ext ol ol' la lc : Forall2 (URel ol) la lc ->
    (forall k p t g, In (UOp TS k p t g) lc -> ol' t = ol t) -> Forall2 (URel ol') la lc.
  Proof.
    intros F; induction F as [|ua uc la lc U F IH]; intros H; constructor.
    - apply (urel_ext ol); [exact U | intros k p t g ->; apply (H k p t g); left; reflexivity].
    - apply IH; intros k p t g I; apply (H k p t g); right; exact I.
  Qed.

  Lemma liferel_ext ol ol' la lc : LifeRel ol la lc ->
    (forall k p t g, In (UOp TS k p t g) (acc_of TS lc) -> ol' t = ol t) -> LifeRel ol' la lc.
  Proof.
    intros L H; destruct la, lc; cbn in L, H |- *; try contradiction; try exact L;
      repeat match goal with Hx : _ /\ _ |- _ => destruct Hx end;
      repeat split; try assumption; apply (accrel_ext ol); assumption.
  Qed.

  Lemma fibopt_ext ol ol' oa oc : FibOpt ol oa oc ->
    (forall f, oc = Some f -> forall k p t g, In (UOp TS k p t g) (acc_of TS (life TS f)) -> ol' t = ol t) ->
    FibOpt ol' oa oc.
  Proof.
    intros F H; destruct oa as [fa|], oc as [fc|]; cbn in F |- *; try contradiction; [|exact I].
    destruct F as (? & ? & ? & L); repeat split; try assumption.
    apply (liferel_ext ol); [exact L | exact (H fc eq_refl)].
  Qed.

  (** Every operation undo item of the new fibers was held by the same
      fiber before, and each accumulator keeps its tokens distinct. *)
  Definition Hit (F F' : nat -> option (@Fiber K TS C)) : Prop :=
    forall m f', F' m = Some f' ->
      NoDup (utoks (acc_of TS (life TS f'))) /\
      forall k p t g, In (UOp TS k p t g) (acc_of TS (life TS f')) ->
        exists f, F m = Some f /\ In (UOp TS k p t g) (acc_of TS (life TS f)).

  Lemma hit_refl F : (forall m f, F m = Some f -> NoDup (utoks (acc_of TS (life TS f)))) -> Hit F F.
  Proof. intros H m f' E; split; [exact (H m f' E) | intros k p t g I; exists f'; auto]. Qed.

  Lemma hit_upd F F1 x o :
    Hit F F1 ->
    (forall f', o = Some f' -> NoDup (utoks (acc_of TS (life TS f'))) /\
       forall k p t g, In (UOp TS k p t g) (acc_of TS (life TS f')) ->
         exists f, F x = Some f /\ In (UOp TS k p t g) (acc_of TS (life TS f))) ->
    Hit F (fupd TS F1 x o).
  Proof.
    intros H Ho m f'; unfold fupd; destruct (Nat.eqb_spec m x) as [->|_]; [apply Ho | apply H].
  Qed.

  Lemma sim_frame γa γc σa σc (γa' : SA) (γc' : SC) :
    Sim γa γc σa σc ->
    next CS γa' = next TS γc' -> next TS γc <= next TS γc' ->
    (forall t, oplog CS γa' t = oplog CS γa t) -> (forall t, oplog TS γc' t = oplog TS γc t) ->
    (forall k, binds CS γa' k = binds CS γa k) -> (forall k, binds TS γc' k = binds TS γc k) ->
    (forall m, FibOpt (oplog TS γc) (fibers CS γa' m) (fibers TS γc' m)) ->
    Hit (fibers TS γc) (fibers TS γc') ->
    Sim γa' γc' σa σc.
  Proof.
    intros S Hn HN Hoa Hoc Hba Hbc HF Hit.
    split.
    - exact Hn.
    - intros t; rewrite Hoa, Hoc; apply (sm_oplog _ _ _ _ S).
    - intros m; apply (fibopt_ext (oplog TS γc)); [exact (HF m) | intros f _ k p t g _; apply Hoc].
    - intros k; rewrite Hba, Hbc; apply (sm_bind _ _ _ _ S).
    - apply (sm_store _ _ _ _ S).
    - intros m f' H; exact (proj1 (Hit m f' H)).
    - intros k b H; rewrite Hbc in H; exact (ook_mono _ _ _ HN (sm_btok _ _ _ _ S k b H)).
    - intros k s0 H; exact (ook_mono _ _ _ HN (sm_stok _ _ _ _ S k s0 H)).
    - intros m f' k p t e H I Ho b Hb Hp.
      destruct (proj2 (Hit m f' H) k p t (wtok t) I) as (f & Hf & If).
      rewrite Hoc in Ho; rewrite Hbc in Hb.
      exact (sm_pend _ _ _ _ S m f k p t e Hf If Ho b Hb Hp).
  Qed.

  Lemma sim_hit γa γc σa σc : Sim γa γc σa σc -> Hit (fibers TS γc) (fibers TS γc).
  Proof. intros S; apply hit_refl, (sm_nodup _ _ _ _ S). Qed.

  (** [x]'s life changes; its accumulator keeps only what it had. *)
  Lemma sim_setlife γa γc σa σc x fa fc la lc :
    Sim γa γc σa σc -> fibers CS γa x = Some fa -> fibers TS γc x = Some fc ->
    LifeRel (oplog TS γc) la lc -> NoDup (utoks (acc_of TS lc)) ->
    (forall k p t g, In (UOp TS k p t g) (acc_of TS lc) -> In (UOp TS k p t g) (acc_of TS (life TS fc))) ->
    Sim (set_life CS γa x fa la) (set_life TS γc x fc lc) σa σc.
  Proof.
    intros S Ea Ec L N Hs.
    apply (sim_frame γa γc); [exact S | apply (sm_next _ _ _ _ S) | apply le_n
      | reflexivity | reflexivity | reflexivity | reflexivity | |].
    - cbn [set_life set_fiber with_fibers Calculus.fibers].
      apply fibopt_upd; [apply (sm_fib _ _ _ _ S)|]; cbn.
      pose proof (sm_fib _ _ _ _ S x) as F; rewrite Ea, Ec in F.
      exact (fibrel_life _ fa fc la lc F L).
    - cbn [set_life set_fiber with_fibers Calculus.fibers].
      apply hit_upd; [exact (sim_hit _ _ _ _ S)|].
      intros f' [= <-]; cbn; split; [exact N|].
      intros k p t g I; exists fc; split; [exact Ec | exact (Hs k p t g I)].
  Qed.

  Lemma sim_dispose γa γc σa σc x fa fc :
    Sim γa γc σa σc -> fibers CS γa x = Some fa -> fibers TS γc x = Some fc ->
    Sim (set_fiber CS γa x (mkFiber CS (comp CS fa) (parent CS fa) true (life CS fa)))
        (set_fiber TS γc x (mkFiber TS (comp TS fc) (parent TS fc) true (life TS fc))) σa σc.
  Proof.
    intros S Ea Ec.
    pose proof (sm_fib _ _ _ _ S x) as F; rewrite Ea, Ec in F.
    apply (sim_frame γa γc); [exact S | apply (sm_next _ _ _ _ S) | apply le_n
      | reflexivity | reflexivity | reflexivity | reflexivity | |].
    - cbn [set_fiber with_fibers Calculus.fibers].
      apply fibopt_upd; [apply (sm_fib _ _ _ _ S)|]; cbn.
      destruct F as (? & ? & _ & L); repeat split; auto.
    - cbn [set_fiber with_fibers Calculus.fibers].
      apply hit_upd; [exact (sim_hit _ _ _ _ S)|].
      intros f' [= <-]; cbn; split; [exact (sm_nodup _ _ _ _ S x fc Ec)|].
      intros k p t g I; exists fc; split; [exact Ec | exact I].
  Qed.

  (** A new inactive fiber under the next name. *)
  Lemma sim_spawn γa γc σa σc c po :
    Sim γa γc σa σc ->
    Sim (bump CS (with_fibers CS γa (fupd CS (fibers CS γa) (next CS γa)
           (Some (mkFiber CS c po false (Inactive CS None))))))
        (bump TS (with_fibers TS γc (fupd TS (fibers TS γc) (next TS γc)
           (Some (mkFiber TS c po false (Inactive TS None)))))) σa σc.
  Proof.
    intros S; rewrite (sm_next _ _ _ _ S).
    apply (sim_frame γa γc); [exact S | cbn; rewrite (sm_next _ _ _ _ S); reflexivity | cbn; lia
      | reflexivity | reflexivity | reflexivity | reflexivity | |].
    - cbn [bump with_fibers Calculus.fibers].
      apply fibopt_upd; [apply (sm_fib _ _ _ _ S)|]; cbn; repeat split.
    - cbn [bump with_fibers Calculus.fibers].
      apply hit_upd; [exact (sim_hit _ _ _ _ S)|].
      intros f' [= <-]; cbn; split; [constructor | intros k p t g []].
  Qed.

  Lemma sim_remove γa γc σa σc x :
    Sim γa γc σa σc ->
    Sim (with_fibers CS γa (fupd CS (fibers CS γa) x None))
        (with_fibers TS γc (fupd TS (fibers TS γc) x None)) σa σc.
  Proof.
    intros S.
    apply (sim_frame γa γc); [exact S | apply (sm_next _ _ _ _ S) | apply le_n
      | reflexivity | reflexivity | reflexivity | reflexivity | |].
    - cbn [with_fibers Calculus.fibers]; apply fibopt_upd; [apply (sm_fib _ _ _ _ S) | exact I].
    - cbn [with_fibers Calculus.fibers]; apply hit_upd; [exact (sim_hit _ _ _ _ S) | discriminate].
  Qed.

  (** ** The steps that touch bindings *)
  Local Notation res := (Contrib.resolve Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).

  Ltac nrm := cbn [set_life set_fiber with_fibers with_binds bump log_op log_ini shadow_apply
    Calculus.next Calculus.binds Calculus.fibers Calculus.oplog Calculus.inilog
    Calculus.life Calculus.comp Calculus.parent Calculus.disposed
    Calculus.pid Calculus.owner Calculus.bst] in *.

  Lemma runC_read q y t s : @run TS (Read q y) t s = Some (s, id, Some (res (erase s) q y)).
  Proof. reflexivity. Qed.

  Lemma runC_put e t s : tlive t s = false ->
    @run TS (Contribute e) t s = Some ((t, e) :: s, wtok t, None).
  Proof.
    intros H.
    change (@run TS (Contribute e) t s) with (if tlive t s then @None (St TS * (St TS -> St TS) * Out TS) else Some ((t, e) :: s, wtok t, None)).
    rewrite H; reflexivity.
  Qed.

  Lemma fupd_src (F : nat -> option (@Fiber K TS C)) x fx m f' :
    fupd TS F x (Some fx) m = Some f' -> (m = x /\ f' = fx) \/ (m <> x /\ F m = Some f').
  Proof.
    unfold fupd; destruct (Nat.eqb_spec m x) as [->|H]; [intros [= <-]; left; auto | intros E; right; auto].
  Qed.

  Lemma tok_lt γc m f k p t g :
    Prov TS progc γc -> fibers TS γc m = Some f -> In (UOp TS k p t g) (acc_of TS (life TS f)) ->
    p < next TS γc /\ t < next TS γc.
  Proof. intros PV Hf I; destruct (proj2 (pv_fib _ _ _ PV m f Hf) k p t g I) as (Hp & Ht & _); auto. Qed.

  Lemma utoks_in t l : In t (utoks l) -> exists k p g, In (UOp TS k p t g) l.
  Proof.
    induction l as [|u l IH]; [intros []|].
    destruct u as [k p t' g|k p|m]; cbn; intros I.
    - destruct I as [<-|I]; [exists k, p, g; left; reflexivity|].
      destruct (IH I) as (k' & p' & g' & J); exists k', p', g'; right; exact J.
    - destruct (IH I) as (k' & p' & g' & J); exists k', p', g'; right; exact J.
    - destruct (IH I) as (k' & p' & g' & J); exists k', p', g'; right; exact J.
  Qed.

  Lemma tok_ne γc x fc u accc m f k' p' t' g' :
    Prov TS progc γc -> fibers TS γc x = Some fc -> acc_of TS (life TS fc) = u :: accc ->
    NoDup (utoks (u :: accc)) -> fibers TS γc m = Some f ->
    In (UOp TS k' p' t' g') (acc_of TS (life TS f)) -> (m = x -> In (UOp TS k' p' t' g') accc) ->
    forall k p t g, u = UOp TS k p t g -> t' <> t.
  Proof.
    intros PV Ec Ac Nd Hf I Hx k p t g -> E; subst t'.
    destruct (Nat.eq_dec m x) as [->|Hmx].
    - cbn in Nd; inversion Nd as [|? ? Nt _]; apply Nt.
      exact (uop_utoks _ _ _ _ _ (Hx eq_refl)).
    - apply (pv_tok _ _ _ PV m x f fc k' p' g' k p g t Hmx Hf Ec I); rewrite Ac; left; reflexivity.
  Qed.

  Lemma urel_op ol k p t ga gc :
    URel ol (UOp CS k p t ga) (UOp TS k p t gc) ->
    (forall N s, OwnedOk N s -> OwnedOk N (gc s)) /\
    (forall t' e' s, t' <> t -> In (t', e') s -> In (t', e') (gc s)) /\
    (forall sa sc, tuniq sc -> Permutation (erase sc) sa ->
       (forall e, ol t = Some (Contribute e) -> In (t, e) sc) ->
       Permutation (erase (gc sc)) (ga sa)) /\
    (forall e, ol t = Some (Contribute e) -> gc = wtok t).
  Proof.
    intros U; inversion U as [k' p' t' e Ho|k' p' t' q y Ho| |]; subst.
    - split; [|split; [|split]].
      + intros N1 s1; apply ook_wtok.
      + intros t1 e1 s0 Hne I; exact (in_wtok _ _ _ _ Hne I).
      + intros sa sc Hu P Hin.
        transitivity (rf e (erase sc));
          [apply withdraw_live_token_erases_to_one_copy; [exact Hu | apply Hin, Ho] | apply rf_perm2, P].
      + intros; reflexivity.
    - split; [|split; [|split]].
      + intros N1 s1 H1; exact H1.
      + intros t1 e1 s0 _ I; exact I.
      + intros sa sc _ P _; exact P.
      + intros e0 E; rewrite E in Ho; discriminate.
  Qed.

  (** Undo of an operation at a binding it still applies to. *)
  Lemma sim_undo γa γc σa σc x fa fc k p t ga gc acca accc w z ba bc pa oa :
    Prov TS progc γc -> Sim γa γc σa σc ->
    fibers CS γa x = Some fa -> fibers TS γc x = Some fc ->
    life TS fc = Unloading TS (UOp TS k p t gc :: accc) w z ->
    URel (oplog TS γc) (UOp CS k p t ga) (UOp TS k p t gc) ->
    Forall2 (URel (oplog TS γc)) acca accc ->
    binds CS γa k = Some ba -> binds TS γc k = Some bc -> pid TS bc = p ->
    pa = pid TS bc -> oa = owner TS bc ->
    Sim (set_life CS (with_binds CS γa (bupd K_eq_dec CS (binds CS γa) k
           (Some (mkBinding CS pa oa (ga (bst CS ba)))))) x fa (Unloading CS acca w z))
        (set_life TS (with_binds TS γc (bupd K_eq_dec TS (binds TS γc) k
           (Some (mkBinding TS (pid TS bc) (owner TS bc) (gc (bst TS bc)))))) x fc (Unloading TS accc w z))
        (shadow_apply K_eq_dec CS n (EvInv CS x k ga) σa)
        (shadow_apply K_eq_dec TS n (EvInv TS x k gc) σc).
  Proof.
    intros PV S Ea Ec Lc U FA Ba Bc Hp -> ->.
    pose proof (sm_bind _ _ _ _ S k) as Bk; rewrite Ba, Bc in Bk; destruct Bk as (Ep & Eo & Pb).
    destruct (urel_op _ _ _ _ _ _ U) as (G1 & G2 & G3 & G4).
    pose proof (sm_nodup _ _ _ _ S x fc Ec) as Nx; rewrite Lc in Nx.
    assert (Hin : In (UOp TS k p t gc) (acc_of TS (life TS fc))) by (rewrite Lc; left; reflexivity).
    assert (Hhead : forall e, oplog TS γc t = Some (Contribute e) ->
      In (t, e) (bst TS bc) /\ (x <> n -> forall s, σc k = Some s -> In (t, e) s)).
    { intros e Ho; pose proof (G4 e Ho) as E'; subst gc.
      exact (sm_pend _ _ _ _ S x fc k p t e Ec Hin Ho bc Bc Hp). }
    assert (Hne : forall m f k' p' t' g', fibers TS γc m = Some f ->
      In (UOp TS k' p' t' g') (acc_of TS (life TS f)) -> (m = x -> In (UOp TS k' p' t' g') accc) -> t' <> t).
    { intros m f k' p' t' g' Hf I Hx.
      exact (tok_ne γc x fc _ accc m f k' p' t' g' PV Ec ltac:(rewrite Lc; reflexivity) Nx Hf I Hx k p t gc eq_refl). }
    split; nrm.
    - exact (sm_next _ _ _ _ S).
    - exact (sm_oplog _ _ _ _ S).
    - apply fibopt_upd; [exact (sm_fib _ _ _ _ S)|].
      pose proof (sm_fib _ _ _ _ S x) as F; rewrite Ea, Ec in F.
      apply (fibrel_life _ fa fc); [exact F | cbn; auto].
    - intros k'; unfold bupd, keqb; cbv beta; destruct (K_eq_dec k' k) as [->|Hk]; [|exact (sm_bind _ _ _ _ S k')].
      cbn; split; [reflexivity|]; split; [reflexivity|].
      apply G3; [exact (proj1 (sm_btok _ _ _ _ S k bc Bc)) | exact Pb | intros e Ho; exact (proj1 (Hhead e Ho))].
    - intros k'; destruct (Nat.eqb_spec x n) as [Exn|Exn]; [exact (sm_store _ _ _ _ S k')|].
      unfold supd, keqb; cbv beta; destruct (K_eq_dec k' k) as [->|Hk]; [|exact (sm_store _ _ _ _ S k')].
      pose proof (sm_store _ _ _ _ S k) as Sk.
      destruct (σa k) as [sa|], (σc k) as [sc|] eqn:Sc; cbn in Sk |- *; try contradiction; [|exact I].
      apply G3; [exact (proj1 (sm_stok _ _ _ _ S k sc Sc)) | exact Sk | intros e Ho; exact (proj2 (Hhead e Ho) Exn sc eq_refl)].
    - intros m f' Hf'; destruct (fupd_src _ _ _ _ _ Hf') as [(-> & ->)|(_ & Hf)];
        [cbn in Nx |- *; inversion Nx; assumption | exact (sm_nodup _ _ _ _ S m f' Hf)].
    - intros k' b; unfold bupd, keqb; cbv beta; destruct (K_eq_dec k' k) as [->|Hk].
      + intros [= <-]; apply G1, (sm_btok _ _ _ _ S k bc Bc).
      + exact (sm_btok _ _ _ _ S k' b).
    - intros k' s0; destruct (Nat.eqb_spec x n) as [Exn|Exn]; [exact (sm_stok _ _ _ _ S k' s0)|].
      unfold supd, keqb; cbv beta; destruct (K_eq_dec k' k) as [->|Hk]; [|exact (sm_stok _ _ _ _ S k' s0)].
      destruct (σc k) as [sc|] eqn:Sc; cbn; [intros [= <-]; apply G1, (sm_stok _ _ _ _ S k sc Sc) | discriminate].
    - intros m f' k' p' t' e' Hf' I Ho b.
      assert (Src : exists f, fibers TS γc m = Some f /\
                In (UOp TS k' p' t' (wtok t')) (acc_of TS (life TS f)) /\ t' <> t).
      { destruct (fupd_src _ _ _ _ _ Hf') as [(-> & ->)|(Hmx & Hf)].
        - cbn in I.
          assert (I' : In (UOp TS k' p' t' (wtok t')) (acc_of TS (life TS fc))) by (rewrite Lc; right; exact I).
          exists fc; split; [exact Ec|]; split; [exact I'|].
          exact (Hne x fc k' p' t' _ Ec I' (fun _ => I)).
        - exists f'; split; [exact Hf|]; split; [exact I|].
          exact (Hne m f' k' p' t' _ Hf I (fun E => False_ind _ (Hmx E))). }
      destruct Src as (f & Hf & If & Htne).
      destruct (Nat.eqb_spec x n) as [Exn|Exn]; unfold bupd, supd, keqb; cbv beta;
        destruct (K_eq_dec k' k) as [->|Hk].
      + intros [= <-] Hpb; cbn in Hpb.
        destruct (sm_pend _ _ _ _ S m f k p' t' e' Hf If Ho bc Bc Hpb) as [Ib Is].
        split; [apply G2; [exact Htne | exact Ib] | exact Is].
      + exact (sm_pend _ _ _ _ S m f k' p' t' e' Hf If Ho b).
      + intros [= <-] Hpb; cbn in Hpb.
        destruct (sm_pend _ _ _ _ S m f k p' t' e' Hf If Ho bc Bc Hpb) as [Ib Is].
        split; [apply G2; [exact Htne | exact Ib]|].
        intros Hmn s0; destruct (σc k) as [sc|] eqn:Sc; cbn; [|discriminate].
        intros [= <-]; apply G2; [exact Htne | exact (Is Hmn sc eq_refl)].
      + exact (sm_pend _ _ _ _ S m f k' p' t' e' Hf If Ho b).
  Qed.

  (** Undo of a provision that removes its binding. *)
  Lemma sim_unprov γa γc σa σc x fa fc k p acca accc w z :
    Sim γa γc σa σc ->
    fibers CS γa x = Some fa -> fibers TS γc x = Some fc ->
    life TS fc = Unloading TS (UProv TS k p :: accc) w z ->
    Forall2 (URel (oplog TS γc)) acca accc ->
    Sim (set_life CS (with_binds CS γa (bupd K_eq_dec CS (binds CS γa) k None)) x fa (Unloading CS acca w z))
        (set_life TS (with_binds TS γc (bupd K_eq_dec TS (binds TS γc) k None)) x fc (Unloading TS accc w z))
        (shadow_apply K_eq_dec CS n (EvRemove CS k) σa) (shadow_apply K_eq_dec TS n (EvRemove TS k) σc).
  Proof.
    intros S Ea Ec Lc FA.
    pose proof (sm_nodup _ _ _ _ S x fc Ec) as Nx; rewrite Lc in Nx; cbn in Nx.
    split; nrm.
    - exact (sm_next _ _ _ _ S).
    - exact (sm_oplog _ _ _ _ S).
    - apply fibopt_upd; [exact (sm_fib _ _ _ _ S)|].
      pose proof (sm_fib _ _ _ _ S x) as F; rewrite Ea, Ec in F.
      apply (fibrel_life _ fa fc); [exact F | cbn; auto].
    - intros k'; unfold bupd, keqb; cbv beta; destruct (K_eq_dec k' k); [exact I | exact (sm_bind _ _ _ _ S k')].
    - intros k'; unfold supd, keqb; cbv beta; destruct (K_eq_dec k' k); [exact I | exact (sm_store _ _ _ _ S k')].
    - intros m f' Hf'; destruct (fupd_src _ _ _ _ _ Hf') as [(-> & ->)|(_ & Hf)];
        [exact Nx | exact (sm_nodup _ _ _ _ S m f' Hf)].
    - intros k' b; unfold bupd, keqb; cbv beta; destruct (K_eq_dec k' k); [discriminate | apply (sm_btok _ _ _ _ S)].
    - intros k' s0; unfold supd, keqb; cbv beta; destruct (K_eq_dec k' k); [discriminate | apply (sm_stok _ _ _ _ S)].
    - intros m f' k' p' t' e' Hf' I Ho b.
      unfold bupd, supd, keqb; cbv beta; destruct (K_eq_dec k' k); [discriminate|].
      intros Hb; destruct (fupd_src _ _ _ _ _ Hf') as [(-> & ->)|(_ & Hf)].
      + cbn in I.
        exact (sm_pend _ _ _ _ S x fc k' p' t' e' Ec ltac:(rewrite Lc; right; exact I) Ho b Hb).
      + exact (sm_pend _ _ _ _ S m f' k' p' t' e' Hf I Ho b Hb).
  Qed.

  (** A provision creates a binding under a fresh name. *)
  Lemma sim_provide γa γc σa σc x fa fc k P acca accc w :
    Prov TS progc γc -> Sim γa γc σa σc ->
    fibers CS γa x = Some fa -> fibers TS γc x = Some fc ->
    acc_of TS (life TS fc) = accc ->
    EmptyP P -> Forall2 (URel (oplog TS γc)) acca accc ->
    binds CS γa k = None -> binds TS γc k = None ->
    Sim (set_life CS (bump CS (log_ini CS (with_binds CS γa (bupd K_eq_dec CS (binds CS γa) k
            (Some (mkBinding CS (next CS γa) x [])))) (next CS γa) [])) x fa
           (Loading CS P (UProv CS k (next CS γa) :: acca) w))
        (set_life TS (bump TS (log_ini TS (with_binds TS γc (bupd K_eq_dec TS (binds TS γc) k
            (Some (mkBinding TS (next TS γc) x [])))) (next TS γc) [])) x fc
           (Loading TS (trP P) (UProv TS k (next TS γc) :: accc) w))
        (shadow_apply K_eq_dec CS n (EvCreate CS k []) σa)
        (shadow_apply K_eq_dec TS n (EvCreate TS k []) σc).
  Proof.
    intros PV S Ea Ec Ac EP FA Ba Bc.
    pose proof (sm_next _ _ _ _ S) as HN.
    pose proof (sm_nodup _ _ _ _ S x fc Ec) as Nx; rewrite Ac in Nx.
    split; nrm.
    - rewrite HN; reflexivity.
    - exact (sm_oplog _ _ _ _ S).
    - apply fibopt_upd; [exact (sm_fib _ _ _ _ S)|].
      pose proof (sm_fib _ _ _ _ S x) as F; rewrite Ea, Ec in F.
      apply (fibrel_life _ fa fc); [exact F|].
      cbn; rewrite HN; repeat split; [exact EP | constructor; [apply ur_prov | exact FA]].
    - intros k'; unfold bupd, keqb; cbv beta; destruct (K_eq_dec k' k) as [->|Hk];
        [cbn; rewrite HN; repeat split; constructor | exact (sm_bind _ _ _ _ S k')].
    - intros k'; unfold supd, keqb; cbv beta; destruct (K_eq_dec k' k);
        [cbn; constructor | exact (sm_store _ _ _ _ S k')].
    - intros m f' Hf'; destruct (fupd_src _ _ _ _ _ Hf') as [(-> & ->)|(_ & Hf)];
        [exact Nx | exact (sm_nodup _ _ _ _ S m f' Hf)].
    - intros k' b; unfold bupd, keqb; cbv beta; destruct (K_eq_dec k' k) as [->|Hk].
      + intros [= <-]; apply ook_nil.
      + intros Hb; apply (ook_mono (next TS γc)); [lia | exact (sm_btok _ _ _ _ S k' b Hb)].
    - intros k' s0; unfold supd, keqb; cbv beta; destruct (K_eq_dec k' k) as [->|Hk].
      + intros [= <-]; apply ook_nil.
      + intros Hs; apply (ook_mono (next TS γc)); [lia | exact (sm_stok _ _ _ _ S k' s0 Hs)].
    - intros m f' k' p' t' e' Hf' I Ho b.
      assert (Src : exists f, fibers TS γc m = Some f /\ In (UOp TS k' p' t' (wtok t')) (acc_of TS (life TS f))).
      { destruct (fupd_src _ _ _ _ _ Hf') as [(-> & ->)|(_ & Hf)].
        - cbn in I; destruct I as [E'|I]; [discriminate|].
          exists fc; split; [exact Ec | rewrite Ac; exact I].
        - exists f'; auto. }
      destruct Src as (f & Hf & If).
      unfold bupd, supd, keqb; cbv beta; destruct (K_eq_dec k' k) as [->|Hk].
      + intros [= <-] Hpb; cbn in Hpb; exfalso.
        destruct (tok_lt _ _ _ _ _ _ _ PV Hf If) as [Hp _]; lia.
      + intros Hb Hpb; exact (sm_pend _ _ _ _ S m f k' p' t' e' Hf If Ho b Hb Hpb).
  Qed.

  (** A contribution draws the next token. *)
  Lemma sim_put γa γc σa σc x fa fc k p e (κ : Out CS -> @Prog K CS C) acca accc w ba bc pa oa :
    Prov TS progc γc -> Sim γa γc σa σc ->
    fibers CS γa x = Some fa -> fibers TS γc x = Some fc ->
    acc_of TS (life TS fc) = accc ->
    EmptyP (κ None) -> Forall2 (URel (oplog TS γc)) acca accc ->
    binds CS γa k = Some ba -> binds TS γc k = Some bc -> pid TS bc = p ->
    pa = pid TS bc -> oa = owner TS bc ->
    Sim (set_life CS (bump CS (log_op CS (with_binds CS γa (bupd K_eq_dec CS (binds CS γa) k
            (Some (mkBinding CS pa oa (e :: bst CS ba))))) (next CS γa) (Contribute e))) x fa
           (Loading CS (κ None) (UOp CS k p (next CS γa) (rf e) :: acca) w))
        (set_life TS (bump TS (log_op TS (with_binds TS γc (bupd K_eq_dec TS (binds TS γc) k
            (Some (mkBinding TS (pid TS bc) (owner TS bc) ((next TS γc, e) :: bst TS bc))))) (next TS γc)
            (Contribute e))) x fc
           (Loading TS (trP (κ None)) (UOp TS k p (next TS γc) (wtok (next TS γc)) :: accc) w))
        (shadow_apply K_eq_dec CS n (EvOp CS x k (Contribute e) (next CS γa)) σa)
        (shadow_apply K_eq_dec TS n (EvOp TS x k (Contribute e) (next TS γc)) σc).
  Proof.
    intros PV S Ea Ec Ac EP FA Ba Bc Hp -> ->.
    pose proof (sm_next _ _ _ _ S) as HN.
    pose proof (sm_bind _ _ _ _ S k) as Bk; rewrite Ba, Bc in Bk; destruct Bk as (Ep & Eo & Pb).
    assert (Hlt : forall m f k' p' t' g', fibers TS γc m = Some f ->
      In (UOp TS k' p' t' g') (acc_of TS (life TS f)) -> t' < next TS γc)
      by (intros m f k' p' t' g' Hf I; exact (proj2 (tok_lt _ _ _ _ _ _ _ PV Hf I))).
    assert (Hol : forall m f, fibers TS γc m = Some f -> forall k' p' t' g',
      In (UOp TS k' p' t' g') (acc_of TS (life TS f)) ->
      (if Nat.eqb t' (next TS γc) then Some (Contribute e) else oplog TS γc t') = oplog TS γc t').
    { intros m f Hf k' p' t' g' I; destruct (Nat.eqb_spec t' (next TS γc)) as [E'|_]; [|reflexivity].
      pose proof (Hlt _ _ _ _ _ _ Hf I); lia. }
    assert (Hfresh : forall s, OwnedOk (next TS γc) s ->
      @run TS (Contribute e) (next TS γc) s = Some ((next TS γc, e) :: s, wtok (next TS γc), None))
      by (intros s0 O; apply runC_put, live_fresh, O).
    split; nrm.
    - rewrite HN; reflexivity.
    - intros t0; rewrite HN, (sm_oplog _ _ _ _ S t0); reflexivity.
    - apply fibopt_upd.
      + intros m; apply (fibopt_ext (oplog TS γc)); [exact (sm_fib _ _ _ _ S m)|].
        intros f Hf; exact (Hol m f Hf).
      + pose proof (sm_fib _ _ _ _ S x) as F; rewrite Ea, Ec in F.
        apply (fibrel_life _ fa fc);
          [exact (fibopt_ext (oplog TS γc) _ (Some fa) (Some fc) F (fun f E => ltac:(injection E as <-; exact (Hol x fc Ec))))|].
        cbn [LifeRel]; rewrite HN; repeat split; [exact EP|constructor].
        * apply ur_put; rewrite Nat.eqb_refl; reflexivity.
        * apply (accrel_ext (oplog TS γc)); [exact FA|].
          intros k' p' t' g' I; apply (Hol x fc Ec k' p' t' g'); rewrite Ac; exact I.
    - intros k'; unfold bupd, keqb; cbv beta; destruct (K_eq_dec k' k) as [->|Hk]; [|exact (sm_bind _ _ _ _ S k')].
      cbn; split; [reflexivity|]; split; [reflexivity|]; exact (perm_skip e Pb).
    - intros k'; destruct (Nat.eqb_spec x n) as [Exn|Exn]; [exact (sm_store _ _ _ _ S k')|].
      unfold supd, keqb; cbv beta; destruct (K_eq_dec k' k) as [->|Hk]; [|exact (sm_store _ _ _ _ S k')].
      pose proof (sm_store _ _ _ _ S k) as Sk.
      destruct (σa k) as [sa|], (σc k) as [sc|] eqn:Sc; cbn in Sk; try contradiction; [|exact I].
      rewrite (Hfresh sc (sm_stok _ _ _ _ S k sc Sc)); exact (perm_skip e Sk).
    - intros m f' Hf'; destruct (fupd_src _ _ _ _ _ Hf') as [(-> & ->)|(_ & Hf)];
        [|exact (sm_nodup _ _ _ _ S m f' Hf)].
      cbn; constructor; [|rewrite <- Ac; exact (sm_nodup _ _ _ _ S x fc Ec)].
      intros I; destruct (utoks_in _ _ I) as (k' & p' & g' & J).
      rewrite <- Ac in J; pose proof (Hlt x fc k' p' _ g' Ec J); lia.
    - intros k' b; unfold bupd, keqb; cbv beta; destruct (K_eq_dec k' k) as [->|Hk].
      + intros [= <-]; apply ook_cons, (sm_btok _ _ _ _ S k bc Bc).
      + intros Hb; apply (ook_mono (next TS γc)); [lia | exact (sm_btok _ _ _ _ S k' b Hb)].
    - intros k' s0; destruct (Nat.eqb_spec x n) as [Exn|Exn].
      + intros Hs; apply (ook_mono (next TS γc)); [lia | exact (sm_stok _ _ _ _ S k' s0 Hs)].
      + unfold supd, keqb; cbv beta; destruct (K_eq_dec k' k) as [->|Hk].
        * destruct (σc k) as [sc|] eqn:Sc; [|discriminate].
          rewrite (Hfresh sc (sm_stok _ _ _ _ S k sc Sc)).
          intros [= <-]; apply ook_cons, (sm_stok _ _ _ _ S k sc Sc).
        * intros Hs; apply (ook_mono (next TS γc)); [lia | exact (sm_stok _ _ _ _ S k' s0 Hs)].
    - intros m f' k' p' t' e' Hf' I Ho b.
      match goal with |- ?G =>
        assert (Hold : forall f, fibers TS γc m = Some f ->
                  In (UOp TS k' p' t' (wtok t')) (acc_of TS (life TS f)) -> G) end.
      { intros f Hf If.
        pose proof (Hlt _ _ _ _ _ _ Hf If) as Ht.
        assert (Ho' : oplog TS γc t' = Some (Contribute e')).
        { rewrite <- Ho; destruct (Nat.eqb_spec t' (next TS γc)); [lia | reflexivity]. }
        unfold bupd, keqb; cbv beta; destruct (K_eq_dec k' k) as [->|Hk].
        - intros [= <-] Hpb; cbn in Hpb.
          destruct (sm_pend _ _ _ _ S m f k p' t' e' Hf If Ho' bc Bc Hpb) as [Ib Is].
          split; [right; exact Ib|].
          intros Hmn s0; destruct (Nat.eqb_spec x n) as [Exn|Exn]; [exact (Is Hmn s0)|].
          unfold supd, keqb; cbv beta; destruct (K_eq_dec k k) as [_|Hkk]; [|contradiction].
          destruct (σc k) as [sc|] eqn:Sc; [|discriminate].
          rewrite (Hfresh sc (sm_stok _ _ _ _ S k sc Sc)).
          intros [= <-]; right; exact (Is Hmn sc eq_refl).
        - intros Hb Hpb; destruct (sm_pend _ _ _ _ S m f k' p' t' e' Hf If Ho' b Hb Hpb) as [Ib Is].
          split; [exact Ib|].
          intros Hmn s0; destruct (Nat.eqb_spec x n); [exact (Is Hmn s0)|].
          unfold supd, keqb; cbv beta; destruct (K_eq_dec k' k) as [E'|_]; [contradiction | exact (Is Hmn s0)]. }
      destruct (fupd_src _ _ _ _ _ Hf') as [(-> & ->)|(Hmx & Hf)]; [|exact (Hold f' Hf I)].
      cbn in I; destruct I as [E'|I]; [|apply (Hold fc Ec); rewrite Ac; exact I].
      injection E' as <- <- <-.
      rewrite Nat.eqb_refl in Ho; injection Ho as <-.
      unfold bupd, keqb; cbv beta; destruct (K_eq_dec k k) as [_|Hkk]; [|contradiction].
      intros [= <-] _; split; [left; reflexivity|].
      intros Hxn s0; destruct (Nat.eqb_spec x n) as [Exn|_]; [contradiction|].
      unfold supd, keqb; cbv beta; destruct (K_eq_dec k k) as [_|Hkk]; [|contradiction].
      destruct (σc k) as [sc|] eqn:Sc; [|discriminate].
      rewrite (Hfresh sc (sm_stok _ _ _ _ S k sc Sc)).
      intros [= <-]; left; reflexivity.
  Qed.

  (** A read draws a token too, and leaves the binding as it is. *)
  Lemma sim_read γa γc σa σc x fa fc k p q y o (κ : Out CS -> @Prog K CS C) acca accc w ba bc pa oa :
    Prov TS progc γc -> Sim γa γc σa σc ->
    fibers CS γa x = Some fa -> fibers TS γc x = Some fc ->
    acc_of TS (life TS fc) = accc ->
    EmptyP (κ o) -> Forall2 (URel (oplog TS γc)) acca accc ->
    binds CS γa k = Some ba -> binds TS γc k = Some bc -> pid TS bc = p ->
    pa = pid TS bc -> oa = owner TS bc ->
    Sim (set_life CS (bump CS (log_op CS (with_binds CS γa (bupd K_eq_dec CS (binds CS γa) k
            (Some (mkBinding CS pa oa (bst CS ba))))) (next CS γa) (Read q y))) x fa
           (Loading CS (κ o) (UOp CS k p (next CS γa) (fun s => s) :: acca) w))
        (set_life TS (bump TS (log_op TS (with_binds TS γc (bupd K_eq_dec TS (binds TS γc) k
            (Some (mkBinding TS (pid TS bc) (owner TS bc) (bst TS bc))))) (next TS γc) (Read q y))) x fc
           (Loading TS (trP (κ o)) (UOp TS k p (next TS γc) id :: accc) w))
        (shadow_apply K_eq_dec CS n (EvOp CS x k (Read q y) (next CS γa)) σa)
        (shadow_apply K_eq_dec TS n (EvOp TS x k (Read q y) (next TS γc)) σc).
  Proof.
    intros PV S Ea Ec Ac EP FA Ba Bc Hp -> ->.
    pose proof (sm_next _ _ _ _ S) as HN.
    pose proof (sm_bind _ _ _ _ S k) as Bk; rewrite Ba, Bc in Bk; destruct Bk as (Ep & Eo & Pb).
    assert (Hlt : forall m f k' p' t' g', fibers TS γc m = Some f ->
      In (UOp TS k' p' t' g') (acc_of TS (life TS f)) -> t' < next TS γc)
      by (intros m f k' p' t' g' Hf I; exact (proj2 (tok_lt _ _ _ _ _ _ _ PV Hf I))).
    assert (Hol : forall m f, fibers TS γc m = Some f -> forall k' p' t' g',
      In (UOp TS k' p' t' g') (acc_of TS (life TS f)) ->
      (if Nat.eqb t' (next TS γc) then Some (Read q y) else oplog TS γc t') = oplog TS γc t').
    { intros m f Hf k' p' t' g' I; destruct (Nat.eqb_spec t' (next TS γc)) as [E'|_]; [|reflexivity].
      pose proof (Hlt _ _ _ _ _ _ Hf I); lia. }
    split; nrm.
    - rewrite HN; reflexivity.
    - intros t0; rewrite HN, (sm_oplog _ _ _ _ S t0); reflexivity.
    - apply fibopt_upd.
      + intros m; apply (fibopt_ext (oplog TS γc)); [exact (sm_fib _ _ _ _ S m)|].
        intros f Hf; exact (Hol m f Hf).
      + pose proof (sm_fib _ _ _ _ S x) as F; rewrite Ea, Ec in F.
        apply (fibrel_life _ fa fc);
          [exact (fibopt_ext (oplog TS γc) _ (Some fa) (Some fc) F (fun f E => ltac:(injection E as <-; exact (Hol x fc Ec))))|].
        cbn [LifeRel]; rewrite HN; repeat split; [exact EP|constructor].
        * eapply ur_read; rewrite Nat.eqb_refl; reflexivity.
        * apply (accrel_ext (oplog TS γc)); [exact FA|].
          intros k' p' t' g' I; apply (Hol x fc Ec k' p' t' g'); rewrite Ac; exact I.
    - intros k'; unfold bupd, keqb; cbv beta; destruct (K_eq_dec k' k) as [->|Hk]; [|exact (sm_bind _ _ _ _ S k')].
      cbn; split; [reflexivity|]; split; [reflexivity|]; exact Pb.
    - intros k'; destruct (Nat.eqb_spec x n) as [Exn|Exn]; [exact (sm_store _ _ _ _ S k')|].
      unfold supd, keqb; cbv beta; destruct (K_eq_dec k' k) as [->|Hk]; [|exact (sm_store _ _ _ _ S k')].
      pose proof (sm_store _ _ _ _ S k) as Sk.
      destruct (σa k) as [sa|], (σc k) as [sc|] eqn:Sc; cbn in Sk; try contradiction; [exact Sk | exact I].
    - intros m f' Hf'; destruct (fupd_src _ _ _ _ _ Hf') as [(-> & ->)|(_ & Hf)];
        [|exact (sm_nodup _ _ _ _ S m f' Hf)].
      cbn; constructor; [|rewrite <- Ac; exact (sm_nodup _ _ _ _ S x fc Ec)].
      intros I; destruct (utoks_in _ _ I) as (k' & p' & g' & J).
      rewrite <- Ac in J; pose proof (Hlt x fc k' p' _ g' Ec J); lia.
    - intros k' b; unfold bupd, keqb; cbv beta; destruct (K_eq_dec k' k) as [->|Hk].
      + intros [= <-]; apply (ook_mono (next TS γc)); [lia | exact (sm_btok _ _ _ _ S k bc Bc)].
      + intros Hb; apply (ook_mono (next TS γc)); [lia | exact (sm_btok _ _ _ _ S k' b Hb)].
    - intros k' s0; destruct (Nat.eqb_spec x n) as [Exn|Exn].
      + intros Hs; apply (ook_mono (next TS γc)); [lia | exact (sm_stok _ _ _ _ S k' s0 Hs)].
      + unfold supd, keqb; cbv beta; destruct (K_eq_dec k' k) as [->|Hk].
        * destruct (σc k) as [sc|] eqn:Sc; [|discriminate].
          rewrite runC_read; intros [= <-].
          apply (ook_mono (next TS γc)); [lia | exact (sm_stok _ _ _ _ S k sc Sc)].
        * intros Hs; apply (ook_mono (next TS γc)); [lia | exact (sm_stok _ _ _ _ S k' s0 Hs)].
    - intros m f' k' p' t' e' Hf' I Ho b.
      match goal with |- ?G =>
        assert (Hold : forall f, fibers TS γc m = Some f ->
                  In (UOp TS k' p' t' (wtok t')) (acc_of TS (life TS f)) -> G) end.
      { intros f Hf If.
        pose proof (Hlt _ _ _ _ _ _ Hf If) as Ht.
        assert (Ho' : oplog TS γc t' = Some (Contribute e')).
        { rewrite <- Ho; destruct (Nat.eqb_spec t' (next TS γc)); [lia | reflexivity]. }
        unfold bupd, keqb; cbv beta; destruct (K_eq_dec k' k) as [->|Hk].
        - intros [= <-] Hpb; cbn in Hpb.
          destruct (sm_pend _ _ _ _ S m f k p' t' e' Hf If Ho' bc Bc Hpb) as [Ib Is].
          split; [exact Ib|].
          intros Hmn s0; destruct (Nat.eqb_spec x n) as [Exn|Exn]; [exact (Is Hmn s0)|].
          unfold supd, keqb; cbv beta; destruct (K_eq_dec k k) as [_|Hkk]; [|contradiction].
          destruct (σc k) as [sc|] eqn:Sc; [|discriminate].
          rewrite runC_read; intros [= <-]; exact (Is Hmn sc eq_refl).
        - intros Hb Hpb; destruct (sm_pend _ _ _ _ S m f k' p' t' e' Hf If Ho' b Hb Hpb) as [Ib Is].
          split; [exact Ib|].
          intros Hmn s0; destruct (Nat.eqb_spec x n); [exact (Is Hmn s0)|].
          unfold supd, keqb; cbv beta; destruct (K_eq_dec k' k) as [E'|_]; [contradiction | exact (Is Hmn s0)]. }
      destruct (fupd_src _ _ _ _ _ Hf') as [(-> & ->)|(Hmx & Hf)]; [|exact (Hold f' Hf I)].
      cbn in I; destruct I as [E'|I]; [|apply (Hold fc Ec); rewrite Ac; exact I].
      injection E' as <- <- <-.
      rewrite Nat.eqb_refl in Ho; discriminate.
  Qed.

  (** ** One step *)
  Local Notation stepA := (step K_eq_dec CS proga).
  Local Notation stepC := (step K_eq_dec TS progc).
  Local Notation shA γ ℓ σ := (shadow_apply K_eq_dec CS n (event K_eq_dec CS proga γ ℓ) σ).
  Local Notation shC γ ℓ σ := (shadow_apply K_eq_dec TS n (event K_eq_dec TS progc γ ℓ) σ).

  Ltac fibs HF x fa fc Ea Ec Fx :=
    pose proof (HF x) as Fx;
    destruct (fibers CS _ x) as [fa|] eqn:Ea, (fibers TS _ x) as [fc|] eqn:Ec;
    cbn in Fx; try contradiction; [|discriminate].

  Ltac lifes fa fc Fx La Lc L :=
    let Ecomp := fresh "Ecomp" in let Epar := fresh "Epar" in let Edisp := fresh "Edisp" in
    destruct Fx as (Ecomp & Epar & Edisp & L);
    destruct (life CS fa) eqn:La, (life TS fc) eqn:Lc; cbn in L; try contradiction.

  (** [x] stays where the step leaves it, without touching a binding. *)
  Ltac quiet_step S x fa fc :=
    cbn [shadow_apply]; apply (sim_setlife _ _ _ _ x fa fc); auto; cbn; auto.

  Theorem sim_step γa γc σa σc ℓ γa' :
    WF K_eq_dec TS progc γc -> Prov TS progc γc -> Sim γa γc σa σc ->
    stepA γa ℓ = Some γa' ->
    exists γc', stepC γc ℓ = Some γc' /\ Sim γa' γc' (shA γa ℓ σa) (shC γc ℓ σc).
  Proof.
    intros W PV S.
    pose proof (sm_fib _ _ _ _ S) as HF; pose proof (sm_bind _ _ _ _ S) as HB;
      pose proof (sm_next _ _ _ _ S) as HN.
    assert (Etg : forall m, target CS proga γa m = target TS progc γc m)
      by (intros; eapply target_eq; eassumption).
    assert (Etis : forall m w, target_is K_eq_dec CS proga γa m w = target_is K_eq_dec TS progc γc m w)
      by (intros; eapply target_is_eq; eassumption).
    assert (Ecf : forall c, conflict K_eq_dec CS proga γa c = conflict K_eq_dec TS progc γc c)
      by (intros; eapply conflict_eq; eassumption).
    assert (Ehc : forall m, has_child CS γa m = has_child TS γc m)
      by (intros; eapply has_child_eq; eassumption).
    assert (Erl : forall m p, relied CS γa m p = relied TS γc m p)
      by (intros; eapply relied_eq; eassumption).
    assert (Ehd : forall m acca accc, Forall2 (URel (oplog TS γc)) acca accc ->
                  held CS γa m acca = held TS γc m accc)
      by (intros; eapply held_eq; eassumption).
    assert (Ems : forall m Pa w, may_step K_eq_dec CS proga γa m Pa w =
                                 may_step K_eq_dec TS progc γc m (trP Pa) w)
      by (intros; eapply may_step_eq; eassumption).
    pose proof (sm_nodup _ _ _ _ S) as ND.
    destruct ℓ as [c|x|x|x|x|x|x|x|x|x|x|x i|x]; cbn [step event shadow_apply].
    - (* OInsert *)
      rewrite Ecf; destruct (conflict K_eq_dec TS progc γc c); [discriminate|].
      intros [= <-]; eexists; split; [reflexivity|]; exact (sim_spawn _ _ _ _ c None S).
    - (* ODispose *)
      fibs HF x fa fc Ea Ec Fx.
      intros [= <-]; eexists; split; [reflexivity|]; exact (sim_dispose _ _ _ _ x fa fc S Ea Ec).
    - (* OReset *)
      fibs HF x fa fc Ea Ec Fx; lifes fa fc Fx La Lc L; try discriminate.
      subst; destruct z0; [|discriminate].
      intros [= <-]; eexists; split; [reflexivity|].
      apply (sim_setlife _ _ _ _ x fa fc); auto; [cbn; reflexivity | constructor | intros ? ? ? ? []].
    - (* LBegin *)
      fibs HF x fa fc Ea Ec Fx; lifes fa fc Fx La Lc L; try discriminate.
      subst; destruct z0; [discriminate|].
      rewrite Etg; destruct (target TS progc γc x) as [w|]; [|discriminate].
      intros [= <-]; eexists; split; [reflexivity|].
      apply (sim_setlife _ _ _ _ x fa fc); auto; [|constructor | intros ? ? ? ? []].
      cbn; rewrite <- Ecomp; repeat split; [apply Hempty | constructor].
    - (* LStep *)
      fibs HF x fa fc Ea Ec Fx; lifes fa fc Fx La Lc L; try discriminate.
      destruct L as (-> & EP & FA & <-).
      rewrite Ems; destruct (may_step K_eq_dec TS progc γc x (trP P) w); [|discriminate].
      intros [= <-]; eexists; split; [reflexivity|].
      assert (Ac : acc_of TS (life TS fc) = acc0) by (rewrite Lc; reflexivity).
      pose proof (ND x fc Ec) as N0; rewrite Ac in N0.
      assert (Hsub : forall k p t g, In (UOp TS k p t g) acc0 -> In (UOp TS k p t g) (acc_of TS (life TS fc)))
        by (rewrite Ac; auto).
      clear La Lc.
      destruct EP as [ | |k a κ Hκ|k P' HP|c P' HP]; cbn [trP load_step].
      + (* PDone *) quiet_step S x fa fc.
      + (* PFail *) quiet_step S x fa fc.
      + (* POp *)
        unfold op_binding; cbv beta zeta; rewrite <- Ecomp; cbn [progc trC deps].
        pose proof (HB k) as Bk.
        destruct (kmem K_eq_dec k (deps CS (proga (comp CS fa)))).
        * destruct (lookup_view K_eq_dec k w) as [p|];
            destruct (binds CS γa k) as [ba|] eqn:Ba, (binds TS γc k) as [bc|] eqn:Bc;
            cbn in Bk; try contradiction; try (quiet_step S x fa fc; fail).
          destruct Bk as (Ep & Eo & Pb).
          assert (Eb : Nat.eqb (pid CS ba) p = Nat.eqb (pid TS bc) p) by (rewrite Ep; reflexivity).
          rewrite Eb; destruct (Nat.eqb_spec (pid TS bc) p) as [Hp|Hp]; [|quiet_step S x fa fc].
          destruct a as [e|q y].
          -- rewrite (runC_put e (next TS γc) (bst TS bc) (live_fresh _ _ (sm_btok _ _ _ _ S k bc Bc))).
             exact (sim_put _ _ _ _ x fa fc k p e κ acc acc0 w ba bc _ _ PV S Ea Ec Ac (Hκ None) FA Ba Bc Hp Ep Eo).
          -- rewrite (runC_read q y (next TS γc) (bst TS bc)).
             rewrite (resolve_perm Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio _ _ q y Pb).
             exact (sim_read _ _ _ _ x fa fc k p q y _ κ acc acc0 w ba bc _ _ PV S Ea Ec Ac (Hκ _) FA Ba Bc Hp Ep Eo).
        * destruct (binds CS γa k) as [ba|] eqn:Ba, (binds TS γc k) as [bc|] eqn:Bc;
            cbn in Bk; try contradiction; [|quiet_step S x fa fc].
          destruct Bk as (Ep & Eo & Pb).
          assert (Eow : Nat.eqb (owner CS ba) x = Nat.eqb (owner TS bc) x) by (rewrite Eo; reflexivity).
          rewrite Eow; destruct (Nat.eqb (owner TS bc) x); [|quiet_step S x fa fc].
          rewrite Ep, Nat.eqb_refl.
          destruct a as [e|q y].
          -- rewrite (runC_put e (next TS γc) (bst TS bc) (live_fresh _ _ (sm_btok _ _ _ _ S k bc Bc))).
             exact (sim_put _ _ _ _ x fa fc k (pid TS bc) e κ acc acc0 w ba bc _ _ PV S Ea Ec Ac (Hκ None) FA
                      Ba Bc eq_refl eq_refl Eo).
          -- rewrite (runC_read q y (next TS γc) (bst TS bc)).
             rewrite (resolve_perm Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio _ _ q y Pb).
             exact (sim_read _ _ _ _ x fa fc k (pid TS bc) q y _ κ acc acc0 w ba bc _ _ PV S Ea Ec Ac (Hκ _) FA
                      Ba Bc eq_refl eq_refl Eo).
      + (* PProvide *)
        rewrite <- Ecomp; cbn [progc trC provs].
        destruct (kmem K_eq_dec k (provs CS (proga (comp CS fa)))); [|quiet_step S x fa fc].
        pose proof (HB k) as Bk.
        destruct (binds CS γa k) as [ba|] eqn:Ba, (binds TS γc k) as [bc|] eqn:Bc;
          cbn in Bk; try contradiction; [quiet_step S x fa fc|].
        exact (sim_provide _ _ _ _ x fa fc k P' acc acc0 w PV S Ea Ec Ac HP FA Ba Bc).
      + (* PSpawn *)
        rewrite Ecf; destruct (conflict K_eq_dec TS progc γc c); [quiet_step S x fa fc|].
        cbn [shadow_apply].
        assert (Hx : x <> next TS γc)
          by (pose proof (wf_names K_eq_dec TS progc γc W x fc Ec); lia).
        apply (sim_setlife _ _ _ _ x fa fc).
        * exact (sim_spawn _ _ _ _ c (Some x) S).
        * cbn; unfold fupd; rewrite HN; destruct (Nat.eqb_spec x (next TS γc)); [contradiction | exact Ea].
        * cbn; unfold fupd; destruct (Nat.eqb_spec x (next TS γc)); [contradiction | exact Ec].
        * cbn; rewrite HN; repeat split; [exact HP | constructor; [apply ur_spawn | exact FA]].
        * exact N0.
        * intros k p t g [E'|I]; [discriminate | apply Hsub; exact I].
    - (* LDivert *)
      fibs HF x fa fc Ea Ec Fx; lifes fa fc Fx La Lc L; try discriminate.
      destruct L as (? & ? & FA & <-); subst P0.
      rewrite Etis; destruct (target_is K_eq_dec TS progc γc x w); [discriminate|].
      intros [= <-]; eexists; split; [reflexivity|].
      pose proof (ND x fc Ec) as N; rewrite Lc in N.
      apply (sim_setlife _ _ _ _ x fa fc); auto; [cbn; auto | rewrite Lc; auto].
    - (* LLeave *)
      fibs HF x fa fc Ea Ec Fx; lifes fa fc Fx La Lc L; try discriminate.
      destruct L as (FA & <-).
      rewrite Etis; destruct (target_is K_eq_dec TS progc γc x w); [discriminate|].
      intros [= <-]; eexists; split; [reflexivity|].
      pose proof (ND x fc Ec) as N; rewrite Lc in N.
      apply (sim_setlife _ _ _ _ x fa fc); auto; [cbn; auto | rewrite Lc; auto].
    - (* LUndo *)
      fibs HF x fa fc Ea Ec Fx; lifes fa fc Fx La Lc L; try discriminate.
      destruct L as (FA & <- & <-).
      revert La Lc; destruct FA as [|ua uc acca accc U FA]; intros La Lc; [discriminate|].
      rewrite (Ehd x _ _ (Forall2_cons _ _ U FA)).
      destruct (held TS γc x (uc :: accc)); [discriminate|].
      pose proof (ND x fc Ec) as N0; rewrite Lc in N0.
      assert (N1 : NoDup (utoks accc))
        by (destruct U; cbn in N0; first [exact N0 | inversion N0; assumption]).
      assert (Hsub : forall k p t g, In (UOp TS k p t g) accc -> In (UOp TS k p t g) (acc_of TS (life TS fc)))
        by (intros; rewrite Lc; right; assumption).
      revert La Lc; destruct U as [k p t e Ho|k p t q y Ho|k p|m]; intros La Lc; cbn [undo_step].
      + (* contribution *)
        pose proof (HB k) as Bk.
        destruct (binds CS γa k) as [ba|] eqn:Ba, (binds TS γc k) as [bc|] eqn:Bc;
          cbn in Bk; try contradiction;
          [|intros [= <-]; eexists; split; [reflexivity|]; quiet_step S x fa fc].
        destruct Bk as (Ep & Eo & Pb).
        assert (Eb : Nat.eqb (pid CS ba) p = Nat.eqb (pid TS bc) p) by (rewrite Ep; reflexivity).
        rewrite Eb; destruct (Nat.eqb_spec (pid TS bc) p) as [Hp|Hp];
          intros [= <-]; eexists; split; try reflexivity; [|quiet_step S x fa fc].
        exact (sim_undo _ _ _ _ x fa fc k p t (rf e) (wtok t) acca accc w z ba bc _ _ PV S Ea Ec Lc
                 (ur_put _ k p t e Ho) FA Ba Bc Hp Ep Eo).
      + (* read *)
        pose proof (HB k) as Bk.
        destruct (binds CS γa k) as [ba|] eqn:Ba, (binds TS γc k) as [bc|] eqn:Bc;
          cbn in Bk; try contradiction;
          [|intros [= <-]; eexists; split; [reflexivity|]; quiet_step S x fa fc].
        destruct Bk as (Ep & Eo & Pb).
        assert (Eb : Nat.eqb (pid CS ba) p = Nat.eqb (pid TS bc) p) by (rewrite Ep; reflexivity).
        rewrite Eb; destruct (Nat.eqb_spec (pid TS bc) p) as [Hp|Hp];
          intros [= <-]; eexists; split; try reflexivity; [|quiet_step S x fa fc].
        exact (sim_undo _ _ _ _ x fa fc k p t (fun s => s) id acca accc w z ba bc _ _ PV S Ea Ec Lc
                 (ur_read _ k p t q y Ho) FA Ba Bc Hp Ep Eo).
      + (* provision *)
        rewrite Erl; destruct (relied TS γc x p); [discriminate|].
        pose proof (HB k) as Bk.
        destruct (binds CS γa k) as [ba|] eqn:Ba, (binds TS γc k) as [bc|] eqn:Bc;
          cbn in Bk; try contradiction;
          [|intros [= <-]; eexists; split; [reflexivity|]; quiet_step S x fa fc].
        destruct Bk as (Ep & Eo & Pb).
        assert (Eb : Nat.eqb (pid CS ba) p = Nat.eqb (pid TS bc) p) by (rewrite Ep; reflexivity).
        rewrite Eb; destruct (Nat.eqb_spec (pid TS bc) p) as [Hp|Hp];
          intros [= <-]; eexists; split; try reflexivity; [|quiet_step S x fa fc].
        exact (sim_unprov _ _ _ _ x fa fc k p acca accc w z S Ea Ec Lc FA).
      + (* child *)
        pose proof (HF m) as Fm.
        destruct (fibers CS γa m) as [ga|], (fibers TS γc m) as [gc|]; cbn in Fm; try contradiction;
          [discriminate|].
        intros [= <-]; eexists; split; [reflexivity|]; quiet_step S x fa fc.
    - (* LRetireChild *)
      fibs HF x fa fc Ea Ec Fx; lifes fa fc Fx La Lc L; try discriminate.
      destruct L as (FA & <- & <-).
      destruct FA as [|ua uc acca accc U FA]; [discriminate|].
      destruct U as [k p t e Ho|k p t q y Ho|k p|m]; try discriminate.
      rewrite (Ehd x _ _ (Forall2_cons _ _ (ur_spawn _ m) FA)).
      fibs HF m ga gc Ga Gc Gx.
      destruct Gx as (? & ? & Edg & _); rewrite Edg.
      destruct (held TS γc x (USpawn TS m :: accc) || disposed TS gc); [discriminate|].
      intros [= <-]; eexists; split; [reflexivity|].
      exact (sim_dispose _ _ _ _ m ga gc S Ga Gc).
    - (* LUnloaded *)
      fibs HF x fa fc Ea Ec Fx; lifes fa fc Fx La Lc L; try discriminate.
      destruct L as (FA & <- & <-).
      destruct FA; [|discriminate].
      intros [= <-]; eexists; split; [reflexivity|].
      apply (sim_setlife _ _ _ _ x fa fc); auto; [cbn; reflexivity | constructor | intros ? ? ? ? []].
    - (* LRemove *)
      fibs HF x fa fc Ea Ec Fx.
      destruct Fx as (Ecomp & Epar & Edisp & L).
      destruct (life CS fa) eqn:La, (life TS fc) eqn:Lc; cbn in L; try contradiction; try discriminate.
      rewrite Edisp, Ehc; destruct (disposed TS fc && negb (has_child TS γc x)); [|discriminate].
      intros [= <-]; eexists; split; [reflexivity|]; exact (sim_remove _ _ _ _ x S).
    - (* OReact *)
      fibs HF x fa fc Ea Ec Fx; lifes fa fc Fx La Lc L; try discriminate.
      destruct L as (FA & <-).
      rewrite <- Ecomp; cbn [progc trC reacts].
      destruct (nth_error (reacts CS (proga (comp CS fa))) i) as [c|]; [|discriminate].
      rewrite Edisp, Ecf; destruct (disposed TS fc || conflict K_eq_dec TS progc γc c); [discriminate|].
      intros [= <-]; eexists; split; [reflexivity|].
      assert (Hx : x <> next TS γc)
        by (pose proof (wf_names K_eq_dec TS progc γc W x fc Ec); lia).
      pose proof (ND x fc Ec) as N; rewrite Lc in N.
      apply (sim_setlife _ _ _ _ x fa fc).
      + exact (sim_spawn _ _ _ _ c (Some x) S).
      + cbn; unfold fupd; rewrite HN; destruct (Nat.eqb_spec x (next TS γc)); [contradiction | exact Ea].
      + cbn; unfold fupd; destruct (Nat.eqb_spec x (next TS γc)); [contradiction | exact Ec].
      + cbn; rewrite HN; split; [constructor; [apply ur_spawn | exact FA] | reflexivity].
      + exact N.
      + intros k p t g [E'|I]; [discriminate | rewrite Lc; exact I].
    - (* ORestart *)
      fibs HF x fa fc Ea Ec Fx; lifes fa fc Fx La Lc L; rewrite Edisp;
        destruct (disposed TS fc); try discriminate.
      + destruct L as (? & ? & FA & <-); subst P0.
        intros [= <-]; eexists; split; [reflexivity|].
        pose proof (ND x fc Ec) as N; rewrite Lc in N.
        apply (sim_setlife _ _ _ _ x fa fc); auto; [cbn; auto | rewrite Lc; auto].
      + destruct L as (FA & <-).
        intros [= <-]; eexists; split; [reflexivity|].
        pose proof (ND x fc Ec) as N; rewrite Lc in N.
        apply (sim_setlife _ _ _ _ x fa fc); auto; [cbn; auto | rewrite Lc; auto].
  Qed.


  (** ** Runs *)
  Lemma sim_init : Sim (@init K CS C) (@init K TS C) (fun _ => None) (fun _ => None).
  Proof. split; cbn; intros; try reflexivity; try exact I; try discriminate. Qed.

  Lemma sim_run ls : forall γa γc σa σc γa' σa',
    WF K_eq_dec TS progc γc -> Prov TS progc γc -> Sim γa γc σa σc ->
    shadow_run K_eq_dec CS proga n γa ls σa = Some (γa', σa') ->
    exists γc' σc', shadow_run K_eq_dec TS progc n γc ls σc = Some (γc', σc') /\ Sim γa' γc' σa' σc'.
  Proof.
    induction ls as [|ℓ ls IH]; cbn [shadow_run]; intros γa γc σa σc γa' σa' W PV S H.
    - injection H as <- <-; exists γc, σc; auto.
    - destruct (step K_eq_dec CS proga γa ℓ) as [γa1|] eqn:Hs; [|discriminate].
      destruct (sim_step _ _ _ _ _ _ W PV S Hs) as (γc1 & Hc & S1).
      rewrite Hc.
      exact (IH _ _ _ _ _ _ (preservation K_eq_dec TS progc γc γc1 ℓ W Hc)
               (prov_step K_eq_dec TS progc γc γc1 ℓ W PV Hc) S1 H).
  Qed.

  (** The token build performs the same operations at the same keys. *)
  Lemma opat_trP k a (P : @Prog K CS C) : OpAt TS k a (trP P) -> OpAt CS k a P.
  Proof.
    induction P as [| |k' b κ IH|k' s P IH|c P IH]; cbn; intros H; inversion H; subst.
    - apply at_here.
    - eapply at_cont, IH; eassumption.
    - apply at_prov, IH; assumption.
    - apply at_spawn, IH; assumption.
  Qed.

  Lemma covers_tr (G : Op CS -> Op CS -> Prop) : Covers CS proga G -> Covers TS progc G.
  Proof.
    intros H k a b (c & c' & Ha & Hb & Hp); apply (H k a b).
    exists c, c'; split; [exact (opat_trP _ _ _ Ha)|]; split; [exact (opat_trP _ _ _ Hb)|].
    exact Hp.
  Qed.

  (** ** Recovery by value under [contrib_meet]

      [ContribConf.contrib_recovery] needs [contrib_rev]: two fibers must
      not contribute equal entries, since withdrawing one copy by value
      cannot tell them apart. Here equal entries are allowed. Every run of
      the by-value build has a run of the token build in lockstep
      ([sim_run]); token withdrawal recovers exactly
      ([token_contrib_recovery]); erasing the tokens gives the by-value
      states back up to permutation. The price is [Hempty]: provisions
      start empty, since the token build's states are not the by-value
      ones. [contrib_meet_recovery] below states the same without
      [Hempty], from [ContribConf.contrib_recovery_perm]. *)
  Theorem contrib_meet_recovery_tok ls (γ : SA) σ :
    Covers CS proga (contrib_meet Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio) ->
    shadow_run K_eq_dec CS proga n (@init K CS C) ls (fun _ => None) = Some (γ, σ) ->
    match fibers CS γ n with Some f => is_installed CS (life CS f) = false | None => True end ->
    forall k, match binds CS γ k, σ k with
              | Some b, Some s => Permutation (bst CS b) s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros HG HS Hn k.
    destruct (sim_run ls _ _ _ _ _ _ (wf_init K_eq_dec TS progc) (prov_init TS progc) sim_init HS)
      as (γc & σc & HC & Sm).
    assert (Hnc : match fibers TS γc n with Some f => is_installed TS (life TS f) = false | None => True end).
    { pose proof (sm_fib _ _ _ _ Sm n) as F.
      destruct (fibers CS γ n) as [fa|], (fibers TS γc n) as [fc|]; cbn in F; try contradiction; [|exact I].
      destruct F as (_ & _ & _ & L).
      destruct (life CS fa), (life TS fc); cbn in L, Hn |- *; try contradiction; exact Hn. }
    pose proof (token_contrib_recovery Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio progc K_eq_dec n ls γc σc
                  (covers_tr _ HG) HC Hnc k) as R.
    pose proof (sm_bind _ _ _ _ Sm k) as B; pose proof (sm_store _ _ _ _ Sm k) as St.
    destruct (binds CS γ k) as [ba|], (binds TS γc k) as [bc|], (σ k) as [sa|], (σc k) as [sc|];
      cbn in B, St, R |- *; try contradiction; try exact I.
    destruct B as (_ & _ & Pb).
    transitivity (erase (bst TS bc)); [symmetry; exact Pb|].
    transitivity (erase sc); [apply erase_owned_perm, R | exact St].
  Qed.

End TokenRefine.

(** ** Recovery by value under [contrib_meet], for any program

    The by-value statements without [Hempty]: special cases of
    [ContribConf.contrib_recovery_perm], which goes through
    [RecoveryAfter] and not through tokens. *)
Section ByValue.
  Context (Tag Name V : Type).
  Context (tag_eq_dec : forall x y : Tag, {x = y} + {x <> y}).
  Context (name_eq_dec : forall x y : Name, {x = y} + {x <> y}).
  Context (v_eq_dec : forall x y : V, {x = y} + {x <> y}).
  Context (public : Name -> bool) (prio : V -> nat).
  Context {K C : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Local Notation CS := (Contrib Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio).
  Context (proga : C -> @Component K CS C).
  Variable n : nat.

  Theorem contrib_meet_recovery ls (γ : @State K CS C) σ :
    Covers CS proga (contrib_meet Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio) ->
    shadow_run K_eq_dec CS proga n (@init K CS C) ls (fun _ => None) = Some (γ, σ) ->
    match fibers CS γ n with Some f => is_installed CS (life CS f) = false | None => True end ->
    forall k, match binds CS γ k, σ k with
              | Some b, Some s => Permutation (bst CS b) s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros HG; apply (contrib_recovery_perm Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio K_eq_dec proga).
    exact (covers_meet_vmeet Tag Name V tag_eq_dec name_eq_dec v_eq_dec public prio proga HG).
  Qed.

  (** Startup programs that never read meet under [contrib_meet]. *)
  Corollary contrib_noread_recovery ls (γ : @State K CS C) σ :
    (forall c k q x, ~ OpAt CS k (Read q x) (body CS (proga c))) ->
    shadow_run K_eq_dec CS proga n (@init K CS C) ls (fun _ => None) = Some (γ, σ) ->
    match fibers CS γ n with Some f => is_installed CS (life CS f) = false | None => True end ->
    forall k, match binds CS γ k, σ k with
              | Some b, Some s => Permutation (bst CS b) s
              | None, None => True
              | _, _ => False
              end.
  Proof. intros NR; apply contrib_meet_recovery, covers_no_read, NR. Qed.
End ByValue.
