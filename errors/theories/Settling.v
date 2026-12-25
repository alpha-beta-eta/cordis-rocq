(** * An abandoned load settles: the fork's [Load.settling] (edsl/FREER.md 35)

    The private Cordis fork, from core [4.0.0-rc.16+fork.8] ([8a9bd23]),
    exposes the stretch in which a load has been abandoned while its
    [apply] is still running as [Load.settling]. [@cordisjs/freer]'s
    [acquire] uses it: an acquisition in flight lands, is registered as an
    effect of the abandoned load, and the program goes no further; the
    unload undoes it last in, first out.

    In the calculus this stretch is a Loading fiber whose target has
    turned ([target_is] false): [may_step] lets every step but [PDone]
    land there (docs/calculus/DESIGN.md, D6 "in-flight operations"). The
    fork lands only the one step that was in flight. This file models
    that runtime over [AsyncAcquire]'s runtime and the resource ledger of
    [Resource]:

    - [pend]: fibers with an acquisition in flight (as in [AsyncAcquire]);
    - [halt]: fibers that landed a step after their target turned, and
      may now only divert or restart (the program goes no further).

    Results:

    - [sstep_project]: every step is a step of [AsyncAcquire]'s runtime,
      so its invariant and erasure carry over; [srun_erase]: every run is
      a run of the resource ledger, hence a core execution;
    - [halted_frozen]: a halted fiber stays at the very program, undo
      stack and view it landed with, until it diverts or restarts. So
      after the target turned, exactly the step in flight lands;
    - [land_enabled], [halted_exits], [squiet_settled]: nothing waits for
      ever. A pending acquisition can always land, a halted fiber can
      always leave, and a state where nothing moves has neither and is
      quiet;
    - [settling_exact]: in a reachable state where no fiber is installed,
      nothing is pending or halted, and every journaled acquisition has
      been accounted for exactly once ([all_unloaded_exact]);
    - [pending_loading], [pending_waits]: a fiber with an acquisition in
      flight is Loading and does not divert or restart, so issue and land
      stay one step of its program. The section [Split] drops that wait
      (the gap the schedule explorer found in the adapter, edsl/FREER.md
      36): [Table.lost_outlives] is a run in which an acquisition comes
      back after its fiber is gone, and is held with no fiber left. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Summary.
From CordisErr Require Import Resource ResourceExactness.
From CordisErr Require AsyncAcquire.
Import ListNotations.

Section Settling.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).
  Context (IsAcq : Op Σ -> bool).

  Local Notation State := (@State K Σ C).
  Local Notation Label := (@Label C).
  Local Notation RState := (@Resource.RState K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation rstep := (Resource.rstep K_eq_dec Σ prog IsAcq).
  Local Notation rrun := (Resource.rrun_labels K_eq_dec Σ prog IsAcq).
  Local Notation rcore := (rcore Σ).
  Local Notation WF := (WF K_eq_dec Σ prog).

  (** ** Fibers and their targets *)

  Definition Lo (γ : State) (n : nat) : Prop :=
    exists f P acc w, fibers γ n = Some f /\ life f = Loading Σ P acc w.

  Definition loadingb (γ : State) (n : nat) : bool :=
    match fibers γ n with
    | Some f => match life f with Loading _ _ _ _ => true | _ => false end
    | None => false
    end.

  (** [n] is Loading and its target has turned: the load is abandoned. *)
  Definition turned (γ : State) (n : nat) : bool :=
    match fibers γ n with
    | Some f =>
        match life f with
        | Loading _ _ _ w => negb (target_is K_eq_dec Σ prog γ n w)
        | _ => false
        end
    | None => false
    end.

  Lemma loadingb_lo γ n : loadingb γ n = true -> Lo γ n.
  Proof.
    unfold loadingb; destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
    destruct (life f) as [|P acc w| |] eqn:Hf; try discriminate.
    intros _; exists f, P, acc, w; split; assumption.
  Qed.

  Definition mem (n : nat) (l : list nat) : bool := existsb (Nat.eqb n) l.

  Lemma mem_false n l : ~ In n l -> mem n l = false.
  Proof.
    intros Ni; destruct (mem n l) eqn:E; [|reflexivity].
    apply existsb_exists in E as (x & Ix & Ex); apply Nat.eqb_eq in Ex; subst x.
    contradiction.
  Qed.

  Lemma mem_false_inv n l : mem n l = false -> ~ In n l.
  Proof.
    intros E I; assert (T : mem n l = true)
      by (apply existsb_exists; exists n; split; [exact I | apply Nat.eqb_refl]).
    congruence.
  Qed.

  (** ** The runtime *)

  (** What a step of [n] waits on: its own step waits while an acquisition
      is in flight (that step is the landing) and once it has halted;
      divert and restart wait only while an acquisition is in flight. *)
  Definition swaits (pend halt : list nat) (ℓ : Label) : bool :=
    match ℓ with
    | LStep n => mem n pend || mem n halt
    | LDivert n | ORestart n => mem n pend
    | _ => false
    end.

  (** A divert or restart ends the abandoned load. *)
  Definition unhalt (ℓ : Label) (halt : list nat) : list nat :=
    match ℓ with
    | LDivert n | ORestart n => remove Nat.eq_dec n halt
    | _ => halt
    end.

  Record SState : Type := mkS { res : RState; pend : list nat; halt : list nat }.

  Definition sinit : SState := mkS (rinit Σ) [] [].

  Inductive sstep : SState -> SState -> Prop :=
  | s_issue rs p h n :
      AsyncAcquire.AtOp Σ (rcore rs) n -> ~ In n p -> ~ In n h ->
      sstep (mkS rs p h) (mkS rs (n :: p) h)
  | s_land rs p h n rs' :
      In n p -> rstep rs (RCore (LStep n)) = Some rs' ->
      sstep (mkS rs p h)
            (mkS rs' (remove Nat.eq_dec n p)
                 (if turned (rcore rs) n && loadingb (rcore rs') n then n :: h else h))
  | s_other rs p h ℓ rs' :
      swaits p h (rlabel ℓ) = false -> rstep rs ℓ = Some rs' ->
      sstep (mkS rs p h) (mkS rs' p (unhalt (rlabel ℓ) h)).

  Inductive srun : SState -> SState -> Prop :=
  | sr_nil σ : srun σ σ
  | sr_cons σ σ1 σ2 : sstep σ σ1 -> srun σ1 σ2 -> srun σ σ2.

  (** ** Every step is a step of [AsyncAcquire]'s runtime *)

  Definition proj (σ : SState) := (rcore (res σ), pend σ).

  Lemma swaits_waits p h ℓ : swaits p h ℓ = false -> AsyncAcquire.waits p ℓ = false.
  Proof.
    destruct ℓ; cbn; try reflexivity; try (intros E; exact E).
    intros E; apply orb_false_iff in E as [E _]; exact E.
  Qed.

  Theorem sstep_project σ σ' : sstep σ σ' -> AsyncAcquire.rstep K_eq_dec Σ prog (proj σ) (proj σ').
  Proof.
    intros S; destruct S as [rs p h n At Np _|rs p h n rs' I H|rs p h ℓ rs' Wt H]; cbn [proj res pend].
    - exact (AsyncAcquire.r_issue K_eq_dec Σ prog _ p n At Np).
    - exact (AsyncAcquire.r_commit K_eq_dec Σ prog _ p n _ I (rstep_core K_eq_dec Σ prog IsAcq _ _ _ H)).
    - exact (AsyncAcquire.r_other K_eq_dec Σ prog _ p _ _ (swaits_waits p h _ Wt)
               (rstep_core K_eq_dec Σ prog IsAcq _ _ _ H)).
  Qed.

  (** ** Every run is a run of the resource ledger *)

  Lemma sstep_res σ σ' : sstep σ σ' -> res σ' = res σ \/ exists ℓ, rstep (res σ) ℓ = Some (res σ').
  Proof.
    intros S; destruct S as [rs p h n _ _ _|rs p h n rs' _ H|rs p h ℓ rs' _ H]; cbn [res].
    - left; reflexivity.
    - right; exists (RCore (LStep n)); exact H.
    - right; exists ℓ; exact H.
  Qed.

  Theorem srun_erase σ σ' : srun σ σ' -> exists word, rrun (res σ) word = Some (res σ').
  Proof.
    intros R; induction R as [σ|σ σ1 σ2 S _ (word & IH)]; [exists []; reflexivity|].
    destruct (sstep_res σ σ1 S) as [E|(ℓ & H)].
    - exists word; rewrite <- E; exact IH.
    - exists (ℓ :: word); cbn [Resource.rrun_labels]; rewrite H; exact IH.
  Qed.

  Corollary sreach_reachable σ : srun sinit σ -> Reachable K_eq_dec Σ prog (rcore (res σ)).
  Proof.
    intros R; destruct (srun_erase _ _ R) as (word & H).
    exists (map rlabel word); exact (rrun_core K_eq_dec Σ prog IsAcq _ _ word H).
  Qed.

  (** ** The invariant *)

  Definition SInv (σ : SState) : Prop :=
    AsyncAcquire.RInv K_eq_dec Σ prog (proj σ) /\ NoDup (halt σ) /\
    forall n, In n (halt σ) -> Lo (rcore (res σ)) n /\ ~ In n (pend σ).

  Lemma sinv_init : SInv sinit.
  Proof.
    split; [exact (AsyncAcquire.rinv_init K_eq_dec Σ prog)|]; split; [constructor|]; intros n [].
  Qed.

  (** A step that keeps [n] halted is not a step, divert or restart of [n]. *)
  Lemma halted_other σ σ' n :
    SInv σ -> sstep σ σ' -> In n (halt σ) -> In n (halt σ') ->
    rcore (res σ') = rcore (res σ) \/
    exists ℓ, step (rcore (res σ)) ℓ = Some (rcore (res σ')) /\ AsyncAcquire.other n ℓ = true.
  Proof.
    intros (_ & _ & Hh) S In0 In1.
    destruct S as [rs p h m _ _ _|rs p h m rs' Im H|rs p h ℓ rs' Wt H]; cbn [res halt pend] in *.
    - left; reflexivity.
    - right; exists (LStep m); split; [exact (rstep_core K_eq_dec Σ prog IsAcq _ _ _ H)|].
      cbn; apply negb_true_iff, Nat.eqb_neq; intros ->.
      exact (proj2 (Hh n In0) Im).
    - right; exists (rlabel ℓ); split; [exact (rstep_core K_eq_dec Σ prog IsAcq _ _ _ H)|].
      destruct (rlabel ℓ) as [c|m|m|m|m|m|m|m|m|m|m|m i|m]; cbn in Wt, In1 |- *; try reflexivity;
        apply negb_true_iff, Nat.eqb_neq; intros ->.
      + apply orb_false_iff in Wt as [_ Wt]; exact (mem_false_inv n h Wt In0).
      + exact (remove_In Nat.eq_dec h n In1).
      + exact (remove_In Nat.eq_dec h n In1).
  Qed.

  Lemma lo_frame σ σ' n :
    SInv σ -> sstep σ σ' -> In n (halt σ) -> In n (halt σ') ->
    forall f P acc w, fibers (rcore (res σ)) n = Some f -> life f = Loading Σ P acc w ->
    exists f', fibers (rcore (res σ')) n = Some f' /\ life f' = Loading Σ P acc w.
  Proof.
    intros Iv S In0 In1 f P acc w Hn Hf.
    destruct (halted_other σ σ' n Iv S In0 In1) as [E|(ℓ & H & O)].
    - rewrite E; exists f; split; assumption.
    - destruct Iv as ((W & _) & _).
      exact (AsyncAcquire.loading_frame K_eq_dec Σ prog _ _ ℓ n f P acc w W H O Hn Hf).
  Qed.

  Theorem sinv_step σ σ' : SInv σ -> sstep σ σ' -> SInv σ'.
  Proof.
    intros Iv S.
    pose proof (AsyncAcquire.rinv_step K_eq_dec Σ prog _ _ (proj1 Iv) (sstep_project _ _ S)) as R.
    assert (Keep : forall n, In n (halt σ) -> In n (halt σ') -> ~ In n (pend σ') -> Lo (rcore (res σ')) n /\ ~ In n (pend σ')).
    { intros n In0 In1 Np.
      destruct (proj1 (proj2 (proj2 Iv) n In0)) as (f & P & acc & w & Hn & Hf).
      destruct (lo_frame σ σ' n Iv S In0 In1 f P acc w Hn Hf) as (f' & Hn' & Hf').
      split; [exists f', P, acc, w; split; assumption | exact Np]. }
    destruct Iv as (_ & Nh & Hh).
    destruct S as [rs p h m At Np Nhm|rs p h m rs' Im H|rs p h ℓ rs' Wt H];
      cbn [res halt pend] in *; split; try exact R.
    - split; [exact Nh|]; intros n In1.
      apply (Keep n In1 In1).
      intros [<-|Inp]; [exact (Nhm In1) | exact (proj2 (Hh n In1) Inp)].
    - destruct (turned (rcore rs) m && loadingb (rcore rs') m) eqn:T.
      + apply andb_true_iff in T as [_ L].
        split.
        * constructor; [|exact Nh]. intros Inh; exact (proj2 (Hh m Inh) Im).
        * intros n [<-|In1].
          -- split; [exact (loadingb_lo _ _ L) | apply remove_In].
          -- apply (Keep n In1 (or_intror In1)).
             intros Inp; apply in_remove in Inp as [Inp _]; exact (proj2 (Hh n In1) Inp).
      + split; [exact Nh|]; intros n In1.
        apply (Keep n In1 In1).
        intros Inp; apply in_remove in Inp as [Inp _]; exact (proj2 (Hh n In1) Inp).
    - split.
      + destruct (rlabel ℓ); cbn; try exact Nh; exact (AsyncAcquire.nodup_remove h _ Nh).
      + intros n In1.
        assert (In0 : In n h)
          by (destruct (rlabel ℓ); cbn in In1; try exact In1; exact (proj1 (in_remove _ _ _ _ In1))).
        exact (Keep n In0 In1 (proj2 (Hh n In0))).
  Qed.

  Corollary sinv_run σ σ' : SInv σ -> srun σ σ' -> SInv σ'.
  Proof.
    intros I R; induction R as [σ|σ σ1 σ2 S _ IH]; [exact I | exact (IH (sinv_step σ σ1 I S))].
  Qed.

  (** ** Exactly the step in flight lands *)

  (** Once halted, a fiber keeps the program, undo stack and view it
      landed with: its program goes no further. *)
  Theorem halted_frozen σ σ' n f P acc w :
    SInv σ -> sstep σ σ' -> In n (halt σ) -> In n (halt σ') ->
    fibers (rcore (res σ)) n = Some f -> life f = Loading Σ P acc w ->
    exists f', fibers (rcore (res σ')) n = Some f' /\ life f' = Loading Σ P acc w.
  Proof. intros Iv S In0 In1; exact (lo_frame σ σ' n Iv S In0 In1 f P acc w). Qed.

  (** ** Nothing waits for ever *)

  Lemma rstep_some (rs : RState) ℓ γ' :
    step (rcore rs) ℓ = Some γ' -> exists rs', rstep rs (RCore ℓ) = Some rs' /\ rcore rs' = γ'.
  Proof.
    intros H; destruct ℓ; cbn [Resource.rstep]; rewrite H; eexists; split; reflexivity.
  Qed.

  (** A pending acquisition lands, whatever happened to the target. *)
  Theorem land_enabled σ n :
    SInv σ -> In n (pend σ) -> exists σ', sstep σ σ' /\ ~ In n (pend σ').
  Proof.
    destruct σ as [rs p h]; intros (Ri & _) I; cbn [pend] in *.
    destruct (AsyncAcquire.commit_enabled K_eq_dec Σ prog _ n Ri I) as (σ0 & _ & H & _).
    destruct (rstep_some rs _ _ H) as (rs' & H' & _).
    eexists; split; [exact (s_land rs p h n rs' I H')|]; cbn [pend]; apply remove_In.
  Qed.

  (** A halted fiber can always leave: by a divert if it was disposed (its
      target is gone), by a restart otherwise. *)
  Theorem halted_exits σ n :
    SInv σ -> In n (halt σ) -> exists σ', sstep σ σ' /\ ~ In n (halt σ').
  Proof.
    destruct σ as [rs p h]; intros (_ & _ & Hh) I; cbn [halt pend res] in *.
    destruct (Hh n I) as ((f & P & acc & w & Hn & Hf) & Np).
    destruct (disposed Σ f) eqn:Hd.
    - assert (H : step (rcore rs) (LDivert n) = Some (set_life Σ (rcore rs) n f (Unloading Σ acc w None))).
      { cbn [step]; rewrite Hn, Hf.
        unfold target_is, target; rewrite Hn, Hd; reflexivity. }
      destruct (rstep_some rs _ _ H) as (rs' & H' & _).
      eexists; split.
      + apply (s_other rs p h (RCore (LDivert n)) rs'); [cbn; exact (mem_false n p Np) | exact H'].
      + cbn; apply remove_In.
    - assert (H : step (rcore rs) (ORestart n) = Some (set_life Σ (rcore rs) n f (Unloading Σ acc w None)))
        by (cbn [step]; rewrite Hn, Hd, Hf; reflexivity).
      destruct (rstep_some rs _ _ H) as (rs' & H' & _).
      eexists; split.
      + apply (s_other rs p h (RCore (ORestart n)) rs'); [cbn; exact (mem_false n p Np) | exact H'].
      + cbn; apply remove_In.
  Qed.

  Definition squiet (σ : SState) : Prop := forall σ', ~ sstep σ σ'.

  Theorem squiet_settled σ :
    SInv σ -> squiet σ -> pend σ = [] /\ halt σ = [] /\ quiet K_eq_dec Σ prog (rcore (res σ)).
  Proof.
    intros Iv Q.
    assert (Ep : pend σ = []).
    { destruct (pend σ) as [|n p'] eqn:E; [reflexivity|].
      destruct (land_enabled σ n Iv) as (σ' & S & _); [rewrite E; left; reflexivity|].
      exfalso; exact (Q σ' S). }
    assert (Eh : halt σ = []).
    { destruct (halt σ) as [|n h'] eqn:E; [reflexivity|].
      destruct (halted_exits σ n Iv) as (σ' & S & _); [rewrite E; left; reflexivity|].
      exfalso; exact (Q σ' S). }
    split; [exact Ep|]; split; [exact Eh|].
    destruct σ as [rs p h]; cbn [pend halt res] in *; subst p h.
    intros n ℓ _; destruct (step (rcore rs) ℓ) as [γ'|] eqn:H; [|reflexivity].
    destruct (rstep_some rs _ _ H) as (rs' & H' & _).
    exfalso; apply (Q (mkS rs' [] (unhalt ℓ []))).
    apply (s_other rs [] [] (RCore ℓ) rs'); [|exact H'].
    destruct ℓ; reflexivity.
  Qed.

  (** ** Nothing is held once nothing is installed *)

  Definition uninstalled (γ : State) : Prop :=
    forall n f, fibers γ n = Some f -> is_installed Σ (life f) = false.

  Lemma uninstalled_idle σ :
    SInv σ -> uninstalled (rcore (res σ)) -> pend σ = [] /\ halt σ = [].
  Proof.
    intros ((_ & _ & A) & _ & Hh) U; split.
    - destruct (pend σ) as [|n p'] eqn:E; [reflexivity|].
      destruct (A n) as (f & k & a & κ & acc & w & Hn & Hf); [cbn; rewrite E; left; reflexivity|].
      pose proof (U n f Hn) as Ui; rewrite Hf in Ui; discriminate.
    - destruct (halt σ) as [|n h'] eqn:E; [reflexivity|].
      destruct (proj1 (Hh n (or_introl eq_refl))) as (f & P & acc & w & Hn & Hf).
      pose proof (U n f Hn) as Ui; rewrite Hf in Ui; discriminate.
  Qed.

  Theorem settling_exact σ :
    srun sinit σ -> uninstalled (rcore (res σ)) ->
    pend σ = [] /\ halt σ = [] /\
    forall t a, oplog Σ (rcore (res σ)) t = Some a -> IsAcq a = true ->
      count_occ Nat.eq_dec (outcomes Σ (res σ)) t = 1.
  Proof.
    intros R U.
    destruct (uninstalled_idle σ (sinv_run _ _ sinv_init R) U) as [Ep Eh].
    split; [exact Ep|]; split; [exact Eh|].
    destruct (srun_erase _ _ R) as (word & H).
    exact (all_unloaded_exact K_eq_dec Σ prog IsAcq word (res σ) H U).
  Qed.

  (** ** Issue and land stay one step of the program

      In this runtime a fiber that issued an acquisition neither diverts
      nor restarts until it lands ([swaits]). So a pending fiber is always
      Loading, at its operation, and the landing always has a load to
      land in. The [Split] section below drops that wait, and shows what
      goes wrong. *)
  Theorem pending_loading σ n : SInv σ -> In n (pend σ) -> loadingb (rcore (res σ)) n = true.
  Proof.
    intros ((_ & _ & A) & _) I.
    destruct (A n I) as (f & k & a & κ & acc & w & Hn & Hf).
    cbn [proj fst] in Hn; unfold loadingb; rewrite Hn, Hf; reflexivity.
  Qed.

  Theorem pending_waits σ σ' n :
    sstep σ σ' -> In n (pend σ) -> In n (pend σ') ->
    rcore (res σ') = rcore (res σ) \/
    exists ℓ, step (rcore (res σ)) ℓ = Some (rcore (res σ')) /\ AsyncAcquire.other n ℓ = true.
  Proof.
    intros S I I'.
    destruct S as [rs p h m _ _ _|rs p h m rs' _ H|rs p h ℓ rs' Wt H]; cbn [res pend] in *.
    - left; reflexivity.
    - right; exists (LStep m); split; [exact (rstep_core K_eq_dec Σ prog IsAcq _ _ _ H)|].
      cbn; apply negb_true_iff, Nat.eqb_neq; intros ->; exact (remove_In _ _ _ I').
    - right; exists (rlabel ℓ); split; [exact (rstep_core K_eq_dec Σ prog IsAcq _ _ _ H)|].
      destruct (rlabel ℓ) as [c|m|m|m|m|m|m|m|m|m|m|m i|m]; cbn in Wt |- *; try reflexivity;
        apply negb_true_iff, Nat.eqb_neq; intros ->;
        first [apply orb_false_iff in Wt as [Wt _] | idtac]; exact (mem_false_inv n p Wt I).
  Qed.
End Settling.

(** * The gap: issue and land split (edsl/FREER.md 36)

    The EDSL adapter on the fork line issued an asynchronous acquisition
    in one instruction of [@cordisjs/freer] (an effect that calls the
    resource's [acquire]) and landed it in the next ([acquire]). Between
    the two the package checks whether the load is still current. If the
    load was abandoned right there, the package stopped, [apply] returned,
    and the core unloaded the fiber while the acquisition was still in
    flight. When it came back, nobody took it. The schedule explorer
    ([edsl/test/explore.mjs]) found it on fork [4.0.0-rc.16+fork.8]:
    disposing the dependent two microtasks after its first acquisition
    landed leaked the second.

    In the model this is the runtime above without the wait: a pending
    fiber may divert and restart. A landing that finds its fiber no longer
    Loading has no load to land in: the acquisition is lost ([sp_lost]).
    Its core part is still a core execution ([split_erase]), but the lost
    acquisition is no step of it: the journal does not have it, so
    [all_unloaded_exact] says nothing about it. [Table.lost_outlives] is a
    run in which it is held after every fiber is gone. In the settling
    runtime a pending fiber is always Loading ([pending_loading]), so no
    landing is lost.

    The adapter now keeps the wait: the effect that issues an acquisition
    gets an undo that, unless [acquire] has claimed it, waits for it to
    land and then releases it. The core waits for that undo, which is the
    last item of the abandoned load, so nothing else of the fiber happens
    before the landing. That this realizes [swaits] is argued here, not
    proved: the core diverts first and stalls at that undo, while the
    model lands first and diverts after. *)
Section Split.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Label := (@Label C).
  Local Notation step := (step K_eq_dec Σ prog).

  Record PState : Type := mkP { pcore : State; ppend : list nat; lost : list nat }.

  Definition pinit : PState := mkP (@init K Σ C) [] [].

  (** Only the fiber's own step waits for the landing. *)
  Definition pwaits (p : list nat) (ℓ : Label) : bool :=
    match ℓ with LStep n => mem n p | _ => false end.

  Inductive pstep : PState -> PState -> Prop :=
  | sp_issue γ p l n :
      AsyncAcquire.AtOp Σ γ n -> ~ In n p -> pstep (mkP γ p l) (mkP γ (n :: p) l)
  | sp_land γ p l n γ' :
      In n p -> step γ (LStep n) = Some γ' -> pstep (mkP γ p l) (mkP γ' (remove Nat.eq_dec n p) l)
  (** The acquisition comes back after its fiber left Loading: nobody takes it. *)
  | sp_lost γ p l n :
      In n p -> loadingb Σ γ n = false -> pstep (mkP γ p l) (mkP γ (remove Nat.eq_dec n p) (n :: l))
  | sp_other γ p l ℓ γ' :
      pwaits p ℓ = false -> step γ ℓ = Some γ' -> pstep (mkP γ p l) (mkP γ' p l).

  Inductive prun : PState -> PState -> Prop :=
  | pr_nil σ : prun σ σ
  | pr_cons σ σ1 σ2 : pstep σ σ1 -> prun σ1 σ2 -> prun σ σ2.

  Theorem split_erase σ σ' :
    prun σ σ' -> exists ls, run_labels K_eq_dec Σ prog (pcore σ) ls = Some (pcore σ').
  Proof.
    intros R; induction R as [σ|σ σ1 σ2 S _ (ls & IH)]; [exists []; reflexivity|].
    destruct S as [γ p l n|γ p l n γ' _ H|γ p l n|γ p l ℓ γ' _ H]; cbn [pcore] in *;
      solve [exists ls; exact IH
            | exists (LStep n :: ls); cbn [run_labels]; rewrite H; exact IH
            | exists (ℓ :: ls); cbn [run_labels]; rewrite H; exact IH].
  Qed.
End Split.

(** ** A table to run on

    One service, a read-only bool; its one operation stands for the
    acquisition. [true]: a provider of key 0. [false]: a dependent on key
    0 whose program is the acquisition. Fiber 0 is the provider, fiber 2
    the dependent (the provision takes a name too). *)
Module Table.
  Definition RS : Service := {|
    St := bool; st_eq := eq; st_eq_equiv := (@RelationClasses.eq_equivalence bool);
    Op := unit; Out := bool;
    run := fun _ _ s => Some (s, fun x => x, s) |}.

  Definition prg (c : bool) : @Component nat RS bool :=
    if c then @mkComponent nat RS bool [] [0] (PProvide 0 (true : St RS) PDone) []
    else @mkComponent nat RS bool [0] [] (POp 0 (tt : Op RS) (fun _ => PDone)) [].

  (** The provider starts. The dependent begins and issues its
      acquisition; it is disposed, diverts while the acquisition is in
      flight, unloads and is removed. The acquisition comes back and is
      lost. The provider goes too. *)
  Theorem lost_outlives :
    exists σ, prun Nat.eq_dec RS prg (pinit RS) σ /\
      (forall n, fibers RS (pcore RS σ) n = None) /\
      (forall t, oplog RS (pcore RS σ) t = None) /\
      lost RS σ = [2].
  Proof.
    eexists; split.
    { eapply pr_cons; [apply (sp_other _ _ _ _ _ _ (OInsert true)); [reflexivity | cbv; reflexivity]|].
      eapply pr_cons; [apply (sp_other _ _ _ _ _ _ (LBegin 0)); [reflexivity | cbv; reflexivity]|].
      eapply pr_cons; [apply (sp_other _ _ _ _ _ _ (LStep 0)); [reflexivity | cbv; reflexivity]|].
      eapply pr_cons; [apply (sp_other _ _ _ _ _ _ (LStep 0)); [reflexivity | cbv; reflexivity]|].
      eapply pr_cons; [apply (sp_other _ _ _ _ _ _ (OInsert false)); [reflexivity | cbv; reflexivity]|].
      eapply pr_cons; [apply (sp_other _ _ _ _ _ _ (LBegin 2)); [reflexivity | cbv; reflexivity]|].
      eapply pr_cons; [apply (sp_issue _ _ _ _ _ _ 2); [do 6 eexists; split; [cbv; reflexivity | reflexivity] | cbn; tauto]|].
      (* disposed while the acquisition is in flight: it diverts without waiting *)
      eapply pr_cons; [apply (sp_other _ _ _ _ _ _ (ODispose 2)); [reflexivity | cbv; reflexivity]|].
      eapply pr_cons; [apply (sp_other _ _ _ _ _ _ (LDivert 2)); [reflexivity | cbv; reflexivity]|].
      eapply pr_cons; [apply (sp_other _ _ _ _ _ _ (LUnloaded 2)); [reflexivity | cbv; reflexivity]|].
      eapply pr_cons; [apply (sp_other _ _ _ _ _ _ (LRemove 2)); [reflexivity | cbv; reflexivity]|].
      (* it comes back: no load to land in *)
      eapply pr_cons; [apply (sp_lost _ _ _ _ _ _ 2); [left; reflexivity | cbv; reflexivity]|].
      eapply pr_cons; [apply (sp_other _ _ _ _ _ _ (ODispose 0)); [reflexivity | cbv; reflexivity]|].
      eapply pr_cons; [apply (sp_other _ _ _ _ _ _ (LLeave 0)); [reflexivity | cbv; reflexivity]|].
      eapply pr_cons; [apply (sp_other _ _ _ _ _ _ (LUndo 0)); [reflexivity | cbv; reflexivity]|].
      eapply pr_cons; [apply (sp_other _ _ _ _ _ _ (LUnloaded 0)); [reflexivity | cbv; reflexivity]|].
      eapply pr_cons; [apply (sp_other _ _ _ _ _ _ (LRemove 0)); [reflexivity | cbv; reflexivity]|].
      apply pr_nil. }
    cbn; split; [|split; [|reflexivity]].
    - intros n; cbv.
      repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
    - intros t; reflexivity.
  Qed.
End Table.

Print Assumptions sinv_step.
Print Assumptions halted_frozen.
Print Assumptions squiet_settled.
Print Assumptions settling_exact.
Print Assumptions pending_loading.
Print Assumptions split_erase.
Print Assumptions Table.lost_outlives.
