(** * Local rewind terminates (Ext/Rewind.v, continued)

    [Rewind.rewind_settles] says that from every state some extended run
    gets every fiber back to [PRun]. This file proves the strong form,
    for extended runs without orchestration ([EStep false]):

    - [rewind_terminates]: [ERel] is well founded, i.e. every sequence of
      extended steps, each taken from a state with [CInv] and [PhI],
      stops; [rewind_no_infinite]: there is no infinite extended run from a
      [CInv] state with [PhI].
    - [rewind_stuck]: a [CInv] state with [PhI] from which no extended step
      is possible has every fiber in [PRun] and is [quiet] for the core
      rules. A fiber that is rewinding or giving up can always undo an item
      or end its unload (it provides nothing, so [held] never blocks); a
      waiting one can always give up ([ORestart], or [LDivert] once
      disposed).
    - [rewind_converges]: both, from every state an extended run reaches
      from a [CInv] start in [PRun].

    So every maximal extended run is finite and ends with every fiber back
    in [PRun] in a quiet state: the TLA properties [RSettled] /
    [RConverges] without orchestration. No fairness assumption is needed.
    In TLA weak fairness only rules out a run that stops at a state where
    a step is still enabled; here a maximal run does not stop there, and
    no run is infinite at all.

    Why no fairness is needed: a fiber that may rewind is a root that
    provides nothing, so nothing depends on it. Its steps change no other
    fiber's record and no binding's pid or owner, hence no other fiber's
    target ([LFrame], [lframe_target]). The measure is lexicographic:
    - [PhiA]: the vector of [Termination.Phi], over the fibers that provide
      something (non-leaves), rank by rank. A core step of a non-leaf
      lowers it as in [Termination.phi_drop] ([nonleaf_drop]).
    - [Bs]: the sum over leaves of [nu], a measure by phase. A step of a
      leaf keeps [PhiA] and lowers [Bs] ([leaf_measure]); a step of a
      non-leaf may raise [Bs] arbitrarily (it can change leaves' targets).
    [nu] in [PRun] is the core [Termination.mu] plus [extra], which is
    positive only while the target differs from the view, the only time
    [es_rewind] is enabled. With [D] the number of declared keys of the
    fiber's current component and [Big] above everything a waiting fiber
    can still do in one round:
    - [PRew]: [D * Big + Bwait + 1 + |acc|];
    - [PWait]: [D * Big + Bwait];
    - [PGive]: [D * Big + |acc| + G0].
    [es_deeper] lowers [D] ([Rewind.deeper_progress]), so the cycle
    [PWait -> PGive -> PWait] is paid for by [D]; [es_resume] lands in
    [PRun] with the target equal to the view, where [extra] is 0; a new
    rewind needs a new change of the target, which only a non-leaf step
    can bring, and that lowers [PhiA] ([ext_drop]).

    Hypotheses: those of core termination ([HK], a rank with a bound,
    [NoSpawn]) and the table hypotheses [Hdeps], [Hprovs];
    [rewind_converges] also uses [Hbody] and [Total], to keep [CInv] along
    the run. No axioms.

    Not covered: runs with orchestration (reactions spawn children, and
    inserts, disposals and restarts can go on for ever); fibers that
    provide keys do not rewind. *)

From Stdlib Require Import List PeanoNat Bool Lia Wf_nat.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence.
From Cordis Require Import Ext.Rewind.
Import ListNotations.

Section RewindTerm.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Life := (@Life K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation View := (@View K).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation target := (target Σ prog).
  Local Notation target_is := (target_is K_eq_dec Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).

  Variable drop : C -> list K -> C.
  Hypothesis Hdeps : forall c ks, cdeps (drop c ks) = kdrop K_eq_dec ks (cdeps c).
  Hypothesis Hprovs : forall c ks, cprovs (drop c ks) = cprovs c.
  Hypothesis Hbody : forall c ks, cbody (drop c ks) = cbody c.
  Variable Kb : nat.
  Hypothesis HK : forall c, Bounded Σ Kb (cbody c).
  Variable rank : C -> nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Variable Rb : nat.
  Hypothesis Hbnd : forall c, rank c <= Rb.
  Hypothesis NoSpawn : forall c c', ~ SpawnIn Σ c' (cbody c).
  Hypothesis Total : forall c k, In k (cprovs c) -> AllDoneProv Σ k (cbody c).

  Local Notation CInv := (CInv K_eq_dec Σ prog Kb).
  Local Notation TInv := (TInv K_eq_dec Σ prog Kb).
  Local Notation PhI := (PhI Σ prog drop).
  Local Notation EStep := (EStep K_eq_dec Σ prog drop false).
  Local Notation tmu := (Termination.mu K_eq_dec Σ prog Kb).

  (** ** Leaves: fibers that provide nothing *)
  Definition leafb (f : Fiber) : bool := match cprovs (fcomp f) with [] => true | _ => false end.

  Lemma leafb_true f : leafb f = true <-> cprovs (fcomp f) = [].
  Proof. unfold leafb; destruct (cprovs (fcomp f)); split; congruence. Qed.

  (** A step that changes only fiber [n], a leaf, and keeps the pid and
      owner of every binding, changes no key's visibility. *)
  Definition LFrame (γ γ' : State) (n : nat) : Prop :=
    (forall m, m <> n -> fibers γ' m = fibers γ m) /\
    (forall k, binds γ' k = binds γ k \/
       exists b b', binds γ k = Some b /\ binds γ' k = Some b' /\ pid b' = pid b /\ owner b' = owner b).

  Lemma lframe_visible γ γ' n fn k :
    WF γ -> fibers γ n = Some fn -> leafb fn = true -> LFrame γ γ' n ->
    visible Σ γ' k = visible Σ γ k.
  Proof.
    intros W Hn Hl [F1 F2]; apply leafb_true in Hl.
    assert (Ow : forall b, binds γ k = Some b -> fibers γ' (owner b) = fibers γ (owner b)).
    { intros b Hb; apply F1; exact (noprov_owner K_eq_dec Σ prog γ n fn k b W Hn Hl Hb). }
    unfold visible; destruct (F2 k) as [E|(b & b' & Hb & Hb' & Hp & Ho)].
    - rewrite E; destruct (binds γ k) as [b|] eqn:Hb; [rewrite (Ow b eq_refl)|]; reflexivity.
    - rewrite Hb, Hb', Ho, Hp, (Ow b Hb); reflexivity.
  Qed.

  Lemma lframe_resolve γ γ' n fn ks :
    WF γ -> fibers γ n = Some fn -> leafb fn = true -> LFrame γ γ' n ->
    resolve Σ γ' ks = resolve Σ γ ks.
  Proof.
    intros W Hn Hl F; apply resolve_stable; intros k _; exact (lframe_visible γ γ' n fn k W Hn Hl F).
  Qed.

  Lemma lframe_target γ γ' n fn m :
    WF γ -> fibers γ n = Some fn -> leafb fn = true -> LFrame γ γ' n -> m <> n ->
    target γ' m = target γ m.
  Proof.
    intros W Hn Hl F Hm; unfold Calculus.target; rewrite (proj1 F m Hm).
    destruct (fibers γ m) as [fm|]; [|reflexivity].
    destruct (disposed fm); [reflexivity|]; exact (lframe_resolve γ γ' n fn _ W Hn Hl F).
  Qed.

  (** Without spawn items the weight of a list is its length. *)
  Lemma Wt_nosp (γ : State) (l : list Undo) : (forall m, ~ In (USpawn Σ m) l) ->
    Wt Σ γ l = length l.
  Proof.
    induction l as [|u l IH]; intros H; [reflexivity|]; cbn.
    destruct u as [k p t g|k p|m]; [| |exfalso; exact (H m (or_introl eq_refl))];
      cbn [wt]; rewrite IH; [reflexivity| |reflexivity|]; intros m Hm; exact (H m (or_intror Hm)).
  Qed.

  Lemma tmu_frame γ γ' m fm :
    (forall x, ~ In (USpawn Σ x) (acc_of (life fm))) ->
    target γ' m = target γ m -> tmu γ' m fm = tmu γ m fm.
  Proof.
    intros NS Ht.
    assert (Ti : forall w, target_is γ' m w = target_is γ m w) by (intros w; unfold Calculus.target_is; rewrite Ht; reflexivity).
    unfold Termination.mu, muU; rewrite Ht.
    destruct (life fm) as [z|P acc w|acc w|acc w z] eqn:Hl; cbn [acc_of] in NS; rewrite ?Ti;
      rewrite ?(Wt_nosp γ' acc NS), ?(Wt_nosp γ acc NS); reflexivity.
  Qed.
  (** ** A leaf's own core step only touches the leaf *)
  Lemma lframe_set_fiber γ n f : LFrame γ (set_fiber Σ γ n f) n.
  Proof.
    split; [intros m Hm; cbn; unfold fupd; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity|].
    intros k; left; reflexivity.
  Qed.

  Lemma lframe_trans γ γ1 γ2 n : LFrame γ γ1 n -> LFrame γ1 γ2 n -> LFrame γ γ2 n.
  Proof.
    intros [A1 B1] [A2 B2]; split; [intros m Hm; rewrite A2, A1 by exact Hm; reflexivity|].
    intros k; destruct (B2 k) as [E2|(b1 & b2 & H1 & H2 & P2 & O2)]; destruct (B1 k) as [E1|(b & b1' & H & H1' & P1 & O1)].
    - left; congruence.
    - right; exists b, b1'; rewrite E2; auto.
    - right; exists b1, b2; rewrite <- E1; auto.
    - rewrite H1 in H1'; injection H1' as <-; right; exists b, b2; repeat split; congruence.
  Qed.

  Lemma lstep_lframe γ γ' n ℓ fn :
    CInv γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> fibers γ n = Some fn -> leafb fn = true ->
    LFrame γ γ' n.
  Proof.
    intros C0 Hin H Hn Hl.
    pose proof (c_t _ _ _ _ _ C0) as T; pose proof (c_ns _ _ _ _ _ C0) as NS.
    destruct (lstep_effects K_eq_dec Σ prog Kb rank Hrank γ γ' n ℓ fn T Hin H Hn) as (E1 & E2 & _ & _ & EB).
    split.
    - intros m Hm; destruct (fibers γ m) as [fm|] eqn:Hfm.
      + destruct (E1 m fm Hm Hfm) as [E|[_ Hsp]]; [exact E | exfalso; exact (NS n fn m Hn Hsp)].
      + destruct (fibers γ' m) as [fm'|] eqn:Hfm'; [|reflexivity].
        destruct (E2 m fm' Hfm Hfm') as [_ Hs]; exfalso; exact (NoSpawn _ _ Hs).
    - intros k; destruct (EB k) as [E|[E|E]]; [left; exact E | right; exact E|].
      apply leafb_true in Hl; unfold fprovs in E; rewrite Hl in E; discriminate.
  Qed.

  (** What the leaf's own life can become in one lifecycle step. *)
  Lemma load_step_life γ n f P acc w f' :
    fibers (load_step K_eq_dec Σ prog γ n f P acc w) n = Some f' ->
    (exists P' acc', life f' = Loading Σ P' acc' w) \/ (P = PDone /\ life f' = Active Σ acc w) \/
    (exists acc' z, life f' = Unloading Σ acc' w z).
  Proof.
    assert (G : forall γ1 l, fibers (set_life Σ γ1 n f l) n = Some f' -> life f' = l).
    { intros γ1 l E; rewrite fibers_set_life, Nat.eqb_refl in E; injection E as <-; reflexivity. }
    unfold load_step; destruct P as [| |k a κ|k s P'|c P']; intros E.
    - right; left; split; [reflexivity | exact (G _ _ E)].
    - right; right; eexists _, _; exact (G _ _ E).
    - repeat match type of E with context [match ?e with _ => _ end] => destruct e end;
        apply G in E; eauto.
    - repeat match type of E with context [match ?e with _ => _ end] => destruct e end;
        apply G in E; eauto.
    - destruct (conflict _ _ _ _ _); apply G in E; eauto.
  Qed.

  Lemma own_shape γ γ' n ℓ f f' :
    In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> fibers γ n = Some f -> fibers γ' n = Some f' ->
    (forall P' acc' w', life f' = Loading Σ P' acc' w' -> (exists P acc, life f = Loading Σ P acc w') \/ target γ n = Some w') /\
    (forall acc' w', life f' = Active Σ acc' w' -> target_is γ n w' = true).
  Proof.
    intros Hin H Hn Hn'.
    assert (G : forall γ1 g l, fibers (set_life Σ γ1 n g l) n = Some f' -> life f' = l).
    { intros γ1 g l E; rewrite fibers_set_life, Nat.eqb_refl in E; injection E as <-; reflexivity. }
    assert (U : forall acc w z, life f' = Unloading Σ acc w z ->
              (forall P' acc' w', life f' = Loading Σ P' acc' w' -> (exists P acc, life f = Loading Σ P acc w') \/ target γ n = Some w') /\
              (forall acc' w', life f' = Active Σ acc' w' -> target_is γ n w' = true)).
    { intros acc w z E; split; intros; congruence. }
    assert (Ina : forall z, life f' = Inactive Σ z ->
              (forall P' acc' w', life f' = Loading Σ P' acc' w' -> (exists P acc, life f = Loading Σ P acc w') \/ target γ n = Some w') /\
              (forall acc' w', life f' = Active Σ acc' w' -> target_is γ n w' = true)).
    { intros z E; split; intros; congruence. }
    cbn [lifecycle_labels In] in Hin;
      destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]; cbn [Calculus.step] in H; rewrite Hn in H.
    - destruct (life f) as [[z|]|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      destruct (Calculus.target _ _ _ _) as [w|] eqn:Ht; [|discriminate]; injection H as <-.
      apply G in Hn'; split; intros; [right; congruence | congruence].
    - destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      destruct (may_step _ _ _ _ _ _ _) eqn:Hm; [|discriminate]; injection H as <-.
      destruct (load_step_life γ n f P acc w f' Hn') as [(P' & acc' & E)|[[-> E]|(acc' & z & E)]].
      + split; intros; [left; exists P, acc; congruence | congruence].
      + split; intros; [congruence|]; rewrite E in H; injection H as <- <-; exact Hm.
      + exact (U _ _ _ E).
    - destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      destruct (Calculus.target_is _ _ _ _ _ _); [discriminate|]; injection H as <-; exact (U _ _ _ (G _ _ _ Hn')).
    - destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      destruct (Calculus.target_is _ _ _ _ _ _); [discriminate|]; injection H as <-; exact (U _ _ _ (G _ _ _ Hn')).
    - assert (H' : step γ (LUndo n) = Some γ') by (cbn [Calculus.step]; rewrite Hn; exact H).
      destruct (undo_shape K_eq_dec Σ prog γ γ' n f H' Hn) as (u & acc & w & z & _ & E & _).
      rewrite Hn' in E; injection E as ->; exact (U acc w z eq_refl).
    - destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      destruct acc as [|[| |m] acc]; try discriminate.
      destruct (fibers γ m) as [g|] eqn:Hg; [|discriminate].
      destruct (held _ _ _ _ || disposed g); [discriminate|]; injection H as <-.
      cbn in Hn'; unfold fupd in Hn'; destruct (Nat.eqb_spec n m) as [<-|].
      + injection Hn' as <-; rewrite Hg in Hn; injection Hn as <-; exact (U _ _ _ Hl).
      + rewrite Hn in Hn'; injection Hn' as <-; exact (U _ _ _ Hl).
    - destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      destruct acc; [|discriminate]; injection H as <-; exact (Ina _ (G _ _ _ Hn')).
    - destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      destruct (disposed f && negb (has_child _ _ _)); [|discriminate]; injection H as <-.
      cbn in Hn'; unfold fupd in Hn'; rewrite Nat.eqb_refl in Hn'; discriminate.
  Qed.

  (** ** The measure *)
  Definition Bm' : nat := 3 * Kb + 11.
  Definition Bwait : nat := 2 * Bm' + Kb + 1.
  Definition Big : nat := Bwait + 1.
  Definition G0 : nat := Bm' + 1.
  Definition Dn (f : Fiber) : nat := length (cdeps (fcomp f)).

  (** What a running leaf may still spend on rewinds: only while its target
      differs from its view, when [es_rewind] is possible. *)
  Definition extra (γ : State) (n : nat) (f : Fiber) : nat :=
    match life f with
    | Loading _ _ _ w => if target_is γ n w then 0 else Dn f * Big + Bwait + 1 + Kb
    | Active _ acc w => if target_is γ n w then 0 else Dn f * Big + Bwait + 1 + length acc
    | _ => 0
    end.

  Definition nu (x : @Phase K C) (γ : State) (n : nat) (f : Fiber) : nat :=
    match x with
    | PRun => tmu γ n f + extra γ n f
    | PRew _ => Dn f * Big + Bwait + 1 + length (acc_of (life f))
    | PWait _ _ => Dn f * Big + Bwait
    | PGive _ => Dn f * Big + length (acc_of (life f)) + G0
    end.

  (** Non-leaves are measured as in [Termination], rank by rank; leaves by
      [nu], summed. *)
  Definition contribA (γ : State) (r m : nat) : nat :=
    match fibers γ m with
    | Some f => if leafb f then 0 else if Nat.eqb (rank (fcomp f)) r then tmu γ m f else 0
    | None => 0
    end.
  Definition PhiA (γ : State) (r : nat) : nat := sumf (contribA γ r) (names Σ γ).

  Definition contribB (γ : State) (ph : @Ph K C) (m : nat) : nat :=
    match fibers γ m with
    | Some f => if leafb f then nu (ph m) γ m f else 0
    | None => 0
    end.
  Definition Bs (γ : State) (ph : @Ph K C) : nat := sumf (contribB γ ph) (names Σ γ).

  Lemma sumf_ext (g : nat -> nat) (γ : State) M :
    WF γ -> next γ <= M -> (forall x, fibers γ x = None -> g x = 0) ->
    sumf g (names Σ γ) = sumf g (seq 0 M).
  Proof.
    intros W HM Hz; unfold names.
    replace M with (next γ + (M - next γ)) by lia.
    rewrite seq_app, sumf_app.
    rewrite (sumf_zero _ (seq (0 + next γ) _)); [lia|].
    intros x Hx; apply in_seq in Hx; apply Hz.
    destruct (fibers γ x) eqn:E; [|reflexivity].
    apply (wf_names K_eq_dec Σ prog γ W) in E; lia.
  Qed.

  Lemma PhiA_ext γ r M : WF γ -> next γ <= M -> PhiA γ r = sumf (contribA γ r) (seq 0 M).
  Proof. intros W HM; apply (sumf_ext _ γ M W HM); intros x E; unfold contribA; rewrite E; reflexivity. Qed.

  Lemma Bs_ext γ ph M : WF γ -> next γ <= M -> Bs γ ph = sumf (contribB γ ph) (seq 0 M).
  Proof. intros W HM; apply (sumf_ext _ γ M W HM); intros x E; unfold contribB; rewrite E; reflexivity. Qed.

  Lemma tmu_inactive γ n f z : life f = Inactive Σ z -> tmu γ n f <= Bm'.
  Proof.
    intros Hl; unfold Termination.mu, Bm', Bm, dflag; rewrite Hl.
    destruct z; [|destruct (Calculus.target _ _ _ _)]; destruct (disposed f); lia.
  Qed.

  Lemma nu_frame x γ γ' m fm :
    (forall y, ~ In (USpawn Σ y) (acc_of (life fm))) ->
    target γ' m = target γ m -> nu x γ' m fm = nu x γ m fm.
  Proof.
    intros NS Ht; destruct x; cbn [nu]; try reflexivity.
    rewrite (tmu_frame γ γ' m fm NS Ht); f_equal.
    unfold extra, Calculus.target_is; rewrite Ht; reflexivity.
  Qed.

  (** A step that changes only a leaf [n], keeps it a leaf and lowers its
      [nu] keeps [PhiA] and lowers [Bs]. *)
  Lemma leaf_measure γ ph γ' ph' n fn :
    WF γ -> WF γ' -> NoSpawnInv Σ γ -> fibers γ n = Some fn -> leafb fn = true -> LFrame γ γ' n ->
    (forall m, m <> n -> ph' m = ph m) ->
    (forall fn', fibers γ' n = Some fn' -> leafb fn' = true) ->
    (match fibers γ' n with Some fn' => nu (ph' n) γ' n fn' | None => 0 end) < nu (ph n) γ n fn ->
    (forall r, PhiA γ' r = PhiA γ r) /\ Bs γ' ph' < Bs γ ph.
  Proof.
    intros W W' NS Hn Hl F Eph Hl' Hlt.
    assert (Oth : forall m fm, m <> n -> fibers γ m = Some fm ->
               fibers γ' m = Some fm /\ target γ' m = target γ m /\
               (forall y, ~ In (USpawn Σ y) (acc_of (life fm)))).
    { intros m fm Hm Hfm; split; [rewrite (proj1 F m Hm); exact Hfm|]; split.
      - exact (lframe_target γ γ' n fn m W Hn Hl F Hm).
      - intros y; exact (NS m fm y Hfm). }
    set (M := next γ + next γ').
    assert (Hn0 : n < M) by (pose proof (wf_names K_eq_dec Σ prog γ W n fn Hn); lia).
    split.
    - intros r; rewrite (PhiA_ext γ' r M W') by lia; rewrite (PhiA_ext γ r M W) by lia.
      apply sumf_eq; intros m _; unfold contribA.
      destruct (Nat.eq_dec m n) as [->|Hm].
      + rewrite Hn, Hl; destruct (fibers γ' n) as [fn'|] eqn:E; [rewrite (Hl' fn' eq_refl)|]; reflexivity.
      + destruct (fibers γ m) as [fm|] eqn:Hfm.
        * destruct (Oth m fm Hm Hfm) as (E & Ht & NSm); rewrite E, (tmu_frame γ γ' m fm NSm Ht); reflexivity.
        * rewrite (proj1 F m Hm), Hfm; reflexivity.
    - rewrite (Bs_ext γ' ph' M W') by lia; rewrite (Bs_ext γ ph M W) by lia.
      apply (sumf_lt _ _ _ n); [| apply in_seq; lia |].
      + intros m _; unfold contribB.
        destruct (Nat.eq_dec m n) as [->|Hm].
        * rewrite Hn, Hl; destruct (fibers γ' n) as [fn'|] eqn:E; [rewrite (Hl' fn' eq_refl)|]; lia.
        * destruct (fibers γ m) as [fm|] eqn:Hfm.
          -- destruct (Oth m fm Hm Hfm) as (E & Ht & NSm); rewrite E, (Eph m Hm), (nu_frame _ γ γ' m fm NSm Ht); lia.
          -- rewrite (proj1 F m Hm), Hfm; lia.
      + unfold contribB; rewrite Hn, Hl; destruct (fibers γ' n) as [fn'|] eqn:E; [rewrite (Hl' fn' eq_refl)|]; exact Hlt.
  Qed.

  (** ** A step of a non-leaf lowers [PhiA] ([Termination.phi_drop] on
      non-leaves) *)
  Lemma nonleaf_drop γ γ' n ℓ fn :
    CInv γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> fibers γ n = Some fn -> leafb fn = false ->
    lexR Rb (PhiA γ') (PhiA γ).
  Proof.
    intros C0 Hin H Hn Hnl.
    pose proof (c_t _ _ _ _ _ C0) as I.
    pose proof (tinv_step K_eq_dec Σ prog Kb HK γ γ' ℓ I H) as I'.
    pose proof (lstep_effects K_eq_dec Σ prog Kb rank Hrank γ γ' n ℓ fn I Hin H Hn) as EF.
    pose proof EF as (E1 & E2 & E3 & E5 & _).
    set (r0 := rank (fcomp fn)).
    assert (P1 : forall r, r <= r0 -> forall m,
              contribA γ' r m <= contribA γ r m /\
              (m <> n \/ r < r0 -> contribA γ' r m = contribA γ r m)).
    { intros r Hr m; unfold contribA.
      destruct (Nat.eq_dec m n) as [->|Hmn].
      - rewrite Hn, Hnl.
        pose proof (mu_drop K_eq_dec Σ prog Kb rank Hrank γ γ' n ℓ fn I Hin H Hn) as Hd.
        destruct (fibers γ' n) as [fn'|] eqn:Hn'.
        + destruct (E3 fn' eq_refl) as [Hc _].
          assert (Hl' : leafb fn' = false) by (unfold leafb; rewrite Hc; exact Hnl).
          rewrite Hl', Hc.
          destruct (Nat.eqb_spec (rank (fcomp fn)) r) as [Er|Er].
          * split; [lia|]; intros [Cx|Cx]; [contradiction | subst r0; lia].
          * split; [lia | intros; reflexivity].
        + destruct (Nat.eqb_spec (rank (fcomp fn)) r) as [Er|Er].
          * split; [lia|]; intros [Cx|Cx]; [contradiction | subst r0; lia].
          * split; [lia | intros; reflexivity].
      - destruct (fibers γ m) as [fm|] eqn:Hm.
        + destruct (Compare_dec.le_lt_dec (rank (fcomp fm)) r0) as [Hle|Hgt].
          * destruct (mu_other K_eq_dec Σ prog Kb rank Hrank γ γ' n ℓ fn m fm I Hin H Hn Hmn Hm Hle) as [Hm' Hmu].
            rewrite Hm', Hmu; split; [lia | auto].
          * destruct (E1 m fm Hmn Hm) as [Hm'|[Hm' _]]; rewrite Hm'; unfold leafb; cbn [Calculus.comp];
              (destruct (cprovs (fcomp fm)); [split; [lia | auto]|]);
              (destruct (Nat.eqb_spec (rank (fcomp fm)) r); [subst r0; lia | split; [lia | auto]]).
        + destruct (fibers γ' m) as [fm'|] eqn:Hm'; [|split; [lia | auto]].
          destruct (E2 m fm' Hm Hm') as [_ HS]; exfalso; exact (NoSpawn _ _ HS). }
    assert (P2 : contribA γ' r0 n < contribA γ r0 n).
    { unfold contribA; rewrite Hn, Hnl; subst r0; rewrite Nat.eqb_refl.
      pose proof (mu_drop K_eq_dec Σ prog Kb rank Hrank γ γ' n ℓ fn I Hin H Hn) as Hd.
      destruct (fibers γ' n) as [fn'|] eqn:Hn'; [|exact Hd].
      destruct (E3 fn' eq_refl) as [Hc _].
      assert (Hl' : leafb fn' = false) by (unfold leafb; rewrite Hc; exact Hnl).
      rewrite Hl', Hc, Nat.eqb_refl; exact Hd. }
    set (M := next γ + next γ').
    pose proof (t_wf _ _ _ _ _ I) as W; pose proof (t_wf _ _ _ _ _ I') as W'.
    exists r0; split; [apply Hbnd|]; split.
    - intros i Hi.
      rewrite (PhiA_ext γ' i M W') by lia; rewrite (PhiA_ext γ i M W) by lia.
      apply sumf_eq; intros m _; apply (proj2 (P1 i ltac:(lia) m)); right; exact Hi.
    - rewrite (PhiA_ext γ' r0 M W') by lia; rewrite (PhiA_ext γ r0 M W) by lia.
      apply (sumf_lt _ _ _ n); [intros m _; exact (proj1 (P1 r0 (le_n _) m)) | | exact P2].
      apply in_seq; pose proof (wf_names K_eq_dec Σ prog γ W n fn Hn); lia.
  Qed.

  (** ** Every extended step lowers the measure *)
  Lemma divert_tis γ γ' n f P acc w :
    step γ (LDivert n) = Some γ' -> fibers γ n = Some f -> life f = Loading Σ P acc w -> target_is γ n w = false.
  Proof.
    cbn [Calculus.step]; intros H Hn Hl; rewrite Hn, Hl in H.
    destruct (Calculus.target_is _ _ _ _ _ _); [discriminate | reflexivity].
  Qed.

  Lemma leave_tis γ γ' n f acc w :
    step γ (LLeave n) = Some γ' -> fibers γ n = Some f -> life f = Active Σ acc w -> target_is γ n w = false.
  Proof.
    cbn [Calculus.step]; intros H Hn Hl; rewrite Hn, Hl in H.
    destruct (Calculus.target_is _ _ _ _ _ _); [discriminate | reflexivity].
  Qed.

  Lemma lb_len γ n f P acc w : CInv γ -> fibers γ n = Some f -> life f = Loading Σ P acc w -> length acc <= Kb.
  Proof. intros C0 Hn Hl; exact (proj1 (t_lb _ _ _ _ _ (c_t _ _ _ _ _ C0) n f P acc w Hn Hl)). Qed.

  Lemma leafb_drop f c ks : cprovs c = [] -> fcomp f = drop c ks -> leafb f = true.
  Proof. intros Hp Hc; apply leafb_true; rewrite Hc, Hprovs; exact Hp. Qed.

  Lemma own_target γ γ' n fn fn' :
    WF γ -> fibers γ n = Some fn -> leafb fn = true -> LFrame γ γ' n -> fibers γ' n = Some fn' ->
    fcomp fn' = fcomp fn -> disposed fn' = disposed fn -> target γ' n = target γ n.
  Proof.
    intros W Hn Hl F Hn' Hc Hd; unfold Calculus.target; rewrite Hn', Hn, Hd, Hc.
    destruct (disposed fn); [reflexivity | exact (lframe_resolve γ γ' n fn _ W Hn Hl F)].
  Qed.

  Lemma extra_own γ γ' n ℓ fn fn' :
    In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> fibers γ n = Some fn -> fibers γ' n = Some fn' ->
    fcomp fn' = fcomp fn -> target γ' n = target γ n -> extra γ' n fn' <= extra γ n fn.
  Proof.
    intros Hin H Hn Hn' Hc Ht.
    destruct (own_shape γ γ' n ℓ fn fn' Hin H Hn Hn') as [OL OA].
    assert (Ti : forall w, target_is γ' n w = target_is γ n w) by (intros w; unfold Calculus.target_is; rewrite Ht; reflexivity).
    unfold extra at 1; destruct (life fn') as [z|P' acc' w'|acc' w'|acc' w' z] eqn:L'; try lia.
    - destruct (OL _ _ _ eq_refl) as [(P & acc & Lf)|Hw].
      + unfold extra, Dn; rewrite Lf, Ti, Hc; lia.
      + assert (E : target_is γ' n w' = true).
        { unfold Calculus.target_is; rewrite Ht, Hw; destruct (view_eq_dec _ w' w'); [reflexivity | contradiction]. }
        rewrite E; lia.
    - rewrite Ti, (OA _ _ eq_refl); lia.
  Qed.

  Definition Drop (γ : State) (ph : @Ph K C) (γ' : State) (ph' : @Ph K C) : Prop :=
    lexR Rb (PhiA γ') (PhiA γ) \/ ((forall r, PhiA γ' r = PhiA γ r) /\ Bs γ' ph' < Bs γ ph).

  Lemma mul_le a b : a <= b -> a * Big <= b * Big.
  Proof. intros H; apply Nat.mul_le_mono_r; exact H. Qed.

  Theorem ext_drop γ ph γ' ph' : CInv γ -> PhI γ ph -> EStep γ ph γ' ph' -> Drop γ ph γ' ph'.
  Proof.
    intros C0 PI S.
    pose proof (c_t _ _ _ _ _ C0) as T; pose proof (t_wf _ _ _ _ _ T) as W; pose proof (c_ns _ _ _ _ _ C0) as NS.
    destruct (ext_wf_step K_eq_dec Σ prog drop Hdeps Hprovs false γ ph γ' ph' W PI S) as [W' _].
    pose proof (ph_f _ _ _ _ _ PI) as F.
    assert (Bwait_big : 3 * Kb + 10 < Bwait /\ Kb + G0 < Bwait /\ Bm' < G0 /\ Bwait < Big)
      by (unfold Big, Bwait, G0, Bm'; lia).
    destruct S as [γ ph n ℓ γ' Hp Hin H|γ ph ℓ γ' Hf Ho H|γ ph n f ks γ' Hn Hp Hpar Hpv Hns HS
                  |γ ph n γ' Hp H|γ ph n ks γ' Hp H|γ ph n f ks acc w P Hn Hp Hlife HKp Htr
                  |γ ph n f c ks P acc w t Hn Hp Hlife Hd Hr Hw|γ ph n c ks γ' Hp HS|γ ph n f c ks ks' acc w P Hn Hp Hc Hlife HKp Hne Hnew Htr|γ ph n c γ1 f1 Hp H H1].
    - (* a core lifecycle step of a running fiber *)
      destruct (fibers γ n) as [fn|] eqn:Hn.
      2: { rewrite (step_absent K_eq_dec Σ prog γ n ℓ Hn Hin) in H; discriminate. }
      destruct (leafb fn) eqn:Hl; [right | left; exact (nonleaf_drop γ γ' n ℓ fn C0 Hin H Hn Hl)].
      pose proof (lstep_lframe γ γ' n ℓ fn C0 Hin H Hn Hl) as LF.
      destruct (lstep_effects K_eq_dec Σ prog Kb rank Hrank γ γ' n ℓ fn T Hin H Hn) as (_ & _ & E3 & _ & _).
      apply (leaf_measure γ ph γ' ph n fn W W' NS Hn Hl LF (fun _ _ => eq_refl)).
      + intros fn' Hn'; destruct (E3 fn' Hn') as [Hc _]; unfold leafb; rewrite Hc; exact Hl.
      + rewrite Hp; cbn [nu].
        pose proof (mu_drop K_eq_dec Σ prog Kb rank Hrank γ γ' n ℓ fn T Hin H Hn) as Hd.
        destruct (fibers γ' n) as [fn'|] eqn:Hn'; [|lia].
        destruct (E3 fn' eq_refl) as [Hc Hdi].
        pose proof (extra_own γ γ' n ℓ fn fn' Hin H Hn Hn' Hc (own_target γ γ' n fn fn' W Hn Hl LF Hn' Hc Hdi)); lia.
    - discriminate.
    - (* es_rewind *)
      right.
      assert (Hl : leafb f = true) by (apply leafb_true; exact Hpv).
      assert (LF : LFrame γ γ' n).
      { destruct HS as [H|H]; [exact (lstep_lframe γ γ' n (LDivert n) f C0 ltac:(cbn; tauto) H Hn Hl)
                              | exact (lstep_lframe γ γ' n (LLeave n) f C0 ltac:(cbn; tauto) H Hn Hl)]. }
      assert (Sh : exists acc w, γ' = set_life Σ γ n f (Unloading Σ acc w None) /\
                     length acc + Dn f * Big + Bwait + 1 < tmu γ n f + extra γ n f).
      { destruct HS as [H|H].
        - destruct (divert_shape K_eq_dec Σ prog γ γ' n f H Hn) as (P & acc & w & Hlf & ->).
          exists acc, w; split; [reflexivity|].
          pose proof (divert_tis _ _ n f P acc w H Hn Hlf) as E.
          pose proof (lb_len γ n f P acc w C0 Hn Hlf).
          unfold extra, Termination.mu; rewrite Hlf, E; lia.
        - destruct (leave_shape K_eq_dec Σ prog γ γ' n f H Hn) as (acc & w & Hlf & ->).
          exists acc, w; split; [reflexivity|].
          pose proof (leave_tis _ _ n f acc w H Hn Hlf) as E.
          unfold extra, Termination.mu; rewrite Hlf, E; lia. }
      destruct Sh as (acc & w & -> & Hlt).
      apply (leaf_measure γ ph _ _ n f W W' NS Hn Hl LF (fun m Hm => phset_ne ph n _ m Hm)).
      + intros fn' Hn'; rewrite fibers_set_life, Nat.eqb_refl in Hn'; injection Hn' as <-; exact Hl.
      + rewrite fibers_set_life, Nat.eqb_refl, phset_eq, Hp; cbn [nu acc_of life]; unfold Dn in *; cbn [Calculus.comp]; lia.
    - (* es_undo *)
      right.
      destruct (fibers γ n) as [f|] eqn:Hn.
      2: { cbn [Calculus.step] in H; rewrite Hn in H; discriminate. }
      assert (Hl : leafb f = true).
      { specialize (F n); rewrite Hn in F; destruct Hp as [[ks Hp]|[c Hp]]; rewrite Hp in F; cbn in F.
        - destruct F as (f' & acc & w & [= <-] & _ & Hpv & _); apply leafb_true; exact Hpv.
        - destruct F as (f' & ks & acc & w & z & [= <-] & _ & Hc & _ & _ & Hpc); exact (leafb_drop f c ks Hpc Hc). }
      pose proof (lstep_lframe γ γ' n (LUndo n) f C0 ltac:(cbn; tauto) H Hn Hl) as LF.
      destruct (undo_shape K_eq_dec Σ prog γ γ' n f H Hn) as (u & acc & w & z & Hlf & Hn' & _).
      apply (leaf_measure γ ph γ' ph n f W W' NS Hn Hl LF (fun _ _ => eq_refl)).
      + intros fn' E; rewrite Hn' in E; injection E as <-; exact Hl.
      + rewrite Hn'; destruct Hp as [[ks Hp]|[c Hp]]; rewrite Hp; cbn [nu acc_of life]; unfold Dn; cbn [Calculus.comp];
          rewrite Hlf; cbn [acc_of length]; lia.
    - (* es_rew_unloaded *)
      right.
      destruct (fibers γ n) as [f|] eqn:Hn.
      2: { cbn [Calculus.step] in H; rewrite Hn in H; discriminate. }
      assert (Hl : leafb f = true).
      { specialize (F n); rewrite Hn, Hp in F; cbn in F.
        destruct F as (f' & acc & w & [= <-] & _ & Hpv & _); apply leafb_true; exact Hpv. }
      pose proof (lstep_lframe γ γ' n (LUnloaded n) f C0 ltac:(cbn; tauto) H Hn Hl) as LF.
      destruct (unloaded_shape K_eq_dec Σ prog γ γ' n f H Hn) as (w & z & Hlf & ->).
      apply (leaf_measure γ ph _ _ n f W W' NS Hn Hl LF (fun m Hm => phset_ne ph n _ m Hm)).
      + intros fn' Hn'; rewrite fibers_set_life, Nat.eqb_refl in Hn'; injection Hn' as <-; exact Hl.
      + rewrite fibers_set_life, Nat.eqb_refl, phset_eq, Hp; cbn [nu].
        pose proof (tmu_inactive (set_life Σ γ n f (Inactive Σ z)) n (mkFiber Σ (fcomp f) (parent f) (disposed f) (Inactive Σ z)) z eq_refl).
        unfold extra at 1; cbn [life]; lia.
    - (* es_done *)
      right.
      assert (Hl : leafb f = true).
      { specialize (F n); rewrite Hn, Hp in F; cbn in F.
        destruct F as (f' & acc' & w' & [= <-] & _ & Hpv & _); apply leafb_true; exact Hpv. }
      apply (leaf_measure γ ph _ _ n f W W' NS Hn Hl (lframe_set_fiber γ n _) (fun m Hm => phset_ne ph n _ m Hm)).
      + intros fn' Hn'; cbn in Hn'; unfold fupd in Hn'; rewrite Nat.eqb_refl in Hn'; injection Hn' as <-.
        apply leafb_true; cbn [Calculus.comp]; rewrite Hprovs; apply leafb_true; exact Hl.
      + cbn; unfold fupd; rewrite Nat.eqb_refl, phset_eq, Hp; cbn [nu acc_of life]; unfold Dn; cbn [Calculus.comp].
        rewrite Hlife; cbn [acc_of]; rewrite Hdeps.
        pose proof (mul_le _ _ (kdrop_length K_eq_dec ks (cdeps (fcomp f)))); lia.
    - (* es_resume *)
      right.
      assert (Hpc : cprovs c = [] /\ fcomp f = drop c ks).
      { specialize (F n); rewrite Hn, Hp in F; cbn in F.
        destruct F as (f' & P' & acc' & w' & [= <-] & _ & Hpc & Hc & _); auto. }
      destruct Hpc as [Hpc Hc].
      pose proof (leafb_drop f c ks Hpc Hc) as Hl.
      pose proof (lframe_set_fiber γ n (mkFiber Σ c (parent f) false (Loading Σ P acc t))) as LF.
      apply (leaf_measure γ ph _ _ n f W W' NS Hn Hl LF (fun m Hm => phset_ne ph n _ m Hm)).
      + intros fn' Hn'; cbn in Hn'; unfold fupd in Hn'; rewrite Nat.eqb_refl in Hn'; injection Hn' as <-.
        apply leafb_true; exact Hpc.
      + assert (Ht : target (set_fiber Σ γ n (mkFiber Σ c (parent f) false (Loading Σ P acc t))) n = Some t).
        { unfold Calculus.target; cbn; unfold fupd; rewrite Nat.eqb_refl; cbn [Calculus.disposed Calculus.comp].
          rewrite (lframe_resolve γ _ n f _ W Hn Hl LF); exact Hr. }
        assert (Ti : target_is (set_fiber Σ γ n (mkFiber Σ c (parent f) false (Loading Σ P acc t))) n t = true).
        { unfold Calculus.target_is; rewrite Ht; destruct (view_eq_dec _ t t); [reflexivity | contradiction]. }
        cbn [fibers set_fiber with_fibers Calculus.fibers]; unfold fupd; rewrite Nat.eqb_refl, phset_eq, Hp; cbn [nu].
        unfold extra, Termination.mu; cbn [life]; rewrite Ti; lia.
    - (* es_give *)
      right.
      specialize (F n); rewrite Hp in F; cbn in F.
      destruct F as (f & P & acc & w & Hn & _ & Hpc & Hc & Hlf & _).
      pose proof (leafb_drop f c ks Hpc Hc) as Hl.
      pose proof (lb_len γ n f P acc w C0 Hn Hlf) as Hlen.
      assert (E : γ' = set_life Σ γ n f (Unloading Σ acc w None)).
      { destruct HS as [H|H].
        - destruct (restart_shape K_eq_dec Σ prog γ γ' n H) as (f0 & acc0 & w0 & Hn0 & _ & (P0 & Hl0) & ->).
          rewrite Hn in Hn0; injection Hn0 as <-.
          destruct Hl0 as [Hl0|Hl0]; rewrite Hlf in Hl0; [injection Hl0 as _ <- <-; reflexivity | discriminate].
        - destruct (divert_shape K_eq_dec Σ prog γ γ' n f H Hn) as (P0 & acc0 & w0 & Hl0 & ->).
          rewrite Hlf in Hl0; injection Hl0 as _ <- <-; reflexivity. }
      subst γ'.
      apply (leaf_measure γ ph _ _ n f W W' NS Hn Hl (lframe_set_fiber γ n _) (fun m Hm => phset_ne ph n _ m Hm)).
      + intros fn' Hn'; rewrite fibers_set_life, Nat.eqb_refl in Hn'; injection Hn' as <-; exact Hl.
      + rewrite fibers_set_life, Nat.eqb_refl, phset_eq, Hp; cbn [nu acc_of life]; unfold Dn; cbn [Calculus.comp]; lia.
    - (* es_deeper *)
      right.
      assert (Hpc : cprovs c = []).
      { specialize (F n); rewrite Hn, Hp in F; cbn in F.
        destruct F as (f' & ks0 & acc' & w' & z & [= <-] & _ & _ & _ & _ & Hpc); exact Hpc. }
      pose proof (leafb_drop f c ks Hpc Hc) as Hl.
      apply (leaf_measure γ ph _ _ n f W W' NS Hn Hl (lframe_set_fiber γ n _) (fun m Hm => phset_ne ph n _ m Hm)).
      + intros fn' Hn'; cbn in Hn'; unfold fupd in Hn'; rewrite Nat.eqb_refl in Hn'; injection Hn' as <-.
        apply leafb_true; cbn [Calculus.comp]; rewrite Hprovs; exact Hpc.
      + cbn; unfold fupd; rewrite Nat.eqb_refl, phset_eq, Hp; cbn [nu acc_of life]; unfold Dn; cbn [Calculus.comp].
        rewrite Hc.
        destruct (deeper_progress K_eq_dec Σ prog drop Hdeps c ks ks' Hne Hnew) as [Hlt _].
        pose proof (mul_le _ _ Hlt) as M; rewrite Nat.mul_succ_l in M; lia.
    - (* es_unloaded *)
      right.
      specialize (F n); rewrite Hp in F; cbn in F.
      destruct F as (f & ks & acc & w & z & Hn & _ & Hc & Hlf & _ & Hpc).
      pose proof (leafb_drop f c ks Hpc Hc) as Hl.
      destruct (unloaded_shape K_eq_dec Σ prog γ γ1 n f H Hn) as (w0 & z0 & Hl0 & ->).
      rewrite Hlf in Hl0; injection Hl0 as -> <- <-.
      rewrite fibers_set_life, Nat.eqb_refl in H1; injection H1 as <-.
      assert (LF : LFrame γ (set_fiber Σ (set_life Σ γ n f (Inactive Σ z)) n
                    (mkFiber Σ c (parent f) (disposed f) (Inactive Σ z))) n).
      { apply (lframe_trans _ _ _ n (lframe_set_fiber γ n _) (lframe_set_fiber _ n _)). }
      apply (leaf_measure γ ph _ _ n f W W' NS Hn Hl LF (fun m Hm => phset_ne ph n _ m Hm)).
      + intros fn' Hn'; cbn in Hn'; unfold fupd in Hn'; rewrite Nat.eqb_refl in Hn'; injection Hn' as <-.
        apply leafb_true; exact Hpc.
      + cbn [fibers set_fiber with_fibers Calculus.fibers]; unfold fupd; rewrite Nat.eqb_refl, phset_eq, Hp; cbn [nu acc_of life].
        match goal with |- tmu ?g ?m ?x + _ < _ => pose proof (tmu_inactive g m x z eq_refl) end.
        unfold extra at 1; cbn [life]; lia.
  Qed.

  (** ** Termination: there is no infinite extended run *)
  Definition ERel (s' s : State * @Ph K C) : Prop :=
    CInv (fst s) /\ PhI (fst s) (snd s) /\ EStep (fst s) (snd s) (fst s') (snd s').

  (** Every extended run without orchestration is finite: from a [CInv]
      state with [PhI], every sequence of [EStep false] steps stops. No
      fairness is needed. *)
  Theorem rewind_terminates γ ph : Acc ERel (γ, ph).
  Proof.
    assert (G : forall v, Acc (lexR Rb) v -> forall b γ ph,
                (forall r, PhiA γ r = v r) -> Bs γ ph = b -> Acc ERel (γ, ph)).
    { intros v Hv; induction Hv as [v _ IHv]; intros b.
      induction b as [b IHb] using (well_founded_induction lt_wf).
      intros γ0 ph0 Ev Eb; constructor; intros [γ1 ph1] (C0 & PI & S); cbn [fst snd] in *.
      destruct (ext_drop γ0 ph0 γ1 ph1 C0 PI S) as [(r & Hr & Heq & Hlt)|[E Lt]].
      - apply (IHv (PhiA γ1)) with (b := Bs γ1 ph1); [|intros; reflexivity|reflexivity].
        exists r; split; [exact Hr|]; split; [intros i Hi; rewrite <- Ev; apply Heq; exact Hi | rewrite <- Ev; exact Hlt].
      - apply (IHb (Bs γ1 ph1)); [lia | intros r; rewrite E; apply Ev | reflexivity]. }
    exact (G (PhiA γ) (lexR_wf Rb _) _ γ ph (fun _ => eq_refl) eq_refl).
  Qed.

  Corollary rewind_no_infinite γ ph :
    CInv γ -> PhI γ ph ->
    ~ exists g : nat -> State * @Ph K C, g 0 = (γ, ph) /\
        forall i, EStep (fst (g i)) (snd (g i)) (fst (g (S i))) (snd (g (S i))).
  Proof.
    intros C0 PI (g & G0 & Gs).
    assert (Inv : forall i, CInv (fst (g i)) /\ PhI (fst (g i)) (snd (g i))).
    { induction i as [|i [Ci Pi]]; [rewrite G0; auto|].
      exact (ext_cinv K_eq_dec Σ prog drop Hdeps Hprovs Hbody Kb HK NoSpawn Total _ _ _ _ Ci Pi (Gs i)). }
    assert (A : forall x, Acc ERel x -> forall i, g i = x -> False).
    { intros x Hx; induction Hx as [x _ IHx]; intros i Ei.
      refine (IHx (g (S i)) _ (S i) eq_refl).
      rewrite <- Ei; split; [exact (proj1 (Inv i))|]; split; [exact (proj2 (Inv i)) | exact (Gs i)]. }
    exact (A (γ, ph) (rewind_terminates γ ph) 0 G0).
  Qed.

  (** ** Where a run stops, every fiber is back in [PRun] and the state is quiet *)
  Lemma undo_exists γ m f u acc w z :
    WF γ -> fibers γ m = Some f -> life f = Unloading Σ (u :: acc) w z ->
    (forall x, ~ In (USpawn Σ x) (u :: acc)) -> cprovs (fcomp f) = [] ->
    exists γ', step γ (LUndo m) = Some γ'.
  Proof.
    intros W Hn Hl Hns Hpv.
    assert (NP : forall k p, ~ In (UProv Σ k p) (u :: acc)).
    { intros k p Hin; apply (noprov_acc K_eq_dec Σ prog γ m f k p W Hn Hpv); rewrite Hl; exact Hin. }
    cbn [Calculus.step]; rewrite Hn, Hl, (held_noprov Σ γ m (u :: acc) NP).
    destruct u as [k p t g|k p|x].
    - unfold undo_step; destruct (binds γ k) as [b|]; [destruct (Nat.eqb (pid b) p)|]; eauto.
    - exfalso; exact (NP k p (or_introl eq_refl)).
    - exfalso; exact (Hns x (or_introl eq_refl)).
  Qed.

  Theorem rewind_stuck γ ph :
    CInv γ -> PhI γ ph -> (forall γ' ph', ~ EStep γ ph γ' ph') ->
    AllRun ph /\ quiet K_eq_dec Σ prog γ.
  Proof.
    intros C0 PI Hs.
    pose proof (t_wf _ _ _ _ _ (c_t _ _ _ _ _ C0)) as W.
    assert (A : AllRun ph).
    { intros m; pose proof (ph_f _ _ _ _ _ PI m) as F.
      destruct (ph m) as [|ks|c ks|c] eqn:Hp; [reflexivity| | |]; exfalso; cbn in F.
      - destruct F as (f & acc & w & Hn & _ & Hpv & Hl & Hns).
        destruct acc as [|u acc].
        + apply (Hs (set_life Σ γ m f (Inactive Σ None)) (phset ph m PRun)); eapply es_rew_unloaded; [exact Hp|].
          cbn [Calculus.step]; rewrite Hn, Hl; reflexivity.
        + destruct (undo_exists γ m f u acc w None W Hn Hl Hns Hpv) as (γ' & H).
          apply (Hs γ' ph); apply es_undo with (n := m); [left; exists ks; exact Hp | exact H].
      - destruct F as (f & P & acc & w & Hn & _ & _ & _ & Hl & _).
        assert (H : step γ (ORestart m) = Some (set_life Σ γ m f (Unloading Σ acc w None)) \/
                    step γ (LDivert m) = Some (set_life Σ γ m f (Unloading Σ acc w None))).
        { destruct (disposed f) eqn:Hd; [right|left]; cbn [Calculus.step]; rewrite Hn; [|rewrite Hd]; rewrite Hl;
            [|reflexivity].
          unfold Calculus.target_is, Calculus.target; rewrite Hn, Hd; reflexivity. }
        eapply Hs; eapply es_give; [exact Hp | exact H].
      - destruct F as (f & ks & acc & w & z & Hn & _ & Hc & Hl & Hns & Hpc).
        assert (Hpv : cprovs (fcomp f) = []) by (rewrite Hc, Hprovs; exact Hpc).
        destruct acc as [|u acc].
        + assert (H : step γ (LUnloaded m) = Some (set_life Σ γ m f (Inactive Σ z))) by
            (cbn [Calculus.step]; rewrite Hn, Hl; reflexivity).
          eapply Hs; eapply es_unloaded; [exact Hp | exact H |].
          rewrite fibers_set_life, Nat.eqb_refl; reflexivity.
        + destruct (undo_exists γ m f u acc w z W Hn Hl Hns Hpv) as (γ' & H).
          apply (Hs γ' ph); apply es_undo with (n := m); [right; exists c; exact Hp | exact H]. }
    split; [exact A|].
    intros n ℓ Hin; destruct (step γ ℓ) as [γ'|] eqn:E; [|reflexivity].
    exfalso; apply (Hs γ' ph); eapply es_run; [exact (A n) | exact Hin | exact E].
  Qed.

  (** From every state an extended run reaches from a [CInv] start in
      [PRun]: no infinite run, and every run that cannot go on has every
      fiber back in [PRun] in a quiet state. *)
  Corollary rewind_converges γ0 γ ph :
    CInv γ0 -> ERun K_eq_dec Σ prog drop false γ0 (fun _ => PRun) γ ph ->
    (~ exists g : nat -> State * @Ph K C, g 0 = (γ, ph) /\
         forall i, EStep (fst (g i)) (snd (g i)) (fst (g (S i))) (snd (g (S i)))) /\
    ((forall γ' ph', ~ EStep γ ph γ' ph') -> AllRun ph /\ quiet K_eq_dec Σ prog γ).
  Proof.
    intros C0 R.
    destruct (ext_cinv_run K_eq_dec Σ prog drop Hdeps Hprovs Hbody Kb HK NoSpawn Total γ0 _ γ ph C0 (phi_init Σ prog drop γ0) R) as [Cg PI].
    split; [exact (rewind_no_infinite γ ph Cg PI) | exact (rewind_stuck γ ph Cg PI)].
  Qed.

End RewindTerm.

Print Assumptions rewind_terminates.
Print Assumptions rewind_converges.
