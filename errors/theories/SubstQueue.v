(** * Substitutability under the admission queue (docs/properties/PROPERTIES.md, P1)

    [SubstSkip.v] relates the executions of two catalogs whose bodies may
    take skipped private steps. Here the same holds for the calculus of
    [Queue.v], where a component that meets a retired fiber waits in a
    FIFO queue instead of being refused.

    The relation adds to [SubstSkip.Rel] that the two queues and ticket
    counters are equal. The queue's decisions read only provided keys,
    which the two catalogs share row by row, and which fibers are retired,
    which [Rel] relates ([live_conflict_S], [qconflict_S]); so:

    - [QIns], [QCancel]: matched at once, by the same label.
    - [QAdmit]: the core [O-Insert], matched at once by [insert_sim].
    - [QCore]: every other core step, by [step_sim].

    [qsubst_skip], [qsubst_skip_back]: every execution of one catalog is
    matched by one of the other, with equal queues and corresponding
    external steps. [qsubst_skip_quiet]: an execution ending quiet (no
    lifecycle step and no admission possible) is matched by one ending
    quiet. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus SubstSkip.
From Cordis Require Preservation.
From CordisErr Require Import Queue.
Import ListNotations.

Section QSim.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type}.
  Context (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop) (G : K -> bool).
  Context (prog1 prog2 : C -> @Component K Σ C) (Hcat : forall c, CompS Σ R O G (prog1 c) (prog2 c)).
  Context (rootb : C -> bool).

  Local Notation State := (@State K Σ C).
  Local Notation QState := (@QState K Σ C).
  Local Notation QLabel := (@QLabel C).
  Local Notation Rel := (Rel Σ R O G prog1).
  Local Notation WF prog := (Preservation.WF K_eq_dec Σ prog).
  Local Notation run prog := (run_labels K_eq_dec Σ prog).
  Local Notation qstep prog := (qstep K_eq_dec Σ prog rootb).
  Local Notation qrun prog := (qrun_labels K_eq_dec Σ prog rootb).

  (** ** The relation *)
  Definition QRel (β : nat -> nat -> Prop) (qs1 qs2 : QState) : Prop :=
    Rel β (core Σ qs1) (core Σ qs2) /\ queue Σ qs1 = queue Σ qs2 /\ ticket Σ qs1 = ticket Σ qs2.

  Definition QInternal (ℓ : QLabel) : Prop := exists ℓc, ℓ = QCore ℓc /\ Internal ℓc.

  Definition QLabelR (β : nat -> nat -> Prop) (ℓ1 ℓ2 : QLabel) : Prop :=
    match ℓ1, ℓ2 with
    | QIns c1, QIns c2 => c1 = c2
    | QCancel t1, QCancel t2 => t1 = t2
    | QAdmit, QAdmit => True
    | QCore a, QCore b => LabelR β a b
    | _, _ => False
    end.

  Lemma qlabelr_mono β β' ℓ1 ℓ2 : Incl β β' -> QLabelR β ℓ1 ℓ2 -> QLabelR β' ℓ1 ℓ2.
  Proof.
    intros I; destruct ℓ1, ℓ2; cbn; try tauto.
    apply (labelr_mono (K := K) Σ prog1 prog2), I.
  Qed.

  (** ** Core steps other than [O-Insert] *)
  Definition NotIns (ℓ : @Label C) : Prop := forall c, ℓ <> OInsert c.

  Lemma qstep_plain prog (qs : QState) ℓ : NotIns ℓ ->
    qstep prog qs (QCore ℓ) =
    match step K_eq_dec Σ prog (core Σ qs) ℓ with
    | Some γ' => Some (mkQ Σ γ' (queue Σ qs) (ticket Σ qs))
    | None => None
    end.
  Proof. intros N; destruct ℓ; try reflexivity; exfalso; exact (N _ eq_refl). Qed.

  Lemma qrun_plain prog (γ γ' : State) q t ls : Forall NotIns ls -> run prog γ ls = Some γ' ->
    qrun prog (mkQ Σ γ q t) (map QCore ls) = Some (mkQ Σ γ' q t).
  Proof.
    intros Fa; revert γ; induction Fa as [|ℓ ls Hn _ IH]; intros γ Hr;
      cbn [run_labels map qrun_labels] in Hr |- *; [injection Hr as <-; reflexivity|].
    rewrite (qstep_plain prog (mkQ Σ γ q t) ℓ Hn); cbn [core queue ticket].
    destruct (step K_eq_dec Σ prog γ ℓ); [exact (IH _ Hr) | discriminate].
  Qed.

  Lemma internal_notins ℓ : Internal ℓ -> NotIns ℓ.
  Proof. intros (n & [-> | ->]) c; discriminate. Qed.

  Lemma qinternal_map ls : Forall Internal ls -> Forall QInternal (map QCore ls).
  Proof. induction 1; constructor; [exists x; split; [reflexivity | exact H] | exact IHForall]. Qed.

  Lemma qrun_app prog (qs : QState) l1 l2 :
    qrun prog qs (l1 ++ l2) = match qrun prog qs l1 with Some qs' => qrun prog qs' l2 | None => None end.
  Proof.
    revert qs; induction l1 as [|ℓ l1 IH]; intros qs; cbn [qrun_labels app]; [reflexivity|].
    destruct (qstep prog qs ℓ); [apply IH | reflexivity].
  Qed.

  Lemma qwf_step prog (qs qs' : QState) ℓ : WF prog (core Σ qs) -> qstep prog qs ℓ = Some qs' ->
    WF prog (core Σ qs').
  Proof.
    intros W Hs; pose proof (qstep_core K_eq_dec Σ prog rootb qs qs' ℓ Hs) as Hc.
    destruct (qcore_label Σ qs ℓ) as [ℓ'|].
    - exact (Preservation.preservation K_eq_dec Σ prog _ _ ℓ' W Hc).
    - rewrite Hc; exact W.
  Qed.

  Lemma qwf_run prog (qs qs' : QState) ls : WF prog (core Σ qs) -> qrun prog qs ls = Some qs' ->
    WF prog (core Σ qs').
  Proof.
    revert qs; induction ls as [|ℓ ls IH]; intros qs W Hr; cbn [qrun_labels] in Hr;
      [injection Hr as <-; exact W|].
    destruct (qstep prog qs ℓ) as [qm|] eqn:Hs; [|discriminate].
    exact (IH qm (qwf_step prog qs qm ℓ W Hs) Hr).
  Qed.

  (** ** The queue's decisions agree *)
  Lemma live_conflict_S β γ1 γ2 c : Rel β γ1 γ2 ->
    live_conflict K_eq_dec Σ prog1 γ1 c = live_conflict K_eq_dec Σ prog2 γ2 c.
  Proof.
    intros H; unfold live_conflict; apply (names_S Σ R O G prog1 β γ1 γ2 H).
    - intros x Ex; rewrite Ex; reflexivity.
    - intros x Ex; rewrite Ex; reflexivity.
    - intros x y Hxy; pose proof (r_fib _ _ _ _ _ _ _ _ H _ _ Hxy) as Hf.
      destruct (fibers Σ γ1 x) as [f1|], (fibers Σ γ2 y) as [f2|]; cbn in Hf; try contradiction; [|reflexivity].
      destruct Hf as (Hc & _ & Hd & _); rewrite Hc, Hd.
      destruct (Hcat c) as (_ & Hp1 & _), (Hcat (comp Σ f2)) as (_ & Hp2 & _).
      rewrite Hp1, Hp2; reflexivity.
  Qed.

  Lemma qconflict_S q c : qconflict K_eq_dec Σ prog1 q c = qconflict K_eq_dec Σ prog2 q c.
  Proof.
    unfold qconflict; induction q as [|e q IH]; cbn; [reflexivity|]; rewrite IH.
    destruct (Hcat c) as (_ & Hp1 & _), (Hcat (snd e)) as (_ & Hp2 & _).
    rewrite Hp1, Hp2; reflexivity.
  Qed.

  (** ** One step *)
  Definition QSim β (qs1' qs2 : QState) (ℓ1 : QLabel) : Prop :=
    exists β' ls qs2', Incl β β' /\ Forall QInternal ls /\ QRel β' qs1' qs2' /\
      ((QInternal ℓ1 /\ qrun prog2 qs2 ls = Some qs2') \/
       exists ℓ2, QLabelR β' ℓ1 ℓ2 /\ qrun prog2 qs2 (ls ++ [ℓ2]) = Some qs2').

  Theorem qstep_sim β (qs1 qs2 qs1' : QState) ℓ :
    WF prog1 (core Σ qs1) -> WF prog2 (core Σ qs2) -> QRel β qs1 qs2 ->
    qstep prog1 qs1 ℓ = Some qs1' -> QSim β qs1' qs2 ℓ.
  Proof.
    intros W1 W2 [H [Eq Et]] Hs.
    destruct qs1 as [γ1 q t], qs2 as [γ2 q2 t2]; cbn [core queue ticket] in *; subst q2 t2.
    destruct ℓ as [c|t'| |ℓ].
    - (* QIns *)
      cbn [qstep core queue ticket] in Hs.
      rewrite (live_conflict_S β γ1 γ2 c H), qconflict_S in Hs.
      destruct (negb (rootb c) || live_conflict K_eq_dec Σ prog2 γ2 c || qconflict K_eq_dec Σ prog2 q c) eqn:E;
        [discriminate|]; injection Hs as <-.
      exists β, [], (mkQ Σ γ2 (q ++ [(t, c)]) (S t)).
      split; [apply incl_refl|]; split; [constructor|]; split; [split; [exact H | split; reflexivity]|].
      right; exists (QIns c); split; [reflexivity|].
      cbn [app qrun_labels qstep core queue ticket]; rewrite E; reflexivity.
    - (* QCancel *)
      cbn [qstep core queue ticket] in Hs.
      destruct (existsb (fun e => Nat.eqb (fst e) t') q) eqn:E; [|discriminate]; injection Hs as <-.
      exists β, [], (mkQ Σ γ2 (filter (fun e => negb (Nat.eqb (fst e) t')) q) t).
      split; [apply incl_refl|]; split; [constructor|]; split; [split; [exact H | split; reflexivity]|].
      right; exists (QCancel t'); split; [reflexivity|].
      cbn [app qrun_labels qstep core queue ticket]; rewrite E; reflexivity.
    - (* QAdmit *)
      cbn [qstep core queue ticket] in Hs.
      destruct q as [|[tc c] q]; [discriminate|].
      destruct (step K_eq_dec Σ prog1 γ1 (OInsert c)) as [γ1'|] eqn:S1; [|discriminate]; injection Hs as <-.
      destruct (insert_sim K_eq_dec Σ R O G prog1 prog2 Hcat β γ1 γ2 c γ1' H S1) as (γ2' & S2 & H').
      exists (ext β (next Σ γ1) (next Σ γ2)), [], (mkQ Σ γ2' q t).
      split; [apply incl_ext|]; split; [constructor|]; split; [split; [exact H' | split; reflexivity]|].
      right; exists QAdmit; split; [exact I|].
      cbn [app qrun_labels qstep core queue ticket]; rewrite S2; reflexivity.
    - (* QCore *)
      assert (N : NotIns ℓ) by (intros c ->; discriminate).
      rewrite (qstep_plain prog1 _ ℓ N) in Hs; cbn [core queue ticket] in Hs.
      destruct (step K_eq_dec Σ prog1 γ1 ℓ) as [γ1'|] eqn:S1; [|discriminate]; injection Hs as <-.
      destruct (step_sim K_eq_dec Σ R O G prog1 prog2 Hcat β γ1 γ2 ℓ γ1' W1 W2 H S1)
        as (β' & ls & γ2' & I & Hls & H' & Hc & _).
      exists β', (map QCore ls), (mkQ Σ γ2' q t); split; [exact I|]; split; [exact (qinternal_map _ Hls)|].
      split; [split; [exact H' | split; reflexivity]|].
      assert (Fl : Forall NotIns ls) by (eapply Forall_impl; [apply internal_notins | exact Hls]).
      destruct Hc as [[Hi Hc]|(ℓ2 & HL & Hc)].
      + left; split; [exists ℓ; split; [reflexivity | exact Hi]|].
        exact (qrun_plain prog2 γ2 γ2' q t ls Fl Hc).
      + right; exists (QCore ℓ2); split; [exact HL|].
        replace (map QCore ls ++ [QCore ℓ2]) with (map (QCore (C := C)) (ls ++ [ℓ2])) by (rewrite map_app; reflexivity).
        apply (qrun_plain prog2 γ2 γ2' q t); [|exact Hc].
        apply Forall_app; split; [exact Fl|]; constructor; [|constructor].
        intros c ->; destruct ℓ; cbn in HL; try contradiction; exact (N _ eq_refl).
  Qed.

  (** ** Executions *)
  Inductive QTraceR (β : nat -> nat -> Prop) : list QLabel -> list QLabel -> Prop :=
  | QTR_nil : QTraceR β [] []
  | QTR_ext ℓ1 ℓ2 tr1 tr2 : QLabelR β ℓ1 ℓ2 -> QTraceR β tr1 tr2 -> QTraceR β (ℓ1 :: tr1) (ℓ2 :: tr2)
  | QTR_L ℓ tr1 tr2 : QInternal ℓ -> QTraceR β tr1 tr2 -> QTraceR β (ℓ :: tr1) tr2
  | QTR_R ℓ tr1 tr2 : QInternal ℓ -> QTraceR β tr1 tr2 -> QTraceR β tr1 (ℓ :: tr2).

  Lemma qtrace_internals β ls tr1 tr2 : Forall QInternal ls -> QTraceR β tr1 tr2 -> QTraceR β tr1 (ls ++ tr2).
  Proof. induction 1; intros Ht; cbn; [exact Ht | apply QTR_R; auto]. Qed.

  Theorem qrun_sim ls1 : forall β (qs1 qs2 qs1' : QState),
    WF prog1 (core Σ qs1) -> WF prog2 (core Σ qs2) -> QRel β qs1 qs2 ->
    qrun prog1 qs1 ls1 = Some qs1' ->
    exists β' ls2 qs2', Incl β β' /\ qrun prog2 qs2 ls2 = Some qs2' /\ QRel β' qs1' qs2' /\ QTraceR β' ls1 ls2.
  Proof.
    induction ls1 as [|ℓ ls1 IH]; intros β qs1 qs2 qs1' W1 W2 H Hrun; cbn [qrun_labels] in Hrun.
    - injection Hrun as <-; exists β, [], qs2.
      split; [apply incl_refl | split; [reflexivity | split; [exact H | constructor]]].
    - destruct (qstep prog1 qs1 ℓ) as [qm|] eqn:Hs; [|discriminate].
      destruct (qstep_sim _ _ _ _ _ W1 W2 H Hs) as (β1 & ls & qm2 & I1 & Hls & Hr1 & Hc).
      assert (Hx : exists lsx, qrun prog2 qs2 lsx = Some qm2 /\
                     forall β' tr1 tr2, Incl β1 β' -> QTraceR β' tr1 tr2 -> QTraceR β' (ℓ :: tr1) (lsx ++ tr2)).
      { destruct Hc as [[Hi Hc]|(ℓ2 & Hl & Hc)]; [exists ls | exists (ls ++ [ℓ2])]; split; auto;
          intros β' tr1 tr2 I Ht.
        - apply qtrace_internals; auto; apply QTR_L; auto.
        - rewrite <- app_assoc; apply qtrace_internals; auto; cbn; apply QTR_ext; auto.
          eapply qlabelr_mono; eauto. }
      destruct Hx as (lsx & Hrx & Htr).
      destruct (IH _ _ _ _ (qwf_step _ _ _ _ W1 Hs) (qwf_run _ _ _ _ W2 Hrx) Hr1 Hrun)
        as (β' & ls2 & qs2' & I & Hr2 & Hr & Ht).
      exists β', (lsx ++ ls2), qs2'; split; [eapply incl_trans; eauto|].
      split; [rewrite qrun_app, Hrx; exact Hr2|].
      split; [exact Hr|]; apply Htr; auto.
  Qed.

  Lemma qrel_init : QRel empty (qinit Σ) (qinit Σ).
  Proof. split; [apply rel_init | split; reflexivity]. Qed.

  (** Every execution of the left catalog is matched by one of the right,
      with equal queues and corresponding external steps. *)
  Theorem qsubst_skip ls1 (qs1 : QState) :
    qrun prog1 (qinit Σ) ls1 = Some qs1 ->
    exists β ls2 qs2, qrun prog2 (qinit Σ) ls2 = Some qs2 /\ QRel β qs1 qs2 /\ QTraceR β ls1 ls2.
  Proof.
    intros Hrun.
    destruct (qrun_sim ls1 empty (qinit Σ) (qinit Σ) _ (Preservation.wf_init K_eq_dec Σ prog1)
                (Preservation.wf_init K_eq_dec Σ prog2) qrel_init Hrun)
      as (β & ls2 & qs2 & _ & H2 & Hr & Ht).
    exists β, ls2, qs2; auto.
  Qed.

  (** ** Quiet states *)
  Lemma quiet_of_q prog (qs : QState) : qquiet K_eq_dec Σ prog rootb qs -> quiet K_eq_dec Σ prog (core Σ qs).
  Proof.
    intros [_ QL] n ℓ Hin; destruct (step K_eq_dec Σ prog (core Σ qs) ℓ) as [γ'|] eqn:Hs; [|reflexivity].
    pose proof (QL n ℓ Hin) as Hq.
    rewrite (qcore_lifecycle_back K_eq_dec Σ prog rootb qs n ℓ γ' Hin Hs) in Hq; discriminate.
  Qed.

  (** When the left side is quiet, the right side becomes quiet by
      internal steps alone, still related. *)
  Theorem qcatch_up β (qs1 qs2 : QState) :
    WF prog1 (core Σ qs1) -> WF prog2 (core Σ qs2) -> qquiet K_eq_dec Σ prog1 rootb qs1 ->
    QRel β qs1 qs2 ->
    exists ls qs2', Forall QInternal ls /\ qrun prog2 qs2 ls = Some qs2' /\ QRel β qs1 qs2' /\
      qquiet K_eq_dec Σ prog2 rootb qs2'.
  Proof.
    intros W1 W2 Q [H [Eq Et]].
    destruct (catch_up K_eq_dec Σ R O G prog1 prog2 Hcat β (core Σ qs1) (core Σ qs2) W1 W2 (quiet_of_q _ _ Q) H)
      as (ls & γ2' & Fl & Hr & H' & Q').
    destruct qs2 as [γ2 q2 t2]; cbn [core queue ticket] in *.
    pose proof (qrun_plain prog2 γ2 γ2' q2 t2 ls (Forall_impl _ internal_notins Fl) Hr) as Hv.
    exists (map QCore ls), (mkQ Σ γ2' q2 t2); split; [exact (qinternal_map _ Fl)|]; split; [exact Hv|].
    split; [split; [exact H' | split; assumption]|]; split.
    - (* no admission: the head meets the same fibers on both sides *)
      destruct Q as [QA _]; cbn [qstep] in QA |- *; cbn [core queue].
      rewrite <- Eq; destruct (queue Σ qs1) as [|[tc c] q]; [reflexivity|].
      destruct (step K_eq_dec Σ prog1 (core Σ qs1) (OInsert c)) eqn:S1; [discriminate|].
      cbn [step] in S1 |- *; rewrite <- (conflict_S K_eq_dec Σ R O G prog1 prog2 β _ _ H' Hcat c).
      destruct (conflict K_eq_dec Σ prog1 (core Σ qs1) c); [reflexivity | discriminate].
    - intros n ℓ Hin; destruct (qstep prog2 (mkQ Σ γ2' q2 t2) (QCore ℓ)) as [qs'|] eqn:Hs; [|reflexivity].
      destruct (qcore_lifecycle K_eq_dec Σ prog2 rootb _ _ n ℓ Hin Hs) as [Hc _]; cbn [core] in Hc.
      rewrite (Q' n ℓ Hin) in Hc; discriminate.
  Qed.

  Lemma qtrace_app_internal β tr1 tr2 ls : QTraceR β tr1 tr2 -> Forall QInternal ls ->
    QTraceR β tr1 (tr2 ++ ls).
  Proof.
    induction 1; intros F; cbn; try (constructor; auto).
    induction F; [constructor | apply QTR_R; auto].
  Qed.

  (** An execution of the left catalog ending quiet is matched by one of
      the right ending quiet. *)
  Theorem qsubst_skip_quiet ls1 (qs1 : QState) :
    qrun prog1 (qinit Σ) ls1 = Some qs1 -> qquiet K_eq_dec Σ prog1 rootb qs1 ->
    exists β ls2 qs2, qrun prog2 (qinit Σ) ls2 = Some qs2 /\ QRel β qs1 qs2 /\ QTraceR β ls1 ls2 /\
      qquiet K_eq_dec Σ prog2 rootb qs2.
  Proof.
    intros Hrun Q.
    destruct (qsubst_skip ls1 qs1 Hrun) as (β & ls2 & qs2 & H2 & Hr & Ht).
    destruct (qcatch_up β qs1 qs2 (qwf_run _ (qinit Σ) _ _ (Preservation.wf_init K_eq_dec Σ prog1) Hrun)
                (qwf_run _ (qinit Σ) _ _ (Preservation.wf_init K_eq_dec Σ prog2) H2) Q Hr)
      as (ls & qs2' & F & H3 & Hr' & Q').
    exists β, (ls2 ++ ls), qs2'; split; [rewrite qrun_app, H2; exact H3|].
    split; [exact Hr'|]; split; [apply qtrace_app_internal; auto | exact Q'].
  Qed.
End QSim.

(** ** The other direction *)
Theorem qsubst_skip_back {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
    (Σ : Service) {C : Type} (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop) (G : K -> bool)
    (prog1 prog2 : C -> @Component K Σ C) (Hcat : forall c, CompS Σ R O G (prog1 c) (prog2 c))
    (rootb : C -> bool) ls2 qs2 :
  qrun_labels K_eq_dec Σ prog2 rootb (qinit Σ) ls2 = Some qs2 ->
  exists β ls1 qs1, qrun_labels K_eq_dec Σ prog1 rootb (qinit Σ) ls1 = Some qs1 /\
    QRel Σ (fun k x y => R k y x) (fun k x y => O k y x) G prog2 β qs2 qs1 /\ QTraceR β ls2 ls1.
Proof.
  exact (qsubst_skip K_eq_dec Σ (fun k x y => R k y x) (fun k x y => O k y x) G prog2 prog1
           (fun c => comps_flip _ _ _ _ _ _ (Hcat c)) rootb ls2 qs2).
Qed.
