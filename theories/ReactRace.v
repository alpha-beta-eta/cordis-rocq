(** * Upstream-settled delivery is not enough (docs/REACT-CONFLUENCE.md, section 10)

    [ReactTwo] compares two executions whose reactions are delivered at
    quiet states. Section 3 of the doc drafted a weaker premise: only the
    target's upstream cone settled. This file shows the weaker premise
    does not decide survival.

    Two roots of one component each spawn a provider of the key [kk]; a
    third root reads [kk] and has one handler. Whichever spawner loads
    first provides [kk]; the other has not begun. The reaction is
    delivered with the reader's cone settled. Then the first root is
    disposed. When the first root is the provider's parent, the disposal
    hits the cone, the reader reloads and the reaction is lost; when it is
    the idle one, it is simply removed and the reaction stays. Both
    executions end quiet with no failed fiber ([upstream_race]).

    Without the reaction both executions would end in the same state: the
    reader reloads against whichever provider wins. The reaction does not
    reload with it. The instance meets every hypothesis of [ReactTwo]
    ([two_survive_U]); quiet delivery rules the race out, since the idle
    spawner could still take [L-Begin]. *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses.
From Cordis Require Import Prelude Service Calculus Preservation Progress Termination Confluence
  SpawnConf Dynamic ReactSurv ReactTwo.
Import ListNotations.

(** ** Executions with reactions delivered upstream-settled *)
Section Race.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation life := (life Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation owner := (owner Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation run_labels := (run_labels K_eq_dec Σ prog).
  Local Notation quiet := (quiet K_eq_dec Σ prog).
  Local Notation Cone := (ReactSurv.Cone Σ prog).

  (** Every member of the cone is Active under its target. *)
  Definition UpS (γ1 : State) (n : nat) : Prop :=
    forall x, Cone γ1 n x -> exists f acc w, fibers γ1 x = Some f /\ life f = Active Σ acc w /\
      Calculus.target Σ prog γ1 x = Some w.

  (** As [ReactTwo.QRun], but a reaction needs only its cone settled. *)
  Inductive URun : State -> list nat -> list (@RIn C) -> State -> list nat -> list nat -> Prop :=
  | ur_nil γ rs : URun γ rs [] γ rs []
  | ur_life γ rs ins ℓ γ1 γ2 rs2 ms :
      is_lifecycle ℓ -> step γ ℓ = Some γ1 -> URun γ1 rs ins γ2 rs2 ms -> URun γ rs ins γ2 rs2 ms
  | ur_orch γ rs x ins ℓ γ1 γ2 rs2 ms :
      olabel rs x = Some ℓ -> step γ ℓ = Some γ1 -> URun γ1 (radd Σ rs γ x) ins γ2 rs2 ms ->
      URun γ rs (RO x :: ins) γ2 rs2 ms
  | ur_react γ rs x i n ins γ1 γ2 rs2 ms :
      NoFailed Σ γ -> CN Σ (pos rs) γ n x -> step γ (OReact n i) = Some γ1 -> UpS γ1 n ->
      URun γ1 rs ins γ2 rs2 ms -> URun γ rs (RR x i :: ins) γ2 rs2 (next Σ γ :: ms).

  (** ** Checking a concrete state *)
  Definition lifeb (ℓ : @Label C) : bool :=
    match ℓ with
    | LBegin _ | LStep _ | LDivert _ | LLeave _ | LUndo _ | LRetireChild _ | LUnloaded _ | LRemove _ => true
    | _ => false
    end.

  Lemma lifeb_ok ℓ : lifeb ℓ = true -> is_lifecycle ℓ.
  Proof. destruct ℓ; cbn; try discriminate; intros _; eexists; cbn; tauto. Qed.

  Lemma urun_lives (γ γ1 γ2 : State) L rs ins rs2 ms :
    forallb lifeb L = true -> run_labels γ L = Some γ1 -> URun γ1 rs ins γ2 rs2 ms -> URun γ rs ins γ2 rs2 ms.
  Proof.
    revert γ; induction L as [|ℓ L IH]; intros γ Hl H R; cbn in H.
    - injection H as <-; exact R.
    - apply andb_true_iff in Hl as [Hl1 Hl].
      destruct (step γ ℓ) as [γ'|] eqn:Hs; [|discriminate].
      exact (ur_life _ _ _ _ _ _ _ _ (lifeb_ok _ Hl1) Hs (IH γ' Hl H R)).
  Qed.

  Lemma run_wf (γ γ' : State) L : WF K_eq_dec Σ prog γ -> run_labels γ L = Some γ' -> WF K_eq_dec Σ prog γ'.
  Proof.
    revert γ; induction L as [|ℓ L IH]; intros γ W H; cbn in H; [injection H as <-; exact W|].
    destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
    exact (IH γ1 (preservation K_eq_dec Σ prog γ γ1 ℓ W Hs) H).
  Qed.

  Lemma step_absent (γ : State) n ℓ : fibers γ n = None -> In ℓ (lifecycle_labels n) -> step γ ℓ = None.
  Proof.
    intros E Hin; cbn in Hin.
    repeat (destruct Hin as [<-|Hin]; [cbn [Calculus.step]; rewrite E; reflexivity|]); destruct Hin.
  Qed.

  Definition quietb (γ : State) : bool :=
    forallb (fun n => forallb (fun ℓ => match step γ ℓ with Some _ => false | None => true end)
                               (lifecycle_labels n)) (names Σ γ).

  Lemma quietb_ok (γ : State) : WF K_eq_dec Σ prog γ -> quietb γ = true -> quiet γ.
  Proof.
    intros W Q n ℓ Hin; destruct (fibers γ n) as [f|] eqn:E; [|exact (step_absent γ n ℓ E Hin)].
    pose proof (proj1 (forallb_forall _ _) Q n (in_names K_eq_dec Σ prog γ n f W E)) as Qn; cbn beta in Qn.
    pose proof (proj1 (forallb_forall _ _) Qn ℓ Hin) as Qℓ; cbn beta in Qℓ.
    destruct (step γ ℓ); [discriminate | reflexivity].
  Qed.

  Definition nofailb (γ : State) : bool :=
    forallb (fun n => match fibers γ n with
                      | Some f => match life f with Inactive _ (Some _) => false | _ => true end
                      | None => true end) (names Σ γ).

  Lemma nofailb_ok (γ : State) : WF K_eq_dec Σ prog γ -> nofailb γ = true -> NoFailed Σ γ.
  Proof.
    intros W Q n f e Hn Hl.
    pose proof (proj1 (forallb_forall _ _) Q n (in_names K_eq_dec Σ prog γ n f W Hn)) as Qn; cbn beta in Qn.
    rewrite Hn, Hl in Qn; discriminate.
  Qed.

  Definition memb (x : nat) (S : list nat) : bool := existsb (Nat.eqb x) S.

  Lemma memb_ok x S : memb x S = true -> In x S.
  Proof. unfold memb; intros H; apply existsb_exists in H as (y & Hy & E); apply Nat.eqb_eq in E; subst; exact Hy. Qed.

  (** [S] is closed under parents and under the owners of declared keys. *)
  Definition closedb (γ1 : State) (S : list nat) : bool :=
    forallb (fun x => match fibers γ1 x with
      | Some f => (match parent f with Some q => memb q S | None => true end) &&
                  forallb (fun k => match binds γ1 k with Some b => memb (owner b) S | None => true end)
                          (deps Σ (prog (fcomp f)))
      | None => true end) S.

  Definition upb (γ1 : State) (S : list nat) : bool :=
    forallb (fun x => match fibers γ1 x with
      | Some f => match life f with
                  | Active _ _ w => match Calculus.target Σ prog γ1 x with
                                    | Some w' => if view_eq_dec K_eq_dec w w' then true else false
                                    | None => false end
                  | _ => false end
      | None => false end) S.

  Lemma upb_ok (γ1 : State) n S : In n S -> closedb γ1 S = true -> upb γ1 S = true -> UpS γ1 n.
  Proof.
    intros Hn Cl U.
    assert (Sub : forall y, Cone γ1 n y -> In y S).
    { intros y Hc; induction Hc as [|x f q Hc IH H1 Hp|x f k b Hc IH H1 Hk Hb]; [exact Hn| |].
      - pose proof (proj1 (forallb_forall _ _) Cl x IH) as E; cbn beta in E; rewrite H1, Hp in E.
        apply andb_true_iff in E as [E _]; exact (memb_ok _ _ E).
      - pose proof (proj1 (forallb_forall _ _) Cl x IH) as E; cbn beta in E; rewrite H1 in E.
        apply andb_true_iff in E as [_ E].
        pose proof (proj1 (forallb_forall _ _) E k Hk) as E'; cbn beta in E'; rewrite Hb in E'.
        exact (memb_ok _ _ E'). }
    intros x Hc; pose proof (proj1 (forallb_forall _ _) U x (Sub x Hc)) as E; cbn beta in E.
    destruct (fibers γ1 x) as [f|]; [|discriminate].
    destruct (life f) as [| |acc w|] eqn:Hl; try discriminate.
    destruct (Calculus.target Σ prog γ1 x) as [w'|]; [|discriminate].
    destruct (view_eq_dec K_eq_dec w w') as [<-|]; [|discriminate].
    exists f, acc, w; auto.
  Qed.
End Race.

(** ** The instance

    One key [kk]. Component 0 spawns a provider of [kk] (component 1);
    component 2 reads [kk] and has one handler, component 3. The service
    has no operations. *)
Definition ΣU : Service :=
  {| St := unit; st_eq := eq; st_eq_equiv := @eq_equivalence unit; Op := Empty_set; Out := unit;
     run := fun a _ _ => match a with end |}.

Definition kk : nat := 0.

Definition progU (c : nat) : @Component nat ΣU nat :=
  match c with
  | 0 => mkComponent [] [] (PSpawn 1 PDone) []
  | 1 => mkComponent [] [kk] (PProvide kk (tt : St ΣU) PDone) []
  | 2 => mkComponent [kk] [] PDone [3]
  | _ => mkComponent [] [] PDone []
  end.

Definition rankU (c : nat) : nat := Nat.min c 3.

(** The instance meets the hypotheses of [ReactConf], [ReactSurv] and [ReactTwo]. *)
Lemma hypU_HK : forall c, Termination.Bounded ΣU 2 (body ΣU (progU c)).
Proof. intros [|[|[|c]]]; cbn; repeat constructor. Qed.

Lemma hypU_rank : forall c c', Above ΣU progU c c' -> rankU c < rankU c'.
Proof.
  intros c c' [(k & Hp & Hd)|[Hs|Hr]].
  - destruct c as [|[|[|c]]]; cbn in Hp; try contradiction.
    destruct Hp as [<-|[]]; destruct c' as [|[|[|c']]]; cbn in Hd; try contradiction; cbv; lia.
  - destruct c as [|[|[|c]]]; cbn in Hs;
      repeat match goal with H : SpawnIn _ _ _ |- _ => inversion H; clear H; subst end; cbv; lia.
  - destruct c as [|[|[|c]]]; cbn in Hr; try contradiction.
    destruct Hr as [<-|[]]; cbv; lia.
Qed.

Lemma hypU_bnd : forall c, rankU c <= 3.
Proof. intros c; unfold rankU; lia. Qed.

Lemma hypU_total : forall c k, In k (provs ΣU (progU c)) -> AllDoneProv ΣU k (body ΣU (progU c)).
Proof.
  intros [|[|[|c]]] k H; cbn in H; try contradiction.
  destruct H as [<-|[]]; constructor.
Qed.

Lemma hypU_ops : forall a : Op ΣU, False.
Proof. intros []. Qed.

(** ** Two executions *)
Local Notation SU := (@State nat ΣU nat).
Notation stepU := (Calculus.step Nat.eq_dec ΣU progU).
Notation runU := (Calculus.run_labels Nat.eq_dec ΣU progU).
Definition get (o : option SU) : SU := match o with Some γ => γ | None => @init nat ΣU nat end.

Lemma step_get (γ : SU) ℓ : stepU γ ℓ <> None -> stepU γ ℓ = Some (get (stepU γ ℓ)).
Proof. destruct (stepU γ ℓ); [reflexivity | congruence]. Qed.

Lemma run_get (γ : SU) L : runU γ L <> None -> runU γ L = Some (get (runU γ L)).
Proof. destruct (runU γ L); [reflexivity | congruence]. Qed.

(** Insert two roots of component 0, then a root of component 2; deliver
    handler 0 to root 2; dispose root 0. *)
Definition insU : list (@RIn nat) :=
  [RO (IIns 0); RO (IIns 0); RO (IIns 2); RR (CRoot 2) 0; RO (IDis 0)].

Definition s1 : SU := get (stepU (@init nat ΣU nat) (OInsert 0)).
Definition s2 : SU := get (stepU s1 (OInsert 0)).
Definition s3 : SU := get (stepU s2 (OInsert 2)).

(** In [a], root 0 spawns the provider (fiber 3) first; in [b], root 1
    does. Either way the reader, root 2, loads against fiber 3. *)
Definition La1 : list (@Label nat) := [LBegin 0; LStep 0; LStep 0; LBegin 3; LStep 3; LStep 3; LBegin 2; LStep 2].
Definition Lb1 : list (@Label nat) := [LBegin 1; LStep 1; LStep 1; LBegin 3; LStep 3; LStep 3; LBegin 2; LStep 2].
Definition δa : SU := get (runU s3 La1).
Definition δb : SU := get (runU s3 Lb1).
Definition γ1a : SU := get (stepU δa (OReact 2 0)).
Definition γ1b : SU := get (stepU δb (OReact 2 0)).
Definition ea : SU := get (stepU γ1a (ODispose 0)).
Definition eb : SU := get (stepU γ1b (ODispose 0)).

(** In [a] root 0 is in the cone, so disposing it reloads the reader and
    loses the reaction; root 1 then loads and provides again. In [b] root 0
    never began, and is simply removed. *)
Definition La2 : list (@Label nat) :=
  [LLeave 0; LRetireChild 0; LLeave 3; LLeave 2; LRetireChild 2; LRemove 5; LUndo 2; LUnloaded 2;
   LUndo 3; LUnloaded 3; LRemove 3; LUndo 0; LUnloaded 0; LRemove 0;
   LBegin 1; LStep 1; LStep 1; LBegin 6; LStep 6; LStep 6; LBegin 2; LStep 2].
Definition Lb2 : list (@Label nat) := [LRemove 0; LBegin 5; LStep 5].
Definition γa : SU := get (runU ea La2).
Definition γb : SU := get (runU eb Lb2).

Ltac nn := vm_compute; discriminate.

Lemma wf_after (γ : SU) L : WF Nat.eq_dec ΣU progU γ -> runU γ L <> None -> WF Nat.eq_dec ΣU progU (get (runU γ L)).
Proof. intros W H; exact (run_wf Nat.eq_dec ΣU progU _ _ _ W (run_get γ L H)). Qed.

Lemma wf_after1 (γ : SU) ℓ : WF Nat.eq_dec ΣU progU γ -> stepU γ ℓ <> None -> WF Nat.eq_dec ΣU progU (get (stepU γ ℓ)).
Proof. intros W H; exact (preservation Nat.eq_dec ΣU progU _ _ _ W (step_get γ ℓ H)). Qed.

Lemma wf_s3 : WF Nat.eq_dec ΣU progU s3.
Proof.
  unfold s3, s2, s1; apply wf_after1; [|nn]; apply wf_after1; [|nn]; apply wf_after1; [|nn].
  exact (wf_init Nat.eq_dec ΣU progU).
Qed.

Lemma wf_δa : WF Nat.eq_dec ΣU progU δa.
Proof. apply wf_after; [exact wf_s3 | nn]. Qed.

Lemma wf_δb : WF Nat.eq_dec ΣU progU δb.
Proof. apply wf_after; [exact wf_s3 | nn]. Qed.

Lemma wf_γa : WF Nat.eq_dec ΣU progU γa.
Proof. apply wf_after; [|nn]; apply wf_after1; [|nn]; apply wf_after1; [exact wf_δa | nn]. Qed.

Lemma wf_γb : WF Nat.eq_dec ΣU progU γb.
Proof. apply wf_after; [|nn]; apply wf_after1; [|nn]; apply wf_after1; [exact wf_δb | nn]. Qed.

Lemma cn_rootb rt (γ : SU) n j :
  match fibers ΣU γ n with Some f => Calculus.parent ΣU f = None | None => False end -> rt n = j ->
  CN ΣU rt γ n (CRoot j).
Proof. intros H <-; destruct (fibers ΣU γ n) as [f|] eqn:E; [exact (cn_root ΣU rt γ n f E H) | contradiction]. Qed.

Lemma ok_s1 : stepU (@init nat ΣU nat) (OInsert 0) = Some s1.
Proof. apply step_get; nn. Qed.
Lemma ok_s2 : stepU s1 (OInsert 0) = Some s2.
Proof. apply step_get; nn. Qed.
Lemma ok_s3 : stepU s2 (OInsert 2) = Some s3.
Proof. apply step_get; nn. Qed.
Lemma ok_rs : radd ΣU (radd ΣU (radd ΣU [] (@init nat ΣU nat) (IIns 0)) s1 (IIns 0)) s2 (IIns 2) = [0; 1; 2].
Proof. vm_compute; reflexivity. Qed.

(** The common prefix: the three insertions. *)
Lemma run_pre (δ γ : SU) rs ms : URun Nat.eq_dec ΣU progU s3 [0; 1; 2] [RR (CRoot 2) 0; RO (IDis 0)] γ rs ms ->
  URun Nat.eq_dec ΣU progU (@init nat ΣU nat) [] insU γ rs ms.
Proof.
  intros R.
  apply (ur_orch Nat.eq_dec ΣU progU) with (ℓ := OInsert 0) (γ1 := s1); [reflexivity | exact ok_s1 |].
  apply (ur_orch Nat.eq_dec ΣU progU) with (ℓ := OInsert 0) (γ1 := s2); [reflexivity | exact ok_s2 |].
  apply (ur_orch Nat.eq_dec ΣU progU) with (ℓ := OInsert 2) (γ1 := s3); [reflexivity | exact ok_s3 |].
  rewrite ok_rs; exact R.
Qed.

(** One execution after the insertions, given its two lifecycle stretches
    and the cone at delivery. *)
Lemma run_post (δ γ1 e γ : SU) L1 L2 S :
  forallb lifeb L1 = true -> runU s3 L1 = Some δ -> NoFailed ΣU δ -> CN ΣU (pos [0; 1; 2]) δ 2 (CRoot 2) ->
  stepU δ (OReact 2 0) = Some γ1 -> In 2 S -> closedb ΣU progU γ1 S = true -> upb Nat.eq_dec ΣU progU γ1 S = true ->
  stepU γ1 (ODispose 0) = Some e -> forallb lifeb L2 = true -> runU e L2 = Some γ ->
  URun Nat.eq_dec ΣU progU (@init nat ΣU nat) [] insU γ [0; 1; 2] [next ΣU δ].
Proof.
  intros H1 R1 NF Cn HR Hn Cl U HD H2 R2.
  apply (run_pre δ); apply (urun_lives Nat.eq_dec ΣU progU _ δ _ L1 _ _ _ _ H1 R1).
  apply (ur_react Nat.eq_dec ΣU progU) with (n := 2) (γ1 := γ1); auto.
  - exact (upb_ok Nat.eq_dec ΣU progU γ1 2 S Hn Cl U).
  - apply (ur_orch Nat.eq_dec ΣU progU) with (ℓ := ODispose 0) (γ1 := e); [reflexivity | exact HD |].
    apply (urun_lives Nat.eq_dec ΣU progU _ γ _ L2 _ _ _ _ H2 R2); apply ur_nil.
Qed.

Lemma run_a : URun Nat.eq_dec ΣU progU (@init nat ΣU nat) [] insU γa [0; 1; 2] [next ΣU δa].
Proof.
  apply (run_post δa γ1a ea γa La1 La2 [2; 3; 0]).
  - reflexivity.
  - apply run_get; nn.
  - apply (nofailb_ok Nat.eq_dec ΣU progU _ wf_δa); vm_compute; reflexivity.
  - apply cn_rootb; vm_compute; reflexivity.
  - apply step_get; nn.
  - cbn; tauto.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - apply step_get; nn.
  - reflexivity.
  - apply run_get; nn.
Qed.

Lemma run_b : URun Nat.eq_dec ΣU progU (@init nat ΣU nat) [] insU γb [0; 1; 2] [next ΣU δb].
Proof.
  apply (run_post δb γ1b eb γb Lb1 Lb2 [2; 3; 1]).
  - reflexivity.
  - apply run_get; nn.
  - apply (nofailb_ok Nat.eq_dec ΣU progU _ wf_δb); vm_compute; reflexivity.
  - apply cn_rootb; vm_compute; reflexivity.
  - apply step_get; nn.
  - cbn; tauto.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - apply step_get; nn.
  - reflexivity.
  - apply run_get; nn.
Qed.

Lemma ends :
  quiet Nat.eq_dec ΣU progU γa /\ NoFailed ΣU γa /\ quiet Nat.eq_dec ΣU progU γb /\ NoFailed ΣU γb /\
 next ΣU δa = 5 /\ next ΣU δb = 5 /\ fibers ΣU γa 5 = None /\ exists f, fibers ΣU γb 5 = Some f.
Proof.
  split; [apply (quietb_ok Nat.eq_dec ΣU progU _ wf_γa); vm_compute; reflexivity|].
  split; [apply (nofailb_ok Nat.eq_dec ΣU progU _ wf_γa); vm_compute; reflexivity|].
  split; [apply (quietb_ok Nat.eq_dec ΣU progU _ wf_γb); vm_compute; reflexivity|].
  split; [apply (nofailb_ok Nat.eq_dec ΣU progU _ wf_γb); vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  destruct (fibers ΣU γb 5) as [f|] eqn:E; [exists f; reflexivity|].
  exfalso; vm_compute in E; discriminate.
Qed.

(** * The race

    Two executions take the same inputs [insU], in the same order, from the
    initial state. Each delivers the reaction with every fiber of the
    target's cone Active under its target, and no failed fiber anywhere.
    Both end quiet with no failed fiber. The reaction's child survives in
    one and not in the other. *)
Theorem upstream_race : exists (γa γb : SU) rsa rsb ma mb,
  URun Nat.eq_dec ΣU progU (@init nat ΣU nat) [] insU γa rsa [ma] /\
 URun Nat.eq_dec ΣU progU (@init nat ΣU nat) [] insU γb rsb [mb] /\
 quiet Nat.eq_dec ΣU progU γa /\ NoFailed ΣU γa /\ quiet Nat.eq_dec ΣU progU γb /\ NoFailed ΣU γb /\
 fibers ΣU γa ma = None /\ exists f, fibers ΣU γb mb = Some f.
Proof.
  destruct ends as (Qa & Na & Qb & Nb & Ea & Eb & Ga & Gb).
  exists γa, γb, [0; 1; 2], [0; 1; 2], (next ΣU δa), (next ΣU δb).
  split; [exact run_a|]; split; [exact run_b|].
  split; [exact Qa|]; split; [exact Na|]; split; [exact Qb|]; split; [exact Nb|].
  rewrite Ea, Eb; split; [exact Ga | exact Gb].
Qed.

(** The instance meets every hypothesis of [ReactTwo], so the quiet
    version applies to it: delivered at quiet states, the same inputs keep
    the same children. *)
Definition two_survive_U :=
  @two_survive nat Nat.eq_dec ΣU nat progU 2 hypU_HK rankU 3 hypU_rank hypU_bnd hypU_total
    (fun a => match a with end) (fun a => match a with end) (fun a => match a with end)
    (fun _ a => match a with end) (fun _ a => match a with end).
