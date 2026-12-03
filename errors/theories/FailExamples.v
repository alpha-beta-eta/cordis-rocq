(** * Failure confluence with fibers that actually fail

    The confluence theorems that include failed fibers rest on service
    and component obligations ([HNoRej]: operations that may meet do not
    reject each other; obligation B on spawn). Could those force that no
    fiber ever fails, so that "confluence including failures" says nothing?
    No: here are two tables that meet every hypothesis, with a run in which
    a fiber fails.

    - [ReadFail]: a provider provides key 0 with value [true]; a dependent
      reads it and fails iff it reads [true]. The service is read-only.
      By [vconfluence_failures], the dependent fails in every schedule
      that reaches quiet ([read_fails_every_schedule]).
    - [SpawnFail]: a parent provides key 0 and spawns a child that provides
      key 1 and fails at once. Obligation B and [SLInv] hold, and by
      [vspawn_confluence] every quiet schedule agrees with the one computed
      here, in which the child has failed ([spawn_fail_agree]).

    Both services are read-only, so [HRI], [HCom] and [HNoRej] hold for
    every pair. *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode.
From CordisErr Require Import IdealFail ViewFail Classify FailCrux FailConf SpawnConfF.
Import ListNotations.

Module ReadFail.
  (* A read-only service: the state is a bool, the only op reads it. *)
  Definition RS : Service := {|
    St := bool; st_eq := eq; st_eq_equiv := (@eq_equivalence bool);
    Op := unit; Out := bool;
    run := fun _ _ s => Some (s, fun x => x, s) |}.

  (* true = provider P of key 0 with value true;
     false = dependent D: reads key 0, fails iff it reads true. *)
  Definition prg (c : bool) : @Component nat RS bool :=
    if c then @mkComponent nat RS bool [] [0] (PProvide 0 (true : St RS) PDone) []
    else @mkComponent nat RS bool [0] [] (POp 0 (tt : Op RS) (fun o : Out RS => if o then PFail else PDone)) [].

  Definition rk (c : bool) : nat := if c then 0 else 1.

  Lemma hK : forall c, Bounded RS 1 (body RS (prg c)).
  Proof. destruct c; cbn; repeat constructor; intros []; constructor. Qed.

  Lemma hNoSpawn : forall c c', ~ SpawnIn RS c' (body RS (prg c)).
  Proof.
    intros c c' H; destruct c; cbn in H; inversion H; subst.
    - match goal with H1 : SpawnIn _ _ PDone |- _ => inversion H1 end.
    - match goal with H1 : SpawnIn _ _ (if ?o then _ else _) |- _ => destruct o; inversion H1 end.
  Qed.

  Lemma hrank : forall c c', Above RS prg c c' -> rk c < rk c'.
  Proof.
    intros c c' [(k & H1 & H2)|H].
    - destruct c, c'; cbn in *; try tauto; lia.
    - destruct H as [H|H]; [exfalso; eapply hNoSpawn; exact H | destruct c; cbn in H; tauto].
  Qed.

  Lemma hTotal : forall c k, In k (provs RS (prg c)) -> AllDoneProv RS k (body RS (prg c)).
  Proof. intros [] k H; cbn in H; [destruct H as [<-|[]]; constructor | destruct H]. Qed.

  Lemma hWb : forall a t, WellBehaved (Σ := RS) a t.
  Proof.
    intros a t; split; cbn.
    - intros s s' g o H; injection H as <- <- <-; reflexivity.
    - intros s1 s2 E; cbn in E; subst; cbn; repeat split; intros ?; reflexivity.
    - intros s s' g o H x y E; injection H as _ <- _; exact E.
  Qed.

  Lemma hUI : forall (a : Op RS) (t : nat) (s1 s2 s1' s2' : St RS) (g1 g2 : St RS -> St RS) (o1 o2 : Out RS),
      run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := RS) g1 g2.
  Proof. intros a t s1 s2 s1' s2' g1 g2 o1 o2 H1 H2; cbn in *; injection H1 as _ <- _; injection H2 as _ <- _; intros x; reflexivity. Qed.

  Lemma hTI : forall (a : Op RS) (t t' : nat) (s : St RS),
      match run a t s, run a t' s with
      | None, None => True
      | Some (s1, _, o1), Some (s2, _, o2) => @st_eq RS s1 s2 /\ o1 = o2
      | _, _ => False
      end.
  Proof. intros; cbn; split; reflexivity. Qed.

  Lemma hRI : forall (k : nat) (a b : Op RS) (ta tb : nat) (g : St RS -> St RS), CoPair RS prg k a b -> ta <> tb ->
      yields (Σ := RS) a ta g ->
      forall x, After (CoPair RS prg k a) a ta x -> shifted_ok (Σ := RS) g (run b tb x) (run b tb (g x)).
  Proof.
    intros k a b ta tb g _ _ (s & s' & o & H) x _; cbn in H; injection H as _ <- _; cbn; repeat split; try intros ?; reflexivity.
  Qed.

  Lemma hCom : forall (k : nat) (a b : Op RS) (ta tb : nat), CoPair RS prg k a b -> ta <> tb -> Commute (Σ := RS) a ta b tb.
  Proof. intros; intros s; cbn; auto. Qed.

  Lemma hNoRej : forall (k : nat) (a b : Op RS) (ta tb : nat), CoPair RS prg k a b -> ta <> tb ->
      forall x x' h ob, run a ta x = Some (x', h, ob) -> run b tb x <> None -> run b tb x' <> None.
  Proof. intros; cbn; discriminate. Qed.

  Lemma tr_shape c ρ evs X : Tr Nat.eq_dec RS prg c ρ evs X ->
    (evs = [] /\ X = body RS (prg c)) \/ X = PDone \/ X = PFail.
  Proof.
    intros H; induction H as [|evs k a κ s0 s1 s' g o T IH R Rp Xr|evs k s P T IH|evs c' P T IH].
    - left; auto.
    - destruct IH as [[_ E]|[E|E]]; [|discriminate|discriminate].
      destruct c; cbn in E; [discriminate|]. injection E as -> -> ->. right; destruct o; cbn; auto.
    - destruct IH as [[_ E]|[E|E]]; [|discriminate|discriminate].
      destruct c; cbn in E; [|discriminate]. injection E as -> -> ->. right; left; reflexivity.
    - destruct IH as [[_ E]|[E|E]]; [|discriminate|discriminate].
      destruct c; cbn in E; discriminate.
  Qed.

  Lemma hProv : forall c ρ evs k s P, Tr Nat.eq_dec RS prg c ρ evs (PProvide k s P) ->
      In k (provs RS (prg c)) /\ find_prov Nat.eq_dec RS evs k = None.
  Proof.
    intros c ρ evs k s P H.
    destruct (tr_shape _ _ _ _ H) as [[-> E]|[E|E]]; try discriminate.
    destruct c; cbn in E; [injection E as -> _ _; cbn; auto | discriminate].
  Qed.

  (* Insert P (fiber 0) and D (fiber 1); then load. *)
  Definition ls0 : list (@VLabel bool) := [VCore (OInsert true); VCore (OInsert false)].
  Definition run1 : list (@VLabel bool) :=
    [VCore (LBegin 0); VCore (LStep 0); VCore (LStep 0);
     VCore (LBegin 1); VCore (LStep 1); VCore (LStep 1); VCore (LUndo 1); VCore (LUnloaded 1)].

  Definition vs0 := vrun_labels Nat.eq_dec RS prg (vinit RS) ls0.
  Definition vs1 := match vs0 with Some v => vrun_labels Nat.eq_dec RS prg v run1 | None => None end.

  Definition V0 : @VState nat RS bool := match vs0 with Some v => v | None => vinit RS end.
  Definition V1 : @VState nat RS bool := match vs1 with Some v => v | None => vinit RS end.

  Lemma H0 : vrun_labels Nat.eq_dec RS prg (vinit RS) ls0 = Some V0.
  Proof. vm_compute; reflexivity. Qed.

  Lemma vrun_vlrun vs ls vs' : vrun_labels Nat.eq_dec RS prg vs ls = Some vs' ->
    (forall l, In l ls -> vlife l) -> VLRun Nat.eq_dec RS prg vs vs'.
  Proof.
    revert vs; induction ls as [|l ls IH]; intros vs H L; cbn in H.
    - injection H as <-; constructor.
    - destruct (vstep Nat.eq_dec RS prg vs l) as [v|] eqn:E; [|discriminate].
      eapply vlr_cons; [apply L; left; reflexivity | exact E | apply IH; [exact H | intros l' I; apply L; right; exact I]].
  Qed.

  Lemma R1 : VLRun Nat.eq_dec RS prg V0 V1.
  Proof.
    apply vrun_vlrun with (ls := run1); [vm_compute; reflexivity|].
    intros l I; cbn in I; left.
    repeat destruct I as [<-|I]; try destruct I;
      (eexists; eexists; split; swap 1 2; [reflexivity | cbn; repeat (try (left; reflexivity); right)]).
  Qed.

  Lemma Q1 : vquiet Nat.eq_dec RS prg V1.
  Proof.
    split.
    - intros n l I; destruct n as [|[|n]]; cbn in I; repeat destruct I as [<-|I]; try destruct I;
        vm_compute; reflexivity.
    - intros n; destruct n as [|[|n]]; vm_compute; reflexivity.
  Qed.

  Lemma F1 : Failed RS (vcore RS V1) 1.
  Proof. vm_compute; eexists; eexists; split; reflexivity. Qed.

  Lemma NR : NoReact ls0.
  Proof. intros l I; cbn in I; repeat destruct I as [<-|I]; try destruct I; intros n i; discriminate. Qed.

  (* In every schedule from V0 that reaches quiet, D (fiber 1) is failed. *)
  Theorem read_fails_every_schedule vs2 :
    VLRun Nat.eq_dec RS prg V0 vs2 -> vquiet Nat.eq_dec RS prg vs2 -> Failed RS (vcore RS vs2) 1.
  Proof.
    intros R2 Q2.
    destruct (vconfluence_failures Nat.eq_dec RS prg 1 hK rk 1 hrank ltac:(intros []; cbn; lia) hTotal
                hWb hUI hTI hRI hCom hNoRej hNoSpawn hProv V0 V1 vs2 ls0 H0 NR R1 R2 Q1 Q2) as [[FF _] _].
    apply FF; exact F1.
  Qed.
End ReadFail.

Module SpawnFail.
  (* A read-only service: the state is a bool, the only op reads it. *)
  Definition RS : Service := {|
    St := bool; st_eq := eq; st_eq_equiv := (@eq_equivalence bool);
    Op := unit; Out := bool;
    run := fun _ _ s => Some (s, fun x => x, s) |}.

  Definition prg (c : bool) : @Component nat RS bool :=
    if c then @mkComponent nat RS bool [] [0] (PProvide 0 (true : St RS) (PSpawn false PDone)) []
    else @mkComponent nat RS bool [] [1] PFail [].
  Definition lifes (o : option (@VState nat RS bool)) : option (list (option (@Life nat RS bool))) :=
    match o with
    | Some v => Some (map (fun n => option_map (fun f => life RS f) (fibers RS (vcore RS v) n)) [0;1;2;3])
    | None => None end.
  Definition go l := lifes (vrun_labels Nat.eq_dec RS prg (vinit RS) l).
  Definition ls0 : list (@VLabel bool) := [VCore (OInsert true)].
  Definition run1 : list (@VLabel bool) := [VCore (LBegin 0); VCore (LStep 0); VCore (LStep 0); VCore (LStep 0);
    VCore (LBegin 2); VCore (LStep 2); VCore (LUnloaded 2)].
  Lemma hWb : forall a t, WellBehaved (Σ := RS) a t.
  Proof.
    intros a t; split; cbn.
    - intros s s' g o H; injection H as <- <- <-; reflexivity.
    - intros s1 s2 E; cbn in E; subst; cbn; repeat split; intros ?; reflexivity.
    - intros s s' g o H x y E; injection H as _ <- _; exact E.
  Qed.

  Lemma hUI : forall (a : Op RS) (t : nat) (s1 s2 s1' s2' : St RS) (g1 g2 : St RS -> St RS) (o1 o2 : Out RS),
      run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := RS) g1 g2.
  Proof. intros a t s1 s2 s1' s2' g1 g2 o1 o2 H1 H2; cbn in *; injection H1 as _ <- _; injection H2 as _ <- _; intros x; reflexivity. Qed.

  Lemma hTI : forall (a : Op RS) (t t' : nat) (s : St RS),
      match run a t s, run a t' s with
      | None, None => True
      | Some (s1, _, o1), Some (s2, _, o2) => @st_eq RS s1 s2 /\ o1 = o2
      | _, _ => False
      end.
  Proof. intros; cbn; split; reflexivity. Qed.

  Lemma hRI : forall (k : nat) (a b : Op RS) (ta tb : nat) (g : St RS -> St RS), CoPair RS prg k a b -> ta <> tb ->
      yields (Σ := RS) a ta g ->
      forall x, After (CoPair RS prg k a) a ta x -> shifted_ok (Σ := RS) g (run b tb x) (run b tb (g x)).
  Proof.
    intros k a b ta tb g _ _ (s & s' & o & H) x _; cbn in H; injection H as _ <- _; cbn; repeat split; try intros ?; reflexivity.
  Qed.

  Lemma hCom : forall (k : nat) (a b : Op RS) (ta tb : nat), CoPair RS prg k a b -> ta <> tb -> Commute (Σ := RS) a ta b tb.
  Proof. intros; intros s; cbn; auto. Qed.

  Lemma hNoRej : forall (k : nat) (a b : Op RS) (ta tb : nat), CoPair RS prg k a b -> ta <> tb ->
      forall x x' h ob, run a ta x = Some (x', h, ob) -> run b tb x <> None -> run b tb x' <> None.
  Proof. intros; cbn; discriminate. Qed.

  Definition rk (c : bool) : nat := if c then 0 else 1.
  Definition rootb (c : bool) : bool := c.

  Lemma spawnin_iff c c' : SpawnIn RS c' (body RS (prg c)) <-> c = true /\ c' = false.
  Proof.
    split.
    - destruct c; cbn; intros H; inversion H; subst.
      + match goal with H1 : SpawnIn _ _ (PSpawn _ _) |- _ => inversion H1; subst end; auto.
        match goal with H2 : SpawnIn _ _ PDone |- _ => inversion H2 end.
    - intros [-> ->]; cbn; constructor; constructor.
  Qed.

  Lemma hK : forall c, Bounded RS 2 (body RS (prg c)).
  Proof. destruct c; cbn; repeat constructor. Qed.

  Lemma hrank : forall c c', Above RS prg c c' -> rk c < rk c'.
  Proof.
    intros c c' [(k & H1 & H2)|[H|H]].
    - destruct c'; cbn in H2; destruct H2.
    - apply spawnin_iff in H as [-> ->]; cbn; auto.
    - destruct c; cbn in H; destruct H.
  Qed.

  Lemma hTotal : forall c k, In k (provs RS (prg c)) -> AllDoneProv RS k (body RS (prg c)).
  Proof. intros [] k H; cbn in H; destruct H as [<-|[]]; repeat constructor. Qed.

  Lemma tr_shape c ρ evs X : Tr Nat.eq_dec RS prg c ρ evs X ->
    (evs = [] /\ X = body RS (prg c)) \/
    (c = true /\ evs = [TProv RS 0 (true : St RS)] /\ X = PSpawn false PDone) \/ X = PDone.
  Proof.
    intros H; induction H as [|evs k a κ s0 s1 s' g o T IH R Rp Xr|evs k s P T IH|evs c' P T IH].
    - left; auto.
    - destruct IH as [[_ E]|[(_ & _ & E)|E]]; try discriminate. destruct c; discriminate.
    - destruct IH as [[-> E]|[(_ & _ & E)|E]]; try discriminate.
      destruct c; cbn in E; [|discriminate]. injection E as -> -> ->. right; left; auto.
    - destruct IH as [[_ E]|[(Ec & Ee & E)|E]]; try discriminate.
      + destruct c; discriminate.
      + injection E as _ ->. right; right; reflexivity.
  Qed.

  Lemma hProv : forall c ρ evs k s P, Tr Nat.eq_dec RS prg c ρ evs (PProvide k s P) ->
      In k (provs RS (prg c)) /\ find_prov Nat.eq_dec RS evs k = None.
  Proof.
    intros c ρ evs k s P H.
    destruct (tr_shape _ _ _ _ H) as [[-> E]|[(_ & _ & E)|E]]; try discriminate.
    destruct c; cbn in E; [injection E as -> _ _; cbn; auto | discriminate].
  Qed.

  Lemma hKidDisj : forall p c' d, SpawnIn RS c' (body RS (prg p)) ->
      overlaps Nat.eq_dec (provs RS (prg c')) (provs RS (prg d)) = true -> d = c'.
  Proof. intros p c' d H; apply spawnin_iff in H as [_ ->]; destruct d; cbn; [discriminate | auto]. Qed.

  Lemma hKidRoot : forall p c', SpawnIn RS c' (body RS (prg p)) -> rootb c' = true -> provs RS (prg c') = [].
  Proof. intros p c' H; apply spawnin_iff in H as [_ ->]; discriminate. Qed.

  Lemma hKidUnique : forall p p' c', SpawnIn RS c' (body RS (prg p)) -> Spawns RS prg p' c' ->
      provs RS (prg c') <> [] -> p' = p.
  Proof.
    intros p p' c' H [H'|H'] _.
    - apply spawnin_iff in H as [-> _]; apply spawnin_iff in H' as [-> _]; reflexivity.
    - destruct p'; cbn in H'; destruct H'.
  Qed.

  Lemma hKidParent : forall p c', SpawnIn RS c' (body RS (prg p)) -> provs RS (prg c') <> [] -> provs RS (prg p) <> [].
  Proof. intros p c' H; apply spawnin_iff in H as [-> _]; cbn; discriminate. Qed.

  Lemma hKidOnce : forall c ρ evs c' P, Tr Nat.eq_dec RS prg c ρ evs (PSpawn c' P) -> provs RS (prg c') <> [] ->
      ~ In (TSpawn RS c') evs.
  Proof.
    intros c ρ evs c' P H _.
    destruct (tr_shape _ _ _ _ H) as [[-> E]|[(_ & -> & E)|E]]; try discriminate.
    - intros [].
    - intros [E'|[]]; discriminate.
  Qed.

  Definition vs0 := vrun_labels Nat.eq_dec RS prg (vinit RS) ls0.
  Definition V0 : @VState nat RS bool := match vs0 with Some v => v | None => vinit RS end.
  Definition V1 : @VState nat RS bool :=
    match vrun_labels Nat.eq_dec RS prg V0 run1 with Some v => v | None => vinit RS end.

  Lemma H0 : vrun_labels Nat.eq_dec RS prg (vinit RS) ls0 = Some V0.
  Proof. vm_compute; reflexivity. Qed.

  Lemma vrun_vlrun vs ls vs' : vrun_labels Nat.eq_dec RS prg vs ls = Some vs' ->
    (forall l, In l ls -> vlife l) -> VLRun Nat.eq_dec RS prg vs vs'.
  Proof.
    revert vs; induction ls as [|l ls IH]; intros vs H L; cbn in H.
    - injection H as <-; constructor.
    - destruct (vstep Nat.eq_dec RS prg vs l) as [v|] eqn:E; [|discriminate].
      eapply vlr_cons; [apply L; left; reflexivity | exact E | apply IH; [exact H | intros l' I; apply L; right; exact I]].
  Qed.

  Lemma R1 : VLRun Nat.eq_dec RS prg V0 V1.
  Proof.
    apply vrun_vlrun with (ls := run1); [vm_compute; reflexivity|].
    intros l I; cbn in I; left.
    repeat destruct I as [<-|I]; try destruct I;
      (eexists; eexists; split; swap 1 2; [reflexivity | cbn; repeat (try (left; reflexivity); right)]).
  Qed.

  Lemma Q1 : vquiet Nat.eq_dec RS prg V1.
  Proof.
    split.
    - intros n l I; destruct n as [|[|[|[|n]]]]; cbn in I; repeat destruct I as [<-|I]; try destruct I;
        vm_compute; reflexivity.
    - intros n; destruct n as [|[|[|[|n]]]]; vm_compute; reflexivity.
  Qed.

  (* The spawned child (fiber 2) provides key 1 and has failed. *)
  Lemma F1 : Failed RS (vcore RS V1) 2 /\ provs RS (prg false) <> [].
  Proof. split; [vm_compute; eexists; eexists; split; reflexivity | discriminate]. Qed.

  Lemma NR : NoReact ls0.
  Proof. intros l I; cbn in I; destruct I as [<-|[]]; intros n i; discriminate. Qed.

  Lemma RO : RootOK rootb ls0.
  Proof. intros l I c E; cbn in I; destruct I as [<-|[]]; cbn in E; injection E as <-; reflexivity. Qed.

  Lemma SL0 : SpawnConfF.SLInv RS (vcore RS V0).
  Proof.
    vm_compute. split.
    - intros n f m Hn; destruct n as [|n]; [injection Hn as <-; intros []|discriminate].
    - intros n f Hn; destruct n as [|n]; [injection Hn as <-; constructor|discriminate].
    - intros m fm q Hm; destruct m as [|m]; [injection Hm as <-; discriminate|discriminate].
  Qed.

  (* Every schedule from V0 that reaches quiet agrees with V1, where the
     spawned child (fiber 2) has failed. *)
  Theorem spawn_fail_agree vs2 :
    VLRun Nat.eq_dec RS prg V0 vs2 -> vquiet Nat.eq_dec RS prg vs2 ->
    SpawnConfF.Agree RS (vcore RS V1) (vcore RS vs2) /\ Failed RS (vcore RS V1) 2.
  Proof.
    intros R2 Q2; split; [|exact (proj1 F1)].
    exact (vspawn_confluence Nat.eq_dec RS prg 2 hK rk 1 hrank ltac:(intros []; cbn; auto)
             hTotal hWb hUI hTI hRI hCom hNoRej hProv rootb hKidDisj hKidRoot hKidUnique hKidParent hKidOnce
             V0 V1 vs2 ls0 H0 NR RO SL0 R1 R2 Q1 Q2).
  Qed.
End SpawnFail.
