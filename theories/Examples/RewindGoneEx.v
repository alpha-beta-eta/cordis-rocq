(** * A rewind whose dependency never comes back (docs/extensions/PUBLISH.md, example four)

    Keys 0 and 1 are contribution keys, provided by [A] and [B]. Component
    [D true true] declares both and contributes name 7 on key 0, then name 8
    on key 1; [D b0 b1] and [drop] are as in [Examples/RewindEx.v].

    [g0]: all three Active, then [B] disposed for good. [gone_run]: [D]
    rewinds past its contribution on key 1, keeps the one on key 0 and
    waits; [B] withdraws key 1, unloads and is removed. In [r6] nothing is
    left to do but give up ([r6_stalled]), so [D] waits forever. The core
    run [full_run] unloads [D] completely instead and leaves it idle.

    - [gone_raw]: read from the raw table, name 7 is still [D]'s in [r6]
      and absent in [s1]: keeping a waiting fiber's contributions visible
      would make the end state depend on whether it rewound.
    - [gone_pub]: read from what Active fibers contribute, it is absent in
      both.
    - [gone_instance]: every hypothesis of
      [PublishContrib.contrib_rewind_published] holds here, with a stalled
      state in which a fiber really waits. *)

From Stdlib Require Import List PeanoNat Bool Lia Permutation.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering Recovery
  Progress Termination Confluence StateInv Episode StateConf Compose Contrib ContribConf.
From Cordis Require Counterexamples.ReactRace.
From Cordis Require Import Ext.Rewind Ext.Publish Ext.PublishRewind Ext.PublishContrib.
Import ListNotations.

Local Notation pubn := (fun _ : nat => true).
Local Notation prion := (fun _ : nat => 0).
Definition ΣG : Service := Contrib nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec pubn prion.
Inductive Cm := A | B | D (b0 b1 : bool).

Definition put (k x v : nat) (P : @Prog nat ΣG Cm) : @Prog nat ΣG Cm :=
  POp (Σ := ΣG) k (Contribute (2, x, v)) (fun _ => P).
Definition dbody : @Prog nat ΣG Cm := put 0 7 1 (put 1 8 1 PDone).

Definition progG (c : Cm) : @Component nat ΣG Cm :=
  match c with
  | A => mkComponent [] [0] (PProvide (Σ := ΣG) 0 [] PDone) []
  | B => mkComponent [] [1] (PProvide (Σ := ΣG) 1 [] PDone) []
  | D b0 b1 => mkComponent ((if b0 then [0] else []) ++ (if b1 then [1] else [])) [] dbody []
  end.

Definition dropG (c : Cm) (ks : list nat) : Cm :=
  match c with
  | D b0 b1 => D (b0 && negb (kmem Nat.eq_dec 0 ks)) (b1 && negb (kmem Nat.eq_dec 1 ks))
  | c => c
  end.

Lemma dropG_deps c ks : deps ΣG (progG (dropG c ks)) = kdrop Nat.eq_dec ks (deps ΣG (progG c)).
Proof.
  destruct c as [| |[] []]; cbn; try reflexivity;
    unfold kdrop; cbn; destruct (kmem Nat.eq_dec 0 ks), (kmem Nat.eq_dec 1 ks); reflexivity.
Qed.
Lemma dropG_provs c ks : provs ΣG (progG (dropG c ks)) = provs ΣG (progG c).
Proof. destruct c; reflexivity. Qed.
Lemma dropG_body c ks : body ΣG (progG (dropG c ks)) = body ΣG (progG c).
Proof. destruct c; reflexivity. Qed.

Local Notation St0 := (@State nat ΣG Cm).
Definition get (o : option St0) : St0 := match o with Some g => g | None => @init nat ΣG Cm end.
Definition stepG := step Nat.eq_dec ΣG progG.
Definition runG := run_labels Nat.eq_dec ΣG progG.

(** ** The start: all loaded, then [B] (fiber 1) disposed *)
Definition pre : list (@Label Cm) :=
  [OInsert A; OInsert B; OInsert (D true true);
   LBegin 0; LStep 0; LStep 0; LBegin 1; LStep 1; LStep 1;
   LBegin 2; LStep 2; LStep 2; LStep 2; ODispose 1].
Definition g0 := Eval vm_compute in get (runG (@init nat ΣG Cm) pre).

(** ** The rewinding run *)
Definition fib (g : St0) (n : nat) : Fiber ΣG :=
  match fibers ΣG g n with Some f => f | None => mkFiber ΣG A None false (Inactive ΣG None) end.

Definition r0 := Eval vm_compute in get (stepG g0 (LLeave 1)).           (* B leaves *)
Definition r1 := Eval vm_compute in get (stepG r0 (LLeave 2)).           (* D leaves: rewind on key 1 *)
Definition r2 := Eval vm_compute in get (stepG r1 (LUndo 2)).            (* undo the contribution on key 1 *)
Definition f2 := Eval vm_compute in fib r2 2.
Definition P3 : @Prog nat ΣG Cm := put 1 8 1 PDone.
Definition r3 := set_fiber ΣG r2 2
  (mkFiber ΣG (dropG (comp ΣG f2) [1]) (parent ΣG f2) (disposed ΣG f2)
     (Loading ΣG P3 (acc_of ΣG (life ΣG f2)) (wdrop Nat.eq_dec [1] (view_of ΣG (life ΣG f2))))).
Definition r4 := Eval vm_compute in get (stepG r3 (LUndo 1)).            (* B withdraws key 1 *)
Definition r5 := Eval vm_compute in get (stepG r4 (LUnloaded 1)).
Definition r6 := Eval vm_compute in get (stepG r5 (LRemove 1)).

Local Ltac vr := vm_compute; reflexivity.
Local Notation ES := (EStep Nat.eq_dec ΣG progG dropG false).
Definition ph0 : @Ph nat Cm := fun _ => PRun.
Definition ph1 : @Ph nat Cm := phset ph0 2 (PRew [1]).
Definition ph2 : @Ph nat Cm := phset ph1 2 (PWait (D true true) [1]).

Lemma st1 : ES r0 ph0 r1 ph1.
Proof.
  apply (es_rewind Nat.eq_dec ΣG progG dropG false r0 _ 2 (fib r0 2) [1] r1); try vr.
  - intros k Hk; vm_compute in Hk; destruct Hk.
  - right; vr.
Qed.

Lemma st2 : ES r1 ph1 r2 ph1.
Proof. apply (es_undo Nat.eq_dec ΣG progG dropG false r1 ph1 2 r2); [left; exists [1]; reflexivity | vr]. Qed.

Lemma st3 : ES r2 ph1 r3 ph2.
Proof.
  apply (es_done Nat.eq_dec ΣG progG dropG false r2 ph1 2 f2 [1] (acc_of ΣG (life ΣG f2)) (view_of ΣG (life ΣG f2)) P3);
    try vr.
  - intros u Hu; vm_compute in Hu; destruct Hu as [<-|[]]; eexists _, _, _, _; split; reflexivity.
  - exists [@TOp nat ΣG Cm 0 (Contribute (2, 7, 1))]; split.
    + refine (tr_op Nat.eq_dec ΣG progG (dropG (comp ΣG f2) [1]) _ [] 0 (Contribute (2, 7, 1)) (fun _ => P3)
                [] [] _ _ None (tr_nil Nat.eq_dec ΣG progG _ _) _ (rp_nil _) _); vr.
    + apply co_op; [constructor | vr | vr].
Qed.

Lemma st_run (g g' : St0) ph n ℓ : ph n = PRun -> In ℓ (lifecycle_labels n) -> stepG g ℓ = Some g' -> ES g ph g' ph.
Proof. intros; eapply es_run; eauto. Qed.

Lemma gone_run : ERun Nat.eq_dec ΣG progG dropG false g0 (fun _ => PRun) r6 ph2.
Proof.
  apply (er_cons _ _ _ _ _ _ _ _ _ _ _ (st_run g0 r0 ph0 1 (LLeave 1) eq_refl ltac:(cbn; tauto) ltac:(vr))).
  apply (er_cons _ _ _ _ _ _ _ _ _ _ _ st1).
  apply (er_cons _ _ _ _ _ _ _ _ _ _ _ st2).
  apply (er_cons _ _ _ _ _ _ _ _ _ _ _ st3).
  apply (er_cons _ _ _ _ _ _ _ _ _ _ _ (st_run r3 r4 ph2 1 (LUndo 1) eq_refl ltac:(cbn; tauto) ltac:(vr))).
  apply (er_cons _ _ _ _ _ _ _ _ _ _ _ (st_run r4 r5 ph2 1 (LUnloaded 1) eq_refl ltac:(cbn; tauto) ltac:(vr))).
  apply (er_cons _ _ _ _ _ _ _ _ _ _ _ (st_run r5 r6 ph2 1 (LRemove 1) eq_refl ltac:(cbn; tauto) ltac:(vr))).
  constructor.
Qed.

Lemma r6_stalled : Stalled Nat.eq_dec ΣG progG dropG r6 ph2.
Proof.
  apply stalled_intro; intros n; destruct (Nat.eq_dec n 2) as [->|Hn].
  - right; exists (D true true), [1]; repeat split; vr.
  - left; split.
    + unfold ph2, ph1; rewrite !phset_ne by exact Hn; reflexivity.
    + intros ℓ Hin; destruct n as [|[|[|n]]]; [| |contradiction|]; cbn in Hin;
        repeat (destruct Hin as [<-|Hin]; [vr|]); destruct Hin.
Qed.

(** ** The core run: [D] unloads completely *)
Definition full : list (@Label Cm) :=
  [LLeave 1; LLeave 2; LUndo 2; LUndo 2; LUnloaded 2; LUndo 1; LUnloaded 1; LRemove 1].
Definition s1 := Eval vm_compute in get (runG g0 full).

Lemma full_run : LRun Nat.eq_dec ΣG progG g0 s1.
Proof.
  assert (L : forall ls g g', runG g ls = Some g' -> Forall (@is_lifecycle Cm) ls -> LRun Nat.eq_dec ΣG progG g g').
  { induction ls as [|ℓ ls IH]; intros g g' H F; cbn in H.
    - injection H as <-; constructor.
    - inversion F as [|? ? Hl F']; subst.
      destruct (step Nat.eq_dec ΣG progG g ℓ) as [g1|] eqn:E; [|discriminate].
      eapply lr_cons; [exact Hl | exact E | exact (IH g1 g' H F')]. }
  apply (L full); [vr|]; unfold full.
  repeat (apply Forall_cons; [match goal with |- is_lifecycle (_ ?n) => exists n; cbn; tauto end|]); constructor.
Qed.

(** ** The two readings *)
Definition res (l : list (nat * nat * nat)) (x : nat) : Res nat nat :=
  resolve nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec pubn prion l 0 x.
Definition raw7 (g : St0) : option (Res nat nat) := option_map (fun b => res (bst ΣG b) 7) (binds ΣG g 0).
Definition pub7 (g : St0) : option (Res nat nat) :=
  option_map (fun b => res (published Nat.eq_dec nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec pubn prion g 0 (pid ΣG b)) 7)
    (binds ΣG g 0).

Example gone_raw : raw7 g0 = Some (ROne 2 1) /\ raw7 r6 = Some (ROne 2 1) /\ raw7 s1 = Some RAbsent.
Proof. repeat split; vr. Qed.
Example gone_pub : pub7 g0 = Some (ROne 2 1) /\ pub7 r6 = Some RAbsent /\ pub7 s1 = Some RAbsent.
Proof. repeat split; vr. Qed.

(** ** Every hypothesis of the theorem holds for this table *)
Definition rankG (c : Cm) : nat := match c with D _ _ => 1 | _ => 0 end.

Lemma HK_G : forall c, Bounded ΣG 2 (body ΣG (progG c)).
Proof.
  intros [| |b0 b1]; cbn; [constructor; constructor | constructor; constructor|].
  constructor; intros o; constructor; intros o'; constructor.
Qed.

Lemma nospawn_G : forall c c', ~ SpawnIn ΣG c' (body ΣG (progG c)).
Proof.
  intros [| |b0 b1] c' H; cbn in H; unfold dbody, put in H;
    repeat match goal with H : SpawnIn _ _ _ |- _ => inversion H; subst; clear H end.
Qed.

Lemma Hrank_G : forall c c', Above ΣG progG c c' -> rankG c < rankG c'.
Proof.
  intros c c' [(k & Hp & Hd)|[Hs|Hr]].
  - destruct c as [| |b0 b1]; cbn in Hp; [| |destruct Hp];
      destruct c' as [| |b0 b1]; cbn in Hd; try destruct Hd; cbn; lia.
  - exfalso; exact (nospawn_G c c' Hs).
  - destruct c; cbn in Hr; destruct Hr.
Qed.

Lemma total_G : forall c k, In k (provs ΣG (progG c)) -> AllDoneProv ΣG k (body ΣG (progG c)).
Proof.
  intros [| |b0 b1] k Hk; cbn in Hk; [destruct Hk as [<-|[]] | destruct Hk as [<-|[]] | destruct Hk];
    cbn; apply adp_here.
Qed.

Lemma opat_put c k a : OpAt ΣG k a (body ΣG (progG c)) -> exists e, a = Contribute e.
Proof.
  destruct c as [| |b0 b1]; cbn; unfold dbody, put; intros H;
    repeat match goal with H : OpAt _ _ _ _ |- _ => inversion H; subst; clear H end; eauto.
Qed.

Local Notation VM := (vmeet nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec pubn prion).
Lemma HG_G : forall k a b, Recovery.CoPair ΣG progG k a b -> VM a b.
Proof.
  intros k a b (c & c' & Ha & Hb & _).
  destruct (opat_put c k a Ha) as (e & ->); destruct (opat_put c' k b Hb) as (e' & ->); exact I.
Qed.

Definition HV := vmeet_hyps nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec pubn prion.

Lemma run_inv (P : St0 -> Prop) :
  (forall g g' ℓ, (forall n i, ℓ <> OReact n i) -> P g -> stepG g ℓ = Some g' -> P g') ->
  forall ls g g', runG g ls = Some g' -> Forall (fun ℓ => forall n i, ℓ <> OReact n i) ls -> P g -> P g'.
Proof.
  intros Hs ls; induction ls as [|ℓ ls IH]; intros g g' H F Pg; cbn in H.
  - injection H as <-; exact Pg.
  - inversion F as [|? ? Hℓ F']; subst.
    destruct (step Nat.eq_dec ΣG progG g ℓ) as [g1|] eqn:E; [|discriminate].
    exact (IH g1 g' H F' (Hs g g1 ℓ Hℓ Pg E)).
Qed.

Local Ltac noreact := repeat constructor; intros ? ? ?; discriminate.
Lemma pre_ok : runG (@init nat ΣG Cm) pre = Some g0.
Proof. vr. Qed.
Lemma full_ok : runG g0 full = Some s1.
Proof. vr. Qed.

Lemma pinv_g0 : PInv Nat.eq_dec ΣG progG g0.
Proof.
  apply (run_inv _ (fun g g' ℓ Hr P H =>
           pinv_step Nat.eq_dec ΣG progG rankG Hrank_G total_G
             (wb_all _ (ch_wb _ _ HV)) (ui_all _ (ch_ui _ _ HV)) (ti_all _ (ch_ti _ _ HV))
             (fun k a b ta tb g Cab Ht Hy x Hx =>
                ch_ri _ _ HV a b ta tb g (HG_G k a b Cab) Ht Hy x
                  (ServiceSeq.after_mono _ _ (fun b' => HG_G k a b') a ta x Hx))
             (fun k a b ta tb Cab Ht => ch_com _ _ HV a b ta tb (HG_G k a b Cab) Ht)
             g g' ℓ Hr P H) pre _ _ pre_ok); [noreact | exact (pinv_init Nat.eq_dec ΣG progG)].
Qed.

Lemma cinv_g0 : RCInv Nat.eq_dec ΣG progG 2 g0.
Proof.
  apply (run_inv _ (fun g g' ℓ Hr C H => rcinv_step Nat.eq_dec ΣG progG 2 HK_G nospawn_G total_G g g' ℓ Hr C H)
           pre _ _ pre_ok); [noreact|].
  pose proof (cinv_init Nat.eq_dec ΣG progG) as C0.
  split; [exact (tinv_init Nat.eq_dec ΣG progG 2) | exact (c_pi _ _ _ _ C0) | exact (c_ns _ _ _ _ C0)].
Qed.

Lemma wf_s1 : WF Nat.eq_dec ΣG progG s1.
Proof.
  apply (t_wf Nat.eq_dec ΣG progG 2).
  apply (run_inv _ (fun g g' ℓ _ T H => tinv_step Nat.eq_dec ΣG progG 2 HK_G g g' ℓ T H) full _ _ full_ok);
    [noreact | exact (rc_t _ _ _ _ _ cinv_g0)].
Qed.

Lemma wf_r6 : WF Nat.eq_dec ΣG progG r6.
Proof.
  apply (t_wf Nat.eq_dec ΣG progG 2).
  exact (proj1 (ext_tinv_run Nat.eq_dec ΣG progG dropG dropG_deps dropG_provs dropG_body 2 HK_G
                  false _ _ _ _ (rc_t _ _ _ _ _ cinv_g0) (phi_init _ _ _ _) gone_run)).
Qed.

Theorem gone_instance k b1 b2 : binds ΣG r6 k = Some b1 -> binds ΣG s1 k = Some b2 ->
  Permutation (published Nat.eq_dec nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec pubn prion r6 k (pid ΣG b1)) (bst ΣG b2).
Proof.
  intros H1 H2.
  refine (proj1 (contrib_rewind_published Nat.eq_dec nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec pubn prion
           progG dropG dropG_deps dropG_provs dropG_body rankG Hrank_G nospawn_G total_G HG_G
           g0 r6 s1 ph2 k b1 b2 pinv_g0 (rc_ns _ _ _ _ _ cinv_g0) gone_run r6_stalled full_run _ _ _ H1 H2)).
  - apply (ReactRace.quietb_ok Nat.eq_dec ΣG progG _ wf_s1); vr.
  - apply (ReactRace.nofailb_ok Nat.eq_dec ΣG progG _ wf_r6); vr.
  - apply (ReactRace.nofailb_ok Nat.eq_dec ΣG progG _ wf_s1); vr.
Qed.
