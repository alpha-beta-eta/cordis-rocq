(** * A rewind that keeps an operation (Ext/Rewind.v)

    Keys 0 and 1 hold registries, provided by [A] and [B]. Component
    [D true true] declares both and registers 7 ↦ 42 on key 0, then
    8 ↦ 43 on key 1. [D b0 b1] is the same component with key 0 (when
    [b0] is false) or key 1 (when [b1] is false) dropped from its
    declared keys; [drop] maps a component and a set of keys to it.

    [g0]: all three loaded and Active, then [B] forced to restart. From
    [g0] the extended run [rew_run] rewinds [D] past its operation on key
    1 only: it keeps the registration on key 0 (so the kept part is not
    empty, the case tla/Rewind.tla checks with [NeverKeeps]), waits while
    [B] reloads, resumes, and registers on key 1 again. The core run
    [full_run] instead unloads [D] completely and reloads it.

    [rewind_instance]: every hypothesis of [Rewind.rewind_confluence_hyps]
    holds for this table, so the two runs end with the same control state
    and related registries; [both_end] reads the final registries.

    [rewind_loop_gone]: from [r3], [es_give] followed by [es_deeper] with
    no new keys used to come back to the same state and phases, a cycle
    without progress. [es_deeper] now has to drop a key the fiber still
    declares (as TLA's [Deeper] needs [Changed # {}]), and that step is no
    longer an extended step.

    [keyfree_instance] (Ext/RewindKeyFree.v): read key 0 as the world key
    a resource is acquired on ([A] never changes while [D] rewinds), the
    item [es_done] keeps at [r2] is a resource acquisition, rt.js's
    [keptBy] holds for it, and [rewind_instance] is the rewind that keeps
    a resource and redoes what follows the changed key. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering Recovery
  Progress Termination Confluence StateInv Episode StateConf Compose Registry RegistryConf.
From Cordis Require Counterexamples.ReactRace.
From Cordis Require Import Ext.Rewind Ext.RewindTerm Ext.RewindKeyFree.
Import ListNotations.

Definition ΣR : Service := Registry nat nat Nat.eq_dec.
Inductive Cm := A | B | D (b0 b1 : bool).

Definition empty_reg : St ΣR := fun _ => None.
Definition dbody : @Prog nat ΣR Cm :=
  @POp nat ΣR Cm 0 (Register nat nat 7 42) (fun _ => @POp nat ΣR Cm 1 (Register nat nat 8 43) (fun _ => PDone)).

Definition progR (c : Cm) : @Component nat ΣR Cm :=
  match c with
  | A => mkComponent [] [0] (@PProvide nat ΣR Cm 0 empty_reg PDone) []
  | B => mkComponent [] [1] (@PProvide nat ΣR Cm 1 empty_reg PDone) []
  | D b0 b1 => mkComponent ((if b0 then [0] else []) ++ (if b1 then [1] else [])) [] dbody []
  end.

Definition dropR (c : Cm) (ks : list nat) : Cm :=
  match c with
  | D b0 b1 => D (b0 && negb (kmem Nat.eq_dec 0 ks)) (b1 && negb (kmem Nat.eq_dec 1 ks))
  | c => c
  end.

Lemma dropR_deps c ks : deps ΣR (progR (dropR c ks)) = kdrop Nat.eq_dec ks (deps ΣR (progR c)).
Proof.
  destruct c as [| |[] []]; cbn; try reflexivity;
    unfold kdrop; cbn; destruct (kmem Nat.eq_dec 0 ks), (kmem Nat.eq_dec 1 ks); reflexivity.
Qed.

Lemma dropR_provs c ks : provs ΣR (progR (dropR c ks)) = provs ΣR (progR c).
Proof. destruct c; reflexivity. Qed.

Lemma dropR_body c ks : body ΣR (progR (dropR c ks)) = body ΣR (progR c).
Proof. destruct c; reflexivity. Qed.

Definition get (o : option (@State nat ΣR Cm)) : @State nat ΣR Cm :=
  match o with Some g => g | None => @init nat ΣR Cm end.
Definition stepR := step Nat.eq_dec ΣR progR.
Definition runR := run_labels Nat.eq_dec ΣR progR.

(** ** The start: all loaded, then [B] (fiber 1) forced to restart *)
Definition pre : list (@Label Cm) :=
  [OInsert A; OInsert B; OInsert (D true true);
   LBegin 0; LStep 0; LStep 0; LBegin 1; LStep 1; LStep 1;
   LBegin 2; LStep 2; LStep 2; LStep 2; ORestart 1].
Definition g0 := Eval vm_compute in get (runR (@init nat ΣR Cm) pre).

(** ** The rewinding run *)
Definition fib (g : @State nat ΣR Cm) (n : nat) : Fiber ΣR :=
  match fibers ΣR g n with Some f => f | None => mkFiber ΣR A None false (Inactive ΣR None) end.

Definition r1 := Eval vm_compute in get (stepR g0 (LLeave 2)).           (* D leaves: rewind on key 1 *)
Definition r2 := Eval vm_compute in get (stepR r1 (LUndo 2)).            (* undo the registration on key 1 *)
Definition f2 := Eval vm_compute in fib r2 2.
Definition P3 : @Prog nat ΣR Cm := @POp nat ΣR Cm 1 (Register nat nat 8 43) (fun _ => PDone).
Definition r3 := set_fiber ΣR r2 2
  (mkFiber ΣR (dropR (comp ΣR f2) [1]) (parent ΣR f2) (disposed ΣR f2)
     (Loading ΣR P3 (acc_of ΣR (life ΣR f2)) (wdrop Nat.eq_dec [1] (view_of ΣR (life ΣR f2))))).
Definition r4 := Eval vm_compute in get (stepR r3 (LUndo 1)).            (* B withdraws key 1: nobody resolves it now *)
Definition r5 := Eval vm_compute in get (stepR r4 (LUnloaded 1)).
Definition r6 := Eval vm_compute in get (stepR r5 (LBegin 1)).
Definition r7 := Eval vm_compute in get (stepR r6 (LStep 1)).            (* B provides key 1 again *)
Definition r8 := Eval vm_compute in get (stepR r7 (LStep 1)).
Definition f8 := Eval vm_compute in fib r8 2.
Definition t8 := Eval vm_compute in match resolve ΣR r8 [0; 1] with Some t => t | None => [] end.
Definition r9 := set_fiber ΣR r8 2
  (mkFiber ΣR (D true true) (parent ΣR f8) false
     (Loading ΣR P3 (acc_of ΣR (life ΣR f8)) t8)).
Definition r10 := Eval vm_compute in get (stepR r9 (LStep 2)).           (* D registers on key 1 again *)
Definition r11 := Eval vm_compute in get (stepR r10 (LStep 2)).


(** While [D] waits it still holds its registration on key 0. *)
Example kept_nonempty : exists k p t g, acc_of ΣR (life ΣR (fib r3 2)) = [UOp ΣR k p t g].
Proof. vm_compute; eauto. Qed.

Local Ltac vr := vm_compute; reflexivity.
Definition ph1 : @Ph nat Cm := @phset nat Cm (@phset nat Cm (@phset nat Cm (fun _ => PRun) 2 (PRew [1])) 2 (PWait (D true true) [1])) 2 PRun.
Local Notation ES := (EStep Nat.eq_dec ΣR progR dropR false).
Definition ph2 : @Ph nat Cm := @phset nat Cm (fun _ => PRun) 2 (PRew [1]).
Definition ph3 : @Ph nat Cm := @phset nat Cm ph2 2 (PWait (D true true) [1]).

Lemma st1 : ES g0 (fun _ => PRun) r1 ph2.
Proof.
  apply (es_rewind Nat.eq_dec ΣR progR dropR false g0 _ 2 (fib g0 2) [1] r1); try vr.
  - intros k Hk; vm_compute in Hk; destruct Hk.
  - intros m; vm_compute; intros [H|[H|[]]]; discriminate.
  - right; vr.
Qed.

Lemma st2 : ES r1 ph2 r2 ph2.
Proof. apply (es_undo Nat.eq_dec ΣR progR dropR false r1 ph2 2 r2); [left; exists [1]; reflexivity | vr]. Qed.

Lemma st3 : ES r2 ph2 r3 ph3.
Proof.
  apply (es_done Nat.eq_dec ΣR progR dropR false r2 ph2 2 f2 [1] (acc_of ΣR (life ΣR f2)) (view_of ΣR (life ΣR f2)) P3);
    try vr.
  - intros u Hu; vm_compute in Hu; destruct Hu as [<-|[]]; eexists _, _, _, _; split; reflexivity.
  - exists [@TOp nat ΣR Cm 0 (Register nat nat 7 42)]; split.
    + refine (tr_op Nat.eq_dec ΣR progR (dropR (comp ΣR f2) [1]) _ [] 0 (Register nat nat 7 42) (fun _ => P3)
                empty_reg empty_reg _ _ None (tr_nil Nat.eq_dec ΣR progR _ _) _ (rp_nil _) _); vr.
    + apply co_op; [constructor | vr | vr].
Qed.

Lemma st_run (g g' : @State nat ΣR Cm) ph n ℓ : ph n = PRun -> In ℓ (lifecycle_labels n) -> stepR g ℓ = Some g' -> ES g ph g' ph.
Proof. intros; eapply es_run; eauto. Qed.

Lemma st9 : ES r8 ph3 r9 ph1.
Proof.
  apply (es_resume Nat.eq_dec ΣR progR dropR false r8 ph3 2 f8 (D true true) [1] P3 (acc_of ΣR (life ΣR f8)) (view_of ΣR (life ΣR f8)) t8);
    vr.
Qed.

Lemma rew_run : ERun Nat.eq_dec ΣR progR dropR false g0 (fun _ => PRun) r11 ph1.
Proof.
  apply (er_cons _ _ _ _ _ _ _ _ _ _ _ st1).
  apply (er_cons _ _ _ _ _ _ _ _ _ _ _ st2).
  apply (er_cons _ _ _ _ _ _ _ _ _ _ _ st3).
  apply (er_cons _ _ _ _ _ _ _ _ _ _ _ (st_run r3 r4 ph3 1 (LUndo 1) eq_refl ltac:(cbn; tauto) ltac:(vr))).
  apply (er_cons _ _ _ _ _ _ _ _ _ _ _ (st_run r4 r5 ph3 1 (LUnloaded 1) eq_refl ltac:(cbn; tauto) ltac:(vr))).
  apply (er_cons _ _ _ _ _ _ _ _ _ _ _ (st_run r5 r6 ph3 1 (LBegin 1) eq_refl ltac:(cbn; tauto) ltac:(vr))).
  apply (er_cons _ _ _ _ _ _ _ _ _ _ _ (st_run r6 r7 ph3 1 (LStep 1) eq_refl ltac:(cbn; tauto) ltac:(vr))).
  apply (er_cons _ _ _ _ _ _ _ _ _ _ _ (st_run r7 r8 ph3 1 (LStep 1) eq_refl ltac:(cbn; tauto) ltac:(vr))).
  apply (er_cons _ _ _ _ _ _ _ _ _ _ _ st9).
  apply (er_cons _ _ _ _ _ _ _ _ _ _ _ (st_run r9 r10 ph1 2 (LStep 2) eq_refl ltac:(cbn; tauto) ltac:(vr))).
  apply (er_cons _ _ _ _ _ _ _ _ _ _ _ (st_run r10 r11 ph1 2 (LStep 2) eq_refl ltac:(cbn; tauto) ltac:(vr))).
  constructor.
Qed.

Lemma ph1_run : AllRun ph1.
Proof. intros m; unfold ph1, phset; destruct (Nat.eqb m 2); reflexivity. Qed.

(** ** The core run: [D] unloads completely and reloads *)
Definition full : list (@Label Cm) :=
  [LLeave 2; LUndo 2; LUndo 2; LUnloaded 2;
   LUndo 1; LUnloaded 1; LBegin 1; LStep 1; LStep 1;
   LBegin 2; LStep 2; LStep 2; LStep 2].
Definition s1 := Eval vm_compute in get (runR g0 full).

Fixpoint lrun_of (g : @State nat ΣR Cm) (ls : list (@Label Cm)) : Prop :=
  match ls with
  | [] => True
  | ℓ :: ls' => is_lifecycle ℓ /\ exists g', stepR g ℓ = Some g' /\ lrun_of g' ls'
  end.

Lemma lrun_of_ok g ls : lrun_of g ls -> runR g ls <> None ->
  LRun Nat.eq_dec ΣR progR g (get (runR g ls)).
Proof.
  revert g; induction ls as [|ℓ ls IH]; intros g H Hr; [constructor|].
  destruct H as [Hl (g' & Hs & H)].
  cbn in Hr |- *; unfold stepR in Hs; rewrite Hs in Hr |- *.
  eapply lr_cons; [exact Hl | exact Hs | exact (IH g' H Hr)].
Qed.

Lemma full_run : LRun Nat.eq_dec ΣR progR g0 s1.
Proof.
  assert (E : s1 = get (runR g0 full)) by vr; rewrite E.
  apply lrun_of_ok; [|vm_compute; discriminate]; unfold full.
  repeat match goal with
         | |- lrun_of _ [] => exact I
         | |- lrun_of _ (_ ?n :: _) =>
             split; [exists n; cbn; tauto | eexists; split; [vm_compute; reflexivity|]]
         end.
Qed.

(** ** The final registries *)
Definition regs (g : @State nat ΣR Cm) : option (option nat * option nat) :=
  match binds ΣR g 0, binds ΣR g 1 with
  | Some b0, Some b1 => Some (bst ΣR b0 7, bst ΣR b1 8)
  | _, _ => None
  end.

Example both_end : regs r11 = Some (Some 42, Some 43) /\ regs s1 = Some (Some 42, Some 43).
Proof. split; vm_compute; reflexivity. Qed.

(** ** Every hypothesis of the theorem holds for this table *)
Lemma HK_R : forall c, Bounded ΣR 2 (body ΣR (progR c)).
Proof.
  intros [| |b0 b1]; cbn.
  - constructor; constructor.
  - constructor; constructor.
  - constructor; intros o; constructor; intros o'; constructor.
Qed.

Definition rankR (c : Cm) : nat := match c with D _ _ => 1 | _ => 0 end.

Lemma nospawn_R : forall c c', ~ SpawnIn ΣR c' (body ΣR (progR c)).
Proof.
  intros [| |b0 b1] c' H; cbn in H;
    repeat match goal with H : SpawnIn _ _ _ |- _ => inversion H; subst; clear H end.
Qed.

Lemma Hrank_R : forall c c', Above ΣR progR c c' -> rankR c < rankR c'.
Proof.
  intros c c' [(k & Hp & Hd)|[Hs|Hr]].
  - destruct c as [| |b0 b1]; cbn in Hp; [| |destruct Hp];
      destruct c' as [| |b0 b1]; cbn in Hd; try destruct Hd; cbn; lia.
  - exfalso; exact (nospawn_R c c' Hs).
  - destruct c; cbn in Hr; destruct Hr.
Qed.

Lemma total_R : forall c k, In k (provs ΣR (progR c)) -> AllDoneProv ΣR k (body ΣR (progR c)).
Proof.
  intros [| |b0 b1] k Hk; cbn in Hk; [destruct Hk as [<-|[]] | destruct Hk as [<-|[]] | destruct Hk];
    cbn; apply adp_here.
Qed.

(** Every operation in the table is a registration, and registrations
    meet ([RegistryConf.reg_meet]). *)
Lemma opat_register c k a : OpAt ΣR k a (body ΣR (progR c)) -> exists x v, a = Register nat nat x v.
Proof.
  destruct c as [| |b0 b1]; cbn; intros H;
    repeat match goal with H : OpAt _ _ _ _ |- _ => inversion H; subst; clear H end; eauto.
Qed.

Lemma HG_R : forall k a b, Recovery.CoPair ΣR progR k a b -> reg_meet nat nat a b.
Proof.
  intros k a b (c & c' & Ha & Hb & _).
  destruct (opat_register c k a Ha) as (x & v & ->); destruct (opat_register c' k b Hb) as (y & u & ->).
  exact I.
Qed.

Local Notation OK := (Recovery.OpUsed ΣR progR).
Definition HR := registry_hyps nat nat Nat.eq_dec.

Lemma run_inv (P : @State nat ΣR Cm -> Prop) :
  (forall g g' ℓ, (forall n i, ℓ <> OReact n i) -> P g -> stepR g ℓ = Some g' -> P g') ->
  forall ls g g', runR g ls = Some g' -> Forall (fun ℓ => forall n i, ℓ <> OReact n i) ls -> P g -> P g'.
Proof.
  intros Hs ls; induction ls as [|ℓ ls IH]; intros g g' H F Pg; cbn in H.
  - injection H as <-; exact Pg.
  - inversion F as [|? ? Hℓ F']; subst.
    destruct (stepR g ℓ) as [g1|] eqn:E; [|unfold stepR in E; rewrite E in H; discriminate].
    unfold stepR in E; rewrite E in H; exact (IH g1 g' H F' (Hs g g1 ℓ Hℓ Pg E)).
Qed.

Local Ltac noreact := repeat constructor; intros ? ? ?; discriminate.

Lemma pre_ok : runR (@init nat ΣR Cm) pre = Some g0.
Proof. vr. Qed.
Lemma full_ok : runR g0 full = Some s1.
Proof. vr. Qed.

Lemma pinv_g0 : PInv Nat.eq_dec ΣR progR g0.
Proof.
  apply (run_inv _ (fun g g' ℓ Hr P H =>
           pinv_step Nat.eq_dec ΣR progR rankR Hrank_R total_R
             (wb_all _ (ch_wb _ _ HR)) (ui_all _ (ch_ui _ _ HR)) (ti_all _ (ch_ti _ _ HR))
             (fun k a b ta tb g Cab Ht Hy x Hx =>
                ch_ri _ _ HR a b ta tb g (HG_R k a b Cab) Ht Hy x
                  (ServiceSeq.after_mono _ _ (fun b' => HG_R k a b') a ta x Hx))
             (fun k a b ta tb Cab Ht => ch_com _ _ HR a b ta tb (HG_R k a b Cab) Ht)
             g g' ℓ Hr P H) pre _ _ pre_ok); [noreact | exact (pinv_init Nat.eq_dec ΣR progR)].
Qed.

Lemma cinv_g0 : RCInv Nat.eq_dec ΣR progR 2 g0.
Proof.
  apply (run_inv _ (fun g g' ℓ Hr C H => rcinv_step Nat.eq_dec ΣR progR 2 HK_R nospawn_R total_R g g' ℓ Hr C H)
           pre _ _ pre_ok); [noreact|].
  pose proof (cinv_init Nat.eq_dec ΣR progR) as C0.
  split; [exact (tinv_init Nat.eq_dec ΣR progR 2) | exact (c_pi _ _ _ _ C0) | exact (c_ns _ _ _ _ C0)].
Qed.

Lemma wf_s1 : WF Nat.eq_dec ΣR progR s1.
Proof.
  apply (t_wf Nat.eq_dec ΣR progR 2).
  apply (run_inv _ (fun g g' ℓ _ T H => tinv_step Nat.eq_dec ΣR progR 2 HK_R g g' ℓ T H) full _ _ full_ok);
    [noreact | exact (rc_t _ _ _ _ _ cinv_g0)].
Qed.

Lemma wf_r11 : WF Nat.eq_dec ΣR progR r11.
Proof.
  apply (t_wf Nat.eq_dec ΣR progR 2).
  exact (proj1 (ext_tinv_run Nat.eq_dec ΣR progR dropR dropR_deps dropR_provs dropR_body 2 HK_R
                  false _ _ _ _ (rc_t _ _ _ _ _ cinv_g0) (phi_init _ _ _ _) rew_run)).
Qed.

(** The two runs above satisfy every premise of [rewind_confluence_hyps]. *)
Theorem rewind_instance :
  (forall n, (exists f, fibers ΣR r11 n = Some f) <-> (exists f, fibers ΣR s1 n = Some f)) /\
  (forall n f1 f2, fibers ΣR r11 n = Some f1 -> fibers ΣR s1 n = Some f2 ->
     comp ΣR f1 = comp ΣR f2 /\ is_active ΣR (life ΣR f1) = is_active ΣR (life ΣR f2)) /\
  (forall k, option_map (owner ΣR) (binds ΣR r11 k) = option_map (owner ΣR) (binds ΣR s1 k)) /\
  (forall k b1 b2, binds ΣR r11 k = Some b1 -> binds ΣR s1 k = Some b2 -> bst ΣR b1 ≃ bst ΣR b2).
Proof.
  apply (rewind_confluence_hyps Nat.eq_dec ΣR progR dropR dropR_deps dropR_provs dropR_body
           (reg_meet nat nat) HR rankR Hrank_R nospawn_R total_R HG_R g0 r11 s1 ph1).
  - exact pinv_g0.
  - exact (rc_ns _ _ _ _ _ cinv_g0).
  - exact rew_run.
  - exact ph1_run.
  - exact full_run.
  - apply (ReactRace.quietb_ok Nat.eq_dec ΣR progR _ wf_r11); vr.
  - apply (ReactRace.quietb_ok Nat.eq_dec ΣR progR _ wf_s1); vr.
  - apply (ReactRace.nofailb_ok Nat.eq_dec ΣR progR _ wf_r11); vr.
  - apply (ReactRace.nofailb_ok Nat.eq_dec ΣR progR _ wf_s1); vr.
Qed.

(** Every extended run without orchestration from a state an extended
    run reaches from [g0] stops, and where it stops every fiber is back in
    [PRun] and the state is quiet ([RewindTerm.rewind_converges]); the
    hypotheses hold here, [Hrank_drop] included ([dropR] keeps [D] a
    [D]). *)
Lemma rank_dropR c ks : rankR (dropR c ks) = rankR c.
Proof. destruct c; reflexivity. Qed.

Local Notation ES0 := (EStep Nat.eq_dec ΣR progR dropR false).
Theorem rewind_instance_converges b γ ph :
  ERun Nat.eq_dec ΣR progR dropR b g0 (fun _ => PRun) γ ph ->
  (~ exists g : nat -> @State nat ΣR Cm * @Ph nat Cm, g 0 = (γ, ph) /\
       forall i, ES0 (fst (g i)) (snd (g i)) (fst (g (S i))) (snd (g (S i)))) /\
  ((forall γ' ph', ~ ES0 γ ph γ' ph') -> AllRun ph /\ quiet Nat.eq_dec ΣR progR γ).
Proof.
  exact (rewind_converges Nat.eq_dec ΣR progR dropR dropR_deps dropR_provs dropR_body
           rankR Hrank_R 1 ltac:(intros [| |]; cbn; lia) rank_dropR b g0 γ ph
           (rcinv_tw Nat.eq_dec ΣR progR 2 g0 cinv_g0)).
Qed.

(** ** The cycle without progress is gone (TLA [Deeper] needs [Changed # {}])

    From [r3] ([D] waiting as [D true false], phase [PWait (D true true) [1]]),
    [es_give] by [ORestart 2] is still a step. Before [es_deeper] required
    progress, [es_deeper] with [ks' = []] then came back to a state equal to
    [r3] field by field with the same phase map, a cycle the rules allowed
    forever. Now [es_deeper] must drop a key that [D true false] still
    declares, and that step is no longer an extended step. *)
Definition lp_f3 := Eval vm_compute in fib r3 2.
Definition lp_ra := set_life ΣR r3 2 lp_f3
  (Unloading ΣR (acc_of ΣR (life ΣR lp_f3)) (view_of ΣR (life ΣR lp_f3)) None).
Definition lp_pha : @Ph nat Cm := @phset nat Cm ph3 2 (PGive (D true true)).

Lemma lp_give : ES r3 ph3 lp_ra lp_pha.
Proof.
  apply (es_give Nat.eq_dec ΣR progR dropR false r3 ph3 2 (D true true) [1] lp_ra); [reflexivity|].
  left; vm_compute; reflexivity.
Qed.

Definition lp_fa := Eval vm_compute in fib lp_ra 2.
Definition lp_rb := set_fiber ΣR lp_ra 2
  (mkFiber ΣR (dropR (D true true) ([1] ++ [])) (parent ΣR lp_fa) (disposed ΣR lp_fa)
     (Loading ΣR P3 (acc_of ΣR (life ΣR lp_fa)) (wdrop Nat.eq_dec [] (view_of ΣR (life ΣR lp_fa))))).
Definition lp_phb : @Ph nat Cm := @phset nat Cm lp_pha 2 (PWait (D true true) ([1] ++ [])).

Theorem rewind_loop_gone : ~ ES lp_ra lp_pha lp_rb lp_phb.
Proof.
  intros H.
  assert (G : forall g ph g' ph', ES g ph g' ph' -> g = lp_ra -> ph = lp_pha -> ph' = lp_phb -> False);
    [|exact (G _ _ _ _ H eq_refl eq_refl eq_refl)].
  clear H; intros g ph g' ph' S; destruct S; intros E1 E2 E3; subst; try discriminate;
    pose proof (f_equal (fun p => p 2) E3) as E; cbn beta in E; unfold lp_phb, phset in E;
    rewrite ?Nat.eqb_refl in E.
  all: try (unfold lp_pha, ph3, ph2, phset in E; cbn in E; discriminate).
  all: try (destruct (Nat.eqb_spec 2 n) as [<-|]; unfold lp_pha, ph3, ph2, phset in E; cbn in E; discriminate).
  (* the step [es_deeper] *)
  destruct (Nat.eqb_spec 2 n) as [<-|]; [|unfold lp_pha, ph3, ph2, phset in E; cbn in E; discriminate].
  injection E as -> Eks.
  vm_compute in H; injection H as <-.
  destruct ks as [|k ks]; cbn in Eks.
  - subst ks'; vm_compute in H1; discriminate.
  - injection Eks as -> Eks; apply app_eq_nil in Eks as [_ ->]; contradiction.
Qed.

(** ** Read through rt.js: the kept item is a resource (Ext/RewindKeyFree.v) *)
Definition kept_entries : list (@REnt nat) := [mkREnt ERes false].

Lemma keyfree_instance : exists p t g w,
  life ΣR f2 = Unloading ΣR [UOp ΣR 0 p t g] w None /\
  Enc ΣR 0 kept_entries [UOp ΣR 0 p t g] /\
  keptBy Nat.eq_dec [1] kept_entries = true /\ kmem Nat.eq_dec 0 [1] = false /\
  Kept Nat.eq_dec ΣR [1] [UOp ΣR 0 p t g].
Proof.
  do 4 eexists; split; [vm_compute; reflexivity |].
  split; [exact (enc_cons ΣR 0 (mkREnt ERes false) _ [] [] (enc_res ΣR 0 _ _ _) (enc_nil ΣR 0)) |].
  split; [reflexivity |]; split; [reflexivity |].
  exact (rt_kept Nat.eq_dec ΣR 0 [1] kept_entries _ (enc_cons ΣR 0 (mkREnt ERes false) _ [] [] (enc_res ΣR 0 _ _ _) (enc_nil ΣR 0)) eq_refl eq_refl).
Qed.
