(** * The saved resume point on the rewind of RewindEx (Ext/RewindSaved.v)

    [D] is loaded at [g0], with two frames, and stands at [PDone]. It then
    leaves and is rewound as in [RewindFramesResumeEx]. The nodes saved at
    [g0] give both resume points, without looking at the frames left: the
    second node ([P3]) with one item kept, the first (the whole body) with
    none. The second is reached by rewinding deeper, with the same saved
    nodes. [saved_forest_ex]: the first, read off a forest of two nodes
    whose first is kept. *)

From Stdlib Require Import List PeanoNat Bool.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Registry.
From Cordis Require Import Recovery Progress Confluence StateInv Episode StateConf Compose.
From Cordis Require Import Ext.Rewind Ext.RewindResume Ext.RewindFrames Ext.RewindFramesResume Ext.ForestResume Ext.RewindSaved.
From Cordis Require Import Examples.RewindEx Examples.RewindFramesResumeEx.
Import ListNotations.

Local Ltac vr := vm_compute; reflexivity.
Local Notation AR := (ARun Nat.eq_dec ΣR progR dropR 2).
Local Notation run0 := (fun _ : nat => @PRun nat Cm).
Local Notation res := (resume Nat.eq_dec ΣR progR).
Local Notation saved := (saved_at ΣR (fr0 2) PDone).

Definition f0 := Eval vm_compute in fib g0 2.
Lemma f0_at : fibers ΣR g0 2 = Some f0. Proof. vr. Qed.
Lemma f0_stands : stands ΣR (life ΣR f0) PDone. Proof. vr. Qed.

Lemma run_g0 : FRun Nat.eq_dec ΣR progR dropR (@init nat ΣR Cm) run0 (@frs0 nat ΣR Cm) g0 run0 fr0.
Proof.
  apply (core_frun Nat.eq_dec ΣR progR dropR pre (@init nat ΣR Cm) g0); [|exact pre_ok'].
  intros n i H; cbn in H; repeat destruct H as [H|H]; try discriminate; exact H.
Qed.

Lemma away_done : AR g0 run0 fr0 r2 ph2 fr2.
Proof.
  unfold fr2; eapply ar_cons; [apply ns_ext; exact st1 | discriminate |].
  eapply ar_cons; [apply ns_ext; exact st2 | discriminate |]; apply ar_nil.
Qed.

Lemma away_deeper : AR g0 run0 fr0 rd lp_pha frd.
Proof.
  unfold frd, fr2; eapply ar_cons; [apply ns_ext; exact st1 | discriminate |].
  eapply ar_cons; [apply ns_ext; exact st2 | discriminate |].
  eapply ar_cons; [apply ns_ext; exact st3 | discriminate |].
  eapply ar_cons; [apply ns_ext; exact lp_give | discriminate |].
  eapply ar_cons; [apply ns_ext; exact st_undo0 | discriminate |]; apply ar_nil.
Qed.

(** The hypotheses on the operations, as in [RewindEx.pinv_g0]. *)
Local Ltac hyps :=
  first [exact dropR_deps | exact dropR_provs | exact dropR_body | exact Hrank_R | exact total_R
        | exact (wb_all _ (ch_wb _ _ HR)) | exact (ui_all _ (ch_ui _ _ HR)) | exact (ti_all _ (ch_ti _ _ HR))
        | exact (fun k a b ta tb g Cab Ht Hy x Hx =>
                ch_ri _ _ HR a b ta tb g (HG_R k a b Cab) Ht Hy x
                  (ServiceSeq.after_mono _ _ (fun b' => HG_R k a b') a ta x Hx))
        | exact (fun k a b ta tb Cab Ht => ch_com _ _ HR a b ta tb (HG_R k a b Cab) Ht)].

Example saved_nodes : saved 0 = dbody /\ saved 1 = P3 /\ saved 2 = PDone.
Proof. vm_compute; repeat split. Qed.

Example saved_done_ex :
  res r2 (dropR (comp ΣR f2) [1]) (wdrop Nat.eq_dec [1] (view_of ΣR (life ΣR f2))) (acc_of ΣR (life ΣR f2)) = Some (saved 1).
Proof.
  refine (run_saved_done Nat.eq_dec ΣR progR _ dropR _ _ _ rankR _ _ _ _ _ _ 2 g0 run0 fr0 f0 PDone
            r2 ph2 fr2 f2 [1] _ _ run_g0 f0_at f0_stands away_done f2_at eq_refl f2_life f2_kept); hyps.
Qed.

Example saved_deeper_ex :
  res rd (dropR (D true true) ([1] ++ [0])) (wdrop Nat.eq_dec [0] (view_of ΣR (life ΣR fd))) [] = Some (saved 0).
Proof.
  refine (run_saved_deeper Nat.eq_dec ΣR progR _ dropR _ _ _ rankR _ _ _ _ _ _ 2 g0 run0 fr0 f0 PDone
            rd lp_pha frd fd (D true true) [1] [0] _ _ None run_g0 f0_at f0_stands away_deeper
            fd_at eq_refl eq_refl fd_life fd_kept); hyps.
Qed.

(** ** Read off a forest: the node of key 0 is kept, the one of key 1 not *)
Definition itm (t : EF.Tree (E := @Undo nat ΣR)) : @Undo nat ΣR := EF.root t.
Definition u0 : @Undo nat ΣR := Eval vm_compute in hd (USpawn ΣR 0) (acc_of ΣR (life ΣR f2)).
Definition u1 : @Undo nat ΣR := Eval vm_compute in hd (USpawn ΣR 0) (acc_of ΣR (life ΣR f0)).
Definition forest := [EF.Node u0 []; EF.Node u1 [EF.Node u1 []]].

Example forest_f0 : acc_of ΣR (life ΣR f0) = EF.acc_of itm forest.
Proof. vr. Qed.

Example saved_forest_ex :
  res r2 (dropR (comp ΣR f2) [1]) (wdrop Nat.eq_dec [1] (view_of ΣR (life ΣR f2))) (EF.acc_of itm (firstn 1 forest)) = Some (saved 1).
Proof.
  destruct (frun_init Nat.eq_dec ΣR progR) with (drop := dropR) (rank := rankR) (γ := g0) (ph := run0) (fr := fr0) as [I F];
    [.. | exact run_g0 |]; try hyps.
  refine (forest_saved_done Nat.eq_dec ΣR progR _ dropR _ _ _ rankR _ _ _ _ _ _ itm 2 g0 run0 fr0 f0 PDone
            r2 ph2 fr2 f2 [1] _ forest 1 I F f0_at f0_stands away_done f2_at eq_refl (le_S _ _ (le_n _)) f2_life f2_kept); hyps.
Qed.
