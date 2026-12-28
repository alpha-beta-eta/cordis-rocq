(** * Frames and [resume] on the rewind of RewindEx (Ext/RewindFramesResume.v)

    The run starts from [init], inserts the three fibers and loads them
    ([RewindEx.pre], inserts included), then [D] leaves and undoes its
    registration on key 1 ([fr_done], state [r2]). There the premises of
    [run_frame_done] hold, and the program both sides give is [P3]
    ([frame_done_ex]); [RewindResume.ri_done_computed] applies too
    ([computed_done_ex]).

    It goes on: [D] resumes at [P3] without key 1, gives up waiting, and
    undoes the registration on key 0 ([fr_deeper]). There the premises of
    [run_frame_deeper] and [ri_deeper_computed] hold with key 0 dropped as
    well, no frame is left, and the program is the whole body
    ([frame_deeper_ex], [computed_deeper_ex]). *)

From Stdlib Require Import List PeanoNat Bool.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Registry.
From Cordis Require Import Recovery Progress Confluence StateInv Episode StateConf Compose.
From Cordis Require Import Ext.Rewind Ext.RewindResume Ext.RewindFrames Ext.RewindFramesResume Examples.RewindEx.
Import ListNotations.

Local Ltac vr := vm_compute; reflexivity.
Local Notation init0 := (@init nat ΣR Cm).
Local Notation run0 := (fun _ : nat => @PRun nat Cm).
Local Notation FR := (FRun Nat.eq_dec ΣR progR dropR).
Local Notation NR := (NRun Nat.eq_dec ΣR progR dropR).
Local Notation mv := (frs_move ΣR).
Local Notation res := (resume Nat.eq_dec ΣR progR).

(** ** The table *)
Definition fr0 := mv_run Nat.eq_dec ΣR progR init0 pre (@frs0 nat ΣR Cm).
Definition fr2 := mv r1 r2 (mv g0 r1 fr0).

(* [pre_ok] states this with [runR]; the kernel does not convert the two
   quickly. *)
Lemma pre_ok' : run_labels Nat.eq_dec ΣR progR init0 pre = Some g0.
Proof. vr. Qed.

Lemma fr_done : FR init0 run0 (@frs0 nat ΣR Cm) r2 ph2 fr2.
Proof.
  unfold fr2, fr0.
  eapply frun_app; [apply (core_frun Nat.eq_dec ΣR progR dropR pre init0 g0)|].
  - intros n i H; cbn in H; repeat destruct H as [H|H]; try discriminate; exact H.
  - exact pre_ok'.
  - eapply fr_cons; [apply ns_ext; exact st1|].
    eapply fr_cons; [apply ns_ext; exact st2|].
    apply fr_nil.
Qed.

(** [D] resumed without key 1, gave up, and undid the item on key 0. *)
Definition rd := Eval vm_compute in get (stepR lp_ra (LUndo 2)).
Definition fd := Eval vm_compute in fib rd 2.
Definition frd := mv lp_ra rd (mv r3 lp_ra (mv r2 r3 fr2)).

Lemma st_undo0 : EStep Nat.eq_dec ΣR progR dropR false lp_ra lp_pha rd lp_pha.
Proof. apply (es_undo Nat.eq_dec ΣR progR dropR false lp_ra lp_pha 2 rd); [right; exists (D true true); reflexivity | vr]. Qed.

Lemma fr_deeper : FR init0 run0 (@frs0 nat ΣR Cm) rd lp_pha frd.
Proof.
  unfold frd.
  eapply frun_app; [exact fr_done|].
  eapply fr_cons; [apply ns_ext; exact st3|].
  eapply fr_cons; [apply ns_ext; exact lp_give|].
  eapply fr_cons; [apply ns_ext; exact st_undo0|].
  apply fr_nil.
Qed.

(** What the two tables hold. *)
Example fr2_at : map (at_ ΣR) (fr2 2) = [dbody].
Proof. vr. Qed.
Example frd_nil : frd 2 = [].
Proof. vr. Qed.

(** ** The premises at the two states *)
Lemma f2_at : fibers ΣR r2 2 = Some f2. Proof. vr. Qed.
Lemma fd_at : fibers ΣR rd 2 = Some fd. Proof. vr. Qed.
Lemma f2_life : life ΣR f2 = Unloading ΣR (acc_of ΣR (life ΣR f2)) (view_of ΣR (life ΣR f2)) None.
Proof. vr. Qed.
Lemma fd_life : life ΣR fd = Unloading ΣR [] (view_of ΣR (life ΣR fd)) None.
Proof. vr. Qed.
Lemma f2_kept : Kept Nat.eq_dec ΣR [1] (acc_of ΣR (life ΣR f2)).
Proof. intros u Hu; vm_compute in Hu; destruct Hu as [<-|[]]; eexists _, _, _, _; split; reflexivity. Qed.
Lemma fd_kept : Kept Nat.eq_dec ΣR [0] [].
Proof. intros u []. Qed.

(** The hypotheses on the operations, as in [RewindEx.pinv_g0]. *)
Local Ltac hyps :=
  first [exact dropR_deps | exact dropR_provs | exact dropR_body | exact Hrank_R | exact total_R
        | exact (wb_all _ (ch_wb _ _ HR)) | exact (ui_all _ (ch_ui _ _ HR)) | exact (ti_all _ (ch_ti _ _ HR))
        | exact (fun k a b ta tb g Cab Ht Hy x Hx =>
                ch_ri _ _ HR a b ta tb g (HG_R k a b Cab) Ht Hy x
                  (ServiceSeq.after_mono _ _ (fun b' => HG_R k a b') a ta x Hx))
        | exact (fun k a b ta tb Cab Ht => ch_com _ _ HR a b ta tb (HG_R k a b Cab) Ht)].

(** ** [es_done] *)
Example frame_done_ex : exists P,
  focus ΣR (body ΣR (progR (comp ΣR f2))) (fr2 2) = Some P /\
  res r2 (dropR (comp ΣR f2) [1]) (wdrop Nat.eq_dec [1] (view_of ΣR (life ΣR f2))) (acc_of ΣR (life ΣR f2)) = Some P.
Proof.
  refine (run_frame_done Nat.eq_dec ΣR progR _ dropR _ _ _ rankR _ _ _ _ _ _
            r2 ph2 fr2 2 f2 [1] _ _ fr_done f2_at eq_refl f2_life f2_kept); hyps.
Qed.

Example frame_done_P3 :
  focus ΣR (body ΣR (progR (comp ΣR f2))) (fr2 2) = Some P3 /\
  res r2 (dropR (comp ΣR f2) [1]) (wdrop Nat.eq_dec [1] (view_of ΣR (life ΣR f2))) (acc_of ΣR (life ΣR f2)) = Some P3.
Proof. vm_compute; split; reflexivity. Qed.

(** ** [es_deeper] *)
Example frame_deeper_ex : exists P,
  focus ΣR (body ΣR (progR (D true true))) (frd 2) = Some P /\
  res rd (dropR (D true true) ([1] ++ [0])) (wdrop Nat.eq_dec [0] (view_of ΣR (life ΣR fd))) [] = Some P.
Proof.
  refine (run_frame_deeper Nat.eq_dec ΣR progR _ dropR _ _ _ rankR _ _ _ _ _ _
            rd lp_pha frd 2 fd (D true true) [1] [0] _ _ None fr_deeper fd_at eq_refl eq_refl fd_life fd_kept); hyps.
Qed.

Example frame_deeper_body :
  focus ΣR (body ΣR (progR (D true true))) (frd 2) = Some dbody /\
  res rd (dropR (D true true) ([1] ++ [0])) (wdrop Nat.eq_dec [0] (view_of ΣR (life ΣR fd))) [] = Some dbody.
Proof. vm_compute; split; reflexivity. Qed.

(** ** The steps with the computed resume point, from [init] *)
Lemma frun_nrun γ ph fr γ' ph' fr' : FR γ ph fr γ' ph' fr' -> NR γ ph γ' ph'.
Proof. induction 1; econstructor; eassumption. Qed.

Example computed_done_ex : exists P g,
  res r2 (dropR (comp ΣR f2) [1]) (wdrop Nat.eq_dec [1] (view_of ΣR (life ΣR f2))) (acc_of ΣR (life ΣR f2)) = Some P /\
  EStep Nat.eq_dec ΣR progR dropR false r2 ph2 g (phset ph2 2 (PWait (comp ΣR f2) [1])).
Proof.
  edestruct (ri_done_computed Nat.eq_dec ΣR progR dropR) with (rank := rankR) (γ := r2) (ph := ph2) (n := 2)
    (f := f2) (ks := [1]) as (P & H1 & H2);
    [.. | exact (frun_nrun _ _ _ _ _ _ fr_done) | exact f2_at | reflexivity | exact f2_life | exact f2_kept |]; try hyps.
  exists P; eexists; split; [exact H1 | exact H2].
Qed.

Example computed_deeper_ex : exists P g,
  res rd (dropR (D true true) ([1] ++ [0])) (wdrop Nat.eq_dec [0] (view_of ΣR (life ΣR fd))) [] = Some P /\
  EStep Nat.eq_dec ΣR progR dropR false rd lp_pha g (phset lp_pha 2 (PWait (D true true) ([1] ++ [0]))).
Proof.
  edestruct (ri_deeper_computed Nat.eq_dec ΣR progR dropR) with (rank := rankR) (γ := rd) (ph := lp_pha) (n := 2)
    (f := fd) (c := D true true) (ks := [1]) (ks' := [0]) as (P & H1 & H2);
    [.. | exact (frun_nrun _ _ _ _ _ _ fr_deeper) | exact fd_at | reflexivity | reflexivity | exact fd_life | exact fd_kept
     | discriminate | intros k [<-|[]]; split; [left|]; reflexivity |]; try hyps.
  exists P; eexists; split; [exact H1 | exact H2].
Qed.
