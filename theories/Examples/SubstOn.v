(** * Substitutability on the listener service (docs/properties/PROPERTIES.md, P1)

    Listener lists are compared up to permutation ([Listeners]): the startup
    model leaves dispatch out, so the order of registrations is not
    observable. Then appending a callback ([LOn], Cordis' [push]) and
    prepending it ([LPrepend], [unshift]; upstream 8dece7f packages/core/src/events.ts:329,
    dsh 9e7a095 vendor/cordis/src/events.ts:319) are related operations
    ([on_prepend_opr]), and a component whose program appends everywhere may
    be replaced by the one that prepends everywhere ([prepend_all]):
    every execution of the two catalogs runs in lockstep ([subst_prepend]). *)

From Stdlib Require Import List Permutation.
From Cordis Require Import Prelude Service Calculus Subst Listeners.
Import ListNotations.

Section SubstOn.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Cb : Type) (cb_eq_dec : forall x y : Cb, {x = y} + {x <> y}).
  Context {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).

  Local Notation L := (Listeners Cb cb_eq_dec).
  Local Notation Prog := (@Prog K L C).
  Local Notation Component := (@Component K L C).

  Local Notation RK := (fun _ : K => @st_eq L).
  Local Notation OK := (fun _ : K => @eq (Out L)).

  Lemma on_prepend_opr k cb : OpR L RK OK k (LOn Cb cb) (LPrepend Cb cb).
  Proof.
    intros t s1 s2 Hs; cbn in Hs |- *.
    split; [|split; [|reflexivity]].
    - transitivity (cb :: s1); [symmetry; apply Permutation_cons_append | apply perm_skip, Hs].
    - intros u1 u2 Hu; exact (rf_respects Cb cb_eq_dec cb u1 u2 Hu).
  Qed.

  Fixpoint prepend_all (P : Prog) : Prog :=
    match P with
    | POp k (LOn _ cb) κ => @POp K L C k (LPrepend Cb cb) (fun o => prepend_all (κ o))
    | POp k a κ => @POp K L C k a (fun o => prepend_all (κ o))
    | PProvide k s P' => PProvide k s (prepend_all P')
    | PSpawn c P' => PSpawn c (prepend_all P')
    | PDone => PDone
    | PFail => PFail
    end.

  Lemma prepend_all_rel P : ProgR L RK OK P (prepend_all P).
  Proof.
    induction P as [| |k a κ IH|k s P IH|c P IH]; cbn.
    - constructor.
    - constructor.
    - destruct a as [cb|cb]; constructor; auto.
      + apply on_prepend_opr.
      + intros o1 o2 <-; apply IH.
      + exact (wb_opr (listeners_well_behaved Cb cb_eq_dec) k (LPrepend Cb cb)).
      + intros o1 o2 <-; apply IH.
    - constructor; [reflexivity | exact IH].
    - constructor; exact IH.
  Qed.

  Theorem subst_prepend (prog : C -> Component) c0 :
    let c' := mkComponent (deps L (prog c0)) (provs L (prog c0))
                          (prepend_all (body L (prog c0))) (reacts L (prog c0)) in
    let prog' := fun c => if C_eq_dec c c0 then c' else prog c in
    forall ls, optR (Rel L RK OK)
                 (run_labels K_eq_dec L prog (@init K L C) ls)
                 (run_labels K_eq_dec L prog' (@init K L C) ls).
  Proof.
    intros c' prog'.
    apply (subst_one_wb K_eq_dec L C_eq_dec prog c0 c' (fun _ _ a _ t => listeners_well_behaved Cb cb_eq_dec a t)).
    repeat split; cbn; [reflexivity..|]; apply prepend_all_rel.
  Qed.
End SubstOn.
