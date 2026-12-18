From CordisErr Require Import Reconfigure SubstFailConf DynamicF LiveCell HandleScope AsyncAcquire SubstVF SubstQueue SubstAsync SubstOptionalVF FailExamples.
About Reconfigure.reconfigure_agree.
Print Assumptions Reconfigure.reconfigure_agree.
Print Assumptions Reconfigure.unfold_agree.
About SubstFailConf.vconfluence_failures_subst.
Print Assumptions SubstFailConf.vconfluence_failures_subst.
Print Assumptions DynamicF.vback_to_old.
Print Assumptions SubstVF.vsubst_skip_quiet.
Print Assumptions SubstQueue.qsubst_skip_quiet.
Print Assumptions SubstAsync.asubst_skip_quiet.
Print Assumptions SubstOptionalVF.ovsubst_back.
Print Assumptions LiveCell.write_view_run.
Print Assumptions HandleScope.child_keeps_handle.
Print Assumptions AsyncAcquire.rquiet_settled.
Print Assumptions FailExamples.SpawnFail.spawn_fail_agree.
Print Assumptions FailExamples.ReadFail.read_fails_every_schedule.
(* reconfigure with arbitrary chg/rep: chg := true everywhere, rep arbitrary; rep_same vacuous *)
Section T.
Context {K : Type} (Kd : forall x y : K, {x = y} + {x <> y}) (Σ : Cordis.Service.Service) {C : Type} (prog : C -> Cordis.Calculus.Component Σ) (rep : C -> C).
Lemma rep_same_vacuous : forall c, (fun _ : C => true) c = false -> rep c = c.
Proof. intros c H; discriminate. Qed.
Check (Reconfigure.reconfigure_agree Kd Σ prog (fun _ => true) rep rep_same_vacuous).
End T.
