(* Signatures and axioms of the main theorems of Ext/Escalate.v, Ext/EscalateEx.v, Ext/Persist.v. *)
From Cordis Require Import Ext.Escalate Ext.EscalateEx Ext.Persist Ext.Reload.
About esc_agree.
About esc_same_gives.
About otp_no_fail.
About otp_give.
About upgrade_decompose.
About pupgrade_valid.
About persist_cold.
About persist_agree.
About update_agree.
Print Assumptions esc_agree.
Print Assumptions esc_static.
Print Assumptions esc_same_gives.
Print Assumptions otp_no_fail.
Print Assumptions erun_budget.
Print Assumptions Retries.retries_invisible.
Print Assumptions Child.child_escalates.
Print Assumptions Schedule.gives_depend_on_schedule.
Print Assumptions upgrade_decompose.
Print Assumptions upgrade_atomic_noop.
Print Assumptions decompose_rejected.
Print Assumptions pupgrade_valid.
Print Assumptions persist_static.
Print Assumptions persist_cold.
Print Assumptions persist_agree.
Print Assumptions persist_recovery.
Print Assumptions PersistEx.ex_rollback.
Print Assumptions PersistEx.ex_stale.
