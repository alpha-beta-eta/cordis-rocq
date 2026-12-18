(* Types of Recovery.v theorems, new (Cordis) and pre-d62dc98 (Old = old/Recovery.v, from git show 09e32da~6).
   The two halves of the output agree up to the module prefix and line breaks (checked by diff).
   Reproduce from repo root:
     coqc -Q theories Cordis -R docs/review/review3/checks/recovery/old Old docs/review/review3/checks/recovery/old/Recovery.v
     coqc -Q theories Cordis -R docs/review/review3/checks/recovery/old Old docs/review/review3/checks/recovery/Sig.v *)
From Cordis Require Recovery.
From Old Require Recovery.
Set Printing Width 1000.
Check @Cordis.Recovery.recovery_from_init.
Check @Cordis.Recovery.recovery_exact.
Check @Cordis.Recovery.recovery.
Check @Cordis.Recovery.R_step.
Check @Cordis.Recovery.R_step_ok.
Check @Cordis.Recovery.R_load.
Check @Cordis.Recovery.R_undo.
Check @Cordis.Recovery.shift_ok_hind.
Check @Cordis.Recovery.comm_ok_hind.
Check @Cordis.Recovery.no_pending_inactive.
Check @Old.Recovery.recovery_from_init.
Check @Old.Recovery.recovery_exact.
Check @Old.Recovery.recovery.
Check @Old.Recovery.R_step.
Check @Old.Recovery.R_step_ok.
Check @Old.Recovery.R_load.
Check @Old.Recovery.R_undo.
Check @Old.Recovery.shift_ok_hind.
Check @Old.Recovery.comm_ok_hind.
Check @Old.Recovery.no_pending_inactive.
Check @Cordis.Recovery.R_step_at.
Print Assumptions Cordis.Recovery.recovery_from_init.
