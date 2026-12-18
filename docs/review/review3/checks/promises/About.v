(* Statements and assumptions of the main theorems of Explain.v and ExplainEx.v.
   coqc -Q theories Cordis docs/review/review3/checks/promises/About.v *)
From Cordis Require Import Explain.
From Cordis Require Examples.ExplainEx.
About no_silent_failure.
About explain_sound.
About no_silent_failure_root.
About root_stays.
About root_predict.
About recover_auto.
About failed_stays.
Print Assumptions no_silent_failure_root.
Print Assumptions root_predict.
Print Assumptions recover_auto.
Print Assumptions failed_stays.
Print Assumptions Examples.ExplainEx.why_b.
Print Assumptions Examples.ExplainEx.b_recovers.
