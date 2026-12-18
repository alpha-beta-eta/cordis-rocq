(* Statements and assumptions of Takeover.v.
   cd keys && coqc -Q ../theories Cordis -Q theories CordisKeys -Q ../errors/theories CordisErr ../docs/review/review3/checks/promises/TakeoverAbout.v *)
From CordisKeys Require Import Scoped ScopedProgress Takeover.
About takeover.
About takeover_tied.
About quiet_takeover.
About root_persists.
About winner_gone.
Print ScopedProgress.kquiet.
Print Scoped.candidate.
Print Scoped.select.
Print Assumptions takeover.
Print Assumptions takeover_tied.
Print Assumptions TakeoverEx.ex_takeover.
Print Assumptions TakeoverEx.ex_winner_gone.
