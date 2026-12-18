From Stdlib Require Import List.
From Cordis Require Import Prelude Service Calculus Glitch GlitchFresh ReachTwice.
Import ListNotations.
Eval vm_compute in (target ΣT progT g2 4).
Eval vm_compute in (match stepT g2 (LBegin 4) with Some _ => true | None => false end).
Eval vm_compute in (binds ΣT g2 1).
Eval vm_compute in (target ΣT progT g2 1).
