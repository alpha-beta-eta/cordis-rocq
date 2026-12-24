------------------------------ MODULE Rewind ------------------------------
(* Local rollback (docs/research/incremental.md topic B): when the providers of
   some of a fiber's keys change, the fiber undoes only back past its
   operations on those keys, waits for them to be visible again, and
   resumes its program from there, keeping the operations on the other keys.

   As the research note restricts it: only fibers that provide nothing may
   rewind, so no dependent ever sees a provider half torn down (difference
   g). A fiber may still reload in full (Divert, Leave): the choice is free,
   and the final state must not depend on it.

   Phases of a Loading fiber: "run" (the calculus), "rewind" (undoing the
   items on the changed keys, holding its old view so their providers keep
   waiting for it), "wait" (the changed keys dropped from the view, waiting
   for them to be visible). *)
EXTENDS Calculus

VARIABLES phase, rw
rvars == <<vars, phase, rw>>

Changed(c) == {k \in Deps(c) : view[c][k] # NONE /\ ~(Visible(k) /\ bpid[k] = view[c][k])}
OpsOn(c, K2) == {i \in 1..Len(acc[c]) : acc[c][i][1] = "op" /\ acc[c][i][2] \in K2}

Rewind(c) == /\ life[c] \in {"Loading", "Active"} /\ phase[c] = "run"
             /\ Provs(c) = {} /\ c \in present /\ Changed(c) # {}
             /\ phase' = [phase EXCEPT ![c] = "rewind"] /\ rw' = [rw EXCEPT ![c] = Changed(c)]
             /\ life' = [life EXCEPT ![c] = "Loading"]
             /\ UNCHANGED <<present, pc, view, acc, bpid, bown, bval, nextp, budget>>

\* Undo the head while an operation on a changed key remains below it
RewUndo(c) == /\ phase[c] = "rewind" /\ OpsOn(c, rw[c]) # {}
              /\ UndoAt(c, 1) /\ UNCHANGED <<phase, rw>>

\* Done undoing: forget the old pids of the changed keys and wait
RewDone(c) == /\ phase[c] = "rewind" /\ OpsOn(c, rw[c]) = {}
              /\ phase' = [phase EXCEPT ![c] = "wait"]
              /\ view' = [view EXCEPT ![c] = [k \in Keys |-> IF k \in rw[c] THEN NONE ELSE view[c][k]]]
              /\ pc' = [pc EXCEPT ![c] = Len(acc[c]) + 1]   \* the fiber provides nothing: one item per operation
              /\ rw' = [rw EXCEPT ![c] = {}]
              /\ UNCHANGED <<present, life, acc, bpid, bown, bval, nextp, budget>>

\* Resume once the target is complete again and agrees with the kept part of the view
Resume(c) == /\ phase[c] = "wait" /\ Target(c) # NONE
             /\ \A k \in Keys : view[c][k] # NONE => Target(c)[k] = view[c][k]
             /\ phase' = [phase EXCEPT ![c] = "run"]
             /\ view' = [view EXCEPT ![c] = Target(c)]
             /\ UNCHANGED <<present, life, pc, acc, bpid, bown, bval, nextp, budget, rw>>

\* While waiting, a further change of a kept key rewinds deeper
Deeper(c) == /\ phase[c] = "wait" /\ c \in present /\ Changed(c) # {}
             /\ phase' = [phase EXCEPT ![c] = "rewind"] /\ rw' = [rw EXCEPT ![c] = Changed(c)]
             /\ UNCHANGED <<present, life, pc, view, acc, bpid, bown, bval, nextp, budget>>

\* Fall back to a full unload: when disposed, or while waiting (the target is ⊥ then,
\* and a key that never returns would otherwise leave the fiber Loading forever;
\* TLC finds that trace when only disposal may give up)
Give(c) == /\ \/ phase[c] = "rewind" /\ c \notin present
              \/ phase[c] = "wait"
           /\ life' = [life EXCEPT ![c] = "Unloading"] /\ phase' = [phase EXCEPT ![c] = "run"]
           /\ rw' = [rw EXCEPT ![c] = {}]
           /\ UNCHANGED <<present, pc, view, acc, bpid, bown, bval, nextp, budget>>

RLife(c) == \/ (phase[c] = "run" /\ Lifecycle(c) /\ UNCHANGED <<phase, rw>>)
            \/ Rewind(c) \/ RewUndo(c) \/ RewDone(c) \/ Resume(c) \/ Deeper(c) \/ Give(c)
RInit == Init /\ phase = [c \in Comp |-> "run"] /\ rw = [c \in Comp |-> {}]
RNext == \E c \in Comp : RLife(c) \/ (Orch(c) /\ UNCHANGED <<phase, rw>>)
RSpec == RInit /\ [][RNext]_rvars /\ \A c \in Comp : WF_rvars(RLife(c))

(* ---- Properties ---- *)
RSettled == Settled /\ \A c \in Comp : phase[c] = "run"
\* The final state is the one a full reload reaches: every Active fiber holds
\* its last write on the current binding of each key it declares
Canonical == RSettled => \A c \in Comp : \A k \in Deps(c) : life[c] = "Active" => bval[k][c] = 2
RQuiet == \A c \in Comp : ~ENABLED RLife(c)
RQuietSettled == RQuiet => RSettled
RConverges == <>[](budget = 0) => <>[]RSettled
\* Vacuity: a rewind that keeps some operations does happen (TLC must find this violated)
NeverKeeps == \A c \in Comp : phase[c] = "wait" => acc[c] = <<>>
=============================================================================
