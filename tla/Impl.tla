------------------------------ MODULE Impl ------------------------------
(* Cordis-like implementations of the calculus (DESIGN D6, differences a
   and e), checked against Calculus.tla by a refinement mapping.

   - Begin is split, as in an implementation that awaits between reading
     the dependencies and committing to them: BeginRead snapshots the target
     into pend, BeginCommit later starts Loading against the snapshot. With
     Recheck the commit first compares the snapshot with the current target
     (an epoch check) and aborts on a mismatch; without it, the commit uses
     a stale view (the TOCTOU of D6).
   - Undo pops the head of the log (LIFO), or, with AnyOrder, any item: the
     disposers of one fiber run concurrently (Promise.all, difference e).

   A Pending fiber is Inactive under the mapping; BeginRead and an aborted
   commit are stuttering steps of the calculus. *)
EXTENDS Calculus

CONSTANTS Recheck, AnyOrder
VARIABLE pend
ivars == <<vars, pend>>

BeginRead(c) == /\ life[c] = "Inactive" /\ Target(c) # NONE
                /\ life' = [life EXCEPT ![c] = "Pending"] /\ pend' = [pend EXCEPT ![c] = Target(c)]
                /\ UNCHANGED <<present, pc, view, acc, bpid, bown, bval, nextp, budget>>

BeginCommit(c) ==
  /\ life[c] = "Pending"
  /\ IF Recheck /\ Target(c) # pend[c]
     THEN /\ life' = [life EXCEPT ![c] = "Inactive"]
          /\ UNCHANGED <<present, pc, view, acc, bpid, bown, bval, nextp, budget>>
     ELSE /\ life' = [life EXCEPT ![c] = "Loading"] /\ pc' = [pc EXCEPT ![c] = 1]
          /\ view' = [view EXCEPT ![c] = pend[c]] /\ acc' = [acc EXCEPT ![c] = <<>>]
          /\ UNCHANGED <<present, bpid, bown, bval, nextp, budget>>
  /\ pend' = [pend EXCEPT ![c] = NONE]

IUndo(c) == /\ life[c] = "Unloading" /\ Len(acc[c]) > 0 /\ ~Held(c)
            /\ \E i \in 1..Len(acc[c]) : (AnyOrder \/ i = 1) /\ UndoAt(c, i)
            /\ UNCHANGED pend

ILife(c) == \/ BeginRead(c) \/ BeginCommit(c)
            \/ ((Finish(c) \/ Provide(c) \/ Op(c) \/ Divert(c) \/ Leave(c) \/ Unloaded(c)) /\ UNCHANGED pend)
            \/ IUndo(c)
IInit == Init /\ pend = [c \in Comp |-> NONE]
INext == \E c \in Comp : ILife(c) \/ (Orch(c) /\ UNCHANGED pend)
ISpec == IInit /\ [][INext]_ivars /\ \A c \in Comp : WF_ivars(ILife(c))

\* The refinement mapping: a Pending fiber is Inactive
Abs == INSTANCE Calculus WITH life <- [c \in Comp |-> IF life[c] = "Pending" THEN "Inactive" ELSE life[c]]
Refines == Abs!SafeSpec

IViewBound == Abs!ViewBound
IRecovery == Abs!Recovery
\* Termination and ESR for the implementation: after the last input it settles (under the mapping)
IConverges == <>[](budget = 0) => <>[]Abs!Settled
=============================================================================
