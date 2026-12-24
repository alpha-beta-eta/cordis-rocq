---------------------------- MODULE Calculus ----------------------------
(* A small, bounded rendering of the lifecycle calculus (theories/Calculus.v,
   docs/calculus/RULES.md) for model checking (docs/research/verification.md T4).

   One fiber per component, no spawn, no reactions. A component's program
   provides its keys (ProvSeq), then writes twice to its own slot on each key
   it declares (DepSeq): value 1, then value 2. The service on a key is a
   store with one slot per writer: an operation sets the writer's slot and
   its undo restores the value it overwrote (UOp's inverse g). Operations of
   distinct writers commute (they touch distinct slots), so the calculus's
   recovery theorem applies; two writes of one fiber do not, so undoing a
   fiber's log out of order is observable ([Recovery] below fails exactly
   then).

   Orchestration (insert, dispose) is bounded by a budget, so liveness is
   stated after the last input, as in Ext/ESR.v. Impl.tla refines this
   module through a refinement mapping. *)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS Comp, Keys, ProvSeq, DepSeq, Budget, NONE

VARIABLES
  present,   \* the inserted, undisposed fibers
  life,      \* "Inactive", "Loading", "Active", "Unloading"
  pc,        \* next instruction of a Loading fiber
  view,      \* [Keys -> pid or NONE]: what the fiber resolved while installed
  acc,       \* undo log, most recent first: <<"prov", k, p, 0>> or <<"op", k, p, old>>
  bpid,      \* [Keys -> pid or NONE]
  bown,      \* [Keys -> comp or NONE]
  bval,      \* [Keys -> [Comp -> 0..2]]: one slot per writer, 0 is empty
  nextp,     \* fresh pids
  budget     \* orchestration inputs left

vars == <<present, life, pc, view, acc, bpid, bown, bval, nextp, budget>>

Range(s) == {s[i] : i \in 1..Len(s)}
Deps(c) == Range(DepSeq[c])
Provs(c) == Range(ProvSeq[c])
Plen(c) == Len(ProvSeq[c]) + 2 * Len(DepSeq[c])
Ins(c, i) == IF i <= Len(ProvSeq[c]) THEN <<"provide", ProvSeq[c][i], 0>>
             ELSE LET j == i - Len(ProvSeq[c]) IN <<"op", DepSeq[c][(j + 1) \div 2], 2 - (j % 2)>>

Empty == [k \in Keys |-> NONE]
Blank == [k \in Keys |-> [c \in Comp |-> 0]]
Installed(c) == life[c] \in {"Loading", "Active", "Unloading"}
Visible(k) == bpid[k] # NONE /\ life[bown[k]] = "Active"

\* The target: the pids the fiber ought to run against, or NONE (⊥)
Target(c) == IF c \in present /\ \A k \in Deps(c) : Visible(k)
             THEN [k \in Keys |-> IF k \in Deps(c) THEN bpid[k] ELSE NONE]
             ELSE NONE

Resolves(m, p) == Installed(m) /\ \E k \in Keys : view[m][k] = p
ProvPids(c) == {acc[c][i][3] : i \in {j \in 1..Len(acc[c]) : acc[c][j][1] = "prov"}}
Held(c) == \E m \in Comp \ {c} : \E p \in ProvPids(c) : Resolves(m, p)

Init ==
  /\ present = {} /\ life = [c \in Comp |-> "Inactive"] /\ pc = [c \in Comp |-> 1]
  /\ view = [c \in Comp |-> Empty] /\ acc = [c \in Comp |-> <<>>]
  /\ bpid = Empty /\ bown = Empty /\ bval = Blank
  /\ nextp = 1 /\ budget = Budget

Insert(c) == /\ budget > 0 /\ c \notin present
             /\ present' = present \cup {c} /\ budget' = budget - 1
             /\ UNCHANGED <<life, pc, view, acc, bpid, bown, bval, nextp>>
Dispose(c) == /\ budget > 0 /\ c \in present
              /\ present' = present \ {c} /\ budget' = budget - 1
              /\ UNCHANGED <<life, pc, view, acc, bpid, bown, bval, nextp>>

Begin(c) == /\ life[c] = "Inactive" /\ Target(c) # NONE
            /\ life' = [life EXCEPT ![c] = "Loading"] /\ pc' = [pc EXCEPT ![c] = 1]
            /\ view' = [view EXCEPT ![c] = Target(c)] /\ acc' = [acc EXCEPT ![c] = <<>>]
            /\ UNCHANGED <<present, bpid, bown, bval, nextp, budget>>

Finish(c) == /\ life[c] = "Loading" /\ pc[c] > Plen(c) /\ Target(c) = view[c]
             /\ life' = [life EXCEPT ![c] = "Active"]
             /\ UNCHANGED <<present, pc, view, acc, bpid, bown, bval, nextp, budget>>

Provide(c) == /\ life[c] = "Loading" /\ pc[c] <= Plen(c) /\ Ins(c, pc[c])[1] = "provide"
              /\ LET k == Ins(c, pc[c])[2] IN
                 /\ bpid[k] = NONE   \* the tables used here never conflict
                 /\ bpid' = [bpid EXCEPT ![k] = nextp] /\ bown' = [bown EXCEPT ![k] = c]
                 /\ bval' = [bval EXCEPT ![k] = [m \in Comp |-> 0]]
                 /\ acc' = [acc EXCEPT ![c] = <<<<"prov", k, nextp, 0>>>> \o acc[c]]
              /\ nextp' = nextp + 1 /\ pc' = [pc EXCEPT ![c] = pc[c] + 1]
              /\ UNCHANGED <<present, life, view, budget>>

Op(c) == /\ life[c] = "Loading" /\ pc[c] <= Plen(c) /\ Ins(c, pc[c])[1] = "op"
         /\ LET k == Ins(c, pc[c])[2]  v == Ins(c, pc[c])[3] IN
            IF bpid[k] = view[c][k]
            THEN /\ bval' = [bval EXCEPT ![k][c] = v]
                 /\ acc' = [acc EXCEPT ![c] = <<<<"op", k, bpid[k], bval[k][c]>>>> \o acc[c]]
                 /\ pc' = [pc EXCEPT ![c] = pc[c] + 1]
                 /\ UNCHANGED <<present, life, view, bpid, bown, nextp, budget>>
            ELSE \* EUnresolved: an inertial step after the provider moved
                 /\ life' = [life EXCEPT ![c] = "Unloading"]
                 /\ UNCHANGED <<present, pc, view, acc, bpid, bown, bval, nextp, budget>>

Divert(c) == /\ life[c] = "Loading" /\ Target(c) # view[c]
             /\ life' = [life EXCEPT ![c] = "Unloading"]
             /\ UNCHANGED <<present, pc, view, acc, bpid, bown, bval, nextp, budget>>
Leave(c) == /\ life[c] = "Active" /\ Target(c) # view[c]
            /\ life' = [life EXCEPT ![c] = "Unloading"]
            /\ UNCHANGED <<present, pc, view, acc, bpid, bown, bval, nextp, budget>>

\* Undo item i of c's log (the calculus: i = 1, the head)
UndoAt(c, i) ==
  LET u == acc[c][i] IN
  /\ IF u[1] = "op"
     THEN /\ bval' = IF bpid[u[2]] = u[3] THEN [bval EXCEPT ![u[2]][c] = u[4]] ELSE bval
          /\ UNCHANGED <<bpid, bown>>
     ELSE /\ bpid' = IF bpid[u[2]] = u[3] THEN [bpid EXCEPT ![u[2]] = NONE] ELSE bpid
          /\ bown' = IF bpid[u[2]] = u[3] THEN [bown EXCEPT ![u[2]] = NONE] ELSE bown
          /\ UNCHANGED bval
  /\ acc' = [acc EXCEPT ![c] = SubSeq(acc[c], 1, i - 1) \o SubSeq(acc[c], i + 1, Len(acc[c]))]
  /\ UNCHANGED <<present, life, pc, view, nextp, budget>>

Undo(c) == /\ life[c] = "Unloading" /\ Len(acc[c]) > 0 /\ ~Held(c) /\ UndoAt(c, 1)

Unloaded(c) == /\ life[c] = "Unloading" /\ acc[c] = <<>>
               /\ life' = [life EXCEPT ![c] = "Inactive"] /\ view' = [view EXCEPT ![c] = Empty]
               /\ UNCHANGED <<present, pc, acc, bpid, bown, bval, nextp, budget>>

Lifecycle(c) == Begin(c) \/ Finish(c) \/ Provide(c) \/ Op(c) \/ Divert(c) \/ Leave(c) \/ Undo(c) \/ Unloaded(c)
Orch(c) == Insert(c) \/ Dispose(c)
Next == \E c \in Comp : Lifecycle(c) \/ Orch(c)
SafeSpec == Init /\ [][Next]_vars
Spec == SafeSpec /\ \A c \in Comp : WF_vars(Lifecycle(c))

(* ---- Properties ---- *)
TypeOK == /\ life \in [Comp -> {"Inactive", "Loading", "Active", "Unloading"}]
          /\ present \subseteq Comp /\ budget \in 0..Budget

\* Preservation.wf_view: every resolved dependency is bound under that pid, by another fiber
ViewBound == \A c \in Comp : \A k \in Keys :
               view[c][k] # NONE => bpid[k] = view[c][k] /\ bown[k] # NONE /\ bown[k] # c

\* Ordering.provider_outlives: the owner of a resolved provision is installed
ProviderOutlives == \A c \in Comp : \A k \in Keys : view[c][k] # NONE => Installed(bown[k])

\* Recovery.recovery_exact: a fiber that is not installed has left no trace in any store
Recovery == \A c \in Comp : ~Installed(c) => \A k \in Keys : bpid[k] # NONE => bval[k][c] = 0

Quiet == \A c \in Comp : ~ENABLED Lifecycle(c)
Settled == \A c \in Comp :
             \/ life[c] = "Inactive" /\ Target(c) = NONE
             \/ life[c] = "Active" /\ Target(c) = view[c]
\* Progress.quiet_settled
QuietSettled == Quiet => Settled
\* Termination and ESR (Ext/ESR.v): after the last input, the run settles and stays settled
Converges == <>[](budget = 0) => <>[]Settled
=============================================================================
