# Coordinates, units, and rules

Two dimensions ("how strong are the assumptions" and "how much code is simplified") mix
independent changes. Each one needs different evidence. So describe each step with six coordinates.

| Common phrase | What it really changes |
| --- | --- |
| "Two CPUs, system booted" | Allowed inputs and configuration (D2) |
| "No interleaving between operations" | Execution semantics (D3) |
| "The caller guarantees `can_schedule`" | A contract at the proof boundary (D4) |
| "`Box<dyn FnOnce>` becomes a generic `F`" | A rewrite (D5) |
| "Object ids instead of `PPtr`" | A data representation (D6) |
| "Stage 3 also checks the monitoring flag" | Which properties the slice keeps (D1) |

## The six coordinates

| Coordinate | Meaning | Literature | Example values, weak to strong | One unit |
| --- | --- | --- | --- | --- |
| D1 criterion | Which observations the slice must keep | Weiser 1981; assertion slicing (Barros 2010) | no early delivery → per-step delivery → callbacks run outside the lock → per-step lock count → verifier contract | One observation channel, or one contract clause |
| D2 condition | Which calls and configurations are allowed | Conditioned slicing (Canfora 1998) | only CPU 0 reports ⊂ serial registration ⊂ any registration; sequence length L | One precondition; length + 1 |
| D3 semantics | Which interleavings, which memory model | Concurrent slicing (Hatcliff 1999) | sequential → interleave at lock entry → SC atomics → weak memory | One interleaving point, or one memory order |
| D4 boundary | Where the slice stops at interfaces | Barrier slicing (Krinke 2003) | contract stub → verified adapter → original implementation | One interface function |
| D5 transform | How the slice comes from the original | Syntax-preserving vs amorphous slicing (Harman 2003) | rewrite catalog level A → B → C → D | One rewrite rule (closure) |
| D6 data abstraction | Which property of the data the criterion sees | Abstract slicing (Mastroeni 2008) | ids → `PPtr` → raw pointer; two bools → `AtomicCpuSet` | One data type |

D2 and D3 both shrink the set of executions. D3 changes the semantics; D2 does not.
Keep them apart. A D2 step needs more inputs as evidence. A D3 step needs a new interference analysis.

## Code granularity

Granularity is the smallest block that one deletion removes or one step adds back.

| Granularity | Unit |
| --- | --- |
| Line | One source line (ORBS deletes 1–3 consecutive lines) |
| Statement | One statement, nested statements included, hierarchy kept |
| Top-level statement | A direct statement of a function body |
| Function body | A whole body, signature kept so callers still compile |
| Mechanism | A group that must be deleted together; may cross functions and include fields |

Prefer hierarchical statements. `slice-search` uses a statement tree by default
(statements, `else` clauses, comma elements, nested). Line mode remains as a fallback;
it reports artifacts such as a lone `} else {` line, so name such steps at statement level in the record.
"Mechanism" units come from `--pairs` (joint-deletion groups) and from "invalid alone" evidence.

## Rules

1. **One coordinate, one unit per step.** If a step adds a contract and a new obligation together,
   a contradiction in the contract hides inside the obligation. Add the contract first,
   check it is consistent (for example with a probe that calls the operation three times), then add the obligation.
2. **Slice diff from a tool.** The checker computes which code the step adds back.
3. **Non-empty check.** Under the step's condition, the original must produce the observed behavior.
   Otherwise the condition is too strong and the step checks nothing.
4. **Progress in the criterion.** "No error" alone accepts "never deliver". The slice then degenerates.
5. **Mechanism = joint-deletion group.** Deleting any one member changes the observation;
   deleting all of them does not. Deletion experiments define mechanisms, not file or function boundaries.
6. **Convergence length.** A bounded check is evidence only if its bound exceeds the length at which the
   slice stops changing. Record the margin = bound − shortest distinguishing input length. Require margin >= 1.
7. **Measure inside the boundary.** Example: Verus solves functions of one module in one solver process,
   so earlier queries change later resource counts. Measure one function's resources with `--verify-function`.
8. **Check every edit.** Each change goes through the criterion check, cleanups included.

## Literature (for the record)

| Reference | Concept used here |
| --- | --- |
| Weiser, *Program Slicing*, ICSE 1981; TSE 1984 | Criterion = ⟨location, variables⟩; minimal slices are undecidable |
| Binkley et al., *A Formalisation of the Relationship between Forms of Program Slicing*, SCP 62, 2006 | A slice form = syntactic relation + semantic equivalence; forms are partially ordered |
| Canfora, Cimitile, De Lucia, *Conditioned Program Slicing*, IST 40, 1998 | Equivalence only on inputs that satisfy a condition |
| Harman, Binkley, Danicic, *Amorphous Program Slicing*, JSS 68, 2003 | Any semantics-preserving transform, not only deletion |
| Mastroeni, Zanardini, *Data Dependencies and Program Slicing*, PEPM 2008 | Criterion on an abstract property of data |
| Barros et al., *Assertion-based Slicing and Slice Graphs*, SEFM 2010; FAC 24, 2012 | Criterion = pre/postconditions |
| Hatcliff et al., *Slicing for Multi-threaded Programs*, SAS 1999 | Interference dependence |
| Krinke, *Barrier Slicing and Chopping*, SCAM 2003 | Slices that stop at barriers |
| Binkley et al., *ORBS*, FSE 2014; SCAM 2015 | Observation-based slicing; result depends on the test set |
| Zeller, Hildebrandt, *Delta Debugging*, TSE 2002; Misherghi, Su, *HDD*, ICSE 2006 | Coarse-to-fine deletion by syntax tree |
| Tomb, *Static Coverage in Deductive Software Verification*, 2025 | Slicing the proof itself with unsat cores |
