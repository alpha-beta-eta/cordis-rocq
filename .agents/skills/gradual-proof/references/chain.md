# Slice chains, boundaries, side effects, and rewrites

## The chain

Order (criterion, condition) cells from weak to strong. Each cell's slice is a sub-program of P:

```
cells:   (C1, K1) ⊑ (C2, K2) ⊑ ... ⊑ (full equivalence, real environment)
slices:  S1 ⊆ S2 ⊆ ... ⊆ Sn = P
```

- Each step changes one coordinate by one unit. The slice diff of two neighbors is the mechanism that the step adds back.
- The first slice is the "simplified version". The last criterion is "all observations equal".
- Criteria only grow stronger: C(i+1) implies C(i). The earlier obligations stay, so proofs are reusable.
- With syntax-preserving slices (rewrite level A), each slice is a subset of original statements.
  The correspondence to the original is free. No separate model and no separate "connect to the original" step.
- D6 data abstraction is not a deletion. It needs a refinement relation and its own chain step.
- The end of the chain (weak memory, interrupts, real hardware) often cannot run on a host.
  Those steps need another oracle, or they stay as explicit premises.

**Direction.** Discover the chain top down (delete from P). Prove it bottom up (add back).
Top down is required: each intermediate version is a subset of real code, so each "not needed" claim is checkable.
Bottom up discovery is guesswork, and the simplified version may not match the original.

**Slice diff vs proof diff.** A slice diff says which code a step adds. It does not say the old proof still holds.
Adding code often forces a stronger invariant (example: adding the monitoring flag forces an invariant on it).
That is the real cost. Record both:

| Record | Content |
| --- | --- |
| Slice diff | Original statements added back; rewrite rules undone |
| Proof diff | Proof lines, contract clauses, and invariants added or changed; solver resource change |

Two chains with equal slices compare by proof diff. This also compares "reuse a proof" with "prove again".

**Contract layering.** Split contracts into core clauses and auxiliary clauses (mark them, for example `// @aux`).
If a contract mixes an optimization detail with the core property, the optimization is forced into the first stage.

## Scale: barriers (D4)

The full system is too large for one proof. Slicing needs only a runnable oracle, which is much cheaper.
So slice a large scope first, then choose the first proof scope.

1. Put barriers at module interfaces. Slices do not cross barriers.
2. Write behavior outside the barrier as interface contracts. They are premises of the cell.
3. Check each interface contract is consistent first (rule 1). Then prove it, or list it as a trusted premise.
4. Each module gets its own chain. A large proof becomes "module chains + interface contracts".

## Nested calls

| Unit | Effect of deletion |
| --- | --- |
| Call site | Affects only this caller |
| Statement in the callee | Affects every caller (context-insensitive, conservative) |
| Whole callee body | Signature kept so call sites compile |

- To give two call sites different slices, first duplicate or inline the callee. That is a level-B rewrite and its own step.
- A call whose result is used cannot be deleted alone. It forms a joint-deletion group with its uses.
- Order: fix the callee as a barrier, slice the caller, then use what the caller needs as the callee's criterion.
  The callee's criterion is the first draft of its contract. This matches function-modular verifiers.

## Side effects

Put observations on the boundary of the slice scope, not inside. Internal writes matter only through boundary observations.
Example: two lines write a flag that delivery does not read. Under "delivery" they are deletable.
Under "lock count" the flag changes the fast path, so they are kept.

Every effect that crosses the boundary is either observed or proved unobservable:
shared-state writes, locks, allocation and release, I/O, panic. Put counters in the doubles.

Implicit calls are side effects too: `Drop`, guard scopes, `?` early returns, closures.
Moving or deleting a `let` guard changes where the lock is released.
A block like `let callbacks = { ... };` drops the guard before the callbacks run.
Deletion cannot move a statement into the lock, so "callbacks run outside the lock" becomes visible only with a rewrite.

Deletion can make a program diverge. A timeout makes the candidate invalid.

## Rewrites

Some simplifications are not deletions:

- The verifier rejects the original construct (`Box<dyn FnOnce>`, implicit `Drop`).
- Code must move.
- A data representation must change.

So generalize deletion to rewriting. Deletion is the rule "replace this code with nothing".
Rules come from a fixed catalog. Add a rule to the catalog before you use it.

| Level | Rewrite | Must record | Oracle |
| --- | --- | --- | --- |
| A | Name resolution only | The replaced dependency and its contract | Same as deletion |
| B | Mechanical rewrite | Each rewrite and its before/after statements | Same as deletion |
| C | Type replacement | Behavior constraints lost or strengthened | Same as deletion, or α-comparison if the representation changes |
| D | Semantic replacement | Differential results, extra premises, uncovered behavior | Refinement: each original execution maps to a rewritten execution; else list all differences as premises |

**A rewrite affects more than its line.** Example: `type Callbacks = VecDeque<Box<dyn FnOnce() + Send>>;`
becomes generic `F`. Then the state structs and their `impl`s become generic, `report` can no longer call `F`,
so it hands callbacks to the caller. Where and with which locks callbacks run changes far from the edited line.

1. **The unit is a rewrite closure.** One rule, its site, and every site that must change to compile.
   Compute it like an IDE rename: apply, follow compile errors, repeat until it compiles.
   Record the closure size. A large closure (example: threading a `this_cpu` parameter up the call chain)
   means the step is too coarse. Put a barrier (D4) and an adapter that keeps the old signature.
2. **Each rule declares which observation channels it may change.** The compiler finds forced edits,
   not behavioral effects. The oracle checks those channels at the boundary.
   A declared channel that the oracle does not observe is either proved unobservable or recorded as uncovered.
3. **Rewrite first, then slice; connect by provenance.** P → (closure) → P' is its own step.
   Slice P'. Each rewritten statement records the original lines and the closure it came from.
   A closure is deleted or kept as a whole. Undoing a closure is one step, checked at the boundary (or by refinement).

Rules:

- Delete before you rewrite. Choose rewrites in order A → D.
- Observation-preserving rewrites and deletions can share a step. Semantic rewrites get their own step;
  undoing one is checked by refinement, not by slice diff.
- The space of all rewrites is infinite and equivalence is undecidable, so do not search it.
  Search a **finite catalog** instead: a human, a script, or an LLM proposes rules;
  `slice-search rewrite` applies each rule at each site, and the oracle checks every use.
  Record rejected uses with their counterexample.

### Rewrite search

Write rules as `[[rewrite]]` tables in `slice.toml`:

```toml
[[rewrite]]
name     = "callbacks-in-lock"
level    = "B"                  # catalog level A | B | C | D
channels = [1]                  # step fields this rule may change (may be empty)
scope    = "each"               # "each" site alone | "all" sites together | "both" (default)
pattern  = "let callbacks = { $body current_callbacks }; for f in callbacks { (f)(); }"
template = "{ $body for f in current_callbacks { (f)(); } }"
```

- A pattern is a token sequence, lexed by the same tree-sitter grammar as the target
  (inside the language's `pattern_wrap`). Whitespace and comments do not matter.
- `$x` matches a balanced token sequence, shortest first. `$x:ident` matches one identifier.
  A repeated hole name must match the same tokens. A pattern must not start with `$x`.
- The template replaces the matched span. `$x` inserts the original text of the hole. `$$` is a literal `$`.
- `scope = "all"` applies the rule at every site at once. Use it for a rewrite closure (all sites that must change together).

```sh
slice-search rewrite slice.toml --fields 0,1 [--rule NAME] [--reslice] [--pairs] [--out DIR]
```

For each candidate the tool reports one of:

| Result | Meaning | Next action |
| --- | --- | --- |
| `ACCEPTED` | Observations equal the original P under this criterion | Observation-preserving under this criterion. With `--reslice`, it also slices P' and reports the kept-token gain against the plain slice |
| `REJECTED by <input>` | The rewrite changes an observed channel | Keep the counterexample. The rule is wrong, or it needs its own D-level step with refinement |
| `INVALID` | P' does not build or run | The closure is too small: try `scope = all`, or a larger pattern |
| `UNCOVERED channels` | The rule declares a channel that `--fields` does not observe | Observe the channel, prove it unobservable, or record it as not covered |

Outputs: `rewrites/<rule>-<site>.rs` (each P'), `provenance.txt` (rule, level, site lines, before and after text),
`rewrite-summary.txt`, and with `--reslice` the slice and summary of each accepted P'.

To use an accepted rewrite in the chain:

1. Add it as its own step P → P'. Its record is the provenance entry.
2. Slice P' with `slice-search search --base rewrites/<rule>-<site>.rs`. The reference stays P.
3. Undo it later as one step: restore the original form, or prove the two forms equivalent.

An accepted rewrite is accepted **for this criterion and these inputs only**. A D-level rule always
needs a refinement proof, even when the oracle accepts it.

### Insert rewrites on demand

1. Compute the chain skeleton by deletion only (mechanical).
2. Verify stage by stage. When a stage fails, classify the diagnostic:
   - **Tool limit** → take a catalog rule; insert it as a new step. (Automatable: finite pattern → template.)
   - **Structure** → try a refactoring rule; the oracle chooses. (Mostly automatable: classic refactorings are finite.)
   - **Abstraction** → a human proposes α; check by refinement; one data type (D6) or one semantic aspect (D3) per step. (Not automatable.)
3. Record provenance. Undoing a rewrite later is concrete: restore the original form,
   or prove old and new forms equivalent (example: prove the generic-`F` version equals the `dyn` API).

## Generating a chain mechanically

A complete slicing tool does five things. `slice-search` does part of each.

| Task | Ideal | `slice-search` today |
| --- | --- | --- |
| Units | Hierarchical statements from a syntax tree | Statement tree (HDD order); lines as a fallback |
| Traces | Run each candidate once; derive all (C, K) cells from one trace by projection and filtering | One run per candidate, one cell per search; results cached by text |
| Reuse | Start a weaker cell from a stronger cell's slice | `--start` |
| Ordering | Choose a lattice path, one coordinate per step; merge empty diffs; auto non-empty and detection checks | Manual; `diff` checks nesting |
| Output | Slice, slice diff, joint-deletion groups, evidence per kept unit | Slice, evidence, summary with joint groups (`--pairs`); `diff` gives slice diff |
| Rewrites | Catalog rules checked at every use; provenance | `rewrite` over `[rewrite]` rules; `--reslice` measures the gain; `--base` slices P' |

What the LLM or human proposes, and how it is checked:

| Task | Output | Check |
| --- | --- | --- |
| Observation ladder | Channels; counters in doubles | Non-empty; detection power with historical bugs |
| Input alphabet and conditions | Operations, interleaving points, tags | Convergence |
| Prediction | Expected slice per cell | Compare with results; review mismatches |
| Simplifications deletion cannot do | Catalog rewrites with provenance | Oracle on each use |
| Slice-diff explanation | Mechanism name and description | Human review |
| Stage proofs | Verifier proofs | Verifier |

The largest risk is a degenerate criterion. Never skip the non-empty and detection-power checks.
