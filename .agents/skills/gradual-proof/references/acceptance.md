# Writing and accepting a stage

## Fix the stage first

- Pin the target commit, source locations, and configuration.
- Write the stage's condition, invariant, observations, and trust boundary.
- Change only one coordinate: criterion, condition, semantics, boundary, transform, or data abstraction.

## Save the source

- Save each stage as a checked-in source file with its specification, proof, and witness
  (`.rs` for Verus, `.v` for Rocq).
- Keep original statements byte-identical where the slice keeps them. Cite the original commit and path.
- Record each deleted or restored location.
- Connect libraries and adapters with plain `mod`, `#[path]`, or `include!`. Do not generate positive sources.
- Generators only find candidates. After a candidate is proved, save the final source.
- To compare stages, compare their checked-in source files directly.

## Stage file layout

Start from [../templates/stage.rs](../templates/stage.rs) (Verus), or
[../templates/stage.v](../templates/stage.v) (Rocq, with [rocq.md](rocq.md)).
For other verifiers, keep the same parts ([verifiers.md](verifiers.md) maps them). A stage has these parts:

| Part | Purpose |
| --- | --- |
| Target code | The slice statements, byte-identical to the original where kept (or a port, for a level-D step) |
| Snapshot / view | The observable state at entry and exit of each operation (abstract, ghost or spec) |
| Core and full invariant | Core invariant (what this criterion needs) and the full invariant |
| Reference transitions | `after_op(state, ...)`: the correct result per operation, independent of the code |
| Contracts | Preconditions = this stage's call condition; postconditions = invariant + result + next precondition. Mark auxiliary clauses (for example `// @aux`) |
| Replay | Reference state after a finite prefix, by recursion on the prefix length |
| Reference closure | Each reference transition preserves the invariant |
| Driver | A loop (or an induction) over an arbitrary finite input that ties the real state to the replay |
| Construction control | Builds the initial state and holds the `@contradiction-control` marker |
| Witness | An executable run on a concrete input that exercises every operation |

## The four obligations

1. The constructor establishes the invariant from satisfiable inputs.
2. Each operation preserves the invariant **and establishes the precondition of the next call**.
   The next call's precondition must come from the previous call's postcondition, not from a fresh assumption.
3. Each result is correct against the reference transition.
4. A loop invariant (or an induction over the input list) extends 1–3 to every finite operation sequence.
   A bounded checker does not give obligation 4; record its bound as a D2 condition.

Keep the core invariant and the full invariant apart in early stages. Do not let an operation
require the full invariant when the previous operation does not ensure it.

## Acceptance checklist

1. Verify all stage functions and adapters in **one complete** run (the whole crate, module, or file).
2. Use the verifier's strict mode, and scan the source for escape hatches (the profile's `cheat` list).
   Read the verified count and every diagnostic.
3. Run the executable witness.
4. Run at least three logical negatives on temporary copies:
   - a wrong result (example: deliver the wrong batch),
   - a missing call (example: skip one call in the driver),
   - a contradiction control (assert false after construction).
   Add one negative per new mechanism (example: invert the restored fast-path condition).
5. A negative counts as rejected only if: verification fails, exactly one obligation fails
   (when the profile can count), the verified count is the positive count minus one (when `exact_count`),
   the diagnostic shows the expected message and site, and there is no compile error, name error,
   timeout, resource limit, or internal error.
6. Run a differential with detection power when the stage claims correspondence to the original.

## `stage.toml`

Unknown keys are errors.

```toml
profile = "verus"                             # built-in name, or a profile file path
file    = "stage.rs"                          # relative to this file
# tool    = "/path/to/verifier"               # or $STAGE_TOOL (for verus also $VERUS)
# args    = "--edition=2021"                  # replaces the profile's default {args}
# witness = false                             # skip the profile's witness command
require = ["run_trace", "construction_control", "Mailbox::new", "Mailbox::put", "Mailbox::take"]

[override]                                    # optional: replace any profile key
# expect = ["postcondition not satisfied"]

[[negative]]
name   = "wrong-result"
old    = "        let out = self.slot;"      # must occur exactly once
new    = "        let out = None;"
site   = "out == old(self)@.slot"             # must appear in the diagnostic
expect = "postcondition not satisfied"        # optional; default: the profile's `expect` list

[[negative]]                                  # required: `new` contains the profile's contradiction marker
name = "contradiction"
old  = "    // @contradiction-control"
new  = "    assert(false);"
site = "assert(false)"
```

Profile keys are described in [verifiers.md](verifiers.md).
Negative copies go where the profile's `copy` mode says. With `out-rust`, relative `#[path = "..."]`,
`include!("...")`, and `include_str!("...")` become absolute; a bare `mod x;` in the stage root does not
resolve from a copy, so use `#[path]`. With `sibling`, the copy sits next to the original and is removed after the run.

## Connect stages

- **Pure deletion step:** the later stage contains the earlier stage's statements (text inclusion).
  Check it on the fixed source layout. This is a text check, not a semantic proof.
- **Every other step:** write a refinement file that imports both stages, runs both on the same input,
  and proves equal observations (or equal projections) for every finite input. Accept it with `stage-check`
  and its own negatives (example: change one side's argument; drop one side's call).
- A later stage may reuse an earlier one by calling it. Then accept by refinement, not by text inclusion.

## Connect to the original implementation

- The interface boundary must cover every operation that affects the property.
- Write each remaining premise and give its location in the original code.
- Use relations to describe adapter state. Do not exclude untracked original state.
- Check that initialization, readers, reports, and reclamation use the same instance.
- Check that callers really establish the premises of reports and reclamation.
- Accept implicit destruction, hardware, weak memory, and the original global API separately.

## Progress

Report the **slice frontier**: the count of consecutive accepted stages, starting at stage 1.
A stage counts only if its complete verification, witness, negatives, and its refinement link to the previous stage all pass.
If a stage fails, progress stays at the previous stage.

A progress script should:

1. Check that the pinned original file has not changed (hash or Git blob).
2. For pure-deletion steps, compare executed lines per function (same function, same order, same count;
   ignore inline whitespace; skip blank lines, comments, brace-only lines, proof blocks, ghost declarations).
3. Fail if a stage deletes a line that the previous stage kept.
4. Run the stage checks again.

Do not give a percentage. Line counts show text distance, not semantic correspondence.

## Stage record

Use [../templates/stage-record.md](../templates/stage-record.md). Record: property, premises, trust boundary,
commands, negatives, slice diff, proof diff, and what is not covered. Keep failures and unknown results as they are.
After a proof change, run the full stage check and the project's root verification.
