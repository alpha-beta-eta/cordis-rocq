# Verus notes for gradual proofs

## Verification commands

- Always pass `--no-cheating`. It rejects `admit`, `assume`, and `external_body` in the crate.
- Use `--output-json --time-expanded` to read the verified count and per-function results.
- Check `"is-verifying-entire-crate": true`. A partial run is not acceptance.
- Use `--compile -o BIN` to build the executable witness from the same source.
- Measure one function's solver resources with `--verify-function NAME`. Functions in one module share
  a solver process, so earlier queries change later resource counts (rule 7).
- Set `RUSTC_BOOTSTRAP=1` if the toolchain needs it for a standalone file.

In a Cargo workspace (for example VOSTD), use the project entry point for root checks
(`cargo dv verify`, `cargo dv focus --verify-only-module <path>`). Stage files can stay standalone crates.

## Patterns that worked

- **Closed view, open invariants.** Keep `view` closed so callers reason only about the snapshot.
  Keep `core_inv`, `inv`, and transition specs open.
- **Reference replay.** `spec fn replay(initial, ops, n)` recurses on `n`. The driver loop keeps
  `expected == replay(initial, ops@, i)` and `real@.core() == expected.core()`.
- **Constants for stage flags.** `const SERIAL: bool` and `const EXACT: bool` let one driver serve
  several stages: `SERIAL ==> expected.next.len() == 0`, `EXACT ==> real@ == expected`.
- **Contract layering.** Write delivery clauses first, full-state clauses after, and mark full-state
  clauses `// @aux`. Dropping `@aux` clauses gives a delivery-only criterion (C4d).
- **Projection for weaker criteria.** `delivery(self)` maps state to what delivery observes
  (example: clear report bits of a complete period because `restart` clears them).
- **Adapters with the original names.** `use crate::adapters::{Queue as VecDeque, ...}` keeps original
  statements byte-identical. The adapter's contract is the barrier (D4).
- **Sequential lock adapter.** `ScopeLock { state: Option<T> }`: acquire moves the state out, release puts it back.
  "Called outside the lock" is then a fact about the same instance's state.

## Pitfalls seen in practice

- Deleting an unused `let x = choose|..| ...;` can break a proof: the `choose` term supplies a quantifier trigger.
- `Box<dyn FnOnce() + Send>` is rejected; rewrite to a generic `F` (level C) and record the lost behavior.
- Implicit `Drop` effects are not provable; rewrite to an explicit call (level D) and list the difference.
- `PPtr::into_inner` may need a no-panic proof that is not available.
- Functions declared not to open invariants cannot call atomics that open them.
- Closures returned as `impl FnOnce` may not satisfy `Send` in some Verus versions; probe it separately.
- A trusted dependency contract stays trusted. Do not rename it "proved" because a stage passes.

Keep such limits as separate **boundary probes** (small files expected to fail). Do not count them in stage progress.

## Negative controls that work well

| Negative | Mutation | Expected diagnostic |
| --- | --- | --- |
| Wrong result | Return or deliver the wrong value | `assertion failed` / `postcondition not satisfied` at the result assertion |
| Missing call | Delete one call in the driver loop | `assertion failed` at the per-step check |
| Contradiction | `assert(false)` after construction | `assertion failed` at `assert(false)` |
| Wrong branch | Invert a restored condition | Failure at the branch's witness assertion |
| Wrong CPU / argument | Change one argument on one side of a refinement | Failure at the relation assertion |

Each negative must make exactly one function fail. If more fail, the mutation is too broad.
