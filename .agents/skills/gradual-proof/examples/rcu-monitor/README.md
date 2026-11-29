# Worked example: the Asterinas RCU monitor

This example applies the skill to `ostd/src/sync/rcu/monitor.rs` at Asterinas commit
`be72e21f4a993e09064d6eff91147c47196e092d`, with Verus as the verifier. The full experiment lives in
`experiments/sync/` of the VOSTD repository (stage paths below are relative to that directory).
The method documents there are in Chinese: `SLICING.md`, `GUIDELINE.md`, `STAGES.md`.

## Files in this directory

| File | Purpose |
| --- | --- |
| `src/monitor.rs` | The pinned target, byte-identical to Asterinas `be72e21f` `ostd/src/sync/rcu/monitor.rs` (MPL-2.0) |
| `harness.rs` | Host harness: includes the candidate, doubles for `SpinLock`/`CpuSet`/CPU, enumerates inputs (vendored from VOSTD) |
| `oracle.sh` | Builds the harness with the candidate, converts its output to the trace protocol, tags `serial` inputs |
| `slice.toml` | `slice-search` configuration: target copy, oracle, mutant, and a four-rule rewrite catalog |
| `vostd-stage1.toml` | `stage-check` configuration for stage 1. It points into a VOSTD checkout; elsewhere it is only an example |

The slicing part of this directory is self-contained: the oracle needs only `rustc`.
The six proof stages live in the VOSTD repository (`experiments/sync/slicing/`).

Run from this directory (after building the two tools):

```sh
slice-search check   slice.toml --fields 0,1 --tag serial
slice-search tree    slice.toml                                    # 44 statement units
slice-search search  slice.toml --fields 0,1 --tag serial --pairs  # C2/K2
slice-search search  slice.toml --fields 0,1 --pairs               # C2/K0+K3
slice-search search  slice.toml --fields 0,1,2 --pairs             # C3/K0+K3
slice-search rewrite slice.toml --fields 0,1 --reslice             # catalog under C2
slice-search rewrite slice.toml --fields 0,1,2                     # catalog under C3
stage-check vostd-stage1.toml                                     # inside VOSTD only
```

## Oracle

- Environment: `harness.rs` includes the candidate `monitor.rs`. `SpinLock`, `CpuSet`, and the CPU are host doubles.
  The lock double counts acquisitions and held locks.
- Alphabet: `R` (register the next id), `0`, `1` (report on that CPU),
  `a`, `b` (report, with the other CPU's full report between the fast-path load and the lock).
- Sets: `K0` = all sequences over `R01` up to length 8 (9840); `K3` = all over `R01ab` up to length 6 (19530).
- Step fields: 0 = delivered ids, 1 = callbacks that ran with a lock held, 2 = lock acquisitions.
- Criteria: C2 = fields 0,1 (delivery and lock-held); C3 = fields 0,1,2 (plus lock count).
- Condition K2 = tag `serial` (every registration happens after all earlier callbacks are delivered).
- Mutant: replace `(f)();` with `let _unused = f;`. Detected by `R 0 1`, margin 5.

## Deletion results (tools crate, 2026-11-02)

Line mode (`--units fn-bodies`, 55 lines):

| Cell | Kept / 55 | Deleted | Weakest kept margin |
| --- | --- | --- | --- |
| C2 / K2 | 39 | L34-36 fast path, L44-46 completion recheck, L57-62 next-batch handoff, L81-83, L87 set flag | 5 (L48, `R 0 1`) |
| C2 / K0+K3 | 46 | L34-36, L44-46, L60-61, L87 | 2 (L59, `R 0 R 1 0 1`) |
| C3 / K0+K3 | 52 | L44-46 | 2 (L59, `R 0 R 1 0 0`) |

These equal the results of the project-specific `slicing/search.rs` (SLICING.md §4.3).

Syntax-tree mode (default, 44 units, `--pairs`):

| Cell | Kept / 44 | Deleted (maximal units) | Tokens kept / 634 | Oracle runs |
| --- | --- | --- | --- | --- |
| C2 / K2 | 32 | `if` L34-36, `if` L44-46, `if … else` L57-62, `if` L81-83, stmt L87 | 534 | 278 |
| C2 / K0+K3 | 37 | `if` L34-36, `if` L44-46, **`else` clause L60-62**, stmt L87 | 583 | 385 |
| C3 / K0+K3 | 42 | `if` L44-46 | 622 | 384 |

The same mechanisms as line mode, but each one is a whole statement. The line artifact `L60-61`
is now the unit "the `else` clause of L57". `slice-search diff` gives the chain's slice diffs:
C2/K2 → C2/K0 adds `L57-60, L81-83`; C2/K0 → C3 adds `L34-36, L60 (part), L61-62, L87`.
The pair pass found no joint groups in these cells. Evidence marks `let` bindings and the
tail `current_callbacks` as "invalid alone": they compile only together with their uses.

## Rewrite results (catalog in `slice.toml`)

| Rule | Level | Sites | Under C2 (fields 0,1) | Under C3 (fields 0,1,2) |
| --- | --- | --- | --- | --- |
| `callbacks-in-lock` | B | L41-70 | REJECTED by `R 0 1`: callbacks run with the lock held | REJECTED by `R 0 1` |
| `inline-restart` | B | L59, L86, both | ACCEPTED; reslice keeps 613–615 tokens vs 583 | ACCEPTED |
| `field-is-complete` | A | L44, L49, L81 together | ACCEPTED; reslice keeps 579 tokens (gain 4) | ACCEPTED |
| `monitoring-always-on` | D | L34 | ACCEPTED, but **UNCOVERED channel 2** | REJECTED by `0`: lock count differs |

What this shows:

1. The oracle rejects a structural rewrite that changes an observed channel, and gives the shortest counterexample.
2. A declared channel that the criterion does not observe is flagged. The D-level rule passes C2 only because
   C2 ignores lock counts. C3 rejects it.
3. Inlining `restart` at both sites makes the callee body (L139-141) dead, and the search deletes it.
   But it keeps every inlined statement at both sites. So under C2 a context-sensitive slice
   gives nothing here, and the slice is 32 tokens larger. Record such negative results: they show that the step is not useful.

## Chain and stages

| Step | Coordinate | Slice diff | Stage file | Verified |
| --- | --- | --- | --- | --- |
| 1 | start: C2/K2 | — | `slicing/serial_delivery.rs` | 32 |
| 2 | D2: K2 → K0 (any registration) | L57-59, L62, L81-83 | `slicing/queued_delivery.rs` | 32 |
| 3 | D1: C2 → C3 (monitoring flag) | L34-36, L60-61, L87 | `slicing/monitoring.rs` | 32 |
| 4 | D1: C3 → full state | L44-46 | `slicing/exact_state.rs` | 32 |
| 5 | D5: restore deleted fast-path branch | L34-36 (with refinement proof 4 → 5) | `slicing/fast_path.rs` | 33 |
| 6 | D1: callbacks run outside a sequential lock | reuse of stage 5 by call; refinement proof | `slicing/callback_delivery.rs` | 61 (crate) |

Stages 1–4 use extracted statements (`correspondence/source_sections.rs`), so stage 3 adds the flag
writes but not the fast-path read; stage 5 restores it. Stage 6 is accepted by refinement, not by text inclusion.

## Lessons the example taught

1. `is_monitoring` changes only the lock count, not delivery. Its lines are deletable under C2 and kept under C3.
2. The completion recheck L44-46 is not a race guard. It is deletable even with interleavings. It is a shortcut.
3. Serial registration is a natural earlier stage. Its slice diff is exactly the next-batch handoff.
4. L87 (set flag) and L34-36 (fast path) only delete together. The search found the group by line order luck.
5. L59 needs 6 steps to distinguish. A bound below 6 would delete it wrongly. Margins matter.
6. Contracts that mix optimization state with the core property force the optimization into stage 1.
   Splitting clauses with `// @aux` fixed this.

## What is not covered

Real spin locks, IRQs, implicit `Drop`, heterogeneous `dyn FnOnce`, weak memory, callback re-entry, and panics.
Two CPUs, exclusive critical sections, and sequential callers only. A component proof is not a kernel proof.
