# Gradual proof plan: <target>

## 0. Target

| Item | Value |
| --- | --- |
| Repository and commit | |
| Target file(s) and local copy | |
| Hash of the local copy | |
| Configuration (CPUs, features, boot state) | |
| Toolchain (verifier commit, compiler) | |
| End goal, as observations | |

Trust boundary:

| Dependency | Status (contract / trusted / out of scope) | Where its contract lives |
| --- | --- | --- |
| | | |

## 1. Oracle

| Part | Choice |
| --- | --- |
| Environment (how the target runs on the host) | |
| Doubles and their counters | |
| Operation alphabet | |
| Input sets and bounds | |
| Step fields (observation channels) | |
| Tags (conditions) | |
| Mutants (detection power; prefer historical bugs) | |

`slice-search check` result (date, commit):

```
<paste>
```

## 2. Ladder and predictions

| Cell | Criterion (D1, `--fields`) | Condition (D2, `--tag`) | Semantics (D3) | Predicted deletions | Actual deletions | Match? |
| --- | --- | --- | --- | --- | --- | --- |
| | | | sequential | | | |

Review every mismatch.

## 3. Chain

| Step | Coordinate and unit | Slice diff (tool output) | Kept units | Weakest margin | Stage file |
| --- | --- | --- | --- | --- | --- |
| 0 | start | — | | | |

Joint-deletion candidates ("invalid alone" in evidence):

| Lines | Why they go together |
| --- | --- |
| | |

## 4. Stages

| Stage | Accepted? | Verified | Negatives | Refinement link to previous | Record |
| --- | --- | --- | --- | --- | --- |
| 1 | | | | — | |

Slice frontier: <n> consecutive accepted stages.

## 5. Inserted rewrites

| Step | Rule (catalog level) | Cause (tool limit / structure / abstraction) | Sites / closure size | Channels it may change | `slice-search rewrite` result (criterion) | Reslice gain | Provenance |
| --- | --- | --- | --- | --- | --- | --- | --- |
| | | | | | | | |

## 6. Not covered

- <weak memory, real locks, implicit Drop, panics, hardware, original global API, ...>
