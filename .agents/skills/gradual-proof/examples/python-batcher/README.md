# Worked example: a Python batcher (slicing only)

A small, self-contained example that shows the slicing half of the method on a language
other than Rust. `batcher.py` has a core mechanism (deliver a batch of `size` items),
a fast path (`dirty`), and a statistic (`flushed`).

| File | Purpose |
| --- | --- |
| `batcher.py` | The pinned target |
| `oracle.py` | Runs a candidate on every sequence over `a` (add) and `f` (flush) up to length 8, and prints the trace protocol |
| `slice.toml` | `language = "python"`, one mutant, one rewrite rule |

Run from this directory:

```sh
slice-search check   slice.toml --fields 0
slice-search tree    slice.toml                              # 16 units from the Python grammar
slice-search search  slice.toml --fields 0 --tag adds-only --pairs
slice-search search  slice.toml --fields 0 --pairs           # C1: delivered ids
slice-search search  slice.toml --fields 0,1 --pairs         # C2: plus the statistic
slice-search rewrite slice.toml --fields 0,1
```

## Results (2026-11-02)

| Cell | Kept / 16 | Deleted |
| --- | --- | --- |
| C1 / adds-only | 9 | `self.flushed = 0`, `self.dirty = False` (init), `self.dirty = True`, the fast path `if not self.dirty: return []`, `self.dirty = False` (flush), `self.flushed += 1` |
| C1 / all inputs | 9 | the same |
| C2 / all inputs | 16 | nothing |

Chain: C1/adds-only → C1/all has an **empty slice diff**, so the condition step merges into its neighbor
(rule: "a step with an empty diff merges"). C1 → C2 adds back `L12-13, L17, L24-25, L28-29`:
the whole `dirty` mechanism and the counter, as one step.

What the slices say:

1. Delivery does not depend on `dirty` at all. A flush of an empty batch returns `[]` with or without the fast path.
2. The fast path matters only to the statistic: without it, an empty flush increments `flushed`.
3. So a first proof stage can prove batch delivery with 9 statements, and a second stage adds the
   flag and the counter, with the invariant `dirty == (len(items) > 0)`.

The rewrite `local-size` (level A) is ACCEPTED under C2: it preserves both channels.

## Proving the stages

Python has no verifier among the built-in profiles. Two options:

- Use a Python verifier (for example Nagini) and write a profile for it (see `references/verifiers.md`).
- Port each slice to a verified language as a level-D rewrite (for example a Verus stage from `templates/stage.rs`),
  and keep the oracle as the differential check between the port and the Python slice.

## A pitfall this example found

The first run deleted nothing. Each candidate had the same path and the same size as the original
(blanking keeps the size), and Python's `__pycache__` validates by path, size, and mtime in seconds.
So every candidate ran the original bytecode. Only the mutant, which has a different size, was "seen".
`slice-search` now writes each candidate into a fresh directory, and this oracle compiles the source text itself.
Check any oracle for caches keyed by path or mtime.
