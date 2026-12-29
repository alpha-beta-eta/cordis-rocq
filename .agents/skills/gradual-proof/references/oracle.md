# The run oracle and `slice-search`

An **oracle** answers one question: after deleting some code, does the criterion still hold
under the condition? A slice is only as correct as its oracle. So check the oracle first.

The oracle needs no specification and no proof. The original program is the reference answer:
run the original and the candidate on the same inputs and compare the observations.

## Parts of an oracle

| Part | Content | Options without a verifier |
| --- | --- | --- |
| Environment | How the target runs | Host build with `include!` of the target file; host doubles for external deps; Miri; Kani |
| Inputs (D2, D3) | Which executions to compare | Exhaustive sequences up to a bound on an operation alphabet; existing tests; fuzzing; loom/shuttle for interleavings |
| Observations (D1) | What to record per step | Return values; delivered items; panic; counters in doubles; sanitizer reports |

Rules:

- Add observations in levels: function → internal state → performance. Each level is one D1 step.
- Doubles replace external dependencies only. Put counters in them.
- Load the candidate from its source text. Never let a cache keyed by path, size, or mtime decide what runs
  (Python `__pycache__`, `make`, incremental builds). Deletions keep the file size, so such a cache can
  silently run the original program for every candidate. `slice-search` writes each candidate into a
  fresh directory, but a cache inside the oracle's own work directory is the oracle's responsibility.
- A candidate that does not compile, times out, or emits malformed traces is **invalid**, not "rejected".
- A panic is an observation. Compare it like any other result.
- Choosing what to observe is writing the first draft of the specification.
  The first stage's `ensures` states only this level's observations.

## Oracle self-checks

| Check | How | A failure means |
| --- | --- | --- |
| Non-empty (rules 3, 4) | The original shows the observed behavior under the condition | The check is inactive. Example: observing only "no early delivery" while only CPU 0 reports: the original never delivers, so almost all code is deletable |
| Detection power | Inject a known fault (best: a bug fixed in the project history). The oracle must reject it with a counterexample | Too few inputs or too weak observations |
| Convergence (rule 6) | Increase the bound until the slice stops changing; keep margin >= 1 | The slice may delete required code |
| Cross-check | Compute the same slice with two independent oracles (host run and verifier contract) | Usually a wrong criterion. Example: the contract observes a flag that the host criterion ignores |
| Evidence | Each kept unit has a counterexample, a compile error, or a diagnostic | Kept code without evidence needs review |

`slice-search` runs the first two checks and the margin check automatically. It refuses to search if they fail.

Without a reference answer, a search is only **1-minimal**: deleting any one more unit is rejected.
It can miss groups that only delete together. Remedies:

- Use hierarchical units: delete a whole block first, then its sub-statements.
- Use a static dependency slice as an upper bound. Code outside the bound must be deletable;
  if it is not, the oracle observes more than the criterion. Pair kept code that shares variables and try joint deletion.
- Run several deletion orders and compare. Differences are joint-deletion candidates.

## `slice.toml`

Paths are relative to this file. Unknown keys are errors.
Use TOML literal strings (`'...'`) or multi-line strings (`'''...'''`) for exact text with quotes or indentation.

```toml
language  = "rust"                  # entry in tools/languages.toml; default: by the target's extension
target    = "src/original.rs"       # the pinned, byte-identical target copy
oracle    = "sh oracle.sh"          # shell command; cwd = this file's directory
timeout   = 60                      # seconds per candidate
max_width = 3                       # delete 1..max_width consecutive sibling units per try
units     = "fn-statements"         # default; or "tree", "fn-bodies", "all", "lines 30-90 120-140"
nonempty  = 0                       # step field that must be non-empty (and not "0") somewhere

[[mutant]]                          # at least one; each must be detected with margin >= 1
name = "no-callback"
old  = "(f)();"                     # must occur exactly once in the target
new  = "let _unused = f;"
```

The oracle receives two environment variables:

- `SLICE_CANDIDATE`: absolute path of the candidate source (same file name as the target, fresh directory per run).
- `SLICE_WORK`: a scratch directory for build outputs.

The oracle exits non-zero if the candidate does not build.

## Trace protocol

The oracle prints tab-separated lines on stdout:

```
set <name> <bound> <count>
<name> TAB <input tokens, space-separated> TAB <tags or -> TAB <step> TAB <step> ...
<name> TAB <input tokens> TAB <tags or -> TAB PANIC
```

- One `set` header per input set. `<count>` is the exact number of rows. The tool rejects missing or duplicate rows.
- The number of steps equals the number of input tokens.
- A step is a list of fields separated by `/`. Example: `3,4/0/1` = delivered ids, held locks, lock count.
- Tags come from the **reference** run. Example: `serial` = every registration happens after all
  earlier callbacks are delivered.

## Deletion units

Units come from a tree-sitter syntax tree.

| `units` | Unit | Notes |
| --- | --- | --- |
| `fn-statements` (default) | Statements inside function bodies, nested | Also `else` branches, match arms, `case`/`except`/`catch` clauses, struct-literal fields, statements in closures |
| `tree` | Every unit in the file | Also items (functions, impl blocks, fields). Most item deletions do not compile |
| `fn-bodies`, `all`, `lines A-B ...` | One source line | Code lines only (comments and blank lines are not units) |

### Languages

Each language is one table in [`tools/languages.toml`](../tools/languages.toml): the grammar, the file extensions,
and three lists of tree-sitter node kinds.

| Key | Meaning |
| --- | --- |
| `containers` | Node kinds whose named children are units (blocks, bodies, field lists). Containers themselves are not units |
| `units` | Node kinds that are always units (`else_clause`, `match_arm`, `except_clause`, ...) |
| `functions` | Node kinds whose bodies are "fn-statements" |
| `macro_bodies` | Rust only: macros whose `{ ... }` body is parsed again as Rust (default: `verus`) |
| `pattern_wrap` | Prefix and suffix around a rewrite pattern, so a fragment parses in a statement context |

A child in the `alternative` field after an `else` token is also a unit, so grammars without an
`else_clause` node (Java, Go) still give else branches.

Built-in: `rust`, `c`, `cpp`, `java`, `go`, `javascript`, `typescript`, `python`.
To add a language: add its grammar crate to `tools/Cargo.toml`, one arm in `lang::grammar`, and one table
in `languages.toml`. Find node kinds with `tree-sitter parse` or with `slice-search tree --units tree` on a sample file.

`slice-search tree` prints the number of parse errors. Units near an error can be wrong.
Code inside a re-parsed macro body may use syntax that the grammar does not know (Verus `requires`, `ensures`, `proof`);
those errors are counted separately, and statements in ordinary blocks are still found.

Print the units before a search:

```sh
slice-search tree slice.toml            # indentation = tree depth
```

## Search commands

```sh
slice-search check  slice.toml --fields 0,1 --tag serial
slice-search search slice.toml --fields 0,1 --tag serial [--pairs] [--start prev/slice.rs] [--base FILE] [--out DIR]
slice-search diff   original.rs smaller/slice.rs larger/slice.rs
```

- `--fields` selects the criterion: the step fields to compare. Default: all fields.
- `--tag` selects the condition: compare only inputs whose reference row has the tag. Default: all inputs.
- `--units` overrides the configured unit kind.
- `--pairs` adds the joint-deletion pass (see below).
- `--start` continues from an earlier slice (it must already pass this criterion).
  Use the slice of a stronger criterion as the start for a weaker one.
- `--base FILE` slices a rewritten program P' (see [chain.md](chain.md#rewrite-search)).
  The reference stays the original target P. P' must first equal P under the criterion.

The search is hierarchical delta debugging (HDD):

1. Process the tree level by level, outermost first.
2. In each sibling group, try windows of `max_width` down to 1 consecutive remaining siblings.
   Accept a deletion when the oracle reports equal observations. Restart the group after each success.
3. Children of a deleted unit are gone with it. Children of a kept unit are tried at the next level.
4. Repeat all levels until no deletion succeeds (fixpoint).
5. With `--pairs`: try pairs of kept, non-overlapping units that share a rare identifier
   (one that appears in at most half of the kept units). This is the static-dependency pairing of the remedy list above.
   A successful pair is a **joint-deletion group**. Then go back to step 1.

Each deletion blanks bytes with spaces, so line numbers and byte offsets stay fixed.
The oracle results are cached by candidate text, so repeated windows cost nothing.

Then the tool deletes each kept unit alone and writes the evidence:

```
L59:17-52 expression_statement `state.current_gp.restart(callbacks);`
    K0: R 0 R 1 0 1 (margin 2)
L54:13-70 let_declaration `let current_callbacks = state.current_gp.take_callbacks();`
    invalid alone (build, run, or trace failure); joint-deletion candidate
```

The run fails if a kept unit is deletable alone (not 1-minimal) or if a kept unit's margin is below 1.
`diff` reports the slice diff by line. `(part)` marks a line where only part of the code is added back
(example: an `else` clause on the line `} else {`).

## Limits of the tool

- Units are statements, not expressions. Check `slice-search tree` output on a new code base.
- Only languages with a compiled grammar are supported.
- One deletion order per level. The result is 1-minimal (plus pairs with `--pairs`), not minimal.
- Joint groups larger than two are found only if the pair pass makes progress first.
- Margin checks cover kept units only. To confirm that deleted units stay deletable at longer bounds, search again with a larger bound.
- It does not slice proof code.
- Its output is a candidate. A stage proof must confirm it.
