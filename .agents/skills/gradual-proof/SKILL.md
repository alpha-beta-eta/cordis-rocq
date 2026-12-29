---
name: gradual-proof
description: Formally verify an EXISTING program step by step, in any language and with any verifier (Verus, Kani, Prusti, Rocq/Coq, F*, Frama-C, or a custom one). Program slicing defines each step, a run oracle checks each slice against the original program, and the verifier proves each slice as a stage that is accepted only with negative controls. Use this skill when asked to prove existing code incrementally, to split a large proof into stages, to choose the next proof step, to measure proof progress honestly, or to decide which code a simplified proof may omit. It does not apply to writing a new verified program from scratch or to fixing a single failing lemma.
---

# Gradual proof by program slicing

A gradual proof proves a simplified version of a program first.
Then it adds the original code back, one unit at a time, and proves each version again.
This skill makes each version a **slice** of the original program:
the original program with some code deleted (or rewritten by a rule from a catalog).
A slice must keep the behavior that a **criterion** observes, under a stated **condition** on inputs.

The method has two directions on the same chain:

```
Discovery (top down, by deletion):  P = S_n -> ... -> S_2 -> S_1      the run oracle decides
Proof     (bottom up, by addition): S_1 -> S_2 -> ... -> S_n = P      the verifier decides
```

The original program is the reference answer. Each "this code is not needed" claim is
therefore checkable by running the original and the candidate on the same inputs.
You (the LLM) propose criteria, conditions, rewrites, and invariants.
**The oracle and the verifier decide. Your proposal never decides a result.**

The method needs two things for the target: a way to **run** it (or a model of it) on many inputs,
and a **verifier** for the language of the stages. Slicing works without any verifier.
Slicing needs a tree-sitter grammar for the target's language (eight are built in; adding one is a small, data-driven change).

## When to read which file

| Need | File |
| --- | --- |
| The six coordinates (D1–D6), units, and rules 1–8 | [references/dimensions.md](references/dimensions.md) |
| Build and self-check a run oracle; `slice.toml`, languages, trace protocol | [references/oracle.md](references/oracle.md) |
| Order a slice chain; barriers, nested calls, side effects, rewrites, rewrite search | [references/chain.md](references/chain.md) |
| Write and accept one stage; `stage.toml`; connect stages; progress | [references/acceptance.md](references/acceptance.md) |
| Verifier profiles: how each verifier maps to the four obligations; writing a new profile | [references/verifiers.md](references/verifiers.md) |
| Verus-specific patterns and pitfalls | [references/verus.md](references/verus.md) |
| Rocq stages, assumption audits, extraction, and source correspondence | [references/rocq.md](references/rocq.md) |
| Worked example, Rust + Verus (a kernel RCU monitor, six proved stages) | [examples/rcu-monitor/README.md](examples/rcu-monitor/README.md) |
| Worked example, Python (slicing only) | [examples/python-batcher/README.md](examples/python-batcher/README.md) |
| Templates: Verus and Rocq stages, acceptance configs, stage record, chain plan | [templates/](templates/) |

## Tools

One Cargo crate in [tools/](tools/) with two binaries. `<skill>` is the directory of this file.

```sh
cargo build --release --manifest-path <skill>/tools/Cargo.toml
# binaries: <skill>/tools/target/release/slice-search and stage-check
# or install them on PATH:  cargo install --path <skill>/tools
```

| Tool | Purpose | Result |
| --- | --- | --- |
| `slice-search check slice.toml` | Oracle self-check: baseline, non-empty, detection power, margin | pass or a stated failure |
| `slice-search tree slice.toml` | Print the deletion units (syntax tree) and the parse-error count | indented unit list |
| `slice-search search slice.toml --fields F --tag T [--pairs]` | Coarse-to-fine deletion over the syntax tree under one (criterion, condition); optional joint-deletion pairs | candidate slice, `evidence.txt`, `summary.txt` |
| `slice-search rewrite slice.toml --fields F [--reslice]` | Apply each catalog rewrite rule at each site; the oracle judges each use against the original | accepted / rejected (with counterexample) / invalid per site; provenance; slice gain |
| `slice-search diff <orig> <small> <large>` | Slice diff between two nested slices | code that the larger slice adds back, by line |
| `stage-check stage.toml` | Accept one stage with a verifier profile: escape-hatch scan, complete positive run, witness, logical negatives | `ACCEPTED` or `REJECTED: <reason>` |
| `stage-check stage.toml --positive-only` | Calibrate a profile on a new tool or version | parsed counts and the last output lines |
| `stage-check --profiles` | List built-in profiles and their test status | table |

Configs and profiles are TOML; unknown keys are errors, so a typo never silently changes a check.

**Languages** (`language =` in `slice.toml`, or by file extension): `rust` (also code inside `verus! { }`),
`c`, `cpp`, `java`, `go`, `javascript`, `typescript`, `python`. Parsing uses tree-sitter grammars;
each language is one table in [tools/languages.toml](tools/languages.toml). The oracle is any shell command,
so it can build and run the target however the project needs.

**Verifiers** (`profile =` in `stage.toml`): `verus` and `rocq` (tested), `kani`, `prusti`, `fstar`,
`framac-wp` (written from documented output formats, untested here), or a profile file you write.
Calibrate an untested profile with `--positive-only` before you trust it.

## Workflow

Do the phases in order. Record each phase's output before you start the next one.
Use [templates/chain-plan.md](templates/chain-plan.md) as the working record.

### Phase 0. Pin the target

1. Pin the commit, the file paths, the build configuration, and the hardware/model configuration.
2. Keep a byte-identical local copy of the target file. Record its hash.
3. Write the trust boundary: which dependencies are contracts, which are trusted, which are out of scope.
4. Write the end goal as observations, not as "the module is correct".
5. Choose the stage language and verifier. If the target language has no verifier, the stages are a
   port (a level-D rewrite); the oracle then also serves as the differential check between port and target.

### Phase 1. Build the run oracle

The oracle runs a candidate program and prints observations. It needs no proof and no specification.

1. **Environment.** Build or load the candidate source directly (for example `include!`, `#include`, `exec`).
   Replace only external dependencies with host doubles. Never replace target code.
   Never let a cache keyed by path or mtime decide what runs.
2. **Observations (D1).** Start with externally visible results. Add internal state, then performance.
   Put counters in the doubles so side effects become visible (lock count, held locks, allocations).
3. **Inputs (D2, D3).** Enumerate all operation sequences up to a bound on a small alphabet.
   Do not sample. Add interleaving points as extra operations.
4. **Tags (D2 conditions).** Let the oracle tag each input (for example `serial`) from the reference run.
5. Write `slice.toml` and run `slice-search check`. It must pass all four self-checks:
   non-empty, detection power (at least one mutant, ideally a historical bug), margin >= 1, complete trace sets.

Details: [references/oracle.md](references/oracle.md).

### Phase 2. Choose the ladder and predict

1. List criteria from weak to strong (D1). Each stronger criterion must imply the weaker one.
   The weakest criterion must require progress. "No error" alone is degenerate.
2. List conditions from strong to weak (D2). Keep execution semantics (D3) fixed at first.
3. **Predict** the slice for each cell before you run the search. Write the prediction down.
   A matching prediction is not evidence. A mismatch marks code to review.

### Phase 3. Compute slices (top down)

1. Run `slice-search tree` and check that the units match the code structure.
2. Run `slice-search search --pairs` for each (criterion, condition) cell. Start with the strongest cell.
   Use its `slice.rs` as `--start` for weaker cells (code deletable under C' is deletable under C when C' implies C).
3. Read `evidence.txt`. Each kept unit must have a distinguishing input with margin >= 1,
   or be marked "invalid alone" (a joint-deletion candidate). Name each joint group as a mechanism.
4. Order the cells into a chain where each step changes **one coordinate by one unit**.
   Compute each slice diff with `slice-search diff`. A step with an empty diff merges into a neighbor.
   A step with a large diff needs an intermediate cell or another path.
5. If deletion alone cannot reach a useful slice (code must move, a call site needs its own copy,
   the verifier rejects a construct), write catalog rules and run `slice-search rewrite --reslice`.
   An accepted rule becomes its own chain step P → P'; slice P' with `search --base`.
6. Treat all results as **candidates**. Bounded checks never replace an inductive proof.

Details: [references/chain.md](references/chain.md).

### Phase 4. Prove each stage (bottom up)

For each cell, starting at the smallest slice:

1. Save the stage as one checked-in source file. Start from a template:
   [templates/stage.rs](templates/stage.rs) (Verus), or
   [templates/stage.v](templates/stage.v) with [templates/stage-rocq.toml](templates/stage-rocq.toml) (Rocq).
   For Rocq, read [references/rocq.md](references/rocq.md) before writing the stage.
   For other verifiers, keep the same parts (see [references/verifiers.md](references/verifiers.md)).
   A stage contains the slice statements, the contracts, the invariant, a reference replay,
   an arbitrary-length driver, a constructor control, and a run witness.
2. Prove the four obligations:
   1. The constructor establishes the invariant from satisfiable inputs.
   2. Each operation preserves the invariant **and establishes the next call's precondition**.
   3. Each operation's result is correct against the reference replay.
   4. A loop invariant (or an induction over the input list) extends 1–3 to every finite operation sequence.
3. Write `stage.toml` with a profile and at least three logical negatives
   (one must be the profile's contradiction marker, for example `assert(false)` after construction).
4. Run `stage-check`. Only `ACCEPTED` counts. Read its warnings: they name the checks the profile cannot make.
5. Write the stage record ([templates/stage-record.md](templates/stage-record.md)): slice diff and proof diff.

### Phase 5. When a stage fails, classify the cause

| Diagnostic | Class | Action |
| --- | --- | --- |
| The verifier rejects a construct (for example `dyn FnOnce` in Verus, implicit destructors, unsupported library calls) | Tool limit | Write or take a catalog rule (A/B). Check it with `slice-search rewrite`. Insert it as its own chain step |
| The slice needs moved, inlined, or specialized code | Structure | Write one refactoring rule. `slice-search rewrite` tries it at each site; the oracle accepts or rejects each use |
| The proof is too hard at this representation | Abstraction | A human proposes an abstraction function α. Add a refinement step (D6 or D3) |
| The invariant is too weak | Proof | Strengthen the invariant. Record it in the proof diff. Do not change the slice |

Do not read a tool limit as "the property cannot be expressed".
Do not read a failed negative as "the original code has a reachable bug".
Details: [references/chain.md](references/chain.md#rewrites).

### Phase 6. Connect stages and measure progress

1. For a pure-deletion step, check textual inclusion: the next stage contains the previous stage's statements.
2. For every other step (rewrite, interface, data, semantics), write a refinement proof that
   runs both stages on the same inputs and proves equal observations. Accept it with `stage-check`.
3. Report progress as the **slice frontier**: the number of consecutive accepted stages from stage 1.
   Do not report a percentage. Matching line counts do not show matching semantics.

Details: [references/acceptance.md](references/acceptance.md#progress).

## Hard rules

1. One step changes one coordinate by one unit. Example: add a contract in one step and check it is
   consistent (a three-call probe); add the new obligation in the next step.
2. The slice diff comes from a tool, not from a hand-written list.
3. Every cell passes the non-empty check. Every oracle passes the detection-power check.
4. Bounded evidence needs margin >= 1. Record the convergence length.
5. Criteria only grow stronger along the chain. Never swap a criterion for an unrelated one.
6. Never add an escape hatch without user approval: `admit`, `assume`, `Admitted`, `axiom`,
   `external_body`, `{:verify false}`, `#[trusted]`, and their kind. The profile's `cheat` list scans for them;
   use the verifier's own strict mode as well (for example Verus `--no-cheating`).
7. Compile errors, timeouts, empty output, and resource limits are never valid rejections.
8. Negative controls modify a temporary copy only. The positive source stays unchanged.
9. Every edit passes the criterion check again, including "harmless" cleanups.
   Example: deleting an unused binding can remove a quantifier trigger.
10. A trusted dependency stays trusted. A passing stage does not make it "proved".
11. A profile marked UNTESTED is a draft. Calibrate it (`--positive-only`, one negative by hand) before you report results from it.

## How to report results

- Say which entry point, which commit, which verifier version, and which profile produced each number.
- Say the scope of each stage: configuration, condition, semantics, boundary.
- List what is not covered (for example: weak memory, real locks, destructors, panics, unbounded inputs for a bounded checker).
- A component proof is not a proof of the original system. Say so.
- Keep failed and unknown results as they are. Do not round them to "done".
