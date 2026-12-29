# Rocq stages

Use this guide when the stage language is Rocq. The built-in profile and the templates
were tested with Rocq 9.3.0. The `coqc` command from that release also works.
Older Coq releases need separate calibration and may need different imports.
This support is a proof backend. It does not add a Rocq grammar to `slice-search`.
For a TS target, slice the TS source and use Rocq for its port and refinement proofs.

## Start with the working template

Copy these three files into one stage directory:

- [stage.v](../templates/stage.v): a state record, an independent replay, construction,
  one-step correctness, induction over every finite operation list, and a witness.
- [stage-rocq.toml](../templates/stage-rocq.toml): acceptance with three logical negatives.
- [rocq-witness.ml](../templates/rocq-witness.ml): an executable check of extracted code.

Build the tools and run the template:

```sh
cargo build --release --manifest-path <skill>/tools/Cargo.toml
stage-check stage-rocq.toml --positive-only
stage-check stage-rocq.toml
```

Use the built binary's path if it is not on `PATH`. Rocq and `ocamlc` must be on `PATH`.
For a compiler at another path, set `STAGE_TOOL=/path/to/rocq`.
For the legacy command, set `tool = "coqc"` and `args = ""` in the stage config.
The default `args = "compile"` belongs to the `rocq` command.

The compiler writes objects and extraction output to the check's output directory.
The witness compiles that run's extracted `.mli` and `.ml`, then runs the OCaml driver.
Negative copies keep the original basename in separate directories.
The positive `.v` file stays unchanged.
The example keeps unary natural numbers during extraction. A machine-integer mapping
needs an explicit range or overflow contract when it replaces unbounded naturals.

The template is an example of stage acceptance. It is not a slice of an existing
program and does not increase a project's slice frontier.
Replace its implementation, replay, observations, witness, and negatives for the target.
The default profile has no generic witness command. A stage needs its own command,
as the template supplies, or it must report that no executable witness ran.

## State the correspondence boundary

For a TS, JS, Rust, or Python target, a `.v` stage is a port, not the original slice.
Keep two separate checks:

1. **Behavior check:** the original and the slice or port have equal observations
   on the oracle inputs. This check preserves bugs too.
2. **Property check:** the stage satisfies the chosen invariant or reference semantics.
   The verifier decides this claim.

A passing bounded behavior check is finite evidence for the port. It is not a
proof of TS or JS execution. Record that missing link in the stage record.
If the original violates the property, preserve the counterexample. Either repair
the original, prove a conditional property, or revise the specification explicitly.
Do not delete the failing behavior and call the result a proof of the original.

Use extraction to run the port under the same oracle trace protocol as the target.
Keep input decoding, output normalization, and abstract identity mapping explicit.
An extracted replacement component also needs an adapter contract: which state it owns,
which effects it requests, and how the host reports success, failure, and completion.
Extraction alone does not prove that adapter or arbitrary plugin callbacks.

## Write the four obligations

| Obligation | Rocq form |
| --- | --- |
| Construction | A concrete `initial`, a theorem `invariant initial`, and a witness for any input premises |
| Preservation | Each operation preserves the invariant and establishes the next call's premises |
| Results | The implementation's observation agrees with a separately defined reference transition |
| Finite sequences | Induction over inputs, generalized over every related starting state |

Keep implementations and references distinct. An equation that compares a function
with itself does not check its results. The template replays the stored operation
history independently, then relates it to the implementation's counter.

For cross-stage refinement, define a relation `R` between concrete and abstract states.
Prove initial relatedness and preservation at each observable operation.
Include return values, failures, and the state after rejected operations when observed.
If one concrete step maps to zero or several abstract steps, state that mapping.

For an asynchronous target, include outstanding work and interference at each modeled
yield point. A deterministic list proof covers only its chosen execution semantics.
Termination of the list interpreter does not prove host callback completion, fairness,
or absence of infinite internal stuttering. Those need separate progress obligations.

## Audit proof dependencies

Use full compilation. Do not use `-vos`, `-vok`, or previously unchecked dependencies
as a substitute for a clean proof build. Build project dependencies in dependency order
with the pinned Rocq version and load-path configuration.

Print assumptions for construction, the arbitrary-input theorem, and each refinement
endpoint. The default profile requires closed-context output and rejects reported
axioms or assumptions. This is an output check, not an inventory of all project theorems.
Review that every required endpoint is audited. `require` checks names in source only.

Rocq permits local `Section` hypotheses without reporting them as global axioms.
Read the quantified premises too. Show that real callers establish them, and give
a concrete inhabitant for the stage's input conditions.

The escape-hatch scan also scans `(* ... *)` comments and strings. Keep the scanned
keywords out of stage comments. Do not suppress the scan to fix a comment warning.
It does not inspect imported source files or replace an assumption audit.
If an existing project depends on accepted axioms, record that boundary explicitly.
Do not add new axioms to make a stage pass.

## Validate negative controls

Use three controls: a wrong result, a missing operation, and a false constructor goal.
Each control must change a temporary copy and fail at its intended proof obligation.
Select `site` from the actual diagnostic, preferably a distinct goal term.
Avoid using only `Error:` or `Unable to unify` as the site.

Rocq stops at its first error. One reported error does not establish that exactly
one obligation fails. The profile has no verified-obligation count or per-theorem
results. Report these limits, even when the stage is accepted.
Syntax errors, missing imports, unknown names, timeouts, and resource failures do not
count as logical rejections. Recalibrate diagnostics after a compiler upgrade.

To repeat the profile checks, run:

```sh
python3 <skill>/scripts/check-rocq.py --stage-check /path/to/stage-check
```

This check uses a temporary directory. It runs the template, its witness, and its
three controls. It also checks that syntax and name failures are refused as evidence,
that a failed executable witness blocks acceptance, and that unfinished proofs are refused.

## Compiler references

- [Rocq commands](https://rocq-prover.org/doc/v9.2/refman/practical-tools/coq-commands.html):
  full compilation, output paths, and the proof-skipping modes.
- [Program extraction](https://rocq-prover.org/doc/v9.2/refman/addendum/extraction.html):
  extraction targets, external realizations, and representation boundaries.
