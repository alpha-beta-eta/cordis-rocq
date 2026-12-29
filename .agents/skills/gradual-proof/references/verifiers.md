# Verifier profiles

`stage-check` is verifier-neutral. A **profile** tells it how to run one verifier and how to read the output.
Built-in profiles live in `../profiles/` and are embedded in the binary when you build it (rebuild after editing one).
`stage-check --profiles` lists them with their test status.

| Profile | Tool | Status | Reads counts | Per-function results | Witness |
| --- | --- | --- | --- | --- | --- |
| `verus` | Verus | tested | JSON: verified, errors | yes | `--compile`, then run |
| `kani` | Kani | untested | `Complete - N successfully verified harnesses, M failures` | no (per harness) | none |
| `prusti` | Prusti | untested | count of `[Prusti: verification error]` | no | compiled binary |
| `rocq` | Rocq | tested: 9.3.0 | count of reported `Error:` messages (stops at the first) | no | template: extracted OCaml |
| `fstar` | F* | untested | count of `* Error` | no | none |
| `framac-wp` | Frama-C WP | untested | `Proved goals: A / B` | no | `cc`, then run |

"Untested" means the profile follows the tool's documented output, but nobody has run it with this tool yet.
Before you use one, calibrate it:

```sh
stage-check stage.toml --positive-only     # shows the parsed counts and the last output lines
```

Then run one negative by hand and check that `expect` and `site` match the real diagnostic.
Override any key in the stage's `[override]` table. When a profile works, change its `status` and keep it.

## Profile keys

Profiles are TOML files in `../profiles/`. Unknown keys are errors. A stage's `[override]` table replaces keys.

| Key | Meaning |
| --- | --- |
| `status` | What was tested, with which version. Shown by `stage-check --profiles` |
| `tool`, `args` | Values for `{tool}` and `{args}`. A stage sets `tool`/`args`, or `$STAGE_TOOL` (`$VERUS` for the verus profile) |
| `verify` | Command for negatives (and positives, unless `positive` is set). Placeholders: `{tool} {args} {file} {out} {dir} {stem}`; paths are shell-quoted |
| `positive` | Optional command for the positive run (example: Verus also compiles the witness) |
| `witness` | Optional command that runs the executable witness. A stage sets `witness = false` to skip it |
| `env` | Table of environment variables for every command |
| `cwd` | Working directory, relative to the stage config (default: the config's directory) |
| `report` | `"verus-json"` (parsed with serde_json: counts and per-function results) or `"text"` |
| `diagnostics` | `"stderr"`, `"stdout"`, or `"both"` (default): where `expect`, `site`, and `forbid` are searched |
| `verified`, `errors` | Regexes with one capture group: the verified / failure count (the last match counts) |
| `errors_count` | Regex: the number of matches is the failure count |
| `ratio` | Regex with two capture groups A and B: verified = A, failures = B − A |
| `success_contains`, `positive_forbid` | Texts that the positive output must / must not contain (example: F*'s `All verification conditions discharged successfully`) |
| `exact_count` | If true, a negative must verify exactly one obligation fewer than the positive (default: true for `verus-json`) |
| `expect` | Default diagnostic texts for negatives; any one must appear. A negative's own `expect` replaces them |
| `forbid` | Texts that make a rejection invalid (parse errors, name errors, timeouts, resource limits, crashes) |
| `cheat`, `comment` | Regexes for escape hatches that the positive source must not contain (outside the `comment` line markers) |
| `contradiction` | Marker texts; a stage needs a negative whose `new` contains one (unless `allow_no_contradiction = true`) |
| `copy` | Where negative copies go: `"out"`, `"out-rust"` (and make `#[path]`/`include!` absolute), `"out-dir"` (same file name in its own directory; for languages where the module name is the file name), `"sibling"` (next to the original, removed after the run; for relative includes) |

## What a profile cannot check

`stage-check` prints a warning for each weaker check. Report them.

- No error count → "exactly one failure" is not checked; the `site` check carries the weight.
- No verified count → "one obligation fewer" is not checked.
- A compiler that stops at its first error does not count all failed obligations.
- No per-function results → `require` only checks that the names exist in the source.
- No witness command → no executable check of the stage.

## How the four obligations map to each verifier

The stage structure is the same everywhere: target code, an abstract snapshot, invariants,
reference transitions, contracts, a reference replay, a driver over arbitrary finite inputs,
a constructor control, and a witness.

| Verifier | Obligation 4 (every finite sequence) | Contradiction control | Notes |
| --- | --- | --- | --- |
| Verus | `while` loop with `invariant ... expected == replay(initial, ops@, i)` | `assert(false)` after construction | See [verus.md](verus.md) |
| Prusti | `while` loop with `body_invariant!` | `prusti_assert!(false);` | Pure functions for the snapshot |
| Kani | Not by itself: a harness checks inputs up to its unwind bound | `assert!(false);` | Record the bound and every `kani::assume` as D2. Use Kani for bounded stages or as a second oracle; say "bounded" in the record |
| Rocq | A theorem by induction on the input list, with a state relation to the replay | A false goal at a concrete constructor | See [rocq.md](rocq.md) and [stage.v](../templates/stage.v). A source-language port needs a separate correspondence link |
| F* | A recursive lemma over the input list, or a loop with an invariant in `ST` | `assert False` | Module name = file name (`copy = out-dir`) |
| Frama-C WP | `loop invariant` / `loop variant` in ACSL on the driver loop | `//@ assert \false;` | Frama-C exits 0 even with unproved goals; the profile reads the goal ratio |

For a target that is not in the verifier's language (example: a Python target, Rocq stages),
each stage is a port. Keep the run oracle as the bridge: run the port's executable form (or an extracted
program) through the same trace protocol and compare it with the target, as a level-D rewrite step.

## Writing a new profile

1. Copy the closest profile into your project, for example `my-tool.toml`, and set `profile = "my-tool.toml"`.
2. Fill `status`, `verify`, `report = "text"`, and at least one count regex (`errors`, `errors_count`, or `ratio`).
3. Run `--positive-only` on a stage that should pass. Check the counts.
4. Add `expect` from a real failure message, and `forbid` for messages that are not logical failures
   (parse errors, unknown names, timeouts, out-of-resource, crashes).
5. List the tool's escape hatches in `cheat` (regexes, for example `'\badmit\b'`), and its line comment marker in `comment`.
6. Set `contradiction` to the tool's way of asserting false.
7. Run the full check with three negatives. Change `status` to what you tested.
