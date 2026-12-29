# Stage <n>: <name>

| Item | Value |
| --- | --- |
| File | |
| Previous stage | |
| Coordinate changed | D? — <one unit> |
| Condition (inputs allowed) | |
| Semantics (interleavings, memory model) | |
| Boundary (adapters, contracts) | |

## Property

<What this stage proves, in observations. One sentence per clause.>

## Premises

| Premise | Where the original code establishes it | Status (proved / contract / trusted) |
| --- | --- | --- |
| | | |

## Slice diff

<Tool output: `slice-search diff <orig> <prev> <this>`. Or: rewrite rules undone, with provenance.>

## Proof diff

| Change | Lines | Reason |
| --- | --- | --- |
| New invariant clause | | |
| New or changed contract clause | | |
| Solver resources (per function, `--verify-function`) | before → after | |

## Acceptance

Command:

```sh
stage-check <stage.toml>
```

```
<paste ACCEPTED report>
```

Refinement link to previous stage (if the step is not pure deletion): <file, result>.
Host differential (if claimed): <inputs, result, detection check>.

## Not covered

- <list>
