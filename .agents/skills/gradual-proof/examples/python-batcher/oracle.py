# SPDX-License-Identifier: MPL-2.0
"""Oracle for the batcher example. It prints the slice-search trace protocol.

Run by slice-search with SLICE_CANDIDATE set to the candidate file.
Alphabet: `a` adds the next id, `f` flushes. All sequences up to length 8 (510 inputs).
Step fields: 0 = delivered ids, 1 = value of the `flushed` statistic after the step.
Tag `adds-only`: the input contains no explicit flush (condition K-adds).
"""
import itertools
import os
import sys

BOUND, ALPHABET, SIZE = 8, "af", 2


def load(path):
    # Compile the source text directly. Never let a bytecode cache decide what runs.
    namespace = {"__name__": "candidate"}
    with open(path) as f:
        exec(compile(f.read(), path, "exec"), namespace)
    return namespace["Batcher"]


def run(cls, ops):
    b, next_id, steps = cls(SIZE), 1, []
    for op in ops:
        if op == "a":
            out = b.add(next_id)
            next_id += 1
        else:
            out = b.flush()
        steps.append(",".join(map(str, out)) + "/" + str(getattr(b, "flushed", "-")))
    return steps


def main():
    try:
        cls = load(os.environ["SLICE_CANDIDATE"])
    except Exception:  # a candidate that does not load is invalid
        sys.exit(1)
    inputs = [ops for n in range(1, BOUND + 1) for ops in itertools.product(ALPHABET, repeat=n)]
    print(f"set K {BOUND} {len(inputs)}")
    for ops in inputs:
        tag = "adds-only" if "f" not in ops else "-"
        try:
            steps = "\t".join(run(cls, ops))
        except Exception:
            steps = "PANIC"
        print(f"K\t{' '.join(ops)}\t{tag}\t{steps}")


main()
