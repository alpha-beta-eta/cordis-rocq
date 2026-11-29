#!/bin/sh
# Oracle for the VOSTD RCU monitor example. Runs with cwd = this directory.
# It adapts harness.rs (vendored from VOSTD experiments/sync/slicing/harness.rs) to the slice-search trace protocol.
# Step fields: 0 = delivered ids, 1 = callbacks run with a lock held, 2 = lock acquisitions.
set -e

SYNC_TARGET_MONITOR="$SLICE_CANDIDATE" rustc --edition=2021 -A warnings \
    harness.rs -o "$SLICE_WORK/oracle-bin"
# K0: sequential inputs up to length 8. K3: adds interleavings (a, b) up to length 6.
for spec in "K0 8 R01" "K3 6 R01ab"; do
    set -- $spec
    "$SLICE_WORK/oracle-bin" "$2" "$3" > "$SLICE_WORK/oracle-raw"
    echo "set $1 $2 $(wc -l < "$SLICE_WORK/oracle-raw")"
    # Tag `serial`: each registration happens after all earlier callbacks are delivered (K2).
    awk -v set="$1" '{
        ops = $1; input = ""; steps = ""; reg = 0; del = 0; serial = 1
        for (i = 1; i <= length(ops); i++) {
            op = substr(ops, i, 1)
            input = input (i > 1 ? " " : "") op
            if ($2 == "PANIC") continue
            split($(i + 1), f, "/")
            if (op == "R") { if (reg != del) serial = 0; reg++ }
            if (f[1] != "") del += split(f[1], ids, ",")
            steps = steps "\t" $(i + 1)
        }
        if ($2 == "PANIC") { print set "\t" input "\t-\tPANIC"; next }
        print set "\t" input "\t" (serial ? "serial" : "-") steps
    }' "$SLICE_WORK/oracle-raw"
done
