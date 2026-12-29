// Pinned target: <commit> <path>.
// Stage <n>: <name>. Coordinate changed from stage <n-1>: <Dk, one unit>.
// Slice: keeps <original lines>; deletes <original lines>. Rewrites: <catalog rules, or none>.
// Trust boundary: <adapters and contracts this stage assumes>.
//
// This template is a complete, verifiable toy stage (a one-slot mailbox).
// Replace the target parts and keep the structure:
//   target statements -> snapshot view -> invariants -> transitions -> contracts
//   -> replay -> reference_closed -> run_trace driver -> construction_control -> witness.
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------- target statements
// Keep original statements byte-identical where the slice keeps them.

pub struct Mailbox {
    slot: Option<u64>,
}

// ---------------------------------------------------------------- observable state

/// The state that the criterion observes, at entry and exit of each operation.
pub ghost struct Snapshot {
    pub slot: Option<u64>,
}

impl View for Mailbox {
    type V = Snapshot;

    closed spec fn view(&self) -> Snapshot {
        Snapshot { slot: self.slot }
    }
}

/// Stage flag (D2 condition). `true`: a put happens only when the slot is empty.
pub const SERIAL: bool = true;

impl Snapshot {
    /// Core invariant: what this stage's criterion needs.
    pub open spec fn core_inv(self) -> bool {
        true
    }

    /// Full invariant. Later stages add clauses here, one mechanism at a time.
    pub open spec fn inv(self) -> bool {
        self.core_inv()
    }

    /// Reference transitions. They define correct results independently of the code.
    pub open spec fn after_put(self, v: u64) -> Self {
        Snapshot { slot: Some(v) }
    }

    pub open spec fn after_take(self) -> Self {
        Snapshot { slot: None }
    }
}

impl Mailbox {
    pub fn new() -> (out: Self)
        ensures
            out@.inv(),
            out@.slot is None,
    {
        Mailbox { slot: None }
    }

    pub fn is_empty(&self) -> (out: bool)
        ensures
            out == (self@.slot is None),
    {
        self.slot.is_none()
    }

    /// # Verified Properties
    /// - The value enters the slot.
    pub fn put(&mut self, v: u64)
        requires
            old(self)@.inv(),
            SERIAL ==> old(self)@.slot is None,
        ensures
            final(self)@.inv(),
            final(self)@ == old(self)@.after_put(v),
    {
        self.slot = Some(v);
    }

    /// # Verified Properties
    /// - The result is exactly the value that the slot held.
    pub fn take(&mut self) -> (out: Option<u64>)
        requires
            old(self)@.inv(),
        ensures
            final(self)@.inv(),
            final(self)@ == old(self)@.after_take(),
            out == old(self)@.slot,
    {
        let out = self.slot;
        self.slot = None;
        out
    }
}

// ---------------------------------------------------------------- arbitrary finite sequences

/// Reference state after the first `n` operations. `(true, v)` = put v; `(false, _)` = take.
pub open spec fn replay(initial: Snapshot, ops: Seq<(bool, u64)>, n: nat) -> Snapshot
    decreases n,
{
    if n == 0 {
        initial
    } else {
        let before = replay(initial, ops, (n - 1) as nat);
        let op = ops[n - 1];
        if op.0 {
            if SERIAL && !(before.slot is None) {
                before
            } else {
                before.after_put(op.1)
            }
        } else {
            before.after_take()
        }
    }
}

/// Each reference transition preserves the invariant.
proof fn reference_closed(before: Snapshot, v: u64)
    requires
        before.inv(),
    ensures
        before.after_put(v).inv(),
        before.after_take().inv(),
{
}

/// Each call establishes the next call's precondition.
/// The loop proves the result relation for every finite input.
pub fn run_trace(ops: &Vec<(bool, u64)>) {
    let mut m = Mailbox::new();
    let ghost initial = m@;
    let ghost mut expected = initial;
    let mut i = 0;
    while i < ops.len()
        invariant
            i <= ops.len(),
            m@.inv(),
            expected.inv(),
            m@ == expected,
            expected == replay(initial, ops@, i as nat),
        decreases ops.len() - i,
    {
        let op = ops[i];
        proof {
            reference_closed(expected, op.1);
        }
        if op.0 {
            if !SERIAL || m.is_empty() {
                m.put(op.1);
                proof {
                    expected = expected.after_put(op.1);
                }
            }
        } else {
            let ghost batch = expected.slot;
            let out = m.take();
            assert(out == batch);
            proof {
                expected = expected.after_take();
            }
        }
        i = i + 1;
    }
    assert(m@ == replay(initial, ops@, ops.len() as nat));
}

/// A satisfiable constructor must not prove an arbitrary contradiction.
pub fn construction_control() {
    let m = Mailbox::new();
    assert(m@.inv());
    // @contradiction-control
}

} // verus!

/// Executable witness: a concrete input that exercises every operation.
fn main() {
    construction_control();
    run_trace(&vec![(true, 7), (true, 8), (false, 0), (true, 9), (false, 0), (false, 0)]);
}
