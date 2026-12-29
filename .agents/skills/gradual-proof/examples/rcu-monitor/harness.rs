// SPDX-License-Identifier: MPL-2.0
//! Execute a candidate slice of the pinned target monitor and print observations.
//! The slicing script compiles this file once per candidate.
//! This checks finite traces. It does not verify kernel locking or quiescence.
extern crate alloc;

use std::cell::{Cell, RefCell};
use std::panic::{catch_unwind, AssertUnwindSafe};

thread_local! {
    static CPU: Cell<u64> = const { Cell::new(0) };
    static HELD: Cell<usize> = const { Cell::new(0) };
    static LOCKS: Cell<usize> = const { Cell::new(0) };
    /// The other CPU's report runs before the next lock acquisition.
    static INTERLEAVE: Cell<Option<u64>> = const { Cell::new(None) };
    static MONITOR: Cell<*const monitor::RcuMonitor> = const { Cell::new(std::ptr::null()) };
    /// Delivered ids, and the lock depth at each call.
    static OUTPUT: RefCell<Vec<(u64, usize)>> = const { RefCell::new(Vec::new()) };
}

mod prelude {}
mod cpu {
    use std::sync::atomic::{AtomicU8, Ordering};
    pub type CpuId = u64;
    pub struct CpuSet(u8);
    impl CpuSet {
        pub fn new_empty() -> Self {
            Self(0)
        }
        pub fn is_full(&self) -> bool {
            self.0 == 3
        }
    }
    pub struct AtomicCpuSet(AtomicU8);
    impl AtomicCpuSet {
        pub fn new(set: CpuSet) -> Self {
            Self(AtomicU8::new(set.0))
        }
        pub fn add(&self, cpu: CpuId, order: Ordering) {
            assert!(cpu < 2);
            self.0.fetch_or(1 << cpu, order);
        }
        pub fn load(&self, order: Ordering) -> CpuSet {
            CpuSet(self.0.load(order))
        }
        pub fn store(&self, set: &CpuSet, order: Ordering) {
            self.0.store(set.0, order);
        }
    }
    pub trait PinCurrentCpu {
        fn current_cpu(&self) -> CpuId {
            crate::CPU.with(|cpu| cpu.get())
        }
    }
}
mod task {
    pub mod atomic_mode {
        pub trait AsAtomicModeGuard {
            fn as_atomic_mode_guard(&self) -> &Self {
                self
            }
        }
    }
}
mod sync {
    use std::ops::{Deref, DerefMut};
    use std::sync::{Mutex, MutexGuard};
    pub struct SpinLock<T>(Mutex<T>);
    pub struct Guard<'a, T>(MutexGuard<'a, T>);
    impl<T> SpinLock<T> {
        pub fn new(value: T) -> Self {
            Self(Mutex::new(value))
        }
        pub fn disable_irq(&self) -> &Self {
            self
        }
        pub fn lock(&self) -> Guard<'_, T> {
            // The other CPU runs between this CPU's fast-path load and its lock acquisition.
            if let Some(other) = crate::INTERLEAVE.with(|hook| hook.take()) {
                crate::report_on(other);
            }
            let guard = self.0.lock().unwrap();
            crate::LOCKS.with(|locks| locks.set(locks.get() + 1));
            crate::HELD.with(|held| held.set(held.get() + 1));
            Guard(guard)
        }
    }
    impl<T> Deref for Guard<'_, T> {
        type Target = T;
        fn deref(&self) -> &T {
            &self.0
        }
    }
    impl<T> DerefMut for Guard<'_, T> {
        fn deref_mut(&mut self) -> &mut T {
            &mut self.0
        }
    }
    impl<T> Drop for Guard<'_, T> {
        fn drop(&mut self) {
            crate::HELD.with(|held| held.set(held.get() - 1));
        }
    }
    impl<T> crate::task::atomic_mode::AsAtomicModeGuard for Guard<'_, T> {}
    impl<T> crate::cpu::PinCurrentCpu for Guard<'_, T> {}
}
#[allow(unused)]
mod monitor {
    include!(env!("SYNC_TARGET_MONITOR"));
}

fn report_on(cpu: u64) {
    let saved = CPU.with(|current| current.replace(cpu));
    let monitor = MONITOR.with(|monitor| monitor.get());
    // The host trace has no readers. This is not a proof about the kernel caller.
    unsafe { (*monitor).finish_grace_period() };
    CPU.with(|current| current.set(saved));
}

/// Run one operation sequence:
/// `R` registers the next id; `0` and `1` report on that CPU;
/// `a` and `b` report on CPU 0 and 1, and the other CPU reports before the lock acquisition.
/// Return, for each step: delivered ids, how many of them ran with a lock held, and lock count.
fn explore(ops: &str) -> Vec<(Vec<u64>, usize, usize)> {
    let monitor = monitor::RcuMonitor::new();
    MONITOR.with(|cell| cell.set(&monitor));
    let (mut next, mut steps) = (1, Vec::new());
    for op in ops.chars() {
        LOCKS.with(|locks| locks.set(0));
        match op {
            'R' => {
                let id = next;
                next += 1;
                monitor.after_grace_period(move || {
                    let held = HELD.with(|held| held.get());
                    OUTPUT.with(|output| output.borrow_mut().push((id, held)));
                });
            }
            'a' | 'b' => {
                let (cpu, other) = if op == 'a' { (0, 1) } else { (1, 0) };
                INTERLEAVE.with(|hook| hook.set(Some(other)));
                report_on(cpu);
                // The fast path took no lock. The other report then follows in sequence.
                if let Some(other) = INTERLEAVE.with(|hook| hook.take()) {
                    report_on(other);
                }
            }
            cpu => report_on(cpu.to_digit(10).unwrap() as u64),
        }
        let delivered: Vec<(u64, usize)> = OUTPUT.with(|output| output.borrow_mut().drain(..).collect());
        let held = delivered.iter().filter(|(_, held)| *held != 0).count();
        steps.push((delivered.into_iter().map(|(id, _)| id).collect(), held, LOCKS.with(|l| l.get())));
    }
    MONITOR.with(|cell| cell.set(std::ptr::null()));
    steps
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let mut args = std::env::args().skip(1);
    let limit: usize = args.next().unwrap().parse().unwrap();
    let alphabet: Vec<char> = args.next().unwrap().chars().collect();
    let mut frontier = vec![String::new()];
    for _ in 0..limit {
        frontier = frontier.iter().flat_map(|s| alphabet.iter().map(move |op| format!("{s}{op}"))).collect();
        for ops in &frontier {
            for cell in [&HELD, &LOCKS] {
                cell.with(|value| value.set(0));
            }
            INTERLEAVE.with(|hook| hook.set(None));
            OUTPUT.with(|output| output.borrow_mut().clear());
            // One line per sequence: ops, then per step `ids/held/locks`, separated by spaces.
            match catch_unwind(AssertUnwindSafe(|| explore(ops))) {
                Ok(steps) => {
                    let text: Vec<String> = steps.iter().map(|(ids, held, locks)| {
                        let ids: Vec<String> = ids.iter().map(u64::to_string).collect();
                        format!("{}/{held}/{locks}", ids.join(","))
                    }).collect();
                    println!("{ops} {}", text.join(" "));
                }
                Err(_) => println!("{ops} PANIC"),
            }
        }
    }
}
