//! Run candidates through the user's oracle and compare them with the original program.

use crate::{
    config::SliceConfig,
    traces::{self, Criterion, Difference, Traces},
};
use anyhow::{bail, Context, Result};
use std::{
    collections::{hash_map::DefaultHasher, HashMap},
    fs,
    hash::{Hash, Hasher},
    path::PathBuf,
    process::{Command, Stdio},
    time::Duration,
};
use wait_timeout::ChildExt;

#[derive(Clone, Debug, PartialEq)]
pub enum Verdict {
    /// Build, run, timeout, or trace failure. Never a valid rejection.
    Invalid,
    /// Equal observations under the criterion.
    Same,
    Differs(Difference),
}

pub struct Oracle<'a> {
    pub cfg: &'a SliceConfig,
    pub crit: &'a Criterion,
    pub work: PathBuf,
    /// Oracle runs (cached repeats are not counted).
    pub runs: usize,
    cache: HashMap<u64, Verdict>,
    reference: Option<Traces>,
}

impl<'a> Oracle<'a> {
    pub fn new(cfg: &'a SliceConfig, crit: &'a Criterion, work: PathBuf) -> Self {
        Oracle { cfg, crit, work, runs: 0, cache: HashMap::new(), reference: None }
    }

    /// Run one candidate. A fresh directory per run: deletions keep the file size, so a cache keyed by
    /// path, size, and mtime (for example Python's __pycache__) would otherwise run an old program.
    fn run(&mut self, text: &str) -> Result<Option<Traces>> {
        self.runs += 1;
        let name = self.cfg.target.file_name().context("bad target name")?;
        let _ = fs::remove_dir_all(self.work.join(format!("candidate-{}", self.runs - 1)));
        let dir = self.work.join(format!("candidate-{}", self.runs));
        fs::create_dir_all(&dir)?;
        let candidate = dir.join(name);
        fs::write(&candidate, text)?;
        let log = self.work.join("oracle.stdout");
        let mut child = Command::new("sh")
            .arg("-c")
            .arg(&self.cfg.oracle)
            .current_dir(&self.cfg.dir)
            .env("SLICE_CANDIDATE", &candidate)
            .env("SLICE_WORK", &self.work)
            .stdout(fs::File::create(&log)?)
            .stderr(Stdio::null())
            .spawn()
            .context("start the oracle")?;
        let status = match child.wait_timeout(Duration::from_secs(self.cfg.timeout))? {
            Some(s) => s,
            None => {
                child.kill()?;
                child.wait()?;
                return Ok(None);
            }
        };
        if !status.success() {
            return Ok(None);
        }
        Ok(traces::parse(&fs::read_to_string(&log)?).ok())
    }

    /// Compare a candidate with the reference (the original program). Cached by candidate text.
    pub fn verdict(&mut self, text: &str) -> Result<Verdict> {
        let mut h = DefaultHasher::new();
        text.hash(&mut h);
        let key = h.finish();
        if let Some(v) = self.cache.get(&key) {
            return Ok(v.clone());
        }
        let v = match self.run(text)? {
            None => Verdict::Invalid,
            Some(t) => match self.crit.margin(self.reference.as_ref().context("no reference yet")?, &t) {
                None => Verdict::Same,
                Some(d) => Verdict::Differs(d),
            },
        };
        self.cache.insert(key, v.clone());
        Ok(v)
    }

    /// Baseline, non-empty check, and detection power with margin. Sets the reference.
    pub fn check(&mut self, original: &str) -> Result<String> {
        let traces = self.run(original)?.context("the original program did not run completely under the oracle")?;
        let mut report = String::new();
        for (set, (bound, rows)) in &traces {
            report += &format!("set {set}: bound {bound}, {} inputs\n", rows.len());
        }
        match self.cfg.nonempty {
            Some(field) => {
                let shows = traces
                    .values()
                    .flat_map(|(_, r)| r.values())
                    .filter(|row| self.crit.selects(row))
                    .filter_map(|row| row.steps.as_ref())
                    .flatten()
                    .any(|s| s.get(field).is_some_and(|v| !v.is_empty() && v != "0"));
                if !shows {
                    bail!("non-empty check failed: field {field} never shows behavior under this condition");
                }
                report += &format!("non-empty: field {field} shows behavior\n");
            }
            None => report += "non-empty: NOT CONFIGURED (set `nonempty`)\n",
        }
        self.reference = Some(traces);
        if self.cfg.mutant.is_empty() {
            bail!("detection power needs at least one [[mutant]]");
        }
        for m in &self.cfg.mutant {
            if original.matches(&m.old).count() != 1 {
                bail!("mutant {}: `old` must occur exactly once in the target", m.name);
            }
            match self.verdict(&original.replacen(&m.old, &m.new, 1))? {
                Verdict::Invalid => bail!("mutant {} is invalid (build, run, or trace failure)", m.name),
                Verdict::Same => bail!("detection power: mutant {} is NOT detected", m.name),
                Verdict::Differs((margin, set, input)) => {
                    if margin < 1 {
                        bail!("mutant {} is detected only at the bound ({set}: {input}); increase the bound", m.name);
                    }
                    report += &format!("mutant {}: detected by {set}: {input} (margin {margin})\n", m.name);
                }
            }
        }
        Ok(report)
    }
}
