//! Tools for gradual proofs by program slicing.
//!
//! - `slice-search`: observation-based slicing with a user oracle (deletion search and rewrite search).
//! - `stage-check`: verifier-neutral acceptance of one proof stage.
//!
//! Results of `slice-search` are candidates. Only a stage proof accepted by `stage-check` counts.

pub mod config;
pub mod lang;
pub mod oracle;
pub mod rewrite;
pub mod search;
pub mod stage;
pub mod traces;

use anyhow::Result;
use std::{
    fs,
    path::{Path, PathBuf},
    time::{SystemTime, UNIX_EPOCH},
};

/// `--out DIR`, or a fresh directory under the system temporary directory (kept for inspection).
pub fn work_dir(out: Option<&Path>, prefix: &str) -> Result<PathBuf> {
    let dir = match out {
        Some(d) => d.to_path_buf(),
        None => std::env::temp_dir().join(format!(
            "{prefix}-{}-{}",
            std::process::id(),
            SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos()
        )),
    };
    fs::create_dir_all(&dir)?;
    Ok(fs::canonicalize(dir)?)
}
