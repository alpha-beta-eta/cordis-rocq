//! `slice.toml`: what to slice, how to run it, how to check the oracle, and the rewrite catalog.

use anyhow::{bail, Context, Result};
use serde::Deserialize;
use std::{
    fs,
    path::{Path, PathBuf},
};

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SliceConfig {
    /// Entry name in languages.toml. Default: chosen by the target's extension.
    pub language: Option<String>,
    /// The pinned, byte-identical target copy (relative to this file).
    pub target: PathBuf,
    /// Shell command. It gets SLICE_CANDIDATE and SLICE_WORK and prints the trace protocol.
    pub oracle: String,
    #[serde(default = "default_timeout")]
    pub timeout: u64,
    #[serde(default = "default_width")]
    pub max_width: usize,
    #[serde(default = "default_units")]
    pub units: String,
    /// Step field that must show behavior (non-empty, not "0") in some reference step.
    pub nonempty: Option<usize>,
    #[serde(default)]
    pub mutant: Vec<Mutant>,
    #[serde(default)]
    pub rewrite: Vec<Rule>,
    #[serde(skip)]
    pub dir: PathBuf,
}

fn default_timeout() -> u64 {
    60
}
fn default_width() -> usize {
    3
}
fn default_units() -> String {
    "fn-statements".into()
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Mutant {
    pub name: String,
    pub old: String,
    pub new: String,
}

#[derive(Debug, Clone, Copy, Deserialize, PartialEq)]
pub enum Level {
    A,
    B,
    C,
    D,
}

#[derive(Debug, Clone, Copy, Default, Deserialize, PartialEq)]
#[serde(rename_all = "lowercase")]
pub enum Scope {
    /// Each site alone.
    Each,
    /// Every site at once (a rewrite closure).
    All,
    /// Each site, then all sites if there are several.
    #[default]
    Both,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Rule {
    pub name: String,
    pub level: Level,
    /// Step fields this rule may change.
    #[serde(default)]
    pub channels: Vec<usize>,
    #[serde(default)]
    pub scope: Scope,
    pub pattern: String,
    pub template: String,
}

impl SliceConfig {
    pub fn load(path: &Path) -> Result<Self> {
        let text = fs::read_to_string(path).with_context(|| format!("read {}", path.display()))?;
        let mut cfg: SliceConfig = toml::from_str(&text).with_context(|| format!("parse {}", path.display()))?;
        cfg.dir = fs::canonicalize(path)?.parent().context("config has no directory")?.to_path_buf();
        let target = cfg.dir.join(&cfg.target);
        cfg.target = fs::canonicalize(&target).with_context(|| format!("target {}", target.display()))?;
        if cfg.max_width == 0 {
            bail!("max_width must be at least 1");
        }
        Ok(cfg)
    }
}
