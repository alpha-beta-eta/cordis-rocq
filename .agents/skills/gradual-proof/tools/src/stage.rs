//! Accept one proof stage with any verifier, described by a profile.
//!
//! Acceptance = escape-hatch scan + complete positive run + executable witness + logical negatives.
//! The positive source is never modified; negatives run on copies.

use anyhow::{bail, ensure, Context, Result};
use regex::Regex;
use serde::Deserialize;
use std::{
    collections::BTreeMap,
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

/// Built-in profiles, embedded at build time.
pub const BUILTIN: &[(&str, &str)] = &[
    ("verus", include_str!("../../profiles/verus.toml")),
    ("kani", include_str!("../../profiles/kani.toml")),
    ("prusti", include_str!("../../profiles/prusti.toml")),
    ("rocq", include_str!("../../profiles/rocq.toml")),
    ("fstar", include_str!("../../profiles/fstar.toml")),
    ("framac-wp", include_str!("../../profiles/framac-wp.toml")),
];

#[derive(Debug, Clone, Copy, Deserialize, PartialEq)]
#[serde(rename_all = "kebab-case")]
pub enum Report {
    /// Verus `--output-json`: summary counts and per-function results.
    VerusJson,
    /// Counts read from text with the regexes below.
    Text,
}

#[derive(Debug, Clone, Copy, Default, Deserialize, PartialEq)]
#[serde(rename_all = "kebab-case")]
pub enum Streams {
    Stderr,
    Stdout,
    #[default]
    Both,
}

#[derive(Debug, Clone, Copy, Default, Deserialize, PartialEq)]
#[serde(rename_all = "kebab-case")]
pub enum CopyMode {
    /// Into the output directory.
    #[default]
    Out,
    /// Into the output directory; relative `#[path]`, `include!`, `include_str!` become absolute.
    OutRust,
    /// Same file name, in its own directory (module name = file name).
    OutDir,
    /// Next to the original (relative includes); removed after the run.
    Sibling,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Profile {
    pub status: String,
    #[serde(default)]
    pub tool: String,
    #[serde(default)]
    pub args: String,
    /// Placeholders: {tool} {args} {file} {out} {dir} {stem}. Paths are shell-quoted.
    pub verify: String,
    pub positive: Option<String>,
    pub witness: Option<String>,
    #[serde(default)]
    pub env: BTreeMap<String, String>,
    pub cwd: Option<String>,
    pub report: Report,
    #[serde(default)]
    pub diagnostics: Streams,
    /// Regex, one capture group: obligations verified (the last match counts).
    pub verified: Option<String>,
    /// Regex, one capture group: failures (the last match counts).
    pub errors: Option<String>,
    /// Regex: the number of matches is the failure count.
    pub errors_count: Option<String>,
    /// Regex, two capture groups A and B: verified = A, failures = B - A.
    pub ratio: Option<String>,
    #[serde(default)]
    pub success_contains: Vec<String>,
    #[serde(default)]
    pub positive_forbid: Vec<String>,
    pub exact_count: Option<bool>,
    #[serde(default)]
    pub expect: Vec<String>,
    #[serde(default)]
    pub forbid: Vec<String>,
    /// Regexes for escape hatches, searched outside line comments.
    #[serde(default)]
    pub cheat: Vec<String>,
    #[serde(default)]
    pub comment: Vec<String>,
    #[serde(default)]
    pub contradiction: Vec<String>,
    #[serde(default)]
    pub copy: CopyMode,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Negative {
    pub name: String,
    pub old: String,
    pub new: String,
    pub site: String,
    pub expect: Option<String>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StageConfig {
    #[serde(default = "default_profile")]
    pub profile: String,
    pub file: PathBuf,
    pub tool: Option<String>,
    pub args: Option<String>,
    pub witness: Option<bool>,
    #[serde(default)]
    pub require: Vec<String>,
    #[serde(default)]
    pub allow_no_contradiction: bool,
    /// Any profile key; replaces the profile's value.
    #[serde(default, rename = "override")]
    pub overrides: toml::Table,
    #[serde(default)]
    pub negative: Vec<Negative>,
}

fn default_profile() -> String {
    "verus".into()
}

pub struct Stage {
    pub dir: PathBuf,
    pub file: PathBuf,
    pub cfg: StageConfig,
    pub profile: Profile,
    pub profile_name: String,
}

pub fn load(path: &Path) -> Result<Stage> {
    let text = fs::read_to_string(path).with_context(|| format!("read {}", path.display()))?;
    let cfg: StageConfig = toml::from_str(&text).with_context(|| format!("parse {}", path.display()))?;
    let dir = fs::canonicalize(path)?.parent().context("config has no directory")?.to_path_buf();
    let profile_text = match BUILTIN.iter().find(|(n, _)| *n == cfg.profile) {
        Some((_, t)) => t.to_string(),
        None => fs::read_to_string(dir.join(&cfg.profile)).with_context(|| {
            let names: Vec<&str> = BUILTIN.iter().map(|(n, _)| *n).collect();
            format!("profile `{}` is neither built in ({}) nor a readable file", cfg.profile, names.join(", "))
        })?,
    };
    let mut table: toml::Table = toml::from_str(&profile_text).context("parse the profile")?;
    for (k, v) in &cfg.overrides {
        table.insert(k.clone(), v.clone());
    }
    let mut profile: Profile = toml::Value::Table(table).try_into().context("profile keys")?;
    let env_tool = env::var("STAGE_TOOL").ok().or_else(|| (cfg.profile == "verus").then(|| env::var("VERUS").ok()).flatten());
    if let Some(t) = cfg.tool.clone().or(env_tool) {
        profile.tool = t;
    }
    if let Some(a) = &cfg.args {
        profile.args = a.clone();
    }
    if cfg.witness == Some(false) {
        profile.witness = None;
    }
    for (name, re) in [("verified", &profile.verified), ("errors", &profile.errors), ("ratio", &profile.ratio)] {
        if let Some(re) = re {
            let groups = Regex::new(re).with_context(|| format!("profile `{name}` regex"))?.captures_len() - 1;
            ensure!(groups == if name == "ratio" { 2 } else { 1 }, "profile `{name}` regex has {groups} capture groups");
        }
    }
    let file = dir.join(&cfg.file);
    let file = fs::canonicalize(&file).with_context(|| format!("stage file {}", file.display()))?;
    let profile_name = cfg.profile.clone();
    Ok(Stage { dir, file, cfg, profile, profile_name })
}

// ---------------------------------------------------------------- helpers

fn shell_quote(s: &str) -> String {
    format!("'{}'", s.replace('\'', "'\\''"))
}

fn last_capture(re: &str, text: &str, group: usize) -> Option<usize> {
    Regex::new(re).ok()?.captures_iter(text).last()?.get(group)?.as_str().parse().ok()
}

/// Lines (outside line comments) that match an escape-hatch regex.
pub fn cheats(source: &str, patterns: &[String], comments: &[String]) -> Result<Vec<String>> {
    let res: Vec<Regex> = patterns.iter().map(|p| Regex::new(p).with_context(|| format!("cheat regex {p}"))).collect::<Result<_>>()?;
    let mut found = Vec::new();
    for (n, line) in source.lines().enumerate() {
        let code = comments.iter().fold(line, |l, c| l.split(c.as_str()).next().unwrap_or(""));
        for (re, p) in res.iter().zip(patterns) {
            if re.is_match(code) {
                found.push(format!("line {}: /{p}/ in `{}`", n + 1, line.trim()));
            }
        }
    }
    Ok(found)
}

/// Rewrite relative `#[path = "..."]`, `include!("...")`, `include_str!("...")` to absolute paths.
pub fn absolutize_rust(text: &str, dir: &Path) -> String {
    let re = Regex::new(r#"(#\[path\s*=\s*"|include(?:_str)?!\(\s*")([^"]*)""#).unwrap();
    re.replace_all(text, |c: &regex::Captures| {
        let p = &c[2];
        let p = if Path::new(p).is_relative() && !p.is_empty() { dir.join(p).display().to_string() } else { p.to_string() };
        format!("{}{}\"", &c[1], p)
    })
    .into_owned()
}

pub struct Outcome {
    pub success: bool,
    /// The stream(s) where `expect`, `site`, and `forbid` are searched.
    pub diag: String,
    pub all: String,
    pub verified: Option<usize>,
    pub errors: Option<usize>,
    pub json: Option<serde_json::Value>,
}

pub struct Checker {
    pub st: Stage,
    pub out: PathBuf,
    pub report: Vec<String>,
    pub warnings: Vec<String>,
}

impl Checker {
    fn sh(&self, label: &str, template: &str, file: &Path) -> Result<(bool, String, String)> {
        let p = &self.st.profile;
        let vars = [
            ("{tool}", shell_quote(&p.tool)),
            ("{args}", p.args.clone()),
            ("{file}", shell_quote(&file.display().to_string())),
            ("{out}", shell_quote(&self.out.display().to_string())),
            ("{dir}", shell_quote(&self.st.file.parent().unwrap().display().to_string())),
            ("{stem}", shell_quote(&self.st.file.file_stem().unwrap().to_string_lossy())),
        ];
        let cmd = vars.iter().fold(template.to_string(), |c, (k, v)| c.replace(k, v));
        let cwd = p.cwd.as_ref().map_or(self.st.dir.clone(), |c| self.st.dir.join(c));
        let o = Command::new("sh").arg("-c").arg(&cmd).current_dir(cwd).envs(&p.env).output().with_context(|| format!("run {label}"))?;
        fs::write(self.out.join(format!("{label}.cmd")), &cmd)?;
        fs::write(self.out.join(format!("{label}.stdout")), &o.stdout)?;
        fs::write(self.out.join(format!("{label}.stderr")), &o.stderr)?;
        Ok((o.status.success(), String::from_utf8_lossy(&o.stdout).into(), String::from_utf8_lossy(&o.stderr).into()))
    }

    fn verify(&self, label: &str, template: &str, file: &Path) -> Result<Outcome> {
        let (success, stdout, stderr) = self.sh(label, template, file)?;
        let p = &self.st.profile;
        let all = format!("{stdout}\n{stderr}");
        let diag = match p.diagnostics {
            Streams::Stderr => stderr.clone(),
            Streams::Stdout => stdout.clone(),
            Streams::Both => all.clone(),
        };
        Ok(match p.report {
            Report::VerusJson => {
                let json: Option<serde_json::Value> = serde_json::from_str(&stdout).ok();
                let summary = json.as_ref().and_then(|j| j.get("verification-results"));
                let num = |k: &str| summary.and_then(|s| s.get(k)).and_then(|v| v.as_u64()).map(|v| v as usize);
                Outcome { success, verified: num("verified"), errors: num("errors"), json, diag, all }
            }
            Report::Text => {
                let ratio = p.ratio.as_ref().and_then(|r| Some((last_capture(r, &all, 1)?, last_capture(r, &all, 2)?)));
                let verified = p.verified.as_ref().and_then(|r| last_capture(r, &all, 1)).or(ratio.map(|(a, _)| a));
                let errors = p
                    .errors
                    .as_ref()
                    .and_then(|r| last_capture(r, &all, 1))
                    .or_else(|| p.errors_count.as_ref().and_then(|r| Regex::new(r).ok()).map(|re| re.find_iter(&all).count()))
                    .or(ratio.map(|(a, b)| b.saturating_sub(a)));
                Outcome { success, verified, errors, json: None, diag, all }
            }
        })
    }

    pub fn positive(&mut self) -> Result<Option<usize>> {
        let source = fs::read_to_string(&self.st.file)?;
        let p = self.st.profile.clone();
        let found = cheats(&source, &p.cheat, &p.comment)?;
        ensure!(found.is_empty(), "escape hatches in the positive source:\n  {}", found.join("\n  "));
        self.report.push(format!("escape-hatch scan: clean ({} patterns)", p.cheat.len()));
        let file = self.st.file.clone();
        let o = self.verify("positive", p.positive.as_deref().unwrap_or(&p.verify), &file)?;
        let read = self.out.join("positive.stderr");
        let fail = |why: String| anyhow::anyhow!("positive: {why}. Read {}", read.display());
        if !o.success {
            return Err(fail("the verifier reported failure (non-zero exit)".into()));
        }
        let require: Vec<&String> = self.st.cfg.require.iter().collect();
        if let Some(json) = &o.json {
            let summary = &json["verification-results"];
            if summary["success"] != true || o.errors != Some(0) || summary["is-verifying-entire-crate"] != true {
                return Err(fail("the complete crate did not verify".into()));
            }
            let records: Vec<&serde_json::Value> = json["times-ms"]["smt"]["smt-run-module-times"]
                .as_array()
                .into_iter()
                .flatten()
                .flat_map(|m| m["function-breakdown"].as_array().into_iter().flatten())
                .collect();
            for name in &require {
                let ok = records.iter().any(|r| {
                    let f = r["function"].as_str().unwrap_or("");
                    (f == name.as_str() || f.ends_with(&format!("::{name}"))) && r["success"] == true
                });
                if !ok {
                    return Err(fail(format!("required function {name} was not verified")));
                }
            }
            if !require.is_empty() {
                self.report.push(format!("required functions verified: {}", self.st.cfg.require.join(", ")));
            }
        } else {
            if let Some(e) = o.errors.filter(|e| *e > 0) {
                return Err(fail(format!("{e} errors")));
            }
            if let Some(s) = p.success_contains.iter().find(|s| !o.all.contains(s.as_str())) {
                return Err(fail(format!("output lacks `{s}`")));
            }
            if let Some(s) = p.positive_forbid.iter().find(|s| o.all.contains(s.as_str())) {
                return Err(fail(format!("output contains `{s}`")));
            }
            if !require.is_empty() {
                let word = |n: &str| Regex::new(&format!(r"\b{}\b", regex::escape(n))).unwrap();
                let missing: Vec<&&String> = require.iter().filter(|r| !word(r.rsplit("::").next().unwrap()).is_match(&source)).collect();
                if !missing.is_empty() {
                    return Err(fail(format!("required names not in the source: {missing:?}")));
                }
                self.warnings.push(format!("profile `{}` has no per-function results; `require` only checks that the names exist", self.st.profile_name));
            }
        }
        if o.verified == Some(0) {
            return Err(fail("no proof obligations were verified".into()));
        }
        if o.verified.is_none() && o.errors.is_none() {
            self.warnings.push("the profile reads no counts; acceptance relies on exit status and text".into());
        }
        let show = |v: Option<usize>| v.map_or("?".into(), |v| v.to_string());
        self.report.push(format!("positive: verified {}, errors {} (profile {})", show(o.verified), show(o.errors), self.st.profile_name));
        match &p.witness {
            Some(w) => {
                let (ok, _, _) = self.sh("witness", w, &file)?;
                if !ok {
                    return Err(fail("the executable witness failed".into()));
                }
                self.report.push("witness: ran successfully".into());
            }
            None => self.warnings.push("no executable witness ran".into()),
        }
        Ok(o.verified)
    }

    pub fn negative(&mut self, text: &str, verified: Option<usize>, neg: &Negative) -> Result<()> {
        ensure!(text.matches(&neg.old).count() == 1, "negative {}: `old` must occur exactly once", neg.name);
        ensure!(!neg.site.is_empty(), "negative {}: `site` is required", neg.name);
        let p = self.st.profile.clone();
        let file = self.st.file.clone();
        let dir = file.parent().unwrap();
        let variant = text.replacen(&neg.old, &neg.new, 1);
        let safe: String = neg.name.chars().map(|c| if c.is_alphanumeric() { c } else { '_' }).collect();
        let stem = file.file_stem().unwrap().to_string_lossy();
        let ext = file.extension().map(|e| format!(".{}", e.to_string_lossy())).unwrap_or_default();
        let (copy, remove) = match p.copy {
            CopyMode::Out | CopyMode::OutRust => (self.out.join(format!("{stem}_neg_{safe}{ext}")), false),
            CopyMode::OutDir => {
                let d = self.out.join(format!("neg-{safe}"));
                fs::create_dir_all(&d)?;
                (d.join(file.file_name().unwrap()), false)
            }
            CopyMode::Sibling => (dir.join(format!("{stem}_neg_{safe}{ext}")), true),
        };
        ensure!(!(remove && copy.exists()), "{} exists; refusing to overwrite it", copy.display());
        let body = if p.copy == CopyMode::OutRust { absolutize_rust(&variant, dir) } else { variant };
        fs::write(&copy, &body)?;
        if remove {
            fs::write(self.out.join(copy.file_name().unwrap()), &body)?;
        }
        let label = format!("negative-{safe}");
        let result = self.verify(&label, &p.verify, &copy);
        if remove {
            let _ = fs::remove_file(&copy);
        }
        let o = result?;
        let mut why = Vec::new();
        if o.success && !o.errors.is_some_and(|e| e > 0) {
            why.push("verification succeeded".to_string());
        }
        match o.errors {
            Some(1) => {}
            Some(e) => why.push(format!("{e} failures, need exactly 1")),
            None => self.warnings.push(format!("negative {}: the profile cannot count failures; `exactly one` is not checked", neg.name)),
        }
        if p.exact_count.unwrap_or(p.report == Report::VerusJson) {
            if let (Some(pos), Some(now)) = (verified, o.verified) {
                if now + 1 != pos {
                    why.push(format!("verified {now}, need {}", pos.saturating_sub(1)));
                }
            }
        }
        let expects: Vec<&str> = match &neg.expect {
            Some(e) => vec![e.as_str()],
            None => p.expect.iter().map(String::as_str).collect(),
        };
        if !expects.is_empty() && !expects.iter().any(|e| o.diag.contains(e)) {
            why.push(format!("diagnostic lacks any of {expects:?}"));
        }
        if !o.diag.contains(&neg.site) {
            why.push(format!("diagnostic lacks site `{}`", neg.site));
        }
        for bad in p.forbid.iter().filter(|b| o.diag.contains(b.as_str())) {
            why.push(format!("diagnostic contains `{bad}` (not a logical rejection)"));
        }
        if !why.is_empty() {
            bail!(
                "negative {} is not a valid logical rejection: {}. Read {}",
                neg.name,
                why.join("; "),
                self.out.join(format!("{label}.stderr")).display()
            );
        }
        self.report.push(format!("negative {}: rejected at `{}`", neg.name, neg.site));
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn builtin_profiles_parse() {
        for (name, text) in BUILTIN {
            let p: Profile = toml::from_str(text).unwrap_or_else(|e| panic!("{name}: {e}"));
            assert!(!p.contradiction.is_empty(), "{name} lacks contradiction");
            for re in p.cheat.iter().chain(p.verified.iter()).chain(p.errors.iter()).chain(p.errors_count.iter()).chain(p.ratio.iter()) {
                Regex::new(re).unwrap_or_else(|e| panic!("{name}: {re}: {e}"));
            }
        }
    }

    #[test]
    fn reads_counts_with_regexes() {
        let kani = "Complete - 7 successfully verified harnesses, 1 failures, 8 total.\n";
        assert_eq!(last_capture(r"Complete - (\d+) successfully verified", kani, 1), Some(7));
        assert_eq!(last_capture(r"verified harnesses, (\d+) failures", kani, 1), Some(1));
        let wp = "[wp] Proved goals:   11 / 12\n";
        assert_eq!(last_capture(r"Proved goals:\s*(\d+)\s*/\s*(\d+)", wp, 2), Some(12));
    }

    #[test]
    fn escape_hatch_scan() {
        let src = "lemma L() { assume x > 0; } // assume in a comment\nvar assumed := 1;\n";
        let found = cheats(src, &[r"\bassume\b".into(), r"\{:axiom\}".into()], &["//".into()]).unwrap();
        assert_eq!(found.len(), 1);
        assert!(found[0].starts_with("line 1"));
    }

    #[test]
    fn absolutizes_relative_paths_only() {
        let out = absolutize_rust("#[path = \"a/b.rs\"]\nmod b;\ninclude!(\"/abs.rs\");\n", Path::new("/root"));
        assert!(out.contains("#[path = \"/root/a/b.rs\"]"));
        assert!(out.contains("include!(\"/abs.rs\")"));
    }
}
