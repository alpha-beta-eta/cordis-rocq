//! Observation-based slicing with a user-supplied oracle. Results are CANDIDATES, not proofs.

use anyhow::{bail, Context, Result};
use clap::{Args, Parser, Subcommand};
use gradual_proof_tools::{
    config::{Scope, SliceConfig},
    lang::{self, label, line_starts, position, Language, Syntax},
    oracle::{Oracle, Verdict},
    rewrite::{apply, expand, find_sites, Site},
    search::{deleted_mask, line_report, slice},
    traces::Criterion,
    work_dir,
};
use std::{
    fs,
    path::{Path, PathBuf},
};

#[derive(Parser)]
#[command(version, about = "Observation-based slicing with a user-supplied oracle (results are candidates)")]
struct Cli {
    #[command(subcommand)]
    cmd: Cmd,
}

#[derive(Args)]
struct Crit {
    /// Step fields to compare (the criterion). Default: all fields.
    #[arg(long, value_delimiter = ',')]
    fields: Option<Vec<usize>>,
    /// Compare only inputs whose reference row has this tag (the condition).
    #[arg(long)]
    tag: Option<String>,
}

#[derive(Subcommand)]
enum Cmd {
    /// Oracle self-check: baseline, non-empty, detection power, margin.
    Check {
        config: PathBuf,
        #[command(flatten)]
        crit: Crit,
        #[arg(long)]
        out: Option<PathBuf>,
    },
    /// Print the deletion units.
    Tree {
        config: PathBuf,
        #[arg(long)]
        units: Option<String>,
        /// Show the units of another file (for example a rewritten program).
        #[arg(long)]
        base: Option<PathBuf>,
    },
    /// Coarse-to-fine deletion search under one (criterion, condition).
    Search {
        config: PathBuf,
        #[command(flatten)]
        crit: Crit,
        #[arg(long)]
        units: Option<String>,
        /// Also try pairs of kept units that share a rare identifier (joint-deletion groups).
        #[arg(long)]
        pairs: bool,
        /// Slice this program (for example an accepted rewrite); the reference stays the target.
        #[arg(long)]
        base: Option<PathBuf>,
        /// Continue from an earlier slice of the base.
        #[arg(long)]
        start: Option<PathBuf>,
        #[arg(long)]
        out: Option<PathBuf>,
    },
    /// Apply each catalog rewrite at each site; the oracle judges each use against the target.
    Rewrite {
        config: PathBuf,
        #[command(flatten)]
        crit: Crit,
        #[arg(long)]
        units: Option<String>,
        /// Only this rule.
        #[arg(long)]
        rule: Option<String>,
        /// Slice each accepted rewrite and compare its kept tokens with the plain slice.
        #[arg(long)]
        reslice: bool,
        #[arg(long)]
        pairs: bool,
        #[arg(long)]
        out: Option<PathBuf>,
    },
    /// Slice diff: the code that the larger slice adds back.
    Diff { original: PathBuf, smaller: PathBuf, larger: PathBuf },
}

fn parsed(lang: &Language, path: &Path, text: &str) -> Result<Syntax> {
    let syn = lang::parse(lang, text)?;
    if syn.errors > 0 {
        eprintln!("warning: {} parse errors in {} (units near them may be wrong)", syn.errors, path.display());
    }
    Ok(syn)
}

fn main() -> Result<()> {
    match Cli::parse().cmd {
        Cmd::Diff { original, smaller, larger } => diff(&original, &smaller, &larger),
        Cmd::Tree { config, units, base } => {
            let cfg = SliceConfig::load(&config)?;
            let lang = lang::select(cfg.language.as_deref(), &cfg.target)?;
            let path = base.unwrap_or(cfg.target.clone());
            let text = fs::read_to_string(&path)?;
            let syn = parsed(&lang, &path, &text)?;
            let spec = units.unwrap_or(cfg.units.clone());
            let us = lang::select_units(&syn, &text, &spec)?;
            let starts = line_starts(&text);
            for u in &us {
                println!("{}{}", "  ".repeat(u.depth), label(&text, &starts, u));
            }
            println!("{} units ({spec}, language {}); parse errors: {} (+{} inside macro bodies)", us.len(), lang.name, syn.errors, syn.macro_errors);
            Ok(())
        }
        Cmd::Check { config, crit, out } => {
            let cfg = SliceConfig::load(&config)?;
            let crit = Criterion { fields: crit.fields, tag: crit.tag };
            let mut oracle = Oracle::new(&cfg, &crit, work_dir(out.as_deref(), "slice-search")?);
            let original = fs::read_to_string(&cfg.target)?;
            print!("criterion: {}\n{}", crit.describe(), oracle.check(&original)?);
            Ok(())
        }
        Cmd::Search { config, crit, units, pairs, base, start, out } => {
            let cfg = SliceConfig::load(&config)?;
            let lang = lang::select(cfg.language.as_deref(), &cfg.target)?;
            let crit = Criterion { fields: crit.fields, tag: crit.tag };
            let work = work_dir(out.as_deref(), "slice-search")?;
            let mut oracle = Oracle::new(&cfg, &crit, work.clone());
            let original = fs::read_to_string(&cfg.target)?;
            let report = oracle.check(&original)?;
            print!("criterion: {}\n{report}", crit.describe());
            let base_text = match &base {
                Some(p) => fs::read_to_string(p)?,
                None => original.clone(),
            };
            if base.is_some() && oracle.verdict(&base_text)? != Verdict::Same {
                bail!("the --base program does not satisfy the criterion against the target");
            }
            let pre = match &start {
                Some(s) => deleted_mask(&base_text, &fs::read_to_string(s)?)?,
                None => vec![false; base_text.len()],
            };
            let syn = parsed(&lang, base.as_deref().unwrap_or(&cfg.target), &base_text)?;
            let us = lang::select_units(&syn, &base_text, units.as_deref().unwrap_or(&cfg.units))?;
            let r = slice(&mut oracle, &base_text, &us, &syn.tokens, pre, pairs)?;
            let summary = format!(
                "CANDIDATE ONLY. A stage proof must confirm it.\ntarget: {}\nbase: {}\ncriterion: {}\n{report}{}oracle runs: {}\n",
                cfg.target.display(),
                base.as_ref().map_or("(target)".into(), |b| b.display().to_string()),
                crit.describe(),
                r.summary,
                oracle.runs
            );
            let ext = cfg.target.extension().map_or(String::new(), |e| format!(".{}", e.to_string_lossy()));
            let slice_path = work.join(format!("slice{ext}"));
            fs::write(&slice_path, &r.text)?;
            fs::write(work.join("evidence.txt"), &r.evidence)?;
            fs::write(work.join("summary.txt"), &summary)?;
            println!("{}oracle runs: {}", r.summary, oracle.runs);
            println!("slice: {}\nevidence: {}", slice_path.display(), work.join("evidence.txt").display());
            if let Some((m, what)) = r.weakest {
                if m < 1 {
                    bail!("{what} is kept only at the bound; increase the bound");
                }
            }
            Ok(())
        }
        Cmd::Rewrite { config, crit, units, rule, reslice, pairs, out } => {
            let cfg = SliceConfig::load(&config)?;
            let lang = lang::select(cfg.language.as_deref(), &cfg.target)?;
            let crit = Criterion { fields: crit.fields, tag: crit.tag };
            let work = work_dir(out.as_deref(), "slice-search")?;
            let mut oracle = Oracle::new(&cfg, &crit, work.clone());
            let original = fs::read_to_string(&cfg.target)?;
            let report = oracle.check(&original)?;
            print!("criterion: {}\n{report}", crit.describe());
            let spec = units.unwrap_or(cfg.units.clone());
            let syn = parsed(&lang, &cfg.target, &original)?;
            let rules: Vec<_> = cfg.rewrite.iter().filter(|r| rule.as_ref().is_none_or(|n| *n == r.name)).collect();
            if rules.is_empty() {
                bail!("no [[rewrite]] rule selected");
            }
            let plain = if reslice {
                let us = lang::select_units(&syn, &original, &spec)?;
                Some(slice(&mut oracle, &original, &us, &syn.tokens, vec![false; original.len()], pairs)?.kept_tokens)
            } else {
                None
            };
            let dir = work.join("rewrites");
            fs::create_dir_all(&dir)?;
            let starts = line_starts(&original);
            let (mut table, mut provenance) = (String::new(), String::new());
            for rule in rules {
                let pat = lang::pattern(&lang, &rule.pattern).with_context(|| format!("rule {}", rule.name))?;
                let sites = find_sites(&original, &syn.tokens, &pat);
                let uncovered: Vec<usize> = match &crit.fields {
                    None => vec![],
                    Some(f) => rule.channels.iter().copied().filter(|c| !f.contains(c)).collect(),
                };
                let note = if uncovered.is_empty() {
                    String::new()
                } else {
                    format!("; UNCOVERED channels {uncovered:?}: the rule may change them and this criterion does not observe them")
                };
                if sites.is_empty() {
                    table += &format!("{} [{:?}]: no site matches\n", rule.name, rule.level);
                    continue;
                }
                let mut candidates: Vec<(String, Vec<&Site>)> = Vec::new();
                if rule.scope != Scope::All {
                    candidates.extend(sites.iter().enumerate().map(|(k, s)| (format!("site {}", k + 1), vec![s])));
                }
                if rule.scope == Scope::All || (rule.scope == Scope::Both && sites.len() > 1) {
                    candidates.push(("all sites".into(), sites.iter().collect()));
                }
                for (name, chosen) in candidates {
                    let text = apply(&original, rule, &chosen)?;
                    let stem = format!("{}-{}", rule.name, name.replace(' ', "-"));
                    let ext = cfg.target.extension().map_or(String::new(), |e| format!(".{}", e.to_string_lossy()));
                    fs::write(dir.join(format!("{stem}{ext}")), &text)?;
                    let place = |s: &Site| {
                        let (a, z) = (position(&starts, s.start).0, position(&starts, s.end - 1).0);
                        if a == z { format!("L{a}") } else { format!("L{a}-{z}") }
                    };
                    let places: Vec<String> = chosen.iter().map(|s| place(s)).collect();
                    let flat = |t: &str| t.split_whitespace().collect::<Vec<_>>().join(" ");
                    for (s, at) in chosen.iter().zip(&places) {
                        provenance += &format!(
                            "{} [{:?}] {name} {at}\n  before: {}\n  after:  {}\n",
                            rule.name,
                            rule.level,
                            flat(&original[s.start..s.end]),
                            flat(&expand(&rule.template, &s.binds)?)
                        );
                    }
                    let mut line = format!("{} [{:?}] {name} ({}): ", rule.name, rule.level, places.join(", "));
                    match oracle.verdict(&text)? {
                        Verdict::Invalid => line += "INVALID (build, run, or trace failure); the closure may need more sites",
                        Verdict::Differs((m, set, input)) => line += &format!("REJECTED by {set}: {input} (margin {m})"),
                        Verdict::Same => {
                            line += "ACCEPTED (observations equal the target)";
                            if let Some(plain) = plain {
                                let syn2 = parsed(&lang, &dir.join(&stem), &text)?;
                                let us = lang::select_units(&syn2, &text, &spec)?;
                                let r = slice(&mut oracle, &text, &us, &syn2.tokens, vec![false; text.len()], pairs)?;
                                fs::write(dir.join(format!("{stem}.slice{ext}")), &r.text)?;
                                fs::write(dir.join(format!("{stem}.summary.txt")), &r.summary)?;
                                line += &format!(
                                    "; reslice keeps {} tokens vs {plain} without the rewrite (gain {})",
                                    r.kept_tokens,
                                    plain as isize - r.kept_tokens as isize
                                );
                            }
                        }
                    }
                    line += &note;
                    eprintln!("{line}");
                    table += &line;
                    table.push('\n');
                }
            }
            let summary = format!(
                "CANDIDATES ONLY. Each accepted rewrite still needs its own chain step and proof.\ncriterion: {}\n{report}{}{table}oracle runs: {}\n",
                crit.describe(),
                plain.map_or(String::new(), |p| format!("plain slice keeps {p} tokens\n")),
                oracle.runs
            );
            fs::write(work.join("rewrite-summary.txt"), &summary)?;
            fs::write(work.join("provenance.txt"), &provenance)?;
            print!("{}{table}oracle runs: {}\n", plain.map_or(String::new(), |p| format!("plain slice keeps {p} tokens\n")), oracle.runs);
            println!("rewritten programs: {}\nprovenance: {}", dir.display(), work.join("provenance.txt").display());
            Ok(())
        }
    }
}

fn diff(original: &Path, small: &Path, large: &Path) -> Result<()> {
    let original = fs::read_to_string(original)?;
    let a = deleted_mask(&original, &fs::read_to_string(small)?)?;
    let b = deleted_mask(&original, &fs::read_to_string(large)?)?;
    let added: Vec<bool> = (0..a.len()).map(|i| a[i] && !b[i]).collect();
    let removed: Vec<bool> = (0..a.len()).map(|i| !a[i] && b[i]).collect();
    let kept_small: Vec<bool> = a.iter().map(|x| !x).collect();
    println!("slice diff (code the larger slice adds back): {}", line_report(&original, &added, &kept_small));
    if removed.iter().any(|x| *x) {
        let kept_large: Vec<bool> = b.iter().map(|x| !x).collect();
        println!("NOT NESTED: the larger slice deletes kept code {}", line_report(&original, &removed, &kept_large));
        bail!("the slices are not nested");
    }
    Ok(())
}
