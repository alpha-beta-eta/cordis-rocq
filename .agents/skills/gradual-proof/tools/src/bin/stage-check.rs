//! Accept one proof stage with any verifier profile.

use anyhow::{bail, Result};
use clap::Parser;
use gradual_proof_tools::{
    stage::{self, Checker, Profile, BUILTIN},
    work_dir,
};
use std::{fs, path::PathBuf};

#[derive(Parser)]
#[command(version, about = "Accept one proof stage: escape-hatch scan, positive run, witness, logical negatives")]
struct Cli {
    /// The stage configuration (stage.toml).
    config: Option<PathBuf>,
    #[arg(long)]
    out: Option<PathBuf>,
    /// Run only the positive check and show what the profile read (to calibrate a profile).
    #[arg(long)]
    positive_only: bool,
    /// List the built-in profiles and their status.
    #[arg(long)]
    profiles: bool,
}

fn main() {
    if let Err(e) = run() {
        eprintln!("REJECTED: {e:#}");
        std::process::exit(1);
    }
}

fn run() -> Result<()> {
    let cli = Cli::parse();
    if cli.profiles {
        for (name, text) in BUILTIN {
            let p: Profile = toml::from_str(text)?;
            println!("{name:10} {}", p.status);
        }
        return Ok(());
    }
    let Some(config) = cli.config else { bail!("give a stage config, or --profiles") };
    let st = stage::load(&config)?;
    if !cli.positive_only {
        if st.cfg.negative.len() < 3 {
            eprintln!("warning: fewer than three negative controls");
        }
        let markers = &st.profile.contradiction;
        let has = st.cfg.negative.iter().any(|n| markers.iter().any(|m| n.new.contains(m.as_str())));
        if !st.cfg.allow_no_contradiction && !has {
            bail!("a contradiction control is required: a [[negative]] whose `new` contains one of {markers:?}");
        }
    }
    let text = fs::read_to_string(&st.file)?;
    let negatives = st.cfg.negative.clone();
    let out = work_dir(cli.out.as_deref(), "stage-check")?;
    let mut c = Checker { report: vec![format!("stage: {}", st.file.display())], st, out, warnings: Vec::new() };
    let verified = c.positive()?;
    if cli.positive_only {
        let o = fs::read_to_string(c.out.join("positive.stdout")).unwrap_or_default()
            + &fs::read_to_string(c.out.join("positive.stderr")).unwrap_or_default();
        let lines: Vec<&str> = o.lines().collect();
        println!("POSITIVE ONLY (calibration)\n{}", c.report.join("\n"));
        for w in &c.warnings {
            println!("warning: {w}");
        }
        println!("--- last lines of verifier output ---\n{}", lines[lines.len().saturating_sub(15)..].join("\n"));
        return Ok(());
    }
    for neg in &negatives {
        c.negative(&text, verified, neg)?;
    }
    c.report.push(format!("logs: {}", c.out.display()));
    let mut report = c.report.join("\n") + "\n";
    for w in &c.warnings {
        report += &format!("warning: {w}\n");
    }
    fs::write(c.out.join("report.txt"), &report)?;
    print!("ACCEPTED\n{report}");
    Ok(())
}
