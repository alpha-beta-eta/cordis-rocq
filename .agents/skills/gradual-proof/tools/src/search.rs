//! Coarse-to-fine deletion search (hierarchical delta debugging) over units, with an optional pair pass.

use crate::{
    lang::{label, line_starts, Tok, Unit},
    oracle::{Oracle, Verdict},
};
use anyhow::{bail, Result};
use std::collections::{BTreeMap, BTreeSet};

/// Blank a byte span with spaces. Newlines stay, so lines and offsets stay fixed.
pub fn blank(bytes: &mut [u8], start: usize, end: usize) {
    for b in &mut bytes[start..end] {
        if *b != b'\n' {
            *b = b' ';
        }
    }
}

/// Bytes that are code in `original` and blank in `slice`.
pub fn deleted_mask(original: &str, slice: &str) -> Result<Vec<bool>> {
    let (a, b) = (original.as_bytes(), slice.as_bytes());
    let n = a.len().min(b.len());
    if a[n..].iter().chain(&b[n..]).any(|c| !c.is_ascii_whitespace()) {
        bail!("the slice and its base differ in length");
    }
    let mut mask = vec![false; a.len()];
    for i in 0..n {
        if a[i] == b[i] {
            continue;
        }
        if b[i] == b' ' && !a[i].is_ascii_whitespace() {
            mask[i] = true;
        } else if !(b[i] == b' ' && a[i].is_ascii_whitespace()) {
            bail!("the slice changes byte {i}; only blanked deletions are supported");
        }
    }
    Ok(mask)
}

/// Line ranges touched by `mask`; "(part)" marks lines that also keep other code.
pub fn line_report(src: &str, mask: &[bool], keep: &[bool]) -> String {
    let starts = line_starts(src);
    let b = src.as_bytes();
    let mut parts = Vec::new();
    let mut run: Option<(usize, usize)> = None;
    let flush = |run: &mut Option<(usize, usize)>, parts: &mut Vec<String>| {
        if let Some((a, z)) = run.take() {
            parts.push(if a == z { format!("L{a}") } else { format!("L{a}-{z}") });
        }
    };
    for (l, &s) in starts.iter().enumerate() {
        let e = starts.get(l + 1).copied().unwrap_or(b.len());
        let code: Vec<usize> = (s..e).filter(|i| !b[*i].is_ascii_whitespace()).collect();
        if !code.iter().any(|i| mask[*i]) {
            flush(&mut run, &mut parts);
        } else if code.iter().any(|i| keep[*i]) {
            flush(&mut run, &mut parts);
            parts.push(format!("L{} (part)", l + 1));
        } else {
            run = Some(run.map_or((l + 1, l + 1), |(a, _)| (a, l + 1)));
        }
    }
    flush(&mut run, &mut parts);
    if parts.is_empty() {
        "(none)".into()
    } else {
        parts.join(", ")
    }
}

pub struct SliceResult {
    pub text: String,
    pub summary: String,
    pub evidence: String,
    /// (margin, description) of the kept unit that is easiest to miss.
    pub weakest: Option<(usize, String)>,
    pub kept_tokens: usize,
}

struct State<'a> {
    base: &'a str,
    units: &'a [Unit],
    pre: Vec<bool>,
    deleted: Vec<bool>,
}

impl State<'_> {
    fn render(&self, deleted: &[bool]) -> String {
        let mut bytes = self.base.as_bytes().to_vec();
        for (i, gone) in self.pre.iter().enumerate() {
            if *gone && bytes[i] != b'\n' {
                bytes[i] = b' ';
            }
        }
        for (u, gone) in deleted.iter().enumerate() {
            if *gone {
                blank(&mut bytes, self.units[u].start, self.units[u].end);
            }
        }
        String::from_utf8(bytes).expect("blanking keeps UTF-8")
    }

    fn alive(&self, u: usize) -> bool {
        let mut k = Some(u);
        while let Some(i) = k {
            if self.deleted[i] {
                return false;
            }
            k = self.units[i].parent;
        }
        true
    }
}

/// Delete units coarse to fine: by depth, then windows of `max_width`..1 consecutive siblings,
/// repeated to a fixpoint. With `pairs`, also try pairs of kept units that share a rare identifier.
pub fn slice(oracle: &mut Oracle, base: &str, units: &[Unit], tokens: &[Tok], pre: Vec<bool>, pairs: bool) -> Result<SliceResult> {
    let max_width = oracle.cfg.max_width;
    let starts = line_starts(base);
    let mut s = State { base, units, deleted: vec![false; units.len()], pre };
    let b = base.as_bytes();
    for (i, u) in units.iter().enumerate() {
        let mut code = (u.start..u.end).filter(|k| !b[*k].is_ascii_whitespace()).peekable();
        if code.peek().is_some() && code.all(|k| s.pre[k]) {
            s.deleted[i] = true;
        }
    }
    let first = s.render(&s.deleted);
    if first != base && oracle.verdict(&first)? != Verdict::Same {
        bail!("the start slice does not satisfy the criterion");
    }
    let depths: BTreeSet<usize> = units.iter().map(|u| u.depth).collect();
    let mut joint = Vec::new();
    loop {
        let mut changed = false;
        for &d in &depths {
            let mut groups: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
            for (i, u) in units.iter().enumerate().filter(|(_, u)| u.depth == d) {
                groups.entry(u.group).or_default().push(i);
            }
            for members in groups.values() {
                'restart: loop {
                    let alive: Vec<usize> = members.iter().copied().filter(|u| s.alive(*u)).collect();
                    for start in 0..alive.len() {
                        for width in (1..=max_width.min(alive.len() - start)).rev() {
                            let mut cand = s.deleted.clone();
                            for &u in &alive[start..start + width] {
                                cand[u] = true;
                            }
                            if oracle.verdict(&s.render(&cand))? == Verdict::Same {
                                for &u in &alive[start..start + width] {
                                    eprintln!("[{}] deleted {}", oracle.runs, label(base, &starts, &units[u]));
                                }
                                s.deleted = cand;
                                changed = true;
                                continue 'restart;
                            }
                        }
                    }
                    break;
                }
            }
        }
        if !changed && pairs {
            if let Some(group) = pair_pass(oracle, &mut s, tokens, &starts)? {
                joint.push(group);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    // Evidence: delete each kept unit alone; record the shortest distinguishing input.
    let mut evidence = String::new();
    let mut weakest: Option<(usize, String)> = None;
    for u in (0..units.len()).filter(|u| s.alive(*u)) {
        let mut cand = s.deleted.clone();
        cand[u] = true;
        let name = label(base, &starts, &units[u]);
        let reason = match oracle.verdict(&s.render(&cand))? {
            Verdict::Invalid => "invalid alone (build, run, or trace failure); joint-deletion candidate".into(),
            Verdict::Same => bail!("{name} can be deleted alone: the slice is not 1-minimal"),
            Verdict::Differs((m, set, input)) => {
                if weakest.as_ref().is_none_or(|(w, _)| m < *w) {
                    weakest = Some((m, format!("{name}, {set}: {input}")));
                }
                format!("{set}: {input} (margin {m})")
            }
        };
        evidence += &format!("{name}\n    {reason}\n");
    }
    let text = s.render(&s.deleted);
    let mask = deleted_mask(base, &text)?;
    let kept_tokens = tokens.iter().filter(|t| !mask[t.start]).count();
    let gone: Vec<String> = (0..units.len())
        .filter(|u| s.deleted[*u] && units[*u].parent.is_none_or(|p| !s.deleted[p]))
        .map(|u| label(base, &starts, &units[u]))
        .collect();
    let kept = (0..units.len()).filter(|u| s.alive(*u)).count();
    let mut summary = format!(
        "units: {} ({}), kept {kept}, deleted {} (maximal: {})\ntokens: kept {kept_tokens} of {}\n",
        units.len(),
        units.first().map_or("none", |u| if u.kind == "line" { "lines" } else { "syntax tree" }),
        units.len() - kept,
        gone.len(),
        tokens.len()
    );
    for g in &gone {
        summary += &format!("  deleted {g}\n");
    }
    for j in &joint {
        summary += &format!("  joint group {j}\n");
    }
    if let Some((m, what)) = &weakest {
        summary += &format!("smallest margin among kept units: {m} ({what})\n");
    }
    Ok(SliceResult { text, summary, evidence, weakest, kept_tokens })
}

/// Try pairs of kept, non-overlapping units that share an identifier used by at most half of the kept units.
fn pair_pass(oracle: &mut Oracle, s: &mut State, tokens: &[Tok], starts: &[usize]) -> Result<Option<String>> {
    let units = s.units;
    let alive: Vec<usize> = (0..units.len()).filter(|u| s.alive(*u)).collect();
    let ids: Vec<BTreeSet<&str>> = alive
        .iter()
        .map(|&u| {
            tokens
                .iter()
                .filter(|t| t.ident && units[u].start <= t.start && t.end <= units[u].end)
                .map(|t| &s.base[t.start..t.end])
                .collect()
        })
        .collect();
    let mut freq: BTreeMap<&str, usize> = BTreeMap::new();
    for set in &ids {
        for id in set {
            *freq.entry(id).or_default() += 1;
        }
    }
    let common = (alive.len() / 2).max(2);
    for a in 0..alive.len() {
        for b in a + 1..alive.len() {
            let (ua, ub) = (alive[a], alive[b]);
            let (x, y) = (&units[ua], &units[ub]);
            let overlap = x.start < y.end && y.start < x.end;
            if overlap || !ids[a].intersection(&ids[b]).any(|id| freq[id] <= common) {
                continue;
            }
            let mut cand = s.deleted.clone();
            cand[ua] = true;
            cand[ub] = true;
            if oracle.verdict(&s.render(&cand))? == Verdict::Same {
                let group = format!("{} + {}", label(s.base, starts, x), label(s.base, starts, y));
                eprintln!("[{}] joint deletion {group}", oracle.runs);
                s.deleted = cand;
                return Ok(Some(group));
            }
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn masks_and_reports() {
        let m = deleted_mask("a b\nc\n", "a  \nc\n").unwrap();
        assert_eq!(m, vec![false, false, true, false, false, false]);
        assert!(deleted_mask("ab\n", "ax\n").is_err());
        let keep: Vec<bool> = m.iter().map(|x| !x).collect();
        assert_eq!(line_report("a b\nc\n", &m, &keep), "L1 (part)");
    }
}
