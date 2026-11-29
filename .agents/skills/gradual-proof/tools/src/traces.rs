//! The oracle's trace protocol and the criterion that compares two trace sets.
//!
//! Oracle stdout, tab-separated:
//!   set <name> <bound> <count>
//!   <name> TAB <input tokens, space-separated> TAB <tags or -> TAB <step> TAB <step> ...
//!   <name> TAB <input> TAB <tags> TAB PANIC
//! A step is a list of fields separated by `/`.

use anyhow::{bail, Context, Result};
use std::collections::BTreeMap;

/// One input row: its tags and its per-step observations (None = PANIC).
#[derive(Clone, Debug, PartialEq)]
pub struct Row {
    pub len: usize,
    pub tags: Vec<String>,
    pub steps: Option<Vec<Vec<String>>>,
}

/// set name -> (bound, input -> row)
pub type Traces = BTreeMap<String, (usize, BTreeMap<String, Row>)>;

pub fn parse(text: &str) -> Result<Traces> {
    let mut traces = Traces::new();
    let mut counts = BTreeMap::new();
    for line in text.lines().filter(|l| !l.trim().is_empty()) {
        if let Some(header) = line.strip_prefix("set ") {
            let parts: Vec<_> = header.split_whitespace().collect();
            let [name, bound, count] = parts.as_slice() else { bail!("malformed set header: {line}") };
            if traces.insert(name.to_string(), (bound.parse()?, BTreeMap::new())).is_some() {
                bail!("duplicate set {name}");
            }
            counts.insert(name.to_string(), count.parse::<usize>()?);
            continue;
        }
        let cols: Vec<_> = line.split('\t').collect();
        if cols.len() < 4 {
            bail!("malformed row: {line}");
        }
        let (bound, rows) = traces.get_mut(cols[0]).context("row before its set header")?;
        let len = cols[1].split_whitespace().count();
        if len == 0 || len > *bound {
            bail!("input length out of bound: {}", cols[1]);
        }
        let tags = if cols[2] == "-" { Vec::new() } else { cols[2].split(',').map(String::from).collect() };
        let steps = if cols.len() == 4 && cols[3] == "PANIC" {
            None
        } else {
            let steps: Vec<Vec<String>> = cols[3..].iter().map(|s| s.split('/').map(String::from).collect()).collect();
            if steps.len() != len {
                bail!("step count differs from input length: {}", cols[1]);
            }
            Some(steps)
        };
        let key = cols[1].split_whitespace().collect::<Vec<_>>().join(" ");
        if rows.insert(key, Row { len, tags, steps }).is_some() {
            bail!("duplicate input: {}", cols[1]);
        }
    }
    if traces.is_empty() {
        bail!("no trace sets");
    }
    for (name, (_, rows)) in &traces {
        if rows.len() != counts[name] {
            bail!("set {name}: {} rows, header says {}", rows.len(), counts[name]);
        }
        if rows.is_empty() {
            bail!("set {name} is empty");
        }
    }
    Ok(traces)
}

/// Which step fields to compare (D1), and which inputs (D2, by tag).
pub struct Criterion {
    pub fields: Option<Vec<usize>>,
    pub tag: Option<String>,
}

/// (margin, set, shortest distinguishing input)
pub type Difference = (usize, String, String);

impl Criterion {
    fn project<'a>(&self, step: &'a [String]) -> Vec<&'a str> {
        match &self.fields {
            None => step.iter().map(String::as_str).collect(),
            Some(f) => f.iter().map(|i| step.get(*i).map_or("", String::as_str)).collect(),
        }
    }

    fn same(&self, a: &Row, b: &Row) -> bool {
        match (&a.steps, &b.steps) {
            (None, None) => true,
            (Some(x), Some(y)) => x.len() == y.len() && x.iter().zip(y).all(|(p, q)| self.project(p) == self.project(q)),
            _ => false,
        }
    }

    pub fn selects(&self, row: &Row) -> bool {
        self.tag.as_ref().is_none_or(|t| row.tags.contains(t))
    }

    /// Per set, the shortest input (then the first in order) on which the candidate differs.
    /// Returns the largest margin = bound - length over all sets.
    pub fn margin(&self, reference: &Traces, candidate: &Traces) -> Option<Difference> {
        let mut best: Option<Difference> = None;
        for (set, (bound, rows)) in reference {
            let other = candidate.get(set).map(|(_, r)| r);
            let shortest = rows
                .iter()
                .filter(|(_, row)| self.selects(row))
                .filter(|(input, row)| !other.and_then(|o| o.get(*input)).is_some_and(|c| self.same(row, c)))
                .min_by_key(|(input, row)| (row.len, (*input).clone()));
            if let Some((input, row)) = shortest {
                let m = bound - row.len;
                if best.as_ref().is_none_or(|(b, _, _)| m > *b) {
                    best = Some((m, set.clone(), input.clone()));
                }
            }
        }
        best
    }

    pub fn describe(&self) -> String {
        format!(
            "fields {}, condition {}",
            self.fields.as_ref().map_or("all".into(), |f| format!("{f:?}")),
            self.tag.as_deref().unwrap_or("all inputs")
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const BASE: &str = "set s 2 3\ns\tR\t-\t/0\ns\tR R\tserial\t/0\t1/0\ns\t0\t-\t/0\n";

    #[test]
    fn parses_and_rejects_bad_sets() {
        assert_eq!(parse(BASE).unwrap()["s"].1.len(), 3);
        assert!(parse("set s 2 2\ns\tR\t-\t/0\n").is_err());
        assert!(parse("set s 2 2\ns\tR\t-\t/0\ns\tR\t-\t/0\n").is_err());
        assert!(parse("set s 1 1\ns\tR R\t-\t/0\t/0\n").is_err());
        assert!(parse("set s 2 1\ns\tR R\t-\t/0\n").is_err());
        assert!(parse("").is_err());
    }

    #[test]
    fn margin_projection_tags_and_panics() {
        let base = parse(BASE).unwrap();
        let late = parse("set s 2 3\ns\tR\t-\t/0\ns\tR R\tserial\t/0\t/0\ns\t0\t-\t/0\n").unwrap();
        let all = Criterion { fields: None, tag: None };
        assert_eq!(all.margin(&base, &base), None);
        assert_eq!(all.margin(&base, &late), Some((0, "s".into(), "R R".into())));
        assert_eq!(Criterion { fields: Some(vec![1]), tag: None }.margin(&base, &late), None);
        assert_eq!(Criterion { fields: None, tag: Some("x".into()) }.margin(&base, &late), None);
        let p = parse("set s 1 1\ns\tR\t-\tPANIC\n").unwrap();
        let ok = parse("set s 1 1\ns\tR\t-\t/0\n").unwrap();
        assert!(all.margin(&p, &ok).is_some());
    }
}
