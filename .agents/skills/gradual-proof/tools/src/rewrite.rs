//! Token patterns with holes, matched against the grammar's tokens, and template expansion.

use crate::{
    config::Rule,
    lang::{PatTok, Tok},
};
use anyhow::{bail, Result};
use regex::Regex;
use std::collections::BTreeMap;

fn is_open(t: &str) -> bool {
    matches!(t, "(" | "[" | "{")
}

fn is_close(t: &str) -> bool {
    matches!(t, ")" | "]" | "}")
}

type Binds = Vec<(String, usize, usize)>;

struct Matcher<'a> {
    src: &'a str,
    toks: &'a [Tok],
    pat: &'a [PatTok],
}

impl Matcher<'_> {
    fn text(&self, i: usize) -> &str {
        &self.src[self.toks[i].start..self.toks[i].end]
    }

    /// A repeated hole name must bind the same token texts.
    fn consistent(&self, binds: &Binds, name: &str, a: usize, b: usize) -> bool {
        binds
            .iter()
            .filter(|(n, _, _)| n == name)
            .all(|(_, x, y)| y - x == b - a && (0..b - a).all(|k| self.text(x + k) == self.text(a + k)))
    }

    fn at(&self, pi: usize, ti: usize, binds: &mut Binds) -> Option<usize> {
        if pi == self.pat.len() {
            return Some(ti);
        }
        let n = self.toks.len();
        match &self.pat[pi] {
            PatTok::Lit(s) => (ti < n && self.text(ti) == s).then(|| self.at(pi + 1, ti + 1, binds)).flatten(),
            PatTok::Hole(name, true) => {
                if ti < n && self.toks[ti].ident && self.consistent(binds, name, ti, ti + 1) {
                    binds.push((name.clone(), ti, ti + 1));
                    if let Some(e) = self.at(pi + 1, ti + 1, binds) {
                        return Some(e);
                    }
                    binds.pop();
                }
                None
            }
            PatTok::Hole(name, false) => {
                let (mut depth, mut k) = (0i32, ti);
                loop {
                    if depth == 0 && self.consistent(binds, name, ti, k) {
                        binds.push((name.clone(), ti, k));
                        if let Some(e) = self.at(pi + 1, k, binds) {
                            return Some(e);
                        }
                        binds.pop();
                    }
                    if k >= n {
                        return None;
                    }
                    let t = self.text(k);
                    if is_open(t) {
                        depth += 1;
                    } else if is_close(t) {
                        depth -= 1;
                        if depth < 0 {
                            return None;
                        }
                    }
                    k += 1;
                }
            }
        }
    }
}

pub struct Site {
    pub start: usize,
    pub end: usize,
    pub binds: BTreeMap<String, String>,
}

/// All non-overlapping matches, left to right.
pub fn find_sites(src: &str, toks: &[Tok], pattern: &[PatTok]) -> Vec<Site> {
    let m = Matcher { src, toks, pat: pattern };
    let mut sites = Vec::new();
    let mut ti = 0;
    while ti < toks.len() {
        let mut binds = Binds::new();
        match m.at(0, ti, &mut binds) {
            Some(end) if end > ti => {
                let binds = binds
                    .into_iter()
                    .map(|(name, a, b)| {
                        let text = if b > a { src[toks[a].start..toks[b - 1].end].to_string() } else { String::new() };
                        (name, text)
                    })
                    .collect();
                sites.push(Site { start: toks[ti].start, end: toks[end - 1].end, binds });
                ti = end;
            }
            _ => ti += 1,
        }
    }
    sites
}

/// Substitute `$name` holes. `$$` is a literal `$`.
pub fn expand(template: &str, binds: &BTreeMap<String, String>) -> Result<String> {
    let hole = Regex::new(r"\$\$|\$([A-Za-z_][A-Za-z0-9_]*)").unwrap();
    let mut missing = None;
    let out = hole.replace_all(template, |c: &regex::Captures| match c.get(1) {
        None => "$".to_string(),
        Some(n) => binds.get(n.as_str()).cloned().unwrap_or_else(|| {
            missing = Some(n.as_str().to_string());
            String::new()
        }),
    });
    if let Some(n) = missing {
        bail!("template hole ${n} is not in the pattern");
    }
    Ok(out.into_owned())
}

pub fn apply(src: &str, rule: &Rule, sites: &[&Site]) -> Result<String> {
    let mut out = src.to_string();
    let mut ordered: Vec<&&Site> = sites.iter().collect();
    ordered.sort_by_key(|s| std::cmp::Reverse(s.start));
    for s in ordered {
        out.replace_range(s.start..s.end, &expand(&rule.template, &s.binds)?);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        config::{Level, Scope},
        lang::{parse, pattern, table},
    };

    fn sites(lang: &str, src: &str, pat: &str) -> Vec<Site> {
        let l = &table()[lang];
        let toks = parse(l, src).unwrap().tokens;
        find_sites(src, &toks, &pattern(l, pat).unwrap())
    }

    #[test]
    fn matches_holes_and_applies() {
        let src = "fn f() { let c = { let s = l(); t(s); cur }; for f in c { (f)(); } q.r(a, (b)); q.r(z); }";
        let s = sites("rust", src, "q.r($x);");
        assert_eq!(s.len(), 2);
        assert_eq!(s[0].binds["x"], "a, (b)");
        let s = sites("rust", src, "let $v:ident = { $body cur }; for f in $v { $call }");
        assert_eq!(s.len(), 1);
        assert_eq!(s[0].binds["body"], "let s = l(); t(s);");
        let rule = Rule {
            name: "r".into(),
            level: Level::B,
            channels: vec![],
            scope: Scope::Each,
            pattern: String::new(),
            template: "{ $body for f in cur { $call } }".into(),
        };
        let out = apply(src, &rule, &[&s[0]]).unwrap();
        assert!(out.contains("{ let s = l(); t(s); for f in cur { (f)(); } } q.r"));
        assert!(expand("$nope", &BTreeMap::new()).is_err());
    }

    #[test]
    fn repeated_holes_and_comments() {
        assert_eq!(sites("rust", "fn g() { f(1, 2); f(3, 3); }", "f($a, $a)").len(), 1);
        // Comments are not tokens, so they never block a match.
        assert_eq!(sites("rust", "fn g() { f(1, /* x */ 2); }", "f(1, 2)").len(), 1);
        assert_eq!(sites("python", "x = len(self.items) >= self.size\n", "len(self.items) >= self.size").len(), 1);
    }
}
