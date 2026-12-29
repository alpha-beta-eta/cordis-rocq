//! Languages, syntax trees, deletion units, and tokens. All parsing goes through tree-sitter.

use anyhow::{bail, Context, Result};
use regex::Regex;
use serde::Deserialize;
use std::{
    collections::{BTreeMap, HashMap},
    path::Path,
    sync::OnceLock,
};
use tree_sitter::{Node, Parser, Tree};

/// One entry of languages.toml.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Language {
    #[serde(skip)]
    pub name: String,
    pub grammar: String,
    #[serde(default)]
    pub extensions: Vec<String>,
    #[serde(default)]
    pub containers: Vec<String>,
    #[serde(default)]
    pub units: Vec<String>,
    #[serde(default)]
    pub functions: Vec<String>,
    #[serde(default)]
    pub macro_bodies: Vec<String>,
    /// [prefix, suffix] around a rewrite pattern, so a fragment parses in a statement context.
    #[serde(default)]
    pub pattern_wrap: Vec<String>,
}

const LANGUAGES: &str = include_str!("../languages.toml");

pub fn table() -> &'static BTreeMap<String, Language> {
    static TABLE: OnceLock<BTreeMap<String, Language>> = OnceLock::new();
    TABLE.get_or_init(|| {
        let mut t: BTreeMap<String, Language> = toml::from_str(LANGUAGES).expect("languages.toml is valid");
        for (name, lang) in t.iter_mut() {
            lang.name = name.clone();
        }
        t
    })
}

/// Select by name, or by the target's file extension.
pub fn select(name: Option<&str>, target: &Path) -> Result<Language> {
    let t = table();
    let known = || t.keys().cloned().collect::<Vec<_>>().join(", ");
    if let Some(n) = name {
        return t.get(n).cloned().with_context(|| format!("unknown language `{n}`; known: {}", known()));
    }
    let ext = target.extension().and_then(|e| e.to_str()).unwrap_or("");
    t.values()
        .find(|l| l.extensions.iter().any(|e| e == ext))
        .cloned()
        .with_context(|| format!("no language for extension `.{ext}`; set `language` (known: {})", known()))
}

/// The compiled grammars. Add an arm here when you add a grammar crate.
fn grammar(name: &str) -> Result<tree_sitter::Language> {
    Ok(match name {
        "rust" => tree_sitter_rust::LANGUAGE.into(),
        "c" => tree_sitter_c::LANGUAGE.into(),
        "cpp" => tree_sitter_cpp::LANGUAGE.into(),
        "java" => tree_sitter_java::LANGUAGE.into(),
        "go" => tree_sitter_go::LANGUAGE.into(),
        "javascript" => tree_sitter_javascript::LANGUAGE.into(),
        "typescript" => tree_sitter_typescript::LANGUAGE_TYPESCRIPT.into(),
        "python" => tree_sitter_python::LANGUAGE.into(),
        other => bail!("no compiled grammar `{other}`"),
    })
}

/// A deletion unit: a byte span, its nearest enclosing unit, and its sibling group.
#[derive(Clone, Debug)]
pub struct Unit {
    pub start: usize,
    pub end: usize,
    pub parent: Option<usize>,
    /// Units with the same group are siblings (children of one syntax node).
    pub group: usize,
    pub depth: usize,
    pub kind: String,
    /// Inside a function body.
    pub in_fn: bool,
}

#[derive(Clone, Copy, Debug)]
pub struct Tok {
    pub start: usize,
    pub end: usize,
    pub ident: bool,
}

pub struct Syntax {
    pub units: Vec<Unit>,
    pub tokens: Vec<Tok>,
    /// ERROR or MISSING nodes in the main tree, and inside re-parsed macro bodies.
    pub errors: usize,
    pub macro_errors: usize,
}

fn parse_text(lang: &tree_sitter::Language, text: &str) -> Result<Tree> {
    let mut p = Parser::new();
    p.set_language(lang).context("grammar version mismatch")?;
    p.parse(text, None).context("tree-sitter returned no tree")
}

/// Literals are one token; units never start inside them.
fn atomic(kind: &str) -> bool {
    kind.contains("string") || kind.contains("char_literal") || kind == "rune_literal"
}

struct Walker<'a> {
    lang: &'a Language,
    ts: tree_sitter::Language,
    src: &'a str,
    units: Vec<Unit>,
    tokens: Vec<Tok>,
    errors: usize,
    macro_errors: usize,
    groups: HashMap<(usize, usize), usize>,
    tree_no: usize,
}

impl Walker<'_> {
    fn group(&mut self, node: Node) -> usize {
        let n = self.groups.len();
        *self.groups.entry((self.tree_no, node.id())).or_insert(n)
    }

    fn is(&self, list: &[String], kind: &str) -> bool {
        list.iter().any(|k| k == kind)
    }

    /// `offset` maps bytes of a re-parsed macro body back to the file. `main` = the file's own tree.
    fn walk(&mut self, node: Node, parent: Option<usize>, in_fn: bool, offset: usize, main: bool) {
        if node.is_error() || node.is_missing() {
            if main {
                self.errors += 1;
            } else {
                self.macro_errors += 1;
            }
        }
        if node.child_count() == 0 || atomic(node.kind()) {
            if main && !node.is_extra() && node.end_byte() > node.start_byte() {
                let ident = node.is_named() && node.kind().contains("identifier");
                self.tokens.push(Tok { start: node.start_byte() + offset, end: node.end_byte() + offset, ident });
            }
            return;
        }
        let container = self.is(&self.lang.containers, node.kind());
        let group = self.group(node);
        let mut cursor = node.walk();
        let kids: Vec<Node> = node.children(&mut cursor).collect();
        for (i, &child) in kids.iter().enumerate() {
            // Comments are extras. Error-recovery nodes are extras too, but their tokens count.
            if child.is_extra() && !child.is_error() {
                continue;
            }
            let kind = child.kind();
            let transparent = self.is(&self.lang.containers, kind);
            let field = node.field_name_for_child(i as u32);
            let mut span = None;
            let mut label = kind.to_string();
            if child.is_named() && !child.is_error() && !transparent && (container || self.is(&self.lang.units, kind)) {
                span = Some((child.start_byte(), child.end_byte()));
            } else if field == Some("alternative") && child.is_named() && i > 0 && kids[i - 1].kind() == "else" {
                span = Some((kids[i - 1].start_byte(), child.end_byte()));
                label = "else".into();
            }
            let id = span.map(|(s, e)| {
                let depth = parent.map_or(0, |p| self.units[p].depth + 1);
                self.units.push(Unit { start: s + offset, end: e + offset, parent, group, depth, kind: label, in_fn });
                self.units.len() - 1
            });
            let child_fn = in_fn || self.is(&self.lang.functions, kind);
            let next = id.or(parent);
            self.walk(child, next, child_fn, offset, main);
            if kind == "macro_invocation" {
                self.macro_body(child, next, child_fn, offset);
            }
        }
    }

    /// Parse the `{ ... }` of a listed macro (for example `verus!`) as code of the same language.
    fn macro_body(&mut self, m: Node, parent: Option<usize>, in_fn: bool, offset: usize) {
        let src = self.src;
        let name = m.child_by_field_name("macro").map(|n| &src[n.start_byte() + offset..n.end_byte() + offset]);
        if !name.is_some_and(|n| self.lang.macro_bodies.iter().any(|b| b == n)) {
            return;
        }
        let mut cursor = m.walk();
        let Some(tt) = m.children(&mut cursor).find(|c| c.kind() == "token_tree") else {
            return;
        };
        let (s, e) = (tt.start_byte() + 1 + offset, tt.end_byte() - 1 + offset);
        let Ok(tree) = parse_text(&self.ts, &src[s..e]) else {
            return;
        };
        self.tree_no += 1;
        self.walk(tree.root_node(), parent, in_fn, s, false);
    }
}

pub fn parse(lang: &Language, src: &str) -> Result<Syntax> {
    let ts = grammar(&lang.grammar)?;
    let tree = parse_text(&ts, src)?;
    let mut w = Walker {
        lang,
        ts,
        src,
        units: Vec::new(),
        tokens: Vec::new(),
        errors: 0,
        macro_errors: 0,
        groups: HashMap::new(),
        tree_no: 0,
    };
    // The root itself is a container when its kind is listed (source_file, module, program, ...).
    w.walk(tree.root_node(), None, false, 0, true);
    w.tokens.sort_by_key(|t| t.start);
    Ok(Syntax { units: w.units, tokens: w.tokens, errors: w.errors, macro_errors: w.macro_errors })
}

// ---------------------------------------------------------------- unit selections

/// Keep the selected units. A parent link points to the nearest kept ancestor; depths restart at kept roots.
fn reindex(units: &[Unit], keep: impl Fn(&Unit) -> bool) -> Vec<Unit> {
    let mut map = vec![usize::MAX; units.len()];
    let mut out: Vec<Unit> = Vec::new();
    for (i, u) in units.iter().enumerate() {
        if !keep(u) {
            continue;
        }
        map[i] = out.len();
        let mut p = u.parent;
        while let Some(k) = p {
            if map[k] != usize::MAX {
                break;
            }
            p = units[k].parent;
        }
        let parent = p.map(|k| map[k]);
        let depth = parent.map_or(0, |k| out[k].depth + 1);
        out.push(Unit { parent, depth, ..u.clone() });
    }
    out
}

pub fn line_starts(src: &str) -> Vec<usize> {
    std::iter::once(0).chain(src.match_indices('\n').map(|(i, _)| i + 1)).collect()
}

pub fn position(starts: &[usize], byte: usize) -> (usize, usize) {
    let line = starts.partition_point(|s| *s <= byte) - 1;
    (line + 1, byte - starts[line] + 1)
}

/// `fn-statements` (default), `tree`, or line units: `fn-bodies`, `all`, `lines A-B ...`.
pub fn select_units(syntax: &Syntax, src: &str, spec: &str) -> Result<Vec<Unit>> {
    let words: Vec<&str> = spec.split_whitespace().collect();
    match words.as_slice() {
        ["fn-statements"] => return Ok(reindex(&syntax.units, |u| u.in_fn)),
        ["tree"] => return Ok(syntax.units.clone()),
        _ => {}
    }
    // Line units: lines on which a token starts (comments and blank lines are not code).
    let starts = line_starts(src);
    let mut first_tok: BTreeMap<usize, usize> = BTreeMap::new();
    for t in &syntax.tokens {
        first_tok.entry(position(&starts, t.start).0).or_insert(t.start);
    }
    let body: Vec<Unit> = reindex(&syntax.units, |u| u.in_fn);
    let lines: Vec<usize> = match words.as_slice() {
        ["all"] => first_tok.keys().copied().collect(),
        ["fn-bodies"] => first_tok
            .iter()
            .filter(|(_, at)| body.iter().any(|u| u.start <= **at && **at < u.end))
            .map(|(l, _)| *l)
            .collect(),
        ["lines", ranges @ ..] => {
            let mut v = Vec::new();
            for r in ranges {
                let (a, b) = r.split_once('-').unwrap_or((r, r));
                let (a, b): (usize, usize) = (a.parse()?, b.parse()?);
                v.extend(first_tok.keys().copied().filter(|l| (a..=b).contains(l)));
            }
            v.sort();
            v.dedup();
            v
        }
        _ => bail!("units: fn-statements | tree | fn-bodies | all | lines A-B ..."),
    };
    Ok(lines
        .into_iter()
        .map(|l| {
            let s = starts[l - 1];
            let e = starts.get(l).map_or(src.len(), |n| n - 1);
            Unit { start: s, end: e, parent: None, group: 0, depth: 0, kind: "line".into(), in_fn: true }
        })
        .collect())
}

pub fn label(src: &str, starts: &[usize], u: &Unit) -> String {
    let (l1, c1) = position(starts, u.start);
    let (l2, c2) = position(starts, u.end.saturating_sub(1).max(u.start));
    let first: String = src[u.start..u.end].lines().next().unwrap_or("").trim().chars().take(60).collect();
    let span = if l1 == l2 { format!("L{l1}:{c1}-{c2}") } else { format!("L{l1}:{c1}-L{l2}:{c2}") };
    format!("{span} {} `{first}`", u.kind)
}

// ---------------------------------------------------------------- patterns

/// One element of a rewrite pattern: a literal token text, or a hole.
#[derive(Debug, Clone, PartialEq)]
pub enum PatTok {
    Lit(String),
    /// (name, one identifier only). A sequence hole matches a balanced token sequence, shortest first.
    Hole(String, bool),
}

/// Tokenize a pattern with the language's grammar. `$x` and `$x:ident` become placeholder identifiers
/// before parsing, so the pattern lexes exactly like the target. `$$` is a literal `$`.
pub fn pattern(lang: &Language, text: &str) -> Result<Vec<PatTok>> {
    let hole = Regex::new(r"\$\$|\$([A-Za-z_][A-Za-z0-9_]*)(:ident)?").unwrap();
    let marked = hole.replace_all(text, |c: &regex::Captures| match (c.get(1), c.get(2)) {
        (None, _) => "$".to_string(),
        (Some(n), None) => format!("__gp_seq_{}__", n.as_str()),
        (Some(n), Some(_)) => format!("__gp_id_{}__", n.as_str()),
    });
    let (prefix, suffix) = match lang.pattern_wrap.as_slice() {
        [p, s] => (format!("{p}\n"), format!("\n{s}")),
        _ => (String::new(), String::new()),
    };
    let wrapped = format!("{prefix}{marked}{suffix}");
    let (lo, hi) = (prefix.len(), prefix.len() + marked.len());
    let syn = parse(lang, &wrapped)?;
    let place = Regex::new(r"^__gp_(seq|id)_([A-Za-z0-9_]+)__$").unwrap();
    let out: Vec<PatTok> = syn
        .tokens
        .iter()
        .filter(|t| lo <= t.start && t.end <= hi)
        .map(|t| {
            let s = &wrapped[t.start..t.end];
            match place.captures(s) {
                Some(c) => PatTok::Hole(c[2].to_string(), &c[1] == "id"),
                None => PatTok::Lit(s.to_string()),
            }
        })
        .collect();
    match out.first() {
        None => bail!("empty pattern"),
        Some(PatTok::Hole(_, false)) => bail!("a pattern must not start with a sequence hole"),
        _ => Ok(out),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lang(n: &str) -> Language {
        table()[n].clone()
    }

    fn shape(n: &str, src: &str) -> Vec<(String, usize, String)> {
        let syn = parse(&lang(n), src).unwrap();
        select_units(&syn, src, "fn-statements")
            .unwrap()
            .iter()
            .map(|u| (u.kind.clone(), u.depth, src[u.start..u.end].lines().next().unwrap().trim().to_string()))
            .collect()
    }

    fn firsts(v: &[(String, usize, String)]) -> Vec<&str> {
        v.iter().map(|x| x.2.as_str()).collect()
    }

    #[test]
    fn table_and_grammars_load() {
        for (name, l) in table() {
            assert!(grammar(&l.grammar).is_ok(), "{name}");
            assert!(parse(l, "").is_ok(), "{name}");
        }
        assert_eq!(select(None, Path::new("x.py")).unwrap().name, "python");
        assert!(select(None, Path::new("x.unknown")).is_err());
    }

    #[test]
    fn rust_statements_else_and_arms() {
        let src = "impl M {\n    fn f(&self) {\n        if a {\n            return;\n        } else {\n            x(); // c\n        }\n        let y = { g(); h };\n        match y { A => { a(); } B => b(), }\n        S { p: 1, q: 2 }\n    }\n}\n";
        let v = shape("rust", src);
        assert_eq!(
            firsts(&v),
            vec!["if a {", "return;", "else {", "x();", "let y = { g(); h };", "g();", "h", "match y { A => { a(); } B => b(), }", "A => { a(); }", "a();", "B => b(),", "S { p: 1, q: 2 }", "p: 1", "q: 2"]
        );
        assert_eq!(v[2].0, "else_clause");
        let syn = parse(&lang("rust"), src).unwrap();
        assert_eq!(syn.errors, 0);
        // Tokens skip comments; identifiers are named leaves.
        assert!(!syn.tokens.iter().any(|t| &src[t.start..t.end] == "c"));
        assert!(syn.tokens.iter().any(|t| t.ident && &src[t.start..t.end] == "y"));
        assert!(!syn.tokens.iter().any(|t| t.ident && &src[t.start..t.end] == "match"));
    }

    #[test]
    fn verus_macro_body_is_parsed() {
        let src = "verus! {\nfn r(x: u8) -> (o: u8)\n    ensures o == x,\n{\n    let y = x;\n    y\n}\n}\n";
        let v = shape("rust", src);
        assert_eq!(firsts(&v), vec!["let y = x;", "y"]);
    }

    #[test]
    fn java_else_via_alternative_field() {
        let src = "class A { int f(int c) { if (c > 0) { c--; } else { c++; } try { g(); } catch (E e) { h(); } return c; } }";
        let v = shape("java", src);
        assert!(firsts(&v).contains(&"else { c++; }"), "{v:?}");
        assert!(firsts(&v).contains(&"catch (E e) { h(); }"), "{v:?}");
    }

    #[test]
    fn go_and_python() {
        let go = "package m\nfunc f(x int) int {\n\ty := x + 1\n\tif y > 2 {\n\t\treturn y\n\t} else {\n\t\ty++\n\t}\n\treturn 0\n}\n";
        let v = shape("go", go);
        assert_eq!(firsts(&v), vec!["y := x + 1", "if y > 2 {", "return y", "else {", "y++", "return 0"]);
        let py = "class A:\n    def f(self, x):\n        y = x  # c\n        if y:\n            return (y +\n                1)\n        else:\n            pass\n        return 0\n";
        let v = shape("python", py);
        let d: Vec<(usize, &str)> = v.iter().map(|x| (x.1, x.2.as_str())).collect();
        assert_eq!(d, vec![(0, "y = x"), (0, "if y:"), (1, "return (y +"), (1, "else:"), (2, "pass"), (0, "return 0")]);
    }

    #[test]
    fn line_units_skip_comments() {
        let src = "fn f() {\n    // c\n    a();\n\n    b();\n}\n";
        let syn = parse(&lang("rust"), src).unwrap();
        let u = select_units(&syn, src, "fn-bodies").unwrap();
        assert_eq!(u.iter().map(|u| src[u.start..u.end].trim()).collect::<Vec<_>>(), vec!["a();", "b();"]);
    }

    #[test]
    fn patterns_lex_like_targets() {
        let p = pattern(&lang("rust"), "state.current_gp.restart($arg);").unwrap();
        assert!(p.contains(&PatTok::Hole("arg".into(), false)));
        assert!(p.contains(&PatTok::Lit(".".into())));
        let p = pattern(&lang("python"), "len($x:ident) >= self.size").unwrap();
        assert_eq!(p[2], PatTok::Hole("x".into(), true));
        assert!(pattern(&lang("rust"), "$x foo").is_err());
        // A bare call and an invalid fragment still lex completely (error-recovery tokens count).
        assert_eq!(pattern(&lang("rust"), "f(1, 2)").unwrap().len(), 6);
        let p = pattern(&lang("rust"), "let $v:ident = { $body cur };").unwrap();
        assert!(p.contains(&PatTok::Lit("cur".into())), "{p:?}");
    }
}
