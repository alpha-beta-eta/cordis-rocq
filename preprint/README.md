# Preprint draft

Draft of the arXiv preprint on cordis-check and the third-party dsh plugins: English (`main-en.tex`)
and Chinese (`main-zh.tex`), sharing `refs.bib`. Sections: 1 Cordis, dsh and its plugins; 2 the
checker; 3 the plugins studied, the defects, the issues and the maintainers' responses; 4 limitations
and outlook; appendix with all 32 filed issues.

Numbers come from [../checker/REPORT.md](../checker/REPORT.md), [../checker/FINDINGS.md](../checker/FINDINGS.md),
[../docs/audit/PLUGIN-AUDIT.md](../docs/audit/PLUGIN-AUDIT.md) and [../docs/audit/issues/README.md](../docs/audit/issues/README.md)
(issue states as of 2026-12-28), checked against the published report in
[../checker-report/](../checker-report/), which takes precedence.

Build:

```sh
latexmk -pdf main-en.tex
latexmk -lualatex main-zh.tex   # XeLaTeX also works where fontconfig is set up
```

Authors and the availability URL are placeholders.
