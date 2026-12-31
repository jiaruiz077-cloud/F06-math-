# Central control of faithful prime ideals in modular Iwasawa algebras

[Jiarui Zhang](https://orcid.org/0009-0007-3220-6520) · December 2026 · Preprint

[Article](../../X2-Central-Control-in-Modular-Iwasawa-Algebras.pdf) · [TeX](main.tex) · [Lean proofs](anc/README.md) · [SHA-256](SHA256SUMS.txt)

Theorem A concerns faithful primes of the completed group algebra of a complete p-valued group of finite rank in characteristic p. Theorem B gives a local criterion for control by a subgroup of index p.

The accompanying Lean 4 files prove Lemma 3.1 and Proposition 3.2. The local and global control theorems are paper proofs. Section 3 is the only section covered by the formalization.

The article was written primarily with OpenAI Codex. No independent human verification or peer review is claimed.

## Reproduction

Compile main.tex with pdfLaTeX, with shell escape disabled. Run three passes to resolve all cross-references. The TeX file is self-contained. See the [supplement](anc/README.md) for the Lean version, Mathlib revision and replay instructions. Check the digests from the repository root.

## Licenses

- Jiarui Zhang's article (the PDF and main.tex) and accompanying documentation are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).
- The original Lean and Python code in this supplement is licensed under the [Apache License, Version 2.0](anc/LICENSE).
- These terms concern this item only. They do not change the terms of other papers in the repository or of third-party dependencies.
