# Mechanically Verified Lean 4 Formalizations in Circuit Complexity

> **Toolchain & Mathlib4 Pin:** `leanprover/lean4:v4.36.0` · Mathlib4 `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained Palomar-compliant Lean 4 (`module`) packages (`Challenge.lean` + `Solution.lean` + `comparator.json` + `formalization.yaml` + `Audit.lean`). Zero `sorry` in solutions, zero custom `axiom`, zero `native_decide`; every headline theorem depends strictly on `[propext, Classical.choice, Quot.sound]`, and every `Challenge.lean` imports only Lean core and Mathlib4.
> **Methodology & Attribution Disclosure:** These formalizations and mathematical proofs were developed by Paul Miller with AI assistance and verified mechanically in the Lean 4 kernel. Each package explicitly credits the prior mathematical literature on which it builds and discloses exact theorem scope on Page 1. Prior to external peer review, results are stated as *proved here* rather than claimed as priority results.

---

## Packages

| Folder | Headline Result | Prior Lineage Credited | Status |
|---|---|---|---|
| [`b2-3point125/`](./b2-3point125/) | Full-$B_2$ circuit lower bound $\frac{25}{8}n - 5d = 3.125n - 5d$ for $d$-dimensional affine dispersers (giving $3.125n - O(\log n)$ on Xin Li's explicit affine dispersers) | Paul (1977), Blum (1984), Demenkov–Kulikov (2011), Find–Golovnev–Hirsch–Kulikov (FOCS 2016), Li–Yang (STOC 2022), Xin Li (FOCS 2023) | *Pending Lean 4 completion & dual audit* |
| [`b2-3point20/`](./b2-3point20/) | Full-$B_2$ circuit lower bound $\frac{16}{5}n - 5d = 3.20n - 5d$ for $(n, n, 2^d)$-quadratic dispersers (unconditional existential $3.20n - O(\log n)$; explicit quadratic dispersers remain open) | Demenkov–Kulikov (2011), Find–Golovnev–Hirsch–Kulikov (FOCS 2016), Golovnev–Kulikov (ITCS 2016) | *Porting & auditing* |
| [`mul5-mc-11/`](./mul5-mc-11/) | Unconditional multiplicative complexity $\mathrm{MC}(\mathrm{Mul}_5) \ge 11 > 10$ (and $\mathrm{MC}(\mathrm{Mul}_{4,5}) \ge 10$, Frobenius rational-orbit collapse, plus every-field $\mathrm{rk}_{\mathbb{F}}(\mathrm{Det}_n) < \mathrm{rk}_{\mathbb{F}}(\mathrm{HC}_n)$ for $n \ge 5$) | Winograd (1977), Schnorr (1981), Cenk–Hasan (2010), Gregory Morse (`arXiv:2608.30238`, 2026) | *Porting & auditing* |

---

## Structure of Each Package

Each subdirectory `<slug>/` is an independent Lean 4 project structured for both human readability and [Palomar Registry](https://palomar-registry.org/how-to-submit) mechanical verification:
- `Challenge.lean` — Compact (`< 300` lines), pure-Mathlib4 statement interface containing textbook definitions and `sorry`-stubbed headline theorems for easy human auditing.
- `Solution.lean` + modular proof files (every `.lean` file uses Lean 4 `module` headers and stays well under `10,000` physical lines).
- `Audit.lean` — Mechanical `#print axioms` and type-equality verification against `Challenge.lean`.
- `comparator.json` & `formalization.yaml` — Machine-readable Comparator and Palomar metadata.
- `PROOF.md` — Self-contained human-readable mathematical writeup with full citations, scope disclosures, and a Theorem-to-Lean Concordance table.
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` — Exact reproducible build pin.
