# Lean 4 Formalizations in Complexity Theory

> **Toolchain & Mathlib4 Pin:** `leanprover/lean4:v4.36.0` · Mathlib4 `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Every package in this repository is a standalone Lean 4 (`module`) project (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`) with zero `sorry` outside `Challenge.lean`, zero custom `axiom`, zero `native_decide`, pure-Mathlib4 `Challenge.lean` interfaces (`< 300` lines), and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
> **Methodology & Attribution Disclosure:** Authored by Paul Miller with AI assistance and mechanically verified in the Lean 4 kernel (`Audit.lean` and `lake comparator` / Nanoda). Prior literature is credited explicitly inside each package. Prior to external peer review, results are stated as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Research Spotlight: Unrestricted Binary Polynomial Multiplication

These two companion packages study the unrestricted non-bilinear Boolean multiplicative complexity $\mathrm{MC}(\mathrm{Mul}_n)$ — the minimum number of `AND` gates required to compute full binary polynomial multiplication over $\mathbb{F}_2$ with free `XOR`s, constants, and unrestricted reuse of intermediate nonlinear wires.

| Package | Headline Result | Notes & Verification |
|---|---|---|
| [`mul-mc-all-n/`](./mul-mc-all-n/) | We prove in Lean 4 a $2n + \Omega(\sqrt{n})$ lower bound ($3m^2 + 17m + 8 \le n \implies \mathrm{MC}(\mathrm{Mul}_n) \ge 2n + 2m + 1$, asymptotically $2n + \frac{2}{\sqrt{3}}\sqrt{n} - O(1)$) on the number of `AND` gates required for full binary polynomial multiplication with free affine operations and unrestricted intermediate computations, together with fixed-AND-depth linear $(2 + c_d)n$ bounds, a MacWilliams `deg ≤ 2` bound, sharp rectangular Hankel/Toeplitz rank-subspace theorems (crediting Meshulam 1995), and binary matrix multiplication bounds (crediting Obuchi Dec. 2026 for surpassing $2n^2$ on square matrices). | 29 headline theorems · `Audit.lean` + Nanoda + local `con-ron` (~70 s) · Palomar-ready |
| [`mul-mc-finite-ladder/`](./mul-mc-finite-ladder/) | We prove that multiplying two five-coefficient binary polynomials requires at least 12 `AND` gates and verify a known 13-gate construction ($12 \le \mathrm{MC}(\mathrm{Mul}_5) \le 13$), narrowing the previously documented unrestricted `11–13` interval (Morse `arXiv:2608.30238`, Obuchi, Slop Dealer), alongside $11 \le \mathrm{MC}(\mathrm{Mul}_{4,5}) \le 12$, $13 \le \mathrm{MC}(\mathrm{Mul}_{5,6}) \le 16$, $14 \le \mathrm{MC}(\mathrm{Mul}_6) \le 17$, and $16 \le \mathrm{MC}(\mathrm{Mul}_7) \le 22$. | 15 headline theorems · `Audit.lean` clean; see [`mul-mc-finite-ladder/README.md`](./mul-mc-finite-ladder/README.md) for Comparator runtime/provenance note |

---

## Companion Manuscript

A self-contained 33-page mathematical exposition expanding every proof from `mul-mc-all-n` and `mul-mc-finite-ladder` (so readers can verify the unrestricted alternating-shift argument, fixed-depth bounds, and finite ladder without reading Lean) is included in [`paper/`](./paper/):

- **Manuscript:** [`paper/paper.pdf`](./paper/paper.pdf) · [`paper/paper.tex`](./paper/paper.tex) · [`paper/paper.md`](./paper/paper.md)
- **Traceability & Independent Checks:** [`paper/concordance.csv`](./paper/concordance.csv) (267 Lean declarations mapped to paper theorems) · [`paper/check_paper.py`](./paper/check_paper.py)

---

## Supporting Library

| Package | Summary | Notes & Verification |
|---|---|---|
| [`apsp-seth-tropical-n3/`](./apsp-seth-tropical-n3/) | We formalize exact gate counts ($n^3$ additions and $2n^3 - n^2$ total gates, crediting Kerr 1970 and Jerrum–Snir 1982) for integer min-plus matrix multiplication and several classical fine-grained reductions. Potential starting point for [CSLib Frontier #3076](https://github.com/cslib-community/cslib-frontier/issues/3076). | 12 headline theorems · `Audit.lean` + Nanoda · Palomar-ready |

---

## Companion Repository (`mathadjacent`)

Additional verified Lean 4 formalizations — including packages that use an earlier toolchain or local statement imports (kept out of this repository so repository-wide Palomar checks stay clean), classical/CSLib-adjacent libraries (`b2-4n-floor`, `razborov-smolensky-ac0p`, `algebraic-rigidity-and-ips`, `b2-superlinear-distinctness`), and archived constructions (`crossing-width-free-fermion`) — live in the companion [**`futurepaul/mathadjacent`**](https://github.com/futurepaul/mathadjacent) repository.

---

## Verifying Any Package Locally

Inside any package directory `<pkg>/`:

```bash
lake exe cache get
lake build Challenge && lake build --wfail <LibraryRoot> Solution Audit && lake env lean Audit.lean
```

For Comparator / Nanoda replay (see each package's `README.md` for exact target names and timing notes):

```bash
export PATH="$(dirname "$(elan which lean)"):$PATH"
lake comparator
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
