# `mul-mc-finite-ladder`: Unrestricted Multiplicative Complexity Intervals for Five Binary Polynomial Products

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained Lean 4 (`module`) package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`). Zero `sorry` outside `Challenge.lean`, zero custom `axiom`, zero `native_decide`; finite certificate and coverage checks reduce inside the Lean kernel (`decide +kernel`), and all 15 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]`. `lake comparator` passed with both Nanoda and Lean's default kernel prior to the final tactic-linter, Lake configuration, and docstring-comment cleanup; the resulting final sources subsequently passed the warning-free `--wfail` build and direct `lake env lean Audit.lean` interface audit. *(Palomar registry submission requires a public commit pin and runs a separate pinned `con-ron` revision; a fresh comparator run is required to re-certify the post-cleanup revision directly.)*
> **Author & Methodology Disclosure:** Authored by Paul Miller with AI assistance and mechanically verified in the Lean 4 kernel. Prior to external peer review, results are presented as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Abstract

This standalone, pure-Mathlib4 Lean 4 package proves unconditional lower bounds and explicit bilinear upper bounds on the **unrestricted non-bilinear Boolean multiplicative complexity** $\mathrm{MC}(F)$ (the minimum number of `AND` gates in an arbitrary-depth `AND`/`XOR`/`1` circuit `MCCircuit`, and identically the minimum number of nonlinear gates in a full-16-gate `B2Circuit`) for five small binary polynomial products over $\mathbb{F}_2$:

| Product | Inputs | Outputs | Unrestricted `MCCircuit` interval | Full-`B₂` nonlinear gates | Upper-bound witness |
|---|---:|---:|---:|---:|---|
| `Mul_{4,5}` | 9 | 8 | `11 ≤ MC ≤ 12` | `≥ 11` | Explicit 12-`AND` bilinear circuit |
| `Mul_5` | 10 | 9 | `12 ≤ MC ≤ 13` | `≥ 12` | Symmetric 13-`AND` Montgomery circuit |
| `Mul_{5,6}` | 11 | 10 | `13 ≤ MC ≤ 16` | `≥ 13` | Explicit 16-`AND` bilinear circuit |
| `Mul_6` | 12 | 11 | `14 ≤ MC ≤ 17` | `≥ 14` | Explicit 17-`AND` bilinear circuit |
| `Mul_7` | 14 | 13 | `16 ≤ MC ≤ 22` | `≥ 16` | Explicit 22-`AND` CRT bilinear circuit |

Each lower bound quantifies over **all** unrestricted arbitrary-depth circuits computing the map on every Boolean input, and each upper bound exhibits an explicit `MCCircuit` witness verified on every Boolean input. None of the five intervals closes to a single exact integer here; the exact values of $\mathrm{MC}$ inside each bracket remain open.

---

## Context & Prior Work

* **Gregory Morse (`arXiv:2608.30238`, 2026):** Established exact unrestricted $\mathrm{MC}(\mathrm{Mul}_4) = 9$ (and $\mathrm{MC}(\mathrm{Mul}_3) = 6$) over $\mathbb{F}_2$ in Lean 4. This package builds on the same unrestricted non-bilinear model for the next five small sizes (`Mul_{4,5}`, `Mul_5`, `Mul_{5,6}`, `Mul_6`, `Mul_7`).
* **Peter L. Montgomery (*IEEE Trans. Computers* 54(3), 2005, `doi:10.1109/TC.2005.49`):** Source of the symmetric 13-multiplication formula for `Mul_5`, formalized here as `mul_5_mc_le_13`.
* **Yuki Obuchi (`ObuchiYuki/math`, `research/poly8`, commit `effc4421`, Nov. 29, 2026):** Independently established bilinear-rank bounds for small binary polynomial multiplication (`17` for `Mul_6`, `21–22` for `Mul_7`, `23–26` for `Mul_8`). Bilinear rank is a distinct, more restricted model than our unrestricted non-bilinear `MCCircuit` lower bounds (matching our 17-`AND` bilinear upper-bound witness for `Mul_6`).
* **Relation to general-$n$ bounds:** In the companion all-$n$ package ([`mul-mc-all-n`](../mul-mc-all-n/README.md)), general arguments establish $2n + 1$ for equal-length $n \ge 4$ and $2n + \frac{2}{\sqrt{3}}\sqrt{n} - O(1)$ asymptotically. For equal-length $n = 5, 6, 7$, the concrete lower bounds here (`12` for `Mul_5`, `14` for `Mul_6`, `16` for `Mul_7`) strictly improve on $2n + 1$ (`11`, `13`, `15`), while for the rectangular sizes `Mul_{4,5}` (`11`) and `Mul_{5,6}` (`13`) they likewise exceed the output-dimension + 2 baseline ($a + b + 1$: `10` and `12`) via affine restriction and kernel-checked one-slack sealing certificates.

For the full mathematical proof exposition and theorem concordance, see [`PROOF.md`](./PROOF.md).

---

## Headline Theorems (in `Challenge.lean` and `Solution.lean`)

All 15 headline theorems are declared in [`Challenge.lean`](./Challenge.lean) and exported without `sorry` by [`Solution.lean`](./Solution.lean) inside `namespace MulMCFiniteLadder`:

```lean
-- Mul_{4,5}: 11 ≤ MC ≤ 12
theorem mul_4_5_mc_ge_11 (C : MCCircuit 9 8) (hC : ∀ x, C.eval x = polyMulF2Asym 4 5 x) : 11 ≤ C.mcSize
theorem mul_4_5_b2_nl_ge_11 (C : B2Circuit 9 8) (hC : ∀ x, C.eval x = polyMulF2Asym 4 5 x) : 11 ≤ C.nonlinearGateCount
theorem mul_4_5_mc_le_12 : ∃ C : MCCircuit 9 8, C.mcSize ≤ 12 ∧ ∀ x, C.eval x = polyMulF2Asym 4 5 x

-- Mul_5: 12 ≤ MC ≤ 13
theorem mul_5_mc_ge_12 (C : MCCircuit 10 9) (hC : ∀ x, C.eval x = polyMulF2Sym 5 x) : 12 ≤ C.mcSize
theorem mul_5_b2_nl_ge_12 (C : B2Circuit 10 9) (hC : ∀ x, C.eval x = polyMulF2Sym 5 x) : 12 ≤ C.nonlinearGateCount
theorem mul_5_mc_le_13 : ∃ C : MCCircuit 10 9, C.mcSize ≤ 13 ∧ ∀ x, C.eval x = polyMulF2Sym 5 x

-- Mul_{5,6}: 13 ≤ MC ≤ 16
theorem mul_5_6_mc_ge_13 (C : MCCircuit 11 10) (hC : ∀ x, C.eval x = polyMulF2Asym 5 6 x) : 13 ≤ C.mcSize
theorem mul_5_6_b2_nl_ge_13 (C : B2Circuit 11 10) (hC : ∀ x, C.eval x = polyMulF2Asym 5 6 x) : 13 ≤ C.nonlinearGateCount
theorem mul_5_6_mc_le_16 : ∃ C : MCCircuit 11 10, C.mcSize ≤ 16 ∧ ∀ x, C.eval x = polyMulF2Asym 5 6 x

-- Mul_6: 14 ≤ MC ≤ 17
theorem mul_6_mc_ge_14 (C : MCCircuit 12 11) (hC : ∀ x, C.eval x = polyMulF2Sym 6 x) : 14 ≤ C.mcSize
theorem mul_6_b2_nl_ge_14 (C : B2Circuit 12 11) (hC : ∀ x, C.eval x = polyMulF2Sym 6 x) : 14 ≤ C.nonlinearGateCount
theorem mul_6_mc_le_17 : ∃ C : MCCircuit 12 11, C.mcSize ≤ 17 ∧ ∀ x, C.eval x = polyMulF2Sym 6 x

-- Mul_7: 16 ≤ MC ≤ 22
theorem mul_7_mc_ge_16 (C : MCCircuit 14 13) (hC : ∀ x, C.eval x = polyMulF2Sym 7 x) : 16 ≤ C.mcSize
theorem mul_7_b2_nl_ge_16 (C : B2Circuit 14 13) (hC : ∀ x, C.eval x = polyMulF2Sym 7 x) : 16 ≤ C.nonlinearGateCount
theorem mul_7_mc_le_22 : ∃ C : MCCircuit 14 13, C.mcSize ≤ 22 ∧ ∀ x, C.eval x = polyMulF2Sym 7 x
```

---

## Package Layout

| File / Directory | Size | Role |
|---|---:|---|
| [`Challenge.lean`](./Challenge.lean) | 239 lines | Pure-Mathlib4 statement interface (imports only `Mathlib.Data.ZMod.Basic`; 30 shared definitions and 15 `sorry`-stubbed headline theorems) |
| [`Solution.lean`](./Solution.lean) | 97 lines | Comparator solution root exporting all 15 headline theorems |
| [`Audit.lean`](./Audit.lean) | 138 lines | `#print axioms` audit and programmatic `Challenge` vs. `Solution` interface, inductive-constructor, and foundation check |
| [`MulMCFiniteLadder.lean`](./MulMCFiniteLadder.lean) | 60 lines | Library root bundling all 15 theorems in `mul_mc_finite_ladder_master` |
| [`MulMCFiniteLadder/Spec.lean`](./MulMCFiniteLadder/Spec.lean) | 173 lines | Core circuit and polynomial-multiplication definitions matching `Challenge.lean` |
| `MulMCFiniteLadder/Foundation/` | 4 files | `B2Circuit`-to-`MCCircuit` bridge, quadratic-product rigidity, and rank-two closure engine |
| `MulMCFiniteLadder/Mul45/` | 25 files | `Mul_{4,5}` hyperplane and cross-mixed Lagrangian restriction certificates and 12-`AND` witness |
| `MulMCFiniteLadder/Mul5/` | 26 files | `Mul_5` orbit sealing engines, shards, and 13-`AND` symmetric Montgomery witness |
| `MulMCFiniteLadder/Mul56/` | 11 files | `Mul_{5,6}` sealing shards, mask `0x4` profile certificate, and 16-`AND` witness |
| `MulMCFiniteLadder/Mul6/` | 20 files | `Mul_6` generic restriction engine, sealing shards, and 17-`AND` witness |
| `MulMCFiniteLadder/Mul7/` | 50 files | `Mul_7` sealing shards and 22-`AND` CRT bilinear witness |
| [`comparator.json`](./comparator.json) | — | `lake comparator` specification (`enable_nanoda: true`) |
| [`formalization.yaml`](./formalization.yaml) | — | `formalization.yaml` v0.4 metadata manifest |
| [`PROOF.md`](./PROOF.md) | — | Mathematical proof exposition and theorem concordance |
| [`LICENSE`](./LICENSE) | — | Apache License, Version 2.0 |

---

## Building and Verifying

Requirements: Lean 4 `v4.36.0` ([`lean-toolchain`](./lean-toolchain)) and Mathlib4 `v4.36.0` ([`lake-manifest.json`](./lake-manifest.json)).

```bash
# 1. Fetch Mathlib4 cache (optional)
lake exe cache get

# 2. Build Challenge, library/Solution/Audit with --wfail, and run direct fresh Audit evaluation
lake build Challenge && lake build --wfail MulMCFiniteLadder Solution Audit && lake env lean Audit.lean

# 3. Run Lean 4's Comparator (with Nanoda independent kernel check)
export PATH="$(dirname "$(elan which lean)"):$PATH"
lake comparator
# On hosts without bubblewrap (`bwrap`):
lake comparator --inadvisably-no-sandbox
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
