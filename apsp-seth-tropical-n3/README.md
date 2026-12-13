# `apsp-seth-tropical-n3`: Exact Cubic Tropical & Monotone Matrix-Multiplication Lower Bounds, Strassen Separation, and Fine-Grained APSP / SETH / Diameter Reductions

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained Lean 4 (`module`) package prepared for Palomar submission pending a public commit pin (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`). Zero `sorry` outside `Challenge.lean`, zero custom `axiom`, zero `native_decide`; all 12 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]` and pass both `Audit.lean` and `lake comparator` (`nanoda_bin` + Lean default kernel).
> **Author & Methodology Disclosure:** Authored by Paul Miller with AI assistance and mechanically verified in the Lean 4 kernel. Prior to external peer review, results are presented as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Abstract

This standalone, pure-Mathlib4 Lean 4 formalization unifies **exact unconditional cubic lower bounds** for tropical and monotone arithmetic matrix multiplication, the **strict Strassen non-monotone separation**, and the foundational **fine-grained complexity reductions** connecting All-Pairs Shortest Paths (APSP), Min-Plus Matrix Multiplication, Negative Triangle detection, $k$-SAT (SETH), Orthogonal Vectors (OV), and Graph Diameter $2$ vs. $3$.

In plain mathematical terms, the package proves three interconnected groups of results:
1. **Exact Cubic Tropical & Monotone Matrix-Multiplication Floors and Strassen Separation:**
   - Every unrestricted arbitrary-depth, arbitrary-fan-out tropical $(\min, +)$ circuit (`TropicalCircuit n`, with free integer constants and unary shifts) computing $n \times n$ min-plus matrix multiplication requires at least $n^3$ addition gates (`minPlusMM_tropical_add_ge_cube`) and at least $2n^3 - n^2$ total addition and minimum gates (`minPlusMM_tropical_total_ge`), matching the schoolbook algorithm identically.
   - Every monotone arithmetic circuit over $\mathbb{N}$ (`MonoArithCircuit n`, with free constants and scalar multiplications) computing $n \times n$ matrix multiplication requires at least $n^3$ multiplication gates (`mm_monotone_arith_mul_ge_cube`).
   - For monotone Boolean circuits (`MonoBoolCircuit`) computing Boolean matrix multiplication, arbitrary circuits require at least $n^2$ `AND` gates (`bmm_monotone_and_ge_sq`), while circuits whose arithmetic lift (`toMonoArith`) faithfully computes the $\mathbb{N}$ matrix product require at least $n^3$ `AND` gates (`bmm_formal_monomial_and_ge_cube`).
   - Strassen's recursive multiplication count $7^k$ (`strassenRecMulCount k`, defined by the $7^k$ recurrence) strictly beats both $8^k = (2^k)^3$ monotone floors for every $k \ge 1$ (`strassen_recursive_beats_monotone_cube`); separately, `ApspSethTropical/CircuitBounds.lean` implements the 7-call recursive Strassen block algorithm and proves its algebraic correctness over arbitrary commutative rings.
2. **Exact Subcubic Reduction Web among APSP, Min-Plus Matrix Multiplication, and Negative Triangle:**
   - Bundles three exact identities over `WithTop ℤ` and two exact equivalences over `ℤ` (`apsp_minPlusMM_negTriangle_subcubic_web`): (i) tripartite graph reduction from Min-Plus MM to APSP (automatically free of negative cycles), (ii) repeated tropical squaring with zero self-loops computing APSP under `NoNegCycle`, (iii) recursive 2-by-2 block Schur-complement APSP using 6 Min-Plus MM calls under `NoNegCycle`, (iv) exact equivalence between Negative Triangle and Min-Plus MM, and (v) Vassilevska Williams–Williams block threshold equivalence reducing block Min-Plus MM comparison to Negative Triangle.
3. **Exact SAT $\leftrightarrow$ Orthogonal Vectors $\leftrightarrow$ Diameter $2$-vs.-$3$ Equivalence and Conditional SETH Cost Transfer:**
   - Split-and-list reduction proves `IsSatisfiable Φ ↔ HasOrthogonalPair (leftOVVec Φ) (rightOVVec Φ)` (`seth_to_ov_exact_equivalence`).
   - The explicit $(2N + m + 2)$-vertex bipartite-plus-hubs graph `ovGraph U V` has diameter $3$ iff `HasOrthogonalPair U V` (`ov_iff_diameter_eq_three`), and (for $N > 0$) diameter $2$ iff `¬HasOrthogonalPair U V` (`not_ov_iff_diameter_eq_two`), yielding end-to-end equivalence between CNF satisfiability and diameter $3$ vs. $2$ (`sat_iff_ovGraph_diameter_eq_three`).
   - Under explicit cost assumptions `hC` ($0 \le C$), `hDiam` (`T_Diam M M ≤ C * M^(2 - ε)`, $0 < \varepsilon \le 1$), and `hRed` (assuming both the balanced split-and-list graph-size bound `M ≤ 2 · 2^{⌈n/2⌉} · m + ...` **and** the runtime inequality `T_SAT n m ≤ T_Diam M M`), `diameter_2_vs_3_subquadratic_refutes_seth` proves the constant $98\,C$ and exponent transfer `T_SAT n m ≤ (98 * C) * 2^((1 - ε/2) * n) * m^2`.

---

## Challenge Provenance & Prior Literature Attribution

| Paper | Contribution Credited | Role in `apsp-seth-tropical-n3` |
|---|---|---|
| Mark Jerrum & Marc Snir (*JACM* 29(3), 1982, §4.1) | Exact $n^3$ lower bound for straight-line tropical addition / monotone semiring matrix multiplication | Adapted to arbitrary-depth DAG circuits (`minPlusMM_tropical_add_ge_cube`, `mm_monotone_arith_mul_ge_cube`), paired here with the combined $2n^3 - n^2$ total gate bound (`minPlusMM_tropical_total_ge`) via slope connectivity |
| Volker Strassen (*Numerische Mathematik* 13, 1969) | $O(n^{\log_2 7})$ recursive non-monotone matrix multiplication | Formalized 7-call block identities (`CircuitBounds.lean`) and strict $7^k < (2^k)^3$ separation via the separate `strassenRecMulCount` recurrence (`strassen_recursive_beats_monotone_cube`) |
| Virginia Vassilevska Williams & Ryan Williams (*FOCS* 2010 / *JACM* 2018) | Subcubic equivalences between APSP, Min-Plus Matrix Multiplication, and Negative Triangle | Adapted into exact algebraic/graph identities (`apsp_minPlusMM_negTriangle_subcubic_web`) and companion recurrence lemmas |
| Ryan Williams (*TCS* 348, 2005) | Split-and-list reduction from CNF-SAT to Orthogonal Vectors | Formalized directly as `seth_to_ov_exact_equivalence` |
| Liam Roditty & Virginia Vassilevska Williams (*STOC* 2013, Theorem 9) | Reduction from Orthogonal Vectors to distinguishing Graph Diameter $2$ vs. $3$ under SETH | Adapted as `ovGraph` (omitting edges between distinct coordinate vertices rather than making coordinates and hubs a clique), `ov_iff_diameter_eq_three`, `not_ov_iff_diameter_eq_two`, `sat_iff_ovGraph_diameter_eq_three`, and `diameter_2_vs_3_subquadratic_refutes_seth` |

### Scope Disclosure (Page 1)

* **Monotone Boolean $n^2$ vs. $n^3$ Bounds:** `bmm_monotone_and_ge_sq` holds for *arbitrary* monotone Boolean circuits (`n^2 ≤ C.andCount`). The cubic Boolean theorem `bmm_formal_monomial_and_ge_cube` (`n^3 ≤ C.andCount`) explicitly assumes faithfulness of the arithmetic lift (`C.toMonoArith.ComputesMM`, i.e., replacing `OR`/`AND` by `+`/`*` computes exact `matMulNat` over $\mathbb{N}$); it does **not** claim an $n^3$ bound for unrestricted monotone Boolean circuits with absorption/redundancy (where the classical Paterson–Mehlhorn–Galil $n^3$ Boolean proof uses replacement rules not formalized here).
* **Exact Algebraic Identities vs. Turing-Machine Runtime Accounting:** `apsp_minPlusMM_negTriangle_subcubic_web` states three exact `WithTop ℤ` graph/matrix identities and two exact `ℤ` negative-triangle / block-threshold equivalences (companion recurrence, witness-masking, and `val`-supplied binary-search lemmas appear separately in `ApspSethTropical/ApspReductions.lean`). Likewise, `diameter_2_vs_3_subquadratic_refutes_seth` is a formal implication between real-valued cost functions `T_Diam` and `T_SAT` under explicit assumptions `hDiam` (`T_Diam M M ≤ C * M^(2 - ε)`) and `hRed` (which assumes both the balanced graph-size bound on `M` and the cost transfer `T_SAT n m ≤ T_Diam M M`), rather than a formalized RAM/Turing-machine cost model.
* **Noncomputable Index Padding:** `sethToOV_U` and `sethToOV_V` use Mathlib's `Fintype.equivFin` to enumerate assignments `(Fin k → Bool) ≃ Fin (2 ^ k)` and are therefore marked `noncomputable` in `Challenge.lean`.

For the full mathematical exposition and theorem index, see [`PROOF.md`](./PROOF.md).

---

## Headline Theorems (in `Challenge.lean` and `Solution.lean`)

All 12 headline theorems are declared in [`Challenge.lean`](./Challenge.lean) and proved without `sorry` in [`Solution.lean`](./Solution.lean) inside `namespace ApspSethTropical`:

```lean
-- 1–6. Tropical, Monotone Arithmetic, Monotone Boolean Matrix Multiplication & Strassen Separation
theorem minPlusMM_tropical_add_ge_cube {n : ℕ} (hn : 0 < n) (C : TropicalCircuit n)
    (hC : C.ComputesMinPlusMM hn) : n ^ 3 ≤ C.addCount

theorem minPlusMM_tropical_total_ge {n : ℕ} (hn : 0 < n) (C : TropicalCircuit n)
    (hC : C.ComputesMinPlusMM hn) : 2 * n ^ 3 - n ^ 2 ≤ C.addCount + C.minCount

theorem mm_monotone_arith_mul_ge_cube {n : ℕ} (C : MonoArithCircuit n)
    (hC : C.ComputesMM) : n ^ 3 ≤ C.mulCount

theorem bmm_monotone_and_ge_sq {n : ℕ} (hn : 0 < n)
    (C : MonoBoolCircuit (MatVar n) (Fin n × Fin n))
    (hC : ∀ (A B : Fin n → Fin n → Bool) (i k : Fin n),
      C.eval (Sum.elim (fun p => A p.1 p.2) (fun p => B p.1 p.2)) (C.out (i, k)) = bmm A B i k) :
    n ^ 2 ≤ C.andCount

theorem bmm_formal_monomial_and_ge_cube {n : ℕ}
    (C : MonoBoolCircuit (MatVar n) (Fin n × Fin n))
    (hFaithful : C.toMonoArith.ComputesMM) : n ^ 3 ≤ C.andCount

theorem strassen_recursive_beats_monotone_cube {k : ℕ} (hk : 1 ≤ k)
    (Ct : TropicalCircuit (2 ^ k)) (hCt : Ct.ComputesMinPlusMM (Nat.two_pow_pos k))
    (Cm : MonoArithCircuit (2 ^ k)) (hCm : Cm.ComputesMM) :
    strassenRecMulCount k < Ct.addCount ∧ strassenRecMulCount k < Cm.mulCount

-- 7. APSP / Min-Plus Matrix Multiplication / Negative Triangle Subcubic Reduction Web
theorem apsp_minPlusMM_negTriangle_subcubic_web :
    (∀ (n : ℕ) (A B : TropMat (Fin n) (Fin n)) (i k : Fin n),
      NoNegCycle (tripartiteWeight A B) ∧
      apspDist (tripartiteWeight A B) (0, i) (2, k) = minPlusMul A B i k) ∧
    (∀ (n r : ℕ) (W : TropMat (Fin n) (Fin n)),
      NoNegCycle W → n - 1 ≤ 2 ^ r → tropicalSqPow (tropLoop W) r = apspDist W) ∧
    (∀ (m k : ℕ) (W : TropMat (Fin m ⊕ Fin k) (Fin m ⊕ Fin k)),
      NoNegCycle W → blockAPSP W = apspDist W) ∧
    (∀ (n : ℕ) (hn : 0 < n) (A B C : Fin n → Fin n → ℤ),
      HasNegTriangle A B C ↔ ∃ i k : Fin n, minPlusMulInt hn A B i k + C k i < 0) ∧
    (∀ (b s : ℕ) (A B T : (Fin b × Fin s) → (Fin b × Fin s) → ℤ) (p ℓ q : Fin b),
      HasNegTriangle (vwwBlockA A p ℓ) (vwwBlockB B ℓ q) (vwwBlockNegT T p q) ↔
        ∃ u v w : Fin s, A (p, u) (ℓ, v) + B (ℓ, v) (q, w) < T (p, u) (q, w))

-- 8–12. SAT ↔ Orthogonal Vectors ↔ Graph Diameter 2-vs-3 & Conditional SETH Transfer
theorem seth_to_ov_exact_equivalence {n₁ n₂ m : ℕ} (Φ : CNF (n₁ + n₂) m) :
    IsSatisfiable Φ ↔ HasOrthogonalPair (leftOVVec Φ) (rightOVVec Φ)

theorem ov_iff_diameter_eq_three {N m : ℕ} (U V : Fin N → Fin m → Bool) :
    HasOrthogonalPair U V ↔ (ovGraph U V).diam = 3

theorem not_ov_iff_diameter_eq_two {N m : ℕ} (hN : 0 < N) (U V : Fin N → Fin m → Bool) :
    ¬HasOrthogonalPair U V ↔ (ovGraph U V).diam = 2

theorem sat_iff_ovGraph_diameter_eq_three {n₁ n₂ m : ℕ} (h : n₁ ≤ n₂) (Φ : CNF (n₁ + n₂) m) :
    (IsSatisfiable Φ ↔ (ovGraph (sethToOV_U h Φ) (sethToOV_V Φ)).diam = 3) ∧
    (¬IsSatisfiable Φ ↔ (ovGraph (sethToOV_U h Φ) (sethToOV_V Φ)).diam = 2)

theorem diameter_2_vs_3_subquadratic_refutes_seth
    {T_Diam T_SAT : ℕ → ℕ → ℝ} {C ε : ℝ}
    (hC : 0 ≤ C) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hDiam : ∀ (M : ℕ), 1 ≤ M → T_Diam M M ≤ C * (M : ℝ) ^ (2 - ε))
    (hRed : ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m →
      ∃ M : ℕ, 1 ≤ M ∧ M ≤ 2 * (2 ^ (n - n / 2)) * m + 2 * (2 ^ (n - n / 2)) + 2 * m + 1 ∧
        T_SAT n m ≤ T_Diam M M) :
    ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m →
      T_SAT n m ≤ (98 * C) * (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) * (m : ℝ) ^ (2 : ℝ)
```

---

## Package Layout

| File | Lines | Role |
|---|---:|---|
| [`Challenge.lean`](./Challenge.lean) | 298 | Pure-Mathlib4 statement interface (65 shared declarations and 12 `sorry`-stubbed headline theorems) |
| [`Solution.lean`](./Solution.lean) | 3 | Comparator solution root re-exporting `ApspSethTropical` |
| [`Audit.lean`](./Audit.lean) | 146 | `#print axioms` audit and programmatic `Challenge` vs. `Solution` declaration and foundation check |
| [`ApspSethTropical.lean`](./ApspSethTropical.lean) | 3 | Library root |
| [`ApspSethTropical/CircuitBounds.lean`](./ApspSethTropical/CircuitBounds.lean) | 4,195 | Tropical, monotone arithmetic, monotone Boolean matrix multiplication lower bounds and Strassen block identities |
| [`ApspSethTropical/ApspReductions.lean`](./ApspSethTropical/ApspReductions.lean) | 1,179 | Bellman–Ford stabilization, repeated squaring, tripartite reduction, 6-call block Schur APSP, and Negative Triangle equivalence |
| [`ApspSethTropical/SethDiameter.lean`](./ApspSethTropical/SethDiameter.lean) | 700 | SAT $\leftrightarrow$ OV split-and-list reduction, `ovGraph` diameter $2$-vs.-$3$ characterization, and conditional SETH transfer |
| [`ApspSethTropical/Capstone.lean`](./ApspSethTropical/Capstone.lean) | 82 | Re-export module for all 12 headline theorems |
| [`comparator.json`](./comparator.json) | — | `lake comparator` specification (`enable_nanoda: true`) |
| [`formalization.yaml`](./formalization.yaml) | — | `formalization.yaml` v0.4 metadata manifest |
| [`PROOF.md`](./PROOF.md) | — | Mathematical proof guide and theorem index |
| [`LICENSE`](./LICENSE) | — | Apache License, Version 2.0 |

---

## Building and Verifying

Requirements: Lean 4 `v4.36.0` ([`lean-toolchain`](./lean-toolchain)) and Mathlib4 `v4.36.0` ([`lake-manifest.json`](./lake-manifest.json)).

```bash
# 1. Fetch Mathlib4 cache (optional)
lake exe cache get

# 2. Build Challenge, library/Solution with --wfail, and Audit
lake build Challenge && lake build --wfail ApspSethTropical Solution Audit

# 3. Run Lean 4's Comparator (with Nanoda independent kernel check)
export PATH="$(dirname "$(elan which lean)"):$PATH"
lake comparator
# On hosts without bubblewrap (`bwrap`):
lake comparator --inadvisably-no-sandbox
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
