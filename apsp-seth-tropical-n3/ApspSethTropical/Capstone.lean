module

public import ApspSethTropical.SethDiameter

@[expose] public section

namespace ApspSethTropical

open scoped BigOperators Classical

/-! ## Section 4 — Unified Wave 43C Master Capstone -/

section Section4Wave43CMasterCapstone

/-- **Master Capstone Theorem (`wave43c_fine_grained_apsp_seth_and_tropical_master`):**
unifies three verified pillars in a single Lean 4 conjunction:
1. **Exact `n³` Tropical `(min, +)` & Monotone Arithmetic `(+, ×)` Circuit Lower Bounds** (`n^3`
   `+`/`×` gates and `n^2(n - 1)` `min`/`+` gates, with the tropical lower bounds achieved sharply by
   `schoolbookTropicalCircuit`), strictly separated from Strassen's `7^k < 8^k` block-matrix algorithm
   (instantiated over `ZMod 2` in this conjunction; the arbitrary-`CommRing R` correctness theorem
   `strassenRec_correct` is proved separately in `CircuitBounds.lean`, as are the monotone Boolean
   bounds `bmm_monotone_and_ge_sq` and `bmm_formal_monomial_and_ge_cube`).
2. **Exact `APSP ↔ MinPlusMM ↔ NegativeTriangle` Reduction Web** (`apsp_minPlusMM_negTriangle_subcubic_web`:
   tripartite `MinPlusMM → APSP`, repeated-squaring and `2×2` block-Schur `APSP → MinPlusMM`,
   and the `HasNegTriangle` / block-threshold equivalences).
3. **SAT ↔ OV ↔ Diameter(`2` vs `3`) Exact Reduction** (`sat_iff_ovGraph_diameter_eq_three`) on
   `2N + m + 2` vertices and `≤ 2Nm + 2N + 2m + 1` edges. -/
theorem wave43c_fine_grained_apsp_seth_and_tropical_master :
    -- Pillar 1A: Exact n³ tropical & monotone arithmetic floors + sharpness
    (∀ (n : ℕ) (hn : 0 < n) (Ct : TropicalCircuit n),
      Ct.ComputesMinPlusMM hn → n ^ 3 ≤ Ct.addCount ∧ n ^ 2 * (n - 1) ≤ Ct.minCount) ∧
    (∀ (n : ℕ) (hn : 0 < n),
      (schoolbookTropicalCircuit n hn).ComputesMinPlusMM hn ∧
      (schoolbookTropicalCircuit n hn).addCount = n ^ 3 ∧
      (schoolbookTropicalCircuit n hn).minCount = n ^ 2 * (n - 1)) ∧
    (∀ (n : ℕ) (hn : 0 < n) (Cm : MonoArithCircuit n),
      Cm.ComputesMM → n ^ 3 ≤ Cm.mulCount ∧ n ^ 2 * (n - 1) ≤ Cm.addCount) ∧
    -- Pillar 1B: Ring-negation separation (Strassen 7^k < 8^k, correctness over ZMod 2 here)
    (∀ (k : ℕ), 1 ≤ k →
      (∀ (A B : Mat2Pow (ZMod 2) k), strassenRec A B = mat2PowMul A B) ∧
      (∀ (Ct : TropicalCircuit (2 ^ k)) (_ : Ct.ComputesMinPlusMM (by positivity))
         (Cm : MonoArithCircuit (2 ^ k)) (_ : Cm.ComputesMM),
        strassenRecMulCount k < Ct.addCount ∧ strassenRecMulCount k < Cm.mulCount)) ∧
    -- Pillar 2: VWW10 APSP ↔ MinPlusMM ↔ NegativeTriangle exact combinatorial web
    ((∀ (n : ℕ) (A B : TropMat (Fin n) (Fin n)) (i k : Fin n),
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
          ∃ u v w : Fin s, A (p, u) (ℓ, v) + B (ℓ, v) (q, w) < T (p, u) (q, w))) ∧
    -- Pillar 3: SETH → OV → Unweighted Graph Diameter (2 vs 3) exact equivalence & size bounds
    (∀ (n₁ n₂ m : ℕ) (h : n₁ ≤ n₂) (Φ : CNF (n₁ + n₂) m),
      (IsSatisfiable Φ ↔ (ovGraph (sethToOV_U h Φ) (sethToOV_V Φ)).diam = 3) ∧
      (¬IsSatisfiable Φ ↔ (ovGraph (sethToOV_U h Φ) (sethToOV_V Φ)).diam = 2) ∧
      Fintype.card (OVVert (2 ^ n₂) m) = 2 * 2 ^ n₂ + m + 2 ∧
      (ovGraph (sethToOV_U h Φ) (sethToOV_V Φ)).edgeFinset.card ≤
        2 * 2 ^ n₂ * m + 2 * 2 ^ n₂ + 2 * m + 1) := by
  refine ⟨?_, ?_, ?_, ?_, apsp_minPlusMM_negTriangle_subcubic_web, ?_⟩
  · intro n hn Ct hCt
    exact ⟨minPlusMM_tropical_add_ge_cube hn Ct hCt, minPlusMM_tropical_min_ge hn Ct hCt⟩
  · intro n hn
    exact ⟨schoolbookTropicalCircuit_computes n hn,
           schoolbookTropicalCircuit_addCount n hn,
           schoolbookTropicalCircuit_minCount n hn⟩
  · intro n hn Cm hCm
    exact ⟨mm_monotone_arith_mul_ge_cube Cm hCm, mm_monotone_arith_add_ge hn Cm hCm⟩
  · intro k hk
    exact ⟨fun A B => strassenRec_correct k A B,
           fun Ct hCt Cm hCm => strassen_recursive_beats_monotone_cube hk Ct hCt Cm hCm⟩
  · intro n₁ n₂ m h Φ
    rcases sat_iff_ovGraph_diameter_eq_three h Φ with ⟨h3, h2⟩
    exact ⟨h3, h2, ovVert_card (2 ^ n₂) m, ovGraph_edgeFinset_card_le (sethToOV_U h Φ) (sethToOV_V Φ)⟩

end Section4Wave43CMasterCapstone

end ApspSethTropical
