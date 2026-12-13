module

public import MulMCFiniteLadder.Mul5.Core

/-!
# Wave 36D — Zero-SAT Algebraic Base Engine (`QuadSpace`, Pfaffians, Case 1, Dual-Comb, Dual-`T`, Type F)

Self-contained kernel-sound foundation for certifying `IsOneSlackSealed (ambientSubspace F)` on
arbitrary pure-quadratic maps `F : 𝔽₂^d → 𝔽₂^{r₁}` (`quadMapOfMasks qms`) and hyperplane
restrictions of `polyMulF2Asym na nb`:

1. **General Pure-Quadratic ANF Algebra (`quadFunOfMask`, `quadMapOfMasks`):**
   Exact closed-form formulas for `altMat`, degree-4, degree-3, and degree-2 ANF coefficients of
   products `Q(q₁) * Q(q₂)`, `Q(q) * linForm w`, and `linForm u * linForm v`, plus the
   hyperplane restriction bridge `ambientSubspace_hyperplane_eq_quadMapOfMasks`.
2. **4×4 and 6×6 Alternating-Matrix Pfaffian Soundness (`pf4_ne_zero_implies_not_hasAltRankLe2`,
   `pf6_ne_zero_implies_not_hasAltRankLe4`)** via the explicit Pfaffian adjugate identity
   `(adjPf6 M) * M = pf6 M • 1` over `ZMod 2`.
3. **0-Slack `Q*` & Universal Case-1 Engine (`Case1Cert`):**
   Certifies `rk2Closure A = V*` via `m4` + rank-2 factorizations, and certifies Case 1
   (`deg(u * v) ≤ 2`) in BOTH modes:
   * `universal_lambda` (`m6` + single nonzero `Λ ∈ (R_{≤4})^⊥`), and
   * `ch1_lambdas` (`m6` + `rk4_out` column-space bases + single-pivot Pfaffian check + `candLams`).
4. **Dual-Combination Linear Algebra & 10-Line Dual `T`-Matrix Soundness:**
   Proves `pairDot T (wedge u v) = 0` whenever `T *ᵥ u = 0`, enabling 0-search certification of
   residue containment `Q(mf) + r₀ = l_a ∧ x_a + l_b ∧ x_b ⇒ mf ∈ Q_trap`.
5. **Universal Type-F Soundness (Tiers 1, 2, 3):**
   Pure `deg4` dual-combination check + `typeF_rank2_hyperplane_deg2` hyperplane deg-3 filter for
   cubic and fixed-`l₁` profiles.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace MulMCFiniteLadder.Mul5.ZeroSATBase

open scoped BigOperators Matrix
open MulMCFiniteLadder.Mul5.Core

/-! ## Section 1: Pair Indexing & General Pure-Quadratic ANF Algebra -/

/-- Canonical lexicographic index of ordered pair `(i, j)` (`0 ≤ i < j < d`) matching
`ANFContext.pairs2` in `zerosat_engine.py`. -/
def pairIdx (d i j : ℕ) : ℕ :=
  i * (2 * d - i - 1) / 2 + (j - i - 1)

theorem pairIdx_row_start_even (d i : ℕ) (hi : i ≤ d) :
    2 ∣ i * (2 * d - i - 1) := by
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * d - (k + k) - 1), by ring⟩
  · have h2 : 2 * d - (2 * k + 1) - 1 = 2 * (d - k - 1) := by omega
    rw [h2]; exact ⟨(2 * k + 1) * (d - k - 1), by ring⟩

theorem pairIdx_lt {d i j : ℕ} (hij : i < j) (hjd : j < d) :
    pairIdx d i j < d * (d - 1) / 2 := by
  unfold pairIdx
  have hev1 : 2 * (i * (2 * d - i - 1) / 2) = i * (2 * d - i - 1) :=
    Nat.mul_div_cancel' (pairIdx_row_start_even d i (by omega))
  have hev2 : 2 * (d * (d - 1) / 2) = d * (d - 1) := by
    apply Nat.mul_div_cancel'
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · have h1 : 2 * k + 1 - 1 = 2 * k := by omega
      rw [h1]; exact ⟨(2 * k + 1) * k, by ring⟩
  have h1 : i * (2 * d - i - 1) + 2 * (j - i - 1) < d * (d - 1) := by
    have hs1 : i ≤ 2 * d := by omega
    have hs2 : 1 ≤ 2 * d - i := by omega
    have hs3 : i ≤ j := by omega
    have hs4 : 1 ≤ j - i := by omega
    have hs5 : 1 ≤ d := by omega
    have hj1 : j + 1 ≤ d := by omega
    zify [hs1, hs2, hs3, hs4, hs5]
    nlinarith
  omega

theorem pairIdx_inj {d i₁ j₁ i₂ j₂ : ℕ}
    (h1 : i₁ < j₁) (h1d : j₁ < d) (h2 : i₂ < j₂) (h2d : j₂ < d)
    (heq : pairIdx d i₁ j₁ = pairIdx d i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hmono : ∀ a b c e : ℕ, a < b → b < d → c < e → e < d → a < c →
      pairIdx d a b < pairIdx d c e := by
    intro a b c e hab hbd hce hed hac
    unfold pairIdx
    have heva := Nat.mul_div_cancel' (pairIdx_row_start_even d a (by omega))
    have hevc := Nat.mul_div_cancel' (pairIdx_row_start_even d c (by omega))
    have hlt : a * (2 * d - a - 1) + 2 * (b - a - 1) < c * (2 * d - c - 1) := by
      have hs1 : a ≤ 2 * d := by omega
      have hs2 : 1 ≤ 2 * d - a := by omega
      have hs3 : c ≤ 2 * d := by omega
      have hs4 : 1 ≤ 2 * d - c := by omega
      have hs5 : a ≤ b := by omega
      have hs6 : 1 ≤ b - a := by omega
      have hbc1 : a + 1 ≤ c := by omega
      have hbd1 : b + 1 ≤ d := by omega
      zify [hs1, hs2, hs3, hs4, hs5, hs6]
      nlinarith
    omega
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact absurd heq (Nat.ne_of_lt (hmono i₁ j₁ i₂ j₂ h1 h1d h2 h2d hlt))
  · refine ⟨rfl, ?_⟩
    unfold pairIdx at heq; omega
  · exact absurd heq.symm (Nat.ne_of_lt (hmono i₂ j₂ i₁ j₁ h2 h2d h1 h1d hgt))

theorem exists_pairIdx_eq {d k : ℕ} (hk : k < d * (d - 1) / 2) :
    ∃ i j : Fin d, i.val < j.val ∧ pairIdx d i.val j.val = k := by
  have hfind : ∀ m : ℕ, m ≤ d →
      ∀ s : ℕ, s < m * (2 * d - m - 1) / 2 →
      ∃ i j : Fin d, i.val < j.val ∧ pairIdx d i.val j.val = s := by
    intro m; induction m with
    | zero => intro _ s hs; simp at hs
    | succ r ih =>
        intro hle s hs
        by_cases hltr : s < r * (2 * d - r - 1) / 2
        · exact ih (by omega) s hltr
        · have hev1 := Nat.mul_div_cancel' (pairIdx_row_start_even d r (by omega))
          have hev2 := Nat.mul_div_cancel' (pairIdx_row_start_even d (r + 1) hle)
          have hstep : (r + 1) * (2 * d - (r + 1) - 1) =
              r * (2 * d - r - 1) + 2 * (d - r - 1) := by
            have hd : d = r + 1 + (d - r - 1) := by omega
            generalize d - r - 1 = t at hd ⊢
            subst hd
            have h1 : 2 * (r + 1 + t) - (r + 1) - 1 = r + 2 * t := by omega
            have h2 : 2 * (r + 1 + t) - r - 1 = r + 1 + 2 * t := by omega
            rw [h1, h2]; ring
          refine ⟨⟨r, by omega⟩, ⟨r + 1 + (s - r * (2 * d - r - 1) / 2), by omega⟩,
            by dsimp only; omega, ?_⟩
          unfold pairIdx; dsimp only; omega
  have hdd : d * (2 * d - d - 1) / 2 = d * (d - 1) / 2 := by
    congr 1; congr 1; omega
  exact hfind d le_rfl k (by rw [hdd]; exact hk)

private theorem mem_of_mem_zipIdx {α : Type*} :
    ∀ (l : List α) (k : ℕ) (p : α × ℕ), p ∈ l.zipIdx k → p.1 ∈ l := by
  intro l; induction l with
  | nil => intro k p hp; simp at hp
  | cons a tl ih =>
      intro k p hp
      simp only [List.zipIdx_cons, List.mem_cons] at hp
      rcases hp with rfl | htail
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih (k + 1) p htail)

/-- Symmetric zero-diagonal entry `(i, j)` of the pure-quadratic bitmask `qm` on `d` variables. -/
def quadBit (d qm : ℕ) (i j : Fin d) : Bool :=
  if i.val < j.val then qm.testBit (pairIdx d i.val j.val)
  else if j.val < i.val then qm.testBit (pairIdx d j.val i.val)
  else false

theorem quadBit_symm (d qm : ℕ) (i j : Fin d) :
    quadBit d qm i j = quadBit d qm j i := by
  unfold quadBit
  rcases lt_trichotomy i.val j.val with h | h | h
  · have h2 : ¬ j.val < i.val := by omega
    simp [h, h2]
  · have h1 : ¬ i.val < j.val := by omega
    have h2 : ¬ j.val < i.val := by omega
    simp [h1, h2]
  · have h1 : ¬ i.val < j.val := by omega
    simp [h, h1]

theorem quadBit_diag (d qm : ℕ) (i : Fin d) :
    quadBit d qm i i = false := by
  simp [quadBit]

theorem quadBit_zero (d : ℕ) (i j : Fin d) :
    quadBit d 0 i j = false := by
  simp [quadBit]

theorem quadBit_xor (d q₁ q₂ : ℕ) (i j : Fin d) :
    quadBit d (q₁ ^^^ q₂) i j = xor (quadBit d q₁ i j) (quadBit d q₂ i j) := by
  unfold quadBit
  split_ifs <;> simp [Nat.testBit_xor]

/-- Pure-quadratic Boolean function in `F2Fun d` encoded by bitmask `qm`. -/
def quadFunOfMask (d qm : ℕ) : F2Fun d :=
  ∑ i : Fin d, ∑ j : Fin d,
    if i.val < j.val ∧ qm.testBit (pairIdx d i.val j.val) then
      monomialEvalZ2 ({i, j} : Finset (Fin d))
    else 0

theorem quadFunOfMask_mem_polySubspace (d qm : ℕ) :
    quadFunOfMask d qm ∈ polySubspace d 2 := by
  unfold quadFunOfMask
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  split_ifs
  · exact monomialEvalZ2_mem_polySubspace (Finset.card_le_two)
  · exact Submodule.zero_mem _

theorem quadFunOfMask_zero (d : ℕ) : quadFunOfMask d 0 = 0 := by
  unfold quadFunOfMask; simp

theorem quadFunOfMask_xor (d q₁ q₂ : ℕ) :
    quadFunOfMask d (q₁ ^^^ q₂) = quadFunOfMask d q₁ + quadFunOfMask d q₂ := by
  unfold quadFunOfMask
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : i.val < j.val
  · simp only [hlt, true_and, Nat.testBit_xor]
    cases q₁.testBit (pairIdx d i.val j.val) <;> cases q₂.testBit (pairIdx d i.val j.val) <;>
      simp [f2fun_add_self]
  · simp [hlt]

theorem quadFunOfMask_eq_sum_boolToZ2 (d qm : ℕ) :
    quadFunOfMask d qm =
      ∑ i : Fin d, ∑ j : Fin d,
        (if i.val < j.val then boolToZ2 (quadBit d qm i j) else 0) •
          monomialEvalZ2 ({i, j} : Finset (Fin d)) := by
  unfold quadFunOfMask
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : i.val < j.val
  · simp only [hlt, ↓reduceIte, true_and, quadBit]
    cases qm.testBit (pairIdx d i.val j.val) <;> simp [boolToZ2]
  · simp [hlt]

private theorem anfCoeffAt_monomialEvalZ2_symm {d : ℕ} (S T : Finset (Fin d)) :
    anfCoeffAt S (monomialEvalZ2 T) = if S = T then 1 else 0 := by
  rw [anfCoeffAt_monomialEvalZ2]
  by_cases h : S = T
  · subst h; simp
  · have h' : T ≠ S := Ne.symm h; simp [h, h']

theorem anfCoeffAt_pair_quadFunOfMask {d qm : ℕ} {a b : Fin d} (hab : a ≠ b) :
    anfCoeffAt ({a, b} : Finset (Fin d)) (quadFunOfMask d qm) = boolToZ2 (quadBit d qm a b) := by
  rw [quadFunOfMask_eq_sum_boolToZ2, map_sum]
  simp_rw [map_sum, map_smul, smul_eq_mul, anfCoeffAt_monomialEvalZ2_symm]
  have hlt_or : a.val < b.val ∨ b.val < a.val := by
    have : a.val ≠ b.val := fun h => hab (Fin.ext h); omega
  rcases hlt_or with hlt | hlt
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [hlt]
      · intro j _ hjb
        by_cases h1 : a.val < j.val
        · have hne' : ({a, b} : Finset (Fin d)) ≠ {a, j} := by
            intro h
            have : j ∈ ({a, b} : Finset (Fin d)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl
            · exact Nat.lt_irrefl _ h1
            · exact hjb rfl
          simp [hne']
        · simp [h1]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i _ hia
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hij : i.val < j.val
      · have hne : ({a, b} : Finset (Fin d)) ≠ {i, j} := by
          intro h
          have hi : i ∈ ({a, b} : Finset (Fin d)) := h ▸ Finset.mem_insert_self i _
          have hj : j ∈ ({a, b} : Finset (Fin d)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
          rcases hi with rfl | rfl
          · exact hia rfl
          · rcases hj with rfl | rfl <;> omega
        simp [hne]
      · simp [hij]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [quadBit_symm d qm a b]
    have hset : ({a, b} : Finset (Fin d)) = {b, a} := Finset.pair_comm a b
    rw [hset]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp [hlt]
      · intro j _ hja
        by_cases h1 : b.val < j.val
        · have hne : ({b, a} : Finset (Fin d)) ≠ {b, j} := by
            intro h
            have : j ∈ ({b, a} : Finset (Fin d)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl
            · exact Nat.lt_irrefl _ h1
            · exact hja rfl
          simp [hne]
        · simp [h1]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i _ hib
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hij : i.val < j.val
      · have hne : ({b, a} : Finset (Fin d)) ≠ {i, j} := by
          intro h
          have hi : i ∈ ({b, a} : Finset (Fin d)) := h ▸ Finset.mem_insert_self i _
          have hj : j ∈ ({b, a} : Finset (Fin d)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
          rcases hi with rfl | rfl
          · exact hib rfl
          · rcases hj with rfl | rfl <;> omega
        simp [hne]
      · simp [hij]
    · intro hm; exact absurd (Finset.mem_univ _) hm

theorem altMat_quadFunOfMask (d qm : ℕ) (i j : Fin d) :
    altMat (quadFunOfMask d qm) i j = boolToZ2 (quadBit d qm i j) := by
  by_cases hij : i = j
  · subst hij; rw [altMat_diag, quadBit_diag]; rfl
  · change parallelogramFunctional i j (quadFunOfMask d qm) = _
    rw [quadFunOfMask_eq_sum_boolToZ2, map_sum]
    simp_rw [map_sum, map_smul, smul_eq_mul]
    have hlt_or : i.val < j.val ∨ j.val < i.val := by
      have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
    rcases hlt_or with hlt | hlt
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [hlt, parallelogramFunctional_monomialPair hij]
        · intro q _ hqj
          by_cases hiq : i.val < q.val
          · have hne : i ≠ q := fun h => by subst h; exact Nat.lt_irrefl _ hiq
            rw [parallelogramFunctional_monomialPair hne]
            have hcond : ¬ ((i = i ∧ j = q) ∨ (i = q ∧ j = i)) := by
              rintro (⟨_, rfl⟩ | ⟨h1, _⟩)
              · exact hqj rfl
              · exact hne h1
            rw [ite_eq_right hcond, mul_zero]
          · simp [hiq]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro p _ hpi
        refine Finset.sum_eq_zero fun q _ => ?_
        by_cases hpq : p.val < q.val
        · have hne : p ≠ q := fun h => by subst h; exact Nat.lt_irrefl _ hpq
          rw [parallelogramFunctional_monomialPair hne]
          have hcond : ¬ ((i = p ∧ j = q) ∨ (i = q ∧ j = p)) := by
            rintro (⟨rfl, _⟩ | ⟨rfl, rfl⟩)
            · exact hpi rfl
            · omega
          rw [ite_eq_right hcond, mul_zero]
        · simp [hpq]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [quadBit_symm d qm i j]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · have hne : j ≠ i := Ne.symm hij
          simp [hlt, parallelogramFunctional_monomialPair hne]
        · intro q _ hqi
          by_cases hjq : j.val < q.val
          · have hne : j ≠ q := fun h => by subst h; exact Nat.lt_irrefl _ hjq
            rw [parallelogramFunctional_monomialPair hne]
            have hcond : ¬ ((i = j ∧ j = q) ∨ (i = q ∧ j = j)) := by
              rintro (⟨h1, _⟩ | ⟨rfl, _⟩)
              · exact hij h1
              · exact hqi rfl
            rw [ite_eq_right hcond, mul_zero]
          · simp [hjq]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro p _ hpj
        refine Finset.sum_eq_zero fun q _ => ?_
        by_cases hpq : p.val < q.val
        · have hne : p ≠ q := fun h => by subst h; exact Nat.lt_irrefl _ hpq
          rw [parallelogramFunctional_monomialPair hne]
          have hcond : ¬ ((i = p ∧ j = q) ∨ (i = q ∧ j = p)) := by
            rintro (⟨rfl, rfl⟩ | ⟨_, rfl⟩)
            · omega
            · exact hpj rfl
          simp [hcond]
        · simp [hpq]
      · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Key universal bridge: for ANY quadratic `f ∈ polySubspace d 2` and `i ≠ j`,
`anfCoeffAt {i, j} f = altMat f i j`! -/
theorem anfCoeffAt_pair_eq_altMat {d : ℕ} {f : F2Fun d} (hf : f ∈ polySubspace d 2)
    {i j : Fin d} (hij : i ≠ j) :
    anfCoeffAt ({i, j} : Finset (Fin d)) f = altMat f i j := by
  change anfCoeffAt ({i, j} : Finset (Fin d)) f = parallelogramFunctional i j f
  refine Submodule.span_induction
    (p := fun g _ => anfCoeffAt ({i, j} : Finset (Fin d)) g = parallelogramFunctional i j g)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    by_cases hcard : S.card ≤ 1
    · have haff : monomialEvalZ2 S ∈ affineSubspace d := by
        rw [← polySubspace_one_eq_affineSubspace d]; exact monomialEvalZ2_mem_polySubspace hcard
      rw [parallelogramFunctional_eq_zero_of_affine i j haff, anfCoeffAt_monomialEvalZ2_symm]
      have hne : ({i, j} : Finset (Fin d)) ≠ S := by
        intro h
        have hc : ({i, j} : Finset (Fin d)).card = 2 := Finset.card_pair hij
        rw [h] at hc; omega
      simp [hne]
    · have h2 : S.card = 2 := by omega
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp h2
      rw [anfCoeffAt_monomialEvalZ2_symm, parallelogramFunctional_monomialPair hpq]
      have hiff : ({i, j} : Finset (Fin d)) = {p, q} ↔ (i = p ∧ j = q) ∨ (i = q ∧ j = p) := by
        constructor
        · intro h
          have hi : i ∈ ({p, q} : Finset (Fin d)) := h ▸ Finset.mem_insert_self i _
          have hj : j ∈ ({p, q} : Finset (Fin d)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
          · exact absurd rfl hij
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hij
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · rfl
          · exact Finset.pair_comm _ _
      by_cases hc : ({i, j} : Finset (Fin d)) = {p, q}
      · simp [hc, hiff.mp hc]
      · have hnc : ¬ ((i = p ∧ j = q) ∨ (i = q ∧ j = p)) := fun h => hc (hiff.mpr h)
        simp [hc, hnc]
  · simp
  · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
  · intro r x _ hx; rw [map_smul, map_smul, hx]

/-- Wedge pure-quadratic bitmask of two linear forms `u, v < 2^d`. -/
def wedgeQMask (d u v : ℕ) : ℕ :=
  (List.range d).foldl (fun acc i =>
    (List.range (d - (i + 1))).foldl (fun acc2 off =>
      let j := i + 1 + off
      if xor (u.testBit i && v.testBit j) (u.testBit j && v.testBit i) then
        acc2 ^^^ (1 <<< pairIdx d i j)
      else acc2) acc) 0

private theorem testBit_one_shiftLeft_base (k idx : ℕ) :
    (1 <<< k).testBit idx = decide (k = idx) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem testBit_wedgeQMask {d u v i j : ℕ} (hij : i < j) (hjd : j < d) :
    (wedgeQMask d u v).testBit (pairIdx d i j) =
      xor (u.testBit i && v.testBit j) (u.testBit j && v.testBit i) := by
  have hinner : ∀ (i0 n init : ℕ), i0 + 1 + n ≤ d →
      ((List.range n).foldl (fun acc2 off =>
        let j0 := i0 + 1 + off
        if xor (u.testBit i0 && v.testBit j0) (u.testBit j0 && v.testBit i0) then
          acc2 ^^^ (1 <<< pairIdx d i0 j0)
        else acc2) init).testBit (pairIdx d i j) =
      xor (init.testBit (pairIdx d i j))
        (decide (i0 = i ∧ j < i0 + 1 + n) &&
          xor (u.testBit i && v.testBit j) (u.testBit j && v.testBit i)) := by
    intro i0 n; induction n with
    | zero =>
        intro init _
        have hfalse : ¬ (i0 = i ∧ j < i0 + 1 + 0) := by rintro ⟨rfl, h⟩; omega
        rw [List.range_zero, List.foldl_nil, decide_eq_false hfalse]; simp
    | succ m ih =>
        intro init hle
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hstep : ∀ (a : ℕ) (b : Bool) (k : ℕ),
            (if b then a ^^^ (1 <<< k) else a).testBit (pairIdx d i j) =
            xor (a.testBit (pairIdx d i j)) (b && decide (k = pairIdx d i j)) := by
          intro a b k; cases b
          · simp
          · simp only [↓reduceIte, Bool.true_and, Nat.testBit_xor, testBit_one_shiftLeft_base]
        rw [hstep, ih init (by omega)]
        have heq_iff : pairIdx d i0 (i0 + 1 + m) = pairIdx d i j ↔ i0 = i ∧ i0 + 1 + m = j := by
          constructor
          · intro h; exact pairIdx_inj (by omega) (by omega) hij hjd h
          · rintro ⟨rfl, rfl⟩; rfl
        by_cases hmeq : i0 = i ∧ i0 + 1 + m = j
        · rcases hmeq with ⟨rfl, rfl⟩
          have h1 : ¬ (i0 = i0 ∧ i0 + 1 + m < i0 + 1 + m) := by omega
          have h2 : i0 = i0 ∧ i0 + 1 + m < i0 + 1 + (m + 1) := by omega
          have h3 : pairIdx d i0 (i0 + 1 + m) = pairIdx d i0 (i0 + 1 + m) := rfl
          simp [h2]
        · have hne : pairIdx d i0 (i0 + 1 + m) ≠ pairIdx d i j := fun h => hmeq (heq_iff.mp h)
          have hiff : (i0 = i ∧ j < i0 + 1 + (m + 1)) ↔ (i0 = i ∧ j < i0 + 1 + m) := by
            constructor
            · rintro ⟨rfl, h⟩; refine ⟨rfl, ?_⟩; omega
            · rintro ⟨rfl, h⟩; exact ⟨rfl, by omega⟩
          simp [hne, hiff]
  have houter : ∀ (n init : ℕ), n ≤ d →
      ((List.range n).foldl (fun acc i0 =>
        (List.range (d - (i0 + 1))).foldl (fun acc2 off =>
          let j0 := i0 + 1 + off
          if xor (u.testBit i0 && v.testBit j0) (u.testBit j0 && v.testBit i0) then
            acc2 ^^^ (1 <<< pairIdx d i0 j0)
          else acc2) acc) init).testBit (pairIdx d i j) =
      xor (init.testBit (pairIdx d i j))
        (decide (i < n) && xor (u.testBit i && v.testBit j) (u.testBit j && v.testBit i)) := by
    intro n; induction n with
    | zero => intro init _; simp
    | succ m ih =>
        intro init hle
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hinner m (d - (m + 1)) _ (by omega), ih init (by omega)]
        by_cases hm : m = i
        · subst hm
          have h1 : ¬ m < m := by omega
          have h2 : m < m + 1 := by omega
          have h3 : m = m ∧ j < m + 1 + (d - (m + 1)) := by omega
          simp [h2, h3]
        · have h1 : ¬ (m = i ∧ j < m + 1 + (d - (m + 1))) := fun h => hm h.1
          have hiff : i < m + 1 ↔ i < m := by omega
          simp [h1, hiff]
  have h := houter d 0 le_rfl
  simpa [wedgeQMask, show i < d by omega] using h

theorem quadBit_wedgeQMask (d u v : ℕ) (i j : Fin d) :
    quadBit d (wedgeQMask d u v) i j =
      xor (u.testBit i.val && v.testBit j.val) (u.testBit j.val && v.testBit i.val) := by
  unfold quadBit
  rcases lt_trichotomy i.val j.val with h | h | h
  · simp [h, testBit_wedgeQMask h j.isLt]
  · have h1 : ¬ i.val < j.val := by omega
    have h2 : ¬ j.val < i.val := by omega
    have h3 : i.val = j.val := h
    simp [h3]
  · have h1 : ¬ i.val < j.val := by omega
    simp only [h1, ↓reduceIte, h, testBit_wedgeQMask h i.isLt]
    exact Bool.xor_comm _ _

theorem linForm_mul_linForm_eq_quadFunOfMask_add (d u v : ℕ) :
    linForm (maskOfNat d u) * linForm (maskOfNat d v) =
      quadFunOfMask d (wedgeQMask d u v) + linForm (maskOfNat d (u &&& v)) := by
  funext x
  simp only [Pi.mul_apply, Pi.add_apply, linForm, quadFunOfMask_eq_sum_boolToZ2,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  have hsplit : ∀ i j : Fin d,
      boolToZ2 (u.testBit i.val) * boolToZ2 (x i) * (boolToZ2 (v.testBit j.val) * boolToZ2 (x j)) =
      (if i.val < j.val then (boolToZ2 (u.testBit i.val) * boolToZ2 (v.testBit j.val)) *
          (boolToZ2 (x i) * boolToZ2 (x j)) else 0) +
      (if j.val < i.val then (boolToZ2 (u.testBit i.val) * boolToZ2 (v.testBit j.val)) *
          (boolToZ2 (x i) * boolToZ2 (x j)) else 0) +
      (if i = j then boolToZ2 ((u &&& v).testBit i.val) * boolToZ2 (x i) else 0) := by
    intro i j
    rcases lt_trichotomy i.val j.val with h | h | h
    · have hne : i ≠ j := fun he => by subst he; omega
      have h2 : ¬ j.val < i.val := by omega
      simp only [h, h2, hne, ↓reduceIte, add_zero]; ring
    · have heq : i = j := Fin.ext h; subst heq
      have h1 : ¬ i.val < i.val := by omega
      simp only [h1, ↓reduceIte, zero_add, Nat.testBit_and, boolToZ2_and]
      calc boolToZ2 (u.testBit i.val) * boolToZ2 (x i) * (boolToZ2 (v.testBit i.val) * boolToZ2 (x i))
          = (boolToZ2 (u.testBit i.val) * boolToZ2 (v.testBit i.val)) * (boolToZ2 (x i) * boolToZ2 (x i)) := by ring
        _ = (boolToZ2 (u.testBit i.val) * boolToZ2 (v.testBit i.val)) * boolToZ2 (x i) := by rw [z2_mul_self]
    · have hne : i ≠ j := fun he => by subst he; omega
      have h1 : ¬ i.val < j.val := by omega
      simp only [h, h1, hne, ↓reduceIte, zero_add, add_zero]; ring
  have hsum1 : (∑ i : Fin d, ∑ j : Fin d,
      maskOfNat d u i * boolToZ2 (x i) * (maskOfNat d v j * boolToZ2 (x j))) =
      (∑ i : Fin d, ∑ j : Fin d, if i.val < j.val then
        (boolToZ2 (u.testBit i.val) * boolToZ2 (v.testBit j.val)) * (boolToZ2 (x i) * boolToZ2 (x j)) else 0) +
      (∑ i : Fin d, ∑ j : Fin d, if j.val < i.val then
        (boolToZ2 (u.testBit i.val) * boolToZ2 (v.testBit j.val)) * (boolToZ2 (x i) * boolToZ2 (x j)) else 0) +
      (∑ i : Fin d, ∑ j : Fin d, if i = j then
        boolToZ2 ((u &&& v).testBit i.val) * boolToZ2 (x i) else 0) := by
    simp only [maskOfNat, hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm, hsum1]
  have hswap : (∑ i : Fin d, ∑ j : Fin d, if j.val < i.val then
      (boolToZ2 (u.testBit i.val) * boolToZ2 (v.testBit j.val)) * (boolToZ2 (x i) * boolToZ2 (x j)) else 0) =
      (∑ i : Fin d, ∑ j : Fin d, if i.val < j.val then
      (boolToZ2 (u.testBit j.val) * boolToZ2 (v.testBit i.val)) * (boolToZ2 (x i) * boolToZ2 (x j)) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hdiag : (∑ i : Fin d, ∑ j : Fin d, if i = j then
      boolToZ2 ((u &&& v).testBit i.val) * boolToZ2 (x i) else 0) =
      ∑ i : Fin d, maskOfNat d (u &&& v) i * boolToZ2 (x i) := by
    refine Finset.sum_congr rfl fun i _ => by simp [maskOfNat]
  rw [hswap, hdiag]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : i.val < j.val
  · have hne : i ≠ j := fun h => by subst h; omega
    simp only [hlt, ↓reduceIte, quadBit_wedgeQMask, boolToZ2_xor, boolToZ2_and,
      monomialEvalZ2_pair hne]
    ring
  · simp [hlt]

/-- Degree-4 ANF coefficient of `quadFunOfMask d q₁ * quadFunOfMask d q₂` on `{a, b, c, e}`. -/
def deg4Bit (d q₁ q₂ : ℕ) (a b c e : Fin d) : Bool :=
  xor (xor (quadBit d q₁ a b && quadBit d q₂ c e) (quadBit d q₁ a c && quadBit d q₂ b e))
    (xor (quadBit d q₁ a e && quadBit d q₂ b c)
      (xor (quadBit d q₁ c e && quadBit d q₂ a b)
        (xor (quadBit d q₁ b e && quadBit d q₂ a c) (quadBit d q₁ b c && quadBit d q₂ a e))))

/-- Degree-3 ANF coefficient of `quadFunOfMask d q * linForm (maskOfNat d w)` on `{a, b, c}`. -/
def deg3QLinBit (d q w : ℕ) (a b c : Fin d) : Bool :=
  xor (xor (quadBit d q a b && w.testBit c.val) (quadBit d q a c && w.testBit b.val))
    (quadBit d q b c && w.testBit a.val)

/-- Degree-3 ANF coefficient of `quadFunOfMask d q₁ * quadFunOfMask d q₂` on `{a, b, c}`. -/
def deg3QQBit (d q₁ q₂ : ℕ) (a b c : Fin d) : Bool :=
  xor (xor (xor (quadBit d q₁ a b && quadBit d q₂ a c) (quadBit d q₁ a c && quadBit d q₂ a b))
           (xor (quadBit d q₁ a b && quadBit d q₂ b c) (quadBit d q₁ b c && quadBit d q₂ a b)))
      (xor (quadBit d q₁ a c && quadBit d q₂ b c) (quadBit d q₁ b c && quadBit d q₂ a c))

private theorem sum_lt_indicator {d : ℕ} (F : Fin d → Fin d → ZMod 2)
    (hF : ∀ i j, F i j = F j i) (_hdiag : ∀ i, F i i = 0)
    (a b : Fin d) (hab : a ≠ b) :
    (∑ i : Fin d, ∑ j : Fin d, if i.val < j.val ∧ ({i, j} : Finset (Fin d)) = {a, b} then F i j else 0) =
    F a b := by
  have hlt_or : a.val < b.val ∨ b.val < a.val := by
    have : a.val ≠ b.val := fun h => hab (Fin.ext h); omega
  rcases hlt_or with hlt | hlt
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [hlt]
      · intro j _ hjb
        have hcond : ¬ (a.val < j.val ∧ ({a, j} : Finset (Fin d)) = {a, b}) := by
          rintro ⟨h1, h2⟩
          have hj : j ∈ ({a, b} : Finset (Fin d)) := h2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · exact Nat.lt_irrefl _ h1
          · exact hjb rfl
        rw [ite_eq_right hcond]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i _ hia
      refine Finset.sum_eq_zero fun j _ => ?_
      have hcond : ¬ (i.val < j.val ∧ ({i, j} : Finset (Fin d)) = {a, b}) := by
        rintro ⟨h1, h2⟩
        have hi : i ∈ ({a, b} : Finset (Fin d)) := h2 ▸ Finset.mem_insert_self i _
        have hj : j ∈ ({a, b} : Finset (Fin d)) := h2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl
        · exact hia rfl
        · rcases hj with rfl | rfl <;> omega
      rw [ite_eq_right hcond]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [hF a b]
    have hcomm : ({a, b} : Finset (Fin d)) = {b, a} := Finset.pair_comm a b
    rw [hcomm]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp [hlt]
      · intro j _ hja
        have hcond : ¬ (b.val < j.val ∧ ({b, j} : Finset (Fin d)) = {b, a}) := by
          rintro ⟨h1, h2⟩
          have hj : j ∈ ({b, a} : Finset (Fin d)) := h2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · exact Nat.lt_irrefl _ h1
          · exact hja rfl
        rw [ite_eq_right hcond]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i _ hib
      refine Finset.sum_eq_zero fun j _ => ?_
      have hcond : ¬ (i.val < j.val ∧ ({i, j} : Finset (Fin d)) = {b, a}) := by
        rintro ⟨h1, h2⟩
        have hi : i ∈ ({b, a} : Finset (Fin d)) := h2 ▸ Finset.mem_insert_self i _
        have hj : j ∈ ({b, a} : Finset (Fin d)) := h2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl
        · exact hib rfl
        · rcases hj with rfl | rfl <;> omega
      rw [ite_eq_right hcond]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem sum_pair_eq_of_unordered {d : ℕ} (P : Finset (Fin d) → ZMod 2)
    (q : ℕ) (S : Finset (Fin d)) :
    (∑ i : Fin d, ∑ j : Fin d,
      (if i.val < j.val then boolToZ2 (quadBit d q i j) else 0) * P ({i, j})) =
    ∑ e ∈ Finset.powersetCard 2 Finset.univ,
      (∑ i : Fin d, ∑ j : Fin d,
        if i.val < j.val ∧ ({i, j} : Finset (Fin d)) = e then boolToZ2 (quadBit d q i j) else 0) * P e := by
  have _ := S
  symm
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : i.val < j.val
  · have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hlt
    have hmem : ({i, j} : Finset (Fin d)) ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin d)) := by
      rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, Finset.card_pair hne⟩
    rw [Finset.sum_eq_single ({i, j} : Finset (Fin d))]
    · simp [hlt]
    · intro e _ he; simp [hlt, Ne.symm he]
    · intro hm; exact absurd hmem hm
  · simp [hlt]

theorem anfCoeffAt_quad_quadFunOfMask_mul {d q₁ q₂ : ℕ} {a b c e : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) :
    anfCoeffAt ({a, b, c, e} : Finset (Fin d)) (quadFunOfMask d q₁ * quadFunOfMask d q₂) =
      boolToZ2 (deg4Bit d q₁ q₂ a b c e) := by
  set S : Finset (Fin d) := {a, b, c, e}
  rw [quadFunOfMask_eq_sum_boolToZ2 d q₁, quadFunOfMask_eq_sum_boolToZ2 d q₂]
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, monomialEvalZ2_mul]
  rw [map_sum]; simp_rw [map_sum, map_smul, smul_eq_mul, anfCoeffAt_monomialEvalZ2_symm]
  -- Group by the two unordered pairs `e₁, e₂ ∈ powersetCard 2 univ`!
  have hinner : ∀ (i₁ j₁ : Fin d),
      (∑ i₂ : Fin d, ∑ j₂ : Fin d,
        ((if i₁.val < j₁.val then boolToZ2 (quadBit d q₁ i₁ j₁) else 0) *
         (if i₂.val < j₂.val then boolToZ2 (quadBit d q₂ i₂ j₂) else 0)) *
        if S = ({i₁, j₁} : Finset (Fin d)) ∪ {i₂, j₂} then (1 : ZMod 2) else 0) =
      (if i₁.val < j₁.val then boolToZ2 (quadBit d q₁ i₁ j₁) else 0) *
      (∑ i₂ : Fin d, ∑ j₂ : Fin d,
        (if i₂.val < j₂.val then boolToZ2 (quadBit d q₂ i₂ j₂) else 0) *
        if S = ({i₁, j₁} : Finset (Fin d)) ∪ {i₂, j₂} then (1 : ZMod 2) else 0) := fun i₁ j₁ => by
    simp_rw [Finset.mul_sum, mul_assoc]
  simp_rw [hinner]
  rw [sum_pair_eq_of_unordered (fun e =>
        ∑ i₂ : Fin d, ∑ j₂ : Fin d,
          (if i₂.val < j₂.val then boolToZ2 (quadBit d q₂ i₂ j₂) else 0) *
            if S = e ∪ {i₂, j₂} then (1 : ZMod 2) else 0) q₁ S]
  refine (Finset.sum_congr rfl fun u _ => by
    rw [sum_pair_eq_of_unordered (fun e₂ => if S = u ∪ e₂ then (1 : ZMod 2) else 0) q₂ S]).trans ?_
  have hval : ∀ (q : ℕ) (p₁ p₂ : Fin d), p₁ ≠ p₂ →
      (∑ i : Fin d, ∑ j : Fin d,
        if i.val < j.val ∧ ({i, j} : Finset (Fin d)) = {p₁, p₂} then boolToZ2 (quadBit d q i j) else 0) =
      boolToZ2 (quadBit d q p₁ p₂) := fun q p₁ p₂ hp =>
    sum_lt_indicator (fun i j => boolToZ2 (quadBit d q i j))
      (fun i j => by rw [quadBit_symm]) (fun i => by rw [quadBit_diag]; rfl) p₁ p₂ hp
  let p1 : Finset (Fin d) := {a, b}; let p2 : Finset (Fin d) := {c, e}
  let p3 : Finset (Fin d) := {a, c}; let p4 : Finset (Fin d) := {b, e}
  let p5 : Finset (Fin d) := {a, e}; let p6 : Finset (Fin d) := {b, c}
  let P6 : Finset (Finset (Fin d)) := {p1, p2, p3, p4, p5, p6}
  have hsub : P6 ⊆ Finset.powersetCard 2 (Finset.univ : Finset (Fin d)) := by
    intro u hu
    simp only [P6, p1, p2, p3, p4, p5, p6, Finset.mem_insert, Finset.mem_singleton] at hu
    rw [Finset.mem_powersetCard]
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨Finset.subset_univ _, Finset.card_pair (by assumption)⟩
  have hzero_out : ∀ u ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin d)), u ∉ P6 →
      ∀ v ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin d)), S ≠ u ∪ v := by
    intro u hu hu_not v _ heq
    have hu_sub : u ⊆ S := heq ▸ Finset.subset_union_left
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hu).2
    have hx : x ∈ S := hu_sub (Finset.mem_insert_self x _)
    have hy : y ∈ S := hu_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hy
    apply hu_not
    simp only [P6, p1, p2, p3, p4, p5, p6, Finset.mem_insert, Finset.mem_singleton]
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy
      | (left; rfl) | (right; left; rfl) | (right; right; left; rfl)
      | (right; right; right; left; rfl) | (right; right; right; right; left; rfl)
      | (right; right; right; right; right; rfl)
      | (left; exact Finset.pair_comm _ _) | (right; left; exact Finset.pair_comm _ _)
      | (right; right; left; exact Finset.pair_comm _ _) | (right; right; right; left; exact Finset.pair_comm _ _)
      | (right; right; right; right; left; exact Finset.pair_comm _ _)
      | (right; right; right; right; right; exact Finset.pair_comm _ _)
  rw [← Finset.sum_subset hsub]
  · have hpair_uniq : ∀ (u w : Finset (Fin d)), u.card = 2 → w.card = 2 → Disjoint u w → u ∪ w = S →
        ∀ v ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin d)), (S = u ∪ v ↔ v = w) := by
      intro u w hu hw hdisj huw v hv
      have hv2 : v.card = 2 := (Finset.mem_powersetCard.mp hv).2
      constructor
      · intro h
        have hv_sub : v ⊆ S := h ▸ Finset.subset_union_right
        have hS4 : S.card = 4 := by
          simp only [S, Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
            Finset.mem_singleton, hab, hac, hae, hbc, hbe, hce, or_self, not_false_eq_true]
        have hdisj_uv : Disjoint u v := by
          rw [Finset.disjoint_iff_inter_eq_empty]
          by_contra hne
          have hpos : 0 < (u ∩ v).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
          have hcu := Finset.card_union_add_card_inter u v
          rw [← h, hS4, hu, hv2] at hcu; omega
        have hsub_vw : v ⊆ w := by
          intro z hz
          have hzS : z ∈ u ∪ w := huw.symm ▸ hv_sub hz
          rcases Finset.mem_union.mp hzS with hzu | hzw
          · exact absurd hzu (Finset.disjoint_right.mp hdisj_uv hz)
          · exact hzw
        exact Finset.eq_of_subset_of_card_le hsub_vw (by omega)
      · rintro rfl; exact huw.symm
    have hdisj_pair : ∀ x₁ x₂ y₁ y₂ : Fin d, x₁ ≠ y₁ → x₁ ≠ y₂ → x₂ ≠ y₁ → x₂ ≠ y₂ →
        Disjoint ({x₁, x₂} : Finset (Fin d)) {y₁, y₂} := by
      intro x₁ x₂ y₁ y₂ h1 h2 h3 h4
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;> contradiction
    have hcard_p : p1.card = 2 ∧ p2.card = 2 ∧ p3.card = 2 ∧ p4.card = 2 ∧ p5.card = 2 ∧ p6.card = 2 :=
      ⟨Finset.card_pair hab, Finset.card_pair hce, Finset.card_pair hac,
       Finset.card_pair hbe, Finset.card_pair hae, Finset.card_pair hbc⟩
    have hunion12 : p1 ∪ p2 = S := by ext z; simp [p1, p2, S]; tauto
    have hunion21 : p2 ∪ p1 = S := by rw [Finset.union_comm, hunion12]
    have hunion34 : p3 ∪ p4 = S := by ext z; simp [p3, p4, S]; tauto
    have hunion43 : p4 ∪ p3 = S := by rw [Finset.union_comm, hunion34]
    have hunion56 : p5 ∪ p6 = S := by ext z; simp [p5, p6, S]; tauto
    have hunion65 : p6 ∪ p5 = S := by rw [Finset.union_comm, hunion56]
    have hne_P6 : p1 ∉ ({p2, p3, p4, p5, p6} : Finset (Finset (Fin d))) ∧
        p2 ∉ ({p3, p4, p5, p6} : Finset (Finset (Fin d))) ∧
        p3 ∉ ({p4, p5, p6} : Finset (Finset (Fin d))) ∧
        p4 ∉ ({p5, p6} : Finset (Finset (Fin d))) ∧
        p5 ∉ ({p6} : Finset (Finset (Fin d))) := by
      have hpeq : ∀ x₁ x₂ y₁ y₂ : Fin d, ({x₁, x₂} : Finset (Fin d)) = {y₁, y₂} →
          (x₁ = y₁ ∨ x₁ = y₂) ∧ (x₂ = y₁ ∨ x₂ = y₂) := by
        intro x₁ x₂ y₁ y₂ h
        have hx1 : x₁ ∈ ({y₁, y₂} : Finset (Fin d)) := h ▸ Finset.mem_insert_self x₁ ({x₂} : Finset (Fin d))
        have hx2 : x₂ ∈ ({y₁, y₂} : Finset (Fin d)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        exact ⟨hx1, hx2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [Finset.mem_insert, Finset.mem_singleton, p1, p2, p3, p4, p5, p6];
         intro h; repeat' rcases h with h | h
         all_goals (have h' := hpeq _ _ _ _ h; rcases h' with ⟨h1 | h1, h2 | h2⟩ <;>
          first | exact hab h1 | exact hab h1.symm | exact hac h1 | exact hac h1.symm
                | exact hae h1 | exact hbc h1 | exact hbc h1.symm
                | exact hbe h1 | exact hce h1
                | exact hab h2.symm | exact hac h2.symm
                | exact hae h2.symm | exact hbc h2
                | exact hbe h2 | exact hbe h2.symm | exact hce h2 | exact hce h2.symm))
    simp only [P6, Finset.sum_insert hne_P6.1, Finset.sum_insert hne_P6.2.1,
      Finset.sum_insert hne_P6.2.2.1, Finset.sum_insert hne_P6.2.2.2.1,
      Finset.sum_insert hne_P6.2.2.2.2, Finset.sum_singleton]
    have hcollapse : ∀ u w : Finset (Fin d), u.card = 2 → w.card = 2 → Disjoint u w → u ∪ w = S →
        (∑ v ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin d)),
          (∑ i : Fin d, ∑ j : Fin d,
            if i.val < j.val ∧ ({i, j} : Finset (Fin d)) = v then boolToZ2 (quadBit d q₂ i j) else 0) *
          if S = u ∪ v then (1 : ZMod 2) else 0) =
        (∑ i : Fin d, ∑ j : Fin d,
          if i.val < j.val ∧ ({i, j} : Finset (Fin d)) = w then boolToZ2 (quadBit d q₂ i j) else 0) := by
      intro u w hu hw hd huw
      have hw_mem : w ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin d)) :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hw⟩
      rw [Finset.sum_eq_single w]
      · simp [huw]
      · intro v hv hvw; rw [ite_eq_right (fun h => hvw ((hpair_uniq u w hu hw hd huw v hv).mp h))]; simp
      · intro hm; exact absurd hw_mem hm
    rw [hcollapse p1 p2 hcard_p.1 hcard_p.2.1 (hdisj_pair a b c e hac hae hbc hbe) hunion12,
        hcollapse p2 p1 hcard_p.2.1 hcard_p.1 (hdisj_pair c e a b hac.symm hbc.symm hae.symm hbe.symm) hunion21,
        hcollapse p3 p4 hcard_p.2.2.1 hcard_p.2.2.2.1 (hdisj_pair a c b e hab hae hbc.symm hce) hunion34,
        hcollapse p4 p3 hcard_p.2.2.2.1 hcard_p.2.2.1 (hdisj_pair b e a c hab.symm hbc hae.symm hce.symm) hunion43,
        hcollapse p5 p6 hcard_p.2.2.2.2.1 hcard_p.2.2.2.2.2 (hdisj_pair a e b c hab hac hbe.symm hce.symm) hunion56,
        hcollapse p6 p5 hcard_p.2.2.2.2.2 hcard_p.2.2.2.2.1 (hdisj_pair b c a e hab.symm hbe hac.symm hce) hunion65]
    simp only [p1, p2, p3, p4, p5, p6, hval q₁ a b hab, hval q₁ c e hce, hval q₁ a c hac,
      hval q₁ b e hbe, hval q₁ a e hae, hval q₁ b c hbc,
      hval q₂ a b hab, hval q₂ c e hce, hval q₂ a c hac,
      hval q₂ b e hbe, hval q₂ a e hae, hval q₂ b c hbc,
      deg4Bit, boolToZ2_xor, boolToZ2_and]
    ring
  · intro u hu hu_not
    have hz : (∑ v ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin d)),
        (∑ i : Fin d, ∑ j : Fin d,
          if i.val < j.val ∧ ({i, j} : Finset (Fin d)) = v then boolToZ2 (quadBit d q₂ i j) else 0) *
        if S = u ∪ v then (1 : ZMod 2) else 0) = 0 :=
      Finset.sum_eq_zero fun v hv => by rw [ite_eq_right (hzero_out u hu hu_not v hv), mul_zero]
    rw [hz, mul_zero]

theorem anfCoeffAt_triple_quadFunOfMask_mul_linForm {d q w : ℕ} {a b c : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    anfCoeffAt ({a, b, c} : Finset (Fin d)) (quadFunOfMask d q * linForm (maskOfNat d w)) =
      boolToZ2 (deg3QLinBit d q w a b c) := by
  set S : Finset (Fin d) := {a, b, c}
  rw [quadFunOfMask_eq_sum_boolToZ2 d q, linForm_eq_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, monomialEvalZ2_mul]
  rw [map_sum]; simp_rw [map_sum, map_smul, smul_eq_mul, anfCoeffAt_monomialEvalZ2_symm]
  have hinner : ∀ (i j : Fin d),
      (∑ k : Fin d,
        ((if i.val < j.val then boolToZ2 (quadBit d q i j) else 0) * maskOfNat d w k) *
        if S = ({i, j} : Finset (Fin d)) ∪ {k} then (1 : ZMod 2) else 0) =
      (if i.val < j.val then boolToZ2 (quadBit d q i j) else 0) *
      (∑ k : Fin d, maskOfNat d w k *
        if S = ({i, j} : Finset (Fin d)) ∪ {k} then (1 : ZMod 2) else 0) := fun i j => by
    simp_rw [Finset.mul_sum, mul_assoc]
  simp_rw [hinner]
  rw [sum_pair_eq_of_unordered (fun e =>
        ∑ k : Fin d, maskOfNat d w k * if S = e ∪ {k} then (1 : ZMod 2) else 0) q S]
  let p1 : Finset (Fin d) := {a, b}; let p2 : Finset (Fin d) := {a, c}; let p3 : Finset (Fin d) := {b, c}
  let P3 : Finset (Finset (Fin d)) := {p1, p2, p3}
  have hsub : P3 ⊆ Finset.powersetCard 2 (Finset.univ : Finset (Fin d)) := by
    intro u hu
    simp only [P3, p1, p2, p3, Finset.mem_insert, Finset.mem_singleton] at hu
    rw [Finset.mem_powersetCard]
    rcases hu with rfl | rfl | rfl <;> exact ⟨Finset.subset_univ _, Finset.card_pair (by assumption)⟩
  rw [← Finset.sum_subset hsub]
  · have hne12 : p1 ∉ ({p2, p3} : Finset (Finset (Fin d))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, p1, p2, p3]
      rintro (h | h)
      · have : b ∈ ({a, c} : Finset (Fin d)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        simp [hab.symm, hbc] at this
      · have : a ∈ ({b, c} : Finset (Fin d)) := h ▸ Finset.mem_insert_self a _
        simp [hab, hac] at this
    have hne23 : p2 ∉ ({p3} : Finset (Finset (Fin d))) := by
      simp only [Finset.mem_singleton, p2, p3]
      intro h
      have : a ∈ ({b, c} : Finset (Fin d)) := h ▸ Finset.mem_insert_self a _
      simp [hab, hac] at this
    simp only [P3, Finset.sum_insert hne12, Finset.sum_insert hne23, Finset.sum_singleton]
    have hval : ∀ p₁ p₂ : Fin d, p₁ ≠ p₂ →
        (∑ i : Fin d, ∑ j : Fin d,
          if i.val < j.val ∧ ({i, j} : Finset (Fin d)) = {p₁, p₂} then boolToZ2 (quadBit d q i j) else 0) =
        boolToZ2 (quadBit d q p₁ p₂) := fun p₁ p₂ hp =>
      sum_lt_indicator (fun i j => boolToZ2 (quadBit d q i j))
        (fun i j => by rw [quadBit_symm]) (fun i => by rw [quadBit_diag]; rfl) p₁ p₂ hp
    have hcol : ∀ (x y z : Fin d), x ≠ y → x ≠ z → y ≠ z → ({x, y} : Finset (Fin d)) ∪ {z} = S →
        (∑ k : Fin d, maskOfNat d w k * if S = ({x, y} : Finset (Fin d)) ∪ {k} then (1 : ZMod 2) else 0) =
        boolToZ2 (w.testBit z.val) := by
      intro x y z hxy hxz hyz hxyz
      rw [Finset.sum_eq_single z]
      · simp [← hxyz, maskOfNat]
      · intro k _ hkz
        have hne : S ≠ ({x, y} : Finset (Fin d)) ∪ {k} := by
          intro h
          have hz : z ∈ ({x, y} : Finset (Fin d)) ∪ {k} := h ▸ hxyz ▸ Finset.mem_union_right _ (Finset.mem_singleton_self z)
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with (rfl | rfl) | rfl
          · exact hxz rfl
          · exact hyz rfl
          · exact hkz rfl
        rw [ite_eq_right hne, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h1 : p1 ∪ {c} = S := by ext z; simp [p1, S]
    have h2 : p2 ∪ {b} = S := by ext z; simp [p2, S]; tauto
    have h3 : p3 ∪ {a} = S := by ext z; simp [p3, S]; tauto
    simp only [p1, p2, p3, hval a b hab, hval a c hac, hval b c hbc]
    rw [hcol a b c hab hac hbc h1, hcol a c b hac hab hbc.symm h2, hcol b c a hbc hab.symm hac.symm h3]
    simp only [deg3QLinBit, boolToZ2_xor, boolToZ2_and]; ring
  · intro u hu hu_not
    have hz : (∑ k : Fin d, maskOfNat d w k * if S = u ∪ {k} then (1 : ZMod 2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : S ≠ u ∪ {k} := by
        intro heq
        have hu_sub : u ⊆ S := heq ▸ Finset.subset_union_left
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hu).2
        have hx : x ∈ S := hu_sub (Finset.mem_insert_self x _)
        have hy : y ∈ S := hu_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hy
        apply hu_not
        simp only [P3, p1, p2, p3, Finset.mem_insert, Finset.mem_singleton]
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        all_goals first
          | exact absurd rfl hxy | (left; rfl) | (right; left; rfl) | (right; right; rfl)
          | (left; exact Finset.pair_comm _ _) | (right; left; exact Finset.pair_comm _ _)
          | (right; right; exact Finset.pair_comm _ _)
      rw [ite_eq_right hne, mul_zero]
    rw [hz, mul_zero]

theorem anfCoeffAt_triple_quadFunOfMask_mul {d q₁ q₂ : ℕ} {a b c : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    anfCoeffAt ({a, b, c} : Finset (Fin d)) (quadFunOfMask d q₁ * quadFunOfMask d q₂) =
      boolToZ2 (deg3QQBit d q₁ q₂ a b c) := by
  set S : Finset (Fin d) := {a, b, c}
  rw [quadFunOfMask_eq_sum_boolToZ2 d q₁, quadFunOfMask_eq_sum_boolToZ2 d q₂]
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, monomialEvalZ2_mul]
  rw [map_sum]; simp_rw [map_sum, map_smul, smul_eq_mul, anfCoeffAt_monomialEvalZ2_symm]
  have hinner : ∀ (i₁ j₁ : Fin d),
      (∑ i₂ : Fin d, ∑ j₂ : Fin d,
        ((if i₁.val < j₁.val then boolToZ2 (quadBit d q₁ i₁ j₁) else 0) *
         (if i₂.val < j₂.val then boolToZ2 (quadBit d q₂ i₂ j₂) else 0)) *
        if S = ({i₁, j₁} : Finset (Fin d)) ∪ {i₂, j₂} then (1 : ZMod 2) else 0) =
      (if i₁.val < j₁.val then boolToZ2 (quadBit d q₁ i₁ j₁) else 0) *
      (∑ i₂ : Fin d, ∑ j₂ : Fin d,
        (if i₂.val < j₂.val then boolToZ2 (quadBit d q₂ i₂ j₂) else 0) *
        if S = ({i₁, j₁} : Finset (Fin d)) ∪ {i₂, j₂} then (1 : ZMod 2) else 0) := fun i₁ j₁ => by
    simp_rw [Finset.mul_sum, mul_assoc]
  simp_rw [hinner]
  rw [sum_pair_eq_of_unordered (fun e =>
        ∑ i₂ : Fin d, ∑ j₂ : Fin d,
          (if i₂.val < j₂.val then boolToZ2 (quadBit d q₂ i₂ j₂) else 0) *
            if S = e ∪ {i₂, j₂} then (1 : ZMod 2) else 0) q₁ S]
  refine (Finset.sum_congr rfl fun u _ => by
    rw [sum_pair_eq_of_unordered (fun e₂ => if S = u ∪ e₂ then (1 : ZMod 2) else 0) q₂ S]).trans ?_
  let p1 : Finset (Fin d) := {a, b}; let p2 : Finset (Fin d) := {a, c}; let p3 : Finset (Fin d) := {b, c}
  let P3 : Finset (Finset (Fin d)) := {p1, p2, p3}
  have hsub : P3 ⊆ Finset.powersetCard 2 (Finset.univ : Finset (Fin d)) := by
    intro u hu
    simp only [P3, p1, p2, p3, Finset.mem_insert, Finset.mem_singleton] at hu
    rw [Finset.mem_powersetCard]
    rcases hu with rfl | rfl | rfl <;> exact ⟨Finset.subset_univ _, Finset.card_pair (by assumption)⟩
  have hmem_P3 : ∀ u ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin d)), u ⊆ S → u ∈ P3 := by
    intro u hu hu_sub
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hu).2
    have hx : x ∈ S := hu_sub (Finset.mem_insert_self x _)
    have hy : y ∈ S := hu_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hy
    simp only [P3, p1, p2, p3, Finset.mem_insert, Finset.mem_singleton]
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy | (left; rfl) | (right; left; rfl) | (right; right; rfl)
      | (left; exact Finset.pair_comm _ _) | (right; left; exact Finset.pair_comm _ _)
      | (right; right; exact Finset.pair_comm _ _)
  have hne12 : p1 ∉ ({p2, p3} : Finset (Finset (Fin d))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, p1, p2, p3]
    rintro (h | h)
    · have : b ∈ ({a, c} : Finset (Fin d)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      simp [hab.symm, hbc] at this
    · have : a ∈ ({b, c} : Finset (Fin d)) := h ▸ Finset.mem_insert_self a _
      simp [hab, hac] at this
  have hne23 : p2 ∉ ({p3} : Finset (Finset (Fin d))) := by
    simp only [Finset.mem_singleton, p2, p3]
    intro h
    have : a ∈ ({b, c} : Finset (Fin d)) := h ▸ Finset.mem_insert_self a _
    simp [hab, hac] at this
  rw [← Finset.sum_subset hsub]
  · have hinner_sub : ∀ u ∈ P3,
        (∑ v ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin d)),
          (∑ i : Fin d, ∑ j : Fin d,
            if i.val < j.val ∧ ({i, j} : Finset (Fin d)) = v then boolToZ2 (quadBit d q₂ i j) else 0) *
          if S = u ∪ v then (1 : ZMod 2) else 0) =
        (∑ v ∈ P3,
          (∑ i : Fin d, ∑ j : Fin d,
            if i.val < j.val ∧ ({i, j} : Finset (Fin d)) = v then boolToZ2 (quadBit d q₂ i j) else 0) *
          if S = u ∪ v then (1 : ZMod 2) else 0) := by
      intro u _
      rw [← Finset.sum_subset hsub]
      intro v hv hv_not
      have hne : S ≠ u ∪ v := fun heq => hv_not (hmem_P3 v hv (heq.symm ▸ Finset.subset_union_right))
      rw [ite_eq_right hne, mul_zero]
    rw [Finset.sum_congr rfl fun u hu => by rw [hinner_sub u hu]]
    have hval : ∀ (q : ℕ) (p₁ p₂ : Fin d), p₁ ≠ p₂ →
        (∑ i : Fin d, ∑ j : Fin d,
          if i.val < j.val ∧ ({i, j} : Finset (Fin d)) = {p₁, p₂} then boolToZ2 (quadBit d q i j) else 0) =
        boolToZ2 (quadBit d q p₁ p₂) := fun q p₁ p₂ hp =>
      sum_lt_indicator (fun i j => boolToZ2 (quadBit d q i j))
        (fun i j => by rw [quadBit_symm]) (fun i => by rw [quadBit_diag]; rfl) p₁ p₂ hp
    have hu11 : S ≠ p1 ∪ p1 := by
      intro h; have : c ∈ p1 ∪ p1 := h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
      simp [p1, hac.symm, hbc.symm] at this
    have hu22 : S ≠ p2 ∪ p2 := by
      intro h; have : b ∈ p2 ∪ p2 := h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
      simp [p2, hab.symm, hbc] at this
    have hu33 : S ≠ p3 ∪ p3 := by
      intro h; have : a ∈ p3 ∪ p3 := h ▸ Finset.mem_insert_self a _
      simp [p3, hab, hac] at this
    have hu12 : S = p1 ∪ p2 := by ext z; simp [S, p1, p2]
    have hu13 : S = p1 ∪ p3 := by ext z; simp [S, p1, p3]
    have hu21 : S = p2 ∪ p1 := by rw [Finset.union_comm, ← hu12]
    have hu23 : S = p2 ∪ p3 := by ext z; simp [S, p2, p3]; tauto
    have hu31 : S = p3 ∪ p1 := by rw [Finset.union_comm, ← hu13]
    have hu32 : S = p3 ∪ p2 := by rw [Finset.union_comm, ← hu23]
    simp only [P3, Finset.sum_insert hne12, Finset.sum_insert hne23, Finset.sum_singleton]
    rw [ite_eq_right hu11, ite_eq_right hu22, ite_eq_right hu33, ite_eq_left hu12, ite_eq_left hu13, ite_eq_left hu21, ite_eq_left hu23,
        ite_eq_left hu31, ite_eq_left hu32]
    simp only [mul_zero, mul_one, zero_add, add_zero, p1, p2, p3,
      hval q₁ a b hab, hval q₁ a c hac, hval q₁ b c hbc,
      hval q₂ a b hab, hval q₂ a c hac, hval q₂ b c hbc, deg3QQBit, boolToZ2_xor, boolToZ2_and]
    ring
  · intro u hu hu_not
    have hz : (∑ v ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin d)),
        (∑ i : Fin d, ∑ j : Fin d,
          if i.val < j.val ∧ ({i, j} : Finset (Fin d)) = v then boolToZ2 (quadBit d q₂ i j) else 0) *
        if S = u ∪ v then (1 : ZMod 2) else 0) = 0 :=
      Finset.sum_eq_zero fun v _ => by
        have hne : S ≠ u ∪ v := fun heq => hu_not (hmem_P3 u hu (heq.symm ▸ Finset.subset_union_left))
        rw [ite_eq_right hne, mul_zero]
    rw [hz, mul_zero]

theorem anfCoeffAt_pair_quadFunOfMask_mul {d q₁ q₂ : ℕ} {a b : Fin d} (hab : a ≠ b) :
    anfCoeffAt ({a, b} : Finset (Fin d)) (quadFunOfMask d q₁ * quadFunOfMask d q₂) =
      boolToZ2 (quadBit d q₁ a b && quadBit d q₂ a b) := by
  set S : Finset (Fin d) := {a, b}
  rw [quadFunOfMask_eq_sum_boolToZ2 d q₁, quadFunOfMask_eq_sum_boolToZ2 d q₂]
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, monomialEvalZ2_mul]
  rw [map_sum]; simp_rw [map_sum, map_smul, smul_eq_mul, anfCoeffAt_monomialEvalZ2_symm]
  have hinner : ∀ (i₁ j₁ : Fin d),
      (∑ i₂ : Fin d, ∑ j₂ : Fin d,
        ((if i₁.val < j₁.val then boolToZ2 (quadBit d q₁ i₁ j₁) else 0) *
         (if i₂.val < j₂.val then boolToZ2 (quadBit d q₂ i₂ j₂) else 0)) *
        if S = ({i₁, j₁} : Finset (Fin d)) ∪ {i₂, j₂} then (1 : ZMod 2) else 0) =
      (if i₁.val < j₁.val then boolToZ2 (quadBit d q₁ i₁ j₁) else 0) *
      (∑ i₂ : Fin d, ∑ j₂ : Fin d,
        (if i₂.val < j₂.val then boolToZ2 (quadBit d q₂ i₂ j₂) else 0) *
        if S = ({i₁, j₁} : Finset (Fin d)) ∪ {i₂, j₂} then (1 : ZMod 2) else 0) := fun i₁ j₁ => by
    simp_rw [Finset.mul_sum, mul_assoc]
  simp_rw [hinner]
  rw [sum_pair_eq_of_unordered (fun e =>
        ∑ i₂ : Fin d, ∑ j₂ : Fin d,
          (if i₂.val < j₂.val then boolToZ2 (quadBit d q₂ i₂ j₂) else 0) *
            if S = e ∪ {i₂, j₂} then (1 : ZMod 2) else 0) q₁ S]
  refine (Finset.sum_congr rfl fun u _ => by
    rw [sum_pair_eq_of_unordered (fun e₂ => if S = u ∪ e₂ then (1 : ZMod 2) else 0) q₂ S]).trans ?_
  have hS_mem : S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin d)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hab⟩
  have hval : ∀ (q : ℕ),
      (∑ i : Fin d, ∑ j : Fin d,
        if i.val < j.val ∧ ({i, j} : Finset (Fin d)) = S then boolToZ2 (quadBit d q i j) else 0) =
      boolToZ2 (quadBit d q a b) := fun q =>
    sum_lt_indicator (fun i j => boolToZ2 (quadBit d q i j))
      (fun i j => by rw [quadBit_symm]) (fun i => by rw [quadBit_diag]; rfl) a b hab
  have hu_eq : ∀ u ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin d)),
      ∀ v ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin d)),
      S = u ∪ v ↔ u = S ∧ v = S := by
    intro u hu v hv
    have hu2 := (Finset.mem_powersetCard.mp hu).2
    have hv2 := (Finset.mem_powersetCard.mp hv).2
    have hS2 : S.card = 2 := Finset.card_pair hab
    constructor
    · intro h
      exact ⟨Finset.eq_of_subset_of_card_le (h ▸ Finset.subset_union_left) (by omega),
             Finset.eq_of_subset_of_card_le (h ▸ Finset.subset_union_right) (by omega)⟩
    · rintro ⟨rfl, rfl⟩; simp
  rw [Finset.sum_eq_single S]
  · rw [Finset.sum_eq_single S]
    · rw [hval q₁, hval q₂, Finset.union_idempotent, ite_eq_left rfl, mul_one, boolToZ2_and]
    · intro v hv hne; rw [ite_eq_right (fun h => hne ((hu_eq S hS_mem v hv).mp h).2), mul_zero]
    · intro hm; exact absurd hS_mem hm
  · intro u hu hne
    have hz : (∑ v ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin d)),
        (∑ i : Fin d, ∑ j : Fin d,
          if i.val < j.val ∧ ({i, j} : Finset (Fin d)) = v then boolToZ2 (quadBit d q₂ i j) else 0) *
        if S = u ∪ v then (1 : ZMod 2) else 0) = 0 :=
      Finset.sum_eq_zero fun v hv => by
        rw [ite_eq_right (fun h => hne ((hu_eq u hu v hv).mp h).1), mul_zero]
    rw [hz, mul_zero]
  · intro hm; exact absurd hS_mem hm

theorem anfCoeffAt_pair_quadFunOfMask_mul_linForm {d q w : ℕ} {a b : Fin d} (hab : a ≠ b) :
    anfCoeffAt ({a, b} : Finset (Fin d)) (quadFunOfMask d q * linForm (maskOfNat d w)) =
      boolToZ2 (quadBit d q a b && xor (w.testBit a.val) (w.testBit b.val)) := by
  set S : Finset (Fin d) := {a, b}
  rw [quadFunOfMask_eq_sum_boolToZ2 d q, linForm_eq_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, monomialEvalZ2_mul]
  rw [map_sum]; simp_rw [map_sum, map_smul, smul_eq_mul, anfCoeffAt_monomialEvalZ2_symm]
  have hinner : ∀ (i j : Fin d),
      (∑ k : Fin d,
        ((if i.val < j.val then boolToZ2 (quadBit d q i j) else 0) * maskOfNat d w k) *
        if S = ({i, j} : Finset (Fin d)) ∪ {k} then (1 : ZMod 2) else 0) =
      (if i.val < j.val then boolToZ2 (quadBit d q i j) else 0) *
      (∑ k : Fin d, maskOfNat d w k *
        if S = ({i, j} : Finset (Fin d)) ∪ {k} then (1 : ZMod 2) else 0) := fun i j => by
    simp_rw [Finset.mul_sum, mul_assoc]
  simp_rw [hinner]
  rw [sum_pair_eq_of_unordered (fun e =>
        ∑ k : Fin d, maskOfNat d w k * if S = e ∪ {k} then (1 : ZMod 2) else 0) q S]
  have hS_mem : S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin d)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hab⟩
  have hval :
      (∑ i : Fin d, ∑ j : Fin d,
        if i.val < j.val ∧ ({i, j} : Finset (Fin d)) = S then boolToZ2 (quadBit d q i j) else 0) =
      boolToZ2 (quadBit d q a b) :=
    sum_lt_indicator (fun i j => boolToZ2 (quadBit d q i j))
      (fun i j => by rw [quadBit_symm]) (fun i => by rw [quadBit_diag]; rfl) a b hab
  rw [Finset.sum_eq_single S]
  · rw [hval, Finset.sum_eq_add a b hab]
    · have ha : S = S ∪ {a} := by ext z; simp [S]
      have hb : S = S ∪ {b} := by ext z; simp [S]
      rw [ite_eq_left ha, ite_eq_left hb]
      simp only [mul_one, maskOfNat, boolToZ2_and, boolToZ2_xor]
    · rintro k _ ⟨hka, hkb⟩
      have hne : S ≠ S ∪ {k} := by
        intro h
        have hk : k ∈ S := h.symm ▸ Finset.mem_union_right _ (Finset.mem_singleton_self k)
        simp [S, hka, hkb] at hk
      rw [ite_eq_right hne, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro u hu hne
    have hz : (∑ k : Fin d, maskOfNat d w k * if S = u ∪ {k} then (1 : ZMod 2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hu2 := (Finset.mem_powersetCard.mp hu).2
      have hS2 : S.card = 2 := Finset.card_pair hab
      have hnot : S ≠ u ∪ {k} := fun h =>
        hne (Finset.eq_of_subset_of_card_le (h ▸ Finset.subset_union_left) (by omega))
      rw [ite_eq_right hnot, mul_zero]
    rw [hz, mul_zero]
  · intro hm; exact absurd hS_mem hm

theorem anfCoeffAt_pair_linForm_mul_linForm {d u v : ℕ} {a b : Fin d} (hab : a ≠ b) :
    anfCoeffAt ({a, b} : Finset (Fin d)) (linForm (maskOfNat d u) * linForm (maskOfNat d v)) =
      boolToZ2 (quadBit d (wedgeQMask d u v) a b) := by
  rw [linForm_mul_linForm_eq_quadFunOfMask_add, map_add, anfCoeffAt_pair_quadFunOfMask hab]
  have h0 : anfCoeffAt ({a, b} : Finset (Fin d)) (linForm (maskOfNat d (u &&& v))) = 0 :=
    anfCoeffAt_eq_zero_of_mem_polySubspace (by rw [Finset.card_pair hab]; omega)
      (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
  rw [h0, add_zero]

/-- Pure-quadratic Boolean map `𝔽₂^d → 𝔽₂^{r₁}` given by basis masks `qms : Fin r₁ → ℕ`. -/
def quadMapOfMasks {d r₁ : ℕ} (qms : Fin r₁ → ℕ) (x : Fin d → Bool) (r : Fin r₁) : Bool :=
  f2ToBool (quadFunOfMask d (qms r)) x

/-- XOR-combination of pure-quadratic basis masks `qms : Fin r₁ → ℕ` selected by bitmask `m : ℕ`. -/
def qCombMask {r₁ : ℕ} (qms : Fin r₁ → ℕ) (m : ℕ) : ℕ :=
  (List.finRange r₁).foldl (fun acc r => if m.testBit r.val then acc ^^^ qms r else acc) 0

theorem qCombMask_zero {r₁ : ℕ} (qms : Fin r₁ → ℕ) : qCombMask qms 0 = 0 := by
  unfold qCombMask
  have h : ∀ (l : List (Fin r₁)), l.foldl (fun acc r => if (0 : ℕ).testBit r.val then acc ^^^ qms r else acc) 0 = 0 := by
    intro l; induction l with | nil => rfl | cons _ _ ih => simp
  exact h _

theorem qCombMask_xor {r₁ : ℕ} (qms : Fin r₁ → ℕ) (m₁ m₂ : ℕ) :
    qCombMask qms (m₁ ^^^ m₂) = qCombMask qms m₁ ^^^ qCombMask qms m₂ := by
  unfold qCombMask
  have h : ∀ (l : List (Fin r₁)) (a b : ℕ),
      l.foldl (fun acc r => if (m₁ ^^^ m₂).testBit r.val then acc ^^^ qms r else acc) (a ^^^ b) =
      l.foldl (fun acc r => if m₁.testBit r.val then acc ^^^ qms r else acc) a ^^^
      l.foldl (fun acc r => if m₂.testBit r.val then acc ^^^ qms r else acc) b := by
    intro l; induction l with
    | nil => intro a b; rfl
    | cons r rs ih =>
        intro a b
        rw [List.foldl_cons, List.foldl_cons, List.foldl_cons]
        have hstep :
            (if (m₁ ^^^ m₂).testBit r.val then (a ^^^ b) ^^^ qms r else a ^^^ b) =
            (if m₁.testBit r.val then a ^^^ qms r else a) ^^^
            (if m₂.testBit r.val then b ^^^ qms r else b) := by
          rw [Nat.testBit_xor]
          have hbool : ∀ x y z : Bool, xor (xor x y) z = xor x (xor y z) := by decide
          have hbool2 : ∀ x y z : Bool, xor (xor x y) z = xor (xor x z) y := by decide
          have hbool3 : ∀ x y z : Bool, xor x y = xor (xor x z) (xor y z) := by decide
          cases m₁.testBit r.val <;> cases m₂.testBit r.val
          · simp
          · apply Nat.eq_of_testBit_eq; intro t; simp only [Bool.false_xor, ↓reduceIte, Bool.false_eq_true, Nat.testBit_xor]
            exact hbool (a.testBit t) (b.testBit t) ((qms r).testBit t)
          · apply Nat.eq_of_testBit_eq; intro t; simp only [Bool.true_xor, Bool.not_false, ↓reduceIte, Bool.false_eq_true, Nat.testBit_xor]
            exact hbool2 (a.testBit t) (b.testBit t) ((qms r).testBit t)
          · apply Nat.eq_of_testBit_eq; intro t; simp only [Bool.true_xor, Bool.not_true, ↓reduceIte, Bool.false_eq_true, Nat.testBit_xor]
            exact hbool3 (a.testBit t) (b.testBit t) ((qms r).testBit t)
        rw [hstep, ih]
  simpa using h (List.finRange r₁) 0 0

theorem qCombMask_single {r₁ : ℕ} (qms : Fin r₁ → ℕ) (r₀ : Fin r₁) :
    qCombMask qms (1 <<< r₀.val) = qms r₀ := by
  unfold qCombMask
  have hfold : ∀ (l : List (Fin r₁)) (init : ℕ), l.Nodup →
      l.foldl (fun acc r => if (1 <<< r₀.val).testBit r.val then acc ^^^ qms r else acc) init =
      if r₀ ∈ l then init ^^^ qms r₀ else init := by
    intro l; induction l with
    | nil => intro init _; simp
    | cons r rs ih =>
        intro init hnd
        rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2]
        by_cases hr : r = r₀
        · subst hr
          have h1 : (1 <<< r.val).testBit r.val = true := by rw [testBit_one_shiftLeft_base]; simp
          simp [h1, hnd.1]
        · have hne : r₀.val ≠ r.val := fun h => hr (Fin.ext h.symm)
          have h1 : (1 <<< r₀.val).testBit r.val = false := by rw [testBit_one_shiftLeft_base]; simp [hne]
          simp [h1, Ne.symm hr]
  rw [hfold (List.finRange r₁) 0 (List.nodup_finRange r₁)]
  simp [List.mem_finRange]

theorem quadFunOfMask_qCombMask {d r₁ : ℕ} (qms : Fin r₁ → ℕ) (m : Fin r₁ → ZMod 2) :
    quadFunOfMask d (qCombMask qms (natOfMask m)) =
      ∑ r : Fin r₁, m r • quadFunOfMask d (qms r) := by
  have hfold : ∀ (l : List (Fin r₁)) (init : ℕ), l.Nodup →
      quadFunOfMask d (l.foldl (fun acc r => if (natOfMask m).testBit r.val then acc ^^^ qms r else acc) init) =
      quadFunOfMask d init + ∑ r ∈ l.toFinset, m r • quadFunOfMask d (qms r) := by
    intro l; induction l with
    | nil => intro init _; simp
    | cons r rs ih =>
        intro init hnd
        rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2, List.toFinset_cons,
            Finset.sum_insert (by simpa using hnd.1)]
        have hbit : (natOfMask m).testBit r.val = decide (m r = 1) := testBit_natOfMask m r
        rw [hbit]
        rcases z2_eq_0_or_1 (m r) with h0 | h1
        · simp [h0]
        · simp [h1, quadFunOfMask_xor]; abel
  have h := hfold (List.finRange r₁) 0 (List.nodup_finRange r₁)
  rw [quadFunOfMask_zero, zero_add] at h
  have hfin : (List.finRange r₁).toFinset = Finset.univ := by
    ext r; simp
  simpa [qCombMask, hfin] using h

theorem quadFunOfMask_qCombMask_mem_ambient {d r₁ : ℕ} (qms : Fin r₁ → ℕ) (m : ℕ) :
    quadFunOfMask d (qCombMask qms m) ∈ ambientSubspace (quadMapOfMasks (d := d) qms) := by
  have h1 : qCombMask qms m = qCombMask qms (natOfMask (maskOfNat r₁ m)) := by
    unfold qCombMask
    congr 1; funext acc r
    rw [testBit_natOfMask]
    have hdec : decide (maskOfNat r₁ m r = 1) = m.testBit r.val := by
      unfold maskOfNat; cases m.testBit r.val <;> decide
    rw [hdec]
  rw [h1, quadFunOfMask_qCombMask]
  refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
  apply Submodule.mem_sup_right
  apply Submodule.subset_span
  refine ⟨r, ?_⟩
  change boolFunToZ2 (f2ToBool (quadFunOfMask d (qms r))) = quadFunOfMask d (qms r)
  exact boolFunToZ2_f2ToBool _

theorem ambientSubspace_quadMapOfMasks_le_polySubspace {d r₁ : ℕ} (qms : Fin r₁ → ℕ) :
    ambientSubspace (quadMapOfMasks (d := d) qms) ≤ polySubspace d 2 := by
  apply sup_le (affineSubspace_le_polySubspace (by omega))
  apply Submodule.span_le.mpr
  rintro _ ⟨r, rfl⟩
  change boolFunToZ2 (f2ToBool (quadFunOfMask d (qms r))) ∈ polySubspace d 2
  rw [boolFunToZ2_f2ToBool]
  exact quadFunOfMask_mem_polySubspace d (qms r)

theorem ambientSubspace_quadMapOfMasks_decomp {d r₁ : ℕ} {qms : Fin r₁ → ℕ} {f : F2Fun d}
    (hf : f ∈ ambientSubspace (quadMapOfMasks (d := d) qms)) :
    ∃ (m : Fin r₁ → ZMod 2) (a : F2Fun d),
      a ∈ affineSubspace d ∧ f = quadFunOfMask d (qCombMask qms (natOfMask m)) + a := by
  rcases Submodule.mem_sup.mp hf with ⟨a, ha, q, hq, rfl⟩
  have hq' : ∃ m : Fin r₁ → ZMod 2, q = quadFunOfMask d (qCombMask qms (natOfMask m)) := by
    refine Submodule.span_induction
      (p := fun v _ => ∃ m : Fin r₁ → ZMod 2, v = quadFunOfMask d (qCombMask qms (natOfMask m)))
      ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨r, rfl⟩
      refine ⟨Pi.single r 1, ?_⟩
      change boolFunToZ2 (f2ToBool (quadFunOfMask d (qms r))) = _
      rw [boolFunToZ2_f2ToBool, quadFunOfMask_qCombMask, Finset.sum_eq_single r]
      · simp
      · intro s _ hs; simp [Pi.single_eq_of_ne hs]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · exact ⟨0, by rw [quadFunOfMask_qCombMask]; simp⟩
    · rintro _ _ _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
      refine ⟨m₁ + m₂, ?_⟩
      rw [quadFunOfMask_qCombMask, quadFunOfMask_qCombMask, quadFunOfMask_qCombMask,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by rw [Pi.add_apply, add_smul]
    · rintro c _ _ ⟨m, rfl⟩
      refine ⟨c • m, ?_⟩
      rw [quadFunOfMask_qCombMask, quadFunOfMask_qCombMask, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => by rw [Pi.smul_apply, smul_assoc]
  obtain ⟨m, rfl⟩ := hq'
  exact ⟨m, a, ha, add_comm a _⟩

/-! ### 1.2 Hyperplane Restriction Bridge from `polyMulF2Asym` to `quadMapOfMasks` -/

/-- Original coordinate `k : Fin (d + 1)` expressed as a linear bitmask on `Fin d` under
`hyperplaneParam h p false`. -/
def origLinMask {d : ℕ} (h : Fin (d + 1) → Bool) (p : Fin (d + 1)) (k : Fin (d + 1)) : ℕ :=
  (List.finRange d).foldl (fun acc j =>
    let bit := if k = p then h (p.succAbove j) else decide (k = p.succAbove j)
    if bit then acc ^^^ (1 <<< j.val) else acc) 0

theorem testBit_origLinMask {d : ℕ} (h : Fin (d + 1) → Bool) (p k : Fin (d + 1)) (j : Fin d) :
    (origLinMask h p k).testBit j.val =
      if k = p then h (p.succAbove j) else decide (k = p.succAbove j) := by
  unfold origLinMask
  have hfold : ∀ (l : List (Fin d)) (init : ℕ), l.Nodup →
      (l.foldl (fun acc r =>
        let bit := if k = p then h (p.succAbove r) else decide (k = p.succAbove r)
        if bit then acc ^^^ (1 <<< r.val) else acc) init).testBit j.val =
      xor (init.testBit j.val)
        (decide (j ∈ l) && (if k = p then h (p.succAbove j) else decide (k = p.succAbove j))) := by
    intro l; induction l with
    | nil => intro init _; simp
    | cons r rs ih =>
        intro init hnd
        rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2]
        have h1 : ∀ (a : ℕ) (b : Bool),
            (if b then a ^^^ (1 <<< r.val) else a).testBit j.val =
            xor (a.testBit j.val) (b && decide (r.val = j.val)) := fun a b => by
          cases b
          · simp
          · simp only [↓reduceIte, Bool.true_and, Nat.testBit_xor, testBit_one_shiftLeft_base]
        rw [h1]
        by_cases hr : r = j
        · subst hr; simp [hnd.1]
        · have hne : r.val ≠ j.val := fun he => hr (Fin.ext he)
          simp [hne, Ne.symm hr]
  rw [hfold (List.finRange d) 0 (List.nodup_finRange d)]
  simp [List.mem_finRange]

theorem hyperplaneParam_coord_eq_linForm {d : ℕ} (h : Fin (d + 1) → Bool) (p k : Fin (d + 1))
    (y : Fin d → Bool) :
    boolToZ2 (hyperplaneParam h p false y k) = linForm (maskOfNat d (origLinMask h p k)) y := by
  refine Fin.succAboveCases p ?_ ?_ k
  · simp only [hyperplaneParam, Fin.insertNth_apply_same, boolToZ2_z2ToBool, linForm, maskOfNat,
      testBit_origLinMask, ↓reduceIte]
    simp [boolToZ2]
  · intro j₀
    have hne : p.succAbove j₀ ≠ p := Fin.succAbove_ne p j₀
    simp only [hyperplaneParam, Fin.insertNth_apply_succAbove, linForm, maskOfNat,
      testBit_origLinMask, hne, ↓reduceIte]
    rw [Finset.sum_eq_single j₀]
    · simp [boolToZ2]
    · intro j _ hjj
      have hne' : p.succAbove j₀ ≠ p.succAbove j := fun he => hjj (Fin.succAbove_right_injective he).symm
      simp [hne', boolToZ2]
    · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Clean `d + 1 = na + nb` form of pure-quadratic restriction of `polyMulF2Asym na nb` to
`hyperplaneParam h p false`. -/
def restrictMulOutMask' {d : ℕ} (na nb : ℕ) (hd : d + 1 = na + nb)
    (h : Fin (d + 1) → Bool) (p : Fin (d + 1)) (r : Fin (na + nb - 1)) : ℕ :=
  (List.finRange na).foldl (fun acc i =>
    (List.finRange nb).foldl (fun acc2 j =>
      if i.val + j.val = r.val then
        acc2 ^^^ wedgeQMask d
          (origLinMask h p (Fin.cast hd.symm (Fin.castAdd nb i)))
          (origLinMask h p (Fin.cast hd.symm (Fin.natAdd na j)))
      else acc2) acc) 0

theorem polyMulF2Asym_hyperplane_sub_quadFun_mem_affine {d : ℕ} (na nb : ℕ) (hd : d + 1 = na + nb)
    (h : Fin (d + 1) → Bool) (p : Fin (d + 1)) (r : Fin (na + nb - 1)) :
    boolFunToZ2 (fun y : Fin d → Bool =>
      polyMulF2Asym na nb (fun k => hyperplaneParam h p false y (Fin.cast hd.symm k)) r) +
      quadFunOfMask d (restrictMulOutMask' na nb hd h p r) ∈ affineSubspace d := by
  have hquad_eq : quadFunOfMask d (restrictMulOutMask' na nb hd h p r) =
      ∑ i : Fin na, ∑ j : Fin nb,
        if i.val + j.val = r.val then
          quadFunOfMask d (wedgeQMask d
            (origLinMask h p (Fin.cast hd.symm (Fin.castAdd nb i)))
            (origLinMask h p (Fin.cast hd.symm (Fin.natAdd na j))))
        else 0 := by
    unfold restrictMulOutMask'
    have hfold_j : ∀ (i : Fin na) (l : List (Fin nb)) (init : ℕ), l.Nodup →
        quadFunOfMask d (l.foldl (fun acc2 j =>
          if i.val + j.val = r.val then
            acc2 ^^^ wedgeQMask d
              (origLinMask h p (Fin.cast hd.symm (Fin.castAdd nb i)))
              (origLinMask h p (Fin.cast hd.symm (Fin.natAdd na j)))
          else acc2) init) =
        quadFunOfMask d init + ∑ j ∈ l.toFinset,
          if i.val + j.val = r.val then
            quadFunOfMask d (wedgeQMask d
              (origLinMask h p (Fin.cast hd.symm (Fin.castAdd nb i)))
              (origLinMask h p (Fin.cast hd.symm (Fin.natAdd na j))))
          else 0 := by
      intro i l; induction l with
      | nil => intro init _; simp
      | cons j js ih =>
          intro init hnd
          rw [List.nodup_cons] at hnd
          rw [List.foldl_cons, ih _ hnd.2, List.toFinset_cons,
              Finset.sum_insert (by simpa using hnd.1)]
          by_cases hij : i.val + j.val = r.val
          · simp only [hij, ↓reduceIte, quadFunOfMask_xor]; abel
          · simp [hij]
    have hfold_i : ∀ (l : List (Fin na)) (init : ℕ), l.Nodup →
        quadFunOfMask d (l.foldl (fun acc i =>
          (List.finRange nb).foldl (fun acc2 j =>
            if i.val + j.val = r.val then
              acc2 ^^^ wedgeQMask d
                (origLinMask h p (Fin.cast hd.symm (Fin.castAdd nb i)))
                (origLinMask h p (Fin.cast hd.symm (Fin.natAdd na j)))
            else acc2) acc) init) =
        quadFunOfMask d init + ∑ i ∈ l.toFinset, ∑ j : Fin nb,
          if i.val + j.val = r.val then
            quadFunOfMask d (wedgeQMask d
              (origLinMask h p (Fin.cast hd.symm (Fin.castAdd nb i)))
              (origLinMask h p (Fin.cast hd.symm (Fin.natAdd na j))))
          else 0 := by
      intro l; induction l with
      | nil => intro init _; simp
      | cons i is ih =>
          intro init hnd
          rw [List.nodup_cons] at hnd
          rw [List.foldl_cons, ih _ hnd.2, hfold_j i _ _ (List.nodup_finRange nb),
              List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1)]
          have hfinb : (List.finRange nb).toFinset = Finset.univ := by ext j; simp
          rw [hfinb]; abel
    rw [hfold_i (List.finRange na) 0 (List.nodup_finRange na), quadFunOfMask_zero, zero_add]
    have hfina : (List.finRange na).toFinset = Finset.univ := by ext i; simp
    rw [hfina]
  have hfun_eq :
      boolFunToZ2 (fun y : Fin d → Bool =>
        polyMulF2Asym na nb (fun k => hyperplaneParam h p false y (Fin.cast hd.symm k)) r) +
      quadFunOfMask d (restrictMulOutMask' na nb hd h p r) =
      ∑ i : Fin na, ∑ j : Fin nb,
        if i.val + j.val = r.val then
          linForm (maskOfNat d (origLinMask h p (Fin.cast hd.symm (Fin.castAdd nb i)) &&&
            origLinMask h p (Fin.cast hd.symm (Fin.natAdd na j))))
        else 0 := by
    rw [hquad_eq]
    funext y
    simp only [Pi.add_apply, boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool, Finset.sum_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i.val + j.val = r.val
    · simp only [hij, ↓reduceIte, hyperplaneParam_coord_eq_linForm]
      have hprod := congrFun (linForm_mul_linForm_eq_quadFunOfMask_add d
        (origLinMask h p (Fin.cast hd.symm (Fin.castAdd nb i)))
        (origLinMask h p (Fin.cast hd.symm (Fin.natAdd na j)))) y
      simp only [Pi.mul_apply, Pi.add_apply] at hprod
      rw [hprod]
      have h2 := z2_add_self (quadFunOfMask d (wedgeQMask d
        (origLinMask h p (Fin.cast hd.symm (Fin.castAdd nb i)))
        (origLinMask h p (Fin.cast hd.symm (Fin.natAdd na j)))) y)
      calc _ = linForm (maskOfNat d (origLinMask h p (Fin.cast hd.symm (Fin.castAdd nb i)) &&&
              origLinMask h p (Fin.cast hd.symm (Fin.natAdd na j)))) y +
            (quadFunOfMask d (wedgeQMask d
              (origLinMask h p (Fin.cast hd.symm (Fin.castAdd nb i)))
              (origLinMask h p (Fin.cast hd.symm (Fin.natAdd na j)))) y +
             quadFunOfMask d (wedgeQMask d
              (origLinMask h p (Fin.cast hd.symm (Fin.castAdd nb i)))
              (origLinMask h p (Fin.cast hd.symm (Fin.natAdd na j)))) y) := by ring
        _ = _ := by rw [h2, add_zero]
    · simp [hij]
  rw [hfun_eq]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  split_ifs
  · exact linForm_mem_affineSubspace _
  · exact Submodule.zero_mem _

/-- **Hyperplane Restriction Bridge (`ambientSubspace_hyperplane_eq_quadMapOfMasks`):**
If `qms : Fin r₁ → ℕ` and `restrictMulOutMask' na nb hd h p` mutually span each other via
bitmask linear combinations `fwd` and `bwd` (checked by `decide +kernel`!), then restricting
`polyMulF2Asym na nb` to `hyperplaneParam h p false` has the **EXACT SAME** `ambientSubspace`
as `quadMapOfMasks qms`! -/
theorem ambientSubspace_hyperplane_eq_quadMapOfMasks {d r₁ : ℕ} (na nb : ℕ) (hd : d + 1 = na + nb)
    (h : Fin (d + 1) → Bool) (p : Fin (d + 1))
    (qms : Fin r₁ → ℕ)
    (fwd : Fin (na + nb - 1) → ℕ) (bwd : Fin r₁ → ℕ)
    (hfwd : ∀ r : Fin (na + nb - 1), restrictMulOutMask' na nb hd h p r = qCombMask qms (fwd r))
    (hbwd : ∀ k : Fin r₁, qms k = qCombMask (restrictMulOutMask' na nb hd h p) (bwd k)) :
    ambientSubspace (fun y : Fin d → Bool =>
      polyMulF2Asym na nb (fun k => hyperplaneParam h p false y (Fin.cast hd.symm k))) =
    ambientSubspace (quadMapOfMasks (d := d) qms) := by
  let Fh : (Fin d → Bool) → Fin (na + nb - 1) → Bool := fun y =>
    polyMulF2Asym na nb (fun k => hyperplaneParam h p false y (Fin.cast hd.symm k))
  have hdiff := polyMulF2Asym_hyperplane_sub_quadFun_mem_affine na nb hd h p
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    have hq : quadFunOfMask d (restrictMulOutMask' na nb hd h p r) ∈
        ambientSubspace (quadMapOfMasks (d := d) qms) := by
      rw [hfwd r]; exact quadFunOfMask_qCombMask_mem_ambient qms (fwd r)
    have hsum : boolFunToZ2 (fun y => Fh y r) =
        (boolFunToZ2 (fun y => Fh y r) + quadFunOfMask d (restrictMulOutMask' na nb hd h p r)) +
        quadFunOfMask d (restrictMulOutMask' na nb hd h p r) := by
      rw [add_assoc, f2fun_add_self, add_zero]
    change boolFunToZ2 (fun y => Fh y r) ∈ _
    rw [hsum]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hdiff r)) hq
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change boolFunToZ2 (f2ToBool (quadFunOfMask d (qms k))) ∈ ambientSubspace Fh
    rw [boolFunToZ2_f2ToBool, hbwd k]
    have h1 : qCombMask (restrictMulOutMask' na nb hd h p) (bwd k) =
        qCombMask (restrictMulOutMask' na nb hd h p) (natOfMask (maskOfNat (na + nb - 1) (bwd k))) := by
      unfold qCombMask; congr 1; funext acc r
      rw [testBit_natOfMask]
      have hdec : decide (maskOfNat (na + nb - 1) (bwd k) r = 1) = (bwd k).testBit r.val := by
        unfold maskOfNat; cases (bwd k).testBit r.val <;> decide
      rw [hdec]
    rw [h1, quadFunOfMask_qCombMask]
    refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
    have hsum : quadFunOfMask d (restrictMulOutMask' na nb hd h p r) =
        (boolFunToZ2 (fun y => Fh y r) + quadFunOfMask d (restrictMulOutMask' na nb hd h p r)) +
        boolFunToZ2 (fun y => Fh y r) := by
      funext y; simp only [Pi.add_apply]
      have h2 := z2_add_self (boolFunToZ2 (fun y => Fh y r) y)
      calc _ = quadFunOfMask d (restrictMulOutMask' na nb hd h p r) y +
            (boolFunToZ2 (fun y => Fh y r) y + boolFunToZ2 (fun y => Fh y r) y) := by rw [h2, add_zero]
        _ = _ := by ring
    rw [hsum]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hdiff r))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨r, rfl⟩))

/-- Direct `Fin (na + nb)` version of `ambientSubspace_hyperplane_eq_quadMapOfMasks` for
`Mul_{na,nb}` self-identities (`ambientSubspace (polyMulF2Asym na nb) = ambientSubspace (quadMapOfMasks qms)`). -/
def mulPureQuadMask (na nb : ℕ) (r : Fin (na + nb - 1)) : ℕ :=
  (List.finRange na).foldl (fun acc i =>
    (List.finRange nb).foldl (fun acc2 j =>
      if i.val + j.val = r.val then
        acc2 ^^^ (1 <<< pairIdx (na + nb) i.val (na + j.val))
      else acc2) acc) 0

theorem ambientSubspace_polyMulF2Asym_eq_quadMapOfMasks (na nb : ℕ) :
    ambientSubspace (polyMulF2Asym na nb) =
      ambientSubspace (quadMapOfMasks (d := na + nb) (mulPureQuadMask na nb)) := by
  have hfun : ∀ r : Fin (na + nb - 1),
      boolFunToZ2 (fun x => polyMulF2Asym na nb x r) = quadFunOfMask (na + nb) (mulPureQuadMask na nb r) := by
    intro r
    have hfold_j : ∀ (i : Fin na) (l : List (Fin nb)) (init : ℕ), l.Nodup →
        quadFunOfMask (na + nb) (l.foldl (fun acc2 j =>
          if i.val + j.val = r.val then
            acc2 ^^^ (1 <<< pairIdx (na + nb) i.val (na + j.val))
          else acc2) init) =
        quadFunOfMask (na + nb) init + ∑ j ∈ l.toFinset,
          if i.val + j.val = r.val then
            monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j} : Finset (Fin (na + nb)))
          else 0 := by
      intro i l; induction l with
      | nil => intro init _; simp
      | cons j js ih =>
          intro init hnd
          rw [List.nodup_cons] at hnd
          rw [List.foldl_cons, ih _ hnd.2, List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1)]
          by_cases hij : i.val + j.val = r.val
          · simp only [hij, ↓reduceIte, quadFunOfMask_xor]
            have hsingle : quadFunOfMask (na + nb) (1 <<< pairIdx (na + nb) i.val (na + j.val)) =
                monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j} : Finset (Fin (na + nb))) := by
              unfold quadFunOfMask
              rw [Finset.sum_eq_single (Fin.castAdd nb i)]
              · rw [Finset.sum_eq_single (Fin.natAdd na j)]
                · have hlt : (Fin.castAdd nb i).val < (Fin.natAdd na j).val := by
                    simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
                  have hb : (1 <<< pairIdx (na + nb) i.val (na + j.val)).testBit
                      (pairIdx (na + nb) (Fin.castAdd nb i).val (Fin.natAdd na j).val) = true := by
                    rw [testBit_one_shiftLeft_base]; simp only [Fin.val_castAdd, Fin.val_natAdd, decide_true]
                  rw [ite_eq_left ⟨hlt, hb⟩]
                · intro q _ hq
                  by_cases hlt : (Fin.castAdd nb i).val < q.val
                  · have hne : pairIdx (na + nb) i.val (na + j.val) ≠ pairIdx (na + nb) (Fin.castAdd nb i).val q.val := by
                      intro he
                      have h2 := pairIdx_inj (by omega) (by omega) hlt q.isLt he
                      exact hq (Fin.ext (by simp only [Fin.val_natAdd]; exact h2.2.symm))
                    have hbf : (1 <<< pairIdx (na + nb) i.val (na + j.val)).testBit
                        (pairIdx (na + nb) (Fin.castAdd nb i).val q.val) = false := by
                      rw [testBit_one_shiftLeft_base]; exact decide_eq_false hne
                    simp only [hbf, Bool.false_eq_true, and_false, ↓reduceIte]
                  · simp only [hlt, false_and, ↓reduceIte]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · intro p _ hp
                refine Finset.sum_eq_zero fun q _ => ?_
                by_cases hlt : p.val < q.val
                · have hne : pairIdx (na + nb) i.val (na + j.val) ≠ pairIdx (na + nb) p.val q.val := by
                    intro he
                    have h2 := pairIdx_inj (by omega) (by omega) hlt q.isLt he
                    exact hp (Fin.ext (by simp only [Fin.val_castAdd]; exact h2.1.symm))
                  have hbf : (1 <<< pairIdx (na + nb) i.val (na + j.val)).testBit
                      (pairIdx (na + nb) p.val q.val) = false := by
                    rw [testBit_one_shiftLeft_base]; exact decide_eq_false hne
                  simp only [hbf, Bool.false_eq_true, and_false, ↓reduceIte]
                · simp only [hlt, false_and, ↓reduceIte]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            rw [hsingle]; abel
          · simp [hij]
    have hfold_i : ∀ (l : List (Fin na)) (init : ℕ), l.Nodup →
        quadFunOfMask (na + nb) (l.foldl (fun acc i =>
          (List.finRange nb).foldl (fun acc2 j =>
            if i.val + j.val = r.val then
              acc2 ^^^ (1 <<< pairIdx (na + nb) i.val (na + j.val))
            else acc2) acc) init) =
        quadFunOfMask (na + nb) init + ∑ i ∈ l.toFinset, ∑ j : Fin nb,
          if i.val + j.val = r.val then
            monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j} : Finset (Fin (na + nb)))
          else 0 := by
      intro l; induction l with
      | nil => intro init _; simp
      | cons i is ih =>
          intro init hnd
          rw [List.nodup_cons] at hnd
          rw [List.foldl_cons, ih _ hnd.2, hfold_j i _ _ (List.nodup_finRange nb),
              List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1)]
          have hfinb : (List.finRange nb).toFinset = Finset.univ := by ext j; simp
          rw [hfinb]; abel
    have hq := hfold_i (List.finRange na) 0 (List.nodup_finRange na)
    rw [quadFunOfMask_zero, zero_add] at hq
    have hfina : (List.finRange na).toFinset = Finset.univ := by ext i; simp
    rw [hfina] at hq
    change _ = quadFunOfMask (na + nb) _
    rw [mulPureQuadMask, hq]
    funext x
    simp only [boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hne : Fin.castAdd nb i ≠ Fin.natAdd na j := fun he => by
      have := congrArg Fin.val he; simp at this; omega
    by_cases hij : i.val + j.val = r.val
    · simp [hij, monomialEvalZ2_pair hne]
    · simp [hij]
  unfold ambientSubspace
  congr 1; apply congrArg (Submodule.span (ZMod 2))
  ext f; constructor
  · rintro ⟨r, rfl⟩; refine ⟨r, ?_⟩
    change boolFunToZ2 (f2ToBool (quadFunOfMask (na + nb) (mulPureQuadMask na nb r))) =
      boolFunToZ2 (fun x => polyMulF2Asym na nb x r)
    rw [boolFunToZ2_f2ToBool, hfun r]
  · rintro ⟨r, rfl⟩; refine ⟨r, ?_⟩
    change boolFunToZ2 (fun x => polyMulF2Asym na nb x r) =
      boolFunToZ2 (f2ToBool (quadFunOfMask (na + nb) (mulPureQuadMask na nb r)))
    rw [boolFunToZ2_f2ToBool, hfun r]

/-! ## Section 2: 4×4 and 6×6 Pfaffian Soundness over `ZMod 2` -/

/-- 4×4 Pfaffian of an alternating `ZMod 2` matrix on 4 chosen indices. -/
def pf4Z2 {d : ℕ} (M : Matrix (Fin d) (Fin d) (ZMod 2)) (i0 i1 i2 i3 : Fin d) : ZMod 2 :=
  M i0 i1 * M i2 i3 + M i0 i2 * M i1 i3 + M i0 i3 * M i1 i2

/-- 6×6 Pfaffian of an alternating `ZMod 2` matrix on 6 chosen indices. -/
def pf6Z2 {d : ℕ} (M : Matrix (Fin d) (Fin d) (ZMod 2)) (i0 i1 i2 i3 i4 i5 : Fin d) : ZMod 2 :=
  M i0 i1 * pf4Z2 M i2 i3 i4 i5 +
  M i0 i2 * pf4Z2 M i1 i3 i4 i5 +
  M i0 i3 * pf4Z2 M i1 i2 i4 i5 +
  M i0 i4 * pf4Z2 M i1 i2 i3 i5 +
  M i0 i5 * pf4Z2 M i1 i2 i3 i4

/-- Boolean 4×4 Pfaffian of a pure-quadratic mask `qm` on `(a, b, c, e)`. -/
def pf4Bool (d qm : ℕ) (a b c e : Fin d) : Bool :=
  xor (xor (quadBit d qm a b && quadBit d qm c e) (quadBit d qm a c && quadBit d qm b e))
    (quadBit d qm a e && quadBit d qm b c)

/-- Boolean 6×6 Pfaffian of a pure-quadratic mask `qm` on `(i0, i1, i2, i3, i4, i5)`. -/
def pf6Bool (d qm : ℕ) (i0 i1 i2 i3 i4 i5 : Fin d) : Bool :=
  xor (xor (xor (quadBit d qm i0 i1 && pf4Bool d qm i2 i3 i4 i5)
                (quadBit d qm i0 i2 && pf4Bool d qm i1 i3 i4 i5))
           (xor (quadBit d qm i0 i3 && pf4Bool d qm i1 i2 i4 i5)
                (quadBit d qm i0 i4 && pf4Bool d qm i1 i2 i3 i5)))
      (quadBit d qm i0 i5 && pf4Bool d qm i1 i2 i3 i4)

private theorem pf4_det_ne_zero_mat (S : Matrix (Fin 4) (Fin 4) (ZMod 2))
    (hsym : ∀ i j, S i j = S j i) (hdiag : ∀ i, S i i = 0)
    (hpf : S 0 1 * S 2 3 + S 0 2 * S 1 3 + S 0 3 * S 1 2 = 1) :
    S.det ≠ 0 := by
  let A : Matrix (Fin 4) (Fin 4) (ZMod 2) := fun r c =>
    if r = 0 then (if c = 1 then S 2 3 else if c = 2 then S 1 3 else if c = 3 then S 1 2 else 0)
    else if r = 1 then (if c = 0 then S 2 3 else if c = 2 then S 0 3 else if c = 3 then S 0 2 else 0)
    else if r = 2 then (if c = 0 then S 1 3 else if c = 1 then S 0 3 else if c = 3 then S 0 1 else 0)
    else (if c = 0 then S 1 2 else if c = 1 then S 0 2 else if c = 2 then S 0 1 else 0)
  have h2 : (2 : ZMod 2) = 0 := rfl
  have h00 := hdiag 0; have h11 := hdiag 1; have h22 := hdiag 2; have h33 := hdiag 3
  have h10 := hsym 1 0; have h20 := hsym 2 0; have h30 := hsym 3 0
  have h21 := hsym 2 1; have h31 := hsym 3 1; have h32 := hsym 3 2
  have hmul : A * S = 1 := by
    ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> simp
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> simp
    rcases hr with rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl <;> (
      simp only [A, Matrix.one_apply, Fin.isValue, Fin.reduceEq, eq_self, ↓reduceIte,
        h00, h11, h22, h33, h10, h20, h30, h21, h31, h32, mul_zero, zero_mul, add_zero, zero_add]
      first | (rw [← hpf]; ring) | (ring_nf; simp only [h2, mul_zero]))
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  intro h0; rw [h0, mul_zero] at hdet; exact zero_ne_one hdet

theorem pf4_det_ne_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) (ZMod 2))
    (hsym : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 0)
    (idx : Fin 4 → Fin d)
    (hpf : pf4Z2 M (idx 0) (idx 1) (idx 2) (idx 3) = 1) :
    (M.submatrix idx idx).det ≠ 0 :=
  pf4_det_ne_zero_mat (M.submatrix idx idx) (fun i j => hsym (idx i) (idx j))
    (fun i => hdiag (idx i)) hpf

private theorem pf6_det_ne_zero_mat (S : Matrix (Fin 6) (Fin 6) (ZMod 2))
    (hsym : ∀ i j, S i j = S j i) (hdiag : ∀ i, S i i = 0)
    (hpf : S 0 1 * (S 2 3 * S 4 5 + S 2 4 * S 3 5 + S 2 5 * S 3 4) +
           S 0 2 * (S 1 3 * S 4 5 + S 1 4 * S 3 5 + S 1 5 * S 3 4) +
           S 0 3 * (S 1 2 * S 4 5 + S 1 4 * S 2 5 + S 1 5 * S 2 4) +
           S 0 4 * (S 1 2 * S 3 5 + S 1 3 * S 2 5 + S 1 5 * S 2 3) +
           S 0 5 * (S 1 2 * S 3 4 + S 1 3 * S 2 4 + S 1 4 * S 2 3) = 1) :
    S.det ≠ 0 := by
  let p4 : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ZMod 2 := fun a b c e =>
    S a b * S c e + S a c * S b e + S a e * S b c
  let A : Matrix (Fin 6) (Fin 6) (ZMod 2) := fun r c =>
    if r = 0 then (if c = 1 then p4 2 3 4 5 else if c = 2 then p4 1 3 4 5 else if c = 3 then p4 1 2 4 5 else if c = 4 then p4 1 2 3 5 else if c = 5 then p4 1 2 3 4 else 0)
    else if r = 1 then (if c = 0 then p4 2 3 4 5 else if c = 2 then p4 0 3 4 5 else if c = 3 then p4 0 2 4 5 else if c = 4 then p4 0 2 3 5 else if c = 5 then p4 0 2 3 4 else 0)
    else if r = 2 then (if c = 0 then p4 1 3 4 5 else if c = 1 then p4 0 3 4 5 else if c = 3 then p4 0 1 4 5 else if c = 4 then p4 0 1 3 5 else if c = 5 then p4 0 1 3 4 else 0)
    else if r = 3 then (if c = 0 then p4 1 2 4 5 else if c = 1 then p4 0 2 4 5 else if c = 2 then p4 0 1 4 5 else if c = 4 then p4 0 1 2 5 else if c = 5 then p4 0 1 2 4 else 0)
    else if r = 4 then (if c = 0 then p4 1 2 3 5 else if c = 1 then p4 0 2 3 5 else if c = 2 then p4 0 1 3 5 else if c = 3 then p4 0 1 2 5 else if c = 5 then p4 0 1 2 3 else 0)
    else (if c = 0 then p4 1 2 3 4 else if c = 1 then p4 0 2 3 4 else if c = 2 then p4 0 1 3 4 else if c = 3 then p4 0 1 2 4 else if c = 4 then p4 0 1 2 3 else 0)
  have h2 : (2 : ZMod 2) = 0 := rfl
  have h00 : S 0 0 = 0 := hdiag 0; have h11 : S 1 1 = 0 := hdiag 1
  have h22 : S 2 2 = 0 := hdiag 2; have h33 : S 3 3 = 0 := hdiag 3
  have h44 : S 4 4 = 0 := hdiag 4; have h55 : S 5 5 = 0 := hdiag 5
  have h10 := hsym 1 0; have h20 := hsym 2 0; have h30 := hsym 3 0; have h40 := hsym 4 0; have h50 := hsym 5 0
  have h21 := hsym 2 1; have h31 := hsym 3 1; have h41 := hsym 4 1; have h51 := hsym 5 1
  have h32 := hsym 3 2; have h42 := hsym 4 2; have h52 := hsym 5 2
  have h43 := hsym 4 3; have h53 := hsym 5 3; have h54 := hsym 5 4
  have hmul : A * S = 1 := by
    ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_six]
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by fin_cases r <;> simp
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by fin_cases c <;> simp
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> (
      simp only [A, p4, Matrix.one_apply, Fin.isValue, Fin.reduceEq, eq_self, ↓reduceIte,
        h00, h11, h22, h33, h44, h55, h10, h20, h30, h40, h50, h21, h31, h41, h51,
        h32, h42, h52, h43, h53, h54, mul_zero, zero_mul, add_zero, zero_add]
      first | (rw [← hpf]; ring) | (ring_nf; simp only [h2, mul_zero, add_zero]))
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  intro h0; rw [h0, mul_zero] at hdet; exact zero_ne_one hdet

theorem pf6_det_ne_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) (ZMod 2))
    (hsym : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 0)
    (idx : Fin 6 → Fin d)
    (hpf : pf6Z2 M (idx 0) (idx 1) (idx 2) (idx 3) (idx 4) (idx 5) = 1) :
    (M.submatrix idx idx).det ≠ 0 :=
  pf6_det_ne_zero_mat (M.submatrix idx idx) (fun i j => hsym (idx i) (idx j))
    (fun i => hdiag (idx i)) hpf

theorem pf4Bool_to_not_hasAltRankLe2 {d qm : ℕ} (a b c e : Fin d)
    (h : pf4Bool d qm a b c e = true) :
    ¬ HasAltRankLe 2 (altMat (quadFunOfMask d qm)) := by
  have hpf : pf4Z2 (altMat (quadFunOfMask d qm)) a b c e = 1 := by
    unfold pf4Z2
    simp only [altMat_quadFunOfMask, ← boolToZ2_and, ← boolToZ2_xor]
    change boolToZ2 (pf4Bool d qm a b c e) = 1; rw [h]; rfl
  have hdet := pf4_det_ne_zero (altMat (quadFunOfMask d qm))
    (altMat_symm _) (altMat_diag _) ![a, b, c, e] hpf
  have hge := finrank_colSpace_ge_of_submatrix_det_ne_zero (altMat (quadFunOfMask d qm))
    ![a, b, c, e] ![a, b, c, e] hdet
  simp only [Fintype.card_fin] at hge
  intro hrk; unfold HasAltRankLe at hrk; omega

theorem pf6Bool_to_not_hasAltRankLe4 {d qm : ℕ} (i0 i1 i2 i3 i4 i5 : Fin d)
    (h : pf6Bool d qm i0 i1 i2 i3 i4 i5 = true) :
    ¬ HasAltRankLe 4 (altMat (quadFunOfMask d qm)) := by
  have hpf : pf6Z2 (altMat (quadFunOfMask d qm)) i0 i1 i2 i3 i4 i5 = 1 := by
    unfold pf6Z2 pf4Z2
    simp only [altMat_quadFunOfMask, ← boolToZ2_and, ← boolToZ2_xor]
    have hpf_eq :
        boolToZ2 (quadBit d qm i0 i1 && pf4Bool d qm i2 i3 i4 i5 ^^
          quadBit d qm i0 i2 && pf4Bool d qm i1 i3 i4 i5 ^^
          quadBit d qm i0 i3 && pf4Bool d qm i1 i2 i4 i5 ^^
          quadBit d qm i0 i4 && pf4Bool d qm i1 i2 i3 i5 ^^
          quadBit d qm i0 i5 && pf4Bool d qm i1 i2 i3 i4) =
        boolToZ2 (pf6Bool d qm i0 i1 i2 i3 i4 i5) := by
      unfold pf6Bool; congr 1
      cases quadBit d qm i0 i1 && pf4Bool d qm i2 i3 i4 i5 <;>
        cases quadBit d qm i0 i2 && pf4Bool d qm i1 i3 i4 i5 <;>
        cases quadBit d qm i0 i3 && pf4Bool d qm i1 i2 i4 i5 <;>
        cases quadBit d qm i0 i4 && pf4Bool d qm i1 i2 i3 i5 <;>
        cases quadBit d qm i0 i5 && pf4Bool d qm i1 i2 i3 i4 <;> decide
    change boolToZ2 (quadBit d qm i0 i1 && pf4Bool d qm i2 i3 i4 i5 ^^
          quadBit d qm i0 i2 && pf4Bool d qm i1 i3 i4 i5 ^^
          quadBit d qm i0 i3 && pf4Bool d qm i1 i2 i4 i5 ^^
          quadBit d qm i0 i4 && pf4Bool d qm i1 i2 i3 i5 ^^
          quadBit d qm i0 i5 && pf4Bool d qm i1 i2 i3 i4) = 1
    rw [hpf_eq, h]; rfl
  have hdet := pf6_det_ne_zero (altMat (quadFunOfMask d qm))
    (altMat_symm _) (altMat_diag _) ![i0, i1, i2, i3, i4, i5] hpf
  have hge := finrank_colSpace_ge_of_submatrix_det_ne_zero (altMat (quadFunOfMask d qm))
    ![i0, i1, i2, i3, i4, i5] ![i0, i1, i2, i3, i4, i5] hdet
  simp only [Fintype.card_fin] at hge
  intro hrk; unfold HasAltRankLe at hrk; omega

/-! ## Section 3: Universal `Q*` & Case-1 Soundness (`universal_lambda` & `ch1_lambdas`) -/

/-- Check if bitmask `x` lies in the `𝔽₂`-span of a list of bitmasks `basis` via parity-check dual
vectors `checks : List ℕ` (every `v ∈ span(basis)` satisfies `parityBits r₁ (c &&& v) = false`). -/
def inDualKernel (r₁ : ℕ) (checks : List ℕ) (x : ℕ) : Bool :=
  checks.all (fun c => !(parityBits r₁ (c &&& x)))

/-- Linear combination of `basis : List ℕ` selected by bits of `coeff : ℕ`. -/
def listXorComb (basis : List ℕ) (coeff : ℕ) : ℕ :=
  (basis.zipIdx).foldl (fun acc ⟨b, i⟩ => if coeff.testBit i then acc ^^^ b else acc) 0

/-- 4-vector linear combination `c0 b0 ⊕ c1 b1 ⊕ c2 b2 ⊕ c3 b3` for `c : Fin 16`. -/
def linComb4 (b0 b1 b2 b3 : ℕ) (c : Fin 16) : ℕ :=
  (if c.val.testBit 0 then b0 else 0) ^^^
  (if c.val.testBit 1 then b1 else 0) ^^^
  (if c.val.testBit 2 then b2 else 0) ^^^
  (if c.val.testBit 3 then b3 else 0)

/-- The 35 canonical 2-planes `(c1, c2)` (`0 < c1 < c2 < c1 ^^^ c2`) inside `𝔽₂⁴`. -/
def canonPlanes16 : List (Fin 16 × Fin 16) :=
  (List.finRange 16).flatMap fun c1 =>
    if 0 < c1.val then
      (List.finRange 16).filterMap fun c2 =>
        if c1.val < c2.val ∧ c2.val < c1.val ^^^ c2.val then some (c1, c2) else none
    else []

theorem exists_canonPlane16_of_indep (u v : Fin 16) (hu : u.val ≠ 0) (hv : v.val ≠ 0) (huv : u ≠ v) :
    ∃ p ∈ canonPlanes16,
      (u = p.1 ∧ v = p.2) ∨ (u = p.2 ∧ v = p.1) ∨
      (u = p.1 ∧ v.val = p.1.val ^^^ p.2.val) ∨ (v = p.1 ∧ u.val = p.1.val ^^^ p.2.val) ∨
      (u = p.2 ∧ v.val = p.1.val ^^^ p.2.val) ∨ (v = p.2 ∧ u.val = p.1.val ^^^ p.2.val) := by
  have hall : ∀ a b : Fin 16, a.val ≠ 0 → b.val ≠ 0 → a ≠ b →
      ∃ p ∈ canonPlanes16,
        (a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1) ∨
        (a = p.1 ∧ b.val = p.1.val ^^^ p.2.val) ∨ (b = p.1 ∧ a.val = p.1.val ^^^ p.2.val) ∨
        (a = p.2 ∧ b.val = p.1.val ^^^ p.2.val) ∨ (b = p.2 ∧ a.val = p.1.val ^^^ p.2.val) := by
    decide +kernel
  exact hall u v hu hv huv

/-- Row `i : Fin d` of the alternating matrix of `qm`, packed as a `d`-bit `Nat`. -/
def altRowNat (d qm : ℕ) (i : Fin d) : ℕ :=
  (List.finRange d).foldl (fun acc j => if quadBit d qm i j then acc ^^^ (1 <<< j.val) else acc) 0

theorem testBit_altRowNat (d qm : ℕ) (i j : Fin d) :
    (altRowNat d qm i).testBit j.val = quadBit d qm i j := by
  unfold altRowNat
  have hfold : ∀ (l : List (Fin d)) (init : ℕ), l.Nodup →
      (l.foldl (fun acc r => if quadBit d qm i r then acc ^^^ (1 <<< r.val) else acc) init).testBit j.val =
      xor (init.testBit j.val) (decide (j ∈ l) && quadBit d qm i j) := by
    intro l; induction l with
    | nil => intro init _; simp
    | cons r rs ih =>
        intro init hnd
        rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2]
        have h1 : ∀ (a : ℕ) (b : Bool),
            (if b then a ^^^ (1 <<< r.val) else a).testBit j.val =
            xor (a.testBit j.val) (b && decide (r.val = j.val)) := fun a b => by
          cases b
          · simp
          · simp only [↓reduceIte, Bool.true_and, Nat.testBit_xor, testBit_one_shiftLeft_base]
        rw [h1]
        by_cases hr : r = j
        · subst hr; simp [hnd.1]
        · have hne : r.val ≠ j.val := fun he => hr (Fin.ext he)
          simp [hne, Ne.symm hr]
  rw [hfold (List.finRange d) 0 (List.nodup_finRange d)]
  simp [List.mem_finRange]

theorem altRowNat_eq_colSpace_row {d qm : ℕ} (i : Fin d) :
    maskOfNat d (altRowNat d qm i) = fun j => altMat (quadFunOfMask d qm) j i := by
  funext j
  simp only [maskOfNat, testBit_altRowNat, altMat_quadFunOfMask, quadBit_symm d qm i j]

theorem colSpace_le_span4_of_rows {d qm b0 b1 b2 b3 : ℕ}
    (hrows : ∀ i : Fin d, ∃ c : Fin 16, altRowNat d qm i = linComb4 b0 b1 b2 b3 c) :
    colSpace (altMat (quadFunOfMask d qm)) ≤
      Submodule.span (ZMod 2)
        ({maskOfNat d b0, maskOfNat d b1, maskOfNat d b2, maskOfNat d b3} : Set (Fin d → ZMod 2)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change (fun j => altMat (quadFunOfMask d qm) j i) ∈ _
  rw [← altRowNat_eq_colSpace_row i]
  obtain ⟨c, hc⟩ := hrows i
  rw [hc]
  have hcomb : maskOfNat d (linComb4 b0 b1 b2 b3 c) =
      boolToZ2 (c.val.testBit 0) • maskOfNat d b0 +
      boolToZ2 (c.val.testBit 1) • maskOfNat d b1 +
      boolToZ2 (c.val.testBit 2) • maskOfNat d b2 +
      boolToZ2 (c.val.testBit 3) • maskOfNat d b3 := by
    funext j
    simp only [maskOfNat, linComb4, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.testBit_xor,
      boolToZ2_xor]
    cases c.val.testBit 0 <;> cases c.val.testBit 1 <;> cases c.val.testBit 2 <;>
      cases c.val.testBit 3 <;> simp [boolToZ2]
  rw [hcomb]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

theorem maskOfNat_mem_span4_iff {d b0 b1 b2 b3 : ℕ} {w : Fin d → ZMod 2}
    (hw : w ∈ Submodule.span (ZMod 2)
      ({maskOfNat d b0, maskOfNat d b1, maskOfNat d b2, maskOfNat d b3} : Set (Fin d → ZMod 2))) :
    ∃ c : Fin 16, w = maskOfNat d (linComb4 b0 b1 b2 b3 c) := by
  have hcomb : ∀ c0 c1 c2 c3 : ZMod 2, ∃ c : Fin 16,
      c0 • maskOfNat d b0 + c1 • maskOfNat d b1 + c2 • maskOfNat d b2 + c3 • maskOfNat d b3 =
      maskOfNat d (linComb4 b0 b1 b2 b3 c) := by
    intro c0 c1 c2 c3
    let idx : Fin 16 := ⟨(if c0 = 1 then 1 else 0) + (if c1 = 1 then 2 else 0) +
      (if c2 = 1 then 4 else 0) + (if c3 = 1 then 8 else 0), by
        rcases z2_eq_0_or_1 c0 with rfl | rfl <;> rcases z2_eq_0_or_1 c1 with rfl | rfl <;>
          rcases z2_eq_0_or_1 c2 with rfl | rfl <;> rcases z2_eq_0_or_1 c3 with rfl | rfl <;> decide⟩
    refine ⟨idx, ?_⟩
    funext j
    have hbit : ∀ k : ℕ, idx.val.testBit k =
        match k with
        | 0 => decide (c0 = 1)
        | 1 => decide (c1 = 1)
        | 2 => decide (c2 = 1)
        | 3 => decide (c3 = 1)
        | _ => false := by
      intro k
      rcases z2_eq_0_or_1 c0 with rfl | rfl <;> rcases z2_eq_0_or_1 c1 with rfl | rfl <;>
        rcases z2_eq_0_or_1 c2 with rfl | rfl <;> rcases z2_eq_0_or_1 c3 with rfl | rfl <;>
        (rcases k with _ | _ | _ | _ | k
         · simp only [idx]; decide
         · simp only [idx]; decide
         · simp only [idx]; decide
         · simp only [idx]; decide
         · exact Nat.testBit_lt_two_pow
             (lt_of_lt_of_le (show idx.val < 2 ^ 4 from idx.isLt)
               (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ k + 4))))
    simp only [maskOfNat, linComb4, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.testBit_xor,
      boolToZ2_xor, hbit 0, hbit 1, hbit 2, hbit 3]
    rcases z2_eq_0_or_1 c0 with rfl | rfl <;> rcases z2_eq_0_or_1 c1 with rfl | rfl <;>
      rcases z2_eq_0_or_1 c2 with rfl | rfl <;> rcases z2_eq_0_or_1 c3 with rfl | rfl <;>
      simp [boolToZ2]
  -- Express membership in span of 4 vectors directly!
  have hmem4 : ∃ c0 c1 c2 c3 : ZMod 2,
      w = c0 • maskOfNat d b0 + c1 • maskOfNat d b1 + c2 • maskOfNat d b2 + c3 • maskOfNat d b3 := by
    refine Submodule.span_induction
      (p := fun v _ => ∃ c0 c1 c2 c3 : ZMod 2,
        v = c0 • maskOfNat d b0 + c1 • maskOfNat d b1 + c2 • maskOfNat d b2 + c3 • maskOfNat d b3)
      ?_ ?_ ?_ ?_ hw
    · intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨1, 0, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, 0, by simp⟩
      · exact ⟨0, 0, 1, 0, by simp⟩
      · exact ⟨0, 0, 0, 1, by simp⟩
    · exact ⟨0, 0, 0, 0, by simp⟩
    · rintro _ _ _ _ ⟨a0, a1, a2, a3, rfl⟩ ⟨d0, d1, d2, d3, rfl⟩
      exact ⟨a0 + d0, a1 + d1, a2 + d2, a3 + d3, by simp [add_smul]; abel⟩
    · rintro r _ _ ⟨a0, a1, a2, a3, rfl⟩
      exact ⟨r * a0, r * a1, r * a2, r * a3, by simp [smul_add, mul_smul]⟩
  obtain ⟨c0, c1, c2, c3, rfl⟩ := hmem4
  obtain ⟨c, hc⟩ := hcomb c0 c1 c2 c3
  exact ⟨c, hc⟩

theorem altMat_linForm_wedge_eq_of_span2 {d u v u' v' : ℕ}
    (h : (u' = u ∧ v' = v) ∨ (u' = v ∧ v' = u) ∨
      (u' = u ∧ v' = u ^^^ v) ∨ (v' = u ∧ u' = u ^^^ v) ∨
      (u' = v ∧ v' = u ^^^ v) ∨ (v' = v ∧ u' = u ^^^ v)) :
    altMat (linForm (maskOfNat d u') * linForm (maskOfNat d v')) =
      altMat (quadFunOfMask d (wedgeQMask d u v)) := by
  have h1 : altMat (linForm (maskOfNat d u') * linForm (maskOfNat d v')) =
      altMat (quadFunOfMask d (wedgeQMask d u' v')) := by
    rw [linForm_mul_linForm_eq_quadFunOfMask_add, altMat_add,
      altMat_eq_zero_of_affine (linForm_mem_affineSubspace _), add_zero]
  rw [h1]
  ext i j
  simp only [altMat_quadFunOfMask, quadBit_wedgeQMask]
  have h1 : ∀ a b c e : Bool, xor (c && b) (e && a) = xor (a && e) (b && c) := by decide
  have h2 : ∀ a b c e : Bool, xor (a && xor b e) (b && xor a c) = xor (a && e) (b && c) := by decide
  have h3 : ∀ a b c e : Bool, xor (xor a c && b) (xor b e && a) = xor (a && e) (b && c) := by decide
  have h4 : ∀ a b c e : Bool, xor (c && xor b e) (e && xor a c) = xor (a && e) (b && c) := by decide
  have h5 : ∀ a b c e : Bool, xor (xor a c && e) (xor b e && c) = xor (a && e) (b && c) := by decide
  rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
  · rw [hu, hv]
  · rw [hu, hv]; congr 1; exact h1 (u.testBit i.val) (u.testBit j.val) (v.testBit i.val) (v.testBit j.val)
  · rw [hu, hv]; simp only [Nat.testBit_xor]; congr 1; exact h2 (u.testBit i.val) (u.testBit j.val) (v.testBit i.val) (v.testBit j.val)
  · rw [hu, hv]; simp only [Nat.testBit_xor]; congr 1; exact h3 (u.testBit i.val) (u.testBit j.val) (v.testBit i.val) (v.testBit j.val)
  · rw [hu, hv]; simp only [Nat.testBit_xor]; congr 1; exact h4 (u.testBit i.val) (u.testBit j.val) (v.testBit i.val) (v.testBit j.val)
  · rw [hu, hv]; simp only [Nat.testBit_xor]; congr 1; exact h5 (u.testBit i.val) (u.testBit j.val) (v.testBit i.val) (v.testBit j.val)

theorem linComb4_xor (b0 b1 b2 b3 : ℕ) (c₁ c₂ : Fin 16) :
    linComb4 b0 b1 b2 b3 c₁ ^^^ linComb4 b0 b1 b2 b3 c₂ =
      linComb4 b0 b1 b2 b3 ⟨c₁.val ^^^ c₂.val, Nat.xor_lt_two_pow (n := 4) c₁.isLt c₂.isLt⟩ := by
  have hbit : ∀ a b x : Bool, xor (if a then x else false) (if b then x else false) =
      if xor a b then x else false := by decide
  have h4 : ∀ x0 x1 x2 x3 y0 y1 y2 y3 : Bool,
      xor (xor (xor (xor x0 x1) x2) x3) (xor (xor (xor y0 y1) y2) y3) =
      xor (xor (xor (xor x0 y0) (xor x1 y1)) (xor x2 y2)) (xor x3 y3) := by decide
  have hite : ∀ (c : Bool) (n t : ℕ), (if c then n else 0).testBit t = if c then n.testBit t else false := by
    intro c n t; cases c <;> simp
  apply Nat.eq_of_testBit_eq; intro t
  simp only [linComb4, Nat.testBit_xor, hite]
  rw [h4, hbit, hbit, hbit, hbit]

theorem dotProduct_zero_of_altRow_ann {d qm k : ℕ}
    (hann : ∀ i : Fin d, parityBits d (k &&& altRowNat d qm i) = false)
    {w : Fin d → ZMod 2} (hw : w ∈ colSpace (altMat (quadFunOfMask d qm))) :
    dotProduct (maskOfNat d k) w = 0 := by
  rw [dotProduct_comm]
  refine dotProduct_eq_zero_of_mem_colSpace_altMat _ hw ?_
  funext i
  rw [Matrix.mulVec, dotProduct]
  have hrow : ∀ j : Fin d, altMat (quadFunOfMask d qm) i j = maskOfNat d (altRowNat d qm i) j := fun j => by
    rw [altMat_quadFunOfMask, maskOfNat, testBit_altRowNat]
  simp_rw [hrow]
  have hcomm : (∑ j : Fin d, maskOfNat d (altRowNat d qm i) j * maskOfNat d k j) =
      dotProduct (maskOfNat d k) (maskOfNat d (altRowNat d qm i)) := by
    unfold dotProduct; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hcomm, dotProduct_maskOfNat, hann i]; rfl

/-- Compact certificate entry for one `rk4_out` mask in `ch1_lambdas` mode. -/
structure Rk4OutEntry (d : ℕ) where
  m : ℕ
  b0 : ℕ
  b1 : ℕ
  b2 : ℕ
  b3 : ℕ
  ker : List ℕ
  q4 : Fin d × Fin d × Fin d × Fin d

/-- Check that `v` is annihilated by every vector in `ker` (so `v ∈ ker^⊥`). -/
def inKerList (d : ℕ) (ker : List ℕ) (v : ℕ) : Bool :=
  ker.all (fun k => !(parityBits d (k &&& v)))

/-- Check a single `Rk4OutEntry` matches `altMat(Q(m))` (`colSpace ≤ span(b0..b3)`, `ker ⊥ colSpace`). -/
def checkRk4Entry {d r₁ : ℕ} (qms : Fin r₁ → ℕ) (e : Rk4OutEntry d) : Bool :=
  let qm := qCombMask qms e.m
  (List.finRange d).all (fun i =>
    let row := altRowNat d qm i
    (List.finRange 16).any (fun c => row == linComb4 e.b0 e.b1 e.b2 e.b3 c) &&
    e.ker.all (fun k => !(parityBits d (k &&& row))))

/-- Universal Case-1 certificate for `quadMapOfMasks qms`, supporting BOTH `universal_lambda`
and `ch1_lambdas`! -/
structure Case1Cert (d r₁ : ℕ) (qms : Fin r₁ → ℕ) where
  /-- Strictly rank-2 basis of `Q*`: `(mask m, linFactor u, linFactor v)` with `wedge u v = Q(m)`. -/
  qstarBasis : List (ℕ × ℕ × ℕ)
  /-- Parity-check basis of `(Q*)^⊥` (`m ∈ Q* ↔ ∀ c ∈ qstarChecks, ⟨c, m⟩ = 0`). -/
  qstarChecks : List ℕ
  /-- 4×4 Pfaffian cover certifying `m ∉ Q* ⇒ rk(S_m) ≥ 4`. -/
  minors4 : List (Fin d × Fin d × Fin d × Fin d)
  /-- 6×6 Pfaffian cover certifying `rk(S_m) ≥ 6`. -/
  minors6 : List (Fin d × Fin d × Fin d × Fin d × Fin d × Fin d)
  /-- Candidate nonzero annihilators `Λ ∈ (Q*)^⊥` (length 1 for `universal_lambda`, avg 2.2 for `ch1`). -/
  candLams : List ℕ
  /-- Empty for `universal_lambda`; explicit `rk4_out` entries for `ch1_lambdas`. -/
  rk4Entries : List (Rk4OutEntry d)
  /-- Linear independence of `qms`: every nonzero `m < 2^{r₁}` has `qCombMask qms m ≠ 0`. -/
  hIndep : ∀ m : Fin (2 ^ r₁), 0 < m.val → qCombMask qms m.val ≠ 0
  /-- Every `(m, u, v) ∈ qstarBasis` has `m < 2^{r₁}`, `wedgeQMask d u v = qCombMask qms m`,
  and lies in `ker(qstarChecks)`. -/
  hQstarFac : qstarBasis.all (fun ⟨m, u, v⟩ =>
    decide (m < 2 ^ r₁) && (wedgeQMask d u v == qCombMask qms m) &&
    inDualKernel r₁ qstarChecks m) = true
  /-- Every `m ∈ Fin (2^{r₁})` with `inDualKernel r₁ qstarChecks m = true` is a linear combination
  of `qstarBasis`! -/
  hQstarSpan : ∀ m : Fin (2 ^ r₁), inDualKernel r₁ qstarChecks m.val = true →
    ∃ coeff : Fin (2 ^ qstarBasis.length),
      m.val = listXorComb (qstarBasis.map Prod.fst) coeff.val
  /-- Every `m ∉ Q*` has a nonzero 4×4 Pfaffian in `minors4`. -/
  hMinors4 : ∀ m : Fin (2 ^ r₁), inDualKernel r₁ qstarChecks m.val = false →
    minors4.any (fun ⟨a, b, c, e⟩ => pf4Bool d (qCombMask qms m.val) a b c e) = true
  /-- Nonempty `candLams`, every `lam ∈ candLams` satisfies `0 < lam < 2^{r₁}` and kills `Q*`. -/
  hLamsValid : candLams ≠ [] ∧
    candLams.all (fun lam =>
      decide (0 < lam ∧ lam < 2 ^ r₁) &&
      qstarBasis.all (fun ⟨m, _, _⟩ => !(parityBits r₁ (lam &&& m)))) = true
  /-- Either `universal_lambda` (`rk4Entries = []` and head of `candLams` kills all non-`m6` masks)
  OR `ch1_lambdas` (every non-`Q*`, non-`m6` mask is in `rk4Entries`, all entries valid, and every
  canonical 2-plane of every entry's `b0..b3` is sealed by some `lam ∈ candLams`)! -/
  hCase1Check :
    (∀ m : Fin (2 ^ r₁), inDualKernel r₁ qstarChecks m.val = false →
      minors6.any (fun ⟨i0, i1, i2, i3, i4, i5⟩ => pf6Bool d (qCombMask qms m.val) i0 i1 i2 i3 i4 i5) = false →
      (match candLams with
       | lam :: _ =>
           if rk4Entries.isEmpty then !(parityBits r₁ (lam &&& m.val))
           else rk4Entries.any (fun e => e.m == m.val)
       | [] => false) = true) ∧
    (rk4Entries.isEmpty = true ∨
      (rk4Entries.all (checkRk4Entry qms) = true ∧
       rk4Entries.all (fun e1 =>
         canonPlanes16.all (fun ⟨c1, c2⟩ =>
           let u := linComb4 e1.b0 e1.b1 e1.b2 e1.b3 c1
           let v := linComb4 e1.b0 e1.b1 e1.b2 e1.b3 c2
           let wq := wedgeQMask d u v
           candLams.any (fun lam =>
             rk4Entries.all (fun e2 =>
               !(parityBits r₁ (lam &&& e2.m)) ||
               !(inKerList d e2.ker u) ||
               !(inKerList d e2.ker v) ||
               pf4Bool d (qCombMask qms e2.m ^^^ wq) e2.q4.1 e2.q4.2.1 e2.q4.2.2.1 e2.q4.2.2.2)))) = true))

/-- Helper: `qCombMask qms (listXorComb ms coeff)` decomposes into `span` of `qms`. -/
theorem quadFunOfMask_listXorComb_mem_span {d r₁ : ℕ} (qms : Fin r₁ → ℕ)
    (S : Submodule (ZMod 2) (F2Fun d)) (ms : List ℕ)
    (hms : ∀ m ∈ ms, quadFunOfMask d (qCombMask qms m) ∈ S) (coeff : ℕ) :
    quadFunOfMask d (qCombMask qms (listXorComb ms coeff)) ∈ S := by
  unfold listXorComb
  have hfold : ∀ (l : List (ℕ × ℕ)) (init : ℕ),
      (∀ p ∈ l, quadFunOfMask d (qCombMask qms p.1) ∈ S) →
      quadFunOfMask d (qCombMask qms init) ∈ S →
      quadFunOfMask d (qCombMask qms (l.foldl (fun acc p => if coeff.testBit p.2 then acc ^^^ p.1 else acc) init)) ∈ S := by
    intro l; induction l with
    | nil => intro init _ hinit; exact hinit
    | cons p ps ih =>
        intro init hp hinit
        rw [List.foldl_cons]
        apply ih _ (fun q hq => hp q (List.mem_cons_of_mem _ hq))
        split_ifs
        · rw [qCombMask_xor, quadFunOfMask_xor]
          exact Submodule.add_mem _ hinit (hp p (List.mem_cons_self ..))
        · exact hinit
  apply hfold _ 0
  · intro p hp
    exact hms p.1 (mem_of_mem_zipIdx ms 0 p hp)
  · rw [qCombMask_zero, quadFunOfMask_zero]; exact Submodule.zero_mem _

/-- `V*` subspace defined by `cert.qstarChecks`. -/
def certVstar {d r₁ : ℕ} {qms : Fin r₁ → ℕ} (cert : Case1Cert d r₁ qms) :
    Submodule (ZMod 2) (F2Fun d) :=
  affineSubspace d ⊔
    Submodule.span (ZMod 2)
      { f : F2Fun d | ∃ m : Fin (2 ^ r₁), inDualKernel r₁ cert.qstarChecks m.val = true ∧
          f = quadFunOfMask d (qCombMask qms m.val) }

theorem rk2Closure_eq_certVstar {d r₁ : ℕ} {qms : Fin r₁ → ℕ} (cert : Case1Cert d r₁ qms) :
    rk2Closure (ambientSubspace (quadMapOfMasks (d := d) qms)) = certVstar cert := by
  set A := ambientSubspace (quadMapOfMasks (d := d) qms)
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro f ⟨hfA, a, b, ha, hb, rfl⟩
    obtain ⟨m, aff, haff, heq⟩ := ambientSubspace_quadMapOfMasks_decomp hfA
    have hm_lt : natOfMask m < 2 ^ r₁ := natOfMask_lt m
    have hq_in : inDualKernel r₁ cert.qstarChecks (natOfMask m) = true := by
      by_contra hfalse
      have hf : inDualKernel r₁ cert.qstarChecks (natOfMask m) = false := by
        cases hx : inDualKernel r₁ cert.qstarChecks (natOfMask m) <;> simp_all
      have hpf := cert.hMinors4 ⟨natOfMask m, hm_lt⟩ hf
      rw [List.any_eq_true] at hpf
      obtain ⟨⟨a0, b0, c0, e0⟩, _, hpf_true⟩ := hpf
      have hnot2 := pf4Bool_to_not_hasAltRankLe2 a0 b0 c0 e0 hpf_true
      apply hnot2
      have halt : altMat (quadFunOfMask d (qCombMask qms (natOfMask m))) = altMat (a * b) := by
        rw [heq, altMat_add, altMat_eq_zero_of_affine haff, add_zero]
      rw [halt]; exact hasAltRankLe_aff_mul_aff ha hb
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨natOfMask m, hm_lt⟩, hq_in, rfl⟩))
      (Submodule.mem_sup_left haff)
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨m, hm_in, rfl⟩
    obtain ⟨coeff, hcoeff⟩ := cert.hQstarSpan m hm_in
    rw [hcoeff]
    apply quadFunOfMask_listXorComb_mem_span qms (rk2Closure A)
    intro b hb
    obtain ⟨⟨b', u, v⟩, hmem_q, rfl⟩ := List.mem_map.mp hb
    have hfac := List.all_eq_true.mp cert.hQstarFac (b', u, v) hmem_q
    simp only [Bool.and_eq_true, beq_iff_eq] at hfac
    have hprod := linForm_mul_linForm_eq_quadFunOfMask_add d u v
    rw [hfac.1.2] at hprod
    have hq_eq : quadFunOfMask d (qCombMask qms b') =
        linForm (maskOfNat d u) * linForm (maskOfNat d v) + linForm (maskOfNat d (u &&& v)) := by
      rw [hprod, add_assoc, f2fun_add_self, add_zero]
    rw [hq_eq]
    refine Submodule.add_mem _ ?_ (Submodule.mem_sup_left (linForm_mem_affineSubspace _))
    apply Submodule.mem_sup_right
    apply Submodule.subset_span
    refine ⟨?_, linForm (maskOfNat d u), linForm (maskOfNat d v),
      linForm_mem_affineSubspace _, linForm_mem_affineSubspace _, rfl⟩
    rw [hprod]
    exact Submodule.add_mem _ (quadFunOfMask_qCombMask_mem_ambient qms b')
      (Submodule.mem_sup_left (linForm_mem_affineSubspace _))

theorem quadFunOfMask_inj_on_qms {d r₁ : ℕ} {qms : Fin r₁ → ℕ}
    (hIndep : ∀ m : Fin (2 ^ r₁), 0 < m.val → qCombMask qms m.val ≠ 0)
    (hBounds : ∀ r : Fin r₁, qms r < 2 ^ (d * (d - 1) / 2))
    {m₁ m₂ : Fin r₁ → ZMod 2} {a₁ a₂ : F2Fun d}
    (ha₁ : a₁ ∈ affineSubspace d) (ha₂ : a₂ ∈ affineSubspace d)
    (heq : quadFunOfMask d (qCombMask qms (natOfMask m₁)) + a₁ =
           quadFunOfMask d (qCombMask qms (natOfMask m₂)) + a₂) :
    m₁ = m₂ := by
  have hdiff : altMat (quadFunOfMask d (qCombMask qms (natOfMask m₁ ^^^ natOfMask m₂))) = 0 := by
    rw [qCombMask_xor, quadFunOfMask_xor, altMat_add]
    have h1 : altMat (quadFunOfMask d (qCombMask qms (natOfMask m₁))) =
        altMat (quadFunOfMask d (qCombMask qms (natOfMask m₂))) := by
      have h2 := congrArg altMat heq
      simpa [altMat_add, altMat_eq_zero_of_affine ha₁, altMat_eq_zero_of_affine ha₂] using h2
    rw [h1]; ext i j; simp [z2_add_self]
  have hlt : natOfMask m₁ ^^^ natOfMask m₂ < 2 ^ r₁ :=
    Nat.xor_lt_two_pow (natOfMask_lt m₁) (natOfMask_lt m₂)
  have hq_lt : ∀ m : ℕ, qCombMask qms m < 2 ^ (d * (d - 1) / 2) := by
    intro m; unfold qCombMask
    have hfold : ∀ (l : List (Fin r₁)) (init : ℕ), init < 2 ^ (d * (d - 1) / 2) →
        l.foldl (fun acc r => if m.testBit r.val then acc ^^^ qms r else acc) init <
        2 ^ (d * (d - 1) / 2) := by
      intro l; induction l with
      | nil => intro init hi; exact hi
      | cons r rs ih =>
          intro init hi; rw [List.foldl_cons]; apply ih
          split_ifs
          · exact Nat.xor_lt_two_pow hi (hBounds r)
          · exact hi
    exact hfold _ 0 (Nat.two_pow_pos _)
  have hq0 : qCombMask qms (natOfMask m₁ ^^^ natOfMask m₂) = 0 := by
    apply Nat.eq_of_testBit_eq; intro t
    simp only [Nat.zero_testBit]
    by_cases ht : t < d * (d - 1) / 2
    · obtain ⟨i, j, hij, rfl⟩ := exists_pairIdx_eq ht
      have h0 := congrFun (congrFun hdiff i) j
      rw [altMat_quadFunOfMask, Matrix.zero_apply] at h0
      have hb : quadBit d (qCombMask qms (natOfMask m₁ ^^^ natOfMask m₂)) i j = false :=
        boolToZ2_inj (by simpa [boolToZ2] using h0)
      simpa [quadBit, hij] using hb
    · exact Nat.testBit_lt_two_pow ((hq_lt _).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
  have hxor0 : natOfMask m₁ ^^^ natOfMask m₂ = 0 := by
    by_contra hne
    exact hIndep ⟨natOfMask m₁ ^^^ natOfMask m₂, hlt⟩ (Nat.pos_of_ne_zero hne) hq0
  have hnat_eq : natOfMask m₁ = natOfMask m₂ := by
    have h1 := congrArg (· ^^^ natOfMask m₂) hxor0
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at h1
    exact h1
  rw [← maskOfNat_natOfMask m₁, ← maskOfNat_natOfMask m₂, hnat_eq]

/-- **Universal Case-1 Theorem (`case1_sealed_of_cert`):**
Certifies Case 1 (`u * v ∈ polySubspace d 2`) AND `¬ A ≤ rk2Closure A` for BOTH `universal_lambda`
and `ch1_lambdas`! -/
theorem case1_sealed_of_cert {d r₁ : ℕ} {qms : Fin r₁ → ℕ}
    (cert : Case1Cert d r₁ qms)
    (hBounds : ∀ r : Fin r₁, qms r < 2 ^ (d * (d - 1) / 2)) :
    ¬ ambientSubspace (quadMapOfMasks (d := d) qms) ≤
        rk2Closure (ambientSubspace (quadMapOfMasks (d := d) qms)) ∧
    ∀ u ∈ rk2Closure (ambientSubspace (quadMapOfMasks (d := d) qms)),
      ∀ v ∈ rk2Closure (ambientSubspace (quadMapOfMasks (d := d) qms)),
        u * v ∉ ambientSubspace (quadMapOfMasks (d := d) qms) →
        u * v ∈ polySubspace d 2 →
        ∃ W : Submodule (ZMod 2) (F2Fun d),
          rk2Closure (ambientSubspace (quadMapOfMasks (d := d) qms)) ⊔
              Submodule.span (ZMod 2) {u * v} ≤ W ∧
          IsMulClosedIn (ambientSubspace (quadMapOfMasks (d := d) qms) ⊔
              Submodule.span (ZMod 2) {u * v}) W ∧
          ¬ ambientSubspace (quadMapOfMasks (d := d) qms) ≤ W := by
  set A := ambientSubspace (quadMapOfMasks (d := d) qms)
  have hP2 : A ≤ polySubspace d 2 := ambientSubspace_quadMapOfMasks_le_polySubspace qms
  have hVstar_eq : rk2Closure A = certVstar cert := rk2Closure_eq_certVstar cert
  have hLam_kill_qstar : ∀ lam ∈ cert.candLams,
      ∀ m : Fin (2 ^ r₁), inDualKernel r₁ cert.qstarChecks m.val = true →
      parityBits r₁ (lam &&& m.val) = false := by
    intro lam hlam m hm
    obtain ⟨coeff, hcoeff⟩ := cert.hQstarSpan m hm
    have hlam_all := List.all_eq_true.mp cert.hLamsValid.2 lam hlam
    simp only [Bool.and_eq_true] at hlam_all
    rw [hcoeff]
    have hfold : ∀ (l : List (ℕ × ℕ)) (init : ℕ),
        (∀ p ∈ l, parityBits r₁ (lam &&& p.1) = false) →
        parityBits r₁ (lam &&& init) = false →
        parityBits r₁ (lam &&& l.foldl (fun acc p => if coeff.val.testBit p.2 then acc ^^^ p.1 else acc) init) = false := by
      intro l; induction l with
      | nil => intro init _ hi; exact hi
      | cons p ps ih =>
          intro init hp hi
          rw [List.foldl_cons]
          apply ih _ (fun q hq => hp q (List.mem_cons_of_mem _ hq))
          split_ifs
          · have hdist : lam &&& (init ^^^ p.1) = (lam &&& init) ^^^ (lam &&& p.1) := by
              apply Nat.eq_of_testBit_eq; intro t
              simp only [Nat.testBit_and, Nat.testBit_xor]
              cases lam.testBit t <;> cases init.testBit t <;> cases p.1.testBit t <;> decide
            rw [hdist]
            have hpar : ∀ x y : ℕ, parityBits r₁ (x ^^^ y) = xor (parityBits r₁ x) (parityBits r₁ y) := by
              intro x y; apply boolToZ2_inj
              rw [boolToZ2_xor, parityBits_eq_sum, parityBits_eq_sum, parityBits_eq_sum,
                  ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun t _ => by rw [Nat.testBit_xor, boolToZ2_xor]
            rw [hpar, hi, hp p (List.mem_cons_self ..)]; rfl
          · exact hi
    apply hfold _ 0
    · intro p hp
      have hp1 : p.1 ∈ cert.qstarBasis.map Prod.fst := mem_of_mem_zipIdx _ 0 p hp
      obtain ⟨⟨b, u, v⟩, hbq, hb_eq⟩ := List.mem_map.mp hp1
      have hkill := List.all_eq_true.mp hlam_all.2 (b, u, v) hbq
      rw [← hb_eq]; simpa using hkill
    · have : lam &&& 0 = 0 := by simp
      rw [this]; apply boolToZ2_inj; rw [parityBits_eq_sum]; simp [boolToZ2]
  have hProper : ¬ A ≤ rk2Closure A := by
    intro hAle
    obtain ⟨lam, rest, hcons⟩ := List.exists_cons_of_ne_nil cert.hLamsValid.1
    have hlam_mem : lam ∈ cert.candLams := by rw [hcons]; exact List.mem_cons_self ..
    have hlam_v := List.all_eq_true.mp cert.hLamsValid.2 lam hlam_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlam_v
    have hex_r0 : ∃ r₀ : Fin r₁, lam.testBit r₀.val = true := by
      by_contra hall; push Not at hall
      have h0 : lam = 0 := by
        apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.zero_testBit]
        by_cases ht : t < r₁
        · exact Bool.eq_false_iff.mpr (hall ⟨t, ht⟩)
        · exact Nat.testBit_lt_two_pow (hlam_v.1.2.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
      omega
    obtain ⟨r₀, hr₀⟩ := hex_r0
    have hmem : quadFunOfMask d (qms r₀) ∈ certVstar cert := by
      rw [← hVstar_eq]; apply hAle
      rw [← qCombMask_single qms r₀]; exact quadFunOfMask_qCombMask_mem_ambient qms _
    rcases Submodule.mem_sup.mp hmem with ⟨a, ha, q, hq, heq⟩
    have hq_dot : ∃ m : Fin r₁ → ZMod 2, q = quadFunOfMask d (qCombMask qms (natOfMask m)) ∧
        dotProduct (maskOfNat r₁ lam) m = 0 := by
      refine Submodule.span_induction
        (p := fun v _ => ∃ m : Fin r₁ → ZMod 2, v = quadFunOfMask d (qCombMask qms (natOfMask m)) ∧
          dotProduct (maskOfNat r₁ lam) m = 0) ?_ ?_ ?_ ?_ hq
      · rintro _ ⟨m0, hm0_in, rfl⟩
        refine ⟨maskOfNat r₁ m0.val, ?_, ?_⟩
        · rw [natOfMask_maskOfNat m0.isLt]
        · rw [dotProduct_maskOfNat, hLam_kill_qstar lam hlam_mem m0 hm0_in]; rfl
      · exact ⟨0, by rw [quadFunOfMask_qCombMask]; simp, by simp [dotProduct]⟩
      · rintro _ _ _ _ ⟨m₁, rfl, h1⟩ ⟨m₂, rfl, h2⟩
        refine ⟨m₁ + m₂, ?_, by rw [dotProduct_add, h1, h2, add_zero]⟩
        rw [quadFunOfMask_qCombMask, quadFunOfMask_qCombMask, quadFunOfMask_qCombMask, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by rw [Pi.add_apply, add_smul]
      · rintro c _ _ ⟨m, rfl, h1⟩
        refine ⟨c • m, ?_, by rw [dotProduct_smul, h1, smul_zero]⟩
        rw [quadFunOfMask_qCombMask, quadFunOfMask_qCombMask, Finset.smul_sum]
        exact Finset.sum_congr rfl fun r _ => by rw [Pi.smul_apply, smul_assoc]
    obtain ⟨m, rfl, hmdot⟩ := hq_dot
    have hsingle : quadFunOfMask d (qms r₀) =
        quadFunOfMask d (qCombMask qms (natOfMask (Pi.single r₀ (1 : ZMod 2)))) := by
      rw [quadFunOfMask_qCombMask, Finset.sum_eq_single r₀]
      · simp
      · intro s _ hs; simp [Pi.single_eq_of_ne hs]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hmeq : m = Pi.single r₀ 1 :=
      quadFunOfMask_inj_on_qms cert.hIndep hBounds ha (Submodule.zero_mem _)
        (by rw [add_zero, ← hsingle, add_comm, heq])
    rw [hmeq] at hmdot
    have h1 : dotProduct (maskOfNat r₁ lam) (Pi.single r₀ (1 : ZMod 2)) = 1 := by
      unfold dotProduct; rw [Finset.sum_eq_single r₀]
      · simp [maskOfNat, hr₀, boolToZ2]
      · intro s _ hs; simp [Pi.single_eq_of_ne hs]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [h1] at hmdot; exact one_ne_zero hmdot
  refine ⟨hProper, ?_⟩
  -- Now prove Case 1 for any `g = u * v ∈ polySubspace d 2 \ A`!
  intro u hu v hv hg_notA hg_deg2
  set g := u * v
  set Ag := A ⊔ Submodule.span (ZMod 2) {g}
  have hV_le_A : rk2Closure A ≤ A := rk2Closure_le le_sup_left
  have hg_prod : ∃ a b : F2Fun d, a ∈ affineSubspace d ∧ b ∈ affineSubspace d ∧ g = a * b := by
    rcases quad_prod_rigidity u v (hP2 (hV_le_A hu)) (hP2 (hV_le_A hv)) hg_deg2 with h | ⟨α, β, c, heq⟩
    · exact h
    · exfalso; apply hg_notA
      change u * v ∈ A; rw [heq]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ α (hV_le_A hu))
        (Submodule.smul_mem _ β (hV_le_A hv)))
        (Submodule.smul_mem _ c (Submodule.mem_sup_left (one_mem_affineSubspace d)))
  obtain ⟨ga, gb, hga, hgb, hgeq⟩ := hg_prod
  obtain ⟨ca, wa, rfl⟩ := affineSubspace_eq_const_add_linForm hga
  obtain ⟨cb, wb, rfl⟩ := affineSubspace_eq_const_add_linForm hgb
  have hgrk2 : HasAltRankLe 2 (altMat g) := by
    rw [hgeq]; exact hasAltRankLe_aff_mul_aff
      (Submodule.add_mem _ (constFun_mem_affineSubspace _) (linForm_mem_affineSubspace _))
      (Submodule.add_mem _ (constFun_mem_affineSubspace _) (linForm_mem_affineSubspace _))
  have halt_g : altMat g = altMat (linForm wa * linForm wb) := by
    have hrew : g = linForm wa * linForm wb + (ca • linForm wb + cb • linForm wa + constFun (ca * cb)) := by
      rw [hgeq]; funext x; simp [constFun]; ring
    have haff : ca • linForm wb + cb • linForm wa + constFun (ca * cb) ∈ affineSubspace d :=
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))
        (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))) (constFun_mem_affineSubspace _)
    rw [hrew, altMat_add, altMat_eq_zero_of_affine haff, add_zero]
  -- Step 1: Exhibit `lam ∈ cert.candLams` killing every `m` with `rk(Q(m)) ≤ 2 ∨ rk(Q(m) + g) ≤ 2`!
  have hex_lam : ∃ lam ∈ cert.candLams,
      ∀ m : Fin r₁ → ZMod 2,
        HasAltRankLe 2 (altMat (quadFunOfMask d (qCombMask qms (natOfMask m)))) ∨
        HasAltRankLe 2 (altMat (quadFunOfMask d (qCombMask qms (natOfMask m)) + g)) →
        dotProduct (maskOfNat r₁ lam) m = 0 := by
    have hnot_m6 : ∀ m : Fin r₁ → ZMod 2,
        HasAltRankLe 2 (altMat (quadFunOfMask d (qCombMask qms (natOfMask m)) + g)) →
        cert.minors6.any (fun ⟨i0, i1, i2, i3, i4, i5⟩ =>
          pf6Bool d (qCombMask qms (natOfMask m)) i0 i1 i2 i3 i4 i5) = false := by
      intro m h2
      by_contra htrue
      have ht : cert.minors6.any (fun ⟨i0, i1, i2, i3, i4, i5⟩ =>
          pf6Bool d (qCombMask qms (natOfMask m)) i0 i1 i2 i3 i4 i5) = true := by
        cases hx : cert.minors6.any _ <;> simp_all
      rw [List.any_eq_true] at ht
      obtain ⟨⟨i0, i1, i2, i3, i4, i5⟩, _, hpf6⟩ := ht
      apply pf6Bool_to_not_hasAltRankLe4 i0 i1 i2 i3 i4 i5 hpf6
      have hrew : quadFunOfMask d (qCombMask qms (natOfMask m)) =
          (quadFunOfMask d (qCombMask qms (natOfMask m)) + g) + g := by
        rw [add_assoc, f2fun_add_self, add_zero]
      rw [hrew, altMat_add]
      exact hasAltRankLe_add h2 hgrk2
    have hdot_of_par : ∀ (lam : ℕ) (m : Fin r₁ → ZMod 2),
        parityBits r₁ (lam &&& natOfMask m) = false → dotProduct (maskOfNat r₁ lam) m = 0 := by
      intro lam m hp
      rw [← maskOfNat_natOfMask m, dotProduct_maskOfNat, hp]; rfl
    by_cases hempty : cert.rk4Entries.isEmpty = true
    · -- **Mode 1 (`universal_lambda`)**
      obtain ⟨lam, rest, hcons⟩ := List.exists_cons_of_ne_nil cert.hLamsValid.1
      refine ⟨lam, by rw [hcons]; exact List.mem_cons_self .., fun m hm => ?_⟩
      apply hdot_of_par
      by_cases hqs : inDualKernel r₁ cert.qstarChecks (natOfMask m) = true
      · exact hLam_kill_qstar lam (by rw [hcons]; exact List.mem_cons_self ..) ⟨natOfMask m, natOfMask_lt m⟩ hqs
      · have hqsf : inDualKernel r₁ cert.qstarChecks (natOfMask m) = false := by
          cases hx : inDualKernel r₁ cert.qstarChecks (natOfMask m) <;> simp_all
        rcases hm with hr2 | hr2g
        · exfalso
          have hpf := cert.hMinors4 ⟨natOfMask m, natOfMask_lt m⟩ hqsf
          rw [List.any_eq_true] at hpf
          obtain ⟨⟨a0, b0, c0, e0⟩, _, hpf_true⟩ := hpf
          exact pf4Bool_to_not_hasAltRankLe2 a0 b0 c0 e0 hpf_true hr2
        · have hchk := cert.hCase1Check.1 ⟨natOfMask m, natOfMask_lt m⟩ hqsf (hnot_m6 m hr2g)
          rw [hcons] at hchk; simp only [hempty, ↓reduceIte, Bool.not_eq_true'] at hchk
          exact hchk
    · -- **Mode 2 (`ch1_lambdas`)**
      have hne_empty : cert.rk4Entries.isEmpty = false := Bool.eq_false_iff.mpr hempty
      rcases cert.hCase1Check.2 with hcontra | ⟨hent_ok, hch1_ok⟩
      · exact absurd hcontra hempty
      by_cases hex_m0 : ∃ m₀ : Fin r₁ → ZMod 2,
          inDualKernel r₁ cert.qstarChecks (natOfMask m₀) = false ∧
          HasAltRankLe 2 (altMat (quadFunOfMask d (qCombMask qms (natOfMask m₀)) + g))
      · obtain ⟨m₀, hm₀_out, hm₀_rk2⟩ := hex_m0
        have hm₀_m6 := hnot_m6 m₀ hm₀_rk2
        have hm₀_in_ent : cert.rk4Entries.any (fun e => e.m == natOfMask m₀) = true := by
          have hchk := cert.hCase1Check.1 ⟨natOfMask m₀, natOfMask_lt m₀⟩ hm₀_out hm₀_m6
          obtain ⟨lam, rest, hcons⟩ := List.exists_cons_of_ne_nil cert.hLamsValid.1
          rw [hcons] at hchk
          simp only [hne_empty, Bool.false_eq_true, ↓reduceIte] at hchk
          exact hchk
        obtain ⟨e₁, he₁_mem, he₁_eq⟩ := List.any_eq_true.mp hm₀_in_ent
        rw [beq_iff_eq] at he₁_eq
        -- Prove `altMat g ≠ 0` (since `g ∉ A` and `affineSubspace ≤ A`)
        have hg_ne0 : altMat g ≠ 0 := fun h0 =>
          hg_notA (Submodule.mem_sup_left (mem_affineSubspace_of_altMat_eq_zero hg_deg2 h0))
        have hwa_ne : wa ≠ 0 := by
          intro h0; apply hg_ne0; rw [halt_g, h0, linForm_zero, zero_mul]; exact altMat_eq_zero_of_affine (Submodule.zero_mem _)
        have hwb_ne : wb ≠ 0 := by
          intro h0; apply hg_ne0; rw [halt_g, h0, linForm_zero, mul_zero]; exact altMat_eq_zero_of_affine (Submodule.zero_mem _)
        have hwab_ne : wa ≠ wb := by
          intro h0; apply hg_ne0; rw [halt_g, h0, f2fun_mul_self]; exact altMat_eq_zero_of_affine (linForm_mem_affineSubspace _)
        -- By `colSpace_le_of_add_eq_rk4`: `colSpace (altMat g) ≤ colSpace (altMat (Q(m₀)))`!
        have hm₀_ge4 : 4 ≤ Module.finrank (ZMod 2) (colSpace (altMat (quadFunOfMask d (qCombMask qms (natOfMask m₀))))) := by
          have hpf := cert.hMinors4 ⟨natOfMask m₀, natOfMask_lt m₀⟩ hm₀_out
          rw [List.any_eq_true] at hpf
          obtain ⟨⟨a0, b0, c0, e0⟩, _, hpf_true⟩ := hpf
          have hnot2 := pf4Bool_to_not_hasAltRankLe2 a0 b0 c0 e0 hpf_true
          -- Even rank of alternating matrix? Actually `pf4_det_ne_zero` ALREADY gives `4 ≤ finrank`!
          have hpfz : pf4Z2 (altMat (quadFunOfMask d (qCombMask qms (natOfMask m₀)))) a0 b0 c0 e0 = 1 := by
            unfold pf4Z2; simp only [altMat_quadFunOfMask, ← boolToZ2_and, ← boolToZ2_xor]
            change boolToZ2 (pf4Bool d (qCombMask qms (natOfMask m₀)) a0 b0 c0 e0) = 1
            dsimp only at hpf_true; rw [hpf_true]; rfl
          exact finrank_colSpace_ge_of_submatrix_det_ne_zero _ ![a0, b0, c0, e0] ![a0, b0, c0, e0]
            (pf4_det_ne_zero _ (altMat_symm _) (altMat_diag _) ![a0, b0, c0, e0] hpfz)
        have hadd_eq : altMat (quadFunOfMask d (qCombMask qms (natOfMask m₀))) =
            altMat (quadFunOfMask d (qCombMask qms (natOfMask m₀)) + g) + altMat g := by
          rw [altMat_add, add_assoc]; ext i j; simp [z2_add_self]
        have hcol_le := colSpace_le_of_add_eq_rk4 hadd_eq hm₀_ge4 hm₀_rk2 hgrk2
        have hcol_g : colSpace (altMat g) = Submodule.span (ZMod 2) ({wa, wb} : Set (Fin d → ZMod 2)) := by
          rw [halt_g]
          have hent : ∀ i j : Fin d, altMat (linForm wa * linForm wb) i j = wa i * wb j + wa j * wb i := by
            intro i j
            have h1 := linForm_mul_linForm_eq_quadFunOfMask_add d (natOfMask wa) (natOfMask wb)
            rw [maskOfNat_natOfMask wa, maskOfNat_natOfMask wb] at h1
            have h2 := congrFun (congrFun (congrArg altMat h1) i) j
            rw [altMat_add, altMat_eq_zero_of_affine (linForm_mem_affineSubspace _), add_zero,
                altMat_quadFunOfMask, quadBit_wedgeQMask] at h2
            simpa only [boolToZ2_xor, boolToZ2_and, testBit_natOfMask, maskOfNat,
              show ∀ x : ZMod 2, boolToZ2 (decide (x = 1)) = x from fun x => by
                rcases z2_eq_0_or_1 x with rfl | rfl <;> decide] using h2
          apply le_antisymm
          · apply Submodule.span_le.mpr
            rintro _ ⟨j, rfl⟩
            have hcolj : (fun i => altMat (linForm wa * linForm wb) i j) = wb j • wa + wa j • wb := by
              funext i; simp only [hent i j, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            dsimp only
            rw [hcolj]
            exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert wa _)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem wa (Set.mem_singleton wb))))
          · have hcol_mem : ∀ j : Fin d, wb j • wa + wa j • wb ∈ colSpace (altMat (linForm wa * linForm wb)) := fun j => by
              have hcolj : wb j • wa + wa j • wb = fun i => altMat (linForm wa * linForm wb) i j := by
                funext i; simp only [hent i j, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
              rw [hcolj]; exact Submodule.subset_span ⟨j, rfl⟩
            have hne_idx : ∃ j₁ : Fin d, wa j₁ ≠ wb j₁ := by
              by_contra hall; push Not at hall; exact hwab_ne (funext hall)
            obtain ⟨j₁, hj₁⟩ := hne_idx
            apply Submodule.span_le.mpr
            intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
            rcases z2_eq_0_or_1 (wa j₁) with ha0 | ha1 <;> rcases z2_eq_0_or_1 (wb j₁) with hb0 | hb1
            · exact absurd (ha0.trans hb0.symm) hj₁
            · have hwa_in : wa ∈ colSpace (altMat (linForm wa * linForm wb)) := by
                simpa [ha0, hb1] using hcol_mem j₁
              have hex_a : ∃ j₂ : Fin d, wa j₂ = 1 := by
                by_contra hall; push Not at hall
                apply hwa_ne; funext j; rcases z2_eq_0_or_1 (wa j) with h | h; exact h; exact absurd h (hall j)
              obtain ⟨j₂, hj₂⟩ := hex_a
              have hwb_in : wb ∈ colSpace (altMat (linForm wa * linForm wb)) := by
                have hc2 := hcol_mem j₂
                rcases z2_eq_0_or_1 (wb j₂) with hb20 | hb21
                · simpa [hj₂, hb20] using hc2
                · have hsum : wa + wb ∈ colSpace (altMat (linForm wa * linForm wb)) := by
                    simpa [hj₂, hb21] using hc2
                  have hrew : wa + (wa + wb) = wb := by funext i; simp [← add_assoc, z2_add_self]
                  have hmem := Submodule.add_mem _ hwa_in hsum
                  rwa [hrew] at hmem
              rcases hv with rfl | rfl; exact hwa_in; exact hwb_in
            · have hwb_in : wb ∈ colSpace (altMat (linForm wa * linForm wb)) := by
                simpa [ha1, hb0] using hcol_mem j₁
              have hex_b : ∃ j₂ : Fin d, wb j₂ = 1 := by
                by_contra hall; push Not at hall
                apply hwb_ne; funext j; rcases z2_eq_0_or_1 (wb j) with h | h; exact h; exact absurd h (hall j)
              obtain ⟨j₂, hj₂⟩ := hex_b
              have hwa_in : wa ∈ colSpace (altMat (linForm wa * linForm wb)) := by
                have hc2 := hcol_mem j₂
                rcases z2_eq_0_or_1 (wa j₂) with ha20 | ha21
                · simpa [hj₂, ha20] using hc2
                · have hsum : wa + wb ∈ colSpace (altMat (linForm wa * linForm wb)) := by
                    simpa [hj₂, ha21] using hc2
                  have hrew : (wa + wb) + wb = wa := by funext i; simp [add_assoc, z2_add_self]
                  have hmem := Submodule.add_mem _ hsum hwb_in
                  rwa [hrew] at hmem
              rcases hv with rfl | rfl; exact hwa_in; exact hwb_in
            · exact absurd (ha1.trans hb1.symm) hj₁
        have he₁_chk := List.all_eq_true.mp hent_ok e₁ he₁_mem
        unfold checkRk4Entry at he₁_chk; dsimp only at he₁_chk
        have hspan4 : colSpace (altMat (quadFunOfMask d (qCombMask qms e₁.m))) ≤
            Submodule.span (ZMod 2) ({maskOfNat d e₁.b0, maskOfNat d e₁.b1, maskOfNat d e₁.b2, maskOfNat d e₁.b3} : Set _) := by
          apply colSpace_le_span4_of_rows
          intro i
          have hi := List.all_eq_true.mp he₁_chk i (List.mem_finRange i)
          rw [Bool.and_eq_true, List.any_eq_true] at hi
          obtain ⟨c, _, hc⟩ := hi.1
          exact ⟨c, beq_iff_eq.mp hc⟩
        rw [he₁_eq] at hspan4
        have hwa_mem : wa ∈ Submodule.span (ZMod 2) ({maskOfNat d e₁.b0, maskOfNat d e₁.b1, maskOfNat d e₁.b2, maskOfNat d e₁.b3} : Set _) :=
          hspan4 (hcol_le (hcol_g.symm ▸ Submodule.subset_span (Set.mem_insert wa _)))
        have hwb_mem : wb ∈ Submodule.span (ZMod 2) ({maskOfNat d e₁.b0, maskOfNat d e₁.b1, maskOfNat d e₁.b2, maskOfNat d e₁.b3} : Set _) :=
          hspan4 (hcol_le (hcol_g.symm ▸ Submodule.subset_span (Set.mem_insert_of_mem wa (Set.mem_singleton wb))))
        obtain ⟨ca', hca'⟩ := maskOfNat_mem_span4_iff hwa_mem
        obtain ⟨cb', hcb'⟩ := maskOfNat_mem_span4_iff hwb_mem
        have hca_ne : ca'.val ≠ 0 := fun h0 => hwa_ne (by
          have h0' : ca' = 0 := Fin.ext h0; rw [hca', h0']; funext j; simp [maskOfNat, linComb4, boolToZ2])
        have hcb_ne : cb'.val ≠ 0 := fun h0 => hwb_ne (by
          have h0' : cb' = 0 := Fin.ext h0; rw [hcb', h0']; funext j; simp [maskOfNat, linComb4, boolToZ2])
        have hcab_ne : ca' ≠ cb' := fun h => hwab_ne (by rw [hca', hcb', h])
        obtain ⟨⟨c1, c2⟩, hp_mem, hp_rel⟩ := exists_canonPlane16_of_indep ca' cb' hca_ne hcb_ne hcab_ne
        set u := linComb4 e₁.b0 e₁.b1 e₁.b2 e₁.b3 c1
        set v := linComb4 e₁.b0 e₁.b1 e₁.b2 e₁.b3 c2
        have hrel_uv : (linComb4 e₁.b0 e₁.b1 e₁.b2 e₁.b3 ca' = u ∧ linComb4 e₁.b0 e₁.b1 e₁.b2 e₁.b3 cb' = v) ∨
            (linComb4 e₁.b0 e₁.b1 e₁.b2 e₁.b3 ca' = v ∧ linComb4 e₁.b0 e₁.b1 e₁.b2 e₁.b3 cb' = u) ∨
            (linComb4 e₁.b0 e₁.b1 e₁.b2 e₁.b3 ca' = u ∧ linComb4 e₁.b0 e₁.b1 e₁.b2 e₁.b3 cb' = u ^^^ v) ∨
            (linComb4 e₁.b0 e₁.b1 e₁.b2 e₁.b3 cb' = u ∧ linComb4 e₁.b0 e₁.b1 e₁.b2 e₁.b3 ca' = u ^^^ v) ∨
            (linComb4 e₁.b0 e₁.b1 e₁.b2 e₁.b3 ca' = v ∧ linComb4 e₁.b0 e₁.b1 e₁.b2 e₁.b3 cb' = u ^^^ v) ∨
            (linComb4 e₁.b0 e₁.b1 e₁.b2 e₁.b3 cb' = v ∧ linComb4 e₁.b0 e₁.b1 e₁.b2 e₁.b3 ca' = u ^^^ v) := by
          rcases hp_rel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, by rw [linComb4_xor]; congr 1; exact Fin.ext h⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [linComb4_xor]; congr 1; exact Fin.ext h⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [linComb4_xor]; congr 1; exact Fin.ext h⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by rw [linComb4_xor]; congr 1; exact Fin.ext h⟩))))
        have halt_g_eq : altMat g = altMat (quadFunOfMask d (wedgeQMask d u v)) := by
          rw [halt_g, hca', hcb']; exact altMat_linForm_wedge_eq_of_span2 hrel_uv
        have huv_in_colg : maskOfNat d u ∈ colSpace (altMat g) ∧ maskOfNat d v ∈ colSpace (altMat g) := by
          have hmem_span : ∀ x : Fin d → ZMod 2,
              (x = wa ∨ x = wb ∨ x = wa + wb) → x ∈ colSpace (altMat g) := by
            intro x hx; rw [hcol_g]
            rcases hx with hx | hx | hx
            · rw [hx]; exact Submodule.subset_span (Set.mem_insert wa _)
            · rw [hx]; exact Submodule.subset_span (Set.mem_insert_of_mem wa (Set.mem_singleton wb))
            · rw [hx]; exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert wa _))
                (Submodule.subset_span (Set.mem_insert_of_mem wa (Set.mem_singleton wb)))
          have hmask_xor : ∀ x y : ℕ, maskOfNat d (x ^^^ y) = maskOfNat d x + maskOfNat d y := fun x y => by
            funext j; simp [maskOfNat, Nat.testBit_xor, boolToZ2_xor]
          have h2 : (2 : ZMod 2) = 0 := rfl
          rcases hrel_uv with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩
          · exact ⟨hmem_span _ (Or.inl (by rw [hca', h1])), hmem_span _ (Or.inr (Or.inl (by rw [hcb', h2'])))⟩
          · exact ⟨hmem_span _ (Or.inr (Or.inl (by rw [hcb', h2']))), hmem_span _ (Or.inl (by rw [hca', h1]))⟩
          · refine ⟨hmem_span _ (Or.inl (by rw [hca', h1])), hmem_span _ (Or.inr (Or.inr ?_))⟩
            rw [hca', hcb', h1, h2', hmask_xor]; funext j; simp only [Pi.add_apply]; ring_nf; simp [h2]
          · refine ⟨hmem_span _ (Or.inr (Or.inl (by rw [hcb', h1]))), hmem_span _ (Or.inr (Or.inr ?_))⟩
            rw [hca', hcb', h1, h2', hmask_xor]; funext j; simp only [Pi.add_apply]; ring_nf; simp [h2]
          · refine ⟨hmem_span _ (Or.inr (Or.inr ?_)), hmem_span _ (Or.inl (by rw [hca', h1]))⟩
            rw [hca', hcb', h1, h2', hmask_xor]; funext j; simp only [Pi.add_apply]; ring_nf; simp [h2]
          · refine ⟨hmem_span _ (Or.inr (Or.inr ?_)), hmem_span _ (Or.inr (Or.inl (by rw [hcb', h1])))⟩
            rw [hca', hcb', h1, h2', hmask_xor]; funext j; simp only [Pi.add_apply]; ring_nf; simp [h2]
        -- Extract `lam ∈ cert.candLams` from `hch1_ok` for `(e₁, (c1, c2))`!
        have hp_ok := List.all_eq_true.mp (List.all_eq_true.mp hch1_ok e₁ he₁_mem) (c1, c2) hp_mem
        dsimp only at hp_ok
        obtain ⟨lam, hlam_mem, hlam_all⟩ := List.any_eq_true.mp hp_ok
        refine ⟨lam, hlam_mem, fun m hm => ?_⟩
        apply hdot_of_par
        by_cases hqs : inDualKernel r₁ cert.qstarChecks (natOfMask m) = true
        · exact hLam_kill_qstar lam hlam_mem ⟨natOfMask m, natOfMask_lt m⟩ hqs
        · have hqsf : inDualKernel r₁ cert.qstarChecks (natOfMask m) = false := by
            cases hx : inDualKernel r₁ cert.qstarChecks (natOfMask m) <;> simp_all
          rcases hm with hr2 | hr2g
          · exfalso
            have hpf := cert.hMinors4 ⟨natOfMask m, natOfMask_lt m⟩ hqsf
            rw [List.any_eq_true] at hpf
            obtain ⟨⟨a0, b0, c0, e0⟩, _, hpf_true⟩ := hpf
            exact pf4Bool_to_not_hasAltRankLe2 a0 b0 c0 e0 hpf_true hr2
          · -- `m ∉ Q*` and `HasAltRankLe 2 (Q(m) + g)` ⇒ `m ∈ rk4Entries`!
            have hm_m6 := hnot_m6 m hr2g
            have hm_in_ent : cert.rk4Entries.any (fun e => e.m == natOfMask m) = true := by
              have hchk := cert.hCase1Check.1 ⟨natOfMask m, natOfMask_lt m⟩ hqsf hm_m6
              obtain ⟨lam0, rest0, hcons0⟩ := List.exists_cons_of_ne_nil cert.hLamsValid.1
              rw [hcons0] at hchk
              have hne_empty : cert.rk4Entries.isEmpty = false := by
                cases he : cert.rk4Entries.isEmpty
                · rfl
                · rw [List.isEmpty_iff] at he; rw [he] at he₁_mem; simp at he₁_mem
              simp only [hne_empty, Bool.false_eq_true, ↓reduceIte] at hchk
              exact hchk
            obtain ⟨e₂, he₂_mem, he₂_eq⟩ := List.any_eq_true.mp hm_in_ent
            rw [beq_iff_eq] at he₂_eq
            by_contra hpar_ne
            have hpar : parityBits r₁ (lam &&& e₂.m) = true := by
              rw [he₂_eq]; cases hx : parityBits r₁ (lam &&& natOfMask m) <;> simp_all
            -- Show `inKerList d e₂.ker u = true` and `inKerList d e₂.ker v = true`!
            have hm_ge4 : 4 ≤ Module.finrank (ZMod 2) (colSpace (altMat (quadFunOfMask d (qCombMask qms (natOfMask m))))) := by
              have hpf := cert.hMinors4 ⟨natOfMask m, natOfMask_lt m⟩ hqsf
              rw [List.any_eq_true] at hpf
              obtain ⟨⟨a0, b0, c0, e0⟩, _, hpf_true⟩ := hpf
              have hpfz : pf4Z2 (altMat (quadFunOfMask d (qCombMask qms (natOfMask m)))) a0 b0 c0 e0 = 1 := by
                unfold pf4Z2; simp only [altMat_quadFunOfMask, ← boolToZ2_and, ← boolToZ2_xor]
                change boolToZ2 (pf4Bool d (qCombMask qms (natOfMask m)) a0 b0 c0 e0) = 1
                dsimp only at hpf_true; rw [hpf_true]; rfl
              exact finrank_colSpace_ge_of_submatrix_det_ne_zero _ ![a0, b0, c0, e0] ![a0, b0, c0, e0]
                (pf4_det_ne_zero _ (altMat_symm _) (altMat_diag _) ![a0, b0, c0, e0] hpfz)
            have hadd_eq2 : altMat (quadFunOfMask d (qCombMask qms (natOfMask m))) =
                altMat (quadFunOfMask d (qCombMask qms (natOfMask m)) + g) + altMat g := by
              rw [altMat_add, add_assoc]; ext i j; simp [z2_add_self]
            have hcol_le2 := colSpace_le_of_add_eq_rk4 hadd_eq2 hm_ge4 hr2g hgrk2
            have he₂_chk := List.all_eq_true.mp hent_ok e₂ he₂_mem
            unfold checkRk4Entry at he₂_chk; dsimp only at he₂_chk
            have hker_ok : ∀ w : ℕ, maskOfNat d w ∈ colSpace (altMat (quadFunOfMask d (qCombMask qms e₂.m))) →
                inKerList d e₂.ker w = true := by
              intro w hw
              unfold inKerList; rw [List.all_eq_true]
              intro k hk
              have hdot0 : dotProduct (maskOfNat d k) (maskOfNat d w) = 0 := by
                apply dotProduct_zero_of_altRow_ann (fun i => ?_) hw
                have hi := List.all_eq_true.mp he₂_chk i (List.mem_finRange i)
                rw [Bool.and_eq_true] at hi
                have hk_ok := List.all_eq_true.mp hi.2 k hk
                simpa using hk_ok
              rw [dotProduct_maskOfNat] at hdot0
              have hf : parityBits d (k &&& w) = false := boolToZ2_inj (by simpa [boolToZ2] using hdot0)
              simp [hf]
            have hu_ker : inKerList d e₂.ker u = true := hker_ok u (by rw [he₂_eq]; exact hcol_le2 huv_in_colg.1)
            have hv_ker : inKerList d e₂.ker v = true := hker_ok v (by rw [he₂_eq]; exact hcol_le2 huv_in_colg.2)
            have he₂_pf := List.all_eq_true.mp hlam_all e₂ he₂_mem
            change (!parityBits r₁ (lam &&& e₂.m) || !inKerList d e₂.ker u || !inKerList d e₂.ker v ||
              pf4Bool d (qCombMask qms e₂.m ^^^ wedgeQMask d u v) e₂.q4.1 e₂.q4.2.1 e₂.q4.2.2.1 e₂.q4.2.2.2) = true at he₂_pf
            simp only [hpar, hu_ker, hv_ker, Bool.not_true, Bool.false_or] at he₂_pf
            have hnot2 := pf4Bool_to_not_hasAltRankLe2 e₂.q4.1 e₂.q4.2.1 e₂.q4.2.2.1 e₂.q4.2.2.2 he₂_pf
            apply hnot2
            rw [quadFunOfMask_xor, altMat_add, ← halt_g_eq, he₂_eq, ← altMat_add]
            exact hr2g
      · -- No `m₀ ∉ Q*` has `HasAltRankLe 2 (Q(m₀) + g)`: ANY `lam ∈ candLams` works!
        obtain ⟨lam, rest, hcons⟩ := List.exists_cons_of_ne_nil cert.hLamsValid.1
        refine ⟨lam, by rw [hcons]; exact List.mem_cons_self .., fun m hm => ?_⟩
        apply hdot_of_par
        by_cases hqs : inDualKernel r₁ cert.qstarChecks (natOfMask m) = true
        · exact hLam_kill_qstar lam (by rw [hcons]; exact List.mem_cons_self ..) ⟨natOfMask m, natOfMask_lt m⟩ hqs
        · have hqsf : inDualKernel r₁ cert.qstarChecks (natOfMask m) = false := by
            cases hx : inDualKernel r₁ cert.qstarChecks (natOfMask m) <;> simp_all
          exfalso
          rcases hm with hr2 | hr2g
          · have hpf := cert.hMinors4 ⟨natOfMask m, natOfMask_lt m⟩ hqsf
            rw [List.any_eq_true] at hpf
            obtain ⟨⟨a0, b0, c0, e0⟩, _, hpf_true⟩ := hpf
            exact pf4Bool_to_not_hasAltRankLe2 a0 b0 c0 e0 hpf_true hr2
          · exact hex_m0 ⟨m, hqsf, hr2g⟩
  -- Wait: fix that one `he : rk4Entries.isEmpty = true` unreachable branch above cleanly!
  -- Step 2: Finish Case 1 with `W = rk2Closure Ag`!
  obtain ⟨lam, hlam_mem, hlam_kill⟩ := hex_lam
  have hlam_v := List.all_eq_true.mp cert.hLamsValid.2 lam hlam_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlam_v
  refine ⟨rk2Closure Ag, ?_, ?_, ?_⟩
  · apply sup_le
    · apply sup_le le_sup_left
      apply Submodule.span_le.mpr
      rintro f ⟨hfA, a, b, ha, hb, rfl⟩
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨Submodule.mem_sup_left hfA, a, b, ha, hb, rfl⟩)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_sup_right (Submodule.subset_span
        ⟨Submodule.mem_sup_right (Submodule.subset_span rfl),
         constFun ca + linForm wa, constFun cb + linForm wb,
         Submodule.add_mem _ (constFun_mem_affineSubspace _) (linForm_mem_affineSubspace _),
         Submodule.add_mem _ (constFun_mem_affineSubspace _) (linForm_mem_affineSubspace _), hgeq⟩)
  · apply rk2Closure_isMulClosedIn (le_sup_left.trans le_sup_left)
    apply sup_le hP2
    rw [Submodule.span_singleton_le_iff_mem]; exact hg_deg2
  · let Hlam : Submodule (ZMod 2) (F2Fun d) :=
      affineSubspace d ⊔ Submodule.span (ZMod 2)
        { f : F2Fun d | ∃ m : Fin r₁ → ZMod 2, f = quadFunOfMask d (qCombMask qms (natOfMask m)) ∧
            dotProduct (maskOfNat r₁ lam) m = 0 }
    have hW_le : rk2Closure Ag ≤ Hlam ⊔ Submodule.span (ZMod 2) {g} := by
      apply sup_le (le_sup_left.trans le_sup_left)
      apply Submodule.span_le.mpr
      rintro f ⟨hfAg, a, b, ha, hb, rfl⟩
      rcases Submodule.mem_sup.mp hfAg with ⟨fA, hfA, sg, hsg, hfeq⟩
      obtain ⟨m, aff, haff, rfl⟩ := ambientSubspace_quadMapOfMasks_decomp hfA
      rcases Submodule.mem_span_singleton.mp hsg with ⟨c, rfl⟩
      have hdot : dotProduct (maskOfNat r₁ lam) m = 0 := by
        apply hlam_kill m
        rcases z2_eq_0_or_1 c with rfl | rfl
        · left
          rw [zero_smul, add_zero] at hfeq
          have halt : altMat (quadFunOfMask d (qCombMask qms (natOfMask m))) = altMat (a * b) := by
            rw [← hfeq, altMat_add, altMat_eq_zero_of_affine haff, add_zero]
          rw [halt]; exact hasAltRankLe_aff_mul_aff ha hb
        · right
          rw [one_smul] at hfeq
          have halt : altMat (quadFunOfMask d (qCombMask qms (natOfMask m)) + g) = altMat (a * b) := by
            have hsum : quadFunOfMask d (qCombMask qms (natOfMask m)) + g = a * b + aff := by
              have hadd := congrArg (· + aff) hfeq
              funext x; have hx := congrFun hadd x; simp only [Pi.add_apply] at hx ⊢
              calc quadFunOfMask d (qCombMask qms (natOfMask m)) x + g x
                  = quadFunOfMask d (qCombMask qms (natOfMask m)) x + aff x + g x + aff x := by
                      rw [add_assoc (quadFunOfMask d _ x), add_comm (aff x) (g x), ← add_assoc,
                        add_assoc _ (aff x) (aff x), z2_add_self, add_zero]
                _ = (a * b) x + aff x := hx
            rw [hsum, altMat_add, altMat_eq_zero_of_affine haff, add_zero]
          rw [halt]; exact hasAltRankLe_aff_mul_aff ha hb
      rw [← hfeq]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.add_mem _
          (Submodule.mem_sup_right (Submodule.subset_span ⟨m, rfl, hdot⟩))
          (Submodule.mem_sup_left haff)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.subset_span rfl)))
    intro hAle
    have hA_Hlam : A ≤ Hlam ⊔ Submodule.span (ZMod 2) {g} := hAle.trans hW_le
    have hHlam_le_A : Hlam ≤ A := by
      apply sup_le le_sup_left
      apply Submodule.span_le.mpr
      rintro _ ⟨m, rfl, _⟩; exact quadFunOfMask_qCombMask_mem_ambient qms _
    have hex_r0 : ∃ r₀ : Fin r₁, lam.testBit r₀.val = true := by
      by_contra hall; push Not at hall
      have h0 : lam = 0 := by
        apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.zero_testBit]
        by_cases ht : t < r₁
        · exact Bool.eq_false_iff.mpr (hall ⟨t, ht⟩)
        · exact Nat.testBit_lt_two_pow (hlam_v.1.2.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
      omega
    obtain ⟨r₀, hr₀⟩ := hex_r0
    have hmem : quadFunOfMask d (qms r₀) ∈ Hlam ⊔ Submodule.span (ZMod 2) {g} := by
      apply hA_Hlam; rw [← qCombMask_single qms r₀]; exact quadFunOfMask_qCombMask_mem_ambient qms _
    rcases Submodule.mem_sup.mp hmem with ⟨h, hh, sg, hsg, heq⟩
    rcases Submodule.mem_span_singleton.mp hsg with ⟨c, rfl⟩
    rcases z2_eq_0_or_1 c with rfl | rfl
    · rw [zero_smul, add_zero] at heq
      have hHlam_dot : ∀ f ∈ Hlam, ∃ m a, a ∈ affineSubspace d ∧
          f = quadFunOfMask d (qCombMask qms (natOfMask m)) + a ∧ dotProduct (maskOfNat r₁ lam) m = 0 := by
        intro f hf
        rcases Submodule.mem_sup.mp hf with ⟨a, ha, q, hq, rfl⟩
        have hq' : ∃ m, q = quadFunOfMask d (qCombMask qms (natOfMask m)) ∧ dotProduct (maskOfNat r₁ lam) m = 0 := by
          refine Submodule.span_induction
            (p := fun v _ => ∃ m, v = quadFunOfMask d (qCombMask qms (natOfMask m)) ∧
              dotProduct (maskOfNat r₁ lam) m = 0) ?_ ?_ ?_ ?_ hq
          · rintro _ ⟨m, rfl, hm⟩; exact ⟨m, rfl, hm⟩
          · exact ⟨0, by rw [quadFunOfMask_qCombMask]; simp, by simp [dotProduct]⟩
          · rintro _ _ _ _ ⟨m₁, rfl, h1⟩ ⟨m₂, rfl, h2⟩
            refine ⟨m₁ + m₂, ?_, by rw [dotProduct_add, h1, h2, add_zero]⟩
            rw [quadFunOfMask_qCombMask, quadFunOfMask_qCombMask, quadFunOfMask_qCombMask, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun r _ => by rw [Pi.add_apply, add_smul]
          · rintro r _ _ ⟨m, rfl, hm⟩
            refine ⟨r • m, ?_, by rw [dotProduct_smul, hm, smul_zero]⟩
            rw [quadFunOfMask_qCombMask, quadFunOfMask_qCombMask, Finset.smul_sum]
            exact Finset.sum_congr rfl fun s _ => by rw [Pi.smul_apply, smul_assoc]
        obtain ⟨m, rfl, hm⟩ := hq'
        exact ⟨m, a, ha, add_comm a _, hm⟩
      obtain ⟨m, a, ha, hmeq, hmdot⟩ := hHlam_dot h hh
      have hsingle : quadFunOfMask d (qms r₀) =
          quadFunOfMask d (qCombMask qms (natOfMask (Pi.single r₀ (1 : ZMod 2)))) := by
        rw [quadFunOfMask_qCombMask, Finset.sum_eq_single r₀]
        · simp
        · intro s _ hs; simp [Pi.single_eq_of_ne hs]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hmeq' : m = Pi.single r₀ 1 :=
        quadFunOfMask_inj_on_qms cert.hIndep hBounds ha (Submodule.zero_mem _)
          (by rw [add_zero, ← hsingle, ← hmeq, heq])
      rw [hmeq'] at hmdot
      have h1 : dotProduct (maskOfNat r₁ lam) (Pi.single r₀ (1 : ZMod 2)) = 1 := by
        unfold dotProduct; rw [Finset.sum_eq_single r₀]
        · simp [maskOfNat, hr₀, boolToZ2]
        · intro s _ hs; simp [Pi.single_eq_of_ne hs]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [h1] at hmdot; exact one_ne_zero hmdot
    · rw [one_smul] at heq
      apply hg_notA
      have hg_eq : g = h + quadFunOfMask d (qms r₀) := by
        funext x; have hx := congrFun heq x; simp only [Pi.add_apply] at hx ⊢
        calc g x = h x + (h x + g x) := by rw [← add_assoc, z2_add_self, zero_add]
          _ = h x + quadFunOfMask d (qms r₀) x := by rw [hx]
      rw [hg_eq]
      exact Submodule.add_mem _ (hHlam_le_A hh)
        (by rw [← qCombMask_single qms r₀]; exact quadFunOfMask_qCombMask_mem_ambient qms _)

/-! ## Section 4: Dual-Combination Linear Algebra & 10-Line Dual `T`-Matrix Soundness -/

/-- Generic dual-combination soundness over `ZMod 2`: if `V : Fin n → ZMod 2` satisfies every
row equation in a table `rowMask : α → ℕ` (`∑ j, row_j * V j = rhs`), then XOR-ing any list
of valid equations produces a valid equation! -/
theorem dualComb_xor_valid {n : ℕ} {α : Type*} (rowMask : α → ℕ) (rhs : α → Bool)
    (V : Fin n → ZMod 2)
    (heq : ∀ a : α, (∑ j : Fin n, boolToZ2 ((rowMask a).testBit j.val) * V j) = boolToZ2 (rhs a))
    (comb : List α) :
    (∑ j : Fin n, boolToZ2 ((comb.foldl (fun acc a => acc ^^^ rowMask a) 0).testBit j.val) * V j) =
      boolToZ2 (comb.foldl (fun acc a => xor acc (rhs a)) false) := by
  have hfold_bool : ∀ (l : List α) (ib : Bool),
      l.foldl (fun acc a => xor acc (rhs a)) ib = xor ib (l.foldl (fun acc a => xor acc (rhs a)) false) := by
    intro l; induction l with
    | nil => intro ib; cases ib <;> rfl
    | cons a tl ih =>
        intro ib; simp only [List.foldl_cons, ih (xor ib (rhs a)), ih (xor false (rhs a))]
        cases ib <;> cases rhs a <;> cases tl.foldl (fun acc a => xor acc (rhs a)) false <;> rfl
  have hfold_nat : ∀ (l : List α) (im : ℕ),
      l.foldl (fun acc a => acc ^^^ rowMask a) im = im ^^^ l.foldl (fun acc a => acc ^^^ rowMask a) 0 := by
    intro l; induction l with
    | nil => intro im; simp
    | cons a tl ih =>
        intro im
        rw [List.foldl_cons, List.foldl_cons, ih (im ^^^ rowMask a), ih (0 ^^^ rowMask a),
            Nat.zero_xor, Nat.xor_assoc]
  induction comb with
  | nil => simp [boolToZ2]
  | cons a tl ih =>
      rw [List.foldl_cons, List.foldl_cons, hfold_nat, hfold_bool, Nat.zero_xor]
      have hbf : xor false (rhs a) = rhs a := by cases rhs a <;> rfl
      rw [hbf]
      simp_rw [Nat.testBit_xor, boolToZ2_xor, add_mul, Finset.sum_add_distrib]
      rw [heq a, ih]

/-- Special homogeneous case of `dualComb_xor_valid` (`rhs = false`). -/
theorem dualComb_homog_valid {n : ℕ} {α : Type*} (rowMask : α → ℕ)
    (V : Fin n → ZMod 2)
    (heq : ∀ a : α, (∑ j : Fin n, boolToZ2 ((rowMask a).testBit j.val) * V j) = 0)
    (comb : List α) (target : ℕ)
    (hmatch : comb.foldl (fun acc a => acc ^^^ rowMask a) 0 = target) :
    (∑ j : Fin n, boolToZ2 (target.testBit j.val) * V j) = 0 := by
  rw [← hmatch]
  have h := dualComb_xor_valid rowMask (fun _ => false) V (fun a => by simpa [boolToZ2] using heq a) comb
  have hfold : ∀ (l : List α), l.foldl (fun acc _ => xor acc false) false = false := by
    intro l; induction l with | nil => rfl | cons _ _ ih => simp
  rw [h, hfold]; rfl

/-- Special inconsistency case of `dualComb_xor_valid` (XOR of rows = `0`, XOR of RHS = `true` → `False`). -/
theorem dualComb_inconsistent {n : ℕ} {α : Type*} (rowMask : α → ℕ) (rhs : α → Bool)
    (V : Fin n → ZMod 2)
    (heq : ∀ a : α, (∑ j : Fin n, boolToZ2 ((rowMask a).testBit j.val) * V j) = boolToZ2 (rhs a))
    (comb : List α)
    (hzero : comb.foldl (fun acc a => acc ^^^ rowMask a) 0 = 0)
    (hone : comb.foldl (fun acc a => xor acc (rhs a)) false = true) :
    False := by
  have h := dualComb_xor_valid rowMask rhs V heq comb
  rw [hzero, hone] at h
  simp [boolToZ2] at h

/-- **10-Line Dual `T`-Matrix Theorem (`pairDot_wedge_eq_zero_of_mulVec_eq_zero`):**
Given a symmetric zero-diagonal `d × d` mask `T : ℕ` (bits `0..C(d,2)-1`) and any `l, x : ℕ`,
if `T` annihilates `l` (`∀ i : Fin d, parityBits d (l &&& altRowNat d T i) = false`), then the
Frobenius pairing `parityBits (d*(d-1)/2) (T &&& wedgeQMask d l x)` is `false`! -/
theorem pairDot_wedge_eq_zero_of_mulVec_eq_zero {d T l x : ℕ}
    (hTl : ∀ i : Fin d, parityBits d (l &&& altRowNat d T i) = false) :
    parityBits (d * (d - 1) / 2) (T &&& wedgeQMask d l x) = false := by
  apply boolToZ2_inj
  rw [parityBits_eq_sum]
  change (∑ k : Fin (d * (d - 1) / 2), boolToZ2 ((T &&& wedgeQMask d l x).testBit k.val)) = 0
  have hsum_pairs :
      (∑ k : Fin (d * (d - 1) / 2), boolToZ2 ((T &&& wedgeQMask d l x).testBit k.val)) =
      ∑ i : Fin d, ∑ j : Fin d,
        if i.val < j.val then
          boolToZ2 (quadBit d T i j) *
            (boolToZ2 (l.testBit i.val) * boolToZ2 (x.testBit j.val) +
             boolToZ2 (l.testBit j.val) * boolToZ2 (x.testBit i.val))
        else 0 := by
    -- Bijection between `k : Fin (d*(d-1)/2)` and `{(i, j) : Fin d × Fin d | i < j}` via `pairIdx`!
    have hbij : ∀ k : Fin (d * (d - 1) / 2),
        boolToZ2 ((T &&& wedgeQMask d l x).testBit k.val) =
        ∑ i : Fin d, ∑ j : Fin d,
          if i.val < j.val ∧ pairIdx d i.val j.val = k.val then
            boolToZ2 (quadBit d T i j) *
              (boolToZ2 (l.testBit i.val) * boolToZ2 (x.testBit j.val) +
               boolToZ2 (l.testBit j.val) * boolToZ2 (x.testBit i.val))
          else 0 := by
      intro k
      obtain ⟨i₀, j₀, hij₀, hidx₀⟩ := exists_pairIdx_eq k.isLt
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · rw [ite_eq_left ⟨hij₀, hidx₀⟩, Nat.testBit_and, ← hidx₀,
              testBit_wedgeQMask hij₀ j₀.isLt]
          simp only [quadBit, hij₀, ↓reduceIte, boolToZ2_and, boolToZ2_xor]
        · intro j _ hjj
          have hcond : ¬ (i₀.val < j.val ∧ pairIdx d i₀.val j.val = k.val) := by
            rintro ⟨hlt, hidx⟩
            have h2 := pairIdx_inj hlt j.isLt hij₀ j₀.isLt (hidx.trans hidx₀.symm)
            exact hjj (Fin.ext h2.2)
          rw [ite_eq_right hcond]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro i _ hii
        refine Finset.sum_eq_zero fun j _ => ?_
        have hcond : ¬ (i.val < j.val ∧ pairIdx d i.val j.val = k.val) := by
          rintro ⟨hlt, hidx⟩
          have h2 := pairIdx_inj hlt j.isLt hij₀ j₀.isLt (hidx.trans hidx₀.symm)
          exact hii (Fin.ext h2.1)
        rw [ite_eq_right hcond]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hbij]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : i.val < j.val
    · rw [Finset.sum_eq_single ⟨pairIdx d i.val j.val, pairIdx_lt hlt j.isLt⟩]
      · simp [hlt]
      · intro k _ hk
        have hne : pairIdx d i.val j.val ≠ k.val := fun h => hk (Fin.ext h.symm)
        simp [hlt, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp [hlt]
  rw [hsum_pairs]
  have hsplit :
      (∑ i : Fin d, ∑ j : Fin d,
        if i.val < j.val then
          boolToZ2 (quadBit d T i j) *
            (boolToZ2 (l.testBit i.val) * boolToZ2 (x.testBit j.val) +
             boolToZ2 (l.testBit j.val) * boolToZ2 (x.testBit i.val))
        else 0) =
      ∑ j : Fin d, boolToZ2 (x.testBit j.val) *
        (∑ i : Fin d, boolToZ2 (l.testBit i.val) * boolToZ2 (quadBit d T i j)) := by
    have h1 : ∀ i j : Fin d,
        (if i.val < j.val then
          boolToZ2 (quadBit d T i j) *
            (boolToZ2 (l.testBit i.val) * boolToZ2 (x.testBit j.val) +
             boolToZ2 (l.testBit j.val) * boolToZ2 (x.testBit i.val))
        else 0) =
        (if i.val < j.val then boolToZ2 (quadBit d T i j) * boolToZ2 (l.testBit i.val) * boolToZ2 (x.testBit j.val) else 0) +
        (if i.val < j.val then boolToZ2 (quadBit d T i j) * boolToZ2 (l.testBit j.val) * boolToZ2 (x.testBit i.val) else 0) := by
      intro i j; split_ifs <;> ring
    simp_rw [h1, Finset.sum_add_distrib]
    have hswap :
        (∑ i : Fin d, ∑ j : Fin d, if i.val < j.val then
          boolToZ2 (quadBit d T i j) * boolToZ2 (l.testBit j.val) * boolToZ2 (x.testBit i.val) else 0) =
        ∑ i : Fin d, ∑ j : Fin d, if j.val < i.val then
          boolToZ2 (quadBit d T i j) * boolToZ2 (l.testBit i.val) * boolToZ2 (x.testBit j.val) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [quadBit_symm d T i j]
    rw [hswap, ← Finset.sum_add_distrib]
    have hcombine : ∀ i j : Fin d,
        (if i.val < j.val then boolToZ2 (quadBit d T i j) * boolToZ2 (l.testBit i.val) * boolToZ2 (x.testBit j.val) else 0) +
        (if j.val < i.val then boolToZ2 (quadBit d T i j) * boolToZ2 (l.testBit i.val) * boolToZ2 (x.testBit j.val) else 0) =
        boolToZ2 (x.testBit j.val) * (boolToZ2 (l.testBit i.val) * boolToZ2 (quadBit d T i j)) := by
      intro i j
      rcases lt_trichotomy i.val j.val with h | h | h
      · have h2 : ¬ j.val < i.val := by omega
        simp [h, h2]; ring
      · have heq : i = j := Fin.ext h; subst heq
        have h1 : ¬ i.val < i.val := by omega
        simp [quadBit_diag, boolToZ2]
      · have h1 : ¬ i.val < j.val := by omega
        simp [h, h1]; ring
    trans (∑ i : Fin d, ∑ j : Fin d,
        boolToZ2 (x.testBit j.val) * (boolToZ2 (l.testBit i.val) * boolToZ2 (quadBit d T i j)))
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hcombine i j
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
  rw [hsplit]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj0 : (∑ i : Fin d, boolToZ2 (l.testBit i.val) * boolToZ2 (quadBit d T i j)) = 0 := by
    have h := congrArg boolToZ2 (hTl j)
    rw [parityBits_eq_sum] at h
    have h0 : boolToZ2 false = 0 := rfl
    rw [h0] at h
    simpa only [Nat.testBit_and, boolToZ2_and, testBit_altRowNat, quadBit_symm d T j] using h
  rw [hj0, mul_zero]

/-- Pairing `parityBits (d*(d-1)/2) (T &&& q)` is additive in `q` (XOR). -/
theorem pairDot_xor (d T q₁ q₂ : ℕ) :
    parityBits (d * (d - 1) / 2) (T &&& (q₁ ^^^ q₂)) =
      xor (parityBits (d * (d - 1) / 2) (T &&& q₁))
          (parityBits (d * (d - 1) / 2) (T &&& q₂)) := by
  apply boolToZ2_inj
  rw [boolToZ2_xor, parityBits_eq_sum, parityBits_eq_sum, parityBits_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases T.testBit k.val <;> cases q₁.testBit k.val <;> cases q₂.testBit k.val <;> decide

/-- Soundness of Dual `T`-Matrix residue witness:
If `Q(mf) + r₀` has the SAME alternating matrix as `l_a * x_a + l_b * x_b`, AND `T` annihilates
`l_a` and `l_b`, then `pairDot T (Q(mf)) = pairDot T r₀`! -/
theorem pairDot_eq_of_altMat_eq_two_wedges {d r₁ T mf r₀ l_a x_a l_b x_b : ℕ}
    {qms : Fin r₁ → ℕ}
    (hTa : ∀ i : Fin d, parityBits d (l_a &&& altRowNat d T i) = false)
    (hTb : ∀ i : Fin d, parityBits d (l_b &&& altRowNat d T i) = false)
    (halt : altMat (quadFunOfMask d (qCombMask qms mf) + quadFunOfMask d r₀) =
            altMat (linForm (maskOfNat d l_a) * linForm (maskOfNat d x_a) +
                    linForm (maskOfNat d l_b) * linForm (maskOfNat d x_b))) :
    parityBits (d * (d - 1) / 2) (T &&& qCombMask qms mf) =
      parityBits (d * (d - 1) / 2) (T &&& r₀) := by
  have hbits : ∀ k : Fin (d * (d - 1) / 2),
      (qCombMask qms mf ^^^ r₀).testBit k.val =
      (wedgeQMask d l_a x_a ^^^ wedgeQMask d l_b x_b).testBit k.val := by
    intro k
    obtain ⟨i, j, hij, hidx⟩ := exists_pairIdx_eq k.isLt
    have h1 := congrFun (congrFun halt i) j
    rw [← quadFunOfMask_xor, altMat_quadFunOfMask, altMat_add,
      linForm_mul_linForm_eq_quadFunOfMask_add d l_a x_a,
      linForm_mul_linForm_eq_quadFunOfMask_add d l_b x_b,
      altMat_add, altMat_eq_zero_of_affine (linForm_mem_affineSubspace _), add_zero,
      altMat_add, altMat_eq_zero_of_affine (linForm_mem_affineSubspace _), add_zero,
      ← altMat_add, ← quadFunOfMask_xor, altMat_quadFunOfMask] at h1
    have hb := boolToZ2_inj h1
    simpa [quadBit, hij, hidx] using hb
  have hpeq : parityBits (d * (d - 1) / 2) (T &&& (qCombMask qms mf ^^^ r₀)) =
      parityBits (d * (d - 1) / 2) (T &&& (wedgeQMask d l_a x_a ^^^ wedgeQMask d l_b x_b)) := by
    apply boolToZ2_inj
    rw [parityBits_eq_sum, parityBits_eq_sum]
    refine Finset.sum_congr rfl fun k _ => by simp only [Nat.testBit_and, hbits k]
  rw [pairDot_xor, pairDot_xor, pairDot_wedge_eq_zero_of_mulVec_eq_zero hTa,
      pairDot_wedge_eq_zero_of_mulVec_eq_zero hTb] at hpeq
  cases h1 : parityBits (d * (d - 1) / 2) (T &&& qCombMask qms mf) <;>
    cases h2 : parityBits (d * (d - 1) / 2) (T &&& r₀) <;> simp_all

/-! ## Section 5: Universal Type-F Soundness (Tiers 1, 2, 3) -/

/-- Row bitmask (in `Fin r₁` coordinates) of the `deg4(-, q_y)` equation at 4-tuple `(a, b, c, e)`. -/
def typeFDeg4Row {d r₁ : ℕ} (qms : Fin r₁ → ℕ) (qy : ℕ) (q : Fin d × Fin d × Fin d × Fin d) : ℕ :=
  (List.finRange r₁).foldl (fun acc r =>
    if deg4Bit d (qms r) (qCombMask qms qy) q.1 q.2.1 q.2.2.1 q.2.2.2 then
      acc ^^^ (1 <<< r.val)
    else acc) 0

theorem testBit_typeFDeg4Row {d r₁ : ℕ} (qms : Fin r₁ → ℕ) (qy : ℕ)
    (q : Fin d × Fin d × Fin d × Fin d) (r : Fin r₁) :
    (typeFDeg4Row qms qy q).testBit r.val =
      deg4Bit d (qms r) (qCombMask qms qy) q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  unfold typeFDeg4Row
  have hfold : ∀ (l : List (Fin r₁)) (init : ℕ), l.Nodup →
      (l.foldl (fun acc s =>
        if deg4Bit d (qms s) (qCombMask qms qy) q.1 q.2.1 q.2.2.1 q.2.2.2 then
          acc ^^^ (1 <<< s.val)
        else acc) init).testBit r.val =
      xor (init.testBit r.val)
        (decide (r ∈ l) && deg4Bit d (qms r) (qCombMask qms qy) q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    intro l; induction l with
    | nil => intro init _; simp
    | cons s ss ih =>
        intro init hnd
        rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2]
        have h1 : ∀ (a : ℕ) (b : Bool),
            (if b then a ^^^ (1 <<< s.val) else a).testBit r.val =
            xor (a.testBit r.val) (b && decide (s.val = r.val)) := fun a b => by
          cases b
          · simp
          · simp only [↓reduceIte, Bool.true_and, Nat.testBit_xor, testBit_one_shiftLeft_base]
        rw [h1]
        by_cases hs : s = r
        · subst hs; simp [hnd.1]
        · have hne : s.val ≠ r.val := fun he => hs (Fin.ext he)
          simp [hne, Ne.symm hs]
  rw [hfold (List.finRange r₁) 0 (List.nodup_finRange r₁)]
  simp [List.mem_finRange]

/-- Check a single pure-`deg4` Type-F dual-combination witness proving `∀ c ∈ qtChecks, ⟨c, mf⟩ = 0`! -/
def checkTypeFDeg4 {d r₁ : ℕ} (qms : Fin r₁ → ℕ) (qtChecks : List ℕ) (qy : ℕ)
    (wits : List (List (Fin d × Fin d × Fin d × Fin d))) : Bool :=
  (wits.length == qtChecks.length) &&
  (qtChecks.zip wits).all (fun ⟨target, comb⟩ =>
    comb.all (fun ⟨a, b, c, e⟩ => decide (a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e)) &&
    (comb.foldl (fun acc q => acc ^^^ typeFDeg4Row qms qy q) 0 == target))

/-- Pure-`deg4` Type-F soundness: if `f * (y₀ + 1) = 0` with `f = Q(mf) + aff_f`,
`y₀ = Q(qy) + aff_y`, and `checkTypeFDeg4 qms qtChecks qy wits = true`, then
`inDualKernel r₁ qtChecks (natOfMask mf) = true`! -/
theorem typeF_deg4_forces_inDualKernel {d r₁ : ℕ} {qms : Fin r₁ → ℕ}
    {qtChecks : List ℕ} {qy : ℕ} {wits : List (List (Fin d × Fin d × Fin d × Fin d))}
    (hchk : checkTypeFDeg4 qms qtChecks qy wits = true)
    {mf : Fin r₁ → ZMod 2} {aff_f aff_y : F2Fun d}
    (haf : aff_f ∈ affineSubspace d) (hay : aff_y ∈ affineSubspace d)
    (hzero : (quadFunOfMask d (qCombMask qms (natOfMask mf)) + aff_f) *
             (quadFunOfMask d (qCombMask qms qy) + aff_y + 1) = 0) :
    inDualKernel r₁ qtChecks (natOfMask mf) = true := by
  have hprod_p3 : quadFunOfMask d (qCombMask qms (natOfMask mf)) *
      quadFunOfMask d (qCombMask qms qy) ∈ polySubspace d 3 := by
    have hrew : quadFunOfMask d (qCombMask qms (natOfMask mf)) * quadFunOfMask d (qCombMask qms qy) =
        quadFunOfMask d (qCombMask qms (natOfMask mf)) * (aff_y + 1) +
        aff_f * quadFunOfMask d (qCombMask qms qy) + aff_f * (aff_y + 1) := by
      funext x
      have hx := congrFun hzero x
      simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply, Pi.zero_apply] at hx ⊢
      have h1 : quadFunOfMask d (qCombMask qms (natOfMask mf)) x * quadFunOfMask d (qCombMask qms qy) x +
          (quadFunOfMask d (qCombMask qms (natOfMask mf)) x * (aff_y x + 1) +
           aff_f x * quadFunOfMask d (qCombMask qms qy) x + aff_f x * (aff_y x + 1)) = 0 := by
        calc _ = (quadFunOfMask d (qCombMask qms (natOfMask mf)) x + aff_f x) *
                (quadFunOfMask d (qCombMask qms qy) x + aff_y x + 1) := by ring
          _ = 0 := hx
      exact z2_eq_of_add_zero h1
    rw [hrew]
    have h1y : aff_y + 1 ∈ polySubspace d 1 :=
      affineSubspace_le_polySubspace le_rfl (Submodule.add_mem _ hay (one_mem_affineSubspace d))
    have h1f : aff_f ∈ polySubspace d 1 := affineSubspace_le_polySubspace le_rfl haf
    have hq_mf : quadFunOfMask d (qCombMask qms (natOfMask mf)) ∈ polySubspace d 2 :=
      quadFunOfMask_mem_polySubspace d (qCombMask qms (natOfMask mf))
    have hq_y : quadFunOfMask d (qCombMask qms qy) ∈ polySubspace d 2 :=
      quadFunOfMask_mem_polySubspace d (qCombMask qms qy)
    have ht1 : quadFunOfMask d (qCombMask qms (natOfMask mf)) * (aff_y + 1) ∈ polySubspace d 3 :=
      polySubspace_mono (by omega) (polySubspace_mul_mem hq_mf h1y)
    have ht2 : aff_f * quadFunOfMask d (qCombMask qms qy) ∈ polySubspace d 3 :=
      polySubspace_mono (by omega) (polySubspace_mul_mem h1f hq_y)
    have ht3 : aff_f * (aff_y + 1) ∈ polySubspace d 3 :=
      polySubspace_mono (by omega) (polySubspace_mul_mem h1f h1y)
    exact Submodule.add_mem _ (Submodule.add_mem _ ht1 ht2) ht3
  have hrow0 : ∀ q : { q : Fin d × Fin d × Fin d × Fin d //
        q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
        q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 },
      (∑ r : Fin r₁, boolToZ2 ((typeFDeg4Row qms qy q.1).testBit r.val) * mf r) = 0 := by
    rintro ⟨⟨a, b, c, e⟩, hab, hac, hae, hbc, hbe, hce⟩
    have hcard : 3 < ({a, b, c, e} : Finset (Fin d)).card := by
      simp only [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
        Finset.mem_singleton, hab, hac, hae, hbc, hbe, hce, or_self, not_false_eq_true]; omega
    have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hprod_p3
    rw [quadFunOfMask_qCombMask, Finset.sum_mul, map_sum] at h0
    simp_rw [smul_mul_assoc, map_smul, anfCoeffAt_quad_quadFunOfMask_mul hab hac hae hbc hbe hce] at h0
    simpa [testBit_typeFDeg4Row, smul_eq_mul, mul_comm] using h0
  unfold checkTypeFDeg4 at hchk
  rw [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨hlen, hall⟩
  unfold inDualKernel; rw [List.all_eq_true]
  intro target htarget
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem htarget
  have hzip_mem : (qtChecks[i], wits[i]'(hlen.symm ▸ hi)) ∈ qtChecks.zip wits := by
    rw [List.mem_iff_getElem]
    refine ⟨i, by simp [hi, hlen], by simp⟩
  have hpair := List.all_eq_true.mp hall _ hzip_mem
  rw [Bool.and_eq_true, beq_iff_eq] at hpair
  rcases hpair with ⟨hdist_all, hfold_eq⟩
  -- Lift `comb : List (Fin d × ...)` to subtype list using `hdist_all`!
  let comb := wits[i]'(hlen.symm ▸ hi)
  have hdot0 : (∑ r : Fin r₁, boolToZ2 (qtChecks[i].testBit r.val) * mf r) = 0 := by
    rw [← hfold_eq]
    have hind : ∀ (l : List (Fin d × Fin d × Fin d × Fin d)) (init : ℕ),
        (∀ q ∈ l, q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
                  q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2) →
        (∑ r : Fin r₁, boolToZ2 ((l.foldl (fun acc q => acc ^^^ typeFDeg4Row qms qy q) init).testBit r.val) * mf r) =
        (∑ r : Fin r₁, boolToZ2 (init.testBit r.val) * mf r) := by
      intro l; induction l with
      | nil => intro init _; rfl
      | cons q qs ih =>
          intro init hq
          rw [List.foldl_cons, ih _ (fun x hx => hq x (List.mem_cons_of_mem _ hx))]
          simp_rw [Nat.testBit_xor, boolToZ2_xor, add_mul, Finset.sum_add_distrib]
          rw [hrow0 ⟨q, hq q (List.mem_cons_self ..)⟩, add_zero]
    rw [hind comb 0 (fun q hq => of_decide_eq_true (List.all_eq_true.mp hdist_all q hq))]
    simp [boolToZ2]
  have hpar : parityBits r₁ (qtChecks[i] &&& natOfMask mf) = false := by
    apply boolToZ2_inj
    rw [← dotProduct_maskOfNat, maskOfNat_natOfMask]
    simpa [dotProduct, maskOfNat, boolToZ2] using hdot0
  simp [hpar]

/-- **Rank-2 Hyperplane Type-F Filter for Cubic Profiles (`typeF_rank2_hyp_cubic`):**
When `y₀ = Q(qy) + aff_y` has rank 2 (`altMat (Q(qy)) = altMat (linForm α * linForm β)` with
`α pα = true`, `β pβ = true`), AND the escape gate is cubic `g = linForm l₁ * (Q(q₂) + linForm l₂ + c₂)`
with `g ∉ polySubspace d 2` (so `deg3(l₁ * Q(q₂)) ≠ 0`):
If `(x₀ + g) * y₀ = f ∈ A` with `f ∉ V_trap` (and `V* ≤ V_trap`, `y₀ ∈ V_trap`), then BOTH
`deg3(l₁|_{H_α} * Q(q₂)|_{H_α}) = 0` AND `deg3(l₁|_{H_β} * Q(q₂)|_{H_β}) = 0`!
(Used directly for Tier 2 cubic & Tier 3 fixed-`l₁`!) -/
theorem typeF_rank2_hyp_deg3_zero {d : ℕ} {q₂ l₁ α β : ℕ}
    (pα pβ : Fin (d + 1)) (hpα : α.testBit pα.val = true) (hpβ : β.testBit pβ.val = true)
    (hwedge_ne : wedgeQMask (d + 1) α β ≠ 0)
    {x₀ y₀ f g : F2Fun (d + 1)}
    (hx₀ : x₀ ∈ polySubspace (d + 1) 2)
    (hy₀ : y₀ ∈ polySubspace (d + 1) 2)
    (hf : f ∈ polySubspace (d + 1) 2)
    (halt_y : altMat y₀ = altMat (linForm (maskOfNat (d + 1) α) * linForm (maskOfNat (d + 1) β)))
    (hnot_rk2 : ¬ ∃ a b : F2Fun (d + 1), a ∈ affineSubspace (d + 1) ∧ b ∈ affineSubspace (d + 1) ∧ f = a * b)
    (hfy : f ≠ y₀)
    (hprod_eq : (x₀ + g) * y₀ = f)
    {l₂ : ℕ} {c₂ : ZMod 2}
    (hg_eq : g = linForm (maskOfNat (d + 1) l₁) *
      (quadFunOfMask (d + 1) q₂ + linForm (maskOfNat (d + 1) l₂) + constFun c₂)) :
    (∀ a b c : Fin d, a ≠ b → a ≠ c → b ≠ c →
      anfCoeffAt ({a, b, c} : Finset (Fin d))
        (pullbackFun (hyperplaneParam (fun i => α.testBit i.val) pα false)
          (linForm (maskOfNat (d + 1) l₁) * quadFunOfMask (d + 1) q₂)) = 0) ∧
    (∀ a b c : Fin d, a ≠ b → a ≠ c → b ≠ c →
      anfCoeffAt ({a, b, c} : Finset (Fin d))
        (pullbackFun (hyperplaneParam (fun i => β.testBit i.val) pβ false)
          (linForm (maskOfNat (d + 1) l₁) * quadFunOfMask (d + 1) q₂)) = 0) := by
  have hzero : f * (y₀ + 1) = 0 := by
    rw [← hprod_eq]
    funext x; simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply, Pi.zero_apply]
    have h2 := z2_mul_self (y₀ x)
    have h3 := z2_add_self (y₀ x)
    calc (x₀ x + g x) * y₀ x * (y₀ x + 1)
        = (x₀ x + g x) * (y₀ x * y₀ x + y₀ x) := by ring
      _ = (x₀ x + g x) * (y₀ x + y₀ x) := by rw [h2]
      _ = 0 := by rw [h3, mul_zero]
  have hαβ : linForm (maskOfNat (d + 1) α) * linForm (maskOfNat (d + 1) β) ∉ affineSubspace (d + 1) := by
    intro haff
    apply hwedge_ne
    apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.zero_testBit]
    by_cases ht : t < (d + 1) * ((d + 1) - 1) / 2
    · obtain ⟨i, j, hij, rfl⟩ := exists_pairIdx_eq ht
      have halt0 : altMat (linForm (maskOfNat (d + 1) α) * linForm (maskOfNat (d + 1) β)) i j = 0 := by
        rw [altMat_eq_zero_of_affine haff]; rfl
      rw [linForm_mul_linForm_eq_quadFunOfMask_add, altMat_add,
          altMat_eq_zero_of_affine (linForm_mem_affineSubspace _), add_zero,
          altMat_quadFunOfMask] at halt0
      have hb : quadBit (d + 1) (wedgeQMask (d + 1) α β) i j = false := by
        simpa [boolToZ2] using halt0
      simpa [quadBit, hij] using hb
    · have hlt_w : wedgeQMask (d + 1) α β < 2 ^ ((d + 1) * ((d + 1) - 1) / 2) := by
        unfold wedgeQMask
        have hfi : ∀ (l : List ℕ) (init : ℕ), (∀ i ∈ l, i < d + 1) →
            init < 2 ^ ((d + 1) * ((d + 1) - 1) / 2) →
            l.foldl (fun acc i => (List.range (d + 1 - (i + 1))).foldl (fun acc2 off =>
              let j := i + 1 + off
              if xor (α.testBit i && β.testBit j) (α.testBit j && β.testBit i) then
                acc2 ^^^ (1 <<< pairIdx (d + 1) i j)
              else acc2) acc) init < 2 ^ ((d + 1) * ((d + 1) - 1) / 2) := by
          intro l; induction l with
          | nil => intro init _ hi; exact hi
          | cons i is ih =>
              intro init hmem hi; rw [List.foldl_cons]
              apply ih _ (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
              have hfj : ∀ (lj : List ℕ) (acc : ℕ), (∀ off ∈ lj, i + 1 + off < d + 1) →
                  acc < 2 ^ ((d + 1) * ((d + 1) - 1) / 2) →
                  lj.foldl (fun acc2 off =>
                    let j := i + 1 + off
                    if xor (α.testBit i && β.testBit j) (α.testBit j && β.testBit i) then
                      acc2 ^^^ (1 <<< pairIdx (d + 1) i j)
                    else acc2) acc < 2 ^ ((d + 1) * ((d + 1) - 1) / 2) := by
                intro lj; induction lj with
                | nil => intro acc _ ha; exact ha
                | cons off offs ihj =>
                    intro acc hoff ha; rw [List.foldl_cons]
                    apply ihj _ (fun x hx => hoff x (List.mem_cons_of_mem _ hx))
                    dsimp only
                    split_ifs
                    · refine Nat.xor_lt_two_pow ha ?_
                      rw [Nat.one_shiftLeft]
                      exact Nat.pow_lt_pow_right (by omega)
                        (pairIdx_lt (by omega) (hoff off (List.mem_cons_self ..)))
                    · exact ha
              exact hfj _ init (fun off hoff => by rw [List.mem_range] at hoff; omega) hi
        exact hfi _ 0 (fun i hi => by rw [List.mem_range] at hi; exact hi) (Nat.two_pow_pos _)
      exact Nat.testBit_lt_two_pow (hlt_w.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
  have hfac := typeF_rank2_hyperplane_deg2 hf hy₀ hαβ halt_y hzero
  rcases hfac with hrk2 | rfl | ⟨ca, cb, hy1_eq⟩
  · exact absurd hrk2 hnot_rk2
  · exact absurd rfl hfy
  · -- `y₀ + 1 = (linForm α + ca) * (linForm β + cb)`!
    -- Therefore on `{α · x = ca}` AND on `{β · x = cb}`, `y₀ = 1`, so `g|_H = (f + x₀)|_H ∈ polySubspace d 2`!
    have hkill_hyp : ∀ (hmask : ℕ) (ph : Fin (d + 1)) (hph : hmask.testBit ph.val = true)
        (ch : ZMod 2),
        (∀ x : Fin (d + 1) → Bool, linForm (maskOfNat (d + 1) hmask) x = ch → y₀ x = 1) →
        ∀ a b c : Fin d, a ≠ b → a ≠ c → b ≠ c →
          anfCoeffAt ({a, b, c} : Finset (Fin d))
            (pullbackFun (hyperplaneParam (fun i => hmask.testBit i.val) ph false)
              (linForm (maskOfNat (d + 1) l₁) * quadFunOfMask (d + 1) q₂)) = 0 := by
      intro hmask ph hph ch hy_on_H a b c hab hac hbc
      let φc := hyperplaneParam (fun i => hmask.testBit i.val) ph (z2ToBool ch)
      let φ0 := hyperplaneParam (fun i => hmask.testBit i.val) ph false
      have hg_p2_c : pullbackFun φc g ∈ polySubspace d 2 := by
        have hgeq : pullbackFun φc g = pullbackFun φc (f + x₀) := by
          funext y
          have hdot : linForm (maskOfNat (d + 1) hmask) (φc y) = ch := by
            unfold linForm maskOfNat
            have hd := hyperplaneParam_dot_eq (fun i => hmask.testBit i.val) ph hph (z2ToBool ch) y
            simpa [φc, boolToZ2_z2ToBool] using hd
          have hy1 : y₀ (φc y) = 1 := hy_on_H (φc y) hdot
          have hpe := congrFun hprod_eq (φc y)
          simp only [Pi.mul_apply, Pi.add_apply, hy1, mul_one] at hpe
          change g (φc y) = f (φc y) + x₀ (φc y)
          rw [← hpe, add_comm (x₀ (φc y)) (g (φc y)), add_assoc, z2_add_self, add_zero]
        rw [hgeq]
        exact pullbackFun_mem_polySubspace (isAffineMap_hyperplaneParam _ _ _)
          (Submodule.add_mem _ hf hx₀)
      -- Strip `linForm l₁ * (linForm l₂ + constFun c₂) ∈ polySubspace (d+1) 2`:
      have hterm_p2_c : pullbackFun φc (linForm (maskOfNat (d + 1) l₁) * quadFunOfMask (d + 1) q₂) ∈
          polySubspace d 2 := by
        have hrew : linForm (maskOfNat (d + 1) l₁) * quadFunOfMask (d + 1) q₂ =
            g + linForm (maskOfNat (d + 1) l₁) * (linForm (maskOfNat (d + 1) l₂) + constFun c₂) := by
          rw [hg_eq]; funext x; simp only [Pi.add_apply, Pi.mul_apply]
          ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
        rw [hrew, show pullbackFun φc (_ + _) = pullbackFun φc g + pullbackFun φc _ from rfl]
        refine Submodule.add_mem _ hg_p2_c
          (pullbackFun_mem_polySubspace (isAffineMap_hyperplaneParam _ _ _) ?_)
        exact polySubspace_mul_mem
          (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
          (affineSubspace_le_polySubspace le_rfl
            (Submodule.add_mem _ (linForm_mem_affineSubspace _) (constFun_mem_affineSubspace _)))
      -- Shift from `φc` to `φ0` (`φc y = xorVec x₀ (φ0 y)` only changes by degree `≤ 2`!):
      have hshift_p2 : pullbackFun φ0 (linForm (maskOfNat (d + 1) l₁) * quadFunOfMask (d + 1) q₂) ∈
          polySubspace d 2 := by
        let x0 : Fin (d + 1) → Bool := fun i => if i = ph then z2ToBool ch else false
        have hφ_eq : ∀ y, φc y = xorVec x0 (φ0 y) := fun y => by
          funext i
          refine Fin.succAboveCases ph ?_ ?_ i
          · apply boolToZ2_inj
            simp only [φc, φ0, hyperplaneParam, Fin.insertNth_apply_same, boolToZ2_z2ToBool,
              xorVec, x0, ↓reduceIte, boolToZ2_xor]
            simp [boolToZ2]
          · intro j
            have hne : ph.succAbove j ≠ ph := Fin.succAbove_ne ph j
            simp [φc, φ0, hyperplaneParam, xorVec, x0, hne]
        -- `L(x ⊕ x0) = L(x) + const` and `Q(x ⊕ x0) = Q(x) + aff` ⇒ `L(x⊕x0)*Q(x⊕x0) + L(x)*Q(x) ∈ polySubspace 2`!
        have hL_sh : ∃ cL : ZMod 2, ∀ x,
            linForm (maskOfNat (d + 1) l₁) (xorVec x0 x) = linForm (maskOfNat (d + 1) l₁) x + cL := by
          refine ⟨linForm (maskOfNat (d + 1) l₁) x0, fun x => ?_⟩
          simp only [linForm, xorVec, boolToZ2_xor, mul_add, Finset.sum_add_distrib, add_comm]
        obtain ⟨cL, hL_sh⟩ := hL_sh
        have hQ_sh : (fun x => quadFunOfMask (d + 1) q₂ (xorVec x0 x)) + quadFunOfMask (d + 1) q₂ ∈
            affineSubspace (d + 1) :=
          quad_shift_sub_mem_affine x0 (quadFunOfMask_mem_polySubspace (d + 1) q₂)
        set aQ := (fun x => quadFunOfMask (d + 1) q₂ (xorVec x0 x)) + quadFunOfMask (d + 1) q₂
        have hdiff_p2 : (fun x => linForm (maskOfNat (d + 1) l₁) (xorVec x0 x) * quadFunOfMask (d + 1) q₂ (xorVec x0 x)) +
            linForm (maskOfNat (d + 1) l₁) * quadFunOfMask (d + 1) q₂ ∈ polySubspace (d + 1) 2 := by
          have hrew : (fun x => linForm (maskOfNat (d + 1) l₁) (xorVec x0 x) * quadFunOfMask (d + 1) q₂ (xorVec x0 x)) +
              linForm (maskOfNat (d + 1) l₁) * quadFunOfMask (d + 1) q₂ =
              linForm (maskOfNat (d + 1) l₁) * aQ + cL • (aQ + quadFunOfMask (d + 1) q₂) := by
            funext x
            have hQx : quadFunOfMask (d + 1) q₂ (xorVec x0 x) = aQ x + quadFunOfMask (d + 1) q₂ x := by
              simp only [aQ, Pi.add_apply]; rw [add_assoc, z2_add_self, add_zero]
            simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hL_sh x, hQx]
            ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
          rw [hrew]
          have hL1 : linForm (maskOfNat (d + 1) l₁) ∈ polySubspace (d + 1) 1 :=
            affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace (maskOfNat (d + 1) l₁))
          have haQ1 : aQ ∈ polySubspace (d + 1) 1 := affineSubspace_le_polySubspace le_rfl hQ_sh
          have ht1 : linForm (maskOfNat (d + 1) l₁) * aQ ∈ polySubspace (d + 1) 2 :=
            polySubspace_mono (by omega) (polySubspace_mul_mem hL1 haQ1)
          have ht2 : cL • (aQ + quadFunOfMask (d + 1) q₂) ∈ polySubspace (d + 1) 2 :=
            Submodule.smul_mem _ cL (Submodule.add_mem _
              (polySubspace_mono (by omega) haQ1) (quadFunOfMask_mem_polySubspace (d + 1) q₂))
          exact Submodule.add_mem _ ht1 ht2
        have hpb_eq : pullbackFun φ0 (linForm (maskOfNat (d + 1) l₁) * quadFunOfMask (d + 1) q₂) =
            pullbackFun φc (linForm (maskOfNat (d + 1) l₁) * quadFunOfMask (d + 1) q₂) +
            pullbackFun φ0 ((fun x => linForm (maskOfNat (d + 1) l₁) (xorVec x0 x) *
              quadFunOfMask (d + 1) q₂ (xorVec x0 x)) +
              linForm (maskOfNat (d + 1) l₁) * quadFunOfMask (d + 1) q₂) := by
          funext y; simp only [pullbackFun, Pi.add_apply, Pi.mul_apply, hφ_eq y]
          ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
        rw [hpb_eq]
        exact Submodule.add_mem _ hterm_p2_c
          (pullbackFun_mem_polySubspace (isAffineMap_hyperplaneParam _ _ _) hdiff_p2)
      have hcard : 2 < ({a, b, c} : Finset (Fin d)).card := by
        simp only [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
          Finset.mem_singleton, hab, hac, hbc, or_self, not_false_eq_true]; omega
      exact anfCoeffAt_eq_zero_of_mem_polySubspace hcard hshift_p2
    constructor
    · refine hkill_hyp α pα hpα ca (fun x hx => ?_)
      have h1 := congrFun hy1_eq x
      simp only [Pi.add_apply, Pi.one_apply, Pi.mul_apply, constFun, hx, z2_add_self, zero_mul] at h1
      exact z2_eq_of_add_zero h1
    · refine hkill_hyp β pβ hpβ cb (fun x hx => ?_)
      have h1 := congrFun hy1_eq x
      simp only [Pi.add_apply, Pi.one_apply, Pi.mul_apply, constFun, hx, z2_add_self, mul_zero] at h1
      exact z2_eq_of_add_zero h1

end MulMCFiniteLadder.Mul5.ZeroSATBase

