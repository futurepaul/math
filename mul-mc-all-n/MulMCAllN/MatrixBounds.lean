module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic
public import MulMCAllN.HankelBounds
public import MulMCAllN.DepthBounds

/-!
# Binary Matrix Multiplication `F2MM_n` — Unrestricted `MC(F2MM_n) ≥ 2 n² - n` via Min-Rank Compression, `MC_{deg ≤ 2}(F2MM_n) ≥ 2 n² - (7/4) n` & Plotkin `2 n² - O(n √log n)`, Exact `MC_{deg ≤ 2}(F2MM_2) = 7`, Gabidulin MRD Matrix Subspace Theorem over `𝔽₂`, & Constant-Depth Layer Peeling

Self-contained Lean 4 formalization importing ONLY Mathlib, `MulMCAllN.HankelBounds`, and
`MulMCAllN.DepthBounds` (axioms strictly
`⊆ [propext, Classical.choice, Quot.sound]`).

## Headline Theorems Proved
1. **Exact Kronecker Polar Rank Law (`mmQuad_quadRank_eq`):**
   Every linear combination `M ∈ 𝔽₂^{p × q}` of outputs of rectangular matrix multiplication
   `F2MM_{p, k, q} : 𝔽₂^{p × k} × 𝔽₂^{k × q} → 𝔽₂^{p × q}` satisfies exact alternating polar rank
   `quadRank (mmQuad M) = 2 * k * M.rank` (and `2 * n * M.rank` for square `F2MM_n`).
2. **Track 1 — Unrestricted Non-Bilinear `MC(F2MM_n)` (`2 n² - n` and Rectangular Extension):**
   - Track 1A (`mc_f2mm_ge_n2_add_n_sub_1`): `MC(F2MM_n) ≥ n² + n - 1` (`n ≥ 3`), deduced here by
     weakening Track 1B (`mc_f2mm_ge_two_n2_sub_n`).
   - Track 1B (`mm_minRank_compression_slackClosed`, `mc_f2mmRect_ge`, `mc_f2mm_ge_two_n2_sub_n`):
     Lexicographic Min-Rank Compression (`s + t + 1 ≤ (k - 1) * min p q ⟹ SlackClosed s`) proves
     for all unrestricted non-bilinear `AND/XOR/1` circuits (arbitrary depth, arbitrary degree):
     - `MC(F2MM_{p, k, q}) ≥ p * q + (k - 1) * min p q` (`p, q ≥ 1, k ≥ 2`),
     - `MC(F2MM_n) ≥ 2 * n² - n` (`∀ n ≥ 1`), with concrete `F2MM_2 ≥ 6`, `F2MM_3 ≥ 15`, `F2MM_4 ≥ 28`.
     *(Note: Yuki Obuchi (Dec. 2026, `ObuchiYuki/f2-matmul-and-complexity`) independently derives
     the identical unrestricted `2 n² - n` square bound for all `n ≥ 1` as his baseline, proves
     `L(MM_n) ≥ 2 n² + ⌊n/100⌋ + 1` for `n ≥ 400` in Lean 4, and proves `> (2 + 1/128) n²`
     for `n ≥ 10⁶` via exact-arithmetic certification.)*
3. **Track 2 — Arbitrary-Depth Non-Bilinear `deg ≤ 2` Floors & Exact `MC_{deg ≤ 2}(F2MM_2) = 7`:**
   - Binary matrix rank counting `|{M : M.rank ≤ r}| ≤ 4 * 2^{2nr - r²}` (`r ≤ n`) & `4 * |GL_n(𝔽₂)| ≥ 2^{n²}`.
   - Direct average-weight Plotkin (`deg2_mc_f2mm_avg_weight_floor`): `8 n² - 7 n + 1 ≤ 4 * C.mcSize`.
   - Subcode Plotkin (`deg2_mc_f2mm_plotkin_floor`, `deg2_mc_f2mm_plotkin_sqrt_log`): `2 n² - O(n √log n)`.
   - Strassen 7-`AND` upper bound (`mc_f2mm2_le_7`) + zero-SAT algebraic proof `mc_f2mm2_deg2_ge_7`
     establishing exact `MC_{deg ≤ 2}(F2MM_2) = 7`.
4. **Track 3 — Gabidulin MRD Matrix Subspace Theorem over `𝔽₂`, Codim-`t` Kernel Floor, & Constant-Depth Layer Peeling:**
   - `matrix_rank_le_subspace_finrank_le` & `matrix_rank_le_subspace_sharp`: every rank-`≤ r` linear
     subspace `V ≤ 𝔽₂^{n × n}` satisfies `finrank V ≤ n * r` (attained for every `r ≤ n`), via `𝔽₂`-linearized polynomials
     over `GaloisField 2 n` (bypassing the failure over `𝔽₂` of Flanders' kernel-block vanishing proof step `B_{22} = 0`, while the dimension theorem itself holds).
   - `f2mm_codim_t_kernel_le`: `dim ker(ρ_K) ≤ n * (t / n) ≤ t` on every codim-`t` subspace `K`.
   - `f2mm_master_size_multDepth_ineq`, `f2mm_const_multDepth_linear_floor`, `f2mm_multDepth2_linear_floor`,
     `f2mm_size_multDepth_loglog_tradeoff`: algebraic layer-peeling inequalities
     `n² ≤ 16^{2^d - 1} * ((m - n²) + 2n + clog₂(4n))`, depth-2 `(1393/1189) n² - O(n √log n)`, and
     constant-depth `(1 + 1/16^{2^d - 1}) n² - O(n)` (note: because Track 1B already establishes
     `m ≥ 2 n² - n`, the small-slack hypothesis of `f2mm_size_multDepth_loglog_tradeoff` is vacuous
     for `F2MM_n`, and these constant-depth inequalities are numerically subsumed by `2 n² - n`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace MulMCAllN.MatrixBounds

open scoped BigOperators Matrix
open Polynomial
open MulMCAllN.HankelBounds
open MulMCAllN.DepthBounds

/-! ## Section 1: Binary Matrix Multiplication (`f2mmRect`, `f2mm`), `mmQuad`, & Exact Kronecker Polar Rank Law -/

/-! ### 1.1 Definitions & Coordinate Equivalence -/

/-- Rectangular binary matrix multiplication `F2MM_{p, k, q} : 𝔽₂^{p*k + k*q} → 𝔽₂^{p*q}`.
Input `x` stores `A ∈ 𝔽₂^{p × k}` at `i * k + r` and `B ∈ 𝔽₂^{k × q}` at `p * k + r * q + j`.
Output at `i * q + j` is `⨁_{r < k} (A_{i,r} ∧ B_{r,j})`. -/
def f2mmRect (p k q : ℕ) (x : Fin (p * k + k * q) → Bool) : Fin (p * q) → Bool :=
  fun idx =>
    if hq : 0 < q then
      let i := idx.1 / q
      let j := idx.1 % q
      have hi : i < p := Nat.div_lt_of_lt_mul (mul_comm p q ▸ idx.isLt)
      have hj : j < q := Nat.mod_lt _ hq
      (List.finRange k).foldl
        (fun acc r =>
          xor acc (x ⟨i * k + r.1, by
            have h1 : i * k + r.1 < p * k := by
              calc i * k + r.1 < i * k + k := Nat.add_lt_add_left r.isLt _
                _ = (i + 1) * k := by ring
                _ ≤ p * k := Nat.mul_le_mul_right k hi
            omega⟩ &&
            x ⟨p * k + (r.1 * q + j), by
              have h2 : r.1 * q + j < k * q := by
                calc r.1 * q + j < r.1 * q + q := Nat.add_lt_add_left hj _
                  _ = (r.1 + 1) * q := by ring
                  _ ≤ k * q := Nat.mul_le_mul_right q r.isLt
              omega⟩))
        false
    else false

/-- Square `n × n` binary matrix multiplication `F2MM_n : 𝔽₂^{n*n + n*n} → 𝔽₂^{n*n}`. -/
abbrev f2mm (n : ℕ) : (Fin (n * n + n * n) → Bool) → Fin (n * n) → Bool :=
  f2mmRect n n n

/-- Structured matrix-pair input space `𝔽₂^{p × k} × 𝔽₂^{k × q}` for clean linear algebra. -/
abbrev MMInput (p k q : ℕ) : Type :=
  (Fin p → Fin k → ZMod 2) × (Fin k → Fin q → ZMod 2)

/-- Linear equivalence `(𝔽₂^{p × k} × 𝔽₂^{k × q}) ≃ₗ (Fin (p*k + k*q) → 𝔽₂)` matching `f2mmRect`. -/
def mmInputEquiv (p k q : ℕ) : MMInput p k q ≃ₗ[ZMod 2] (Fin (p * k + k * q) → ZMod 2) where
  toFun ab idx :=
    if h : idx.1 < p * k then
      if hk : 0 < k then
        ab.1 ⟨idx.1 / k, Nat.div_lt_of_lt_mul (mul_comm p k ▸ h)⟩
             ⟨idx.1 % k, Nat.mod_lt _ hk⟩
      else 0
    else
      if hq : 0 < q then
        let t := idx.1 - p * k
        have ht : t < k * q := by omega
        ab.2 ⟨t / q, Nat.div_lt_of_lt_mul (mul_comm k q ▸ ht)⟩
             ⟨t % q, Nat.mod_lt _ hq⟩
      else 0
  invFun x :=
    (fun i r => x ⟨i.1 * k + r.1, by
        have h1 : i.1 * k + r.1 < p * k := by
          calc i.1 * k + r.1 < i.1 * k + k := Nat.add_lt_add_left r.isLt _
            _ = (i.1 + 1) * k := by ring
            _ ≤ p * k := Nat.mul_le_mul_right k i.isLt
        omega⟩,
     fun r j => x ⟨p * k + (r.1 * q + j.1), by
        have h2 : r.1 * q + j.1 < k * q := by
          calc r.1 * q + j.1 < r.1 * q + q := Nat.add_lt_add_left j.isLt _
            _ = (r.1 + 1) * q := by ring
            _ ≤ k * q := Nat.mul_le_mul_right q r.isLt
        omega⟩)
  map_add' ab₁ ab₂ := by
    funext idx; dsimp only
    by_cases h : idx.1 < p * k
    · by_cases hk : 0 < k <;> simp [h, hk]
    · by_cases hq : 0 < q <;> simp [h, hq]
  map_smul' c ab := by
    funext idx; dsimp only
    by_cases h : idx.1 < p * k
    · by_cases hk : 0 < k <;> simp [h, hk]
    · by_cases hq : 0 < q <;> simp [h, hq]
  left_inv ab := by
    apply Prod.ext
    · funext i r
      have hk : 0 < k := Nat.pos_of_ne_zero (by intro h0; subst h0; exact r.elim0)
      have h1 : i.1 * k + r.1 < p * k := by
        calc i.1 * k + r.1 < i.1 * k + k := Nat.add_lt_add_left r.isLt _
          _ = (i.1 + 1) * k := by ring
          _ ≤ p * k := Nat.mul_le_mul_right k i.isLt
      simp only [h1, ↓reduceDIte, hk]
      have hdiv : (i.1 * k + r.1) / k = i.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt r.isLt, add_zero]
      have hmod : (i.1 * k + r.1) % k = r.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      have hi_eq : (⟨(i.1 * k + r.1) / k, Nat.div_lt_of_lt_mul (mul_comm p k ▸ h1)⟩ : Fin p) = i := Fin.ext hdiv
      have hr_eq : (⟨(i.1 * k + r.1) % k, Nat.mod_lt _ hk⟩ : Fin k) = r := Fin.ext hmod
      rw [hi_eq, hr_eq]
    · funext r' j'
      have hq : 0 < q := Nat.pos_of_ne_zero (by intro h0; subst h0; exact j'.elim0)
      have hnot : ¬ (p * k + (r'.1 * q + j'.1) < p * k) := by omega
      simp only [hnot, ↓reduceDIte, hq]
      have hsub : p * k + (r'.1 * q + j'.1) - p * k = r'.1 * q + j'.1 := by omega
      have hdiv : (p * k + (r'.1 * q + j'.1) - p * k) / q = r'.1 := by
        rw [hsub, Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt j'.isLt, add_zero]
      have hmod : (p * k + (r'.1 * q + j'.1) - p * k) % q = j'.1 := by
        rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j'.isLt]
      have ht : p * k + (r'.1 * q + j'.1) - p * k < k * q := by
        rw [hsub]
        calc r'.1 * q + j'.1 < r'.1 * q + q := Nat.add_lt_add_left j'.isLt _
          _ = (r'.1 + 1) * q := by ring
          _ ≤ k * q := Nat.mul_le_mul_right q r'.isLt
      have hr_eq : (⟨(p * k + (r'.1 * q + j'.1) - p * k) / q, Nat.div_lt_of_lt_mul (mul_comm k q ▸ ht)⟩ : Fin k) = r' := Fin.ext hdiv
      have hj_eq : (⟨(p * k + (r'.1 * q + j'.1) - p * k) % q, Nat.mod_lt _ hq⟩ : Fin q) = j' := Fin.ext hmod
      rw [hr_eq, hj_eq]
  right_inv x := by
    funext idx
    dsimp only
    by_cases h : idx.1 < p * k
    · have hk : 0 < k := by
        by_contra h0; push Not at h0
        have hk0 : k = 0 := by omega
        subst hk0; simp at h
      simp only [h, ↓reduceDIte, hk]
      congr 1; apply Fin.ext
      change idx.1 / k * k + idx.1 % k = idx.1
      rw [Nat.mul_comm]; exact Nat.div_add_mod idx.1 k
    · have hq : 0 < q := by
        by_contra h0; push Not at h0
        have hq0 : q = 0 := by omega
        subst hq0; have := idx.isLt; simp at this; omega
      simp only [h, ↓reduceDIte, hq]
      congr 1; apply Fin.ext
      change p * k + ((idx.1 - p * k) / q * q + (idx.1 - p * k) % q) = idx.1
      have hdm : (idx.1 - p * k) / q * q + (idx.1 - p * k) % q = idx.1 - p * k := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (idx.1 - p * k) q
      rw [hdm]; omega

lemma finrank_mmInput (p k q : ℕ) :
    Module.finrank (ZMod 2) (MMInput p k q) = p * k + k * q := by
  rw [(mmInputEquiv p k q).finrank_eq, Module.finrank_fin_fun]

/-- The quadratic form `q_M(A, B) = tr(Mᵀ A B) = ∑_{i, j, r} M_{i,j} A_{i,r} B_{r,j}` on `MMInput p k q`. -/
def mmQuad {p k q : ℕ} (M : Matrix (Fin p) (Fin q) (ZMod 2)) : F2Fun (MMInput p k q) :=
  fun ab => ∑ i : Fin p, ∑ j : Fin q, M i j * ∑ r : Fin k, ab.1 i r * ab.2 r j

/-- Linearity of `M ↦ mmQuad M`. -/
def mmQuadLin (p k q : ℕ) :
    Matrix (Fin p) (Fin q) (ZMod 2) →ₗ[ZMod 2] F2Fun (MMInput p k q) where
  toFun M := mmQuad M
  map_add' M₁ M₂ := by
    funext ab
    simp only [mmQuad, Matrix.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c M := by
    funext ab
    simp only [mmQuad, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, RingHom.id_apply,
      mul_assoc, ← Finset.mul_sum]

@[simp] lemma mmQuadLin_apply {p k q : ℕ} (M : Matrix (Fin p) (Fin q) (ZMod 2)) :
    mmQuadLin p k q M = mmQuad M := rfl

lemma mmQuad_zero {p k q : ℕ} (M : Matrix (Fin p) (Fin q) (ZMod 2)) :
    mmQuad (k := k) M (0 : MMInput p k q) = 0 := by
  simp [mmQuad]

lemma mmQuad_polarVal {p k q : ℕ} (M : Matrix (Fin p) (Fin q) (ZMod 2))
    (x y : MMInput p k q) :
    polarVal (mmQuad (k := k) M) x y =
      ∑ r : Fin k, ∑ i : Fin p, ∑ j : Fin q,
        M i j * (x.1 i r * y.2 r j + y.1 i r * x.2 r j) := by
  unfold polarVal mmQuad
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.fst_zero, Prod.snd_zero,
    Pi.zero_apply, Finset.sum_const_zero, mul_zero, add_zero]
  have h1 : ∀ i j,
      M i j * (∑ r : Fin k, (x.1 i r + y.1 i r) * (x.2 r j + y.2 r j)) +
      M i j * (∑ r : Fin k, x.1 i r * x.2 r j) +
      M i j * (∑ r : Fin k, y.1 i r * y.2 r j) =
      ∑ r : Fin k, M i j * (x.1 i r * y.2 r j + y.1 i r * x.2 r j) := by
    intro i j
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hinner : (x.1 i r + y.1 i r) * (x.2 r j + y.2 r j) +
        x.1 i r * x.2 r j + y.1 i r * y.2 r j =
        x.1 i r * y.2 r j + y.1 i r * x.2 r j := by
      ring_nf; simp [z2_two_eq_zero]
    rw [hinner]
  calc (∑ i : Fin p, ∑ j : Fin q, M i j * ∑ r : Fin k, (x.1 i r + y.1 i r) * (x.2 r j + y.2 r j)) +
        (∑ i : Fin p, ∑ j : Fin q, M i j * ∑ r : Fin k, x.1 i r * x.2 r j) +
        (∑ i : Fin p, ∑ j : Fin q, M i j * ∑ r : Fin k, y.1 i r * y.2 r j)
      = ∑ i : Fin p, ∑ j : Fin q,
          (M i j * (∑ r : Fin k, (x.1 i r + y.1 i r) * (x.2 r j + y.2 r j)) +
           M i j * (∑ r : Fin k, x.1 i r * x.2 r j) +
           M i j * (∑ r : Fin k, y.1 i r * y.2 r j)) := by
          simp_rw [Finset.sum_add_distrib]
    _ = ∑ i : Fin p, ∑ j : Fin q, ∑ r : Fin k, M i j * (x.1 i r * y.2 r j + y.1 i r * x.2 r j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j
    _ = ∑ i : Fin p, ∑ r : Fin k, ∑ j : Fin q, M i j * (x.1 i r * y.2 r j + y.1 i r * x.2 r j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ r : Fin k, ∑ i : Fin p, ∑ j : Fin q, M i j * (x.1 i r * y.2 r j + y.1 i r * x.2 r j) :=
          Finset.sum_comm

lemma mmQuad_isQuad {p k q : ℕ} (M : Matrix (Fin p) (Fin q) (ZMod 2)) :
    IsQuad (mmQuad (k := k) M) := by
  rw [isQuad_iff_deriv2_const]
  intro a b x
  rw [mmQuad_polarVal]
  unfold f2Deriv mmQuad
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
  have hterm : ∀ i j,
      (M i j * ∑ r : Fin k, ((x.1 i r + a.1 i r) + b.1 i r) * ((x.2 r j + a.2 r j) + b.2 r j)) +
      (M i j * ∑ r : Fin k, (x.1 i r + a.1 i r) * (x.2 r j + a.2 r j)) +
      ((M i j * ∑ r : Fin k, (x.1 i r + b.1 i r) * (x.2 r j + b.2 r j)) +
       (M i j * ∑ r : Fin k, x.1 i r * x.2 r j)) =
      ∑ r : Fin k, M i j * (a.1 i r * b.2 r j + b.1 i r * a.2 r j) := by
    intro i j
    rw [← mul_add, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hinner : ((x.1 i r + a.1 i r) + b.1 i r) * ((x.2 r j + a.2 r j) + b.2 r j) +
        (x.1 i r + a.1 i r) * (x.2 r j + a.2 r j) +
        ((x.1 i r + b.1 i r) * (x.2 r j + b.2 r j) + x.1 i r * x.2 r j) =
        a.1 i r * b.2 r j + b.1 i r * a.2 r j := by
      ring_nf; simp [z2_two_eq_zero, z2_four_eq_zero]
    rw [hinner]
  calc (∑ i : Fin p, ∑ j : Fin q, M i j * ∑ r : Fin k, ((x.1 i r + a.1 i r) + b.1 i r) * ((x.2 r j + a.2 r j) + b.2 r j)) +
        (∑ i : Fin p, ∑ j : Fin q, M i j * ∑ r : Fin k, (x.1 i r + a.1 i r) * (x.2 r j + a.2 r j)) +
        ((∑ i : Fin p, ∑ j : Fin q, M i j * ∑ r : Fin k, (x.1 i r + b.1 i r) * (x.2 r j + b.2 r j)) +
         (∑ i : Fin p, ∑ j : Fin q, M i j * ∑ r : Fin k, x.1 i r * x.2 r j))
      = ∑ i : Fin p, ∑ j : Fin q,
          ((M i j * ∑ r : Fin k, ((x.1 i r + a.1 i r) + b.1 i r) * ((x.2 r j + a.2 r j) + b.2 r j)) +
           (M i j * ∑ r : Fin k, (x.1 i r + a.1 i r) * (x.2 r j + a.2 r j)) +
           ((M i j * ∑ r : Fin k, (x.1 i r + b.1 i r) * (x.2 r j + b.2 r j)) +
            (M i j * ∑ r : Fin k, x.1 i r * x.2 r j))) := by
          simp_rw [Finset.sum_add_distrib]
    _ = ∑ i : Fin p, ∑ j : Fin q, ∑ r : Fin k, M i j * (a.1 i r * b.2 r j + b.1 i r * a.2 r j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
    _ = ∑ i : Fin p, ∑ r : Fin k, ∑ j : Fin q, M i j * (a.1 i r * b.2 r j + b.1 i r * a.2 r j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ r : Fin k, ∑ i : Fin p, ∑ j : Fin q, M i j * (a.1 i r * b.2 r j + b.1 i r * a.2 r j) :=
          Finset.sum_comm

/-! ### 1.2 Exact Kronecker Polar Rank Law (`mmQuad_quadRank_eq`) & Bridge to `ambientSubspace` -/

/-- Standard dot-product linear isomorphism `MMInput p k q ≃ₗ (MMInput p k q →ₗ ZMod 2)`. -/
noncomputable def mmDualEquiv (p k q : ℕ) :
    MMInput p k q ≃ₗ[ZMod 2] (MMInput p k q →ₗ[ZMod 2] ZMod 2) :=
  LinearEquiv.ofBijective
    { toFun := fun u =>
        { toFun := fun v =>
            (∑ r : Fin k, ∑ i : Fin p, u.1 i r * v.1 i r) +
            (∑ r : Fin k, ∑ j : Fin q, u.2 r j * v.2 r j)
          map_add' := fun v₁ v₂ => by
            simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
            ring
          map_smul' := fun c v => by
            simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              mul_left_comm, ← Finset.mul_sum, mul_add] }
      map_add' := fun u₁ u₂ => by
        apply LinearMap.ext; intro v
        change (∑ r : Fin k, ∑ i : Fin p, (u₁.1 i r + u₂.1 i r) * v.1 i r) +
               (∑ r : Fin k, ∑ j : Fin q, (u₁.2 r j + u₂.2 r j) * v.2 r j) =
               ((∑ r : Fin k, ∑ i : Fin p, u₁.1 i r * v.1 i r) +
                (∑ r : Fin k, ∑ j : Fin q, u₁.2 r j * v.2 r j)) +
               ((∑ r : Fin k, ∑ i : Fin p, u₂.1 i r * v.1 i r) +
                (∑ r : Fin k, ∑ j : Fin q, u₂.2 r j * v.2 r j))
        simp only [add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun c u => by
        apply LinearMap.ext; intro v
        change (∑ r : Fin k, ∑ i : Fin p, (c * u.1 i r) * v.1 i r) +
               (∑ r : Fin k, ∑ j : Fin q, (c * u.2 r j) * v.2 r j) =
               c * ((∑ r : Fin k, ∑ i : Fin p, u.1 i r * v.1 i r) +
                    (∑ r : Fin k, ∑ j : Fin q, u.2 r j * v.2 r j))
        simp only [mul_assoc, ← Finset.mul_sum, mul_add] }
    (by
      have hinj : Function.Injective (fun u : MMInput p k q =>
          ({ toFun := fun v : MMInput p k q =>
              (∑ r : Fin k, ∑ i : Fin p, u.1 i r * v.1 i r) +
              (∑ r : Fin k, ∑ j : Fin q, u.2 r j * v.2 r j)
             map_add' := fun v₁ v₂ => by
               simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
             map_smul' := fun c v => by
               simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
                 mul_left_comm, ← Finset.mul_sum, mul_add] } : MMInput p k q →ₗ[ZMod 2] ZMod 2)) := by
        intro u₁ u₂ h
        apply Prod.ext
        · funext i r
          let v : MMInput p k q := (fun i' r' => if i' = i ∧ r' = r then 1 else 0, fun _ _ => 0)
          have hv := LinearMap.congr_fun h v
          simp only [LinearMap.coe_mk, AddHom.coe_mk, v, mul_zero, Finset.sum_const_zero, add_zero] at hv
          have hsum : ∀ A : Fin p → Fin k → ZMod 2,
              ∑ r' : Fin k, ∑ i' : Fin p, A i' r' * (if i' = i ∧ r' = r then 1 else 0) = A i r := by
            intro A
            rw [Finset.sum_eq_single r]
            · rw [Finset.sum_eq_single i]
              · simp
              · intro i' _ hi'; simp [hi']
              · intro hi; exact absurd (Finset.mem_univ i) hi
            · intro r' _ hr'; exact Finset.sum_eq_zero fun i' _ => by simp [hr']
            · intro hr; exact absurd (Finset.mem_univ r) hr
          rw [hsum, hsum] at hv; exact hv
        · funext r' j'
          let v : MMInput p k q := (fun _ _ => 0, fun r₀ j₀ => if r₀ = r' ∧ j₀ = j' then 1 else 0)
          have hv := LinearMap.congr_fun h v
          simp only [LinearMap.coe_mk, AddHom.coe_mk, v, mul_zero, Finset.sum_const_zero, zero_add] at hv
          have hsum : ∀ B : Fin k → Fin q → ZMod 2,
              ∑ r₀ : Fin k, ∑ j₀ : Fin q, B r₀ j₀ * (if r₀ = r' ∧ j₀ = j' then 1 else 0) = B r' j' := by
            intro B
            rw [Finset.sum_eq_single r']
            · rw [Finset.sum_eq_single j']
              · simp
              · intro j₀ _ hj₀; simp [hj₀]
              · intro hj; exact absurd (Finset.mem_univ j') hj
            · intro r₀ _ hr₀; exact Finset.sum_eq_zero fun j₀ _ => by simp [hr₀]
            · intro hr; exact absurd (Finset.mem_univ r') hr
          rw [hsum, hsum] at hv; exact hv
      refine ⟨hinj, ?_⟩
      exact LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        rw [Subspace.dual_finrank_eq]) |>.mp hinj)

/-- Endomorphism representing `polarForm (mmQuad M)` under `mmDualEquiv`:
`(A, B) ↦ (fun i r => (M *ᵥ B r) i, fun r j => (Mᵀ *ᵥ (fun i => A i r)) j)`. -/
def mmPolarOp {p k q : ℕ} (M : Matrix (Fin p) (Fin q) (ZMod 2)) :
    MMInput p k q →ₗ[ZMod 2] MMInput p k q where
  toFun ab := (fun i r => M.mulVec (ab.2 r) i, fun r j => Mᵀ.mulVec (fun i => ab.1 i r) j)
  map_add' ab₁ ab₂ := by
    apply Prod.ext
    · funext i r; simp [Matrix.mulVec_add]
    · funext r j
      have h : (fun i => (ab₁ + ab₂).1 i r) = (fun i => ab₁.1 i r) + (fun i => ab₂.1 i r) := rfl
      change Mᵀ.mulVec (fun i => (ab₁ + ab₂).1 i r) j = _
      rw [h, Matrix.mulVec_add]; rfl
  map_smul' c ab := by
    apply Prod.ext
    · funext i r; simp [Matrix.mulVec_smul]
    · funext r j
      have h : (fun i => (c • ab).1 i r) = c • (fun i => ab.1 i r) := rfl
      change Mᵀ.mulVec (fun i => (c • ab).1 i r) j = _
      rw [h, Matrix.mulVec_smul]; rfl

lemma mmDualEquiv_comp_mmPolarOp {p k q : ℕ} (M : Matrix (Fin p) (Fin q) (ZMod 2)) :
    (mmDualEquiv p k q).toLinearMap.comp (mmPolarOp (k := k) M) = polarForm (mmQuad_isQuad (k := k) M) := by
  apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
  change (∑ r : Fin k, ∑ i : Fin p, M.mulVec (x.2 r) i * y.1 i r) +
         (∑ r : Fin k, ∑ j : Fin q, Mᵀ.mulVec (fun i => x.1 i r) j * y.2 r j) =
         polarVal (mmQuad (k := k) M) x y
  rw [mmQuad_polarVal, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hA : ∑ i : Fin p, M.mulVec (x.2 r) i * y.1 i r =
      ∑ i : Fin p, ∑ j : Fin q, M i j * (y.1 i r * x.2 r j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hB : ∑ j : Fin q, Mᵀ.mulVec (fun i => x.1 i r) j * y.2 r j =
      ∑ i : Fin p, ∑ j : Fin q, M i j * (x.1 i r * y.2 r j) := by
    rw [Finset.sum_comm]
    have h1 : ∀ j : Fin q, Mᵀ.mulVec (fun i => x.1 i r) j * y.2 r j =
        ∑ i : Fin p, M i j * (x.1 i r * y.2 r j) := by
      intro j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    exact Finset.sum_congr rfl fun j _ => h1 j
  rw [hA, hB, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **EXACT Kronecker Polar Rank Law (`mmQuad_quadRank_eq`):**
For EVERY rectangular shape `(p, k, q)` and EVERY binary matrix `M ∈ 𝔽₂^{p × q}`,
the alternating polar rank of `q_M(A, B) = tr(Mᵀ A B)` is EXACTLY `2 * k * M.rank`! -/
theorem mmQuad_quadRank_eq {p k q : ℕ} (M : Matrix (Fin p) (Fin q) (ZMod 2)) :
    quadRank (mmQuad_isQuad (k := k) M) = 2 * k * M.rank := by
  unfold quadRank altRank
  rw [← mmDualEquiv_comp_mmPolarOp (k := k) M, LinearMap.range_comp]
  rw [finrank_map_eq_of_inj (mmDualEquiv p k q).toLinearMap (mmDualEquiv p k q).injective]
  -- Equivalence `range (mmPolarOp M) ≃ₗ (Fin k → range M.mulVecLin) × (Fin k → range Mᵀ.mulVecLin)`:
  let R₁ := LinearMap.range M.mulVecLin
  let R₂ := LinearMap.range Mᵀ.mulVecLin
  have hmem : ∀ z : MMInput p k q, z ∈ LinearMap.range (mmPolarOp (k := k) M) ↔
      (∀ r : Fin k, (fun i => z.1 i r) ∈ R₁) ∧ (∀ r : Fin k, z.2 r ∈ R₂) := by
    intro z
    constructor
    · rintro ⟨⟨A, B⟩, rfl⟩
      exact ⟨fun r => ⟨B r, rfl⟩, fun r => ⟨fun i => A i r, rfl⟩⟩
    · rintro ⟨h1, h2⟩
      choose B hB using h1
      choose A hA using h2
      refine ⟨(fun i r => A r i, B), ?_⟩
      apply Prod.ext
      · funext i r; exact congrFun (hB r) i
      · funext r j; exact congrFun (hA r) j
  let e : LinearMap.range (mmPolarOp (k := k) M) ≃ₗ[ZMod 2] ((Fin k → ↥R₁) × (Fin k → ↥R₂)) :=
    { toFun := fun z =>
        (fun r => ⟨fun i => z.1.1 i r, ((hmem z.1).mp z.2).1 r⟩,
         fun r => ⟨z.1.2 r, ((hmem z.1).mp z.2).2 r⟩)
      invFun := fun fg =>
        ⟨(fun i r => (fg.1 r).1 i, fun r j => (fg.2 r).1 j),
         (hmem _).mpr ⟨fun r => (fg.1 r).2, fun r => (fg.2 r).2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h1 : Module.finrank (ZMod 2) R₁ = M.rank := rfl
  have h2 : Module.finrank (ZMod 2) R₂ = M.rank := by
    change Mᵀ.rank = M.rank
    exact Matrix.rank_transpose M
  rw [h1, h2]
  ring

/-- Ambient subspace of `F2MM_{p, k, q}` on structured inputs `MMInput p k q`. -/
def mmAmbient (p k q : ℕ) : Submodule (ZMod 2) (F2Fun (MMInput p k q)) :=
  (affineSubspace (MMInput p k q)) ⊔ LinearMap.range (mmQuadLin p k q)

lemma pullAff_f2mmRect_eq_mmQuad {p k q : ℕ} (idx : Fin (p * q)) :
    pullAff 0 (mmInputEquiv p k q).toLinearMap
      (fun x : Fin (p * k + k * q) → ZMod 2 => boolToZ2 (f2mmRect p k q (fun r => z2ToBool (x r)) idx)) =
    mmQuad (k := k) (Matrix.single
      ⟨idx.1 / q, by
        exact Nat.div_lt_of_lt_mul (mul_comm p q ▸ idx.isLt)⟩
      ⟨idx.1 % q, by
        have hq : 0 < q := by
          by_contra h0; push Not at h0
          have hq0 : q = 0 := by omega
          subst hq0; have := idx.isLt; simp at this
        exact Nat.mod_lt _ hq⟩
      1) := by
  have hq : 0 < q := by
    by_contra h0; push Not at h0
    have hq0 : q = 0 := by omega
    subst hq0; have := idx.isLt; simp at this
  let i₀ : Fin p := ⟨idx.1 / q, Nat.div_lt_of_lt_mul (mul_comm p q ▸ idx.isLt)⟩
  let j₀ : Fin q := ⟨idx.1 % q, Nat.mod_lt _ hq⟩
  funext ab
  simp only [pullAff, LinearMap.coe_mk, AddHom.coe_mk, zero_add, LinearEquiv.coe_coe]
  change boolToZ2 (f2mmRect p k q (fun r => z2ToBool (mmInputEquiv p k q ab r)) idx) =
    mmQuad (k := k) (Matrix.single i₀ j₀ 1) ab
  simp only [f2mmRect, hq, ↓reduceDIte]
  rw [foldl_xor_boolToZ2]
  change (0 : ZMod 2) + _ = mmQuad (k := k) (Matrix.single i₀ j₀ 1) ab
  rw [zero_add, ← Fin.sum_univ_def]
  unfold mmQuad
  have hrhs : ∑ i : Fin p, ∑ j : Fin q,
      Matrix.single i₀ j₀ (1 : ZMod 2) i j * ∑ r : Fin k, ab.1 i r * ab.2 r j =
      ∑ r : Fin k, ab.1 i₀ r * ab.2 r j₀ := by
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro hj; exact absurd (Finset.mem_univ j₀) hj
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => by simp [hi.symm]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  rw [hrhs]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [boolToZ2_and, boolToZ2_z2ToBool]
  have hA : mmInputEquiv p k q ab ⟨i₀.1 * k + r.1, by
      have h1 : i₀.1 * k + r.1 < p * k := by
        calc i₀.1 * k + r.1 < i₀.1 * k + k := Nat.add_lt_add_left r.isLt _
          _ = (i₀.1 + 1) * k := by ring
          _ ≤ p * k := Nat.mul_le_mul_right k i₀.isLt
      omega⟩ = ab.1 i₀ r := by
    have hk : 0 < k := Nat.pos_of_ne_zero (by intro h0; subst h0; exact r.elim0)
    have h1 : i₀.1 * k + r.1 < p * k := by
      calc i₀.1 * k + r.1 < i₀.1 * k + k := Nat.add_lt_add_left r.isLt _
        _ = (i₀.1 + 1) * k := by ring
        _ ≤ p * k := Nat.mul_le_mul_right k i₀.isLt
    simp only [mmInputEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, h1, ↓reduceDIte, hk]
    have hdiv : (i₀.1 * k + r.1) / k = i₀.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt r.isLt, add_zero]
    have hmod : (i₀.1 * k + r.1) % k = r.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    have hi_eq : (⟨(i₀.1 * k + r.1) / k, Nat.div_lt_of_lt_mul (mul_comm p k ▸ h1)⟩ : Fin p) = i₀ := Fin.ext hdiv
    have hr_eq : (⟨(i₀.1 * k + r.1) % k, Nat.mod_lt _ hk⟩ : Fin k) = r := Fin.ext hmod
    rw [hi_eq, hr_eq]
  have hB : mmInputEquiv p k q ab ⟨p * k + (r.1 * q + j₀.1), by
      have h2 : r.1 * q + j₀.1 < k * q := by
        calc r.1 * q + j₀.1 < r.1 * q + q := Nat.add_lt_add_left j₀.isLt _
          _ = (r.1 + 1) * q := by ring
          _ ≤ k * q := Nat.mul_le_mul_right q r.isLt
      omega⟩ = ab.2 r j₀ := by
    have hnot : ¬ (p * k + (r.1 * q + j₀.1) < p * k) := by omega
    simp only [mmInputEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hnot, ↓reduceDIte, hq]
    have hsub : p * k + (r.1 * q + j₀.1) - p * k = r.1 * q + j₀.1 := by omega
    have hdiv : (p * k + (r.1 * q + j₀.1) - p * k) / q = r.1 := by
      rw [hsub, Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt j₀.isLt, add_zero]
    have hmod : (p * k + (r.1 * q + j₀.1) - p * k) % q = j₀.1 := by
      rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j₀.isLt]
    have ht : p * k + (r.1 * q + j₀.1) - p * k < k * q := by
      rw [hsub]
      calc r.1 * q + j₀.1 < r.1 * q + q := Nat.add_lt_add_left j₀.isLt _
        _ = (r.1 + 1) * q := by ring
        _ ≤ k * q := Nat.mul_le_mul_right q r.isLt
    have hr_eq : (⟨(p * k + (r.1 * q + j₀.1) - p * k) / q, Nat.div_lt_of_lt_mul (mul_comm k q ▸ ht)⟩ : Fin k) = r := Fin.ext hdiv
    have hj_eq : (⟨(p * k + (r.1 * q + j₀.1) - p * k) % q, Nat.mod_lt _ hq⟩ : Fin q) = j₀ := Fin.ext hmod
    rw [hr_eq, hj_eq]
  rw [hA, hB]

lemma ambientSubspace_f2mmRect_map_eq (p k q : ℕ) :
    (ambientSubspace (f2mmRect p k q)).map (pullAff 0 (mmInputEquiv p k q).toLinearMap) =
      mmAmbient p k q := by
  let e := mmInputEquiv p k q
  apply le_antisymm
  · rw [ambientSubspace, Submodule.map_sup]
    apply sup_le
    · rintro _ ⟨f, hf, rfl⟩
      exact Submodule.mem_sup_left (pullAff_mem_affine 0 e.toLinearMap hf)
    · rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨idx, rfl⟩, rfl⟩
      apply Submodule.mem_sup_right
      rw [pullAff_f2mmRect_eq_mmQuad idx]
      exact ⟨_, rfl⟩
  · apply sup_le
    · rintro f ⟨ℓ, c, hf⟩
      refine ⟨fun y => ℓ (e.symm y) + c,
        Submodule.mem_sup_left ⟨ℓ.comp e.symm.toLinearMap, c, fun _ => rfl⟩, ?_⟩
      funext ab
      simp only [pullAff, LinearMap.coe_mk, AddHom.coe_mk, zero_add, LinearEquiv.coe_coe]
      change ℓ (e.symm (e ab)) + c = f ab
      rw [LinearEquiv.symm_apply_apply]
      exact (hf ab).symm
    · rintro _ ⟨M, rfl⟩
      have hdecomp : mmQuad (k := k) M =
          ∑ i : Fin p, ∑ j : Fin q, M i j • mmQuad (k := k) (Matrix.single i j 1) := by
        have hM : M = ∑ i : Fin p, ∑ j : Fin q, M i j • Matrix.single i j (1 : ZMod 2) := by
          ext i₀ j₀
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single i₀]
          · rw [Finset.sum_eq_single j₀]
            · simp
            · intro j _ hj; simp [hj]
            · intro hj; exact absurd (Finset.mem_univ j₀) hj
          · intro i _ hi
            exact Finset.sum_eq_zero fun j _ => by simp [hi]
          · intro hi; exact absurd (Finset.mem_univ i₀) hi
        conv_lhs => rw [hM]
        change mmQuadLin p k q (∑ i : Fin p, ∑ j : Fin q, M i j • Matrix.single i j 1) = _
        simp only [map_sum, map_smul]; rfl
      change mmQuad (k := k) M ∈ _
      rw [hdecomp]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ ?_
      have hq : 0 < q := Nat.pos_of_ne_zero (by intro h0; subst h0; exact j.elim0)
      let idx : Fin (p * q) := ⟨i.1 * q + j.1, by
        calc i.1 * q + j.1 < i.1 * q + q := Nat.add_lt_add_left j.isLt _
          _ = (i.1 + 1) * q := by ring
          _ ≤ p * q := Nat.mul_le_mul_right q i.isLt⟩
      have hidx_eq : mmQuad (k := k) (Matrix.single i j 1) =
          pullAff 0 e.toLinearMap
            (fun x => boolToZ2 (f2mmRect p k q (fun r => z2ToBool (x r)) idx)) := by
        rw [pullAff_f2mmRect_eq_mmQuad idx]
        have hdiv : idx.1 / q = i.1 := by
          dsimp [idx]; rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt j.isLt, add_zero]
        have hmod : idx.1 % q = j.1 := by
          dsimp [idx]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        congr 2
        · exact Fin.ext hdiv.symm
        · exact Fin.ext hmod.symm
      rw [hidx_eq]
      exact ⟨_, Submodule.mem_sup_right (Submodule.subset_span ⟨idx, rfl⟩), rfl⟩

lemma matrix_rank_pos_of_ne_zero {p q : ℕ} {M : Matrix (Fin p) (Fin q) (ZMod 2)} (hM : M ≠ 0) :
    1 ≤ M.rank := by
  have hne : M.mulVecLin ≠ 0 := by
    intro h0; apply hM
    ext i j
    have hv : M.mulVec (Pi.single j 1) i = 0 := congrFun (LinearMap.congr_fun h0 (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using hv
  have hr : LinearMap.range M.mulVecLin ≠ ⊥ := by
    intro hbot; apply hne
    apply LinearMap.ext; intro v
    have hm : M.mulVecLin v ∈ (⊥ : Submodule (ZMod 2) (Fin p → ZMod 2)) :=
      hbot ▸ LinearMap.mem_range_self M.mulVecLin v
    simpa using hm
  have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) :=
    Nat.pos_of_ne_zero (fun h0 => hr ((Submodule.finrank_eq_zero).mp h0))
  exact hpos

lemma mmQuad_not_mem_affine_of_ne_zero {p k q : ℕ} (hk : 1 ≤ k)
    {M : Matrix (Fin p) (Fin q) (ZMod 2)} (hM : M ≠ 0) :
    mmQuad (k := k) M ∉ affineSubspace (MMInput p k q) := by
  intro haff
  have hpol0 : polarForm (mmQuad_isQuad (k := k) M) = 0 := by
    apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
    exact polarVal_zero_of_mem_affine haff a b
  have hrk0 : quadRank (mmQuad_isQuad (k := k) M) = 0 := (altRank_eq_zero_iff _).mpr hpol0
  rw [mmQuad_quadRank_eq] at hrk0
  have hrpos := matrix_rank_pos_of_ne_zero hM
  have : 2 * k * M.rank ≥ 2 := by nlinarith
  omega

/-- Exact `r₁ = p * q` ambient dimension for `F2MM_{p, k, q}` (`k ≥ 1`). -/
theorem ambientSubspace_f2mmRect_finrank {p k q : ℕ} (hk : 1 ≤ k) :
    Module.finrank (ZMod 2) (affineSubspace (Fin (p * k + k * q) → ZMod 2)) + p * q =
      Module.finrank (ZMod 2) (ambientSubspace (f2mmRect p k q)) := by
  let e := mmInputEquiv p k q
  have hpinj : Function.Injective (pullAff 0 e.toLinearMap) := by
    intro f g h
    funext x
    have hx := congrFun h (e.symm x)
    simpa [pullAff] using hx
  have hdim_amb : Module.finrank (ZMod 2) (ambientSubspace (f2mmRect p k q)) =
      Module.finrank (ZMod 2) (mmAmbient p k q) := by
    rw [← ambientSubspace_f2mmRect_map_eq p k q]
    exact (finrank_map_eq_of_inj (pullAff 0 e.toLinearMap) hpinj _).symm
  have haff_map : (affineSubspace (Fin (p * k + k * q) → ZMod 2)).map (pullAff 0 e.toLinearMap) =
      affineSubspace (MMInput p k q) := by
    apply le_antisymm
    · rintro _ ⟨f, hf, rfl⟩; exact pullAff_mem_affine 0 e.toLinearMap hf
    · rintro f ⟨ℓ, c, hf⟩
      refine ⟨fun y => ℓ (e.symm y) + c, ⟨ℓ.comp e.symm.toLinearMap, c, fun _ => rfl⟩, ?_⟩
      funext ab
      simp only [pullAff, LinearMap.coe_mk, AddHom.coe_mk, zero_add, LinearEquiv.coe_coe]
      change ℓ (e.symm (e ab)) + c = f ab
      rw [LinearEquiv.symm_apply_apply]
      exact (hf ab).symm
  have hdim_aff : Module.finrank (ZMod 2) (affineSubspace (Fin (p * k + k * q) → ZMod 2)) =
      Module.finrank (ZMod 2) (affineSubspace (MMInput p k q)) := by
    rw [← haff_map]
    exact (finrank_map_eq_of_inj (pullAff 0 e.toLinearMap) hpinj _).symm
  rw [hdim_amb, hdim_aff]
  have hinf : affineSubspace (MMInput p k q) ⊓ LinearMap.range (mmQuadLin p k q) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨haff, ⟨M, rfl⟩⟩
    by_cases hM : M = 0
    · rw [hM]; change mmQuad (k := k) 0 = 0; funext ab; simp [mmQuad]
    · exact absurd haff (mmQuad_not_mem_affine_of_ne_zero hk hM)
  have hlin_inj : Function.Injective (mmQuadLin p k q) := by
    rw [injective_iff_map_eq_zero]
    intro M hM
    by_contra hne
    have haff : mmQuad (k := k) M ∈ affineSubspace (MMInput p k q) := by
      change mmQuadLin p k q M ∈ _; rw [hM]; exact Submodule.zero_mem _
    exact mmQuad_not_mem_affine_of_ne_zero hk hne haff
  have hrg : Module.finrank (ZMod 2) (LinearMap.range (mmQuadLin p k q)) = p * q := by
    rw [(LinearEquiv.ofInjective (mmQuadLin p k q) hlin_inj).symm.finrank_eq]
    rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (affineSubspace (MMInput p k q)) (LinearMap.range (mmQuadLin p k q))
  rw [hinf, finrank_bot, add_zero, hrg] at hsup
  exact hsup.symm

/-! ## Section 2: Track 1 — Unrestricted `MC(F2MM_n) ≥ 2 n² - n` (Min-Rank Compression) & Baseline `n² + n - 1` -/

/-! ### 2.1 Universal Monotonicity of `SlackClosed` Under Linear Pullbacks (`slackClosed_of_pullAff`) -/

/-- **Universal Monotonicity of `SlackClosed` under ANY affine pullback:**
For ANY `x₀ : E` and ANY `L : E' →ₗ[ZMod 2] E` (even if outputs vanish on `range L`!),
`SlackClosed s (affineSubspace E' ⊔ A.map (pullAff x₀ L)) → SlackClosed s A`. -/
theorem slackClosed_of_pullAff {E E' : Type}
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    [AddCommGroup E'] [Module (ZMod 2) E'] [Fintype E']
    (x₀ : E) (L : E' →ₗ[ZMod 2] E) {s : ℕ}
    {A : Submodule (ZMod 2) (F2Fun E)}
    (hSlack : SlackClosed s ((affineSubspace E') ⊔ A.map (pullAff x₀ L))) :
    SlackClosed s A := by
  intro m W hChain hAW hdim
  let φ := pullAff x₀ L
  let A' : Submodule (ZMod 2) (F2Fun E') := (affineSubspace E') ⊔ A.map φ
  let W' : Submodule (ZMod 2) (F2Fun E') := (affineSubspace E') ⊔ W.map φ
  have hChain' : GateChain m W' := gateChain_pullAff x₀ L hChain
  have hA'W' : A' ≤ W' := sup_le_sup_left (Submodule.map_mono hAW) _
  -- Quotient map `ψ : W →ₗ F2Fun E' ⧸ A'` has `A_in_W ≤ ker ψ` and `range ψ = W'.map (mkQ A')`:
  let ψ : W →ₗ[ZMod 2] (F2Fun E' ⧸ A') := (Submodule.mkQ A').comp (φ.comp W.subtype)
  let A_in_W : Submodule (ZMod 2) W := A.comap W.subtype
  have hker : A_in_W ≤ LinearMap.ker ψ := by
    rintro ⟨x, hxW⟩ hxA
    change (Submodule.mkQ A') (φ x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_right (Submodule.mem_map_of_mem hxA)
  have hA_eq : Module.finrank (ZMod 2) A_in_W = Module.finrank (ZMod 2) A := by
    have hmap : A_in_W.map W.subtype = A := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hAW]
    have h1 := finrank_map_eq_of_inj W.subtype W.injective_subtype A_in_W
    rw [hmap] at h1; exact h1.symm
  have hrange : LinearMap.range ψ = W'.map (Submodule.mkQ A') := by
    apply le_antisymm
    · rintro _ ⟨⟨x, hxW⟩, rfl⟩
      exact ⟨φ x, Submodule.mem_sup_right (Submodule.mem_map_of_mem hxW), rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, ⟨x, hxW, rfl⟩, rfl⟩
      refine ⟨⟨x, hxW⟩, ?_⟩
      change (Submodule.mkQ A') (φ x) = (Submodule.mkQ A') (y₁ + φ x)
      rw [map_add]
      have hzero : (Submodule.mkQ A') y₁ = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_sup_left hy₁
      rw [hzero, zero_add]
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  have hker_ge : Module.finrank (ZMod 2) A ≤ Module.finrank (ZMod 2) (LinearMap.ker ψ) := by
    rw [← hA_eq]; exact Submodule.finrank_mono hker
  have hrange_le : Module.finrank (ZMod 2) (LinearMap.range ψ) ≤ s := by omega
  let qmap : W' →ₗ[ZMod 2] (F2Fun E' ⧸ A') := (Submodule.mkQ A').comp W'.subtype
  have hq_rn := LinearMap.finrank_range_add_finrank_ker qmap
  have hq_range : LinearMap.range qmap = W'.map (Submodule.mkQ A') := by ext z; simp [qmap]
  have hq_ker : Module.finrank (ZMod 2) (LinearMap.ker qmap) = Module.finrank (ZMod 2) A' := by
    have hk : (LinearMap.ker qmap).map W'.subtype = A' := by
      ext y
      simp only [Submodule.mem_map, LinearMap.mem_ker, qmap, LinearMap.comp_apply,
        Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨fun ⟨⟨_, _⟩, hy, rfl⟩ => hy, fun hy => ⟨⟨y, hA'W' hy⟩, hy, rfl⟩⟩
    have h1 := finrank_map_eq_of_inj W'.subtype W'.injective_subtype (LinearMap.ker qmap)
    rw [hk] at h1; exact h1.symm
  rw [hq_range, ← hrange, hq_ker] at hq_rn
  have hW'_le : Module.finrank (ZMod 2) W' ≤ Module.finrank (ZMod 2) A' + s := by omega
  exact hSlack m W' hChain' hA'W' hW'_le

/-! ### 2.2 Symplectic Rank Invariance Under `K ⊔ ker B` & Block-Zero Subspaces `mmBlockZero` -/

/-- For ANY symmetric bilinear form `B : E →ₗ E →ₗ ZMod 2` and ANY subspace `K ≤ E`,
restricting `B` to `K ⊔ LinearMap.ker B` has the EXACT SAME `altRank` as restricting `B` to `K`! -/
lemma altRank_pullBilin_sup_ker {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (hSymm : ∀ x y : E, B x y = B y x)
    (K : Submodule (ZMod 2) E) :
    altRank (pullBilin (K ⊔ LinearMap.ker B).subtype B) = altRank (pullBilin K.subtype B) := by
  let S := K ⊔ LinearMap.ker B
  let ι : ↥K →ₗ[ZMod 2] ↥S := Submodule.inclusion le_sup_left
  let R : (↥S →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (↥K →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun φ => φ.comp ι
      map_add' := fun _ _ => by ext _; rfl
      map_smul' := fun _ _ => by ext _; rfl }
  -- `R` maps `range (pullBilin S.subtype B)` ONTO `range (pullBilin K.subtype B)`:
  have hmap_eq : (LinearMap.range (pullBilin S.subtype B)).map R =
      LinearMap.range (pullBilin K.subtype B) := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨⟨z, hzS⟩, rfl⟩, rfl⟩
      rcases Submodule.mem_sup.mp hzS with ⟨x, hxK, z₀, hz₀, rfl⟩
      refine ⟨⟨x, hxK⟩, ?_⟩
      ext ⟨y, hyK⟩
      change B x y = B (x + z₀) y
      rw [map_add, LinearMap.add_apply, LinearMap.mem_ker.mp hz₀, LinearMap.zero_apply, add_zero]
    · rintro _ ⟨⟨x, hxK⟩, rfl⟩
      refine ⟨pullBilin S.subtype B ⟨x, Submodule.mem_sup_left hxK⟩, ⟨⟨x, Submodule.mem_sup_left hxK⟩, rfl⟩, ?_⟩
      ext ⟨y, hyK⟩; rfl
  -- `R` is INJECTIVE on `range (pullBilin S.subtype B)`:
  have hinj : ∀ φ ∈ LinearMap.range (pullBilin S.subtype B), R φ = 0 → φ = 0 := by
    rintro _ ⟨⟨z, hzS⟩, rfl⟩ hR0
    ext ⟨w, hwS⟩
    rcases Submodule.mem_sup.mp hwS with ⟨y, hyK, w₀, hw₀, rfl⟩
    change B z (y + w₀) = 0
    rw [map_add]
    have h1 : B z y = 0 := LinearMap.congr_fun hR0 ⟨y, hyK⟩
    have h2 : B z w₀ = 0 := by
      rw [hSymm z w₀, LinearMap.mem_ker.mp hw₀, LinearMap.zero_apply]
    rw [h1, h2, add_zero]
  unfold altRank
  rw [← hmap_eq]
  -- Prove `finrank (range.map R) = finrank range` using injectivity on the submodule:
  let f : ↥(LinearMap.range (pullBilin S.subtype B)) →ₗ[ZMod 2] (↥K →ₗ[ZMod 2] ZMod 2) :=
    R.comp (LinearMap.range (pullBilin S.subtype B)).subtype
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro ⟨φ, hφ⟩ h0
    exact Subtype.ext (hinj φ hφ h0)
  have hf_rg : LinearMap.range f = (LinearMap.range (pullBilin S.subtype B)).map R := by
    ext ψ; simp [f]
  rw [← hf_rg]
  exact (LinearEquiv.ofInjective f hf_inj).finrank_eq

/-- Block-zero subspace `H(X, Y) = { (A, B) | Xᵀ A = 0 ∧ B Y = 0 } ≤ MMInput p k q`. -/
def mmBlockZero {p k q : ℕ}
    (X : Submodule (ZMod 2) (Fin p → ZMod 2))
    (Y : Submodule (ZMod 2) (Fin q → ZMod 2)) : Submodule (ZMod 2) (MMInput p k q) where
  carrier := { ab |
    (∀ x ∈ X, ∀ r : Fin k, ∑ i : Fin p, x i * ab.1 i r = 0) ∧
    (∀ y ∈ Y, ∀ r : Fin k, ∑ j : Fin q, ab.2 r j * y j = 0) }
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨fun x hx r => ?_, fun y hy r => ?_⟩
    · simp only [Prod.fst_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, ha1 x hx r, hb1 x hx r, add_zero]
    · simp only [Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, ha2 y hy r, hb2 y hy r, add_zero]
  zero_mem' := ⟨fun _ _ _ => by simp, fun _ _ _ => by simp⟩
  smul_mem' := by
    rintro c a ⟨ha1, ha2⟩
    refine ⟨fun x hx r => ?_, fun y hy r => ?_⟩
    · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum,
        ha1 x hx r, mul_zero]
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
        ha2 y hy r, mul_zero]

/-- **Exact Kernel Characterization:** `LinearMap.ker (polarForm (mmQuad M)) = mmBlockZero (range M.mulVecLin) (range Mᵀ.mulVecLin)`! -/
lemma ker_polarForm_mmQuad_eq {p k q : ℕ} (M : Matrix (Fin p) (Fin q) (ZMod 2)) :
    LinearMap.ker (polarForm (mmQuad_isQuad (k := k) M)) =
      mmBlockZero (LinearMap.range M.mulVecLin) (LinearMap.range Mᵀ.mulVecLin) := by
  ext ab
  rw [LinearMap.mem_ker, ← mmDualEquiv_comp_mmPolarOp (k := k) M, LinearMap.comp_apply]
  have heq0 : (mmDualEquiv p k q).toLinearMap (mmPolarOp (k := k) M ab) = 0 ↔
      mmPolarOp (k := k) M ab = 0 :=
    ⟨fun h => (mmDualEquiv p k q).injective (by simpa using h), fun h => by simp [h]⟩
  rw [heq0]
  constructor
  · intro h0
    have hA0 : ∀ i r, M.mulVec (ab.2 r) i = 0 := fun i r =>
      congrFun (congrFun (congrArg Prod.fst h0) i) r
    have hB0 : ∀ r j, Mᵀ.mulVec (fun i => ab.1 i r) j = 0 := fun r j =>
      congrFun (congrFun (congrArg Prod.snd h0) r) j
    refine ⟨?_, ?_⟩
    · rintro _ ⟨v, rfl⟩ r
      change ∑ i : Fin p, (∑ j : Fin q, M i j * v j) * ab.1 i r = 0
      calc ∑ i : Fin p, (∑ j : Fin q, M i j * v j) * ab.1 i r
          = ∑ i : Fin p, ∑ j : Fin q, v j * (M i j * ab.1 i r) :=
            Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin q, ∑ i : Fin p, v j * (M i j * ab.1 i r) := Finset.sum_comm
        _ = ∑ j : Fin q, v j * Mᵀ.mulVec (fun i => ab.1 i r) j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.mul_sum]; rfl
        _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hB0 r j, mul_zero]
    · rintro _ ⟨u, rfl⟩ r
      change ∑ j : Fin q, ab.2 r j * (∑ i : Fin p, M i j * u i) = 0
      calc ∑ j : Fin q, ab.2 r j * (∑ i : Fin p, M i j * u i)
          = ∑ j : Fin q, ∑ i : Fin p, u i * (M i j * ab.2 r j) :=
            Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin p, ∑ j : Fin q, u i * (M i j * ab.2 r j) := Finset.sum_comm
        _ = ∑ i : Fin p, u i * M.mulVec (ab.2 r) i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum]; rfl
        _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hA0 i r, mul_zero]
  · rintro ⟨h1, h2⟩
    apply Prod.ext
    · funext i r
      have := h2 (Mᵀ.mulVec (Pi.single i 1)) ⟨Pi.single i 1, rfl⟩ r
      change M.mulVec (ab.2 r) i = 0
      have hEq : M.mulVec (ab.2 r) i = ∑ j : Fin q, ab.2 r j * Mᵀ.mulVec (Pi.single i 1) j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single i]
        · simp [mul_comm]
        · intro i' _ hi'; simp [hi']
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hEq]; exact this
    · funext r' j'
      have := h1 (M.mulVec (Pi.single j' 1)) ⟨Pi.single j' 1, rfl⟩ r'
      change Mᵀ.mulVec (fun i => ab.1 i r') j' = 0
      have hEq : Mᵀ.mulVec (fun i => ab.1 i r') j' = ∑ i : Fin p, M.mulVec (Pi.single j' 1) i * ab.1 i r' := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single j']
        · simp
        · intro j₀ _ hj₀; simp [hj₀]
        · intro hj; exact absurd (Finset.mem_univ j') hj
      rw [hEq]; exact this

/-- Standard orthogonal complement `X⊥ = { v | ∀ x ∈ X, x · v = 0 } ≤ (Fin n → ZMod 2)`. -/
def f2Orth {n : ℕ} (X : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := { v | ∀ x ∈ X, ∑ i : Fin n, x i * v i = 0 }
  add_mem' := by
    intro v₁ v₂ h1 h2 x hx
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h1 x hx, h2 x hx, add_zero]
  zero_mem' := fun _ _ => by simp
  smul_mem' := by
    intro c v hv x hx
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, hv x hx, mul_zero]

lemma finrank_f2Orth {n : ℕ} (X : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Module.finrank (ZMod 2) (f2Orth X) + Module.finrank (ZMod 2) X = n := by
  let Φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (↥X →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun v =>
        { toFun := fun x => ∑ i : Fin n, x.1 i * v i
          map_add' := fun x₁ x₂ => by simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c x => by simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
      map_add' := fun v₁ v₂ => by
        ext x; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext x; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm, ← Finset.mul_sum] }
  have hker : LinearMap.ker Φ = f2Orth X := by
    ext v
    simp only [LinearMap.mem_ker, f2Orth, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro h x hx; exact LinearMap.congr_fun h ⟨x, hx⟩
    · intro h; ext ⟨x, hx⟩; exact h x hx
  have hsurj : Function.Surjective Φ := by
    intro ψ
    -- Extend `ψ` to a linear functional on `Fin n → ZMod 2` using a complement `C` of `X`:
    rcases Submodule.exists_isCompl X with ⟨C, hC⟩
    let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ψ.comp (X.projectionOnto C hC)
    refine ⟨fun i => φ (Pi.single i 1), ?_⟩
    ext ⟨x, hx⟩
    change ∑ i : Fin n, x i * φ (Pi.single i 1) = ψ ⟨x, hx⟩
    have hx_eq : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hφx : φ x = ψ ⟨x, hx⟩ := by
      change ψ (X.projectionOnto C hC x) = ψ ⟨x, hx⟩
      rw [Submodule.projectionOnto_apply_left hC ⟨x, hx⟩]
    rw [← hφx]
    conv_rhs => rw [hx_eq]
    simp [map_sum, map_smul, smul_eq_mul]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker,
      Module.finrank_fin_fun, add_comm] at hrn
  exact hrn

/-- Explicit linear equivalence `MMInput (p - dim X) k (q - dim Y) ≃ₗ mmBlockZero X Y`
that pushes `mmQuad` forward surjectively onto all matrices of size `(p - dim X) × (q - dim Y)`! -/
lemma exists_mmBlockZero_equiv {p k q : ℕ}
    (X : Submodule (ZMod 2) (Fin p → ZMod 2))
    (Y : Submodule (ZMod 2) (Fin q → ZMod 2)) :
    let p' := p - Module.finrank (ZMod 2) X
    let q' := q - Module.finrank (ZMod 2) Y
    ∃ (e : MMInput p' k q' ≃ₗ[ZMod 2] ↥(mmBlockZero (k := k) X Y))
      (S : Matrix (Fin p) (Fin q) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin p') (Fin q') (ZMod 2)),
      Function.Surjective S ∧
      ∀ M : Matrix (Fin p) (Fin q) (ZMod 2),
        pullAff 0 ((mmBlockZero (k := k) X Y).subtype.comp e.toLinearMap) (mmQuad (k := k) M) =
          mmQuad (k := k) (S M) := by
  intro p' q'
  have hp' : Module.finrank (ZMod 2) (f2Orth X) = p' := by
    have := finrank_f2Orth X; omega
  have hq' : Module.finrank (ZMod 2) (f2Orth Y) = q' := by
    have := finrank_f2Orth Y; omega
  let bX : Module.Basis (Fin p') (ZMod 2) ↥(f2Orth X) := Module.finBasisOfFinrankEq (ZMod 2) _ hp'
  let bY : Module.Basis (Fin q') (ZMod 2) ↥(f2Orth Y) := Module.finBasisOfFinrankEq (ZMod 2) _ hq'
  let eX : (Fin p' → ZMod 2) ≃ₗ[ZMod 2] ↥(f2Orth X) := bX.equivFun.symm
  let eY : (Fin q' → ZMod 2) ≃ₗ[ZMod 2] ↥(f2Orth Y) := bY.equivFun.symm
  -- Embed `eX` and `eY` into matrices `P : p × p'`, `Q : q × q'` with full column rank:
  let P : Matrix (Fin p) (Fin p') (ZMod 2) := fun i a => (bX a).1 i
  let Q : Matrix (Fin q) (Fin q') (ZMod 2) := fun j b => (bY b).1 j
  have heX_apply : ∀ v : Fin p' → ZMod 2, ∀ i : Fin p, (eX v).1 i = ∑ a : Fin p', P i a * v a := by
    intro v i
    have h1 : eX v = ∑ a : Fin p', v a • bX a := by
      simp [eX, Module.Basis.equivFun_symm_apply]
    rw [h1, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, P]
    exact mul_comm _ _
  have heY_apply : ∀ w : Fin q' → ZMod 2, ∀ j : Fin q, (eY w).1 j = ∑ b : Fin q', Q j b * w b := by
    intro w j
    have h1 : eY w = ∑ b : Fin q', w b • bY b := by
      simp [eY, Module.Basis.equivFun_symm_apply]
    rw [h1, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Q]
    exact mul_comm _ _
  -- Build equivalence `e : MMInput p' k q' ≃ₗ mmBlockZero X Y`:
  let e : MMInput p' k q' ≃ₗ[ZMod 2] ↥(mmBlockZero (k := k) X Y) :=
    { toFun := fun ab =>
        ⟨(fun i r => (eX (fun a => ab.1 a r)).1 i, fun r j => (eY (ab.2 r)).1 j),
         ⟨fun x hx r => (eX (fun a => ab.1 a r)).2 x hx,
          fun y hy r => by
            have := (eY (ab.2 r)).2 y hy
            simpa [mul_comm] using this⟩⟩
      invFun := fun z =>
        (fun a r => eX.symm ⟨fun i => z.1.1 i r, fun x hx => z.2.1 x hx r⟩ a,
         fun r b => eY.symm ⟨z.1.2 r, fun y hy => by simpa [mul_comm] using z.2.2 y hy r⟩ b)
      map_add' := fun ab₁ ab₂ => by
        apply Subtype.ext; apply Prod.ext
        · funext i r
          have h1 : (fun a => (ab₁ + ab₂).1 a r) = (fun a => ab₁.1 a r) + (fun a => ab₂.1 a r) := rfl
          change (eX (fun a => (ab₁ + ab₂).1 a r)).1 i = (eX (fun a => ab₁.1 a r)).1 i + (eX (fun a => ab₂.1 a r)).1 i
          rw [h1, map_add]; rfl
        · funext r j
          have h2 : (ab₁ + ab₂).2 r = ab₁.2 r + ab₂.2 r := rfl
          change (eY ((ab₁ + ab₂).2 r)).1 j = (eY (ab₁.2 r)).1 j + (eY (ab₂.2 r)).1 j
          rw [h2, map_add]; rfl
      map_smul' := fun c ab => by
        apply Subtype.ext; apply Prod.ext
        · funext i r
          have h1 : (fun a => (c • ab).1 a r) = c • (fun a => ab.1 a r) := rfl
          change (eX (fun a => (c • ab).1 a r)).1 i = c * (eX (fun a => ab.1 a r)).1 i
          rw [h1, map_smul]; rfl
        · funext r j
          have h2 : (c • ab).2 r = c • ab.2 r := rfl
          change (eY ((c • ab).2 r)).1 j = c * (eY (ab.2 r)).1 j
          rw [h2, map_smul]; rfl
      left_inv := fun ab => by
        apply Prod.ext
        · funext a r
          have h1 : (⟨fun i => (eX (fun a' => ab.1 a' r)).1 i, _⟩ : ↥(f2Orth X)) =
              eX (fun a' => ab.1 a' r) := Subtype.ext rfl
          simp only [h1, LinearEquiv.symm_apply_apply]
        · funext r' b'
          have h2 : (⟨fun j => (eY (ab.2 r')).1 j, _⟩ : ↥(f2Orth Y)) = eY (ab.2 r') := Subtype.ext rfl
          simp only [h2, LinearEquiv.symm_apply_apply]
      right_inv := fun z => by
        apply Subtype.ext; apply Prod.ext
        · funext i r
          change (eX (eX.symm ⟨fun i' => z.1.1 i' r, _⟩)).1 i = z.1.1 i r
          rw [LinearEquiv.apply_symm_apply]
        · funext r' j'
          change (eY (eY.symm ⟨z.1.2 r', _⟩)).1 j' = z.1.2 r' j'
          rw [LinearEquiv.apply_symm_apply] }
  -- Matrix compression map `S M = Pᵀ * M * Q`:
  let S : Matrix (Fin p) (Fin q) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin p') (Fin q') (ZMod 2) :=
    { toFun := fun M => Pᵀ * M * Q
      map_add' := fun M₁ M₂ => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M => by
        change Pᵀ * (c • M) * Q = c • (Pᵀ * M * Q)
        rw [Matrix.mul_smul, Matrix.smul_mul] }
  -- Surjectivity of `S`: extend `eX.symm` and `eY.symm` via complements to left-inverses `R_A : p × p'`, `R_B : q × q'`:
  have hS_surj : Function.Surjective S := by
    rcases Submodule.exists_isCompl (f2Orth X) with ⟨CX, hCX⟩
    rcases Submodule.exists_isCompl (f2Orth Y) with ⟨CY, hCY⟩
    let projX : (Fin p → ZMod 2) →ₗ[ZMod 2] (Fin p' → ZMod 2) :=
      eX.symm.toLinearMap.comp ((f2Orth X).projectionOnto CX hCX)
    let projY : (Fin q → ZMod 2) →ₗ[ZMod 2] (Fin q' → ZMod 2) :=
      eY.symm.toLinearMap.comp ((f2Orth Y).projectionOnto CY hCY)
    let RA : Matrix (Fin p) (Fin p') (ZMod 2) := fun i a => projX (Pi.single i 1) a
    let RB : Matrix (Fin q) (Fin q') (ZMod 2) := fun j b => projY (Pi.single j 1) b
    have hPA : Pᵀ * RA = (1 : Matrix (Fin p') (Fin p') (ZMod 2)) := by
      ext a₁ a₂
      change ∑ i : Fin p, P i a₁ * RA i a₂ = if a₁ = a₂ then 1 else 0
      have hlin : projX (bX a₁).1 = Pi.single a₁ (1 : ZMod 2) := by
        change eX.symm ((f2Orth X).projectionOnto CX hCX (bX a₁).1) = _
        rw [Submodule.projectionOnto_apply_left hCX (bX a₁)]
        ext a
        change bX.repr (bX a₁) a = (Pi.single a₁ (1 : ZMod 2) : Fin p' → ZMod 2) a
        rw [bX.repr_self]; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
      have hexp : (bX a₁).1 = ∑ i : Fin p, (bX a₁).1 i • Pi.single i (1 : ZMod 2) := by
        ext i'; simp [Finset.sum_apply, Pi.single_apply]
      have hval := congrFun hlin a₂
      conv_lhs at hval => rw [hexp, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hval
      simpa [P, RA, eq_comm] using hval
    have hQB : RBᵀ * Q = (1 : Matrix (Fin q') (Fin q') (ZMod 2)) := by
      ext b₁ b₂
      change ∑ j : Fin q, RB j b₁ * Q j b₂ = if b₁ = b₂ then 1 else 0
      have hlin : projY (bY b₂).1 = Pi.single b₂ (1 : ZMod 2) := by
        change eY.symm ((f2Orth Y).projectionOnto CY hCY (bY b₂).1) = _
        rw [Submodule.projectionOnto_apply_left hCY (bY b₂)]
        ext b
        change bY.repr (bY b₂) b = (Pi.single b₂ (1 : ZMod 2) : Fin q' → ZMod 2) b
        rw [bY.repr_self]; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
      have hexp : (bY b₂).1 = ∑ j : Fin q, (bY b₂).1 j • Pi.single j (1 : ZMod 2) := by
        ext j'; simp [Finset.sum_apply, Pi.single_apply]
      have hval := congrFun hlin b₁
      conv_lhs at hval => rw [hexp, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hval
      simpa [Q, RB, mul_comm, eq_comm] using hval
    intro N
    refine ⟨RA * N * RBᵀ, ?_⟩
    change Pᵀ * (RA * N * RBᵀ) * Q = N
    calc Pᵀ * (RA * N * RBᵀ) * Q
        = (Pᵀ * RA) * N * (RBᵀ * Q) := by simp [Matrix.mul_assoc]
      _ = (1 : Matrix (Fin p') (Fin p') (ZMod 2)) * N * (1 : Matrix (Fin q') (Fin q') (ZMod 2)) := by rw [hPA, hQB]
      _ = N := by rw [Matrix.one_mul, Matrix.mul_one]
  refine ⟨e, S, hS_surj, fun M => ?_⟩
  funext ab
  have hL0 : pullAff 0 ((mmBlockZero (k := k) X Y).subtype.comp e.toLinearMap) (mmQuad (k := k) M) ab =
      ∑ i : Fin p, ∑ j : Fin q, M i j * ∑ r : Fin k,
        (eX (fun a => ab.1 a r)).1 i * (eY (ab.2 r)).1 j := by
    simp [pullAff, mmQuad, e]
  have hR0 : mmQuad (k := k) (S M) ab =
      ∑ a : Fin p', ∑ b : Fin q', (Pᵀ * M * Q) a b * ∑ r : Fin k, ab.1 a r * ab.2 r b := rfl
  rw [hL0, hR0]
  simp_rw [heX_apply, heY_apply]
  have hL : ∀ i j, M i j * ∑ r : Fin k, (∑ a : Fin p', P i a * ab.1 a r) * (∑ b : Fin q', Q j b * ab.2 r b) =
      ∑ a : Fin p', ∑ b : Fin q', (P i a * M i j * Q j b) * ∑ r : Fin k, ab.1 a r * ab.2 r b := by
    intro i j
    rw [Finset.mul_sum]
    have h1 : ∀ r : Fin k, M i j * ((∑ a : Fin p', P i a * ab.1 a r) * (∑ b : Fin q', Q j b * ab.2 r b)) =
        ∑ a : Fin p', ∑ b : Fin q', (P i a * M i j * Q j b) * (ab.1 a r * ab.2 r b) := by
      intro r
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hL]
  rw [Finset.sum_comm]
  have hswap1 : ∑ j : Fin q, ∑ i : Fin p, ∑ a : Fin p', ∑ b : Fin q',
        (P i a * M i j * Q j b) * ∑ r : Fin k, ab.1 a r * ab.2 r b =
      ∑ a : Fin p', ∑ b : Fin q',
        (∑ j : Fin q, ∑ i : Fin p, P i a * M i j * Q j b) * ∑ r : Fin k, ab.1 a r * ab.2 r b := by
    calc ∑ j : Fin q, ∑ i : Fin p, ∑ a : Fin p', ∑ b : Fin q',
            (P i a * M i j * Q j b) * ∑ r : Fin k, ab.1 a r * ab.2 r b
        = ∑ j : Fin q, ∑ a : Fin p', ∑ i : Fin p, ∑ b : Fin q',
            (P i a * M i j * Q j b) * ∑ r : Fin k, ab.1 a r * ab.2 r b :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ a : Fin p', ∑ j : Fin q, ∑ i : Fin p, ∑ b : Fin q',
            (P i a * M i j * Q j b) * ∑ r : Fin k, ab.1 a r * ab.2 r b := Finset.sum_comm
      _ = ∑ a : Fin p', ∑ j : Fin q, ∑ b : Fin q', ∑ i : Fin p,
            (P i a * M i j * Q j b) * ∑ r : Fin k, ab.1 a r * ab.2 r b :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ a : Fin p', ∑ b : Fin q', ∑ j : Fin q, ∑ i : Fin p,
            (P i a * M i j * Q j b) * ∑ r : Fin k, ab.1 a r * ab.2 r b :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : Fin p', ∑ b : Fin q',
            (∑ j : Fin q, ∑ i : Fin p, P i a * M i j * Q j b) * ∑ r : Fin k, ab.1 a r * ab.2 r b :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  rw [hswap1]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]

/-! ### 2.3 Track 1B HEADLINE — The Min-Rank Compression Theorem (`MC(F2MM_n) ≥ 2 n² - n`) -/

/-- Restricted ambient subspace of `F2MM_{p, k, q}` on a linear subspace `K ≤ MMInput p k q`. -/
def mmRestrictedAmbient {p k q : ℕ} (K : Submodule (ZMod 2) (MMInput p k q)) :
    Submodule (ZMod 2) (F2Fun ↥K) :=
  (affineSubspace ↥K) ⊔ (mmAmbient p k q).map (pullAff 0 K.subtype)

lemma mmRestrictedAmbient_eq_sup_range {p k q : ℕ} (K : Submodule (ZMod 2) (MMInput p k q)) :
    mmRestrictedAmbient K =
      (affineSubspace ↥K) ⊔ LinearMap.range ((pullAff 0 K.subtype).comp (mmQuadLin p k q)) := by
  unfold mmRestrictedAmbient mmAmbient
  rw [Submodule.map_sup, ← sup_assoc]
  have hAff : (affineSubspace (MMInput p k q)).map (pullAff 0 K.subtype) ≤ affineSubspace ↥K := by
    rintro _ ⟨f, hf, rfl⟩; exact pullAff_mem_affine 0 K.subtype hf
  rw [sup_eq_left.mpr hAff, LinearMap.range_comp]

lemma mmRestrictedAmbient_le_quad {p k q : ℕ} (K : Submodule (ZMod 2) (MMInput p k q)) :
    mmRestrictedAmbient K ≤ quadSubspace ↥K := by
  rw [mmRestrictedAmbient_eq_sup_range]
  apply sup_le (affineSubspace_le_quadSubspace ↥K)
  rintro _ ⟨M, rfl⟩
  exact pullAff_isQuad 0 K.subtype (mmQuad_isQuad (k := k) M)

/-- **Track 1B HEADLINE ENGINE — The Min-Rank Compression Theorem (`mm_minRank_compression_slackClosed`):**
Fix inner dimension `k ≥ 2`. For EVERY `s, p, q : ℕ` and EVERY subspace `K ≤ MMInput p k q`
of codimension `t` (`finrank K + t = p * k + k * q`), if
**`s + t + 1 ≤ (k - 1) * min p q`**,
then **`SlackClosed s (mmRestrictedAmbient K)`** holds unconditionally! -/
theorem mm_minRank_compression_slackClosed {k : ℕ} (hk : 2 ≤ k) :
    ∀ (s nsum p q t : ℕ), p + q = nsum →
      ∀ (K : Submodule (ZMod 2) (MMInput p k q)),
        Module.finrank (ZMod 2) K + t = p * k + k * q →
        s + t + 1 ≤ (k - 1) * min p q →
        SlackClosed s (mmRestrictedAmbient K) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih_s =>
    intro nsum
    induction nsum using Nat.strongRecOn with
    | ind nsum ih_n =>
      intro p q t hsum K ht hbud
      classical
      have hE_dim : Module.finrank (ZMod 2) (MMInput p k q) = p * k + k * q := finrank_mmInput p k q
      have hpq_pos : 1 ≤ min p q := by
        by_contra h0; push Not at h0
        have hm0 : min p q = 0 := by omega
        rw [hm0, mul_zero] at hbud; omega
      have hp_pos : 1 ≤ p := le_trans hpq_pos (min_le_left p q)
      have hq_pos : 1 ≤ q := le_trans hpq_pos (min_le_right p q)
      -- Dichotomy: Compressible vs Compressed!
      by_cases hcomp : ∃ (X : Submodule (ZMod 2) (Fin p → ZMod 2))
          (Y : Submodule (ZMod 2) (Fin q → ZMod 2)),
          1 ≤ Module.finrank (ZMod 2) X + Module.finrank (ZMod 2) Y ∧
          (k - 1) * max (Module.finrank (ZMod 2) X) (Module.finrank (ZMod 2) Y) ≤
            (p * k + k * q) - Module.finrank (ZMod 2) ↥(K ⊔ mmBlockZero (k := k) X Y)
      · -- CASE 1 (Compressible): restrict to `H = mmBlockZero X Y` via `slackClosed_of_pullAff`!
        rcases hcomp with ⟨X, Y, hXY_pos, hXY_gain⟩
        let rA := Module.finrank (ZMod 2) X
        let rB := Module.finrank (ZMod 2) Y
        have hrA_le : rA ≤ p := by simpa [rA] using Submodule.finrank_le X
        have hrB_le : rB ≤ q := by simpa [rB] using Submodule.finrank_le Y
        let p' := p - rA
        let q' := q - rB
        let H := mmBlockZero (k := k) X Y
        rcases exists_mmBlockZero_equiv (k := k) X Y with ⟨e, S, hS_surj, hS_pull⟩
        let K' : Submodule (ZMod 2) (MMInput p' k q') := (K ⊓ H).comap (H.subtype.comp e.toLinearMap)
        -- Compute `finrank K'` and `t' := (p' * k + k * q') - finrank K'`:
        have hH_dim : Module.finrank (ZMod 2) H = p' * k + k * q' := by
          rw [← e.finrank_eq, finrank_mmInput]
        have hK'_dim : Module.finrank (ZMod 2) K' = Module.finrank (ZMod 2) ↥(K ⊓ H) := by
          have hinj : Function.Injective (H.subtype.comp e.toLinearMap) :=
            H.injective_subtype.comp e.injective
          have hmap : K'.map (H.subtype.comp e.toLinearMap) = K ⊓ H := by
            rw [Submodule.map_comap_eq, inf_eq_right]
            rintro z ⟨_, hzH⟩
            exact ⟨e.symm ⟨z, hzH⟩, by simp⟩
          have h1 := finrank_map_eq_of_inj (H.subtype.comp e.toLinearMap) hinj K'
          rw [hmap] at h1; exact h1.symm
        have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq K H
        have hKH_le_E : Module.finrank (ZMod 2) ↥(K ⊔ H) ≤ p * k + k * q := by
          rw [← hE_dim]; exact Submodule.finrank_le _
        have hK_le_sup : Module.finrank (ZMod 2) K ≤ Module.finrank (ZMod 2) ↥(K ⊔ H) :=
          Submodule.finrank_mono le_sup_left
        let t' := Module.finrank (ZMod 2) ↥(K ⊔ H) - Module.finrank (ZMod 2) K
        have ht'_eq : Module.finrank (ZMod 2) K' + t' = p' * k + k * q' := by
          rw [hK'_dim, ← hH_dim]; omega
        have ht'_gain : t' + ((p * k + k * q) - Module.finrank (ZMod 2) ↥(K ⊔ H)) = t := by omega
        have hmin_le : min p q ≤ min p' q' + max rA rB := by dsimp only [p', q']; omega
        have hbud' : s + t' + 1 ≤ (k - 1) * min p' q' := by
          have h1 : (k - 1) * min p q ≤ (k - 1) * min p' q' + (k - 1) * max rA rB := by
            rw [← mul_add]; exact Nat.mul_le_mul_left _ hmin_le
          have hXY_gain' : (k - 1) * max rA rB ≤ (p * k + k * q) - Module.finrank (ZMod 2) ↥(K ⊔ H) := hXY_gain
          have h2 : t' + (k - 1) * max rA rB ≤ t := by omega
          omega
        have hSlack' : SlackClosed s (mmRestrictedAmbient K') :=
          ih_n (p' + q') (by dsimp only [p', q', rA, rB] at *; omega) p' q' t' rfl K' ht'_eq hbud'
        -- Build linear map `L : K' →ₗ K` and verify `(Aff K') ⊔ (mmRestrictedAmbient K).map (pullAff 0 L) = mmRestrictedAmbient K'`:
        let L : ↥K' →ₗ[ZMod 2] ↥K :=
          { toFun := fun z => ⟨H.subtype (e z.1), z.2.1⟩
            map_add' := fun _ _ => by apply Subtype.ext; simp
            map_smul' := fun _ _ => by apply Subtype.ext; simp }
        have hpull_eq : (affineSubspace ↥K') ⊔ (mmRestrictedAmbient K).map (pullAff 0 L) =
            mmRestrictedAmbient K' := by
          rw [mmRestrictedAmbient_eq_sup_range K, mmRestrictedAmbient_eq_sup_range K']
          apply le_antisymm
          · apply sup_le le_sup_left
            rw [Submodule.map_sup]
            apply sup_le
            · rintro _ ⟨f, hf, rfl⟩; exact Submodule.mem_sup_left (pullAff_mem_affine 0 L hf)
            · rintro _ ⟨_, ⟨M, rfl⟩, rfl⟩
              apply Submodule.mem_sup_right
              refine ⟨S M, ?_⟩
              funext z
              have hval := congrFun (hS_pull M) z.1
              simpa [pullAff, L] using hval.symm
          · apply sup_le le_sup_left
            rintro _ ⟨N, rfl⟩
            rcases hS_surj N with ⟨M, rfl⟩
            apply Submodule.mem_sup_right
            refine ⟨pullAff 0 K.subtype (mmQuad (k := k) M), Submodule.mem_sup_right ⟨M, rfl⟩, ?_⟩
            funext z
            have hval := congrFun (hS_pull M) z.1
            simpa [pullAff, L] using hval
        refine slackClosed_of_pullAff 0 L ?_
        rwa [hpull_eq]
      · -- CASE 2 (Compressed): every nonzero `M ∈ 𝔽₂^{p × q}` has `quadRank (q_M|_K) ≥ 4 > 2`!
        push Not at hcomp
        have hrk_ge_4 : ∀ M : Matrix (Fin p) (Fin q) (ZMod 2), M ≠ 0 →
            4 ≤ quadRank (pullAff_isQuad 0 K.subtype (mmQuad_isQuad (k := k) M)) := by
          intro M hM
          let r := M.rank
          have hr_pos : 1 ≤ r := matrix_rank_pos_of_ne_zero hM
          let XM := LinearMap.range M.mulVecLin
          let YM := LinearMap.range Mᵀ.mulVecLin
          have hXM_dim : Module.finrank (ZMod 2) XM = r := rfl
          have hYM_dim : Module.finrank (ZMod 2) YM = r := Matrix.rank_transpose M
          have hlt := hcomp XM YM (by omega)
          rw [hXM_dim, hYM_dim, max_self] at hlt
          -- Use `altRank_interlacing_subspace` on `K ⊔ ker B` where `ker B = mmBlockZero XM YM`:
          let B := polarForm (mmQuad_isQuad (k := k) M)
          have hSymm : ∀ x y, B x y = B y x := fun x y => polarVal_symm _ x y
          have hker_eq : LinearMap.ker B = mmBlockZero (k := k) XM YM := ker_polarForm_mmQuad_eq M
          have hS_le_E : Module.finrank (ZMod 2) ↥(K ⊔ LinearMap.ker B) ≤ p * k + k * q := by
            rw [← hE_dim]; exact Submodule.finrank_le _
          have hinter := altRank_interlacing_subspace B (K ⊔ LinearMap.ker B)
            ((p * k + k * q) - Module.finrank (ZMod 2) ↥(K ⊔ LinearMap.ker B))
            (by rw [hE_dim]; omega)
          rw [altRank_pullBilin_sup_ker B hSymm K] at hinter
          have hpol_pull : polarForm (pullAff_isQuad 0 K.subtype (mmQuad_isQuad (k := k) M)) =
              pullBilin K.subtype B := by
            ext a b
            exact pullAff_polarVal 0 K.subtype (mmQuad_isQuad (k := k) M) a b
          have hB_rk : altRank B = 2 * k * r := mmQuad_quadRank_eq M
          rw [hker_eq] at hinter
          rw [quadRank, hpol_pull]
          -- `hlt : (p*k + k*q) - finrank (K ⊔ H) < (k - 1) * r`, so `≤ k * r - r - 1 ≤ k * r - 2`!
          have hkr : (k - 1) * r + r = k * r := by
            calc (k - 1) * r + r = ((k - 1) + 1) * r := by ring
              _ = k * r := by rw [Nat.sub_add_cancel (by omega)]
          have hc_le : (p * k + k * q) - Module.finrank (ZMod 2) ↥(K ⊔ mmBlockZero (k := k) XM YM) + 2 ≤ k * r := by
            omega
          have h4 : 2 * ((p * k + k * q) - Module.finrank (ZMod 2) ↥(K ⊔ mmBlockZero (k := k) XM YM)) + 4 ≤ 2 * k * r := by
            nlinarith
          omega
        -- Deduce `rk2Span (mmRestrictedAmbient K) = affineSubspace ↥K`:
        have hrk2_eq_aff : rk2Span (mmRestrictedAmbient K) = affineSubspace ↥K := by
          apply le_antisymm _ (affineSubspace_le_rk2Span _)
          unfold rk2Span
          apply sup_le le_rfl
          rw [Submodule.span_le]
          rintro f ⟨hfA, hfQ, hfRk⟩
          rw [mmRestrictedAmbient_eq_sup_range] at hfA
          rcases Submodule.mem_sup.mp hfA with ⟨a, ha, _, ⟨M, rfl⟩, rfl⟩
          by_cases hM : M = 0
          · have h0 : (pullAff 0 K.subtype).comp (mmQuadLin p k q) M = 0 := by
              rw [hM, map_zero]
            simpa [h0] using ha
          · -- `polarForm (a + q_M|_K) = polarForm (q_M|_K)` has rank `≥ 4 > 2`, contradiction!
            have hpol_eq : polarForm hfQ = polarForm (pullAff_isQuad 0 K.subtype (mmQuad_isQuad (k := k) M)) := by
              apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
              change polarVal (a + pullAff 0 K.subtype (mmQuad (k := k) M)) x y =
                polarVal (pullAff 0 K.subtype (mmQuad (k := k) M)) x y
              rw [polarVal_add, polarVal_zero_of_mem_affine ha x y, zero_add]
            have hrk_eq : quadRank hfQ = quadRank (pullAff_isQuad 0 K.subtype (mmQuad_isQuad (k := k) M)) := by
              unfold quadRank; rw [hpol_eq]
            have hge4 := hrk_ge_4 M hM
            omega
        -- `mmRestrictedAmbient K` is NOT contained in `rk2Span` (witness `M = Matrix.single 0 0 1 ≠ 0`):
        have hProper : ¬ mmRestrictedAmbient K ≤ rk2Span (mmRestrictedAmbient K) := by
          rw [hrk2_eq_aff]
          intro hle
          let M₀ : Matrix (Fin p) (Fin q) (ZMod 2) := Matrix.single ⟨0, hp_pos⟩ ⟨0, hq_pos⟩ 1
          have hM₀_ne : M₀ ≠ 0 := by
            intro h0
            have := congrFun (congrFun h0 ⟨0, hp_pos⟩) ⟨0, hq_pos⟩
            simp [M₀, Matrix.single] at this
          have hmem : pullAff 0 K.subtype (mmQuad (k := k) M₀) ∈ mmRestrictedAmbient K := by
            rw [mmRestrictedAmbient_eq_sup_range]
            exact Submodule.mem_sup_right ⟨M₀, rfl⟩
          have haff := hle hmem
          have hpol0 : polarForm (pullAff_isQuad 0 K.subtype (mmQuad_isQuad (k := k) M₀)) = 0 := by
            ext x y; exact polarVal_zero_of_mem_affine haff x y
          have hrk0 : quadRank (pullAff_isQuad 0 K.subtype (mmQuad_isQuad (k := k) M₀)) = 0 :=
            (altRank_eq_zero_iff _).mpr hpol0
          have hge4 := hrk_ge_4 M₀ hM₀_ne
          omega
        -- Branch on `s`:
        cases s with
        | zero =>
            exact slackClosed_zero_of_not_le_rk2Span le_sup_left (mmRestrictedAmbient_le_quad K) hProper
        | succ s' =>
            refine slackClosed_succ_of_restrict (affineSubspace_le_rk2Span _) hProper
              (rk2Span_isMulClosedIn le_sup_left (mmRestrictedAmbient_le_quad K)) s' ?_
            intro u hu v hv _
            rw [hrk2_eq_aff] at hu hv
            rcases hu with ⟨ℓ, c₀, huEq⟩
            rcases hv with ⟨ℓ₂, c₂, hvEq⟩
            let K' : Submodule (ZMod 2) (MMInput p k q) := (LinearMap.ker ℓ).map K.subtype
            have hK'_le : K' ≤ K := by rintro _ ⟨z, _, rfl⟩; exact z.2
            let ι : ↥K' →ₗ[ZMod 2] ↥K := Submodule.inclusion hK'_le
            have hK'_dim : Module.finrank (ZMod 2) K ≤ Module.finrank (ZMod 2) K' + 1 := by
              have hmap : Module.finrank (ZMod 2) K' = Module.finrank (ZMod 2) (LinearMap.ker ℓ) :=
                finrank_map_eq_of_inj K.subtype K.injective_subtype (LinearMap.ker ℓ)
              have hrk := LinearMap.finrank_range_add_finrank_ker ℓ
              have hrg : Module.finrank (ZMod 2) (LinearMap.range ℓ) ≤ 1 := by
                have := Submodule.finrank_le (LinearMap.range ℓ)
                simpa [Module.finrank_self] using this
              omega
            have hK'_le_E : Module.finrank (ZMod 2) K' ≤ p * k + k * q := by
              rw [← hE_dim]; exact Submodule.finrank_le _
            let t' := (p * k + k * q) - Module.finrank (ZMod 2) K'
            have ht'_le : t' ≤ t + 1 := by omega
            have hSlack' : SlackClosed s' (mmRestrictedAmbient K') :=
              ih_s s' (Nat.lt_succ_self s') (p + q) p q t' rfl K' (by omega) (by omega)
            have hpull_eq : (affineSubspace ↥K') ⊔ (mmRestrictedAmbient K).map (pullAff 0 ι) =
                mmRestrictedAmbient K' := by
              rw [mmRestrictedAmbient_eq_sup_range K, mmRestrictedAmbient_eq_sup_range K']
              apply le_antisymm
              · apply sup_le le_sup_left
                rw [Submodule.map_sup]
                apply sup_le
                · rintro _ ⟨f, hf, rfl⟩; exact Submodule.mem_sup_left (pullAff_mem_affine 0 ι hf)
                · rintro _ ⟨_, ⟨M, rfl⟩, rfl⟩
                  apply Submodule.mem_sup_right
                  exact ⟨M, by funext z; simp [pullAff, ι]⟩
              · apply sup_le le_sup_left
                rintro _ ⟨M, rfl⟩
                apply Submodule.mem_sup_right
                exact ⟨pullAff 0 K.subtype (mmQuad (k := k) M), Submodule.mem_sup_right ⟨M, rfl⟩,
                  by funext z; simp [pullAff, ι]⟩
            refine ⟨↥K', inferInstance, inferInstance, Fintype.ofFinite ↥K', 0, ι, ?_, ?_⟩
            · apply Submodule.mem_sup_left
              refine ⟨c₀ • (ℓ₂.comp ι), c₀ * c₂, fun z => ?_⟩
              have hℓz : ℓ (ι z) = 0 := by
                rcases z.2 with ⟨w, hwKer, hwEq⟩
                have hιw : ι z = w := Subtype.ext hwEq.symm
                rw [hιw]; exact LinearMap.mem_ker.mp hwKer
              simp only [pullAff, LinearMap.coe_mk, AddHom.coe_mk, zero_add, Pi.mul_apply,
                huEq (ι z), hvEq (ι z), hℓz, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
              ring
            · rwa [hpull_eq]

/-- **HEADLINE UNRESTRICTED RECTANGULAR LOWER BOUND (`mc_f2mmRect_ge`):**
For EVERY `p, q ≥ 1`, `k ≥ 2`, and EVERY unrestricted non-bilinear `AND/XOR/1` circuit `C`
computing `F2MM_{p, k, q}` (arbitrary multiplicative depth, arbitrary ANF degree):
**`p * q + (k - 1) * min p q ≤ C.mcSize`**! -/
theorem mc_f2mmRect_ge {p k q : ℕ} (hp : 1 ≤ p) (hk : 2 ≤ k) (hq : 1 ≤ q)
    (C : MCCircuit (p * k + k * q) (p * q)) (hC : C.computes (f2mmRect p k q)) :
    p * q + (k - 1) * min p q ≤ C.mcSize := by
  have hmin : 1 ≤ min p q := le_min hp hq
  let s := (k - 1) * min p q - 1
  have hs : s + 0 + 1 ≤ (k - 1) * min p q := by
    have : 1 ≤ (k - 1) * min p q := Nat.mul_pos (by omega) hmin
    omega
  have htop_dim : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (MMInput p k q)) + 0 =
      p * k + k * q := by
    rw [finrank_top, add_zero, finrank_mmInput]
  have hSlack_top : SlackClosed s (mmRestrictedAmbient (⊤ : Submodule (ZMod 2) (MMInput p k q))) :=
    mm_minRank_compression_slackClosed hk s (p + q) p q 0 rfl ⊤ htop_dim hs
  -- Identify `mmRestrictedAmbient ⊤` with `mmAmbient p k q` via `topEquiv`:
  let _ : Fintype ↥(⊤ : Submodule (ZMod 2) (MMInput p k q)) := Fintype.ofFinite _
  let eTop : (⊤ : Submodule (ZMod 2) (MMInput p k q)) ≃ₗ[ZMod 2] MMInput p k q :=
    Submodule.topEquiv
  have hSlack_mm : SlackClosed s (mmAmbient p k q) := by
    refine slackClosed_of_linearEquiv eTop ?_
    have hmap : (mmAmbient p k q).map (pullAff 0 eTop.toLinearMap) =
        mmRestrictedAmbient (⊤ : Submodule (ZMod 2) (MMInput p k q)) := by
      unfold mmRestrictedAmbient
      have hsub : eTop.toLinearMap = (⊤ : Submodule (ZMod 2) (MMInput p k q)).subtype := rfl
      rw [hsub]
      apply le_antisymm le_sup_right
      apply sup_le _ le_rfl
      rintro f ⟨ℓ, c, hf⟩
      refine ⟨fun x => ℓ ⟨x, trivial⟩ + c,
        Submodule.mem_sup_left ⟨ℓ.comp eTop.symm.toLinearMap, c, fun _ => rfl⟩, ?_⟩
      funext z; simpa [pullAff, eTop] using (hf z).symm
    rwa [hmap]
  have hSlack_amb : SlackClosed s (ambientSubspace (f2mmRect p k q)) := by
    refine slackClosed_of_linearEquiv (mmInputEquiv p k q) ?_
    rwa [ambientSubspace_f2mmRect_map_eq p k q]
  have hr₁ := ambientSubspace_f2mmRect_finrank (p := p) (k := k) (q := q) (by omega)
  have hmc := mc_ge_of_slackClosed hSlack_amb (le_of_eq hr₁) C hC
  have hpos : 1 ≤ (k - 1) * min p q := Nat.mul_pos (by omega) hmin
  omega

/-- **HEADLINE UNRESTRICTED SQUARE LOWER BOUND (`mc_f2mm_ge_two_n2_sub_n`):**
For EVERY `n ≥ 1` and EVERY unrestricted non-bilinear `AND/XOR/1` circuit `C`
computing `n × n` Binary Matrix Multiplication `F2MM_n` (arbitrary depth, arbitrary degree):
**`2 * n ^ 2 - n ≤ C.mcSize`**! -/
theorem mc_f2mm_ge_two_n2_sub_n {n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n * n + n * n) (n * n)) (hC : C.computes (f2mm n)) :
    2 * n ^ 2 - n ≤ C.mcSize := by
  by_cases hn1 : n = 1
  · subst hn1
    have hr₁ := ambientSubspace_f2mmRect_finrank (p := 1) (k := 1) (q := 1) (by omega)
    rcases mcProgram_exists_gateChain C.prog with ⟨W, hChain, hWires⟩
    have hAffW := gateChain_affine_le hChain
    have hAW : ambientSubspace (f2mm 1) ≤ W := by
      apply sup_le hAffW
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      dsimp only
      have hEq : (fun x : Fin (1 * 1 + 1 * 1) → ZMod 2 => boolToZ2 (f2mm 1 (fun i => z2ToBool (x i)) j)) =
          (fun x => boolToZ2 ((C.outputs j).eval (C.prog.evalWires (fun i => z2ToBool (x i))))) := by
        funext x; exact congrArg boolToZ2 (congrFun (hC (fun i => z2ToBool (x i))) j).symm
      rw [hEq]
      exact mcAffine_eval_mem hAffW C.prog.evalWires hWires (C.outputs j)
    have hdimW := gateChain_finrank_le hChain
    have hle := Submodule.finrank_mono hAW
    change Module.finrank (ZMod 2) (ambientSubspace (f2mmRect 1 1 1)) ≤ Module.finrank (ZMod 2) W at hle
    omega
  · have hn2 : 2 ≤ n := by omega
    have h := mc_f2mmRect_ge (p := n) (k := n) (q := n) hn hn2 hn C hC
    rw [min_self] at h
    have heq : n * n + (n - 1) * n = 2 * n ^ 2 - n := by
      have h1 : (n - 1) * n + n = n * n := by
        calc (n - 1) * n + n = ((n - 1) + 1) * n := by ring
          _ = n * n := by rw [Nat.sub_add_cancel hn]
      have h2 : n ^ 2 = n * n := sq n
      omega
    omega

/-- Concrete unrestricted small-`n` milestones directly from `mc_f2mm_ge_two_n2_sub_n`:
`MC(F2MM_2) ≥ 6`, `MC(F2MM_3) ≥ 15`, `MC(F2MM_4) ≥ 28`! -/
theorem mc_f2mm2_ge_6 (C : MCCircuit (2 * 2 + 2 * 2) (2 * 2)) (hC : C.computes (f2mm 2)) :
    6 ≤ C.mcSize := by
  have := mc_f2mm_ge_two_n2_sub_n (n := 2) (by omega) C hC; omega

theorem mc_f2mm3_ge_15 (C : MCCircuit (3 * 3 + 3 * 3) (3 * 3)) (hC : C.computes (f2mm 3)) :
    15 ≤ C.mcSize := by
  have := mc_f2mm_ge_two_n2_sub_n (n := 3) (by omega) C hC; omega

theorem mc_f2mm4_ge_28 (C : MCCircuit (4 * 4 + 4 * 4) (4 * 4)) (hC : C.computes (f2mm 4)) :
    28 ≤ C.mcSize := by
  have := mc_f2mm_ge_two_n2_sub_n (n := 4) (by omega) C hC; omega

/-- **Track 1A Baseline (`mc_f2mm_ge_n2_add_n_sub_1`):**
Baseline `n² + n - 1` (`n ≥ 3`), deduced here directly by weakening `mc_f2mm_ge_two_n2_sub_n`. -/
theorem mc_f2mm_ge_n2_add_n_sub_1 {n : ℕ} (hn : 3 ≤ n)
    (C : MCCircuit (n * n + n * n) (n * n)) (hC : C.computes (f2mm n)) :
    n ^ 2 + n - 1 ≤ C.mcSize := by
  have h := mc_f2mm_ge_two_n2_sub_n (by omega) C hC
  have h1 : n ^ 2 + 2 * n ≤ 2 * n ^ 2 + 1 := by nlinarith
  have h2 : n ≤ 2 * n ^ 2 := by nlinarith
  omega

/-! ## Section 3: Track 2 — Matrix-Rank Spectrum, Plotkin `2 n² - O(n √log n)`, Direct Average-Weight `2 n² - (7/4) n`, Strassen `MC(F2MM_2) ≤ 7`, & Exact `MC_{deg ≤ 2}(F2MM_2) = 7` -/

/-! ### 3.1 Exact Binary Matrix-Rank Counting & `4 * |GL_n(𝔽₂)| ≥ 2^{n²}` -/

/-- Elementary pure-integer product lower bound:
`(2^r + 2) * 2^(r * (r - 1) / 2) ≤ 4 * ∏_{j=0}^{r-1} (2^{j+1} - 1)` for all `r ≥ 1`. -/
lemma four_mul_prod_pow_two_sub_one_ge (r : ℕ) (hr : 1 ≤ r) :
    (2 ^ r + 2) * 2 ^ (r * (r - 1) / 2) ≤ 4 * ∏ j ∈ Finset.range r, (2 ^ (j + 1) - 1) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      rw [Finset.prod_range_succ]
      have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
        have h1 : (k + 1) * k = k * (k - 1) + 2 * k := by
          cases k with
          | zero => omega
          | succ m => simp only [Nat.add_sub_cancel]; ring
        rw [h1, Nat.add_mul_div_left _ _ (by omega)]
      have h2k : 2 ^ (k + 1) ≤ 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
      have hstep : (2 ^ (k + 1) + 2) * 2 ^ k ≤ (2 ^ (k + 1) - 1) * (2 ^ k + 2) := by
        have hpos : 2 ≤ 2 ^ k := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
        have hmul : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
        rw [hmul]
        zify [show 1 ≤ 2 * 2 ^ k by omega]
        nlinarith
      calc (2 ^ (k + 1) + 2) * 2 ^ ((k + 1) * ((k + 1) - 1) / 2)
          = (2 ^ (k + 1) + 2) * 2 ^ (k * (k - 1) / 2 + k) := by rw [Nat.add_sub_cancel, htri]
        _ = ((2 ^ (k + 1) + 2) * 2 ^ k) * 2 ^ (k * (k - 1) / 2) := by rw [pow_add]; ring
        _ ≤ ((2 ^ (k + 1) - 1) * (2 ^ k + 2)) * 2 ^ (k * (k - 1) / 2) :=
            Nat.mul_le_mul_right _ hstep
        _ = (2 ^ (k + 1) - 1) * ((2 ^ k + 2) * 2 ^ (k * (k - 1) / 2)) := by ring
        _ ≤ (2 ^ (k + 1) - 1) * (4 * ∏ j ∈ Finset.range k, (2 ^ (j + 1) - 1)) :=
            Nat.mul_le_mul_left _ ih
        _ = 4 * ((∏ j ∈ Finset.range k, (2 ^ (j + 1) - 1)) * (2 ^ (k + 1) - 1)) := by ring

lemma four_mul_prod_pow_two_sub_pow_ge (r : ℕ) :
    2 ^ (r * r) ≤ 4 * ∏ i ∈ Finset.range r, (2 ^ r - 2 ^ i) := by
  by_cases hr0 : r = 0
  · subst hr0; norm_num
  have hr : 1 ≤ r := by omega
  -- Factor `2^i` out of each term `(2^r - 2^i) = 2^i * (2^(r - i) - 1)`:
  have hfac : ∏ i ∈ Finset.range r, (2 ^ r - 2 ^ i) =
      (∏ i ∈ Finset.range r, 2 ^ i) * ∏ j ∈ Finset.range r, (2 ^ (j + 1) - 1) := by
    have h1 : ∏ i ∈ Finset.range r, (2 ^ r - 2 ^ i) =
        ∏ i ∈ Finset.range r, (2 ^ i * (2 ^ (r - i) - 1)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hir : i < r := Finset.mem_range.mp hi
      rw [Nat.mul_sub_left_distrib, ← pow_add, Nat.add_sub_cancel' (le_of_lt hir), mul_one]
    rw [h1, Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_bij (fun i hi => r - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_range] at hi₁ hi₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      refine ⟨r - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi; rw [Finset.mem_range] at hi; congr 2; omega
  have hsum_pow : ∏ i ∈ Finset.range r, 2 ^ i = 2 ^ (r * (r - 1) / 2) := by
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_range_id r
  have hge := four_mul_prod_pow_two_sub_one_ge r hr
  have hexp : r * (r - 1) / 2 + (r * (r - 1) / 2 + r) = r * r := by
    have heven : 2 ∣ r * (r - 1) := by
      cases r with
      | zero => simp
      | succ m =>
          rw [Nat.add_sub_cancel, mul_comm]
          exact Nat.even_mul_succ_self m |>.two_dvd
    rcases heven with ⟨t, ht⟩
    have hdiv : r * (r - 1) / 2 = t := by omega
    rw [hdiv]
    have hmul : r * (r - 1) + r = r * r := by
      cases r with
      | zero => simp
      | succ m => rw [Nat.add_sub_cancel]; ring
    omega
  rw [hfac, hsum_pow]
  calc 2 ^ (r * r)
      = 2 ^ (r * (r - 1) / 2) * (2 ^ r * 2 ^ (r * (r - 1) / 2)) := by
          rw [← pow_add, ← pow_add, add_comm r]; rw [hexp]
    _ ≤ 2 ^ (r * (r - 1) / 2) * ((2 ^ r + 2) * 2 ^ (r * (r - 1) / 2)) := by
          gcongr; omega
    _ ≤ 2 ^ (r * (r - 1) / 2) * (4 * ∏ j ∈ Finset.range r, (2 ^ (j + 1) - 1)) :=
          Nat.mul_le_mul_left _ hge
    _ = 4 * (2 ^ (r * (r - 1) / 2) * ∏ j ∈ Finset.range r, (2 ^ (j + 1) - 1)) := by ring

/-- Canonical `Fintype` instance on linear maps `(Fin r → ZMod 2) →ₗ (Fin n → ZMod 2)` via `Matrix.toLin'`. -/
@[instance_reducible]
noncomputable def fintypeLinFin (r n : ℕ) :
    Fintype ((Fin r → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) :=
  Fintype.ofEquiv (Matrix (Fin n) (Fin r) (ZMod 2))
    (Matrix.toLin' (R := ZMod 2) (m := Fin n) (n := Fin r)).toEquiv

/-- Exact count of injective linear maps `(Fin r → 𝔽₂) →ₗ (Fin n → 𝔽₂)`:
`∏_{i=0}^{r-1} (2^n - 2^i)`. -/
lemma card_inj_lin_fin (r n : ℕ) :
    open Classical in
    let _ : Fintype ((Fin r → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) :=
      fintypeLinFin r n
    (Finset.univ.filter fun f : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
      Function.Injective f).card = ∏ i ∈ Finset.range r, (2 ^ n - 2 ^ i) := by
  classical
  induction r with
  | zero =>
      dsimp only
      simp only [Finset.range_zero, Finset.prod_empty]
      let _ : Fintype ((Fin 0 → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) := fintypeLinFin 0 n
      have huniv : (Finset.univ.filter fun f : (Fin 0 → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
          Function.Injective f) = {0} := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; apply LinearMap.ext; intro x
          have hx : x = 0 := funext fun i => i.elim0
          rw [hx, map_zero, LinearMap.zero_apply]
        · rintro rfl; intro x y _; exact funext fun i => i.elim0
      rw [huniv, Finset.card_singleton]
  | succ k ih =>
      dsimp only at ih ⊢
      let _ : Fintype ((Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) := fintypeLinFin k n
      let _ : Fintype ((Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) := fintypeLinFin (k + 1) n
      rw [Finset.prod_range_succ, ← ih]
      -- Restrict `f : Fin (k+1) →ₗ Fin n` to `res f : Fin k →ₗ Fin n` via `Fin.snoc · 0`:
      let emb : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (k + 1) → ZMod 2) :=
        { toFun := fun v => Fin.snoc v 0
          map_add' := fun u v => by
            ext i; refine Fin.lastCases ?_ ?_ i <;> simp
          map_smul' := fun c v => by
            ext i; refine Fin.lastCases ?_ ?_ i <;> simp }
      let res : ((Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) →
          ((Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) :=
        fun f => f.comp emb
      let Sk := Finset.univ.filter fun f : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
        Function.Injective f
      let Sk1 := Finset.univ.filter fun f : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) =>
        Function.Injective f
      have hmaps : ∀ f ∈ Sk1, res f ∈ Sk := by
        intro f hf
        have hfinj : Function.Injective f := (Finset.mem_filter.mp hf).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro u v huv
        have heq := hfinj huv
        ext i
        have := congrFun heq i.castSucc
        simpa [emb] using this
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hfib : ∀ f₀ ∈ Sk, (Sk1.filter fun f => res f = f₀).card = 2 ^ n - 2 ^ k := by
        intro f₀ hf₀
        have hf₀_inj : Function.Injective f₀ := (Finset.mem_filter.mp hf₀).2
        -- Bijection with `{ w : Fin n → ZMod 2 | w ∉ LinearMap.range f₀ }`:
        let T := Finset.univ.filter fun w : Fin n → ZMod 2 => w ∉ LinearMap.range f₀
        have hT_card : T.card = 2 ^ n - 2 ^ k := by
          have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → ZMod 2)))
            (p := fun w => w ∈ LinearMap.range f₀)
          have hrg_card : (Finset.univ.filter fun w : Fin n → ZMod 2 => w ∈ LinearMap.range f₀).card = 2 ^ k := by
            have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥(LinearMap.range f₀))
            rw [ZMod.card 2, (LinearEquiv.ofInjective f₀ hf₀_inj).symm.finrank_eq, Module.finrank_fin_fun] at h1
            rw [← h1, ← Finset.card_univ]
            refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun w _ => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, rfl⟩)
          have huniv_card : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
            simp [Fintype.card_pi, ZMod.card]
          dsimp only [T]
          omega
        rw [← hT_card]
        refine Finset.card_bij (fun f _ => f (Pi.single (Fin.last k) 1)) ?_ ?_ ?_
        · intro f hf
          have hf1 := (Finset.mem_filter.mp hf).1
          have hres : res f = f₀ := (Finset.mem_filter.mp hf).2
          have hfinj : Function.Injective f := (Finset.mem_filter.mp hf1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rintro ⟨u, hu⟩
          have hfu : f (emb u) = f (Pi.single (Fin.last k) 1) := by
            calc f (emb u) = res f u := rfl
              _ = f₀ u := by rw [hres]
              _ = f (Pi.single (Fin.last k) 1) := hu
          have heq := hfinj hfu
          have hlast := congrFun heq (Fin.last k)
          simp [emb] at hlast
        · intro f₁ hf₁ f₂ hf₂ hlast
          have hres1 : res f₁ = f₀ := (Finset.mem_filter.mp hf₁).2
          have hres2 : res f₂ = f₀ := (Finset.mem_filter.mp hf₂).2
          apply LinearMap.ext; intro x
          have hx_decomp : x = emb (Fin.init x) + x (Fin.last k) • Pi.single (Fin.last k) (1 : ZMod 2) := by
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp [emb]
            · intro j; simp [emb, Fin.init, Fin.castSucc_ne_last j]
          rw [hx_decomp, map_add, map_add, map_smul, map_smul, hlast]
          have h1 : f₁ (emb (Fin.init x)) = f₀ (Fin.init x) := LinearMap.congr_fun hres1 _
          have h2 : f₂ (emb (Fin.init x)) = f₀ (Fin.init x) := LinearMap.congr_fun hres2 _
          rw [h1, h2]
        · intro w hw
          have hw_not : w ∉ LinearMap.range f₀ := (Finset.mem_filter.mp hw).2
          let f : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
            { toFun := fun x => f₀ (Fin.init x) + x (Fin.last k) • w
              map_add' := fun x y => by
                have hinit : Fin.init (x + y) = Fin.init x + Fin.init y := by ext i; rfl
                rw [hinit, map_add, Pi.add_apply, add_smul]; abel
              map_smul' := fun c x => by
                have hinit : Fin.init (c • x) = c • Fin.init x := by ext i; rfl
                simp only [hinit, map_smul, Pi.smul_apply, smul_add, smul_smul, smul_eq_mul, RingHom.id_apply] }
          have hres_f : res f = f₀ := by
            apply LinearMap.ext; intro u
            change f₀ (Fin.init (Fin.snoc (α := fun _ => ZMod 2) u 0)) +
              (Fin.snoc (α := fun _ => ZMod 2) u 0) (Fin.last k) • w = f₀ u
            simp
          have hf_inj : Function.Injective f := by
            rw [injective_iff_map_eq_zero]
            intro x hx
            change f₀ (Fin.init x) + x (Fin.last k) • w = 0 at hx
            rcases z2_eq_zero_or_one (x (Fin.last k)) with h0 | h1
            · rw [h0, zero_smul, add_zero] at hx
              have hi0 : Fin.init x = 0 := hf₀_inj (by rw [hx, map_zero])
              ext i
              refine Fin.lastCases ?_ ?_ i
              · exact h0
              · intro j; exact congrFun hi0 j
            · rw [h1, one_smul] at hx
              exfalso; apply hw_not
              refine ⟨Fin.init x, ?_⟩
              have := eq_neg_of_add_eq_zero_left hx
              have hneg : -w = w := by ext j; exact z2_neg_eq (w j)
              rwa [hneg] at this
          refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_inj⟩, hres_f⟩, ?_⟩
          change f₀ (Fin.init (Pi.single (M := fun _ => ZMod 2) (Fin.last k) 1)) +
            (Pi.single (M := fun _ => ZMod 2) (Fin.last k) (1 : ZMod 2) (Fin.last k)) • w = w
          have hinit0 : Fin.init (Pi.single (M := fun _ => ZMod 2) (Fin.last k) (1 : ZMod 2)) = 0 := by
            ext j; simp [Fin.init, Fin.castSucc_ne_last j]
          rw [hinit0, map_zero, zero_add, Pi.single_eq_same, one_smul]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

/-- Exact `GL_n(𝔽₂)` lower bound: `2^(n * n) ≤ 4 * |{M ∈ 𝔽₂^{n × n} | M.rank = n}|`. -/
lemma four_mul_card_gl_ge (n : ℕ) :
    open Classical in
    2 ^ (n * n) ≤
      4 * (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) (ZMod 2) => M.rank = n).card := by
  classical
  let _ : Fintype ((Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) := fintypeLinFin n n
  have hbij : (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) (ZMod 2) => M.rank = n).card =
      (Finset.univ.filter fun f : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) => Function.Injective f).card := by
    let e := Matrix.toLin' (R := ZMod 2) (n := Fin n) (m := Fin n)
    refine Finset.card_bij (fun M _ => e M) ?_ ?_ ?_
    · intro M hM
      have hrk : M.rank = n := (Finset.mem_filter.mp hM).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      rw [Module.finrank_fin_fun] at hrn
      have hker0 : Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = 0 := by
        change Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) = n at hrk
        omega
      rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot] at hker0
      exact hker0
    · intro M₁ _ M₂ _ h; exact e.injective h
    · intro f hf
      have hfinj : Function.Injective f := (Finset.mem_filter.mp hf).2
      refine ⟨e.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply f⟩
      change Module.finrank (ZMod 2) (LinearMap.range (e (e.symm f))) = n
      rw [e.apply_symm_apply]
      rw [(LinearEquiv.ofInjective f hfinj).symm.finrank_eq, Module.finrank_fin_fun]
  rw [hbij, card_inj_lin_fin n n]
  exact four_mul_prod_pow_two_sub_pow_ge n

/-- **Binary Matrix Rank Spectrum Upper Bound (`card_matrix_rank_le`):**
For EVERY `n : ℕ` and EVERY `r ≤ n`:
**`|{M ∈ 𝔽₂^{n × n} | M.rank ≤ r}| ≤ 4 * 2 ^ (2 * n * r - r * r)`**! -/
theorem card_matrix_rank_le (n r : ℕ) (hr : r ≤ n) :
    open Classical in
    (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) (ZMod 2) => M.rank ≤ r).card ≤
      4 * 2 ^ (2 * n * r - r * r) := by
  classical
  let HomRN := (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)
  let _ : Fintype HomRN := fintypeLinFin r n
  let InjRN : Finset HomRN := Finset.univ.filter fun f => Function.Injective f
  let Pairs := InjRN ×ˢ (Finset.univ : Finset (Matrix (Fin r) (Fin n) (ZMod 2)))
  let prodMat : HomRN × Matrix (Fin r) (Fin n) (ZMod 2) → Matrix (Fin n) (Fin n) (ZMod 2) :=
    fun p i j => p.1 (fun a => p.2 a j) i
  let Mle : Finset (Matrix (Fin n) (Fin n) (ZMod 2)) :=
    Finset.univ.filter fun M => M.rank ≤ r
  -- Every `p ∈ Pairs` produces a matrix of rank `≤ r`:
  have hmaps : ∀ p ∈ Pairs, prodMat p ∈ Mle := by
    intro p _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hle : LinearMap.range (prodMat p).mulVecLin ≤ LinearMap.range p.1 := by
      rintro _ ⟨v, rfl⟩
      refine ⟨fun a => ∑ j : Fin n, p.2 a j * v j, ?_⟩
      ext i
      have hvec : (fun a => ∑ j : Fin n, p.2 a j * v j) = ∑ j : Fin n, v j • (fun a => p.2 a j) := by
        ext a; simp [Finset.sum_apply, mul_comm]
      rw [hvec, map_sum, Finset.sum_apply]
      change ∑ j : Fin n, p.1 (v j • fun a => p.2 a j) i = ∑ j : Fin n, p.1 (fun a => p.2 a j) i * v j
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    calc (prodMat p).rank
        ≤ Module.finrank (ZMod 2) (LinearMap.range p.1) := Submodule.finrank_mono hle
      _ ≤ Module.finrank (ZMod 2) (Fin r → ZMod 2) := LinearMap.finrank_range_le p.1
      _ = r := Module.finrank_fin_fun (ZMod 2)
  -- For every `M ∈ Mle`, its fiber in `Pairs` has size `≥ ∏_{i < r} (2^r - 2^i)`:
  have hfib_ge : ∀ M ∈ Mle,
      ∏ i ∈ Finset.range r, (2 ^ r - 2 ^ i) ≤ (Pairs.filter fun p => prodMat p = M).card := by
    intro M hM
    have hMrk : M.rank ≤ r := (Finset.mem_filter.mp hM).2
    -- Extend `range M.mulVecLin` to an `r`-dimensional subspace `W ≤ (Fin n → ZMod 2)`:
    rcases Submodule.exists_isCompl (LinearMap.range M.mulVecLin) with ⟨U, hU⟩
    have hU_dim : Module.finrank (ZMod 2) U = n - M.rank := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range M.mulVecLin) U
      rw [hU.sup_eq_top, hU.inf_eq_bot, finrank_top, finrank_bot, add_zero, Module.finrank_fin_fun] at hsup
      change n = M.rank + Module.finrank (ZMod 2) U at hsup
      omega
    rcases exists_subcode_of_finrank_eq U (by omega : r - M.rank ≤ Module.finrank (ZMod 2) U) with
      ⟨U₀, hU₀_le, hU₀_dim⟩
    let W : Submodule (ZMod 2) (Fin n → ZMod 2) := LinearMap.range M.mulVecLin ⊔ U₀
    have hW_dim : Module.finrank (ZMod 2) W = r := by
      have hinf : LinearMap.range M.mulVecLin ⊓ U₀ = ⊥ := by
        rw [eq_bot_iff]
        intro x ⟨hx1, hx2⟩
        have : x ∈ LinearMap.range M.mulVecLin ⊓ U := ⟨hx1, hU₀_le hx2⟩
        rwa [hU.inf_eq_bot] at this
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range M.mulVecLin) U₀
      rw [hinf, finrank_bot, add_zero, hU₀_dim] at hsup
      change Module.finrank (ZMod 2) W = M.rank + (r - M.rank) at hsup
      omega
    let eW : (Fin r → ZMod 2) ≃ₗ[ZMod 2] ↥W :=
      (Module.finBasisOfFinrankEq (ZMod 2) ↥W hW_dim).equivFun.symm
    let _ : Fintype ((Fin r → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) := fintypeLinFin r r
    let InjRR := Finset.univ.filter fun g : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) =>
      Function.Injective g
    rw [← card_inj_lin_fin r r]
    have hcolW : ∀ j : Fin n, (fun i' => M i' j) ∈ W := fun j =>
      Submodule.mem_sup_left ⟨Pi.single j 1, by ext i; simp [Matrix.mulVec_single]⟩
    -- Each injective `g : Fin r →ₗ Fin r` yields a distinct pair `(f_g, C_g)` in the fiber of `M`!
    let mkPair : ((Fin r → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) →
        HomRN × Matrix (Fin r) (Fin n) (ZMod 2) := fun g =>
      if hg : Function.Injective g then
        let gEq : (Fin r → ZMod 2) ≃ₗ[ZMod 2] (Fin r → ZMod 2) :=
          LinearEquiv.ofBijective g ⟨hg,
            (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hg⟩
        let f : HomRN := (W.subtype.comp eW.toLinearMap).comp g
        let C : Matrix (Fin r) (Fin n) (ZMod 2) := fun a j =>
          gEq.symm (eW.symm ⟨fun i => M i j, hcolW j⟩) a
        (f, C)
      else (0, 0)
    refine Finset.card_le_card_of_injOn mkPair ?_ ?_
    · intro g hg
      have hginj : Function.Injective g := (Finset.mem_filter.mp hg).2
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, mkPair, hginj, ↓reduceDIte, InjRN, Pairs]
      refine ⟨⟨(W.injective_subtype.comp eW.injective).comp hginj, Finset.mem_univ _⟩, ?_⟩
      ext i j
      let gEq : (Fin r → ZMod 2) ≃ₗ[ZMod 2] (Fin r → ZMod 2) :=
        LinearEquiv.ofBijective g ⟨hginj,
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hginj⟩
      change (eW (g (gEq.symm (eW.symm ⟨fun i' => M i' j, hcolW j⟩)))).1 i = M i j
      have hgg : g (gEq.symm (eW.symm ⟨fun i' => M i' j, hcolW j⟩)) = eW.symm ⟨fun i' => M i' j, hcolW j⟩ :=
        gEq.apply_symm_apply _
      rw [hgg, eW.apply_symm_apply]
    · intro g₁ hg₁ g₂ hg₂ hEq
      have h1 : Function.Injective g₁ := (Finset.mem_filter.mp hg₁).2
      have h2 : Function.Injective g₂ := (Finset.mem_filter.mp hg₂).2
      simp only [mkPair, h1, h2, ↓reduceDIte] at hEq
      apply LinearMap.ext; intro x
      have hf := LinearMap.congr_fun (congrArg Prod.fst hEq) x
      exact (W.injective_subtype.comp eW.injective) hf
  -- Fiber counting: `Mle.card * ∏_{i < r} (2^r - 2^i) ≤ Pairs.card ≤ 2^(2*n*r)`:
  have hcount : Mle.card * (∏ i ∈ Finset.range r, (2 ^ r - 2 ^ i)) ≤ Pairs.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc Mle.card * (∏ i ∈ Finset.range r, (2 ^ r - 2 ^ i))
        = ∑ _M ∈ Mle, (∏ i ∈ Finset.range r, (2 ^ r - 2 ^ i)) := by simp
      _ ≤ ∑ M ∈ Mle, (Pairs.filter fun p => prodMat p = M).card :=
          Finset.sum_le_sum fun M hM => hfib_ge M hM
  have hPairs_le : Pairs.card ≤ 2 ^ (2 * n * r) := by
    have hInj : InjRN.card = ∏ i ∈ Finset.range r, (2 ^ n - 2 ^ i) := card_inj_lin_fin r n
    have hprod_le : ∏ i ∈ Finset.range r, (2 ^ n - 2 ^ i) ≤ 2 ^ (n * r) := by
      calc ∏ i ∈ Finset.range r, (2 ^ n - 2 ^ i)
          ≤ ∏ _i ∈ Finset.range r, (2 ^ n) :=
            Finset.prod_le_prod fun _ _ => Nat.sub_le _ _
        _ = (2 ^ n) ^ r := by simp
        _ = 2 ^ (n * r) := by rw [← pow_mul]
    have hMat : (Finset.univ : Finset (Matrix (Fin r) (Fin n) (ZMod 2))).card = 2 ^ (r * n) := by
      rw [Finset.card_univ]
      have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := Matrix (Fin r) (Fin n) (ZMod 2))
      simp only [ZMod.card, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at h1
      exact h1
    rw [Finset.card_product, hInj, hMat]
    calc (∏ i ∈ Finset.range r, (2 ^ n - 2 ^ i)) * 2 ^ (r * n)
        ≤ 2 ^ (n * r) * 2 ^ (r * n) := Nat.mul_le_mul_right _ hprod_le
      _ = 2 ^ (2 * n * r) := by rw [← pow_add]; congr 1; ring
  have hmul : Mle.card * 2 ^ (r * r) ≤ (4 * 2 ^ (2 * n * r - r * r)) * 2 ^ (r * r) := by
    have hrr : r * r ≤ 2 * n * r := by nlinarith
    calc Mle.card * 2 ^ (r * r)
        ≤ Mle.card * (4 * ∏ i ∈ Finset.range r, (2 ^ r - 2 ^ i)) :=
            Nat.mul_le_mul_left _ (four_mul_prod_pow_two_sub_pow_ge r)
      _ = 4 * (Mle.card * ∏ i ∈ Finset.range r, (2 ^ r - 2 ^ i)) := by ring
      _ ≤ 4 * Pairs.card := Nat.mul_le_mul_left _ hcount
      _ ≤ 4 * 2 ^ (2 * n * r) := Nat.mul_le_mul_left _ hPairs_le
      _ = (4 * 2 ^ (2 * n * r - r * r)) * 2 ^ (r * r) := by
            rw [mul_assoc 4, ← pow_add, Nat.sub_add_cancel hrr]
  exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))

/-! ### 3.2 Linear-Code Average Weight & Plotkin Bound -/

/-- **Linear-Code Average Weight Inequality (`linear_map_sum_hammingWeight_le`):**
For ANY `𝔽₂`-subspace `S ≤ V` and ANY linear map `φ : V →ₗ (Fin m → 𝔽₂)`:
`2 * ∑_{x ∈ S} wt(φ x) ≤ m * |S|`. -/
lemma linear_map_sum_hammingWeight_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {m : ℕ} (S : Submodule (ZMod 2) V) (φ : V →ₗ[ZMod 2] (Fin m → ZMod 2)) :
    open Classical in
    let Sset := Finset.univ.filter fun x : V => x ∈ S
    2 * ∑ x ∈ Sset, hammingWeight (φ x) ≤ m * Sset.card := by
  classical
  intro Sset
  have hswap : ∑ x ∈ Sset, hammingWeight (φ x) =
      ∑ i : Fin m, (Sset.filter fun x => φ x i ≠ 0).card := by
    simp_rw [hammingWeight, Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  have hcoord : ∀ i : Fin m, 2 * (Sset.filter fun x => φ x i ≠ 0).card ≤ Sset.card := by
    intro i
    by_cases hex : ∃ x₀ ∈ S, φ x₀ i ≠ 0
    · rcases hex with ⟨x₀, hx₀S, hx₀1⟩
      have hx₀_eq1 : φ x₀ i = 1 := by
        rcases z2_eq_zero_or_one (φ x₀ i) with h0 | h1
        · exact absurd h0 hx₀1
        · exact h1
      -- Translation `x ↦ x + x₀` bijects `{x ∈ S | φ x i ≠ 0}` onto `{x ∈ S | φ x i = 0}`!
      have hbij : (Sset.filter fun x => φ x i ≠ 0).card =
          (Sset.filter fun x => ¬ φ x i ≠ 0).card := by
        refine Finset.card_bij (fun x _ => x + x₀) ?_ ?_ ?_
        · intro x hx
          have hxS : x ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
          have hxi : φ x i ≠ 0 := (Finset.mem_filter.mp hx).2
          have hxi1 : φ x i = 1 := by
            rcases z2_eq_zero_or_one (φ x i) with h0 | h1
            · exact absurd h0 hxi
            · exact h1
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.add_mem S hxS hx₀S⟩, ?_⟩
          simp [map_add, hxi1, hx₀_eq1]
        · intro x₁ _ x₂ _ hEq
          calc x₁ = (x₁ + x₀) + x₀ := by rw [add_assoc, mod_z2_add_self, add_zero]
            _ = (x₂ + x₀) + x₀ := by rw [hEq]
            _ = x₂ := by rw [add_assoc, mod_z2_add_self, add_zero]
        · intro y hy
          have hyS : y ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
          have hyi : φ y i = 0 := not_not.mp (Finset.mem_filter.mp hy).2
          refine ⟨y + x₀, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.add_mem S hyS hx₀S⟩, ?_⟩, ?_⟩
          · simp [map_add, hyi, hx₀_eq1]
          · rw [add_assoc, mod_z2_add_self, add_zero]
      have htot := Finset.card_filter_add_card_filter_not (s := Sset) (p := fun x => φ x i ≠ 0)
      omega
    · push Not at hex
      have h0 : (Sset.filter fun x => φ x i ≠ 0).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx; exact not_not.mpr (hex x (Finset.mem_filter.mp hx).2)
      omega
  calc ∑ i : Fin m, 2 * (Sset.filter fun x => φ x i ≠ 0).card
      ≤ ∑ _i : Fin m, Sset.card := Finset.sum_le_sum fun i _ => hcoord i
    _ = m * Sset.card := by simp

/-- **Pure-Integer Linear-Code Plotkin Bound (`linear_code_plotkin_bound`):**
For any binary linear code `C' ≤ (Fin m → 𝔽₂)` of minimum distance `≥ d`:
`2 * (2 ^ finrank C' - 1) * d ≤ m * 2 ^ finrank C'`. -/
theorem linear_code_plotkin_bound {m d : ℕ}
    (C' : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hd : ∀ v ∈ C', v ≠ 0 → d ≤ hammingWeight v) :
    2 * (2 ^ Module.finrank (ZMod 2) C' - 1) * d ≤ m * 2 ^ Module.finrank (ZMod 2) C' := by
  classical
  let Cset := Finset.univ.filter fun v : Fin m → ZMod 2 => v ∈ C'
  have hCcard : Cset.card = 2 ^ Module.finrank (ZMod 2) C' := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥C')
    rw [ZMod.card 2] at h1
    rw [← h1, ← Finset.card_univ]
    refine Finset.card_bij (fun c hc => ⟨c, (Finset.mem_filter.mp hc).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun c _ => ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩)
  have havg := linear_map_sum_hammingWeight_le C' LinearMap.id
  dsimp only at havg
  have h0_mem : (0 : Fin m → ZMod 2) ∈ Cset :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.zero_mem C'⟩
  have hsum_ge : (Cset.card - 1) * d ≤ ∑ v ∈ Cset, hammingWeight v := by
    have hsplit : ∑ v ∈ Cset, hammingWeight v =
        hammingWeight (0 : Fin m → ZMod 2) + ∑ v ∈ Cset.erase 0, hammingWeight v :=
      (Finset.add_sum_erase Cset _ h0_mem).symm
    rw [hsplit]
    have hge : (Cset.erase 0).card * d ≤ ∑ v ∈ Cset.erase 0, hammingWeight v := by
      calc (Cset.erase 0).card * d
          = ∑ _v ∈ Cset.erase 0, d := by simp
        _ ≤ ∑ v ∈ Cset.erase 0, hammingWeight v := by
            refine Finset.sum_le_sum fun v hv => ?_
            exact hd v (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2 (Finset.ne_of_mem_erase hv)
    have herase : (Cset.erase 0).card = Cset.card - 1 := Finset.card_erase_of_mem h0_mem
    rw [herase] at hge
    omega
  rw [← hCcard]
  have h2 : 2 * ((Cset.card - 1) * d) ≤ 2 * ∑ v ∈ Cset, hammingWeight v :=
    Nat.mul_le_mul_left 2 hsum_ge
  have hlin : 2 * (Cset.card - 1) * d = 2 * ((Cset.card - 1) * d) := by ring
  rw [hlin]
  exact le_trans h2 havg

/-! ### 3.3 `deg ≤ 2` Matrix-Rank Code Extraction, Direct Average-Weight Floor (`2 n² - (7/4) n`), & Subcode Plotkin (`2 n² - O(n √log n)`) -/

/-- Extract a linear map `φ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ (Fin C.mcSize → ZMod 2)` from ANY
arbitrary-depth non-bilinear `IsDeg2Program` circuit `C` computing `f2mm n` (`1 ≤ n`), together with
`m := C.mcSize` rank-`≤ 2` quadratic generators `q : Fin m → F2Fun (MMInput n n n)` such that
`mmQuad M + ∑ t, φ M t • q t ∈ Aff` and `n * M.rank ≤ hammingWeight (φ M)`! -/
theorem circuit_deg2_to_f2mm_linMap {n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n * n + n * n) (n * n)) (hC : C.computes (f2mm n))
    (hdeg2 : IsDeg2Program C.prog) :
    ∃ (φ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] (Fin C.mcSize → ZMod 2))
      (q : Fin C.mcSize → F2Fun (MMInput n n n))
      (hq : ∀ t, IsQuad (q t)),
      (∀ t, quadRank (hq t) ≤ 2) ∧
      Function.Injective φ ∧
      (∀ M, mmQuad (k := n) M + ∑ t : Fin C.mcSize, φ M t • q t ∈ affineSubspace (MMInput n n n)) ∧
      (∀ M, n * M.rank ≤ hammingWeight (φ M)) := by
  classical
  have hhi0 : C.prog.deg3GateCount = 0 := MCProgram.deg3GateCount_eq_zero_of_isDeg2 hdeg2
  rcases mcProgram_rk2_deg3_decomposition C.prog with ⟨q0, hq0, hrk0, h0, hwires⟩
  have hm_eq : C.mcSize - C.prog.deg3GateCount = C.mcSize := by omega
  let e := mmInputEquiv n n n
  let q : Fin C.mcSize → F2Fun (MMInput n n n) :=
    fun t => pullAff 0 e.toLinearMap (q0 (finCongr hm_eq.symm t))
  have hq : ∀ t, IsQuad (q t) := fun t => pullAff_isQuad 0 e.toLinearMap (hq0 _)
  have hrk : ∀ t, quadRank (hq t) ≤ 2 := fun t => by
    have hpol : polarForm (hq t) = pullBilin e.toLinearMap (polarForm (hq0 (finCongr hm_eq.symm t))) := by
      apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
      exact pullAff_polarVal 0 e.toLinearMap (hq0 _) a b
    unfold quadRank
    rw [hpol]
    exact le_trans (altRank_pullBilin_le _ _) (hrk0 _)
  -- Since `deg3GateCount = 0`, `span (Set.range h0) = ⊥`:
  have hH_bot : Submodule.span (ZMod 2) (Set.range h0) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨t, rfl⟩
    exact absurd t.isLt (by omega)
  let Aff := affineSubspace (MMInput n n n)
  let Qspan := Submodule.span (ZMod 2) (Set.range q)
  -- Every `mmQuad M` lies in `Aff ⊔ Qspan`:
  have hmem_AQ : ∀ M : Matrix (Fin n) (Fin n) (ZMod 2), mmQuad (k := n) M ∈ Aff ⊔ Qspan := by
    have hle_W : ambientSubspace (f2mm n) ≤
        (affineSubspace (Fin (n * n + n * n) → ZMod 2)) ⊔
          Submodule.span (ZMod 2) (Set.range q0) := by
      have hAffW : affineSubspace (Fin (n * n + n * n) → ZMod 2) ≤
          (affineSubspace (Fin (n * n + n * n) → ZMod 2)) ⊔
            Submodule.span (ZMod 2) (Set.range q0) := le_sup_left
      apply sup_le hAffW
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      dsimp only
      have hEq : (fun x : Fin (n * n + n * n) → ZMod 2 => boolToZ2 (f2mm n (fun i => z2ToBool (x i)) j)) =
          (fun x => boolToZ2 ((C.outputs j).eval (C.prog.evalWires (fun i => z2ToBool (x i))))) := by
        funext x; exact congrArg boolToZ2 (congrFun (hC (fun i => z2ToBool (x i))) j).symm
      rw [hEq]
      refine mcAffine_eval_mem hAffW C.prog.evalWires (fun i => ?_) (C.outputs j)
      have hi := hwires i
      rwa [hH_bot, sup_bot_eq] at hi
    have hmap_le : mmAmbient n n n ≤ Aff ⊔ Qspan := by
      rw [← ambientSubspace_f2mmRect_map_eq n n n]
      calc (ambientSubspace (f2mm n)).map (pullAff 0 e.toLinearMap)
          ≤ ((affineSubspace (Fin (n * n + n * n) → ZMod 2)) ⊔
              Submodule.span (ZMod 2) (Set.range q0)).map (pullAff 0 e.toLinearMap) :=
            Submodule.map_mono hle_W
        _ = (affineSubspace (Fin (n * n + n * n) → ZMod 2)).map (pullAff 0 e.toLinearMap) ⊔
              (Submodule.span (ZMod 2) (Set.range q0)).map (pullAff 0 e.toLinearMap) :=
            Submodule.map_sup _ _ _
        _ ≤ Aff ⊔ Qspan := by
            apply sup_le
            · rintro _ ⟨f, hf, rfl⟩; exact Submodule.mem_sup_left (pullAff_mem_affine 0 e.toLinearMap hf)
            · rw [Submodule.map_span, Submodule.span_le]
              rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
              exact Submodule.mem_sup_right (Submodule.subset_span ⟨finCongr hm_eq t, by
                simp [q]⟩)
    intro M
    exact hmap_le (Submodule.mem_sup_right ⟨M, rfl⟩)
  -- Build a linear right-inverse `φ : Matrix →ₗ (Fin C.mcSize → ZMod 2)` choosing coefficients for basis `Matrix.single i j 1`:
  have hex_single : ∀ (i j : Fin n), ∃ v : Fin C.mcSize → ZMod 2,
      mmQuad (k := n) (Matrix.single i j 1) + ∑ t : Fin C.mcSize, v t • q t ∈ Aff := by
    intro i j
    rcases Submodule.mem_sup.mp (hmem_AQ (Matrix.single i j 1)) with ⟨a, ha, u, hu, hsum⟩
    -- Express `u ∈ span (range q)` as `∑ t, v t • q t`:
    have hu_fin : ∃ v : Fin C.mcSize → ZMod 2, u = ∑ t : Fin C.mcSize, v t • q t := by
      let ψ : (Fin C.mcSize → ZMod 2) →ₗ[ZMod 2] F2Fun (MMInput n n n) :=
        { toFun := fun v => ∑ t : Fin C.mcSize, v t • q t
          map_add' := fun v₁ v₂ => by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun c v => by simp [smul_smul, Finset.smul_sum] }
      have hrg : Qspan ≤ LinearMap.range ψ := by
        rw [Submodule.span_le]
        rintro _ ⟨t, rfl⟩
        refine ⟨Pi.single t 1, ?_⟩
        change ∑ s : Fin C.mcSize, (Pi.single (M := fun _ => ZMod 2) t (1 : ZMod 2) s) • q s = q t
        rw [Finset.sum_eq_single t]
        · simp
        · intro s _ hs; simp [hs]
        · intro ht; exact absurd (Finset.mem_univ t) ht
      rcases hrg hu with ⟨v, hv⟩
      exact ⟨v, hv.symm⟩
    rcases hu_fin with ⟨v, rfl⟩
    refine ⟨v, ?_⟩
    have h1 : mmQuad (k := n) (Matrix.single i j 1) + ∑ t : Fin C.mcSize, v t • q t = a := by
      rw [← hsum, add_assoc, f2fun_add_self, add_zero]
    rw [h1]; exact ha
  let φ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] (Fin C.mcSize → ZMod 2) :=
    { toFun := fun M => ∑ i : Fin n, ∑ j : Fin n, M i j • (hex_single i j).choose
      map_add' := fun M₁ M₂ => by simp [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply] }
  have hφ_aff : ∀ M, mmQuad (k := n) M + ∑ t : Fin C.mcSize, φ M t • q t ∈ Aff := by
    intro M
    have hM_decomp : M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : ZMod 2) := by
      ext i₀ j₀
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hj; simp [hj]
        · intro hj; exact absurd (Finset.mem_univ j₀) hj
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    have hEq : mmQuad (k := n) M + ∑ t : Fin C.mcSize, φ M t • q t =
        ∑ i : Fin n, ∑ j : Fin n, M i j •
          (mmQuad (k := n) (Matrix.single i j 1) + ∑ t : Fin C.mcSize, (hex_single i j).choose t • q t) := by
      have h1 : mmQuad (k := n) M = ∑ i : Fin n, ∑ j : Fin n, M i j • mmQuad (k := n) (Matrix.single i j 1) := by
        conv_lhs => rw [hM_decomp]
        change mmQuadLin n n n (∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j 1) = _
        simp only [map_sum, map_smul]; rfl
      have h2 : ∑ t : Fin C.mcSize, φ M t • q t =
          ∑ i : Fin n, ∑ j : Fin n, M i j • ∑ t : Fin C.mcSize, (hex_single i j).choose t • q t := by
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
          Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      rw [h1, h2]
      simp_rw [smul_add, Finset.sum_add_distrib]
    rw [hEq]
    exact Submodule.sum_mem Aff fun i _ => Submodule.sum_mem Aff fun j _ =>
      Submodule.smul_mem Aff _ (hex_single i j).choose_spec
  -- Rank-weight bound `n * M.rank ≤ hammingWeight (φ M)`:
  have hwt_ge : ∀ M, n * M.rank ≤ hammingWeight (φ M) := by
    intro M
    have hsum_quad : IsQuad (∑ t ∈ (Finset.univ.filter fun t : Fin C.mcSize => φ M t ≠ 0), q t) := by
      refine Finset.induction_on (Finset.univ.filter fun t : Fin C.mcSize => φ M t ≠ 0) isQuad_zero ?_
      intro a s ha ih
      rw [Finset.sum_insert ha]; exact isQuad_add (hq a) ih
    have hsum_rk : quadRank hsum_quad ≤ 2 * hammingWeight (φ M) := by
      unfold hammingWeight
      have hgen : ∀ (S : Finset (Fin C.mcSize)) (hSQ : IsQuad (∑ t ∈ S, q t)),
          quadRank hSQ ≤ 2 * S.card := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
            intro hSQ
            have h0 : polarForm hSQ = (0 : MMInput n n n →ₗ[ZMod 2] MMInput n n n →ₗ[ZMod 2] ZMod 2) := by
              apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
              change polarVal (∑ t ∈ (∅ : Finset (Fin C.mcSize)), q t) a b = 0
              simp [polarVal]
            have hq0' : quadRank hSQ = 0 := (altRank_eq_zero_iff _).mpr h0
            omega
        | @insert a s ha ih =>
            intro hSQ
            have hsQ : IsQuad (∑ t ∈ s, q t) := by
              refine Finset.induction_on s isQuad_zero ?_
              intro b s' hb ih'; rw [Finset.sum_insert hb]; exact isQuad_add (hq b) ih'
            have hins : ∑ t ∈ insert a s, q t = q a + ∑ t ∈ s, q t := Finset.sum_insert ha
            have hpol : polarForm hSQ = polarForm (hq a) + polarForm hsQ := by
              apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
              change polarVal (∑ t ∈ insert a s, q t) x y = polarVal (q a) x y + polarVal (∑ t ∈ s, q t) x y
              rw [hins, polarVal_add]
            have hsub : quadRank hSQ ≤ quadRank (hq a) + quadRank hsQ := by
              unfold quadRank; rw [hpol]; exact altRank_add_le _ _
            have hrka := hrk a
            have hih := ih hsQ
            rw [Finset.card_insert_of_notMem ha]
            omega
      exact hgen _ hsum_quad
    have hsum_eq : ∑ t : Fin C.mcSize, φ M t • q t =
        ∑ t ∈ (Finset.univ.filter fun t : Fin C.mcSize => φ M t ≠ 0), q t := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin C.mcSize => φ M t ≠ 0)]
      have h1 : ∑ t ∈ (Finset.univ.filter fun t : Fin C.mcSize => φ M t ≠ 0), φ M t • q t =
          ∑ t ∈ (Finset.univ.filter fun t : Fin C.mcSize => φ M t ≠ 0), q t :=
        Finset.sum_congr rfl fun t ht => by
          rcases z2_eq_zero_or_one (φ M t) with h0 | h1
          · exact absurd h0 (Finset.mem_filter.mp ht).2
          · rw [h1, one_smul]
      have h2 : ∑ t ∈ (Finset.univ.filter fun t : Fin C.mcSize => ¬ φ M t ≠ 0), φ M t • q t = 0 :=
        Finset.sum_eq_zero fun t ht => by
          rw [not_not.mp (Finset.mem_filter.mp ht).2, zero_smul]
      rw [h1, h2, add_zero]
    have hpol_eq : polarForm (mmQuad_isQuad (k := n) M) = polarForm hsum_quad := by
      apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
      have haff := hφ_aff M
      rw [hsum_eq] at haff
      have h0 := polarVal_zero_of_mem_affine haff x y
      rw [polarVal_add] at h0
      exact (z2_eq_iff_add_eq_zero _ _).mpr h0
    have hrk_eq : quadRank (mmQuad_isQuad (k := n) M) = quadRank hsum_quad := by
      unfold quadRank; rw [hpol_eq]
    rw [mmQuad_quadRank_eq] at hrk_eq
    have h2n : 2 * n * M.rank = 2 * (n * M.rank) := by ring
    omega
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro M hM
    by_contra hne
    have h1 := hwt_ge M
    have hrpos := matrix_rank_pos_of_ne_zero hne
    have hwt0 : hammingWeight (φ M) = 0 := by rw [hM]; unfold hammingWeight; simp
    have : 1 ≤ n * M.rank := Nat.mul_pos hn hrpos
    omega
  exact ⟨φ, q, hq, hrk, hφ_inj, hφ_aff, hwt_ge⟩

/-- **Track 2A HEADLINE — Direct Average-Weight Linear-Code Floor (`deg2_mc_f2mm_avg_weight_floor`):**
For EVERY `n ≥ 1` and EVERY arbitrary-depth non-bilinear `IsDeg2Program` circuit `C` computing `F2MM_n`:
**`8 * n ^ 2 - 7 * n + 1 ≤ 4 * C.mcSize`** (i.e. `MC_{deg ≤ 2}(F2MM_n) ≥ 2 n² - (7/4) n`)! -/
theorem deg2_mc_f2mm_avg_weight_floor {n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n * n + n * n) (n * n)) (hC : C.computes (f2mm n))
    (hdeg2 : IsDeg2Program C.prog) :
    8 * n ^ 2 - 7 * n + 1 ≤ 4 * C.mcSize := by
  classical
  rcases circuit_deg2_to_f2mm_linMap hn C hC hdeg2 with ⟨φ, _, _, _, _, _, hwt_ge⟩
  -- Average weight across all `M ∈ Matrix (Fin n) (Fin n) (ZMod 2)`:
  have havg := linear_map_sum_hammingWeight_le (⊤ : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2))) φ
  dsimp only at havg
  have huniv : (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) (ZMod 2) =>
      M ∈ (⊤ : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))) = Finset.univ := by
    ext M; simp
  rw [huniv] at havg
  have hcard_all : (Finset.univ : Finset (Matrix (Fin n) (Fin n) (ZMod 2))).card = 2 ^ (n * n) := by
    rw [Finset.card_univ]
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := Matrix (Fin n) (Fin n) (ZMod 2))
    simp only [ZMod.card, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at h1
    exact h1
  rw [hcard_all] at havg
  -- Lower bound `∑ M, M.rank` via `2 * corank(M) ≤ (2^(corank M) - 1) + 1_{corank M ≥ 1}`:
  have hcorank_ineq : ∀ d : ℕ, 2 * d ≤ (2 ^ d - 1) + if 1 ≤ d then 1 else 0 := by
    intro d
    induction d with
    | zero => simp
    | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; norm_num
        · have hk1 : 1 ≤ k := by omega
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
          have h2k : 2 ≤ 2 ^ k := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk1
          simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, hk1] at ih ⊢
          omega
  -- Double count `∑_M (2^(corank M) - 1) = ∑_{v ≠ 0} |{M | M *ᵥ v = 0}| = (2^n - 1) * 2^(n^2 - n)`:
  have hker_sum : ∑ M : Matrix (Fin n) (Fin n) (ZMod 2), (2 ^ (n - M.rank) - 1) =
      (2 ^ n - 1) * 2 ^ (n * n - n) := by
    have hker_card : ∀ M : Matrix (Fin n) (Fin n) (ZMod 2),
        2 ^ (n - M.rank) - 1 = (Finset.univ.filter fun v : Fin n → ZMod 2 => v ≠ 0 ∧ M.mulVec v = 0).card := by
      intro M
      have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      rw [Module.finrank_fin_fun] at hrn
      have hdim_ker : Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = n - M.rank := by
        change M.rank + Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = n at hrn
        omega
      have hpow := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker M.mulVecLin)
      rw [ZMod.card 2, hdim_ker] at hpow
      have hker_all : (Finset.univ.filter fun v : Fin n → ZMod 2 => M.mulVec v = 0).card = 2 ^ (n - M.rank) := by
        rw [← hpow, ← Finset.card_univ]
        refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun v _ => ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩)
      have h0mem : (0 : Fin n → ZMod 2) ∈ Finset.univ.filter fun v : Fin n → ZMod 2 => M.mulVec v = 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Matrix.mulVec_zero M⟩
      have herase : (Finset.univ.filter fun v : Fin n → ZMod 2 => v ≠ 0 ∧ M.mulVec v = 0) =
          (Finset.univ.filter fun v : Fin n → ZMod 2 => M.mulVec v = 0).erase 0 := by
        ext v; simp [Finset.mem_erase]
      rw [herase, Finset.card_erase_of_mem h0mem, hker_all]
    simp_rw [hker_card, Finset.card_filter]
    rw [Finset.sum_comm]
    have hfib : ∀ v : Fin n → ZMod 2,
        ∑ M : Matrix (Fin n) (Fin n) (ZMod 2), (if v ≠ 0 ∧ M.mulVec v = 0 then 1 else 0) =
        if v ≠ 0 then 2 ^ (n * n - n) else 0 := by
      intro v
      by_cases hv : v = 0
      · simp [hv]
      · simp only [hv, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
        rw [← Finset.card_filter]
        -- Linear map `ev : Matrix →ₗ (Fin n → ZMod 2)`, `M ↦ M *ᵥ v` is surjective (since `v ≠ 0`)!
        let ev : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
          { toFun := fun M => M.mulVec v
            map_add' := fun M₁ M₂ => Matrix.add_mulVec M₁ M₂ v
            map_smul' := fun c M => Matrix.smul_mulVec c M v }
        have hev_surj : Function.Surjective ev := by
          have hex : ∃ j₀ : Fin n, v j₀ ≠ 0 := by
            by_contra hall; push Not at hall; exact hv (funext hall)
          rcases hex with ⟨j₀, hj₀⟩
          have hvj : v j₀ = 1 := by
            rcases z2_eq_zero_or_one (v j₀) with h0 | h1
            · exact absurd h0 hj₀
            · exact h1
          intro w
          refine ⟨fun i j => if j = j₀ then w i else 0, ?_⟩
          ext i
          change ∑ j : Fin n, (if j = j₀ then w i else 0) * v j = w i
          rw [Finset.sum_eq_single j₀]
          · simp [hvj]
          · intro j _ hj; simp [hj]
          · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
        have hrn := LinearMap.finrank_range_add_finrank_ker ev
        rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, Module.finrank_fin_fun] at hrn
        simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hrn
        have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker ev) = n * n - n := by omega
        have hpow := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker ev)
        rw [ZMod.card 2, hker_dim] at hpow
        rw [← hpow, ← Finset.card_univ]
        refine Finset.card_bij (fun M hM => ⟨M, (Finset.mem_filter.mp hM).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun M _ => ⟨M.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.2⟩, rfl⟩)
    simp_rw [hfib]
    have hnz : ∑ v : Fin n → ZMod 2, (if v ≠ 0 then (2 ^ (n * n - n) : ℕ) else 0) =
        (Finset.univ.erase (0 : Fin n → ZMod 2)).card * 2 ^ (n * n - n) := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      congr 2; ext v; simp [Finset.mem_erase]
    rw [hnz, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp [Fintype.card_pi, ZMod.card]
  -- Count singular matrices `|{M | M.rank < n}| = 2^(n^2) - |GL_n|`:
  have hsing : 4 * (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) (ZMod 2) => 1 ≤ n - M.rank).card ≤
      3 * 2 ^ (n * n) := by
    have hgl := four_mul_card_gl_ge n
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Matrix (Fin n) (Fin n) (ZMod 2))))
      (p := fun M : Matrix (Fin n) (Fin n) (ZMod 2) => M.rank = n)
    have hnot : (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) (ZMod 2) => ¬ M.rank = n) =
        (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) (ZMod 2) => 1 ≤ n - M.rank) := by
      ext M
      have hle : M.rank ≤ n := by
        calc M.rank ≤ Module.finrank (ZMod 2) (Fin n → ZMod 2) := Submodule.finrank_le _
          _ = n := Module.finrank_fin_fun (ZMod 2)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hnot, hcard_all] at hsplit
    omega
  -- Combine `2 * ∑ corank ≤ (2^n - 1) * 2^(n^2 - n) + |sing|`, hence `8 * ∑ corank < 7 * 2^(n^2)`:
  have hcorank_sum : 8 * ∑ M : Matrix (Fin n) (Fin n) (ZMod 2), (n - M.rank) + 4 * 2 ^ (n * n - n) ≤
      7 * 2 ^ (n * n) := by
    have hsum1 : 2 * ∑ M : Matrix (Fin n) (Fin n) (ZMod 2), (n - M.rank) ≤
        ∑ M : Matrix (Fin n) (Fin n) (ZMod 2), (2 ^ (n - M.rank) - 1) +
        (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) (ZMod 2) => 1 ≤ n - M.rank).card := by
      rw [Finset.mul_sum, Finset.card_filter, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun M _ => hcorank_ineq (n - M.rank)
    rw [hker_sum] at hsum1
    have hpow_split : (2 ^ n - 1) * 2 ^ (n * n - n) + 2 ^ (n * n - n) = 2 ^ (n * n) := by
      have h1 : (2 ^ n - 1) * 2 ^ (n * n - n) + 2 ^ (n * n - n) = 2 ^ n * 2 ^ (n * n - n) := by
        have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
        calc (2 ^ n - 1) * 2 ^ (n * n - n) + 2 ^ (n * n - n)
            = ((2 ^ n - 1) + 1) * 2 ^ (n * n - n) := by ring
          _ = 2 ^ n * 2 ^ (n * n - n) := by rw [Nat.sub_add_cancel hpos]
      rw [h1, ← pow_add, Nat.add_sub_cancel' (by nlinarith : n ≤ n * n)]
    omega
  -- Translate to `∑ M, M.rank`:
  have hsum_rk_add : ∑ M : Matrix (Fin n) (Fin n) (ZMod 2), M.rank +
      ∑ M : Matrix (Fin n) (Fin n) (ZMod 2), (n - M.rank) = n * 2 ^ (n * n) := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ M : Matrix (Fin n) (Fin n) (ZMod 2), M.rank + (n - M.rank) = n := fun M => by
      have hle : M.rank ≤ n := by
        calc M.rank ≤ Module.finrank (ZMod 2) (Fin n → ZMod 2) := Submodule.finrank_le _
          _ = n := Module.finrank_fin_fun (ZMod 2)
      omega
    rw [Finset.sum_congr rfl fun M _ => hterm M, Finset.sum_const, hcard_all, smul_eq_mul, mul_comm]
  have hwt_sum : n * ∑ M : Matrix (Fin n) (Fin n) (ZMod 2), M.rank ≤
      ∑ M : Matrix (Fin n) (Fin n) (ZMod 2), hammingWeight (φ M) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun M _ => hwt_ge M
  -- Put everything together in pure `ℕ`:
  have hpow_pos : 0 < 2 ^ (n * n - n) := Nat.pow_pos (by omega)
  have h8n : (8 * n * n - 7 * n) * 2 ^ (n * n) + 4 * n * 2 ^ (n * n - n) ≤
      4 * C.mcSize * 2 ^ (n * n) := by
    have hstep1 : 8 * n * ∑ M : Matrix (Fin n) (Fin n) (ZMod 2), M.rank ≤
        4 * C.mcSize * 2 ^ (n * n) := by
      calc 8 * n * ∑ M : Matrix (Fin n) (Fin n) (ZMod 2), M.rank
          = 4 * (2 * (n * ∑ M : Matrix (Fin n) (Fin n) (ZMod 2), M.rank)) := by ring
        _ ≤ 4 * (2 * ∑ M : Matrix (Fin n) (Fin n) (ZMod 2), hammingWeight (φ M)) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 2 hwt_sum)
        _ ≤ 4 * (C.mcSize * 2 ^ (n * n)) := Nat.mul_le_mul_left 4 havg
        _ = 4 * C.mcSize * 2 ^ (n * n) := by ring
    have hstep2 : (8 * n * n - 7 * n) * 2 ^ (n * n) + 4 * n * 2 ^ (n * n - n) ≤
        8 * n * ∑ M : Matrix (Fin n) (Fin n) (ZMod 2), M.rank := by
      have h78 : 7 * n ≤ 8 * n * n := by nlinarith
      have h1 : (8 * n * n - 7 * n) * 2 ^ (n * n) + 7 * n * 2 ^ (n * n) =
          8 * n * (n * 2 ^ (n * n)) := by
        rw [← add_mul, Nat.sub_add_cancel h78]; ring
      have h2 : 8 * n * ∑ M : Matrix (Fin n) (Fin n) (ZMod 2), (n - M.rank) + 4 * n * 2 ^ (n * n - n) ≤
          7 * n * 2 ^ (n * n) := by
        calc 8 * n * ∑ M : Matrix (Fin n) (Fin n) (ZMod 2), (n - M.rank) + 4 * n * 2 ^ (n * n - n)
            = n * (8 * ∑ M : Matrix (Fin n) (Fin n) (ZMod 2), (n - M.rank) + 4 * 2 ^ (n * n - n)) := by ring
          _ ≤ n * (7 * 2 ^ (n * n)) := Nat.mul_le_mul_left n hcorank_sum
          _ = 7 * n * 2 ^ (n * n) := by ring
      have h3 : 8 * n * ∑ M : Matrix (Fin n) (Fin n) (ZMod 2), M.rank +
          8 * n * ∑ M : Matrix (Fin n) (Fin n) (ZMod 2), (n - M.rank) =
          8 * n * (n * 2 ^ (n * n)) := by
        rw [← mul_add, hsum_rk_add]
      omega
    exact le_trans hstep2 hstep1
  have hstrict : (8 * n * n - 7 * n) * 2 ^ (n * n) < 4 * C.mcSize * 2 ^ (n * n) := by
    have : 0 < 4 * n * 2 ^ (n * n - n) := Nat.mul_pos (by omega) hpow_pos
    omega
  have hlt := Nat.lt_of_mul_lt_mul_right hstrict
  have hsq : n ^ 2 = n * n := sq n
  have h8nn : 8 * n * n = 8 * (n * n) := by ring
  rw [hsq]
  omega

/-- **Track 2B — Subcode-Extraction + Plotkin Floor (`deg2_mc_f2mm_plotkin_floor`):**
For EVERY `n ≥ 1`, EVERY `r < n` with `2 * n * r - r * r + 2 < n * n`, and EVERY `IsDeg2Program`
circuit `C` computing `F2MM_n`:
`2 * (2 ^ (n * n - (2 * n * r - r * r + 2)) - 1) * ((r + 1) * n) ≤ C.mcSize * 2 ^ (n * n - (2 * n * r - r * r + 2))`. -/
theorem deg2_mc_f2mm_plotkin_floor {n r : ℕ} (hn : 1 ≤ n) (hr : r < n)
    (hs : 2 * n * r - r * r + 2 < n * n)
    (C : MCCircuit (n * n + n * n) (n * n)) (hC : C.computes (f2mm n))
    (hdeg2 : IsDeg2Program C.prog) :
    let k := n * n - (2 * n * r - r * r + 2)
    2 * (2 ^ k - 1) * ((r + 1) * n) ≤ C.mcSize * 2 ^ k := by
  classical
  intro k
  rcases circuit_deg2_to_f2mm_linMap hn C hC hdeg2 with ⟨φ, _, _, _, hφ_inj, _, hwt_ge⟩
  let Ccode := LinearMap.range φ
  have hCcode_dim : Module.finrank (ZMod 2) Ccode = n * n := by
    rw [(LinearEquiv.ofInjective φ hφ_inj).symm.finrank_eq]
    simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
  let w := (r + 1) * n - 1
  let s := 2 * n * r - r * r + 2
  -- Every nonzero `v = φ M ∈ Ccode` with `wt v ≤ w` has `M.rank ≤ r` and `M ≠ 0`:
  have hfew : (Finset.univ.filter fun v : Fin C.mcSize → ZMod 2 =>
      v ∈ Ccode ∧ v ≠ 0 ∧ hammingWeight v ≤ w).card < 2 ^ s := by
    have hinj_le : (Finset.univ.filter fun v : Fin C.mcSize → ZMod 2 =>
        v ∈ Ccode ∧ v ≠ 0 ∧ hammingWeight v ≤ w).card ≤
        (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) (ZMod 2) => M ≠ 0 ∧ M.rank ≤ r).card := by
      have hcard_eq : (Finset.univ.filter fun v : Fin C.mcSize → ZMod 2 =>
          v ∈ Ccode ∧ v ≠ 0 ∧ hammingWeight v ≤ w).card =
          (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) (ZMod 2) =>
            M ≠ 0 ∧ hammingWeight (φ M) ≤ w).card := by
        symm
        refine Finset.card_bij (fun M _ => φ M) ?_ ?_ ?_
        · intro M hM
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
          refine ⟨⟨M, rfl⟩, fun h0 => hM.1 (hφ_inj (by rw [h0, map_zero])), hM.2⟩
        · intro M₁ _ M₂ _ hEq; exact hφ_inj hEq
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          rcases hv.1 with ⟨M, rfl⟩
          refine ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hv.2.2⟩, rfl⟩
          intro h0; exact hv.2.1 (by rw [h0, map_zero])
      rw [hcard_eq]
      refine Finset.card_le_card fun M hM => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
      have h1 := hwt_ge M
      refine ⟨hM.1, ?_⟩
      by_contra hgt; push Not at hgt
      have hge : (r + 1) * n ≤ n * M.rank := by
        rw [mul_comm]; exact Nat.mul_le_mul_left n hgt
      have hpos : 1 ≤ (r + 1) * n := Nat.mul_pos (by omega) hn
      omega
    have h0mem : (0 : Matrix (Fin n) (Fin n) (ZMod 2)) ∈
        Finset.univ.filter fun M : Matrix (Fin n) (Fin n) (ZMod 2) => M.rank ≤ r := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h0 : (0 : Matrix (Fin n) (Fin n) (ZMod 2)).rank = 0 := by
        unfold Matrix.rank; simp
      omega
    have herase : (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) (ZMod 2) => M ≠ 0 ∧ M.rank ≤ r) =
        (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) (ZMod 2) => M.rank ≤ r).erase 0 := by
      ext M; simp [Finset.mem_erase]
    have hle4 := card_matrix_rank_le n r (le_of_lt hr)
    have h2s : 4 * 2 ^ (2 * n * r - r * r) = 2 ^ s := by
      dsimp only [s]; rw [pow_add]; ring
    rw [herase, Finset.card_erase_of_mem h0mem] at hinj_le
    have hpos_card : 1 ≤ (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) (ZMod 2) => M.rank ≤ r).card :=
      Finset.card_pos.mpr ⟨0, h0mem⟩
    omega
  rcases exists_high_distance_subcode Ccode hfew with ⟨C', _, hdim', hdist'⟩
  have hk_le : k ≤ Module.finrank (ZMod 2) C' := by omega
  rcases exists_subcode_of_finrank_eq C' hk_le with ⟨C0, hC0_le, hC0_dim⟩
  have hP := linear_code_plotkin_bound (d := (r + 1) * n) C0 (fun v hv hne => by
    have h1 := hdist' v (hC0_le hv) hne
    have hpos : 1 ≤ (r + 1) * n := Nat.mul_pos (by omega) hn
    dsimp only [w] at h1; omega)
  rwa [hC0_dim] at hP

/-- **Track 2B Explicit `2 n² - O(n √log n)` Corollary (`deg2_mc_f2mm_plotkin_sqrt_log`):**
For EVERY `n ≥ 1` and EVERY `IsDeg2Program` circuit `C` computing `F2MM_n`:
**`2 * n ^ 2 ≤ C.mcSize + 2 * n * (Nat.sqrt (Nat.clog 2 (4 * n ^ 2) + 3) + 1)`**! -/
theorem deg2_mc_f2mm_plotkin_sqrt_log {n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n * n + n * n) (n * n)) (hC : C.computes (f2mm n))
    (hdeg2 : IsDeg2Program C.prog) :
    2 * n ^ 2 ≤ C.mcSize + 2 * n * (Nat.sqrt (Nat.clog 2 (4 * n ^ 2) + 3) + 1) := by
  let L := Nat.clog 2 (4 * n ^ 2)
  let t := Nat.sqrt (L + 3) + 1
  by_cases htn : n ≤ t
  · have h2t : 2 * n ^ 2 ≤ 2 * n * t := by
      calc 2 * n ^ 2 = 2 * n * n := by ring
        _ ≤ 2 * n * t := Nat.mul_le_mul_left (2 * n) htn
    dsimp only [t, L] at h2t
    omega
  push Not at htn
  let r := n - t
  have hr_lt : r < n := by omega
  have ht2 : L + 3 < t * t := by
    have := Nat.lt_succ_sqrt (L + 3)
    dsimp only [t]
    nlinarith
  have hsq_id : 2 * n * r - r * r + t * t = n * n := by
    have h1 : (n - t) * (n - t) + t * t + 2 * t * (n - t) = n * n := by
      have hnt : n - t + t = n := Nat.sub_add_cancel (le_of_lt htn)
      calc (n - t) * (n - t) + t * t + 2 * t * (n - t)
          = (n - t + t) * (n - t + t) := by ring
        _ = n * n := by rw [hnt]
    have h2 : 2 * n * (n - t) = 2 * (n - t) * (n - t) + 2 * t * (n - t) := by
      have hnt : n - t + t = n := Nat.sub_add_cancel (le_of_lt htn)
      calc 2 * n * (n - t) = 2 * (n - t + t) * (n - t) := by rw [hnt]
        _ = 2 * (n - t) * (n - t) + 2 * t * (n - t) := by ring
    have h22 : 2 * (n - t) * (n - t) = (n - t) * (n - t) + (n - t) * (n - t) := by ring
    dsimp only [r]
    omega
  have hs_lt : 2 * n * r - r * r + 2 < n * n := by omega
  have hP := deg2_mc_f2mm_plotkin_floor hn hr_lt hs_lt C hC hdeg2
  dsimp only at hP
  let k := n * n - (2 * n * r - r * r + 2)
  change 2 * (2 ^ k - 1) * ((r + 1) * n) ≤ C.mcSize * 2 ^ k at hP
  have hk_ge : L + 2 ≤ k := by omega
  have h4n2 : 4 * n ^ 2 ≤ 2 ^ L := Nat.le_pow_clog (by omega) (4 * n ^ 2)
  have h2d_lt : 2 * ((r + 1) * n) < 2 ^ k := by
    have h2L : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
    have hrn : (r + 1) * n ≤ n ^ 2 := by
      calc (r + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
        _ = n ^ 2 := (sq n).symm
    calc 2 * ((r + 1) * n)
        ≤ 2 * n ^ 2 := by omega
      _ < 4 * (4 * n ^ 2) := by nlinarith
      _ ≤ 4 * 2 ^ L := Nat.mul_le_mul_left 4 h4n2
      _ = 2 ^ (L + 2) := h2L.symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk_ge
  -- From `2 * (2^k - 1) * d ≤ m * 2^k` and `2 * d < 2^k`, deduce `2 * d ≤ m`:
  have hm_ge : 2 * ((r + 1) * n) ≤ C.mcSize := by
    by_contra hlt; push Not at hlt
    have hge1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    have hmul : (2 * ((r + 1) * n) - C.mcSize) * 2 ^ k ≤ 2 * ((r + 1) * n) := by
      have hexp : 2 * (2 ^ k - 1) * ((r + 1) * n) + 2 * ((r + 1) * n) =
          2 * ((r + 1) * n) * 2 ^ k := by
        calc 2 * (2 ^ k - 1) * ((r + 1) * n) + 2 * ((r + 1) * n)
            = 2 * ((2 ^ k - 1) + 1) * ((r + 1) * n) := by ring
          _ = 2 * 2 ^ k * ((r + 1) * n) := by rw [Nat.sub_add_cancel hge1]
          _ = 2 * ((r + 1) * n) * 2 ^ k := by ring
      rw [Nat.mul_sub_right_distrib]
      omega
    have hpos_diff : 1 ≤ 2 * ((r + 1) * n) - C.mcSize := by omega
    have hge2k : 2 ^ k ≤ (2 * ((r + 1) * n) - C.mcSize) * 2 ^ k := by
      calc 2 ^ k = 1 * 2 ^ k := (Nat.one_mul _).symm
        _ ≤ (2 * ((r + 1) * n) - C.mcSize) * 2 ^ k := Nat.mul_le_mul_right _ hpos_diff
    omega
  have h2n2 : 2 * n ^ 2 ≤ 2 * ((r + 1) * n) + 2 * n * t := by
    have hnt : r + t = n := Nat.sub_add_cancel (le_of_lt htn)
    calc 2 * n ^ 2 = 2 * (r + t) * n := by rw [hnt]; ring
      _ = 2 * (r * n) + 2 * n * t := by ring
      _ ≤ 2 * ((r + 1) * n) + 2 * n * t := by nlinarith
  dsimp only [t, L] at h2n2
  omega

/-! ### 3.4 Concrete Small-`n` Benchmarks: Strassen `MC(F2MM_2) ≤ 7` & Exact `MC_{deg ≤ 2}(F2MM_2) = 7` -/

/-- Helper to build an `MCAffine k` from a list of wire indices (zero constant). -/
def mkAff {k : ℕ} (idxs : List ℕ) : MCAffine k :=
  { const := false
    mask := fun i => idxs.contains i.1 }

/-- Explicit Strassen 7-`AND`, multiplicative-depth-1, `deg ≤ 2` `MCCircuit 8 4` computing `F2MM_2`!
Wire indices `0..7`: `A00, A01, A10, A11, B00, B01, B10, B11`;
Gate wires `8..14`: `M1..M7`. -/
def strassenProg : MCProgram (2 * 2 + 2 * 2) 7 :=
  let p0 : MCProgram 8 0 := .nil
  let p1 : MCProgram 8 1 := .snoc p0 ⟨mkAff [0, 3], mkAff [4, 7]⟩       -- M1 = (A00+A11)(B00+B11)
  let p2 : MCProgram 8 2 := .snoc p1 ⟨mkAff [2, 3], mkAff [4]⟩          -- M2 = (A10+A11)B00
  let p3 : MCProgram 8 3 := .snoc p2 ⟨mkAff [0], mkAff [5, 7]⟩          -- M3 = A00(B01+B11)
  let p4 : MCProgram 8 4 := .snoc p3 ⟨mkAff [3], mkAff [4, 6]⟩          -- M4 = A11(B00+B10)
  let p5 : MCProgram 8 5 := .snoc p4 ⟨mkAff [0, 1], mkAff [7]⟩          -- M5 = (A00+A01)B11
  let p6 : MCProgram 8 6 := .snoc p5 ⟨mkAff [0, 2], mkAff [4, 5]⟩       -- M6 = (A00+A10)(B00+B01)
  .snoc p6 ⟨mkAff [1, 3], mkAff [6, 7]⟩                                  -- M7 = (A01+A11)(B10+B11)

def strassenCircuit : MCCircuit (2 * 2 + 2 * 2) (2 * 2) where
  mcSize := 7
  prog := strassenProg
  outputs := fun j =>
    match j.1 with
    | 0 => mkAff [8, 11, 12, 14]   -- C00 = M1 + M4 + M5 + M7
    | 1 => mkAff [10, 12]          -- C01 = M3 + M5
    | 2 => mkAff [9, 11]           -- C10 = M2 + M4
    | _ => mkAff [8, 9, 10, 13]    -- C11 = M1 + M2 + M3 + M6

/-- Every `MCProgram` of multiplicative depth `≤ 1` is automatically `IsDeg2Program`! -/
lemma isDeg2Program_of_multDepth_le_one {d m : ℕ} (P : MCProgram d m)
    (hd : progMultDepth P ≤ 1) : IsDeg2Program P := by
  -- Depth-0 wires are primary inputs (hence affine on `⊤`):
  have hInv0 : ∀ i : Fin (d + m), progWireDepth P i ≤ 0 →
      pullAff 0 (⊤ : Submodule (ZMod 2) (Fin d → ZMod 2)).subtype (progWireFun P i) ∈
        affineSubspace ↥(⊤ : Submodule (ZMod 2) (Fin d → ZMod 2)) := by
    intro i hi
    have hi_lt : i.1 < d := by
      by_contra hge; push Not at hge
      let g : Fin m := ⟨i.1 - d, by omega⟩
      have hg_eq : (⟨d + g.1, by omega⟩ : Fin (d + m)) = i := Fin.ext (by dsimp [g]; omega)
      have hpos := progWireDepth_gate_pos P g
      rw [hg_eq] at hpos; omega
    have hprim : ∀ (k : ℕ) (Q : MCProgram d k) (r : Fin d),
        progWireFun Q ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩ = fun x => x r := by
      intro k Q
      induction Q with
      | nil => intro r; funext x; simp [progWireFun, MCProgram.evalWires]
      | @snoc k' prev gate ihp =>
          intro r; funext x
          have hcast : (⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right d (k' + 1))⟩ :
              Fin (d + (k' + 1))) =
            (⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right d k')⟩ :
              Fin (d + k')).castSucc := rfl
          rw [hcast]
          have h1 : progWireFun (MCProgram.snoc prev gate)
              (⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right d k')⟩ : Fin (d + k')).castSucc x =
              progWireFun prev ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right d k')⟩ x := by
            change boolToZ2 (Fin.snoc (α := fun _ => Bool) (prev.evalWires (fun j => z2ToBool (x j))) _
              (⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right d k')⟩ : Fin (d + k')).castSucc) = _
            rw [Fin.snoc_castSucc]; rfl
          rw [h1, ihp r]
    have hi_eq : (⟨i.1, Nat.lt_of_lt_of_le hi_lt (Nat.le_add_right _ _)⟩ : Fin (d + m)) = i := Fin.ext rfl
    rw [← hi_eq, hprim m P ⟨i.1, hi_lt⟩]
    exact ⟨(LinearMap.proj ⟨i.1, hi_lt⟩).comp (⊤ : Submodule (ZMod 2) (Fin d → ZMod 2)).subtype,
      0, fun v => by simp [pullAff]⟩
  have hfact := mcProgram_layer_gate_mul_affine P ⊤ 0 hInv0
  let eTop : (Fin d → ZMod 2) ≃ₗ[ZMod 2] ↥(⊤ : Submodule (ZMod 2) (Fin d → ZMod 2)) :=
    Submodule.topEquiv.symm
  intro i
  change IsQuad (progWireFun P i)
  have hpull_id : progWireFun P i =
      pullAff 0 eTop.toLinearMap
        (pullAff 0 (⊤ : Submodule (ZMod 2) (Fin d → ZMod 2)).subtype (progWireFun P i)) := by
    funext x; simp [pullAff, eTop]
  rw [hpull_id]
  refine pullAff_isQuad 0 eTop.toLinearMap ?_
  by_cases hi0 : progWireDepth P i = 0
  · exact isQuad_affine (hInv0 i (by omega))
  · have hle1 : progWireDepth P i ≤ 1 := le_trans (progWireDepth_le_multDepth P i) hd
    have hi1 : progWireDepth P i = 1 := by omega
    have hi_ge : d ≤ i.1 := by
      by_contra hlt; push Not at hlt
      have h0 := progWireDepth_primary P ⟨i.1, hlt⟩
      have hEq : (⟨i.1, Nat.lt_of_lt_of_le hlt (Nat.le_add_right d m)⟩ : Fin (d + m)) = i := Fin.ext rfl
      rw [hEq] at h0; omega
    let g : Fin m := ⟨i.1 - d, by omega⟩
    have hg_eq : (⟨d + g.1, by omega⟩ : Fin (d + m)) = i := Fin.ext (by dsimp [g]; omega)
    rw [← hg_eq] at hi1 ⊢
    rcases hfact g hi1 with ⟨u, v, hu, hv, huv⟩
    rw [huv]
    exact isQuad_mul_affine hu hv

/-- Fast helper: evaluate `boolToZ2 ((mkAff idxs).eval v)` as a `Finset.univ` sum. -/
lemma boolToZ2_mkAff_eval {k : ℕ} (idxs : List ℕ) (v : Fin k → Bool) :
    boolToZ2 ((mkAff idxs).eval v) =
      ∑ i : Fin k, boolToZ2 (idxs.contains i.1) * boolToZ2 (v i) := by
  unfold MCAffine.eval mkAff
  rw [foldl_xor_boolToZ2]
  simp only [boolToZ2_and, Fin.sum_univ_def]
  change (0 : ZMod 2) + _ = _
  rw [zero_add]

lemma boolToZ2_mkAff_1 {k : ℕ} (a : Fin k) (v : Fin k → Bool) :
    boolToZ2 ((mkAff [a.1]).eval v) = boolToZ2 (v a) := by
  rw [boolToZ2_mkAff_eval, Finset.sum_eq_single a]
  · simp [boolToZ2]
  · intro i _ hi
    have hne : i.1 ≠ a.1 := fun h => hi (Fin.ext h)
    simp [hne, boolToZ2]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma boolToZ2_mkAff_2 {k : ℕ} (a b : Fin k) (hab : a ≠ b) (v : Fin k → Bool) :
    boolToZ2 ((mkAff [a.1, b.1]).eval v) = boolToZ2 (v a) + boolToZ2 (v b) := by
  rw [boolToZ2_mkAff_eval]
  have hsub : ({a, b} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by simp [hab]), Finset.sum_singleton]
    simp [boolToZ2]
  · intro i _ hni
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
    have h1 : i.1 ≠ a.1 := fun h => hni.1 (Fin.ext h)
    have h2 : i.1 ≠ b.1 := fun h => hni.2 (Fin.ext h)
    simp [h1, h2, boolToZ2]

lemma boolToZ2_mkAff_4 {k : ℕ} (a b c d : Fin k)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (v : Fin k → Bool) :
    boolToZ2 ((mkAff [a.1, b.1, c.1, d.1]).eval v) =
      boolToZ2 (v a) + boolToZ2 (v b) + boolToZ2 (v c) + boolToZ2 (v d) := by
  rw [boolToZ2_mkAff_eval]
  have hsub : ({a, b, c, d} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
        Finset.sum_insert (by simp [hcd]), Finset.sum_singleton]
    simp [boolToZ2, add_assoc]
  · intro i _ hni
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
    have h1 : i.1 ≠ a.1 := fun h => hni.1 (Fin.ext h)
    have h2 : i.1 ≠ b.1 := fun h => hni.2.1 (Fin.ext h)
    have h3 : i.1 ≠ c.1 := fun h => hni.2.2.1 (Fin.ext h)
    have h4 : i.1 ≠ d.1 := fun h => hni.2.2.2 (Fin.ext h)
    simp [h1, h2, h3, h4, boolToZ2]

/-- **Strassen Upper Bound (`mc_f2mm2_le_7`):**
`strassenCircuit` computes `F2MM_2` with `mcSize = 7`, `IsDeg2Program`, and `mcCircuit_multDepth = 1`! -/
theorem mc_f2mm2_le_7 :
    strassenCircuit.mcSize = 7 ∧
    mcCircuit_multDepth strassenCircuit = 1 ∧
    IsDeg2Program strassenCircuit.prog ∧
    strassenCircuit.computes (f2mm 2) := by
  have hd : mcCircuit_multDepth strassenCircuit = 1 := by decide
  refine ⟨rfl, hd, isDeg2Program_of_multDepth_le_one strassenCircuit.prog (le_of_eq hd), ?_⟩
  intro x
  -- Step-by-step evaluation of the 7 Strassen products `M1..M7`:
  let p0 : MCProgram 8 0 := .nil
  let p1 : MCProgram 8 1 := .snoc p0 ⟨mkAff [0, 3], mkAff [4, 7]⟩
  let p2 : MCProgram 8 2 := .snoc p1 ⟨mkAff [2, 3], mkAff [4]⟩
  let p3 : MCProgram 8 3 := .snoc p2 ⟨mkAff [0], mkAff [5, 7]⟩
  let p4 : MCProgram 8 4 := .snoc p3 ⟨mkAff [3], mkAff [4, 6]⟩
  let p5 : MCProgram 8 5 := .snoc p4 ⟨mkAff [0, 1], mkAff [7]⟩
  let p6 : MCProgram 8 6 := .snoc p5 ⟨mkAff [0, 2], mkAff [4, 5]⟩
  let p7 : MCProgram 8 7 := .snoc p6 ⟨mkAff [1, 3], mkAff [6, 7]⟩
  have hsnoc_lt : ∀ {k : ℕ} (prev : MCProgram 8 k) (g : MCGate (8 + k)) (i : ℕ) (hi : i < 8 + k),
      (MCProgram.snoc prev g).evalWires x ⟨i, by omega⟩ = prev.evalWires x ⟨i, hi⟩ := fun prev g i hi => by
    change Fin.snoc (α := fun _ => Bool) (prev.evalWires x) _ (Fin.castSucc ⟨i, hi⟩) = _
    exact Fin.snoc_castSucc _ _ _
  have hsnoc_last : ∀ {k : ℕ} (prev : MCProgram 8 k) (g : MCGate (8 + k)),
      (MCProgram.snoc prev g).evalWires x ⟨8 + k, by omega⟩ =
        (g.left.eval (prev.evalWires x) && g.right.eval (prev.evalWires x)) := fun {k} prev g => by
    change Fin.snoc (α := fun _ => Bool) (prev.evalWires x) _ (Fin.last (8 + k)) = _
    exact Fin.snoc_last _ _
  have hp0 : ∀ i (hi : i < 8), p0.evalWires x ⟨i, hi⟩ = x ⟨i, hi⟩ := fun _ _ => rfl
  have hp1_in : ∀ i (hi : i < 8), p1.evalWires x ⟨i, by omega⟩ = x ⟨i, hi⟩ := fun i hi =>
    (hsnoc_lt p0 _ i hi).trans (hp0 i hi)
  have hp2_in : ∀ i (hi : i < 8), p2.evalWires x ⟨i, by omega⟩ = x ⟨i, hi⟩ := fun i hi =>
    (hsnoc_lt p1 _ i (by omega)).trans (hp1_in i hi)
  have hp3_in : ∀ i (hi : i < 8), p3.evalWires x ⟨i, by omega⟩ = x ⟨i, hi⟩ := fun i hi =>
    (hsnoc_lt p2 _ i (by omega)).trans (hp2_in i hi)
  have hp4_in : ∀ i (hi : i < 8), p4.evalWires x ⟨i, by omega⟩ = x ⟨i, hi⟩ := fun i hi =>
    (hsnoc_lt p3 _ i (by omega)).trans (hp3_in i hi)
  have hp5_in : ∀ i (hi : i < 8), p5.evalWires x ⟨i, by omega⟩ = x ⟨i, hi⟩ := fun i hi =>
    (hsnoc_lt p4 _ i (by omega)).trans (hp4_in i hi)
  have hp6_in : ∀ i (hi : i < 8), p6.evalWires x ⟨i, by omega⟩ = x ⟨i, hi⟩ := fun i hi =>
    (hsnoc_lt p5 _ i (by omega)).trans (hp5_in i hi)
  let a00 := boolToZ2 (x 0); let a01 := boolToZ2 (x 1)
  let a10 := boolToZ2 (x 2); let a11 := boolToZ2 (x 3)
  let b00 := boolToZ2 (x 4); let b01 := boolToZ2 (x 5)
  let b10 := boolToZ2 (x 6); let b11 := boolToZ2 (x 7)
  have hm1 : boolToZ2 (p1.evalWires x ⟨8, by omega⟩) = (a00 + a11) * (b00 + b11) := by
    rw [hsnoc_last p0, boolToZ2_and,
        boolToZ2_mkAff_2 ⟨0, by omega⟩ ⟨3, by omega⟩ (by decide),
        boolToZ2_mkAff_2 ⟨4, by omega⟩ ⟨7, by omega⟩ (by decide)]
    rfl
  have hm2 : boolToZ2 (p2.evalWires x ⟨9, by omega⟩) = (a10 + a11) * b00 := by
    rw [hsnoc_last p1, boolToZ2_and,
        boolToZ2_mkAff_2 ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide),
        boolToZ2_mkAff_1 ⟨4, by omega⟩, hp1_in 2 _, hp1_in 3 _, hp1_in 4 _]; rfl
  have hm3 : boolToZ2 (p3.evalWires x ⟨10, by omega⟩) = a00 * (b01 + b11) := by
    rw [hsnoc_last p2, boolToZ2_and,
        boolToZ2_mkAff_1 ⟨0, by omega⟩,
        boolToZ2_mkAff_2 ⟨5, by omega⟩ ⟨7, by omega⟩ (by decide),
        hp2_in 0 _, hp2_in 5 _, hp2_in 7 _]; rfl
  have hm4 : boolToZ2 (p4.evalWires x ⟨11, by omega⟩) = a11 * (b00 + b10) := by
    rw [hsnoc_last p3, boolToZ2_and,
        boolToZ2_mkAff_1 ⟨3, by omega⟩,
        boolToZ2_mkAff_2 ⟨4, by omega⟩ ⟨6, by omega⟩ (by decide),
        hp3_in 3 _, hp3_in 4 _, hp3_in 6 _]; rfl
  have hm5 : boolToZ2 (p5.evalWires x ⟨12, by omega⟩) = (a00 + a01) * b11 := by
    rw [hsnoc_last p4, boolToZ2_and,
        boolToZ2_mkAff_2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide),
        boolToZ2_mkAff_1 ⟨7, by omega⟩, hp4_in 0 _, hp4_in 1 _, hp4_in 7 _]; rfl
  have hm6 : boolToZ2 (p6.evalWires x ⟨13, by omega⟩) = (a00 + a10) * (b00 + b01) := by
    rw [hsnoc_last p5, boolToZ2_and,
        boolToZ2_mkAff_2 ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide),
        boolToZ2_mkAff_2 ⟨4, by omega⟩ ⟨5, by omega⟩ (by decide),
        hp5_in 0 _, hp5_in 2 _, hp5_in 4 _, hp5_in 5 _]; rfl
  have hm7 : boolToZ2 (p7.evalWires x ⟨14, by omega⟩) = (a01 + a11) * (b10 + b11) := by
    rw [hsnoc_last p6, boolToZ2_and,
        boolToZ2_mkAff_2 ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide),
        boolToZ2_mkAff_2 ⟨6, by omega⟩ ⟨7, by omega⟩ (by decide),
        hp6_in 1 _, hp6_in 3 _, hp6_in 6 _, hp6_in 7 _]; rfl
  -- Transport `hm1..hm6` to `w := p7.evalWires x`:
  have hw8 : boolToZ2 (p7.evalWires x ⟨8, by omega⟩) = (a00 + a11) * (b00 + b11) := by
    rw [hsnoc_lt p6 _ 8 (by omega), hsnoc_lt p5 _ 8 (by omega), hsnoc_lt p4 _ 8 (by omega),
        hsnoc_lt p3 _ 8 (by omega), hsnoc_lt p2 _ 8 (by omega), hsnoc_lt p1 _ 8 (by omega), hm1]
  have hw9 : boolToZ2 (p7.evalWires x ⟨9, by omega⟩) = (a10 + a11) * b00 := by
    rw [hsnoc_lt p6 _ 9 (by omega), hsnoc_lt p5 _ 9 (by omega), hsnoc_lt p4 _ 9 (by omega),
        hsnoc_lt p3 _ 9 (by omega), hsnoc_lt p2 _ 9 (by omega), hm2]
  have hw10 : boolToZ2 (p7.evalWires x ⟨10, by omega⟩) = a00 * (b01 + b11) := by
    rw [hsnoc_lt p6 _ 10 (by omega), hsnoc_lt p5 _ 10 (by omega), hsnoc_lt p4 _ 10 (by omega),
        hsnoc_lt p3 _ 10 (by omega), hm3]
  have hw11 : boolToZ2 (p7.evalWires x ⟨11, by omega⟩) = a11 * (b00 + b10) := by
    rw [hsnoc_lt p6 _ 11 (by omega), hsnoc_lt p5 _ 11 (by omega), hsnoc_lt p4 _ 11 (by omega), hm4]
  have hw12 : boolToZ2 (p7.evalWires x ⟨12, by omega⟩) = (a00 + a01) * b11 := by
    rw [hsnoc_lt p6 _ 12 (by omega), hsnoc_lt p5 _ 12 (by omega), hm5]
  have hw13 : boolToZ2 (p7.evalWires x ⟨13, by omega⟩) = (a00 + a10) * (b00 + b01) := by
    rw [hsnoc_lt p6 _ 13 (by omega), hm6]
  have hw14 : boolToZ2 (p7.evalWires x ⟨14, by omega⟩) = (a01 + a11) * (b10 + b11) := hm7
  funext idx
  apply boolToZ2_injective
  have hf2 : ∀ (i j : ℕ) (hi : i < 2) (hj : j < 2),
      boolToZ2 (f2mm 2 x ⟨i * 2 + j, by omega⟩) =
        boolToZ2 (x ⟨i * 2 + 0, by omega⟩) * boolToZ2 (x ⟨4 + (0 * 2 + j), by omega⟩) +
        boolToZ2 (x ⟨i * 2 + 1, by omega⟩) * boolToZ2 (x ⟨4 + (1 * 2 + j), by omega⟩) := by
    intro i j hi hj
    unfold f2mm f2mmRect
    rw [dite_eq_left (by omega : 0 < 2)]
    dsimp only
    rw [foldl_xor_boolToZ2]
    change (0 : ZMod 2) + (List.map _ (List.finRange 2)).sum = _
    rw [zero_add, ← Fin.sum_univ_def, Fin.sum_univ_two]
    have hdiv : (i * 2 + j) / 2 = i := by omega
    have hmod : (i * 2 + j) % 2 = j := by omega
    simp only [boolToZ2_and, hdiv, hmod]; rfl
  fin_cases idx
  · change boolToZ2 ((mkAff [8, 11, 12, 14]).eval (p7.evalWires x)) = boolToZ2 (f2mm 2 x ⟨0 * 2 + 0, by omega⟩)
    rw [boolToZ2_mkAff_4 ⟨8, by omega⟩ ⟨11, by omega⟩ ⟨12, by omega⟩ ⟨14, by omega⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hw8, hw11, hw12, hw14, hf2 0 0 (by omega) (by omega)]
    change (a00 + a11) * (b00 + b11) + a11 * (b00 + b10) + (a00 + a01) * b11 + (a01 + a11) * (b10 + b11) =
      a00 * b00 + a01 * b10
    ring_nf; simp [z2_two_eq_zero]
  · change boolToZ2 ((mkAff [10, 12]).eval (p7.evalWires x)) = boolToZ2 (f2mm 2 x ⟨0 * 2 + 1, by omega⟩)
    rw [boolToZ2_mkAff_2 ⟨10, by omega⟩ ⟨12, by omega⟩ (by decide), hw10, hw12, hf2 0 1 (by omega) (by omega)]
    change a00 * (b01 + b11) + (a00 + a01) * b11 = a00 * b01 + a01 * b11
    ring_nf; simp [z2_two_eq_zero]
  · change boolToZ2 ((mkAff [9, 11]).eval (p7.evalWires x)) = boolToZ2 (f2mm 2 x ⟨1 * 2 + 0, by omega⟩)
    rw [boolToZ2_mkAff_2 ⟨9, by omega⟩ ⟨11, by omega⟩ (by decide), hw9, hw11, hf2 1 0 (by omega) (by omega)]
    change (a10 + a11) * b00 + a11 * (b00 + b10) = a10 * b00 + a11 * b10
    ring_nf; simp [z2_two_eq_zero]
  · change boolToZ2 ((mkAff [8, 9, 10, 13]).eval (p7.evalWires x)) = boolToZ2 (f2mm 2 x ⟨1 * 2 + 1, by omega⟩)
    rw [boolToZ2_mkAff_4 ⟨8, by omega⟩ ⟨9, by omega⟩ ⟨10, by omega⟩ ⟨13, by omega⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hw8, hw9, hw10, hw13, hf2 1 1 (by omega) (by omega)]
    change (a00 + a11) * (b00 + b11) + (a10 + a11) * b00 + a00 * (b01 + b11) + (a00 + a10) * (b00 + b01) =
      a10 * b01 + a11 * b11
    ring_nf; simp [z2_two_eq_zero]

/-- Exact count of nonzero rank-`≤ 1` binary `2 × 2` matrices is `9`. -/
lemma card_f2_mat2_rank_eq_one :
    open Classical in
    (Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) => M ≠ 0 ∧ M.rank ≤ 1).card = 9 := by
  classical
  -- A nonzero `2 × 2` matrix over `𝔽₂` has rank `≤ 1` iff its determinant `M 0 0 * M 1 1 + M 0 1 * M 1 0 = 0`:
  have hrk_iff : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2),
      M.rank ≤ 1 ↔ M 0 0 * M 1 1 + M 0 1 * M 1 0 = 0 := by
    intro M
    have hdet : M.det = M 0 0 * M 1 1 + M 0 1 * M 1 0 := by
      rw [Matrix.det_fin_two, z2_sub_eq_add]
    have hlt2 : M.rank ≤ 1 ↔ M.rank ≠ 2 := by
      have hle : M.rank ≤ 2 := by
        calc M.rank ≤ Module.finrank (ZMod 2) (Fin 2 → ZMod 2) := Submodule.finrank_le _
          _ = 2 := Module.finrank_fin_fun (ZMod 2)
      omega
    rw [hlt2, ← hdet]
    constructor
    · intro hne
      by_contra hdet_ne
      apply hne
      have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_ne
      have hinv := Matrix.isUnit_iff_isUnit_det M |>.mpr hunit
      rcases hinv with ⟨u, hu⟩
      have hsurj : Function.Surjective M.mulVecLin := by
        intro v
        refine ⟨(u⁻¹ : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ).1.mulVec v, ?_⟩
        change M.mulVec ((u⁻¹ : _).1.mulVec v) = v
        rw [Matrix.mulVec_mulVec, ← hu, Units.mul_inv, Matrix.one_mulVec]
      unfold Matrix.rank
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
    · intro hdet0 hrk2
      have hsurj : Function.Surjective M.mulVecLin := by
        rw [← LinearMap.range_eq_top]
        exact Submodule.eq_top_of_finrank_eq (by
          change M.rank = Module.finrank (ZMod 2) (Fin 2 → ZMod 2)
          rw [hrk2, Module.finrank_fin_fun])
      have hinj : Function.Injective M.mulVecLin :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj
      -- If `M.det = 0`, exhibit a nonzero kernel vector `v`!
      have hex_ker : ∃ v : Fin 2 → ZMod 2, v ≠ 0 ∧ M.mulVec v = 0 := by
        by_cases h0 : M 0 0 = 0 ∧ M 0 1 = 0
        · by_cases h1 : M 1 0 = 0 ∧ M 1 1 = 0
          · refine ⟨![1, 0], by decide, ?_⟩
            ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2, h1.1, h1.2]
          · refine ⟨![M 1 1, M 1 0], ?_, ?_⟩
            · intro hv; apply h1
              exact ⟨congrFun hv 1, congrFun hv 0⟩
            · ext i; fin_cases i
              · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2]
              · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring_nf; simp [z2_two_eq_zero]
        · refine ⟨![M 0 1, M 0 0], ?_, ?_⟩
          · intro hv; apply h0
            exact ⟨congrFun hv 1, congrFun hv 0⟩
          · ext i; fin_cases i
            · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring_nf; simp [z2_two_eq_zero]
            · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              rw [hdet] at hdet0
              calc M 1 0 * M 0 1 + M 1 1 * M 0 0 = M 0 0 * M 1 1 + M 0 1 * M 1 0 := by ring
                _ = 0 := hdet0
      rcases hex_ker with ⟨v, hv0, hMv⟩
      exact hv0 (hinj (by rw [show M.mulVecLin v = 0 from hMv, map_zero]))
  -- Now map `Matrix (Fin 2) (Fin 2) (ZMod 2)` bijectively onto `Fin 2 → Fin 2 → ZMod 2` and decide the cardinality `9`:
  have hEq : (Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) => M ≠ 0 ∧ M.rank ≤ 1).card =
      (Finset.univ.filter fun t : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 =>
        ¬ (t.1 = 0 ∧ t.2.1 = 0 ∧ t.2.2.1 = 0 ∧ t.2.2.2 = 0) ∧
        t.1 * t.2.2.2 + t.2.1 * t.2.2.1 = 0).card := by
    refine Finset.card_bij (fun M _ => (M 0 0, M 0 1, M 1 0, M 1 1)) ?_ ?_ ?_
    · intro M hM
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
      refine ⟨fun ⟨h00, h01, h10, h11⟩ => hM.1 ?_, (hrk_iff M).mp hM.2⟩
      ext i j; fin_cases i <;> fin_cases j <;> assumption
    · intro M₁ _ M₂ _ h
      simp only [Prod.mk.injEq] at h
      ext i j; fin_cases i <;> fin_cases j
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      let M : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![t.1, t.2.1; t.2.2.1, t.2.2.2]
      refine ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (hrk_iff M).mpr ht.2⟩, rfl⟩
      intro h0; apply ht.1
      exact ⟨congrFun (congrFun h0 0) 0, congrFun (congrFun h0 0) 1,
             congrFun (congrFun h0 1) 0, congrFun (congrFun h0 1) 1⟩
  rw [hEq]
  decide

/-- **Key 2×2 Block-Rank Obstruction:**
NO three rank-`≤ 2` quadratic forms `g₀, g₁, g₂` on `MMInput 2 2 2` can satisfy
`polarForm (mmQuad M₁) = polarForm g₀ + polarForm g₁` and
`polarForm (mmQuad M₂) = polarForm g₁ + polarForm g₂`
for ANY two distinct rank-1 binary `2 × 2` matrices `M₁, M₂` whose sum `M₁ + M₂` also has rank `1`! -/
lemma f2mm2_no_three_rk2_span_two_rank1
    (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (h1 : M₁.rank = 1) (h2 : M₂.rank = 1) (h12 : (M₁ + M₂).rank = 1)
    (g₀ g₁ g₂ : F2Fun (MMInput 2 2 2))
    (hg₀ : IsQuad g₀) (hg₁ : IsQuad g₁) (hg₂ : IsQuad g₂)
    (hrk₀ : quadRank hg₀ ≤ 2) (hrk₁ : quadRank hg₁ ≤ 2) (hrk₂ : quadRank hg₂ ≤ 2)
    (hB1 : polarForm (mmQuad_isQuad (k := 2) M₁) = polarForm hg₀ + polarForm hg₁)
    (hB2 : polarForm (mmQuad_isQuad (k := 2) M₂) = polarForm hg₁ + polarForm hg₂) :
    False := by
  set B₁ := polarForm (mmQuad_isQuad (k := 2) M₁) with hB₁_def
  set B₂ := polarForm (mmQuad_isQuad (k := 2) M₂) with hB₂_def
  set G₀ := polarForm hg₀ with hG₀_def
  set G₁ := polarForm hg₁ with hG₁_def
  set G₂ := polarForm hg₂ with hG₂_def
  -- Step 1: `range G₁ ≤ range B₁ ⊓ range B₂` because `finrank (range B₁) = 4` and `finrank (range G₀) + finrank (range G₁) ≤ 4`!
  have hrg_B1 : Module.finrank (ZMod 2) (LinearMap.range B₁) = 4 := by
    have h := mmQuad_quadRank_eq (k := 2) M₁; rw [h1] at h; exact h
  have hrg_B2 : Module.finrank (ZMod 2) (LinearMap.range B₂) = 4 := by
    have h := mmQuad_quadRank_eq (k := 2) M₂; rw [h2] at h; exact h
  have hrk₀' : Module.finrank (ZMod 2) (LinearMap.range G₀) ≤ 2 := hrk₀
  have hrk₁' : Module.finrank (ZMod 2) (LinearMap.range G₁) ≤ 2 := hrk₁
  have hrk₂' : Module.finrank (ZMod 2) (LinearMap.range G₂) ≤ 2 := hrk₂
  have hG1_le_B1 : LinearMap.range G₁ ≤ LinearMap.range B₁ := by
    have hle : LinearMap.range B₁ ≤ LinearMap.range G₀ ⊔ LinearMap.range G₁ := by
      rintro _ ⟨x, rfl⟩
      rw [hB1, LinearMap.add_apply]
      exact Submodule.add_mem_sup (LinearMap.mem_range_self G₀ x) (LinearMap.mem_range_self G₁ x)
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range G₀) (LinearMap.range G₁)
    have hEq : LinearMap.range B₁ = LinearMap.range G₀ ⊔ LinearMap.range G₁ :=
      Submodule.eq_of_le_of_finrank_le hle (by omega)
    rw [hEq]; exact le_sup_right
  have hG1_le_B2 : LinearMap.range G₁ ≤ LinearMap.range B₂ := by
    have hle : LinearMap.range B₂ ≤ LinearMap.range G₁ ⊔ LinearMap.range G₂ := by
      rintro _ ⟨x, rfl⟩
      rw [hB2, LinearMap.add_apply]
      exact Submodule.add_mem_sup (LinearMap.mem_range_self G₁ x) (LinearMap.mem_range_self G₂ x)
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range G₁) (LinearMap.range G₂)
    have hEq : LinearMap.range B₂ = LinearMap.range G₁ ⊔ LinearMap.range G₂ :=
      Submodule.eq_of_le_of_finrank_le hle (by omega)
    rw [hEq]; exact le_sup_left
  -- Step 2: `M₁ ≠ M₂` (since `(M₁ + M₂).rank = 1`), so either their column spaces OR their row spaces are distinct!
  have hne : M₁ ≠ M₂ := by
    intro heq; subst heq
    have h0 : M₁ + M₁ = 0 := by ext i j; exact z2_add_self (M₁ i j)
    rw [h0] at h12
    have hr0 : (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)).rank = 0 := by unfold Matrix.rank; simp
    omega
  -- Over `𝔽₂`, two 1-dimensional subspaces of `Fin 2 → ZMod 2` are equal iff they contain the same unique nonzero vector!
  -- If BOTH col spaces and row spaces of `M₁, M₂` were equal, then `M₁ = M₂`!
  have hdiff_col_or_row :
      LinearMap.range M₁.mulVecLin ≠ LinearMap.range M₂.mulVecLin ∨
      LinearMap.range M₁ᵀ.mulVecLin ≠ LinearMap.range M₂ᵀ.mulVecLin := by
    by_contra hboth; push Not at hboth
    rcases hboth with ⟨hcol, hrow⟩
    -- Pick unique nonzero vector `u ∈ range M₁.mulVecLin` and `v ∈ range M₁ᵀ.mulVecLin`:
    have hu_ex : ∃ u : Fin 2 → ZMod 2, u ≠ 0 ∧ LinearMap.range M₁.mulVecLin = Submodule.span (ZMod 2) {u} := by
      have hne_bot : LinearMap.range M₁.mulVecLin ≠ ⊥ := by
        intro hbot; have : M₁.rank = 0 := by unfold Matrix.rank; rw [hbot, finrank_bot]
        omega
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨u, huM, hu0⟩
      refine ⟨u, hu0, (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huM)) ?_).symm⟩
      rw [finrank_span_singleton hu0]; exact le_of_eq h1
    rcases hu_ex with ⟨u, hu0, hspan_u⟩
    -- For ANY matrix `M` with `range M.mulVecLin = span {u}`, every column `j` is `c_j • u` (i.e. `M i j = u i * c j`),
    -- and `range Mᵀ.mulVecLin = span {c}`! So `c` is uniquely determined as the unique nonzero vector in `range Mᵀ.mulVecLin`!
    have hfactor : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2),
        LinearMap.range M.mulVecLin = Submodule.span (ZMod 2) {u} →
        ∃ c : Fin 2 → ZMod 2, c ≠ 0 ∧ (∀ i j, M i j = u i * c j) ∧
          LinearMap.range Mᵀ.mulVecLin = Submodule.span (ZMod 2) {c} := by
      intro M hMcol
      have hcol_j : ∀ j : Fin 2, ∃ c : ZMod 2, ∀ i : Fin 2, M i j = c * u i := by
        intro j
        have hmem : M.mulVec (Pi.single j 1) ∈ Submodule.span (ZMod 2) {u} := by
          rw [← hMcol]; exact ⟨Pi.single j 1, rfl⟩
        rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
        refine ⟨c, fun i => ?_⟩
        have hi := congrFun hc i
        simpa [Matrix.mulVec_single] using hi.symm
      choose c hc using hcol_j
      have hc_ne : c ≠ 0 := by
        intro hc0
        have hM0 : M = 0 := by ext i j; rw [hc j i, hc0]; simp
        rw [hM0] at hMcol
        have hbot : LinearMap.range (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)).mulVecLin = ⊥ := by
          ext v; simp
        rw [hbot] at hMcol
        have hu_bot : u ∈ (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) :=
          hMcol ▸ Submodule.subset_span (Set.mem_singleton u)
        exact hu0 (by simpa using hu_bot)
      refine ⟨c, hc_ne, fun i j => by rw [hc j i, mul_comm], ?_⟩
      apply le_antisymm
      · rintro _ ⟨w, rfl⟩
        refine Submodule.mem_span_singleton.mpr ⟨∑ i : Fin 2, u i * w i, ?_⟩
        ext j
        change (∑ i : Fin 2, u i * w i) * c j = ∑ i : Fin 2, M i j * w i
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc j i]; ring
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        have hex_i : ∃ i₀ : Fin 2, u i₀ = 1 := by
          by_contra hall; push Not at hall; apply hu0; ext i
          rcases z2_eq_zero_or_one (u i) with h0 | h1; exact h0; exact absurd h1 (hall i)
        rcases hex_i with ⟨i₀, hi₀⟩
        refine ⟨Pi.single i₀ 1, ?_⟩
        ext j
        change Mᵀ.mulVec (Pi.single i₀ 1) j = c j
        simp [Matrix.mulVec_single, hc j i₀, hi₀]
    rcases hfactor M₁ hspan_u with ⟨c₁, hc₁0, hM₁_eq, hrow₁⟩
    rcases hfactor M₂ (hcol.symm.trans hspan_u) with ⟨c₂, hc₂0, hM₂_eq, hrow₂⟩
    have hc_eq : c₁ = c₂ := by
      have hmem : c₁ ∈ Submodule.span (ZMod 2) {c₂} := by
        rw [← hrow₂, ← hrow, hrow₁]; exact Submodule.subset_span (Set.mem_singleton c₁)
      rcases Submodule.mem_span_singleton.mp hmem with ⟨a, ha⟩
      rcases z2_eq_zero_or_one a with rfl | rfl
      · simp at ha; exact absurd ha.symm hc₁0
      · simpa using ha.symm
    apply hne; ext i j; rw [hM₁_eq i j, hM₂_eq i j, hc_eq]
  -- Step 3: Under `mmDualEquiv 2 2 2`, `range G₁` vanishes on EITHER all `(0, B)` OR all `(A, 0)`!
  -- Because `G₀ = B₁ + G₁`, `G₀` preserves BOTH `B₁`'s `A × B` and `B × A` blocks while killing one diagonal block,
  -- forcing `altRank G₀ ≥ 2 + 2 = 4 > 2`!
  let eD := mmDualEquiv 2 2 2
  have hB1_op : B₁ = eD.toLinearMap.comp (mmPolarOp (k := 2) M₁) :=
    (mmDualEquiv_comp_mmPolarOp (k := 2) M₁).symm
  have hB2_op : B₂ = eD.toLinearMap.comp (mmPolarOp (k := 2) M₂) :=
    (mmDualEquiv_comp_mmPolarOp (k := 2) M₂).symm
  have hG1_eval_in_inter : ∀ x : MMInput 2 2 2,
      eD.symm (G₁ x) ∈ LinearMap.range (mmPolarOp (k := 2) M₁) ⊓ LinearMap.range (mmPolarOp (k := 2) M₂) := by
    intro x
    have h1 : G₁ x ∈ LinearMap.range B₁ := hG1_le_B1 ⟨x, rfl⟩
    have h2 : G₁ x ∈ LinearMap.range B₂ := hG1_le_B2 ⟨x, rfl⟩
    rcases h1 with ⟨y₁, hy₁⟩
    rcases h2 with ⟨y₂, hy₂⟩
    rw [hB1_op, LinearMap.comp_apply] at hy₁
    rw [hB2_op, LinearMap.comp_apply] at hy₂
    refine ⟨⟨y₁, ?_⟩, ⟨y₂, ?_⟩⟩
    · rw [← hy₁]; exact (eD.symm_apply_apply _).symm
    · rw [← hy₂]; exact (eD.symm_apply_apply _).symm
  -- Helper: two distinct 1-dim subspaces of `Fin 2 → ZMod 2` intersect in `⊥`!
  have hinf_bot_of_ne : ∀ (S₁ S₂ : Submodule (ZMod 2) (Fin 2 → ZMod 2)),
      Module.finrank (ZMod 2) S₁ = 1 → Module.finrank (ZMod 2) S₂ = 1 → S₁ ≠ S₂ → S₁ ⊓ S₂ = ⊥ := by
    intro S₁ S₂ hs1 hs2 hneS
    by_contra hnb
    have hlt1 : Module.finrank (ZMod 2) ↥(S₁ ⊓ S₂) ≤ 1 := by
      calc Module.finrank (ZMod 2) ↥(S₁ ⊓ S₂) ≤ Module.finrank (ZMod 2) S₁ := Submodule.finrank_mono inf_le_left
        _ = 1 := hs1
    have hpos : 0 < Module.finrank (ZMod 2) ↥(S₁ ⊓ S₂) :=
      Nat.pos_of_ne_zero fun h0 => hnb (Submodule.finrank_eq_zero.mp h0)
    have heq1 : S₁ ⊓ S₂ = S₁ := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
    have heq2 : S₁ ⊓ S₂ = S₂ := Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
    exact hneS (heq1.symm.trans heq2)
  have hG₀_eq : G₀ = B₁ + G₁ := by
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    rw [hB1]; simp only [LinearMap.add_apply]
    calc G₀ x y = G₀ x y + (G₁ x y + G₁ x y) := by simp
      _ = (G₀ x y + G₁ x y) + G₁ x y := by rw [add_assoc]
  have hG1_symm : ∀ x y, G₁ x y = G₁ y x := fun x y => polarVal_symm _ x y
  -- Shared block restriction maps & exact ranks `2` of the two off-diagonal blocks of `B₁`:
  let inl : (Fin 2 → Fin 2 → ZMod 2) →ₗ[ZMod 2] MMInput 2 2 2 := LinearMap.inl (ZMod 2) _ _
  let inr : (Fin 2 → Fin 2 → ZMod 2) →ₗ[ZMod 2] MMInput 2 2 2 := LinearMap.inr (ZMod 2) _ _
  let resA : (MMInput 2 2 2 →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] ((Fin 2 → Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun φ => φ.comp inl, map_add' := fun _ _ => by ext; rfl, map_smul' := fun _ _ => by ext; rfl }
  let resB : (MMInput 2 2 2 →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] ((Fin 2 → Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun φ => φ.comp inr, map_add' := fun _ _ => by ext; rfl, map_smul' := fun _ _ => by ext; rfl }
  let kerB1_sub : Submodule (ZMod 2) (Fin 2 → Fin 2 → ZMod 2) :=
    { carrier := { B | ∀ r : Fin 2, M₁.mulVec (B r) = 0 }
      add_mem' := fun {B₁' B₂'} h1' h2' r => by simp [Pi.add_apply, Matrix.mulVec_add, h1' r, h2' r]
      zero_mem' := fun r => by change M₁.mulVec 0 = 0; exact Matrix.mulVec_zero _
      smul_mem' := fun c {B'} h' r => by simp [Pi.smul_apply, Matrix.mulVec_smul, h' r] }
  let kerA1_sub : Submodule (ZMod 2) (Fin 2 → Fin 2 → ZMod 2) :=
    { carrier := { A | ∀ r : Fin 2, M₁ᵀ.mulVec (fun i => A i r) = 0 }
      add_mem' := fun {A₁' A₂'} h1' h2' r => by
        have h : (fun i => (A₁' + A₂') i r) = (fun i => A₁' i r) + (fun i => A₂' i r) := rfl
        rw [h, Matrix.mulVec_add, h1' r, h2' r, add_zero]
      zero_mem' := fun r => by change M₁ᵀ.mulVec 0 = 0; exact Matrix.mulVec_zero _
      smul_mem' := fun c {A'} h' r => by
        have h : (fun i => (c • A') i r) = c • (fun i => A' i r) := rfl
        rw [h, Matrix.mulVec_smul, h' r, smul_zero] }
  have hdim_B1_inr : Module.finrank (ZMod 2) (LinearMap.range (resA.comp (B₁.comp inr))) = 2 := by
    have hker : LinearMap.ker (resA.comp (B₁.comp inr)) = kerB1_sub := by
      ext B
      simp only [LinearMap.mem_ker, kerB1_sub, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      constructor
      · intro h0 r; ext i
        let A : Fin 2 → Fin 2 → ZMod 2 := fun i' r' => if i' = i ∧ r' = r then 1 else 0
        have hA := LinearMap.congr_fun h0 A
        change B₁ (0, B) (A, 0) = 0 at hA
        rw [hB1_op, LinearMap.comp_apply] at hA
        change (∑ r' : Fin 2, ∑ i' : Fin 2, M₁.mulVec (B r') i' * A i' r') + 0 = 0 at hA
        rw [add_zero, Finset.sum_eq_single r] at hA
        · rw [Finset.sum_eq_single i] at hA
          · simpa [A] using hA
          · intro i' _ hi'; simp [A, hi']
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro r' _ hr'; exact Finset.sum_eq_zero fun i' _ => by simp [A, hr']
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · intro h0
        apply LinearMap.ext; intro A
        change B₁ (0, B) (A, 0) = 0
        rw [hB1_op, LinearMap.comp_apply]
        change (∑ r : Fin 2, ∑ i : Fin 2, M₁.mulVec (B r) i * A i r) +
               (∑ r : Fin 2, ∑ j : Fin 2, M₁ᵀ.mulVec (fun _ => 0) j * (0 : Fin 2 → Fin 2 → ZMod 2) r j) = 0
        simp [h0]
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker (resA.comp (B₁.comp inr))) = 2 := by
      rw [hker]
      let eK : ↥kerB1_sub ≃ₗ[ZMod 2] (Fin 2 → LinearMap.ker M₁.mulVecLin) :=
        { toFun := fun B r => ⟨B.1 r, B.2 r⟩
          invFun := fun f => ⟨fun r => (f r).1, fun r => (f r).2⟩
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [eK.finrank_eq, Module.finrank_pi_fintype]
      have hrn1 := LinearMap.finrank_range_add_finrank_ker M₁.mulVecLin
      rw [Module.finrank_fin_fun] at hrn1
      have hk1 : Module.finrank (ZMod 2) (LinearMap.ker M₁.mulVecLin) = 1 := by
        change M₁.rank + Module.finrank (ZMod 2) (LinearMap.ker M₁.mulVecLin) = 2 at hrn1; omega
      simp [hk1]
    have hrnB := LinearMap.finrank_range_add_finrank_ker (resA.comp (B₁.comp inr))
    have hdom : Module.finrank (ZMod 2) (Fin 2 → Fin 2 → ZMod 2) = 4 := by
      simp [Module.finrank_pi_fintype]
    rw [hker_dim, hdom] at hrnB; omega
  have hdim_B1_inl : Module.finrank (ZMod 2) (LinearMap.range (resB.comp (B₁.comp inl))) = 2 := by
    have hker : LinearMap.ker (resB.comp (B₁.comp inl)) = kerA1_sub := by
      ext A
      simp only [LinearMap.mem_ker, kerA1_sub, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      constructor
      · intro h0 r; ext j
        let B : Fin 2 → Fin 2 → ZMod 2 := fun r' j' => if r' = r ∧ j' = j then 1 else 0
        have hB := LinearMap.congr_fun h0 B
        change B₁ (A, 0) (0, B) = 0 at hB
        rw [hB1_op, LinearMap.comp_apply] at hB
        change (∑ r' : Fin 2, ∑ i' : Fin 2, M₁.mulVec (0 : Fin 2 → ZMod 2) i' * (0 : Fin 2 → Fin 2 → ZMod 2) i' r') +
               (∑ r' : Fin 2, ∑ j' : Fin 2, M₁ᵀ.mulVec (fun i => A i r') j' * B r' j') = 0 at hB
        have hzero_left : (∑ r' : Fin 2, ∑ i' : Fin 2,
            M₁.mulVec (0 : Fin 2 → ZMod 2) i' * (0 : Fin 2 → Fin 2 → ZMod 2) i' r') = 0 := by simp
        rw [hzero_left, zero_add, Finset.sum_eq_single r] at hB
        · rw [Finset.sum_eq_single j] at hB
          · simpa [B] using hB
          · intro j' _ hj'; simp [B, hj']
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro r' _ hr'; exact Finset.sum_eq_zero fun j' _ => by simp [B, hr']
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · intro h0
        apply LinearMap.ext; intro B
        change B₁ (A, 0) (0, B) = 0
        rw [hB1_op, LinearMap.comp_apply]
        change (∑ r : Fin 2, ∑ i : Fin 2, M₁.mulVec 0 i * (0 : Fin 2 → Fin 2 → ZMod 2) i r) +
               (∑ r : Fin 2, ∑ j : Fin 2, M₁ᵀ.mulVec (fun i => A i r) j * B r j) = 0
        simp [h0]
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker (resB.comp (B₁.comp inl))) = 2 := by
      rw [hker]
      let eK : ↥kerA1_sub ≃ₗ[ZMod 2] (Fin 2 → LinearMap.ker M₁ᵀ.mulVecLin) :=
        { toFun := fun A r => ⟨fun i => A.1 i r, A.2 r⟩
          invFun := fun f => ⟨fun i r => (f r).1 i, fun r => (f r).2⟩
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [eK.finrank_eq, Module.finrank_pi_fintype]
      have hrn1 := LinearMap.finrank_range_add_finrank_ker M₁ᵀ.mulVecLin
      rw [Module.finrank_fin_fun] at hrn1
      have ht1 : M₁ᵀ.rank = 1 := by rw [Matrix.rank_transpose]; exact h1
      have hk1 : Module.finrank (ZMod 2) (LinearMap.ker M₁ᵀ.mulVecLin) = 1 := by
        change M₁ᵀ.rank + Module.finrank (ZMod 2) (LinearMap.ker M₁ᵀ.mulVecLin) = 2 at hrn1; omega
      simp [hk1]
    have hrnB := LinearMap.finrank_range_add_finrank_ker (resB.comp (B₁.comp inl))
    have hdom : Module.finrank (ZMod 2) (Fin 2 → Fin 2 → ZMod 2) = 4 := by
      simp [Module.finrank_pi_fintype]
    rw [hker_dim, hdom] at hrnB; omega
  -- Case split on distinct column space vs distinct row space:
  rcases hdiff_col_or_row with hcol_ne | hrow_ne
  · -- Column spaces of `M₁, M₂` are distinct ⇒ `eD.symm (G₁ x)` has `.1 = 0`, so `∀ x A, G₁ x (A, 0) = 0`!
    have hcol_inf : LinearMap.range M₁.mulVecLin ⊓ LinearMap.range M₂.mulVecLin = ⊥ :=
      hinf_bot_of_ne _ _ h1 h2 hcol_ne
    have hG1_A0 : ∀ (x : MMInput 2 2 2) (A : Fin 2 → Fin 2 → ZMod 2), G₁ x (A, 0) = 0 := by
      intro x A
      rcases hG1_eval_in_inter x with ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
      have hf1 : (eD.symm (G₁ x)).1 = 0 := by
        funext i r
        have hmem1 : (fun i' => (eD.symm (G₁ x)).1 i' r) ∈ LinearMap.range M₁.mulVecLin := by
          rw [← hy₁]; exact ⟨y₁.2 r, rfl⟩
        have hmem2 : (fun i' => (eD.symm (G₁ x)).1 i' r) ∈ LinearMap.range M₂.mulVecLin := by
          rw [← hy₂]; exact ⟨y₂.2 r, rfl⟩
        have hbot : (fun i' => (eD.symm (G₁ x)).1 i' r) ∈ (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) :=
          hcol_inf ▸ ⟨hmem1, hmem2⟩
        exact congrFun (by simpa using hbot) i
      have hval : G₁ x (A, 0) = eD (eD.symm (G₁ x)) (A, 0) := by rw [eD.apply_symm_apply]
      rw [hval]
      change (∑ r : Fin 2, ∑ i : Fin 2, (eD.symm (G₁ x)).1 i r * A i r) +
             (∑ r : Fin 2, ∑ j : Fin 2, (eD.symm (G₁ x)).2 r j * (0 : Fin 2 → Fin 2 → ZMod 2) r j) = 0
      rw [hf1]; simp
    have hresA_G₀_inl : resA.comp (G₀.comp inl) = 0 := by
      apply LinearMap.ext; intro A₁; apply LinearMap.ext; intro A₂
      change G₀ (A₁, 0) (A₂, 0) = 0
      rw [hG₀_eq, LinearMap.add_apply, LinearMap.add_apply, hG1_A0 (A₁, 0) A₂, add_zero]
      change polarVal (mmQuad (k := 2) M₁) (A₁, 0) (A₂, 0) = 0
      rw [mmQuad_polarVal]; simp
    have hresB_G₀_inl : resB.comp (G₀.comp inl) = resB.comp (B₁.comp inl) := by
      apply LinearMap.ext; intro A; apply LinearMap.ext; intro B
      change G₀ (A, 0) (0, B) = B₁ (A, 0) (0, B)
      rw [hG₀_eq, LinearMap.add_apply, LinearMap.add_apply, hG1_symm (A, 0) (0, B), hG1_A0 (0, B) A, add_zero]
    have hresA_G₀_inr : resA.comp (G₀.comp inr) = resA.comp (B₁.comp inr) := by
      apply LinearMap.ext; intro B; apply LinearMap.ext; intro A
      change G₀ (0, B) (A, 0) = B₁ (0, B) (A, 0)
      rw [hG₀_eq, LinearMap.add_apply, LinearMap.add_apply, hG1_A0 (0, B) A, add_zero]
    have hrn := finrank_map_add_finrank_inf_ker (LinearMap.range G₀) resA
    have h1_ge : 2 ≤ Module.finrank (ZMod 2) ((LinearMap.range G₀).map resA) := by
      have hle : LinearMap.range (resA.comp (B₁.comp inr)) ≤ (LinearMap.range G₀).map resA := by
        rw [← hresA_G₀_inr]; rintro _ ⟨B, rfl⟩; exact ⟨G₀ (inr B), ⟨inr B, rfl⟩, rfl⟩
      exact le_trans (le_of_eq hdim_B1_inr.symm) (Submodule.finrank_mono hle)
    have h2_ge : 2 ≤ Module.finrank (ZMod 2) ↥(LinearMap.range G₀ ⊓ LinearMap.ker resA) := by
      have hle : LinearMap.range (G₀.comp inl) ≤ LinearMap.range G₀ ⊓ LinearMap.ker resA := by
        rintro _ ⟨A, rfl⟩; exact ⟨⟨inl A, rfl⟩, LinearMap.congr_fun hresA_G₀_inl A⟩
      have hdim_inl : 2 ≤ Module.finrank (ZMod 2) (LinearMap.range (G₀.comp inl)) := by
        have hmap_le : LinearMap.range (resB.comp (B₁.comp inl)) ≤ (LinearMap.range (G₀.comp inl)).map resB := by
          rw [← hresB_G₀_inl]; rintro _ ⟨A, rfl⟩; exact ⟨G₀ (inl A), ⟨A, rfl⟩, rfl⟩
        calc 2 = Module.finrank (ZMod 2) (LinearMap.range (resB.comp (B₁.comp inl))) := hdim_B1_inl.symm
          _ ≤ Module.finrank (ZMod 2) ((LinearMap.range (G₀.comp inl)).map resB) := Submodule.finrank_mono hmap_le
          _ ≤ Module.finrank (ZMod 2) (LinearMap.range (G₀.comp inl)) := by
              have h := finrank_map_add_finrank_inf_ker (LinearMap.range (G₀.comp inl)) resB; omega
      exact le_trans hdim_inl (Submodule.finrank_mono hle)
    omega
  · -- Symmetric Case B: Row spaces of `M₁, M₂` are distinct ⇒ `eD.symm (G₁ x)` has `.2 = 0`, so `∀ x B, G₁ x (0, B) = 0`!
    have hrow_inf : LinearMap.range M₁ᵀ.mulVecLin ⊓ LinearMap.range M₂ᵀ.mulVecLin = ⊥ :=
      hinf_bot_of_ne _ _
        (by change M₁ᵀ.rank = 1; rw [Matrix.rank_transpose]; exact h1)
        (by change M₂ᵀ.rank = 1; rw [Matrix.rank_transpose]; exact h2) hrow_ne
    have hG1_B0 : ∀ (x : MMInput 2 2 2) (B : Fin 2 → Fin 2 → ZMod 2), G₁ x (0, B) = 0 := by
      intro x B
      rcases hG1_eval_in_inter x with ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
      have hf2 : (eD.symm (G₁ x)).2 = 0 := by
        funext r j
        have hmem1 : (eD.symm (G₁ x)).2 r ∈ LinearMap.range M₁ᵀ.mulVecLin := by
          rw [← hy₁]; exact ⟨fun i => y₁.1 i r, rfl⟩
        have hmem2 : (eD.symm (G₁ x)).2 r ∈ LinearMap.range M₂ᵀ.mulVecLin := by
          rw [← hy₂]; exact ⟨fun i => y₂.1 i r, rfl⟩
        have hbot : (eD.symm (G₁ x)).2 r ∈ (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) :=
          hrow_inf ▸ ⟨hmem1, hmem2⟩
        exact congrFun (by simpa using hbot) j
      have hval : G₁ x (0, B) = eD (eD.symm (G₁ x)) (0, B) := by rw [eD.apply_symm_apply]
      rw [hval]
      change (∑ r : Fin 2, ∑ i : Fin 2, (eD.symm (G₁ x)).1 i r * (0 : Fin 2 → Fin 2 → ZMod 2) i r) +
             (∑ r : Fin 2, ∑ j : Fin 2, (eD.symm (G₁ x)).2 r j * B r j) = 0
      rw [hf2]; simp
    have hresB_G₀_inr : resB.comp (G₀.comp inr) = 0 := by
      apply LinearMap.ext; intro B₁'; apply LinearMap.ext; intro B₂'
      change G₀ (0, B₁') (0, B₂') = 0
      rw [hG₀_eq, LinearMap.add_apply, LinearMap.add_apply, hG1_B0 (0, B₁') B₂', add_zero]
      change polarVal (mmQuad (k := 2) M₁) (0, B₁') (0, B₂') = 0
      rw [mmQuad_polarVal]; simp
    have hresA_G₀_inr : resA.comp (G₀.comp inr) = resA.comp (B₁.comp inr) := by
      apply LinearMap.ext; intro B; apply LinearMap.ext; intro A
      change G₀ (0, B) (A, 0) = B₁ (0, B) (A, 0)
      rw [hG₀_eq, LinearMap.add_apply, LinearMap.add_apply, hG1_symm (0, B) (A, 0), hG1_B0 (A, 0) B, add_zero]
    have hresB_G₀_inl : resB.comp (G₀.comp inl) = resB.comp (B₁.comp inl) := by
      apply LinearMap.ext; intro A; apply LinearMap.ext; intro B
      change G₀ (A, 0) (0, B) = B₁ (A, 0) (0, B)
      rw [hG₀_eq, LinearMap.add_apply, LinearMap.add_apply, hG1_B0 (A, 0) B, add_zero]
    have hrn := finrank_map_add_finrank_inf_ker (LinearMap.range G₀) resB
    have h1_ge : 2 ≤ Module.finrank (ZMod 2) ((LinearMap.range G₀).map resB) := by
      have hle : LinearMap.range (resB.comp (B₁.comp inl)) ≤ (LinearMap.range G₀).map resB := by
        rw [← hresB_G₀_inl]; rintro _ ⟨A, rfl⟩; exact ⟨G₀ (inl A), ⟨inl A, rfl⟩, rfl⟩
      exact le_trans (le_of_eq hdim_B1_inl.symm) (Submodule.finrank_mono hle)
    have h2_ge : 2 ≤ Module.finrank (ZMod 2) ↥(LinearMap.range G₀ ⊓ LinearMap.ker resB) := by
      have hle : LinearMap.range (G₀.comp inr) ≤ LinearMap.range G₀ ⊓ LinearMap.ker resB := by
        rintro _ ⟨B, rfl⟩; exact ⟨⟨inr B, rfl⟩, LinearMap.congr_fun hresB_G₀_inr B⟩
      have hdim_inr : 2 ≤ Module.finrank (ZMod 2) (LinearMap.range (G₀.comp inr)) := by
        have hmap_le : LinearMap.range (resA.comp (B₁.comp inr)) ≤ (LinearMap.range (G₀.comp inr)).map resA := by
          rw [← hresA_G₀_inr]; rintro _ ⟨B, rfl⟩; exact ⟨G₀ (inr B), ⟨B, rfl⟩, rfl⟩
        calc 2 = Module.finrank (ZMod 2) (LinearMap.range (resA.comp (B₁.comp inr))) := hdim_B1_inr.symm
          _ ≤ Module.finrank (ZMod 2) ((LinearMap.range (G₀.comp inr)).map resA) := Submodule.finrank_mono hmap_le
          _ ≤ Module.finrank (ZMod 2) (LinearMap.range (G₀.comp inr)) := by
              have h := finrank_map_add_finrank_inf_ker (LinearMap.range (G₀.comp inr)) resA; omega
      exact le_trans hdim_inr (Submodule.finrank_mono hle)
    omega

/-- **Track 2C HEADLINE — Exact `MC_{deg ≤ 2}(F2MM_2) = 7` (`mc_f2mm2_deg2_ge_7`):**
NO arbitrary-depth non-bilinear `deg ≤ 2` circuit with `≤ 6` `AND` gates can compute `F2MM_2`!
Combined with Strassen (`mc_f2mm2_le_7`), this establishes **EXACT `MC_{deg ≤ 2}(F2MM_2) = 7`**
with ZERO SAT solvers and ZERO brute-force circuit search! -/
theorem mc_f2mm2_deg2_ge_7
    (C : MCCircuit (2 * 2 + 2 * 2) (2 * 2)) (hC : C.computes (f2mm 2))
    (hdeg2 : IsDeg2Program C.prog) :
    7 ≤ C.mcSize := by
  classical
  by_contra hlt; push Not at hlt
  have hm_le : C.mcSize ≤ 6 := by omega
  rcases circuit_deg2_to_f2mm_linMap (n := 2) (by omega) C hC hdeg2 with
    ⟨φ, q, hq, hrk, hφ_inj, hφ_aff, hwt_ge⟩
  -- Pad `φ` and `q` to length `6`:
  let pad : (Fin C.mcSize → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2) :=
    { toFun := fun v i => if h : i.1 < C.mcSize then v ⟨i.1, h⟩ else 0
      map_add' := fun v₁ v₂ => by
        ext i
        change (if h : i.1 < C.mcSize then (v₁ + v₂) ⟨i.1, h⟩ else 0) =
          (if h : i.1 < C.mcSize then v₁ ⟨i.1, h⟩ else 0) + (if h : i.1 < C.mcSize then v₂ ⟨i.1, h⟩ else 0)
        by_cases h : i.1 < C.mcSize <;> simp [h]
      map_smul' := fun c v => by
        ext i
        change (if h : i.1 < C.mcSize then (c • v) ⟨i.1, h⟩ else 0) =
          c • (if h : i.1 < C.mcSize then v ⟨i.1, h⟩ else 0)
        by_cases h : i.1 < C.mcSize <;> simp [h] }
  let ψ : Matrix (Fin 2) (Fin 2) (ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2) := pad.comp φ
  let g : Fin 6 → F2Fun (MMInput 2 2 2) := fun i => if h : i.1 < C.mcSize then q ⟨i.1, h⟩ else 0
  have hg : ∀ i, IsQuad (g i) := fun i => by
    dsimp only [g]; split_ifs with h; exact hq ⟨i.1, h⟩; exact isQuad_zero
  have hgrk : ∀ i, quadRank (hg i) ≤ 2 := fun i => by
    by_cases h : i.1 < C.mcSize
    · have hEq : g i = q ⟨i.1, h⟩ := by simp [g, h]
      rw [quadRank_congr (hg i) (hq ⟨i.1, h⟩) hEq]; exact hrk ⟨i.1, h⟩
    · have hEq : g i = 0 := by simp [g, h]
      have h0 : polarForm (hg i) = 0 := by
        apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
        change polarVal (g i) a b = 0; rw [hEq]; simp [polarVal]
      rw [quadRank, (altRank_eq_zero_iff _).mpr h0]; omega
  have hpad_inj : Function.Injective pad := by
    intro v₁ v₂ h
    ext i
    have hi := congrFun h ⟨i.1, by omega⟩
    simpa [pad, i.isLt] using hi
  have hψ_inj : Function.Injective ψ := hpad_inj.comp hφ_inj
  have hψ_wt : ∀ M, hammingWeight (ψ M) = hammingWeight (φ M) := by
    intro M; unfold hammingWeight
    refine Finset.card_bij (fun i hi => ⟨i.1, by
      have hne := (Finset.mem_filter.mp hi).2
      by_contra hge; simp [ψ, pad, hge] at hne⟩) ?_ ?_ ?_
    · intro i hi
      have hne := (Finset.mem_filter.mp hi).2
      have hlt' : i.1 < C.mcSize := by by_contra hge; simp [ψ, pad, hge] at hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [ψ, pad, hlt'] using hne
    · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val (n := C.mcSize)) h)
    · intro j hj
      refine ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simpa [ψ, pad, j.isLt] using (Finset.mem_filter.mp hj).2
  have hψ_aff : ∀ M, mmQuad (k := 2) M + ∑ i : Fin 6, ψ M i • g i ∈ affineSubspace (MMInput 2 2 2) := by
    intro M
    have hsum_eq : ∑ i : Fin 6, ψ M i • g i = ∑ t : Fin C.mcSize, φ M t • q t := by
      have hfilt : ∑ i : Fin 6, ψ M i • g i =
          ∑ i ∈ (Finset.univ.filter fun i : Fin 6 => i.1 < C.mcSize), ψ M i • g i := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hni => ?_
        have hnot : ¬ i.1 < C.mcSize := by simpa using hni
        simp [ψ, pad, g, hnot]
      rw [hfilt]
      refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val (n := C.mcSize)) h)
      · intro t _; exact ⟨⟨t.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, rfl⟩
      · intro i hi
        have hlt' : i.1 < C.mcSize := (Finset.mem_filter.mp hi).2
        simp [ψ, pad, g, hlt']
    rw [hsum_eq]; exact hφ_aff M
  -- Dual code `D := f2Orth (LinearMap.range ψ)` has dimension `6 - 4 = 2`!
  let Ccode := LinearMap.range ψ
  have hCcode_dim : Module.finrank (ZMod 2) Ccode = 4 := by
    rw [(LinearEquiv.ofInjective ψ hψ_inj).symm.finrank_eq]
    simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
  let D := f2Orth Ccode
  have hD_dim : Module.finrank (ZMod 2) D = 2 := by
    have := finrank_f2Orth Ccode
    dsimp only [D]
    omega
  let bD := Module.finBasisOfFinrankEq (ZMod 2) ↥D hD_dim
  let h₁ : Fin 6 → ZMod 2 := (bD 0).1
  let h₂ : Fin 6 → ZMod 2 := (bD 1).1
  -- Exact membership: `v ∈ Ccode ↔ (∑ i, h₁ i * v i = 0) ∧ (∑ i, h₂ i * v i = 0)`!
  have hmem_C : ∀ v : Fin 6 → ZMod 2,
      (∑ i : Fin 6, h₁ i * v i = 0) ∧ (∑ i : Fin 6, h₂ i * v i = 0) → v ∈ Ccode := by
    -- `Ccode ≤ f2Orth D`, and both have `finrank = 4`, so `Ccode = f2Orth D`!
    have hle : Ccode ≤ f2Orth D := by
      intro v hv d hd
      have h0 := hd v hv
      simpa [mul_comm] using h0
    have hdim_OD : Module.finrank (ZMod 2) (f2Orth D) = 4 := by
      have := finrank_f2Orth D; omega
    have hEq_OD : Ccode = f2Orth D := Submodule.eq_of_le_of_finrank_le hle (by omega)
    intro v ⟨hv1, hv2⟩
    rw [hEq_OD]
    intro d hd
    have hdecomp : (⟨d, hd⟩ : ↥D) = bD.repr ⟨d, hd⟩ 0 • bD 0 + bD.repr ⟨d, hd⟩ 1 • bD 1 := by
      have h := (bD.sum_repr ⟨d, hd⟩).symm
      rw [Fin.sum_univ_two] at h; exact h
    have hd_eq : d = bD.repr ⟨d, hd⟩ 0 • h₁ + bD.repr ⟨d, hd⟩ 1 • h₂ := congrArg Subtype.val hdecomp
    rw [hd_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, hv1, hv2, mul_zero, add_zero]
  -- Partition `Fin 6` by `(h₁ i, h₂ i)`:
  let S10 := Finset.univ.filter fun i : Fin 6 => h₁ i = 1 ∧ h₂ i = 0
  let S01 := Finset.univ.filter fun i : Fin 6 => h₁ i = 0 ∧ h₂ i = 1
  let S11 := Finset.univ.filter fun i : Fin 6 => h₁ i = 1 ∧ h₂ i = 1
  -- No index has `h₁ i = 0 ∧ h₂ i = 0` (otherwise `Pi.single i 1 ∈ Ccode` has weight 1!):
  have hno00 : ∀ i : Fin 6, ¬ (h₁ i = 0 ∧ h₂ i = 0) := by
    intro i ⟨hi1, hi2⟩
    have hv_mem : Pi.single i (1 : ZMod 2) ∈ Ccode := by
      apply hmem_C
      constructor
      · rw [Finset.sum_eq_single i]
        · simp [hi1]
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [Finset.sum_eq_single i]
        · simp [hi2]
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ i) h
    rcases hv_mem with ⟨M, hM⟩
    have hM_ne : M ≠ 0 := by
      intro h0; rw [h0, map_zero] at hM
      have := congrFun hM i; simp at this
    have hwt1 : hammingWeight (ψ M) = 1 := by
      rw [hM]; unfold hammingWeight
      have hfilt : (Finset.univ.filter fun j : Fin 6 => (Pi.single i (1 : ZMod 2) : Fin 6 → ZMod 2) j ≠ 0) = {i} := by
        ext j; simp [Pi.single_apply]
      rw [hfilt, Finset.card_singleton]
    have hrk_pos := matrix_rank_pos_of_ne_zero hM_ne
    have hle1 := hwt_ge M
    rw [← hψ_wt M, hwt1] at hle1
    omega
  have hpart_sum : S10.card + S01.card + S11.card = 6 := by
    have hdisj1 : Disjoint S10 S01 := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1.1] at h2; exact absurd h2.1 (by decide)
    have hdisj2 : Disjoint (S10 ∪ S01) S11 := by
      rw [Finset.disjoint_left]; intro i hi h11
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S10, S01, S11] at hi h11
      rcases hi with ⟨_, h0⟩ | ⟨h0, _⟩
      · rw [h0] at h11; exact absurd h11.2 (by decide)
      · rw [h0] at h11; exact absurd h11.1 (by decide)
    have hunion : (S10 ∪ S01) ∪ S11 = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S10, S01, S11]
      rcases z2_eq_zero_or_one (h₁ i) with h1' | h1' <;>
      rcases z2_eq_zero_or_one (h₂ i) with h2' | h2'
      · exact absurd ⟨h1', h2'⟩ (hno00 i)
      · exact Or.inl (Or.inr ⟨h1', h2'⟩)
      · exact Or.inl (Or.inl ⟨h1', h2'⟩)
      · exact Or.inr ⟨h1', h2'⟩
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  -- Either one of `S10, S01, S11` has size `≥ 3`, OR `(S10.card, S01.card, S11.card) = (2, 2, 2)`!
  -- Rule out `(2, 2, 2)` because it produces `1 + 1 + 1 + 8 = 11 > 9` distinct weight-`≤ 3` nonzero codewords!
  have hge3 : 3 ≤ S10.card ∨ 3 ≤ S01.card ∨ 3 ≤ S11.card := by
    by_contra hlt3; push Not at hlt3
    have h222 : S10.card = 2 ∧ S01.card = 2 ∧ S11.card = 2 := by omega
    -- All `3 + 8 = 11` codewords of weight 2 (3 pairs) and weight 3 (8 triples) lie in `Ccode`:
    let W23 := Finset.univ.filter fun v : Fin 6 → ZMod 2 => v ∈ Ccode ∧ v ≠ 0 ∧ hammingWeight v ≤ 3
    have hW23_le_9 : W23.card ≤ 9 := by
      rw [← card_f2_mat2_rank_eq_one]
      have hcard_eq : W23.card ≤ (Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) =>
          M ≠ 0 ∧ M.rank ≤ 1).card := by
        refine Finset.card_le_card_of_injOn (fun v => if h : v ∈ Ccode then h.choose else 0) ?_ ?_
        · intro v hv
          simp only [Finset.mem_coe, W23, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          have hC' : v ∈ Ccode := hv.1
          simp only [hC', ↓reduceDIte]
          have hψM : ψ hC'.choose = v := hC'.choose_spec
          have hMne : hC'.choose ≠ 0 := by
            intro h0; rw [h0, map_zero] at hψM; exact hv.2.1 hψM.symm
          have hwt := hwt_ge hC'.choose
          rw [← hψ_wt, hψM] at hwt
          exact ⟨hMne, by omega⟩
        · intro v₁ hv₁ v₂ hv₂ hEq
          have h1 : v₁ ∈ Ccode := (Finset.mem_filter.mp hv₁).2.1
          have h2 : v₂ ∈ Ccode := (Finset.mem_filter.mp hv₂).2.1
          simp only [h1, h2, ↓reduceDIte] at hEq
          rw [← h1.choose_spec, ← h2.choose_spec, hEq]
      exact hcard_eq
    -- Extract the 2 elements of each bucket:
    rcases Finset.card_eq_two.mp h222.1 with ⟨a₁, a₂, ha_ne, hS10⟩
    rcases Finset.card_eq_two.mp h222.2.1 with ⟨b₁, b₂, hb_ne, hS01⟩
    rcases Finset.card_eq_two.mp h222.2.2 with ⟨c₁, c₂, hc_ne, hS11⟩
    have ha1 : h₁ a₁ = 1 ∧ h₂ a₁ = 0 :=
      (Finset.mem_filter.mp (show a₁ ∈ S10 by rw [hS10]; exact Finset.mem_insert_self a₁ {a₂})).2
    have ha2 : h₁ a₂ = 1 ∧ h₂ a₂ = 0 :=
      (Finset.mem_filter.mp (show a₂ ∈ S10 by rw [hS10]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))).2
    have hb1 : h₁ b₁ = 0 ∧ h₂ b₁ = 1 :=
      (Finset.mem_filter.mp (show b₁ ∈ S01 by rw [hS01]; exact Finset.mem_insert_self b₁ {b₂})).2
    have hb2 : h₁ b₂ = 0 ∧ h₂ b₂ = 1 :=
      (Finset.mem_filter.mp (show b₂ ∈ S01 by rw [hS01]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂))).2
    have hc1 : h₁ c₁ = 1 ∧ h₂ c₁ = 1 :=
      (Finset.mem_filter.mp (show c₁ ∈ S11 by rw [hS11]; exact Finset.mem_insert_self c₁ {c₂})).2
    have hc2 : h₁ c₂ = 1 ∧ h₂ c₂ = 1 :=
      (Finset.mem_filter.mp (show c₂ ∈ S11 by rw [hS11]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂))).2
    -- Build the 11 distinct weight-2 / weight-3 codewords in `W23`:
    let p_a : Fin 6 → ZMod 2 := Pi.single a₁ 1 + Pi.single a₂ 1
    let p_b : Fin 6 → ZMod 2 := Pi.single b₁ 1 + Pi.single b₂ 1
    let p_c : Fin 6 → ZMod 2 := Pi.single c₁ 1 + Pi.single c₂ 1
    let tri : Fin 6 → Fin 6 → Fin 6 → (Fin 6 → ZMod 2) :=
      fun x y z => Pi.single x 1 + Pi.single y 1 + Pi.single z 1
    have hpair_mem : ∀ x y : Fin 6, x ≠ y → h₁ x = h₁ y → h₂ x = h₂ y →
        Pi.single x (1 : ZMod 2) + Pi.single y 1 ∈ W23 := by
      intro x y hxy h1eq h2eq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_C _ ⟨?_, ?_⟩, ?_, ?_⟩
      · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        have h1 : ∀ u : Fin 6, ∑ i : Fin 6, h₁ i * (Pi.single u (1 : ZMod 2) : Fin 6 → ZMod 2) i = h₁ u := fun u => by
          rw [Finset.sum_eq_single u]; simp; intro j _ hj; simp [hj]; intro h; exact absurd (Finset.mem_univ u) h
        rw [h1 x, h1 y, h1eq, z2_add_self]
      · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        have h2 : ∀ u : Fin 6, ∑ i : Fin 6, h₂ i * (Pi.single u (1 : ZMod 2) : Fin 6 → ZMod 2) i = h₂ u := fun u => by
          rw [Finset.sum_eq_single u]; simp; intro j _ hj; simp [hj]; intro h; exact absurd (Finset.mem_univ u) h
        rw [h2 x, h2 y, h2eq, z2_add_self]
      · intro h0; have := congrFun h0 x; simp [hxy] at this
      · have hle := hammingWeight_add_le (Pi.single x (1 : ZMod 2)) (Pi.single y 1)
        have hw1 : ∀ u : Fin 6, hammingWeight (Pi.single u (1 : ZMod 2)) = 1 := fun u => by
          unfold hammingWeight
          have hf : (Finset.univ.filter fun j : Fin 6 => (Pi.single u (1 : ZMod 2) : Fin 6 → ZMod 2) j ≠ 0) = {u} := by
            ext j; simp [Pi.single_apply]
          rw [hf, Finset.card_singleton]
        rw [hw1 x, hw1 y] at hle; omega
    have htri_mem : ∀ x ∈ S10, ∀ y ∈ S01, ∀ z ∈ S11, tri x y z ∈ W23 := by
      intro x hx y hy z hz
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have hz' := (Finset.mem_filter.mp hz).2
      have hxy : x ≠ y := fun h => by rw [h] at hx'; rw [hx'.1] at hy'; exact absurd hy'.1 (by decide)
      have hxz : x ≠ z := fun h => by rw [h] at hx'; rw [hx'.2] at hz'; exact absurd hz'.2 (by decide)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_C _ ⟨?_, ?_⟩, ?_, ?_⟩
      · simp only [tri, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        have h1 : ∀ u : Fin 6, ∑ i : Fin 6, h₁ i * (Pi.single u (1 : ZMod 2) : Fin 6 → ZMod 2) i = h₁ u := fun u => by
          rw [Finset.sum_eq_single u]; simp; intro j _ hj; simp [hj]; intro h; exact absurd (Finset.mem_univ u) h
        rw [h1 x, h1 y, h1 z, hx'.1, hy'.1, hz'.1]; decide
      · simp only [tri, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        have h2 : ∀ u : Fin 6, ∑ i : Fin 6, h₂ i * (Pi.single u (1 : ZMod 2) : Fin 6 → ZMod 2) i = h₂ u := fun u => by
          rw [Finset.sum_eq_single u]; simp; intro j _ hj; simp [hj]; intro h; exact absurd (Finset.mem_univ u) h
        rw [h2 x, h2 y, h2 z, hx'.2, hy'.2, hz'.2]; decide
      · intro h0; have := congrFun h0 x; simp [tri, hxy, hxz] at this
      · have hle1 := hammingWeight_add_le (Pi.single x (1 : ZMod 2) + Pi.single y 1) (Pi.single z 1)
        have hle2 := hammingWeight_add_le (Pi.single x (1 : ZMod 2)) (Pi.single y 1)
        have hw1 : ∀ u : Fin 6, hammingWeight (Pi.single u (1 : ZMod 2)) = 1 := fun u => by
          unfold hammingWeight
          have hf : (Finset.univ.filter fun j : Fin 6 => (Pi.single u (1 : ZMod 2) : Fin 6 → ZMod 2) j ≠ 0) = {u} := by
            ext j; simp [Pi.single_apply]
          rw [hf, Finset.card_singleton]
        rw [hw1 x, hw1 y] at hle2
        rw [hw1 z] at hle1
        change hammingWeight (Pi.single x 1 + Pi.single y 1 + Pi.single z 1) ≤ 3
        omega
    -- Count 8 distinct weight-3 codewords (`S10 × S01 × S11`) + 3 distinct weight-2 codewords (`p_a, p_b, p_c`) = 11 > 9!
    let W3 := W23.filter fun v => hammingWeight v = 3
    let W2 := W23.filter fun v => hammingWeight v = 2
    have hW3_ge : 8 ≤ W3.card := by
      have hprod : (S10 ×ˢ S01 ×ˢ S11).card = 8 := by
        rw [Finset.card_product, Finset.card_product, h222.1, h222.2.1, h222.2.2]
      rw [← hprod]
      refine Finset.card_le_card_of_injOn (fun t => tri t.1 t.2.1 t.2.2) ?_ ?_
      · intro t ht
        rcases Finset.mem_product.mp ht with ⟨hx, hyz⟩
        rcases Finset.mem_product.mp hyz with ⟨hy, hz⟩
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        have hz' := (Finset.mem_filter.mp hz).2
        have hxy : t.1 ≠ t.2.1 := fun h => by rw [h] at hx'; rw [hx'.1] at hy'; exact absurd hy'.1 (by decide)
        have hxz : t.1 ≠ t.2.2 := fun h => by rw [h] at hx'; rw [hx'.2] at hz'; exact absurd hz'.2 (by decide)
        have hyz' : t.2.1 ≠ t.2.2 := fun h => by rw [h] at hy'; rw [hy'.1] at hz'; exact absurd hz'.1 (by decide)
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨htri_mem _ hx _ hy _ hz, ?_⟩)
        unfold hammingWeight
        have hsupp : (Finset.univ.filter fun i : Fin 6 => tri t.1 t.2.1 t.2.2 i ≠ 0) = {t.1, t.2.1, t.2.2} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
            tri, Pi.add_apply, Pi.single_apply]
          by_cases h1 : i = t.1
          · subst h1; simp [hxy, hxz]
          · by_cases h2 : i = t.2.1
            · subst h2; simp [h1, hyz']
            · by_cases h3 : i = t.2.2
              · subst h3; simp [h1, h2]
              · simp [h1, h2, h3]
        rw [hsupp, Finset.card_insert_of_notMem (by simp [hxy, hxz]),
            Finset.card_insert_of_notMem (by simp [hyz']), Finset.card_singleton]
      · intro t₁ ht₁ t₂ ht₂ hEq
        rcases Finset.mem_product.mp ht₁ with ⟨hx1, hyz1⟩
        rcases Finset.mem_product.mp hyz1 with ⟨hy1, hz1⟩
        rcases Finset.mem_product.mp ht₂ with ⟨hx2, hyz2⟩
        rcases Finset.mem_product.mp hyz2 with ⟨hy2, hz2⟩
        have h1 : t₁.1 = t₂.1 := by
          have hv := congrFun hEq t₁.1
          have hx1' := (Finset.mem_filter.mp hx1).2
          have hy1' := (Finset.mem_filter.mp hy1).2
          have hz1' := (Finset.mem_filter.mp hz1).2
          have hxy1 : t₁.1 ≠ t₁.2.1 := fun h => by rw [h] at hx1'; rw [hx1'.1] at hy1'; exact absurd hy1'.1 (by decide)
          have hxz1 : t₁.1 ≠ t₁.2.2 := fun h => by rw [h] at hx1'; rw [hx1'.2] at hz1'; exact absurd hz1'.2 (by decide)
          have hxy2 : t₁.1 ≠ t₂.2.1 := fun h => by rw [h] at hx1'; have hy2' := (Finset.mem_filter.mp hy2).2; rw [hx1'.1] at hy2'; exact absurd hy2'.1 (by decide)
          have hxz2 : t₁.1 ≠ t₂.2.2 := fun h => by rw [h] at hx1'; have hz2' := (Finset.mem_filter.mp hz2).2; rw [hx1'.2] at hz2'; exact absurd hz2'.2 (by decide)
          simp only [tri, Pi.add_apply, Pi.single_apply, ↓reduceIte, hxy1, hxz1, hxy2, hxz2, add_zero] at hv
          by_contra hne; simp [hne] at hv
        have h2 : t₁.2.1 = t₂.2.1 := by
          have hv := congrFun hEq t₁.2.1
          have hx1' := (Finset.mem_filter.mp hx1).2
          have hy1' := (Finset.mem_filter.mp hy1).2
          have hz1' := (Finset.mem_filter.mp hz1).2
          have hyx1 : t₁.2.1 ≠ t₁.1 := fun h => by rw [h] at hy1'; rw [hy1'.1] at hx1'; exact absurd hx1'.1 (by decide)
          have hyz1' : t₁.2.1 ≠ t₁.2.2 := fun h => by rw [h] at hy1'; rw [hy1'.1] at hz1'; exact absurd hz1'.1 (by decide)
          have hyx2 : t₁.2.1 ≠ t₂.1 := fun h => by rw [h] at hy1'; have hx2' := (Finset.mem_filter.mp hx2).2; rw [hy1'.1] at hx2'; exact absurd hx2'.1 (by decide)
          have hyz2' : t₁.2.1 ≠ t₂.2.2 := fun h => by rw [h] at hy1'; have hz2' := (Finset.mem_filter.mp hz2).2; rw [hy1'.1] at hz2'; exact absurd hz2'.1 (by decide)
          simp only [tri, Pi.add_apply, Pi.single_apply, ↓reduceIte, hyx1, hyz1', hyx2, hyz2', zero_add, add_zero] at hv
          by_contra hne; simp [hne] at hv
        have h3 : t₁.2.2 = t₂.2.2 := by
          have hv := congrFun hEq t₁.2.2
          have hx1' := (Finset.mem_filter.mp hx1).2
          have hy1' := (Finset.mem_filter.mp hy1).2
          have hz1' := (Finset.mem_filter.mp hz1).2
          have hzx1 : t₁.2.2 ≠ t₁.1 := fun h => by rw [h] at hz1'; rw [hz1'.2] at hx1'; exact absurd hx1'.2 (by decide)
          have hzy1 : t₁.2.2 ≠ t₁.2.1 := fun h => by rw [h] at hz1'; rw [hz1'.1] at hy1'; exact absurd hy1'.1 (by decide)
          have hzx2 : t₁.2.2 ≠ t₂.1 := fun h => by rw [h] at hz1'; have hx2' := (Finset.mem_filter.mp hx2).2; rw [hz1'.2] at hx2'; exact absurd hx2'.2 (by decide)
          have hzy2 : t₁.2.2 ≠ t₂.2.1 := fun h => by rw [h] at hz1'; have hy2' := (Finset.mem_filter.mp hy2).2; rw [hz1'.1] at hy2'; exact absurd hy2'.1 (by decide)
          simp only [tri, Pi.add_apply, Pi.single_apply, ↓reduceIte, hzx1, hzy1, hzx2, hzy2, zero_add] at hv
          by_contra hne; simp [hne] at hv
        exact Prod.ext h1 (Prod.ext h2 h3)
    have hW2_ge : 2 ≤ W2.card := by
      have hpa_mem : p_a ∈ W2 := by
        refine Finset.mem_filter.mpr ⟨hpair_mem a₁ a₂ ha_ne (by rw [ha1.1, ha2.1]) (by rw [ha1.2, ha2.2]), ?_⟩
        unfold hammingWeight
        have hsupp : (Finset.univ.filter fun i : Fin 6 => p_a i ≠ 0) = {a₁, a₂} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, p_a, Pi.add_apply, Pi.single_apply]
          by_cases h1 : i = a₁
          · subst h1; simp [ha_ne]
          · by_cases h2 : i = a₂
            · subst h2; simp [h1]
            · simp [h1, h2]
        rw [hsupp, Finset.card_insert_of_notMem (by simp [ha_ne]), Finset.card_singleton]
      have hpb_mem : p_b ∈ W2 := by
        refine Finset.mem_filter.mpr ⟨hpair_mem b₁ b₂ hb_ne (by rw [hb1.1, hb2.1]) (by rw [hb1.2, hb2.2]), ?_⟩
        unfold hammingWeight
        have hsupp : (Finset.univ.filter fun i : Fin 6 => p_b i ≠ 0) = {b₁, b₂} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, p_b, Pi.add_apply, Pi.single_apply]
          by_cases h1 : i = b₁
          · subst h1; simp [hb_ne]
          · by_cases h2 : i = b₂
            · subst h2; simp [h1]
            · simp [h1, h2]
        rw [hsupp, Finset.card_insert_of_notMem (by simp [hb_ne]), Finset.card_singleton]
      have hne_ab : p_a ≠ p_b := by
        intro hEq
        have hv := congrFun hEq a₁
        have h1 : a₁ ≠ b₁ := fun h => by rw [h] at ha1; rw [ha1.1] at hb1; exact absurd hb1.1 (by decide)
        have h2 : a₁ ≠ b₂ := fun h => by rw [h] at ha1; rw [ha1.1] at hb2; exact absurd hb2.1 (by decide)
        simp [p_a, p_b, ha_ne, h1, h2] at hv
      have hsub : ({p_a, p_b} : Finset (Fin 6 → ZMod 2)) ⊆ W2 := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl; exact hpa_mem; exact hpb_mem
      have hcard2 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hne_ab]), Finset.card_singleton] at hcard2
      exact hcard2
    have hdisj : Disjoint W2 W3 := by
      rw [Finset.disjoint_filter]; intro v _ h2 h3; omega
    have hsub : W2 ∪ W3 ⊆ W23 := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hle
    omega
  -- Therefore some bucket `S` of size `≥ 3` contains 3 distinct indices `i₀, i₁, i₂` with identical `(h₁, h₂)`!
  have hex3 : ∃ i₀ i₁ i₂ : Fin 6, i₀ ≠ i₁ ∧ i₁ ≠ i₂ ∧ i₀ ≠ i₂ ∧
      h₁ i₀ = h₁ i₁ ∧ h₁ i₁ = h₁ i₂ ∧ h₂ i₀ = h₂ i₁ ∧ h₂ i₁ = h₂ i₂ := by
    have hpick : ∀ S : Finset (Fin 6), 3 ≤ S.card →
        (∀ x ∈ S, ∀ y ∈ S, h₁ x = h₁ y ∧ h₂ x = h₂ y) →
        ∃ i₀ i₁ i₂ : Fin 6, i₀ ≠ i₁ ∧ i₁ ≠ i₂ ∧ i₀ ≠ i₂ ∧
          h₁ i₀ = h₁ i₁ ∧ h₁ i₁ = h₁ i₂ ∧ h₂ i₀ = h₂ i₁ ∧ h₂ i₁ = h₂ i₂ := by
      intro S hSc hconst
      rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨i₀, hi₀⟩
      have hS1 : 2 ≤ (S.erase i₀).card := by rw [Finset.card_erase_of_mem hi₀]; omega
      rcases Finset.card_pos.mp (by omega : 0 < (S.erase i₀).card) with ⟨i₁, hi₁⟩
      have hS2 : 1 ≤ ((S.erase i₀).erase i₁).card := by rw [Finset.card_erase_of_mem hi₁]; omega
      rcases Finset.card_pos.mp (by omega : 0 < ((S.erase i₀).erase i₁).card) with ⟨i₂, hi₂⟩
      have hi₁S : i₁ ∈ S := Finset.mem_of_mem_erase hi₁
      have hi₂S : i₂ ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi₂)
      have h01 := hconst i₀ hi₀ i₁ hi₁S
      have h12 := hconst i₁ hi₁S i₂ hi₂S
      exact ⟨i₀, i₁, i₂, (Finset.ne_of_mem_erase hi₁).symm, (Finset.ne_of_mem_erase hi₂).symm,
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi₂)).symm, h01.1, h12.1, h01.2, h12.2⟩
    rcases hge3 with h10 | h01 | h11
    · exact hpick S10 h10 fun x hx y hy => by
        have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2
        exact ⟨hx'.1.trans hy'.1.symm, hx'.2.trans hy'.2.symm⟩
    · exact hpick S01 h01 fun x hx y hy => by
        have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2
        exact ⟨hx'.1.trans hy'.1.symm, hx'.2.trans hy'.2.symm⟩
    · exact hpick S11 h11 fun x hx y hy => by
        have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2
        exact ⟨hx'.1.trans hy'.1.symm, hx'.2.trans hy'.2.symm⟩
  rcases hex3 with ⟨i₀, i₁, i₂, h01, h12, h02, hh1_01, hh1_12, hh2_01, hh2_12⟩
  -- Both `v₁ = e_{i₀} + e_{i₁}` and `v₂ = e_{i₁} + e_{i₂}` lie in `Ccode`!
  have hv_mem : ∀ x y : Fin 6, h₁ x = h₁ y → h₂ x = h₂ y →
      Pi.single x (1 : ZMod 2) + Pi.single y 1 ∈ Ccode := by
    intro x y hx1 hx2
    apply hmem_C
    have hdot : ∀ (h : Fin 6 → ZMod 2) (u : Fin 6),
        ∑ i : Fin 6, h i * (Pi.single u (1 : ZMod 2) : Fin 6 → ZMod 2) i = h u := fun h u => by
      rw [Finset.sum_eq_single u]; simp; intro j _ hj; simp [hj]; intro hm; exact absurd (Finset.mem_univ u) hm
    constructor
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hdot, hx1, z2_add_self]
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hdot, hx2, z2_add_self]
  rcases hv_mem i₀ i₁ hh1_01 hh2_01 with ⟨M₁, hM₁⟩
  rcases hv_mem i₁ i₂ hh1_12 hh2_12 with ⟨M₂, hM₂⟩
  have hM12 : ψ (M₁ + M₂) = Pi.single i₀ 1 + Pi.single i₂ 1 := by
    rw [map_add, hM₁, hM₂]
    ext i; simp only [Pi.add_apply]; ring_nf; simp [z2_two_eq_zero]
  -- Check `M₁.rank = 1`, `M₂.rank = 1`, `(M₁ + M₂).rank = 1`:
  have hrk_of_pair : ∀ (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) (x y : Fin 6), x ≠ y →
      ψ M = Pi.single x 1 + Pi.single y 1 →
      M.rank = 1 ∧ polarForm (mmQuad_isQuad (k := 2) M) = polarForm (hg x) + polarForm (hg y) := by
    intro M x y hxy hψM
    have hMne : M ≠ 0 := by
      intro h0; rw [h0, map_zero] at hψM
      have := congrFun hψM x; simp [hxy] at this
    have hwt2 : hammingWeight (ψ M) = 2 := by
      rw [hψM]; unfold hammingWeight
      have hsupp : (Finset.univ.filter fun i : Fin 6 =>
          (Pi.single x (1 : ZMod 2) + Pi.single y 1 : Fin 6 → ZMod 2) i ≠ 0) = {x, y} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Pi.add_apply, Pi.single_apply]
        by_cases h1 : i = x
        · subst h1; simp [hxy]
        · by_cases h2 : i = y
          · subst h2; simp [h1]
          · simp [h1, h2]
      rw [hsupp, Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
    have hrk_pos := matrix_rank_pos_of_ne_zero hMne
    have hwt_le := hwt_ge M
    rw [← hψ_wt M, hwt2] at hwt_le
    have hsum_g : ∑ i : Fin 6, ψ M i • g i = g x + g y := by
      rw [hψM]
      have hsplit : ∑ i : Fin 6, (Pi.single x (1 : ZMod 2) + Pi.single y 1 : Fin 6 → ZMod 2) i • g i =
          (∑ i : Fin 6, (Pi.single x (1 : ZMod 2) : Fin 6 → ZMod 2) i • g i) +
          (∑ i : Fin 6, (Pi.single y (1 : ZMod 2) : Fin 6 → ZMod 2) i • g i) := by
        simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      rw [hsplit]
      have hsingle : ∀ u : Fin 6, ∑ i : Fin 6, (Pi.single u (1 : ZMod 2) : Fin 6 → ZMod 2) i • g i = g u := fun u => by
        rw [Finset.sum_eq_single u]; simp; intro j _ hj; simp [hj]; intro hm; exact absurd (Finset.mem_univ u) hm
      rw [hsingle x, hsingle y]
    have hpol : polarForm (mmQuad_isQuad (k := 2) M) = polarForm (hg x) + polarForm (hg y) := by
      apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
      have haff := hψ_aff M
      rw [hsum_g] at haff
      have h0 := polarVal_zero_of_mem_affine haff a b
      rw [polarVal_add, polarVal_add] at h0
      exact (z2_eq_iff_add_eq_zero _ _).mpr h0
    exact ⟨by omega, hpol⟩
  rcases hrk_of_pair M₁ i₀ i₁ h01 hM₁ with ⟨hrkM1, hB1⟩
  rcases hrk_of_pair M₂ i₁ i₂ h12 hM₂ with ⟨hrkM2, hB2⟩
  rcases hrk_of_pair (M₁ + M₂) i₀ i₂ h02 hM12 with ⟨hrkM12, _⟩
  exact f2mm2_no_three_rk2_span_two_rank1 M₁ M₂ hrkM1 hrkM2 hrkM12
    (g i₀) (g i₁) (g i₂) (hg i₀) (hg i₁) (hg i₂) (hgrk i₀) (hgrk i₁) (hgrk i₂) hB1 hB2

/-! ## Section 4: Track 3 — Gabidulin MRD Matrix Subspace Theorem over `𝔽₂`, Codim-`t` Kernel Bound, and Layer-Peeling Inequalities -/

/-! ### 4.1 Gabidulin MRD Matrix Subspace Theorem over `𝔽₂` (Bypassing the Failure over `𝔽₂` of Flanders' Kernel-Block Step `B_{22} = 0`) -/

/-- **Gabidulin Maximum Rank-Distance (MRD) Matrix Code over `𝔽₂` (`gabidulin_mrd_matrix_code`):**
For EVERY `n ≥ 1` and EVERY `r < n`, linearized polynomials
`L_c(x) = ∑_{i=0}^{n-r-1} c_i x^{2^i}` over `GF(2^n)` (`GaloisField 2 n`) form an explicit
`n * (n - r)`-dimensional `𝔽₂`-linear subspace `W_Gab ≤ Matrix (Fin n) (Fin n) (ZMod 2)` whose
every nonzero matrix has `M.rank ≥ r + 1`! -/
theorem gabidulin_mrd_matrix_code (n r : ℕ) (hn : 1 ≤ n) (hr : r < n) :
    ∃ W_Gab : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)),
      Module.finrank (ZMod 2) W_Gab = n * (n - r) ∧
      ∀ M ∈ W_Gab, M ≠ 0 → r + 1 ≤ M.rank := by
  classical
  let K := GaloisField 2 n
  have hn0 : n ≠ 0 := by omega
  have hK_dim : Module.finrank (ZMod 2) K = n := GaloisField.finrank 2 hn0
  have : CharP K 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have : Fintype K := Fintype.ofFinite K
  let eK : K ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    (Module.finBasisOfFinrankEq (ZMod 2) K hK_dim).equivFun
  let d := n - r
  have hd_pos : 1 ≤ d := by omega
  -- Linearized map `L c : K →ₗ[ZMod 2] K`, `x ↦ ∑ i : Fin d, c i * x ^ (2 ^ i.1)`:
  let L : (Fin d → K) → (K →ₗ[ZMod 2] K) := fun c =>
    { toFun := fun x => ∑ i : Fin d, c i * x ^ (2 ^ i.1)
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [add_pow_char_pow (R := K) (p := 2) x y i.1, mul_add]
      map_smul' := fun a x => by
        rcases z2_eq_zero_or_one a with rfl | rfl
        · simp only [zero_smul, RingHom.id_apply]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hp : 2 ^ i.1 ≠ 0 := pow_ne_zero i.1 (by decide)
          rw [zero_pow hp, mul_zero]
        · simp only [one_smul, RingHom.id_apply] }
  -- `𝔽₂`-linear map `Φ : (Fin d → K) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2)`:
  let eMat := (Matrix.toLin' (R := ZMod 2) (m := Fin n) (n := Fin n)).symm
  let Φ : (Fin d → K) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) :=
    { toFun := fun c => eMat (eK.toLinearMap.comp ((L c).comp eK.symm.toLinearMap))
      map_add' := fun c₁ c₂ => by
        rw [← map_add]; congr 1
        apply LinearMap.ext; intro v
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_toLinearMap, ← map_add]
        congr 1
        change ∑ i : Fin d, (c₁ i + c₂ i) * (eK.symm v) ^ (2 ^ i.1) =
          (∑ i : Fin d, c₁ i * (eK.symm v) ^ (2 ^ i.1)) + ∑ i : Fin d, c₂ i * (eK.symm v) ^ (2 ^ i.1)
        simp_rw [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        rw [← map_smul]; congr 1
        apply LinearMap.ext; intro v
        rcases z2_eq_zero_or_one a with rfl | rfl
        · simp only [zero_smul, LinearMap.comp_apply, LinearMap.zero_apply, RingHom.id_apply]
          have hL0 : L 0 (eK.symm v) = 0 := by
            change ∑ i : Fin d, (0 : K) * (eK.symm v) ^ (2 ^ i.1) = 0; simp
          change eK (L 0 (eK.symm v)) = 0
          rw [hL0, map_zero]
        · simp only [one_smul, RingHom.id_apply] }
  -- Every nonzero `c : Fin d → K` yields `r + 1 ≤ (Φ c).rank` via `Polynomial.card_roots'`!
  have hrk_ge : ∀ c : Fin d → K, c ≠ 0 → r + 1 ≤ (Φ c).rank := by
    intro c hc
    let P : Polynomial K := ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (2 ^ i.1)
    have hPeval : ∀ x : K, P.eval x = L c x := fun x => by
      dsimp only [P, L]
      change (Polynomial.evalRingHom x) (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (2 ^ i.1)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hPne : P ≠ 0 := by
      have hex : ∃ i₀ : Fin d, c i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hc (funext hall)
      rcases hex with ⟨i₀, hi₀⟩
      intro hP0
      have hcoeff : P.coeff (2 ^ i₀.1) = c i₀ := by
        dsimp only [P]
        change (Polynomial.lcoeff K (2 ^ i₀.1)) (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (2 ^ i.1)) = c i₀
        rw [map_sum, Finset.sum_eq_single i₀]
        · simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro i _ hne
          have hpow_ne : 2 ^ i.1 ≠ 2 ^ i₀.1 := fun heq =>
            hne (Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 2) heq))
          simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hpow_ne.symm]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hP0, Polynomial.coeff_zero] at hcoeff
      exact hi₀ hcoeff.symm
    have hPdeg : P.natDegree ≤ 2 ^ (d - 1) := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i _
      calc (Polynomial.C (c i) * Polynomial.X ^ (2 ^ i.1)).natDegree
          ≤ (Polynomial.C (c i)).natDegree + (Polynomial.X ^ (2 ^ i.1)).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + 2 ^ i.1 := by
            rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
        _ = 2 ^ i.1 := zero_add _
        _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    -- Every `x ∈ ker (L c)` is a root of `P`, hence `|ker (L c)| ≤ P.roots.toFinset.card ≤ P.natDegree ≤ 2^(d-1)`:
    have hker_card_le : 2 ^ Module.finrank (ZMod 2) (LinearMap.ker (L c)) ≤ 2 ^ (d - 1) := by
      have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker (L c))
      rw [ZMod.card 2] at hcard
      rw [← hcard, ← Finset.card_univ]
      have hsub : (Finset.univ.filter fun x : K => x ∈ LinearMap.ker (L c)) ⊆ P.roots.toFinset := by
        intro x hx
        have h0 : L c x = 0 := (Finset.mem_filter.mp hx).2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
        change P.eval x = 0
        rw [hPeval x, h0]
      have hbij : (Finset.univ : Finset ↥(LinearMap.ker (L c))).card =
          (Finset.univ.filter fun x : K => x ∈ LinearMap.ker (L c)).card := by
        refine Finset.card_bij (fun x _ => x.1)
          (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      rw [hbij]
      calc (Finset.univ.filter fun x : K => x ∈ LinearMap.ker (L c)).card
          ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le P.roots
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ 2 ^ (d - 1) := hPdeg
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker (L c)) ≤ d - 1 :=
      (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hker_card_le
    have hrn := LinearMap.finrank_range_add_finrank_ker (L c)
    rw [hK_dim] at hrn
    have hrg_ge : r + 1 ≤ Module.finrank (ZMod 2) (LinearMap.range (L c)) := by omega
    -- Show `(Φ c).rank = finrank (range (L c))`:
    have hmulVec : (Φ c).mulVecLin = eK.toLinearMap.comp ((L c).comp eK.symm.toLinearMap) := by
      change Matrix.toLin' (eMat _) = _
      exact (Matrix.toLin' (R := ZMod 2) (m := Fin n) (n := Fin n)).apply_symm_apply _
    have hrg_eq : LinearMap.range (Φ c).mulVecLin = (LinearMap.range (L c)).map eK.toLinearMap := by
      rw [hmulVec]
      ext w; constructor
      · rintro ⟨v, rfl⟩; exact ⟨L c (eK.symm v), ⟨eK.symm v, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨eK x, by simp⟩
    have hrk_eq : (Φ c).rank = Module.finrank (ZMod 2) (LinearMap.range (L c)) := by
      unfold Matrix.rank
      rw [hrg_eq]
      exact finrank_map_eq_of_inj eK.toLinearMap eK.injective _
    omega
  -- Hence `Φ` is injective and `W_Gab := LinearMap.range Φ` has dimension `n * (n - r)`!
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hne
    have hrk := hrk_ge c hne
    rw [hc] at hrk
    have h0 : (0 : Matrix (Fin n) (Fin n) (ZMod 2)).rank = 0 := by unfold Matrix.rank; simp
    omega
  refine ⟨LinearMap.range Φ, ?_, ?_⟩
  · rw [(LinearEquiv.ofInjective Φ hΦ_inj).symm.finrank_eq, Module.finrank_pi_fintype]
    simp only [hK_dim, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]; rfl
  · rintro _ ⟨c, rfl⟩ hne
    have hc : c ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
    exact hrk_ge c hc

/-- **Track 3A HEADLINE — Gabidulin MRD Matrix Subspace Bound over `𝔽₂` (`matrix_rank_le_subspace_finrank_le`):**
For every `n ≥ 1`, every `r : ℕ`, and every `𝔽₂`-linear subspace
`V ≤ Matrix (Fin n) (Fin n) (ZMod 2)` whose every matrix has `M.rank ≤ r`:
`Module.finrank (ZMod 2) V ≤ n * r`.
*(Works over `𝔽₂` for all `n, r`, bypassing the failure over `𝔽₂` of Flanders' kernel-block vanishing step `B_{22} = 0`; the dimension bound itself holds over `𝔽₂`.)* -/
theorem matrix_rank_le_subspace_finrank_le {n r : ℕ} (hn : 1 ≤ n)
    (V : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (hV : ∀ M ∈ V, M.rank ≤ r) :
    Module.finrank (ZMod 2) V ≤ n * r := by
  by_cases hr : r < n
  · rcases gabidulin_mrd_matrix_code n r hn hr with ⟨W_Gab, hW_dim, hW_rk⟩
    have hdisj : V ⊓ W_Gab = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro M ⟨hMV, hMW⟩
      by_contra hne
      have h1 := hV M hMV
      have h2 := hW_rk M hMW hne
      omega
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq V W_Gab
    have hle_top : Module.finrank (ZMod 2) ↥(V ⊔ W_Gab) ≤ n * n := by
      calc Module.finrank (ZMod 2) ↥(V ⊔ W_Gab)
          ≤ Module.finrank (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) := Submodule.finrank_le _
        _ = n * n := by simp [Module.finrank_matrix]
    rw [hdisj, finrank_bot, add_zero, hW_dim] at hsup
    have hmul : n * (n - r) + n * r = n * n := by
      rw [← mul_add, Nat.sub_add_cancel (le_of_lt hr)]
    omega
  · have hle : Module.finrank (ZMod 2) V ≤ n * n := by
      calc Module.finrank (ZMod 2) V
          ≤ Module.finrank (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) := Submodule.finrank_le _
        _ = n * n := by simp [Module.finrank_matrix]
    have hnr : n * n ≤ n * r := Nat.mul_le_mul_left n (by omega)
    omega

/-- **Exact Sharpness of `matrix_rank_le_subspace_finrank_le` (`matrix_rank_le_subspace_sharp`):**
For EVERY `n : ℕ` and `r ≤ n`, the subspace of matrices supported on the first `r` rows has exact
dimension `n * r` and every matrix in it has rank `≤ r`. -/
theorem matrix_rank_le_subspace_sharp (n r : ℕ) (hr : r ≤ n) :
    ∃ V : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)),
      Module.finrank (ZMod 2) V = n * r ∧
      ∀ M ∈ V, M.rank ≤ r := by
  let V : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) :=
    { carrier := { M | ∀ i : Fin n, r ≤ i.1 → ∀ j : Fin n, M i j = 0 }
      add_mem' := fun {M₁ M₂} h1 h2 i hi j => by simp [Matrix.add_apply, h1 i hi j, h2 i hi j]
      zero_mem' := fun _ _ _ => rfl
      smul_mem' := fun c {M} h i hi j => by simp [Matrix.smul_apply, h i hi j] }
  refine ⟨V, ?_, ?_⟩
  · let eV : Matrix (Fin r) (Fin n) (ZMod 2) ≃ₗ[ZMod 2] ↥V :=
      { toFun := fun A => ⟨fun i j => if h : i.1 < r then A ⟨i.1, h⟩ j else 0,
          fun i hi j => by dsimp only; exact dite_eq_right (by omega : ¬ i.1 < r)⟩
        invFun := fun M i j => M.1 ⟨i.1, lt_of_lt_of_le i.isLt hr⟩ j
        map_add' := fun A₁ A₂ => by
          apply Subtype.ext; ext i j
          change (if h : i.1 < r then (A₁ + A₂) ⟨i.1, h⟩ j else 0) =
            (if h : i.1 < r then A₁ ⟨i.1, h⟩ j else 0) + (if h : i.1 < r then A₂ ⟨i.1, h⟩ j else 0)
          by_cases h : i.1 < r <;> simp [h]
        map_smul' := fun c A => by
          apply Subtype.ext; ext i j
          change (if h : i.1 < r then (c • A) ⟨i.1, h⟩ j else 0) =
            c • (if h : i.1 < r then A ⟨i.1, h⟩ j else 0)
          by_cases h : i.1 < r <;> simp [h]
        left_inv := fun A => by ext i j; simp [i.isLt]
        right_inv := fun M => by
          apply Subtype.ext; ext i j
          change (if h : i.1 < r then M.1 ⟨i.1, _⟩ j else 0) = M.1 i j
          by_cases h : i.1 < r
          · simp [h]
          · simp [h, M.2 i (by omega) j] }
    rw [← eV.finrank_eq]
    simp [Module.finrank_matrix, mul_comm]
  · intro M hMV
    let U : Submodule (ZMod 2) (Fin n → ZMod 2) :=
      { carrier := { v | ∀ i : Fin n, r ≤ i.1 → v i = 0 }
        add_mem' := fun {u v} hu hv i hi => by simp [Pi.add_apply, hu i hi, hv i hi]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun c {v} hv i hi => by simp [Pi.smul_apply, hv i hi] }
    have hle : LinearMap.range M.mulVecLin ≤ U := by
      rintro _ ⟨v, rfl⟩ i hi
      change ∑ j : Fin n, M i j * v j = 0
      exact Finset.sum_eq_zero fun j _ => by rw [hMV i hi j, zero_mul]
    have hU_dim : Module.finrank (ZMod 2) U = r := by
      let eU : (Fin r → ZMod 2) ≃ₗ[ZMod 2] ↥U :=
        { toFun := fun v => ⟨fun i => if h : i.1 < r then v ⟨i.1, h⟩ else 0,
            fun i hi => by dsimp only; exact dite_eq_right (by omega : ¬ i.1 < r)⟩
          invFun := fun u i => u.1 ⟨i.1, lt_of_lt_of_le i.isLt hr⟩
          map_add' := fun u v => by
            apply Subtype.ext; ext i
            change (if h : i.1 < r then (u + v) ⟨i.1, h⟩ else 0) =
              (if h : i.1 < r then u ⟨i.1, h⟩ else 0) + (if h : i.1 < r then v ⟨i.1, h⟩ else 0)
            by_cases h : i.1 < r <;> simp [h]
          map_smul' := fun c v => by
            apply Subtype.ext; ext i
            change (if h : i.1 < r then (c • v) ⟨i.1, h⟩ else 0) =
              c • (if h : i.1 < r then v ⟨i.1, h⟩ else 0)
            by_cases h : i.1 < r <;> simp [h]
          left_inv := fun v => by ext i; simp [i.isLt]
          right_inv := fun u => by
            apply Subtype.ext; ext i
            change (if h : i.1 < r then u.1 ⟨i.1, _⟩ else 0) = u.1 i
            by_cases h : i.1 < r
            · simp [h]
            · simp [h, u.2 i (by omega)] }
      rw [← eU.finrank_eq, Module.finrank_fin_fun]
    calc M.rank ≤ Module.finrank (ZMod 2) U := Submodule.finrank_mono hle
      _ = r := hU_dim

/-! ### 4.2 Codimension-`t` Restriction Kernel Bound `dim ker(ρ_K) ≤ n * (t / n) ≤ t` -/

/-- The kernel `ker(ρ_K)` of matrix linear combinations `M ∈ 𝔽₂^{n × n}` whose quadratic form
`mmQuad M` becomes affine on `K ≤ MMInput n n n`. -/
def f2mmKernel {n : ℕ} (K : Submodule (ZMod 2) (MMInput n n n)) :
    Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) :=
  LinearMap.ker ((Submodule.mkQ (affineSubspace ↥K)).comp ((pullAff 0 K.subtype).comp (mmQuadLin n n n)))

/-- **Track 3B HEADLINE (`f2mm_codim_t_kernel_le`):**
On EVERY linear subspace `K ≤ MMInput n n n` of codimension `t`:
**`Module.finrank (ZMod 2) (f2mmKernel K) ≤ n * (t / n)`** (and in particular `≤ t`)! -/
theorem f2mm_codim_t_kernel_le {n t : ℕ} (hn : 1 ≤ n)
    (K : Submodule (ZMod 2) (MMInput n n n))
    (ht : Module.finrank (ZMod 2) K + t = n * n + n * n) :
    Module.finrank (ZMod 2) (f2mmKernel K) ≤ n * (t / n) := by
  apply matrix_rank_le_subspace_finrank_le hn
  intro M hM
  have hAff : pullAff 0 K.subtype (mmQuad (k := n) M) ∈ affineSubspace ↥K :=
    (Submodule.Quotient.mk_eq_zero _).mp hM
  have hpol0 : polarForm (pullAff_isQuad 0 K.subtype (mmQuad_isQuad (k := n) M)) = 0 := by
    apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
    exact polarVal_zero_of_mem_affine hAff a b
  have hpull_eq : pullBilin K.subtype (polarForm (mmQuad_isQuad (k := n) M)) = 0 := by
    rw [← hpol0]
    apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
    exact (pullAff_polarVal 0 K.subtype (mmQuad_isQuad (k := n) M) a b).symm
  have hcod : Module.finrank (ZMod 2) K + t = Module.finrank (ZMod 2) (MMInput n n n) := by
    rw [finrank_mmInput]; exact ht
  have hint := altRank_interlacing_subspace (polarForm (mmQuad_isQuad (k := n) M)) K t hcod
  have hrk0 : altRank (pullBilin K.subtype (polarForm (mmQuad_isQuad (k := n) M))) = 0 :=
    (altRank_eq_zero_iff _).mpr hpull_eq
  have hfull : altRank (polarForm (mmQuad_isQuad (k := n) M)) = 2 * n * M.rank :=
    mmQuad_quadRank_eq (k := n) M
  rw [hrk0, hfull, zero_add] at hint
  have h2t : 2 * (n * M.rank) ≤ 2 * t := by
    have h2n : 2 * n * M.rank = 2 * (n * M.rank) := by ring
    omega
  have hnt : n * M.rank ≤ t := by omega
  exact (Nat.le_div_iff_mul_le hn).mpr (by rw [mul_comm]; exact hnt)

theorem f2mm_codim_t_kernel_le_t {n t : ℕ} (hn : 1 ≤ n)
    (K : Submodule (ZMod 2) (MMInput n n n))
    (ht : Module.finrank (ZMod 2) K + t = n * n + n * n) :
    Module.finrank (ZMod 2) (f2mmKernel K) ≤ t :=
  le_trans (f2mm_codim_t_kernel_le hn K ht) (Nat.mul_div_le t n)

/-! ### 4.3 Layer-Peeling Master Inequality and Constant-Depth Corollaries -/

/-- Extract a high-dimension matrix subspace `M0` (`finrank M0 + m_hi ≥ n²`) and a linear map
`φ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ (Fin m_cur → ZMod 2)` on any codim-`t` subspace `V`
where depth-`≤ j` wires of `C.prog` are affine, such that
`∀ M ∈ M0, n * M.rank ≤ hammingWeight (φ M) + t`! -/
theorem f2mm_restricted_layer_linMap {n t j : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n * n + n * n) (n * n)) (hC : C.computes (f2mm n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (ht : Module.finrank (ZMod 2) V + t = n * n + n * n)
    (hInv : ∀ i : Fin ((n * n + n * n) + C.mcSize), (progWireDepth C.prog) i ≤ j →
      pullAff 0 V.subtype ((progWireFun C.prog) i) ∈ affineSubspace ↥V) :
    let m_cur := (progLayerCount C.prog) (j + 1)
    let m_hi := (progGtLayerCount C.prog) (j + 1)
    ∃ (M0 : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
      (φ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] (Fin m_cur → ZMod 2)),
      n * n ≤ Module.finrank (ZMod 2) M0 + m_hi ∧
      ∀ M ∈ M0, n * M.rank ≤ hammingWeight (φ M) + t := by
  classical
  intro m_cur m_hi
  let Gcur : Finset (Fin C.mcSize) :=
    Finset.univ.filter fun g : Fin C.mcSize =>
      (progWireDepth C.prog) ⟨(n * n + n * n) + g.1, by omega⟩ = j + 1
  let Ghi : Finset (Fin C.mcSize) :=
    Finset.univ.filter fun g : Fin C.mcSize =>
      j + 1 < (progWireDepth C.prog) ⟨(n * n + n * n) + g.1, by omega⟩
  have eCur : Fin m_cur ≃ ↥Gcur :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; rfl)).symm
  have eHi : Fin m_hi ≃ ↥Ghi :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; rfl)).symm
  let q : Fin m_cur → F2Fun ↥V :=
    fun a => pullAff 0 V.subtype ((progWireFun C.prog) ⟨(n * n + n * n) + (eCur a).1.1, by omega⟩)
  let h : Fin m_hi → F2Fun ↥V :=
    fun b => pullAff 0 V.subtype ((progWireFun C.prog) ⟨(n * n + n * n) + (eHi b).1.1, by omega⟩)
  have hfact := mcProgram_layer_gate_mul_affine C.prog V j hInv
  have hq : ∀ a : Fin m_cur, IsQuad (q a) := fun a => by
    rcases hfact (eCur a).1 (Finset.mem_filter.mp (eCur a).2).2 with ⟨u, v, hu, hv, huv⟩
    change IsQuad (pullAff 0 V.subtype ((progWireFun C.prog) ⟨(n * n + n * n) + (eCur a).1.1, _⟩))
    rw [huv]; exact isQuad_mul_affine hu hv
  have hrk : ∀ a : Fin m_cur, quadRank (hq a) ≤ 2 := fun a => by
    rcases hfact (eCur a).1 (Finset.mem_filter.mp (eCur a).2).2 with ⟨u, v, hu, hv, huv⟩
    rw [quadRank_congr (hq a) (isQuad_mul_affine hu hv) huv]
    exact altRank_mul_affine_le_two hu hv
  let AffV := affineSubspace ↥V
  let Qspan := Submodule.span (ZMod 2) (Set.range q)
  let Hspan := Submodule.span (ZMod 2) (Set.range h)
  let Lspace := AffV ⊔ Qspan
  -- Every wire of `C.prog` restricted to `V` lies in `Lspace ⊔ Hspan`:
  have hwires : ∀ i : Fin ((n * n + n * n) + C.mcSize),
      pullAff 0 V.subtype ((progWireFun C.prog) i) ∈ Lspace ⊔ Hspan := by
    intro i
    by_cases hle : (progWireDepth C.prog) i ≤ j
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (hInv i hle))
    · have hi_ge : n * n + n * n ≤ i.1 := by
        by_contra hlt; push Not at hlt
        have h0 := progWireDepth_primary C.prog ⟨i.1, hlt⟩
        have hEq : (⟨i.1, Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)⟩ :
            Fin ((n * n + n * n) + C.mcSize)) = i := Fin.ext rfl
        rw [hEq] at h0; omega
      let g : Fin C.mcSize := ⟨i.1 - (n * n + n * n), by omega⟩
      have hg_eq : (⟨(n * n + n * n) + g.1, by omega⟩ : Fin ((n * n + n * n) + C.mcSize)) = i :=
        Fin.ext (by dsimp [g]; omega)
      by_cases hEq : (progWireDepth C.prog) i = j + 1
      · have hgCur : g ∈ Gcur := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hg_eq]; exact hEq⟩
        apply Submodule.mem_sup_left; apply Submodule.mem_sup_right
        refine Submodule.subset_span ⟨eCur.symm ⟨g, hgCur⟩, ?_⟩
        dsimp only [q]
        congr 1; congr 1
        apply Fin.ext
        have heq1 : (eCur (eCur.symm ⟨g, hgCur⟩)).1.1 = g.1 :=
          congrArg (fun x : ↥Gcur => x.1.1) (eCur.apply_symm_apply ⟨g, hgCur⟩)
        dsimp only
        rw [heq1]; exact congrArg Fin.val hg_eq
      · have hgHi : g ∈ Ghi := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hg_eq]; omega⟩
        apply Submodule.mem_sup_right
        refine Submodule.subset_span ⟨eHi.symm ⟨g, hgHi⟩, ?_⟩
        dsimp only [h]
        congr 1; congr 1
        apply Fin.ext
        have heq1 : (eHi (eHi.symm ⟨g, hgHi⟩)).1.1 = g.1 :=
          congrArg (fun x : ↥Ghi => x.1.1) (eHi.apply_symm_apply ⟨g, hgHi⟩)
        dsimp only
        rw [heq1]; exact congrArg Fin.val hg_eq
  -- Pull `mmQuadLin n n n` onto `Fin (n * n + n * n) → ZMod 2` and then onto `V`:
  let e := mmInputEquiv n n n
  let Qmap : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] F2Fun (Fin (n * n + n * n) → ZMod 2) :=
    (pullAff 0 e.symm.toLinearMap).comp (mmQuadLin n n n)
  let QmapV : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] F2Fun ↥V :=
    (pullAff 0 V.subtype).comp Qmap
  have hQ_le : LinearMap.range QmapV ≤ Lspace ⊔ Hspan := by
    -- Every coordinate output `f2mm n · idx` equals `Qmap (Matrix.single i j 1)`, hence lies in `Lspace ⊔ Hspan`!
    have hcoord_mem : ∀ i j : Fin n, QmapV (Matrix.single i j 1) ∈ Lspace ⊔ Hspan := by
      intro i j
      let idx : Fin (n * n) := ⟨i.1 * n + j.1, by nlinarith [i.isLt, j.isLt]⟩
      have hdiv : idx.1 / n = i.1 := by
        change (i.1 * n + j.1) / n = i.1
        rw [mul_comm i.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, add_zero]
      have hmod : idx.1 % n = j.1 := by
        change (i.1 * n + j.1) % n = j.1
        rw [mul_comm i.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have hpull_eq : Qmap (Matrix.single i j 1) =
          (fun x : Fin (n * n + n * n) → ZMod 2 => boolToZ2 (f2mm n (fun r => z2ToBool (x r)) idx)) := by
        have h1 := pullAff_f2mmRect_eq_mmQuad (p := n) (k := n) (q := n) idx
        have hi_eq : (⟨idx.1 / n, Nat.div_lt_of_lt_mul idx.isLt⟩ : Fin n) = i := Fin.ext hdiv
        have hj_eq : (⟨idx.1 % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = j := Fin.ext hmod
        rw [hi_eq, hj_eq] at h1
        funext x
        have h2 := congrFun h1 (e.symm x)
        simp only [Qmap, LinearMap.comp_apply, pullAff, zero_add, LinearEquiv.coe_toLinearMap,
          mmQuadLin_apply, e] at h2 ⊢
        simpa [f2mm] using h2.symm
      change pullAff 0 V.subtype (Qmap (Matrix.single i j 1)) ∈ Lspace ⊔ Hspan
      rw [hpull_eq]
      have hk_eq : (fun x : Fin (n * n + n * n) → ZMod 2 => boolToZ2 (f2mm n (fun r => z2ToBool (x r)) idx)) =
          (fun x => boolToZ2 ((C.outputs idx).eval (C.prog.evalWires (fun r => z2ToBool (x r))))) := by
        funext x; exact congrArg boolToZ2 (congrFun (hC (fun r => z2ToBool (x r))) idx).symm
      rw [hk_eq]
      exact pullAff_mcAffine_eval_mem_of_affDepth (le_trans le_sup_left le_sup_left)
        C.prog.evalWires (fun _ => 0) 0 (fun r _ => hwires r) (C.outputs idx)
        (Finset.sup_le fun _ _ => le_rfl)
    rintro _ ⟨M, rfl⟩
    have hM_decomp : M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : ZMod 2) := by
      ext i₀ j₀
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hj; simp [hj]
        · intro hj; exact absurd (Finset.mem_univ j₀) hj
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    rw [hM_decomp, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_sum]
      exact Submodule.sum_mem _ fun j _ => by
        rw [map_smul]
        exact Submodule.smul_mem _ _ (hcoord_mem i j)
  -- Quotient out `Lspace` to obtain `M0 := {M | QmapV M ∈ Lspace}` of dim `≥ n² - m_hi`:
  let π := (Submodule.mkQ Lspace).comp QmapV
  let M0 := LinearMap.ker π
  have hM0_dim : n * n ≤ Module.finrank (ZMod 2) M0 + m_hi := by
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hrn
    let genH0 : (Fin m_hi → ZMod 2) →ₗ[ZMod 2] F2Fun ↥V :=
      { toFun := fun v => ∑ b : Fin m_hi, v b • h b
        map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
    let genH := (Submodule.mkQ Lspace).comp genH0
    have hπ_le : LinearMap.range π ≤ LinearMap.range genH := by
      rintro _ ⟨M, rfl⟩
      rcases Submodule.mem_sup.mp (hQ_le ⟨M, rfl⟩) with ⟨l, hl, g, hg, hEq⟩
      have hg_mem : Submodule.mkQ Lspace g ∈ LinearMap.range genH := by
        clear hEq hl
        induction hg using Submodule.span_induction with
        | mem z hz =>
            rcases hz with ⟨b, rfl⟩
            refine ⟨Pi.single b 1, ?_⟩
            simp only [genH, genH0, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
            congr 1
            rw [Finset.sum_eq_single b]
            · simp
            · intro i _ hib; simp [Pi.single_eq_of_ne hib]
            · intro h; exact absurd (Finset.mem_univ b) h
        | zero => rw [map_zero]; exact Submodule.zero_mem _
        | add _ _ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
        | smul r _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih
      have hmk : π M = Submodule.mkQ Lspace g := by
        change Submodule.mkQ Lspace (QmapV M) = _
        have hl0 : Submodule.mkQ Lspace l = 0 := (Submodule.Quotient.mk_eq_zero Lspace).mpr hl
        rw [← hEq, map_add, hl0, zero_add]
      rw [hmk]; exact hg_mem
    have h1 := Submodule.finrank_mono hπ_le
    have h2 : Module.finrank (ZMod 2) (LinearMap.range genH) ≤ m_hi := by
      simpa using LinearMap.finrank_range_le genH
    change Module.finrank (ZMod 2) (LinearMap.range π) + Module.finrank (ZMod 2) M0 = n * n at hrn
    omega
  -- Choose a linear right-inverse section `φ : Matrix →ₗ (Fin m_cur → ZMod 2)` on `M0` (extended by 0 on a complement):
  let Gq : (Fin m_cur → ZMod 2) →ₗ[ZMod 2] F2Fun ↥V :=
    { toFun := fun v => ∑ a : Fin m_cur, v a • q a
      map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
  let ψ := (Submodule.mkQ AffV).comp Gq
  rcases Submodule.exists_isCompl (LinearMap.ker ψ) with ⟨S_sec, hS_sec⟩
  let ψ_res : ↥S_sec →ₗ[ZMod 2] LinearMap.range ψ :=
    { toFun := fun v => ⟨ψ v.1, ⟨v.1, rfl⟩⟩
      map_add' := fun _ _ => by apply Subtype.ext; exact map_add ψ _ _
      map_smul' := fun _ _ => by apply Subtype.ext; exact map_smul ψ _ _ }
  have hψ_bij : Function.Bijective ψ_res := by
    constructor
    · intro a b hab
      have h0 : ψ (a.1 - b.1) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val hab)
      have hmem : a.1 - b.1 ∈ LinearMap.ker ψ ⊓ S_sec := ⟨h0, Submodule.sub_mem S_sec a.2 b.2⟩
      rw [hS_sec.inf_eq_bot, Submodule.mem_bot] at hmem
      exact Subtype.ext (sub_eq_zero.mp hmem)
    · rintro ⟨_, ⟨v, rfl⟩⟩
      have htop : v ∈ LinearMap.ker ψ ⊔ S_sec := by rw [hS_sec.sup_eq_top]; exact Submodule.mem_top
      rcases Submodule.mem_sup.mp htop with ⟨k, hk, s, hs, rfl⟩
      refine ⟨⟨s, hs⟩, Subtype.ext ?_⟩
      change ψ s = ψ (k + s)
      rw [map_add, LinearMap.mem_ker.mp hk, zero_add]
  let ψ_inv : LinearMap.range ψ ≃ₗ[ZMod 2] ↥S_sec := (LinearEquiv.ofBijective ψ_res hψ_bij).symm
  have hM0_in_ψ : ∀ M ∈ M0, Submodule.mkQ AffV (QmapV M) ∈ LinearMap.range ψ := by
    intro M hM
    have hL : QmapV M ∈ Lspace := (Submodule.Quotient.mk_eq_zero Lspace).mp hM
    rcases Submodule.mem_sup.mp hL with ⟨a, ha, g, hg, hEq⟩
    have hg_mem : Submodule.mkQ AffV g ∈ LinearMap.range ψ := by
      clear hEq ha hL hM
      induction hg using Submodule.span_induction with
      | mem z hz =>
          rcases hz with ⟨t, rfl⟩
          refine ⟨Pi.single t 1, ?_⟩
          simp only [ψ, Gq, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
          congr 1
          rw [Finset.sum_eq_single t]
          · simp
          · intro i _ hit; simp [Pi.single_eq_of_ne hit]
          · intro h; exact absurd (Finset.mem_univ t) h
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
      | smul r _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih
    have hmk : Submodule.mkQ AffV (QmapV M) = Submodule.mkQ AffV g := by
      have ha0 : Submodule.mkQ AffV a = 0 := (Submodule.Quotient.mk_eq_zero AffV).mpr ha
      rw [← hEq, map_add, ha0, zero_add]
    rw [hmk]; exact hg_mem
  let φ0 : ↥M0 →ₗ[ZMod 2] (Fin m_cur → ZMod 2) :=
    { toFun := fun M => (ψ_inv ⟨Submodule.mkQ AffV (QmapV M.1), hM0_in_ψ M.1 M.2⟩).1
      map_add' := fun M₁ M₂ => by
        have harg : (⟨Submodule.mkQ AffV (QmapV (M₁ + M₂).1), hM0_in_ψ _ (M₁ + M₂).2⟩ : LinearMap.range ψ) =
            ⟨Submodule.mkQ AffV (QmapV M₁.1), hM0_in_ψ M₁.1 M₁.2⟩ +
            ⟨Submodule.mkQ AffV (QmapV M₂.1), hM0_in_ψ M₂.1 M₂.2⟩ := by
          apply Subtype.ext; simp [map_add]
        rw [harg, map_add]; rfl
      map_smul' := fun c M => by
        have harg : (⟨Submodule.mkQ AffV (QmapV (c • M).1), hM0_in_ψ _ (c • M).2⟩ : LinearMap.range ψ) =
            c • ⟨Submodule.mkQ AffV (QmapV M.1), hM0_in_ψ M.1 M.2⟩ := by
          apply Subtype.ext; simp [map_smul]
        rw [harg, map_smul]; rfl }
  -- Extend `φ0 : M0 →ₗ (Fin m_cur → ZMod 2)` to all matrices via a complement `M0_comp`:
  rcases Submodule.exists_isCompl M0 with ⟨M0_comp, hM0_compl⟩
  let projM0 : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] ↥M0 :=
    Submodule.projectionOnto M0 M0_comp hM0_compl
  let φ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] (Fin m_cur → ZMod 2) := φ0.comp projM0
  refine ⟨M0, φ, hM0_dim, fun M hM => ?_⟩
  have hproj : projM0 M = ⟨M, hM⟩ := Submodule.projectionOnto_apply_left hM0_compl ⟨M, hM⟩
  have hφ_eq : φ M = φ0 ⟨M, hM⟩ := by simp [φ, hproj]
  have hmk_eq : Submodule.mkQ AffV (QmapV M) = ψ (φ M) := by
    rw [hφ_eq]
    have h1 := ψ_inv.symm_apply_apply ⟨Submodule.mkQ AffV (QmapV M), hM0_in_ψ M hM⟩
    exact (congrArg Subtype.val h1).symm
  have hAff : QmapV M + ∑ a : Fin m_cur, φ M a • q a ∈ AffV := by
    have h0 : Submodule.mkQ AffV (QmapV M + Gq (φ M)) = 0 := by
      rw [map_add, hmk_eq]; change ψ (φ M) + ψ (φ M) = 0; exact mod_z2_add_self _
    exact (Submodule.Quotient.mk_eq_zero AffV).mp h0
  -- Bound `quadRank (QmapV M) ≤ 2 * hammingWeight (φ M)` and apply `altRank_interlacing_subspace`!
  have hsum_quad : IsQuad (∑ a ∈ (Finset.univ.filter fun a : Fin m_cur => φ M a ≠ 0), q a) := by
    refine Finset.induction_on (Finset.univ.filter fun a : Fin m_cur => φ M a ≠ 0) isQuad_zero ?_
    intro a s ha ih; rw [Finset.sum_insert ha]; exact isQuad_add (hq a) ih
  have hsum_rk : quadRank hsum_quad ≤ 2 * hammingWeight (φ M) := by
    unfold hammingWeight
    have hgen : ∀ (S : Finset (Fin m_cur)) (hSQ : IsQuad (∑ a ∈ S, q a)),
        quadRank hSQ ≤ 2 * S.card := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
          intro hSQ
          have h0 : polarForm hSQ = (0 : ↥V →ₗ[ZMod 2] ↥V →ₗ[ZMod 2] ZMod 2) := by
            apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
            change polarVal (∑ a ∈ (∅ : Finset (Fin m_cur)), q a) x y = 0; simp [polarVal]
          have hq0' : quadRank hSQ = 0 := (altRank_eq_zero_iff _).mpr h0
          omega
      | @insert a s ha ih =>
          intro hSQ
          have hsQ : IsQuad (∑ b ∈ s, q b) := by
            refine Finset.induction_on s isQuad_zero ?_
            intro b s' hb ih'; rw [Finset.sum_insert hb]; exact isQuad_add (hq b) ih'
          have hins : ∑ b ∈ insert a s, q b = q a + ∑ b ∈ s, q b := Finset.sum_insert ha
          have hpol : polarForm hSQ = polarForm (hq a) + polarForm hsQ := by
            apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
            change polarVal (∑ b ∈ insert a s, q b) x y = polarVal (q a) x y + polarVal (∑ b ∈ s, q b) x y
            rw [hins, polarVal_add]
          have hsub : quadRank hSQ ≤ quadRank (hq a) + quadRank hsQ := by
            unfold quadRank; rw [hpol]; exact altRank_add_le _ _
          have hrka := hrk a
          have hih := ih hsQ
          rw [Finset.card_insert_of_notMem ha]
          omega
    exact hgen _ hsum_quad
  have hsum_eq : ∑ a : Fin m_cur, φ M a • q a =
      ∑ a ∈ (Finset.univ.filter fun a : Fin m_cur => φ M a ≠ 0), q a := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin m_cur => φ M a ≠ 0)]
    have h1 : ∑ a ∈ (Finset.univ.filter fun a : Fin m_cur => φ M a ≠ 0), φ M a • q a =
        ∑ a ∈ (Finset.univ.filter fun a : Fin m_cur => φ M a ≠ 0), q a :=
      Finset.sum_congr rfl fun a ha => by
        rcases z2_eq_zero_or_one (φ M a) with h0 | h1
        · exact absurd h0 (Finset.mem_filter.mp ha).2
        · rw [h1, one_smul]
    have h2 : ∑ a ∈ (Finset.univ.filter fun a : Fin m_cur => ¬ φ M a ≠ 0), φ M a • q a = 0 :=
      Finset.sum_eq_zero fun a ha => by rw [not_not.mp (Finset.mem_filter.mp ha).2, zero_smul]
    rw [h1, h2, add_zero]
  have hQM_quad : IsQuad (Qmap M) := pullAff_isQuad 0 e.symm.toLinearMap (mmQuad_isQuad (k := n) M)
  have hQMV_quad : IsQuad (QmapV M) := pullAff_isQuad 0 V.subtype hQM_quad
  have hpol_eq : polarForm hQMV_quad = polarForm hsum_quad := by
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    rw [hsum_eq] at hAff
    have h0 := polarVal_zero_of_mem_affine hAff x y
    rw [polarVal_add] at h0
    exact (z2_eq_iff_add_eq_zero _ _).mpr h0
  have hrk_QMV : quadRank hQMV_quad ≤ 2 * hammingWeight (φ M) := by
    have hEq : quadRank hQMV_quad = quadRank hsum_quad := by unfold quadRank; rw [hpol_eq]
    omega
  -- Interlacing on `V ≤ Fin (n*n + n*n) → ZMod 2` (codim `t`):
  have hQM_rk : quadRank hQM_quad = 2 * n * M.rank := by
    have hpol_QM : polarForm hQM_quad = pullBilin e.symm.toLinearMap (polarForm (mmQuad_isQuad (k := n) M)) := by
      apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
      exact pullAff_polarVal 0 e.symm.toLinearMap (mmQuad_isQuad (k := n) M) x y
    have hle1 : altRank (polarForm hQM_quad) ≤ altRank (polarForm (mmQuad_isQuad (k := n) M)) := by
      rw [hpol_QM]; exact altRank_pullBilin_le _ _
    have hle2 : altRank (polarForm (mmQuad_isQuad (k := n) M)) ≤ altRank (polarForm hQM_quad) := by
      have hback : polarForm (mmQuad_isQuad (k := n) M) = pullBilin e.toLinearMap (polarForm hQM_quad) := by
        apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
        rw [hpol_QM]; simp [pullBilin]
      rw [hback]; exact altRank_pullBilin_le _ _
    have hEq : quadRank hQM_quad = quadRank (mmQuad_isQuad (k := n) M) := le_antisymm hle1 hle2
    rw [hEq, mmQuad_quadRank_eq]
  have hpull_V : pullBilin V.subtype (polarForm hQM_quad) = polarForm hQMV_quad := by
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    exact (pullAff_polarVal 0 V.subtype hQM_quad x y).symm
  have hcodV : Module.finrank (ZMod 2) V + t = Module.finrank (ZMod 2) (Fin (n * n + n * n) → ZMod 2) := by
    rw [Module.finrank_fin_fun]; exact ht
  have hint := altRank_interlacing_subspace (polarForm hQM_quad) V t hcodV
  rw [hpull_V] at hint
  change quadRank hQM_quad ≤ quadRank hQMV_quad + 2 * t at hint
  rw [hQM_rk] at hint
  have h2n : 2 * n * M.rank = 2 * (n * M.rank) := by ring
  omega

/-- **Restricted Layer Average-Weight Coding Floor (`f2mm_restricted_layer_avg_weight_floor`):**
On any codim-`t` subspace `V` where depth-`≤ j` wires are affine, for ANY `r < n` satisfying
`progGtLayerCount C.prog (j + 1) + Nat.clog 2 (4 * n) ≤ (n - r) ^ 2`:
**`2 * n * r ≤ progLayerCount C.prog (j + 1) + 2 * t`**! -/
theorem f2mm_restricted_layer_avg_weight_floor {n t j r : ℕ} (hn : 1 ≤ n) (hr : r < n)
    (C : MCCircuit (n * n + n * n) (n * n)) (hC : C.computes (f2mm n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (ht : Module.finrank (ZMod 2) V + t = n * n + n * n)
    (hInv : ∀ i : Fin ((n * n + n * n) + C.mcSize), (progWireDepth C.prog) i ≤ j →
      pullAff 0 V.subtype ((progWireFun C.prog) i) ∈ affineSubspace ↥V)
    (hcond : (progGtLayerCount C.prog) (j + 1) + Nat.clog 2 (4 * n) ≤ (n - r) ^ 2) :
    2 * n * r ≤ (progLayerCount C.prog) (j + 1) + 2 * t := by
  classical
  let m_cur := (progLayerCount C.prog) (j + 1)
  let m_hi := (progGtLayerCount C.prog) (j + 1)
  rcases f2mm_restricted_layer_linMap hn C hC V ht hInv with ⟨M0, φ, hM0_dim, hwt_ge⟩
  let M0set : Finset (Matrix (Fin n) (Fin n) (ZMod 2)) := Finset.univ.filter fun M => M ∈ M0
  have hM0_card : M0set.card = 2 ^ Module.finrank (ZMod 2) M0 := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥M0)
    rw [ZMod.card 2] at h1
    rw [← h1, ← Finset.card_univ]
    refine Finset.card_bij (fun M hM => ⟨M, (Finset.mem_filter.mp hM).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun M _ => ⟨M.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.2⟩, rfl⟩)
  have havg := linear_map_sum_hammingWeight_le M0 φ
  dsimp only at havg
  -- Partition `M0set` into `Low := {M ∈ M0set | M.rank ≤ r}` and `High := {M ∈ M0set | r + 1 ≤ M.rank}`:
  let Low := M0set.filter fun M => M.rank ≤ r
  let High := M0set.filter fun M => ¬ M.rank ≤ r
  have hpart : Low.card + High.card = M0set.card :=
    Finset.card_filter_add_card_filter_not (s := M0set) (p := fun M => M.rank ≤ r)
  -- `Low.card * (r + 1) ≤ M0set.card` via `card_matrix_rank_le` and `hcond`:
  have hLow_le : Low.card * (r + 1) ≤ M0set.card := by
    have hLow_all : Low.card ≤ 4 * 2 ^ (2 * n * r - r * r) := by
      calc Low.card
          ≤ (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) (ZMod 2) => M.rank ≤ r).card :=
            Finset.card_le_card fun M hM =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hM).2⟩
        _ ≤ 4 * 2 ^ (2 * n * r - r * r) := card_matrix_rank_le n r (le_of_lt hr)
    have h4n : 4 * n ≤ 2 ^ Nat.clog 2 (4 * n) := Nat.le_pow_clog (by omega) (4 * n)
    have hsq_id : (2 * n * r - r * r) + (n - r) ^ 2 = n * n := by
      have hrle : r ≤ n := le_of_lt hr
      have hrr : r * r ≤ 2 * n * r := by nlinarith
      have h1 : r + (n - r) = n := Nat.add_sub_cancel' hrle
      have h2 : 2 * n * r + (n - r) ^ 2 = n * n + r * r := by
        have hsq : (n - r) ^ 2 = (n - r) * (n - r) := sq (n - r)
        rw [hsq]
        have h3 : (r + (n - r)) * (r + (n - r)) = n * n := by rw [h1]
        have h4 : 2 * (r + (n - r)) * r = 2 * n * r := by rw [h1]
        nlinarith
      omega
    have hexp : (2 * n * r - r * r) + Nat.clog 2 (4 * n) ≤ Module.finrank (ZMod 2) M0 := by
      omega
    calc Low.card * (r + 1)
        ≤ (4 * 2 ^ (2 * n * r - r * r)) * n := Nat.mul_le_mul hLow_all (by omega)
      _ = (4 * n) * 2 ^ (2 * n * r - r * r) := by ring
      _ ≤ 2 ^ Nat.clog 2 (4 * n) * 2 ^ (2 * n * r - r * r) := Nat.mul_le_mul_right _ h4n
      _ = 2 ^ ((2 * n * r - r * r) + Nat.clog 2 (4 * n)) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ Module.finrank (ZMod 2) M0 := Nat.pow_le_pow_right (by omega) hexp
      _ = M0set.card := hM0_card.symm
  -- Lower bound `∑ M ∈ M0set, (hammingWeight (φ M) + t) ≥ High.card * (n * (r + 1)) ≥ M0set.card * (n * r)`:
  have hsum_lb : M0set.card * (n * r) ≤ ∑ M ∈ M0set, (hammingWeight (φ M) + t) := by
    have hHigh_lb : High.card * (n * (r + 1)) ≤ ∑ M ∈ High, (hammingWeight (φ M) + t) := by
      calc High.card * (n * (r + 1))
          = ∑ _M ∈ High, (n * (r + 1)) := by simp
        _ ≤ ∑ M ∈ High, (hammingWeight (φ M) + t) := by
            refine Finset.sum_le_sum fun M hM => ?_
            have hM0 : M ∈ M0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hM).1).2
            have hrgt : r + 1 ≤ M.rank := by
              have := (Finset.mem_filter.mp hM).2; omega
            exact le_trans (Nat.mul_le_mul_left n hrgt) (hwt_ge M hM0)
    have hHigh_le_all : ∑ M ∈ High, (hammingWeight (φ M) + t) ≤ ∑ M ∈ M0set, (hammingWeight (φ M) + t) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hM0_le_High : M0set.card * r ≤ High.card * (r + 1) := by
      have h1 : M0set.card * (r + 1) = Low.card * (r + 1) + High.card * (r + 1) := by
        rw [← add_mul, hpart]
      have h2 : M0set.card * (r + 1) = M0set.card * r + M0set.card := by ring
      omega
    calc M0set.card * (n * r)
        = n * (M0set.card * r) := by ring
      _ ≤ n * (High.card * (r + 1)) := Nat.mul_le_mul_left n hM0_le_High
      _ = High.card * (n * (r + 1)) := by ring
      _ ≤ ∑ M ∈ High, (hammingWeight (φ M) + t) := hHigh_lb
      _ ≤ ∑ M ∈ M0set, (hammingWeight (φ M) + t) := hHigh_le_all
  -- Combine with `2 * ∑ wt ≤ m_cur * M0set.card` and cancel `M0set.card > 0`!
  have hsum_ub : 2 * ∑ M ∈ M0set, (hammingWeight (φ M) + t) ≤ (m_cur + 2 * t) * M0set.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_add]
    have hlin : (m_cur + 2 * t) * M0set.card = m_cur * M0set.card + 2 * (M0set.card * t) := by ring
    rw [hlin]
    exact Nat.add_le_add_right havg _
  have hmul_le : (2 * n * r) * M0set.card ≤ (m_cur + 2 * t) * M0set.card := by
    calc (2 * n * r) * M0set.card
        = 2 * (M0set.card * (n * r)) := by ring
      _ ≤ 2 * ∑ M ∈ M0set, (hammingWeight (φ M) + t) := Nat.mul_le_mul_left 2 hsum_lb
      _ ≤ (m_cur + 2 * t) * M0set.card := hsum_ub
  have hM0_pos : 0 < M0set.card := by rw [hM0_card]; exact Nat.pow_pos (by omega)
  exact Nat.le_of_mul_le_mul_right hmul_le hM0_pos

/-- **Single-Layer Quadratic Step (`f2mm_layer_quad_step`):**
From `f2mm_restricted_layer_avg_weight_floor` at layer `j + 1` (with `t ≤ S_j` and
`Δ := (C.mcSize - n ^ 2) + 2 * n + Nat.clog 2 (4 * n)`):
1. Letting `u := Nat.sqrt (m_hi + Nat.clog 2 (4 * n))`, we have
   `(n - u) ^ 2 ≤ S_j + Δ` AND `S_{j+1} ≤ 2 * n * (n - u) + (C.mcSize - n ^ 2) + Nat.clog 2 (4 * n)`!
2. In particular, if `Δ < n ^ 2`, then `(S_{j+1} + Δ) ^ 2 ≤ 16 * n ^ 2 * (S_j + Δ)`! -/
lemma f2mm_layer_quad_step {n t j : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n * n + n * n) (n * n)) (hC : C.computes (f2mm n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (ht : Module.finrank (ZMod 2) V + t = n * n + n * n)
    (ht_le : t ≤ (progLeLayerCount C.prog) j)
    (hInv : ∀ i : Fin ((n * n + n * n) + C.mcSize), (progWireDepth C.prog) i ≤ j →
      pullAff 0 V.subtype ((progWireFun C.prog) i) ∈ affineSubspace ↥V) :
    let m := C.mcSize
    let S_j := (progLeLayerCount C.prog) j
    let S_j1 := (progLeLayerCount C.prog) (j + 1)
    let m_hi := (progGtLayerCount C.prog) (j + 1)
    let L := Nat.clog 2 (4 * n)
    let u := Nat.sqrt (m_hi + L)
    (n - u) ^ 2 ≤ S_j + (m - n ^ 2) + 2 * n + L ∧
    S_j1 ≤ 2 * n * (n - u) + (m - n ^ 2) + L ∧
    (u ≤ n → u ^ 2 ≤ m_hi + L) := by
  intro m S_j S_j1 m_hi L u
  have hm_ge : n ^ 2 ≤ m := by
    have h := mc_f2mm_ge_two_n2_sub_n hn C hC
    have hnn : n ≤ n ^ 2 := by nlinarith
    omega
  have hpart : S_j + (progLayerCount C.prog) (j + 1) + m_hi = m := by
    have h1 := progLeLayerCount_succ C.prog j
    have h2 := progLeLayerCount_add_gtLayerCount C.prog (j + 1)
    omega
  have hS1_eq : S_j1 + m_hi = m := progLeLayerCount_add_gtLayerCount C.prog (j + 1)
  have hu_le : u ^ 2 ≤ m_hi + L := by rw [sq]; exact Nat.sqrt_le (m_hi + L)
  have hu_lt : m_hi + L < (u + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt (m_hi + L); rw [sq]; exact this
  by_cases hun : n ≤ u
  · have hnu0 : n - u = 0 := Nat.sub_eq_zero_of_le hun
    have hn2_le : n ^ 2 ≤ m_hi + L :=
      le_trans (Nat.pow_le_pow_left hun 2) hu_le
    refine ⟨by rw [hnu0]; simp, ?_, fun _ => hu_le⟩
    rw [hnu0, mul_zero, zero_add]
    omega
  · push Not at hun
    let r := n - (u + 1)
    have hr_lt : r < n := by omega
    have hnr_eq : n - r = u + 1 := by omega
    have hcond : m_hi + L ≤ (n - r) ^ 2 := by rw [hnr_eq]; omega
    have hfl := f2mm_restricted_layer_avg_weight_floor hn hr_lt C hC V ht hInv hcond
    dsimp only [r] at hfl
    -- `2 * n * (n - u - 1) ≤ m_cur + 2 * t ≤ m + S_j - m_hi`:
    have h1 : 2 * n * (n - (u + 1)) + m_hi ≤ m + S_j := by omega
    have hnu : (n - u) ^ 2 ≤ S_j + (m - n ^ 2) + 2 * n + L := by
      have hsub1 : n - (u + 1) + (u + 1) = n := Nat.sub_add_cancel (by omega)
      have hsub2 : (n - u) + u = n := Nat.sub_add_cancel (le_of_lt hun)
      have hid : (n - u) ^ 2 + 2 * n * u = n ^ 2 + u ^ 2 := by
        calc (n - u) ^ 2 + 2 * n * u
            = (n - u) ^ 2 + 2 * ((n - u) + u) * u := by rw [hsub2]
          _ = ((n - u) + u) ^ 2 + u ^ 2 := by ring
          _ = n ^ 2 + u ^ 2 := by rw [hsub2]
      have hid2 : 2 * n * (n - (u + 1)) + 2 * n * u + 2 * n = 2 * n ^ 2 := by
        calc 2 * n * (n - (u + 1)) + 2 * n * u + 2 * n
            = 2 * n * (n - (u + 1) + (u + 1)) := by ring
          _ = 2 * n * n := by rw [hsub1]
          _ = 2 * n ^ 2 := by ring
      omega
    have hS1_ub : S_j1 ≤ 2 * n * (n - u) + (m - n ^ 2) + L := by
      have hsub2 : (n - u) + u = n := Nat.sub_add_cancel (le_of_lt hun)
      have hdiff : n ^ 2 ≤ u ^ 2 + 2 * n * (n - u) := by
        have hid : n ^ 2 + (n - u) ^ 2 = u ^ 2 + 2 * n * (n - u) := by
          calc n ^ 2 + (n - u) ^ 2
              = ((n - u) + u) ^ 2 + (n - u) ^ 2 := by rw [hsub2]
            _ = u ^ 2 + 2 * ((n - u) + u) * (n - u) := by ring
            _ = u ^ 2 + 2 * n * (n - u) := by rw [hsub2]
        omega
      omega
    exact ⟨hnu, hS1_ub, fun _ => hu_le⟩

/-- **Track 3C — All-`n` All-`d` Layer-Peeling Master Inequality (`f2mm_master_size_multDepth_ineq`):**
For every `n ≥ 1` and every unrestricted non-bilinear `AND/XOR/1` circuit `C` computing `F2MM_n`
with multiplicative depth `d := mcCircuit_multDepth C`:
`n ^ 2 ≤ 16 ^ (2 ^ d - 1) * ((C.mcSize - n ^ 2) + 2 * n + Nat.clog 2 (4 * n))`
(no side conditions beyond `n ≥ 1`; note that because `mc_f2mm_ge_two_n2_sub_n` already gives
`C.mcSize ≥ 2 * n ^ 2 - n`, the `Δ ≥ n ^ 2` branch always applies for `F2MM_n`). -/
theorem f2mm_master_size_multDepth_ineq {n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n * n + n * n) (n * n)) (hC : C.computes (f2mm n)) :
    n ^ 2 ≤
      16 ^ (2 ^ mcCircuit_multDepth C - 1) *
        ((C.mcSize - n ^ 2) + 2 * n + Nat.clog 2 (4 * n)) := by
  classical
  let m := C.mcSize
  let d := mcCircuit_multDepth C
  let L := Nat.clog 2 (4 * n)
  let Δ := (m - n ^ 2) + 2 * n + L
  by_cases hΔ_ge : n ^ 2 ≤ Δ
  · calc n ^ 2 ≤ Δ := hΔ_ge
      _ = 1 * Δ := (Nat.one_mul Δ).symm
      _ ≤ 16 ^ (2 ^ d - 1) * Δ := Nat.mul_le_mul_right Δ (Nat.one_le_pow _ _ (by omega))
  push Not at hΔ_ge
  have hm_ge : n ^ 2 ≤ m := by
    have h := mc_f2mm_ge_two_n2_sub_n hn C hC
    have hnn : n ≤ n ^ 2 := by nlinarith
    omega
  -- Induct on layer `j = 0, 1, ..., d`, maintaining a codim-`t` subspace `V` killing depth `≤ j`
  -- with `t ≤ S_j` and `(S_j + Δ) ^ (2^j) ≤ (16 * n^2) ^ (2^j - 1) * Δ`!
  have hind : ∀ j : ℕ, ∃ (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) (t : ℕ),
      Module.finrank (ZMod 2) V + t = n * n + n * n ∧
      t ≤ (progLeLayerCount C.prog) j ∧
      (∀ i : Fin ((n * n + n * n) + C.mcSize), (progWireDepth C.prog) i ≤ j →
        pullAff 0 V.subtype ((progWireFun C.prog) i) ∈ affineSubspace ↥V) ∧
      ((progLeLayerCount C.prog) j + Δ) ^ (2 ^ j) ≤ (16 * n ^ 2) ^ (2 ^ j - 1) * Δ := by
    intro j
    induction j with
    | zero =>
        refine ⟨⊤, 0, by simp, by simp, ?_, ?_⟩
        · intro i hi
          have hi_lt : i.1 < n * n + n * n := by
            by_contra hge; push Not at hge
            let g : Fin C.mcSize := ⟨i.1 - (n * n + n * n), by omega⟩
            have hg_eq : (⟨(n * n + n * n) + g.1, by omega⟩ :
                Fin ((n * n + n * n) + C.mcSize)) = i := Fin.ext (by dsimp [g]; omega)
            have hpos := progWireDepth_gate_pos C.prog g
            rw [hg_eq] at hpos; omega
          have hprim : ∀ (k : ℕ) (P : MCProgram (n * n + n * n) k) (r : Fin (n * n + n * n)),
              progWireFun P ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩ = fun x => x r := by
            intro k P
            induction P with
            | nil => intro r; funext x; simp [progWireFun, MCProgram.evalWires]
            | @snoc k' prev gate ihp =>
                intro r; funext x
                have hcast : (⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right (n * n + n * n) (k' + 1))⟩ :
                    Fin ((n * n + n * n) + (k' + 1))) =
                  (⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right (n * n + n * n) k')⟩ :
                    Fin ((n * n + n * n) + k')).castSucc := rfl
                rw [hcast]
                have h1 : progWireFun (MCProgram.snoc prev gate)
                    (⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right (n * n + n * n) k')⟩ :
                      Fin ((n * n + n * n) + k')).castSucc x =
                    progWireFun prev ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right (n * n + n * n) k')⟩ x := by
                  change boolToZ2 (Fin.snoc (α := fun _ => Bool) (prev.evalWires (fun l => z2ToBool (x l))) _
                    (⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right (n * n + n * n) k')⟩ :
                      Fin ((n * n + n * n) + k')).castSucc) = _
                  rw [Fin.snoc_castSucc]; rfl
                rw [h1, ihp r]
          have hi_eq : (⟨i.1, Nat.lt_of_lt_of_le hi_lt (Nat.le_add_right _ _)⟩ :
              Fin ((n * n + n * n) + C.mcSize)) = i := Fin.ext rfl
          rw [← hi_eq, hprim C.mcSize C.prog ⟨i.1, hi_lt⟩]
          exact ⟨(LinearMap.proj ⟨i.1, hi_lt⟩).comp (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)).subtype,
            0, fun v => by simp [pullAff]⟩
        · rw [progLeLayerCount_zero]; simp
    | succ j ih =>
        rcases ih with ⟨V, t, ht_eq, ht_le, hInv, hbound⟩
        rcases f2mm_layer_quad_step hn C hC V ht_eq ht_le hInv with ⟨hnu, hS1_ub, _⟩
        let S_j := (progLeLayerCount C.prog) j
        let S_j1 := (progLeLayerCount C.prog) (j + 1)
        let u := Nat.sqrt ((progGtLayerCount C.prog) (j + 1) + L)
        -- Step 1: `(S_{j+1} + Δ) ^ 2 ≤ 16 * n ^ 2 * (S_j + Δ)`:
        have hstep_sq : (S_j1 + Δ) ^ 2 ≤ 16 * n ^ 2 * (S_j + Δ) := by
          have hlin : S_j1 + Δ ≤ 2 * n * (n - u) + 2 * Δ := by
            dsimp only [Δ, m, L, S_j1, u]; omega
          have hsq1 : (S_j1 + Δ) ^ 2 ≤ 2 * (2 * n * (n - u)) ^ 2 + 2 * (2 * Δ) ^ 2 := by
            have h1 : (S_j1 + Δ) ^ 2 ≤ (2 * n * (n - u) + 2 * Δ) ^ 2 := Nat.pow_le_pow_left hlin 2
            have h2 : (2 * n * (n - u) + 2 * Δ) ^ 2 ≤ 2 * (2 * n * (n - u)) ^ 2 + 2 * (2 * Δ) ^ 2 := by
              have hZ : (((2 * n * (n - u) + 2 * Δ : ℕ) : ℤ) ^ 2) ≤
                  2 * ((2 * n * (n - u) : ℕ) : ℤ) ^ 2 + 2 * ((2 * Δ : ℕ) : ℤ) ^ 2 := by
                push_cast
                nlinarith [sq_nonneg ((2 * (n : ℤ) * ((n - u : ℕ) : ℤ)) - 2 * (Δ : ℤ))]
              exact_mod_cast hZ
            exact le_trans h1 h2
          have hterm1 : 2 * (2 * n * (n - u)) ^ 2 ≤ 8 * n ^ 2 * (S_j + Δ) := by
            have hnu' : (n - u) ^ 2 ≤ S_j + Δ := by dsimp only [Δ, m, L, S_j, u]; omega
            have heq : 2 * (2 * n * (n - u)) ^ 2 = 8 * n ^ 2 * (n - u) ^ 2 := by ring
            rw [heq]; exact Nat.mul_le_mul_left _ hnu'
          have hterm2 : 2 * (2 * Δ) ^ 2 ≤ 8 * n ^ 2 * (S_j + Δ) := by
            have hΔ_le_X : Δ ≤ S_j + Δ := Nat.le_add_left Δ S_j
            have hΔ2 : Δ ^ 2 ≤ n ^ 2 * (S_j + Δ) := by
              calc Δ ^ 2 = Δ * Δ := sq Δ
                _ ≤ n ^ 2 * (S_j + Δ) := Nat.mul_le_mul (le_of_lt hΔ_ge) hΔ_le_X
            have heq : 2 * (2 * Δ) ^ 2 = 8 * Δ ^ 2 := by ring
            rw [heq]
            calc 8 * Δ ^ 2 ≤ 8 * (n ^ 2 * (S_j + Δ)) := Nat.mul_le_mul_left 8 hΔ2
              _ = 8 * n ^ 2 * (S_j + Δ) := by ring
          calc (S_j1 + Δ) ^ 2
              ≤ 2 * (2 * n * (n - u)) ^ 2 + 2 * (2 * Δ) ^ 2 := hsq1
            _ ≤ 8 * n ^ 2 * (S_j + Δ) + 8 * n ^ 2 * (S_j + Δ) := Nat.add_le_add hterm1 hterm2
            _ = 16 * n ^ 2 * (S_j + Δ) := by ring
        -- Step 2: Raise to `2^j` to advance the double-exponential induction!
        have hnext_bound : (S_j1 + Δ) ^ (2 ^ (j + 1)) ≤ (16 * n ^ 2) ^ (2 ^ (j + 1) - 1) * Δ := by
          have hpow2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
          have hpos2j : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by omega)
          have hexp_eq : 2 ^ j + (2 ^ j - 1) = 2 ^ (j + 1) - 1 := by omega
          calc (S_j1 + Δ) ^ (2 ^ (j + 1))
              = ((S_j1 + Δ) ^ 2) ^ (2 ^ j) := by rw [hpow2, pow_mul]
            _ ≤ (16 * n ^ 2 * (S_j + Δ)) ^ (2 ^ j) := Nat.pow_le_pow_left hstep_sq _
            _ = (16 * n ^ 2) ^ (2 ^ j) * (S_j + Δ) ^ (2 ^ j) := mul_pow _ _ _
            _ ≤ (16 * n ^ 2) ^ (2 ^ j) * ((16 * n ^ 2) ^ (2 ^ j - 1) * Δ) :=
                Nat.mul_le_mul_left _ hbound
            _ = ((16 * n ^ 2) ^ (2 ^ j) * (16 * n ^ 2) ^ (2 ^ j - 1)) * Δ := by ring
            _ = (16 * n ^ 2) ^ (2 ^ (j + 1) - 1) * Δ := by rw [← pow_add, hexp_eq]
        -- Step 3: Kill layer `j + 1` with `greedy_affine_layer1_kill`:
        rcases greedy_affine_layer1_kill C.prog V j hInv with ⟨V', _, hdim_V', hInv'⟩
        have hV'_le : Module.finrank (ZMod 2) V' ≤ n * n + n * n := by
          simpa using Submodule.finrank_le V'
        have hS_succ := progLeLayerCount_succ C.prog j
        exact ⟨V', (n * n + n * n) - Module.finrank (ZMod 2) V', by omega, by omega, hInv', hnext_bound⟩
  -- Instantiate at `j = d`: since `progLeLayerCount C.prog d = m ≥ n ^ 2`, cancel `(n ^ 2) ^ (2 ^ d - 1)`!
  rcases hind d with ⟨_, _, _, _, _, hfinal⟩
  have hmd : progLeLayerCount C.prog d = m := progLeLayerCount_multDepth C.prog
  rw [hmd] at hfinal
  have hpos2d : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by omega)
  have h1 : (n ^ 2) ^ (2 ^ d - 1) * n ^ 2 ≤ (n ^ 2) ^ (2 ^ d - 1) * (16 ^ (2 ^ d - 1) * Δ) := by
    calc (n ^ 2) ^ (2 ^ d - 1) * n ^ 2
        = (n ^ 2) ^ (2 ^ d) := by rw [← pow_succ, Nat.sub_add_cancel hpos2d]
      _ ≤ (m + Δ) ^ (2 ^ d) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (16 * n ^ 2) ^ (2 ^ d - 1) * Δ := hfinal
      _ = (n ^ 2) ^ (2 ^ d - 1) * (16 ^ (2 ^ d - 1) * Δ) := by rw [mul_pow]; ring
  have hpos_n2 : 0 < (n ^ 2) ^ (2 ^ d - 1) := Nat.pow_pos (by nlinarith)
  exact Nat.le_of_mul_le_mul_left h1 hpos_n2

/-- **Constant-Depth `(1 + c_d) n² - O(n)` Linear Floor (`f2mm_const_multDepth_linear_floor`):**
For every constant multiplicative depth `d ≥ 1` and every `n ≥ 1`, every unrestricted `AND/XOR/1`
circuit `C` computing `F2MM_n` with `mcCircuit_multDepth C ≤ d` satisfies:
`(16 ^ (2 ^ d - 1) + 1) * n ^ 2 ≤ 16 ^ (2 ^ d - 1) * (C.mcSize + 2 * n + Nat.clog 2 (4 * n))`
(numerically subsumed by Track 1B's `mc_f2mm_ge_two_n2_sub_n`, which is also used inside the proof). -/
theorem f2mm_const_multDepth_linear_floor {d n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n * n + n * n) (n * n)) (hC : C.computes (f2mm n))
    (hdepth : mcCircuit_multDepth C ≤ d) :
    (16 ^ (2 ^ d - 1) + 1) * n ^ 2 ≤
      16 ^ (2 ^ d - 1) * (C.mcSize + 2 * n + Nat.clog 2 (4 * n)) := by
  have hM := f2mm_master_size_multDepth_ineq hn C hC
  have hm_ge : n ^ 2 ≤ C.mcSize := by
    have h := mc_f2mm_ge_two_n2_sub_n hn C hC
    have hnn : n ≤ n ^ 2 := by nlinarith
    omega
  have hpow_mono : 16 ^ (2 ^ mcCircuit_multDepth C - 1) ≤ 16 ^ (2 ^ d - 1) := by
    apply Nat.pow_le_pow_right (by omega)
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hdepth) 1
  have h1 : n ^ 2 ≤ 16 ^ (2 ^ d - 1) * ((C.mcSize - n ^ 2) + 2 * n + Nat.clog 2 (4 * n)) :=
    le_trans hM (Nat.mul_le_mul_right _ hpow_mono)
  have hadd : (C.mcSize - n ^ 2) + n ^ 2 = C.mcSize := Nat.sub_add_cancel hm_ge
  have hlin : 16 ^ (2 ^ d - 1) * (C.mcSize + 2 * n + Nat.clog 2 (4 * n)) =
      16 ^ (2 ^ d - 1) * n ^ 2 + 16 ^ (2 ^ d - 1) * ((C.mcSize - n ^ 2) + 2 * n + Nat.clog 2 (4 * n)) := by
    have : C.mcSize + 2 * n + Nat.clog 2 (4 * n) =
        n ^ 2 + ((C.mcSize - n ^ 2) + 2 * n + Nat.clog 2 (4 * n)) := by omega
    rw [this, mul_add]
  rw [add_mul, one_mul, hlin]
  exact Nat.add_le_add_left h1 _

/-- **Sharper Direct Depth-2 Layer-Peeling Floor (`f2mm_multDepth2_linear_floor`):**
Via direct 2-layer Cauchy–Schwarz optimization (`1393/1189 = 1.17157275... ≈ 4 - 2√2 = 1.17157287...`),
EVERY multiplicative-depth-`≤ 2` unrestricted `AND/XOR/1` circuit `C` computing `F2MM_n` (`n ≥ 1`)
satisfies:
**`1393 * n ^ 2 ≤ 1189 * C.mcSize + 41 * (24 * n + 17 * n * (Nat.sqrt (Nat.clog 2 (4 * n)) + 1) + 21 * Nat.clog 2 (4 * n))`**! -/
theorem f2mm_multDepth2_linear_floor {n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n * n + n * n) (n * n)) (hC : C.computes (f2mm n))
    (hd : mcCircuit_multDepth C ≤ 2) :
    1393 * n ^ 2 ≤
      1189 * C.mcSize +
        41 * (24 * n + 17 * n * (Nat.sqrt (Nat.clog 2 (4 * n)) + 1) + 21 * Nat.clog 2 (4 * n)) := by
  classical
  let m := C.mcSize
  let L := Nat.clog 2 (4 * n)
  let sL := Nat.sqrt L + 1
  have hm_ge : n ^ 2 ≤ m := by
    have h := mc_f2mm_ge_two_n2_sub_n hn C hC
    have hnn : n ≤ n ^ 2 := by nlinarith
    omega
  by_cases hnsL : n ≤ sL
  · -- Tiny `n`: `204 * n^2 ≤ 41 * 17 * n * sL` holds directly!
    have hn2 : n ^ 2 ≤ n * sL := by rw [sq]; exact Nat.mul_le_mul_left n hnsL
    have h1189 : 1189 * n ^ 2 ≤ 1189 * m := Nat.mul_le_mul_left 1189 hm_ge
    have h17 : 17 * n * sL = 17 * (n * sL) := by ring
    dsimp only [m, sL, L] at hn2 h1189 h17
    omega
  push Not at hnsL
  -- Layer 0 invariant (`V0 = ⊤`, `t = 0`):
  have hInv0 : ∀ i : Fin ((n * n + n * n) + C.mcSize), (progWireDepth C.prog) i ≤ 0 →
      pullAff 0 (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)).subtype ((progWireFun C.prog) i) ∈
        affineSubspace ↥(⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) := by
    intro i hi
    have hi_lt : i.1 < n * n + n * n := by
      by_contra hge; push Not at hge
      let g : Fin C.mcSize := ⟨i.1 - (n * n + n * n), by omega⟩
      have hg_eq : (⟨(n * n + n * n) + g.1, by omega⟩ :
          Fin ((n * n + n * n) + C.mcSize)) = i := Fin.ext (by dsimp [g]; omega)
      have hpos := progWireDepth_gate_pos C.prog g
      rw [hg_eq] at hpos; omega
    have hprim : ∀ (k : ℕ) (P : MCProgram (n * n + n * n) k) (r : Fin (n * n + n * n)),
        progWireFun P ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩ = fun x => x r := by
      intro k P
      induction P with
      | nil => intro r; funext x; simp [progWireFun, MCProgram.evalWires]
      | @snoc k' prev gate ihp =>
          intro r; funext x
          have hcast : (⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right (n * n + n * n) (k' + 1))⟩ :
              Fin ((n * n + n * n) + (k' + 1))) =
            (⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right (n * n + n * n) k')⟩ :
              Fin ((n * n + n * n) + k')).castSucc := rfl
          rw [hcast]
          have h1 : progWireFun (MCProgram.snoc prev gate)
              (⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right (n * n + n * n) k')⟩ :
                Fin ((n * n + n * n) + k')).castSucc x =
              progWireFun prev ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right (n * n + n * n) k')⟩ x := by
            change boolToZ2 (Fin.snoc (α := fun _ => Bool) (prev.evalWires (fun l => z2ToBool (x l))) _
              (⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right (n * n + n * n) k')⟩ :
                Fin ((n * n + n * n) + k')).castSucc) = _
            rw [Fin.snoc_castSucc]; rfl
          rw [h1, ihp r]
    have hi_eq : (⟨i.1, Nat.lt_of_lt_of_le hi_lt (Nat.le_add_right _ _)⟩ :
        Fin ((n * n + n * n) + C.mcSize)) = i := Fin.ext rfl
    rw [← hi_eq, hprim C.mcSize C.prog ⟨i.1, hi_lt⟩]
    exact ⟨(LinearMap.proj ⟨i.1, hi_lt⟩).comp (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)).subtype,
      0, fun v => by simp [pullAff]⟩
  -- Step 1 (Layer 1): from `f2mm_layer_quad_step` at `j = 0`:
  have hL0 := f2mm_layer_quad_step (t := 0) (j := 0) hn C hC ⊤ (by simp) (by simp) hInv0
  dsimp only at hL0
  rw [progLeLayerCount_zero] at hL0
  let S1 := (progLeLayerCount C.prog) 1
  let m_hi1 := (progGtLayerCount C.prog) 1
  let u := Nat.sqrt (m_hi1 + L)
  have hnu_sq : (n - u) ^ 2 ≤ (m - n ^ 2) + 2 * n + L := by
    have h := hL0.1
    change (n - u) ^ 2 ≤ 0 + (m - n ^ 2) + 2 * n + L at h
    omega
  have hS1_add : S1 + m_hi1 = m := progLeLayerCount_add_gtLayerCount C.prog 1
  have hu_le_mhi : u ^ 2 ≤ m_hi1 + L := by rw [sq]; exact Nat.sqrt_le (m_hi1 + L)
  -- Step 2 (Layer 2): kill Layer 1 via `greedy_affine_layer1_kill`, note `progGtLayerCount C.prog 2 = 0`!
  rcases greedy_affine_layer1_kill C.prog ⊤ 0 hInv0 with ⟨V1, _, hdim_V1, hInv1⟩
  have hV1_le : Module.finrank (ZMod 2) V1 ≤ n * n + n * n := by
    simpa using Submodule.finrank_le V1
  let t1 := (n * n + n * n) - Module.finrank (ZMod 2) V1
  have ht1_eq : Module.finrank (ZMod 2) V1 + t1 = n * n + n * n := by omega
  have ht1_le : t1 ≤ S1 := by
    have hS1_eq : S1 = (progLayerCount C.prog) 1 := by
      have h := progLeLayerCount_succ C.prog 0
      simp only [progLeLayerCount_zero, zero_add] at h
      exact h
    have htop : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) =
        n * n + n * n := by simp
    rw [htop] at hdim_V1
    change n * n + n * n ≤ Module.finrank (ZMod 2) V1 + (progLayerCount C.prog) 1 at hdim_V1
    rw [← hS1_eq] at hdim_V1
    omega
  have hmhi2_zero : (progGtLayerCount C.prog) 2 = 0 := by
    unfold progGtLayerCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro g _
    have hle := progWireDepth_le_multDepth C.prog ⟨(n * n + n * n) + g.1, by omega⟩
    change ¬ 2 < (progWireDepth C.prog) ⟨(n * n + n * n) + g.1, by omega⟩
    have : progMultDepth C.prog ≤ 2 := hd
    omega
  have hS2_eq : (progLeLayerCount C.prog) 2 = m := by
    have := progLeLayerCount_add_gtLayerCount C.prog 2
    rw [hmhi2_zero, add_zero] at this; exact this
  have hmcur2_eq : (progLayerCount C.prog) 2 + S1 = m := by
    have h := progLeLayerCount_succ C.prog 1
    change (progLeLayerCount C.prog) 2 = S1 + (progLayerCount C.prog) 2 at h
    omega
  -- Apply `f2mm_restricted_layer_avg_weight_floor` at `j = 1`, `r = n - sL`:
  have hcond2 : (progGtLayerCount C.prog) 2 + L ≤ (n - (n - sL)) ^ 2 := by
    rw [hmhi2_zero, zero_add, Nat.sub_sub_self (le_of_lt hnsL)]
    have hlt := Nat.lt_succ_sqrt L
    change L < sL * sL at hlt
    rw [sq]; omega
  have hfl2 := f2mm_restricted_layer_avg_weight_floor (j := 1) (r := n - sL)
    hn (by omega) C hC V1 ht1_eq hInv1 hcond2
  change 2 * n * (n - sL) ≤ (progLayerCount C.prog) 2 + 2 * t1 at hfl2
  -- From `2 * n * (n - sL) ≤ (m - S1) + 2 * t1 ≤ m + S1` and `S1 + u^2 ≤ m + L`:
  have hu_sq : u ^ 2 ≤ 2 * (m - n ^ 2) + 2 * n * sL + L := by
    have hsub : (n - sL) + sL = n := Nat.sub_add_cancel (le_of_lt hnsL)
    have h2n : 2 * n * (n - sL) + 2 * n * sL = 2 * n ^ 2 := by
      calc 2 * n * (n - sL) + 2 * n * sL = 2 * n * ((n - sL) + sL) := by ring
        _ = 2 * n * n := by rw [hsub]
        _ = 2 * n ^ 2 := by ring
    omega
  -- Pure-integer Cauchy–Schwarz: `408 * n^2 ≤ 41 * (24 * (n - u)^2 + 17 * u^2)`!
  have hCS : 408 * n ^ 2 ≤ 41 * (24 * (n - u) ^ 2 + 17 * u ^ 2) := by
    by_cases hun : u ≤ n
    · have hsub : (n - u) + u = n := Nat.sub_add_cancel hun
      have hsq : ((n - u) + u) ^ 2 = n ^ 2 := by rw [hsub]
      -- `41 * (24 * a^2 + 17 * b^2) - 408 * (a + b)^2 = (24 * a - 17 * b)^2` — check in `ℤ`!
      have hZ : (408 : ℤ) * ((n : ℤ) ^ 2) ≤ 41 * (24 * ((n - u : ℕ) : ℤ) ^ 2 + 17 * ((u : ℤ) ^ 2)) := by
        have hsubZ : ((n - u : ℕ) : ℤ) + (u : ℤ) = (n : ℤ) := by exact_mod_cast hsub
        nlinarith [sq_nonneg (24 * ((n - u : ℕ) : ℤ) - 17 * (u : ℤ))]
      exact_mod_cast hZ
    · have hu_gt : n ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
  -- Substitute `hnu_sq` and `hu_sq` into `hCS` and divide by 2!
  have hcomb : 408 * n ^ 2 ≤
      2378 * (m - n ^ 2) + 82 * (24 * n + 17 * n * sL + 21 * L) := by
    calc 408 * n ^ 2
        ≤ 41 * (24 * (n - u) ^ 2 + 17 * u ^ 2) := hCS
      _ ≤ 41 * (24 * ((m - n ^ 2) + 2 * n + L) + 17 * (2 * (m - n ^ 2) + 2 * n * sL + L)) := by
          gcongr
      _ ≤ 2378 * (m - n ^ 2) + 82 * (24 * n + 17 * n * sL + 21 * L) := by
          have : 41 * (24 * ((m - n ^ 2) + 2 * n + L) + 17 * (2 * (m - n ^ 2) + 2 * n * sL + L)) + 41 * L =
              2378 * (m - n ^ 2) + 82 * (24 * n + 17 * n * sL + 21 * L) := by ring
          omega
  have hhalf : 204 * n ^ 2 ≤ 1189 * (m - n ^ 2) + 41 * (24 * n + 17 * n * sL + 21 * L) := by omega
  have hm_split : 1189 * m = 1189 * n ^ 2 + 1189 * (m - n ^ 2) := by
    rw [← mul_add, Nat.add_sub_cancel' hm_ge]
  dsimp only [m, L, sL] at hhalf hm_split
  omega

/-- **Algebraic Corollary of `f2mm_master_size_multDepth_ineq` (`f2mm_size_multDepth_loglog_tradeoff`):**
For every `n ≥ 1`, every `D : ℕ`, and every unrestricted `AND/XOR/1` circuit `C` computing `F2MM_n`:
if `2 ^ (2 ^ D) * ((C.mcSize - n ^ 2) + 2 * n + Nat.clog 2 (4 * n)) < n ^ 2`, then
`D < mcCircuit_multDepth C + 2`.
*(Note: for `F2MM_n`, the premise `hsmall` is vacuous because `mc_f2mm_ge_two_n2_sub_n` already
forces `C.mcSize ≥ 2 * n ^ 2 - n`, making `(C.mcSize - n ^ 2) + 2 * n + clog₂(4n) ≥ n ^ 2 + n + clog₂(4n) > n ^ 2`.)* -/
theorem f2mm_size_multDepth_loglog_tradeoff {n D : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n * n + n * n) (n * n)) (hC : C.computes (f2mm n))
    (hsmall : 2 ^ (2 ^ D) * ((C.mcSize - n ^ 2) + 2 * n + Nat.clog 2 (4 * n)) < n ^ 2) :
    D < mcCircuit_multDepth C + 2 := by
  have hM := f2mm_master_size_multDepth_ineq hn C hC
  let d := mcCircuit_multDepth C
  let Δ := (C.mcSize - n ^ 2) + 2 * n + Nat.clog 2 (4 * n)
  have hlt_pow : 2 ^ (2 ^ D) < 16 ^ (2 ^ d - 1) := by
    by_contra hge; push Not at hge
    have h1 : 16 ^ (2 ^ d - 1) * Δ ≤ 2 ^ (2 ^ D) * Δ := Nat.mul_le_mul_right Δ hge
    dsimp only [d, Δ] at h1
    omega
  have h16_le : 16 ^ (2 ^ d - 1) ≤ 2 ^ (2 ^ (d + 2)) := by
    calc 16 ^ (2 ^ d - 1)
        ≤ 16 ^ (2 ^ d) := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
      _ = (2 ^ 4) ^ (2 ^ d) := by norm_num
      _ = 2 ^ (4 * 2 ^ d) := by rw [← pow_mul]
      _ = 2 ^ (2 ^ (d + 2)) := by congr 1; rw [pow_add]; ring
  have h2lt : 2 ^ (2 ^ D) < 2 ^ (2 ^ (d + 2)) := lt_of_lt_of_le hlt_pow h16_le
  have h2D : 2 ^ D < 2 ^ (d + 2) := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2lt
  exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2D

end MulMCAllN.MatrixBounds



