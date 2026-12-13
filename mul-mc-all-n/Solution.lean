module

public import MulMCAllN

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MulMCAllN

open scoped BigOperators Matrix

/-! ### Polynomial multiplication and full B₂ -/

theorem polyMulF2_mc_ge_two_n_plus_one {n : ℕ} (hn : 4 ≤ n)
    (C : MCCircuit (n + n) (2 * n - 1)) (hC : C.computes (polyMulF2 n)) :
    2 * n + 1 ≤ C.mcSize :=
  PolynomialBounds.polyMulF2_mc_ge_two_n_plus_one hn (toPolynomial C) (toPolynomial_computes C hC)

theorem polyMulF2_b2Circuit_ge_two_n_plus_one {n : ℕ} (hn : 4 ≤ n)
    (C : B2Circuit (n + n) (2 * n - 1)) (hC : C.computes (polyMulF2 n)) :
    2 * n + 1 ≤ C.nonlinearGateCount :=
  (PolynomialBounds.polyMulF2_b2Circuit_ge_two_n_plus_one
    hn (toPolynomialB2 C) (toPolynomialB2_computes C hC)).trans_eq (toPolynomialB2_nonlinearGateCount C)

theorem polyMulF2_mc_ge_two_n_plus_two {n : ℕ} (hn : 69 ≤ n)
    (C : MCCircuit (n + n) (2 * n - 1)) (hC : C.computes (polyMulF2 n)) :
    2 * n + 2 ≤ C.mcSize :=
  PolynomialBounds.polyMulF2_mc_ge_two_n_plus_two hn (toPolynomial C) (toPolynomial_computes C hC)

theorem polyMulF2_b2Circuit_ge_two_n_plus_two {n : ℕ} (hn : 69 ≤ n)
    (C : B2Circuit (n + n) (2 * n - 1)) (hC : C.computes (polyMulF2 n)) :
    2 * n + 2 ≤ C.nonlinearGateCount :=
  (PolynomialBounds.polyMulF2_b2Circuit_ge_two_n_plus_two
    hn (toPolynomialB2 C) (toPolynomialB2_computes C hC)).trans_eq (toPolynomialB2_nonlinearGateCount C)

theorem polyMulF2_mc_unbounded_slack (k : ℕ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ (C : MCCircuit (n + n) (2 * n - 1)), C.computes (polyMulF2 n) →
        2 * n + k ≤ C.mcSize := by
  obtain ⟨N₀, h⟩ := PolynomialBounds.polyMulF2_mc_unbounded_slack k
  exact ⟨N₀, fun n hn C hC => h n hn (toPolynomial C) (toPolynomial_computes C hC)⟩

theorem polyMulF2_b2Circuit_unbounded_slack (k : ℕ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ (C : B2Circuit (n + n) (2 * n - 1)), C.computes (polyMulF2 n) →
        2 * n + k ≤ C.nonlinearGateCount := by
  obtain ⟨N₀, h⟩ := PolynomialBounds.polyMulF2_b2Circuit_unbounded_slack k
  exact ⟨N₀, fun n hn C hC =>
    (h n hn (toPolynomialB2 C) (toPolynomialB2_computes C hC)).trans_eq (toPolynomialB2_nonlinearGateCount C)⟩

theorem polyMulF2_7_mc_le_22 :
    ∃ C : MCCircuit (7 + 7) (2 * 7 - 1), C.computes (polyMulF2 7) ∧ C.mcSize = 22 := by
  obtain ⟨C, hC, hsize⟩ := PolynomialBounds.polyMulF2_7_mc_le_22
  exact ⟨fromPolynomial C, fun x => (fromPolynomial_eval C x).trans (hC x), hsize⟩

theorem hankel_span_dim_le_D {na nb r : ℕ} (hra : r < na) (hrb : r < nb) :
    Module.finrank (ZMod 2) (hankelLowRankSpan na nb r) ≤ D_hankel r :=
  PolynomialBounds.hankel_span_dim_le_D hra hrb

/-! ### Square-root improvement and Hankel rank -/

theorem mc_polyMulF2Sym_alternating_sqrt {m n : ℕ}
    (hn : 3 * m ^ 2 + 17 * m + 8 ≤ n)
    (C : MCCircuit (n + n) (2 * n - 1)) (hC : C.computes (polyMulF2 n)) :
    2 * n + 2 * m + 1 ≤ C.mcSize :=
  HankelBounds.mc_polyMulF2Sym_alternating_sqrt hn (toHankelSquare C) (toHankelSquare_computes C hC)

theorem hankel_rank_le_subspace_finrank_le
    {p_char p q r : ℕ} [Fact p_char.Prime] (hp : 1 ≤ p) (hq : 1 ≤ q) (hrp : r < p) (hrq : r < q)
    (V : Submodule (ZMod p_char) (Fin (p + q - 1) → ZMod p_char))
    (hV : ∀ m ∈ V, Matrix.rank (hankelMat p q m) ≤ r) :
    Module.finrank (ZMod p_char) V ≤ r :=
  HankelBounds.hankel_rank_le_subspace_finrank_le hp hq hrp hrq V hV

theorem hankel_rank_le_subspace_sharp {F : Type*} [Field F]
    {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hrp : r < p) (_hrq : r < q) :
    ∃ V : Submodule F (Fin (p + q - 1) → F),
      Module.finrank F V = r ∧ ∀ m ∈ V, Matrix.rank (hankelMat p q m) ≤ r :=
  HankelBounds.hankel_rank_le_subspace_sharp hp hq hrp _hrq

theorem toeplitz_rank_le_subspace_finrank_le
    {p_char p q r : ℕ} [Fact p_char.Prime] (hp : 1 ≤ p) (hq : 1 ≤ q) (hrp : r < p) (hrq : r < q)
    (V : Submodule (ZMod p_char) (Fin (p + q - 1) → ZMod p_char))
    (hV : ∀ m ∈ V, Matrix.rank (toeplitzMat p q m) ≤ r) :
    Module.finrank (ZMod p_char) V ≤ r :=
  HankelBounds.toeplitz_rank_le_subspace_finrank_le hp hq hrp hrq V hV

theorem toeplitz_rank_le_subspace_sharp {F : Type*} [Field F] {p q r : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hrp : r < p) (hrq : r < q) :
    ∃ V : Submodule F (Fin (p + q - 1) → F),
      Module.finrank F V = r ∧ ∀ m ∈ V, Matrix.rank (toeplitzMat p q m) ≤ r := by
  obtain ⟨V, hdim, hV⟩ := HankelBounds.hankel_rank_le_subspace_sharp (F := F) hp hq hrp hrq
  refine ⟨V, hdim, fun m hm => ?_⟩
  exact (HankelBounds.toeplitzMat_rank_eq_hankelMat_rank p q m).trans_le (hV m hm)

theorem flanders_f2_b22_counterexample :
    let u : Fin 9 → ZMod 2 := fun k => if k.1 = 0 ∨ k.1 = 8 then 1 else 0
    let v : Fin 9 → ZMod 2 := fun k => if k.1 < 8 then 1 else 0
    let e1 : Fin 5 → ZMod 2 := Pi.single (1 : Fin 5) 1
    Matrix.rank (hankelMat 5 5 u) ≤ 2 ∧
    Matrix.rank (hankelMat 5 5 v) ≤ 2 ∧
    Matrix.rank (hankelMat 5 5 (u + v)) ≤ 2 ∧
    (hankelMat 5 5 u).mulVec e1 = 0 ∧
    dotProduct e1 ((hankelMat 5 5 v).mulVec e1) = 1 :=
  HankelBounds.flanders_f2_b22_counterexample

theorem daykin_exact_spectrum (n : ℕ) :
    daykinCntI n 0 = 1 ∧ daykinCntII n 0 = 0 ∧
    (∀ k, 1 ≤ k → k ≤ n → daykinCntI n k = 2 * 4 ^ (k - 1) ∧ daykinCntII n k = 4 ^ (k - 1)) ∧
    daykinCntI n (n + 1) = 0 ∧ daykinCntII n (n + 1) = 4 ^ n ∧
    (∀ k, n + 1 < k → daykinCntI n k = 0 ∧ daykinCntII n k = 0) :=
  HankelBounds.daykin_exact_spectrum n

/-! ### Degree and multiplicative depth -/

theorem deg2_mc_macwilliams_moment_floor {n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n + n) (2 * n - 1)) (hC : C.computes (polyMulF2 n))
    (hdeg2 : IsDeg2Program C.program) :
    5 ^ C.mcSize * 2 ^ (2 * n + 1) ≤ (3 * n + 3) * 8 ^ C.mcSize :=
  DepthBounds.deg2_mc_macwilliams_moment_floor hn (toHankelSquare C)
    (toHankelSquare_computes C hC) (toHankelSquare_deg2 C hdeg2)

theorem deg2_mc_macwilliams_linear {n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n + n) (2 * n - 1)) (hC : C.computes (polyMulF2 n))
    (hdeg2 : IsDeg2Program C.program) :
    174 * n ≤ 59 * C.mcSize + 87 * (Nat.clog 2 (n + 1) + 1) :=
  DepthBounds.deg2_mc_macwilliams_linear hn (toHankelSquare C)
    (toHankelSquare_computes C hC) (toHankelSquare_deg2 C hdeg2)

theorem polyMulF2_master_size_multDepth_ineq {n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n + n) (2 * n - 1)) (hC : C.computes (polyMulF2 n)) :
    let m := C.mcSize
    let d := mcCircuit_multDepth C
    let Δ := (m - (2 * n - 1)) + Nat.clog 2 (n + 1)
    8 ^ d * (m + Δ) ≤ 33 ^ d * Δ := by
  simpa only [toHankelSquare_depth, toHankelSquare_size] using DepthBounds.polyMulF2_master_size_multDepth_ineq
    hn (toHankelSquare C) (toHankelSquare_computes C hC)

theorem polyMulF2_const_multDepth_mc_linear_floor {d n : ℕ} (hd1 : 1 ≤ d) (hn : 1 ≤ n)
    (C : MCCircuit (n + n) (2 * n - 1)) (hC : C.computes (polyMulF2 n))
    (hdepth : mcCircuit_multDepth C ≤ d) :
    2 * (33 ^ d - 8 ^ d) * n ≤
      (33 ^ d - 2 * 8 ^ d) * C.mcSize + (33 ^ d - 8 ^ d) * (Nat.clog 2 (n + 1) + 1) :=
  DepthBounds.polyMulF2_const_multDepth_mc_linear_floor hd1 hn (toHankelSquare C)
    (toHankelSquare_computes C hC) ((toHankelSquare_depth C).trans_le hdepth)

theorem polyMulF2_const_multDepth_mc_linear_floor_asymptotic (d : ℕ) (hd1 : 1 ≤ d) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C : MCCircuit (n + n) (2 * n - 1),
      C.computes (polyMulF2 n) → mcCircuit_multDepth C ≤ d →
      (2 * (33 ^ d - 2 * 8 ^ d) + 8 ^ d) * n ≤ (33 ^ d - 2 * 8 ^ d) * C.mcSize := by
  obtain ⟨N₀, h⟩ := DepthBounds.polyMulF2_const_multDepth_mc_linear_floor_asymptotic d hd1
  refine ⟨N₀, fun n hn C hC hd => ?_⟩
  exact h n hn (toHankelSquare C) (toHankelSquare_computes C hC) ((toHankelSquare_depth C).trans_le hd)

theorem polyMulF2_unrestricted_size_multDepth_tradeoff {n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n + n) (2 * n - 1)) (hC : C.computes (polyMulF2 n)) :
    (2 * n) ^ 10 ≤
      2 ^ (21 * mcCircuit_multDepth C) * ((C.mcSize - (2 * n - 1)) + Nat.clog 2 (n + 1)) ^ 10 := by
  simpa only [toHankelSquare_depth, toHankelSquare_size] using DepthBounds.polyMulF2_unrestricted_size_multDepth_tradeoff
    hn (toHankelSquare C) (toHankelSquare_computes C hC)

/-! ### Binary matrix multiplication and matrix rank -/

theorem mc_f2mmRect_ge {p k q : ℕ} (hp : 1 ≤ p) (hk : 2 ≤ k) (hq : 1 ≤ q)
    (C : MCCircuit (p * k + k * q) (p * q)) (hC : C.computes (f2MMRect p k q)) :
    p * q + (k - 1) * min p q ≤ C.mcSize :=
  MatrixBounds.mc_f2mmRect_ge hp hk hq (toHankel C) (toHankel_computes C hC)

theorem mc_f2mm_ge_two_n2_sub_n {n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n * n + n * n) (n * n)) (hC : C.computes (f2MM n)) :
    2 * n ^ 2 - n ≤ C.mcSize :=
  MatrixBounds.mc_f2mm_ge_two_n2_sub_n hn (toHankel C) (toHankel_computes C hC)

theorem deg2_mc_f2mm_plotkin_sqrt_log {n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n * n + n * n) (n * n)) (hC : C.computes (f2MM n))
    (hdeg2 : IsDeg2Program C.program) :
    2 * n ^ 2 ≤ C.mcSize + 2 * n * (Nat.sqrt (Nat.clog 2 (4 * n ^ 2) + 3) + 1) :=
  MatrixBounds.deg2_mc_f2mm_plotkin_sqrt_log hn (toHankel C)
    (toHankel_computes C hC) (toHankel_deg2 hdeg2)

theorem mc_f2mm2_deg2_ge_7
    (C : MCCircuit (2 * 2 + 2 * 2) (2 * 2)) (hC : C.computes (f2MM 2))
    (hdeg2 : IsDeg2Program C.program) :
    7 ≤ C.mcSize :=
  MatrixBounds.mc_f2mm2_deg2_ge_7 (toHankel C) (toHankel_computes C hC) (toHankel_deg2 hdeg2)

theorem mc_f2mm2_le_7 :
    ∃ C : MCCircuit 8 4, C.mcSize = 7 ∧ mcCircuit_multDepth C = 1 ∧
      IsDeg2Program C.program ∧ C.computes (f2MM 2) := by
  obtain ⟨hsize, hdepth, hdeg, heval⟩ := MatrixBounds.mc_f2mm2_le_7
  let C := fromHankel MatrixBounds.strassenCircuit
  exact ⟨C, hsize, (fromHankel_depth _).trans hdepth, fromHankel_deg2 hdeg,
    fun x => (fromHankel_eval _ x).trans (heval x)⟩

theorem gabidulin_mrd_matrix_code (n r : ℕ) (hn : 1 ≤ n) (hr : r < n) :
    ∃ W_Gab : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)),
      Module.finrank (ZMod 2) W_Gab = n * (n - r) ∧
      ∀ M ∈ W_Gab, M ≠ 0 → r + 1 ≤ M.rank :=
  MatrixBounds.gabidulin_mrd_matrix_code n r hn hr

theorem matrix_rank_le_subspace_finrank_le {n r : ℕ} (hn : 1 ≤ n)
    (V : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (hV : ∀ M ∈ V, M.rank ≤ r) :
    Module.finrank (ZMod 2) V ≤ n * r :=
  MatrixBounds.matrix_rank_le_subspace_finrank_le hn V hV

theorem matrix_rank_le_subspace_sharp (n r : ℕ) (hr : r ≤ n) :
    ∃ V : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)),
      Module.finrank (ZMod 2) V = n * r ∧
      ∀ M ∈ V, M.rank ≤ r :=
  MatrixBounds.matrix_rank_le_subspace_sharp n r hr

end MulMCAllN
