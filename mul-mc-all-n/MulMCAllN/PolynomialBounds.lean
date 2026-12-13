module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic
public import MulMCAllN.PolynomialStructure

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace MulMCAllN.PolynomialBounds

open scoped BigOperators Matrix

/-! #### Automorphisms of `Mul_n` (`revEquiv` & `shiftEquiv`) & Orbit-Free `MC(Mul_n) ≥ 2n + 2` (`n ≥ 69`) -/

/-- Polynomial reversal involution `(a_i, b_j) ↦ (a_{n-1-i}, b_{n-1-j})` on `Fin (n + n) → ZMod 2`. -/
def revEquiv (n : ℕ) : (Fin (n + n) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + n) → ZMod 2) where
  toFun x idx :=
    if h : idx.val < n then x (Fin.castAdd n ⟨n - 1 - idx.val, by omega⟩)
    else x (Fin.natAdd n ⟨n - 1 - (idx.val - n), by have := idx.isLt; omega⟩)
  invFun x idx :=
    if h : idx.val < n then x (Fin.castAdd n ⟨n - 1 - idx.val, by omega⟩)
    else x (Fin.natAdd n ⟨n - 1 - (idx.val - n), by have := idx.isLt; omega⟩)
  map_add' x y := by funext idx; by_cases h : idx.val < n <;> simp [h]
  map_smul' c x := by funext idx; by_cases h : idx.val < n <;> simp [h]
  left_inv x := by
    funext idx
    by_cases h : idx.val < n
    · simp only [h, ↓reduceDIte, Fin.val_castAdd, show n - 1 - idx.val < n by omega]
      exact congrArg x (Fin.ext (by simp; omega))
    · have hnot : ¬ (Fin.natAdd n (⟨n - 1 - (idx.val - n), by have := idx.isLt; omega⟩ : Fin n)).val < n := by simp
      simp only [h, hnot, ↓reduceDIte]
      exact congrArg x (Fin.ext (by have := idx.isLt; simp; omega))
  right_inv x := by
    funext idx
    by_cases h : idx.val < n
    · simp only [h, ↓reduceDIte, Fin.val_castAdd, show n - 1 - idx.val < n by omega]
      exact congrArg x (Fin.ext (by simp; omega))
    · have hnot : ¬ (Fin.natAdd n (⟨n - 1 - (idx.val - n), by have := idx.isLt; omega⟩ : Fin n)).val < n := by simp
      simp only [h, hnot, ↓reduceDIte]
      exact congrArg x (Fin.ext (by have := idx.isLt; simp; omega))

theorem polyMulZ2Asym_revEquiv {n : ℕ} (x : Fin (n + n) → ZMod 2) (k : Fin (n + n - 1)) :
    polyMulZ2Asym n n (revEquiv n x) k = polyMulZ2Asym n n x ⟨n + n - 2 - k.val, by have := k.isLt; omega⟩ := by
  unfold polyMulZ2Asym
  let revF : Fin n ≃ Fin n :=
    { toFun := fun i => ⟨n - 1 - i.val, by omega⟩
      invFun := fun i => ⟨n - 1 - i.val, by omega⟩
      left_inv := fun i => Fin.ext (by have := i.isLt; dsimp; omega)
      right_inv := fun i => Fin.ext (by have := i.isLt; dsimp; omega) }
  rw [← Equiv.sum_comp revF]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp revF]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcond : ((revF i).val + (revF j).val = k.val) ↔ (i.val + j.val = n + n - 2 - k.val) := by
    have := i.isLt; have := j.isLt; have := k.isLt; dsimp [revF]; omega
  have ha : revEquiv n x (Fin.castAdd n (revF i)) = x (Fin.castAdd n i) := by
    simp only [revEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_castAdd,
      (revF i).isLt, ↓reduceDIte]
    exact congrArg x (Fin.ext (by have := i.isLt; simp [revF]; omega))
  have hb : revEquiv n x (Fin.natAdd n (revF j)) = x (Fin.natAdd n j) := by
    have hnot : ¬ (Fin.natAdd n (revF j)).val < n := by simp
    simp only [revEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hnot, ↓reduceDIte]
    exact congrArg x (Fin.ext (by have := j.isLt; simp [revF]; omega))
  rw [ha, hb]
  by_cases h : i.val + j.val = n + n - 2 - k.val
  · simp [h, hcond.mpr h]
  · have h' : ¬ (revF i).val + (revF j).val = k.val := fun hh => h (hcond.mp hh)
    simp [h, h']

theorem mulQuadMask_revEquiv_C0 {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + n) → ZMod 2) :
    mulQuadMask n n (maskC0 n n) (revEquiv n x) = mulQuadMask n n (maskCInf n n) x := by
  unfold mulQuadMask maskC0 maskCInf
  simp_rw [polyMulZ2Asym_revEquiv]
  have h1 : (∑ k : Fin (n + n - 1), (if k.val = 0 then (1 : ZMod 2) else 0) *
      polyMulZ2Asym n n x ⟨n + n - 2 - k.val, by have := k.isLt; omega⟩) =
      polyMulZ2Asym n n x ⟨n + n - 2, by omega⟩ := by
    have ht : ∀ k : Fin (n + n - 1),
        (if k.val = 0 then (1 : ZMod 2) else 0) * polyMulZ2Asym n n x ⟨n + n - 2 - k.val, by have := k.isLt; omega⟩ =
        if k = ⟨0, by omega⟩ then polyMulZ2Asym n n x ⟨n + n - 2, by omega⟩ else 0 := fun k => by
      by_cases hk : k = ⟨0, by omega⟩
      · subst hk; simp
      · have : k.val ≠ 0 := fun h => hk (Fin.ext h); simp [hk, this]
    simp_rw [ht]; simp
  have h2 : (∑ k : Fin (n + n - 1), (if k.val = n + n - 2 then (1 : ZMod 2) else 0) *
      polyMulZ2Asym n n x k) = polyMulZ2Asym n n x ⟨n + n - 2, by omega⟩ := by
    have ht : ∀ k : Fin (n + n - 1),
        (if k.val = n + n - 2 then (1 : ZMod 2) else 0) * polyMulZ2Asym n n x k =
        if k = ⟨n + n - 2, by omega⟩ then polyMulZ2Asym n n x ⟨n + n - 2, by omega⟩ else 0 := fun k => by
      by_cases hk : k = ⟨n + n - 2, by omega⟩
      · subst hk; simp
      · have : k.val ≠ n + n - 2 := fun h => hk (Fin.ext h); simp [hk, this]
    simp_rw [ht]; simp
  rw [h1, h2]

theorem mulQuadMask_revEquiv_CInf {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + n) → ZMod 2) :
    mulQuadMask n n (maskCInf n n) (revEquiv n x) = mulQuadMask n n (maskC0 n n) x := by
  have h := mulQuadMask_revEquiv_C0 hn (revEquiv n x)
  have hinv : revEquiv n (revEquiv n x) = x := (revEquiv n).left_inv x
  rw [hinv] at h; exact h.symm

theorem mulQuadMask_revEquiv_C1 {n : ℕ} (x : Fin (n + n) → ZMod 2) :
    mulQuadMask n n (maskC1 n n) (revEquiv n x) = mulQuadMask n n (maskC1 n n) x := by
  unfold mulQuadMask maskC1
  simp_rw [polyMulZ2Asym_revEquiv, one_mul]
  let revK : Fin (n + n - 1) ≃ Fin (n + n - 1) :=
    { toFun := fun k => ⟨n + n - 2 - k.val, by have := k.isLt; omega⟩
      invFun := fun k => ⟨n + n - 2 - k.val, by have := k.isLt; omega⟩
      left_inv := fun k => Fin.ext (by have := k.isLt; dsimp; omega)
      right_inv := fun k => Fin.ext (by have := k.isLt; dsimp; omega) }
  exact Equiv.sum_comp revK (fun k => polyMulZ2Asym n n x k)

/-- Polynomial-vector conversion `vecToPoly n a = ∑ i, a_i X^i ∈ (ZMod 2)[X]`. -/
noncomputable def vecToPoly (n : ℕ) (a : Fin n → ZMod 2) : Polynomial (ZMod 2) :=
  ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val

private theorem vecToPoly_coeff (n : ℕ) (a : Fin n → ZMod 2) (k : ℕ) :
    (vecToPoly n a).coeff k = if h : k < n then a ⟨k, h⟩ else 0 := by
  unfold vecToPoly
  have hsc : (∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val).coeff k =
      ∑ i : Fin n, (Polynomial.C (a i) * Polynomial.X ^ i.val).coeff k := by
    simp [← Polynomial.lcoeff_apply]
  rw [hsc]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k < n
  · simp only [hk, ↓reduceDIte]
    have ht : ∀ i : Fin n, a i * (if k = i.val then (1 : ZMod 2) else 0) =
        if i = ⟨k, hk⟩ then a ⟨k, hk⟩ else 0 := fun i => by
      by_cases hi : i = ⟨k, hk⟩
      · subst hi; simp
      · have hne : k ≠ i.val := fun h => hi (Fin.ext h.symm); simp [hi, hne]
    simp_rw [ht]; simp
  · simp only [hk, ↓reduceDIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : k ≠ i.val := by have := i.isLt; omega
    simp [this]

private theorem vecToPoly_natDegree_lt {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ZMod 2) :
    (vecToPoly n a).natDegree < n := by
  by_cases h0 : vecToPoly n a = 0
  · simp [h0]; omega
  · rw [Polynomial.natDegree_lt_iff_degree_lt h0]
    apply (Polynomial.degree_sum_le _ _).trans_lt
    rw [Finset.sup_lt_iff (show (⊥ : WithBot ℕ) < (n : WithBot ℕ) from WithBot.bot_lt_coe n)]
    intro i _
    calc (Polynomial.C (a i) * Polynomial.X ^ i.val).degree
        ≤ (Polynomial.C (a i)).degree + (Polynomial.X ^ i.val).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + (i.val : WithBot ℕ) := by gcongr; exact Polynomial.degree_C_le; rw [Polynomial.degree_X_pow]
      _ = (i.val : WithBot ℕ) := zero_add _
      _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr i.isLt

private theorem vecToPoly_comp_X_add_one_eq (n : ℕ) (a : Fin n → ZMod 2) :
    vecToPoly n (fun i => ((vecToPoly n a).comp (Polynomial.X + 1)).coeff i.val) =
      (vecToPoly n a).comp (Polynomial.X + 1) := by
  ext k
  rw [vecToPoly_coeff]
  by_cases hk : k < n
  · simp [hk]
  · simp only [hk, ↓reduceDIte]
    symm
    by_cases hn0 : n = 0
    · subst hn0; simp [vecToPoly]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have h1 : ((vecToPoly n a).comp (Polynomial.X + 1)).natDegree ≤ (vecToPoly n a).natDegree := by
        rw [Polynomial.natDegree_comp]
        have hd1 : (Polynomial.X + (1 : Polynomial (ZMod 2))).natDegree = 1 := Polynomial.natDegree_X_add_C 1
        rw [hd1, mul_one]
      have h2 := vecToPoly_natDegree_lt (by omega : 1 ≤ n) a
      omega

/-- The `t ↦ t + 1` Pascal-triangle involution on `Fin n → ZMod 2`. -/
noncomputable def shiftVecEquiv (n : ℕ) : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun a i := ((vecToPoly n a).comp (Polynomial.X + 1)).coeff i.val
  invFun a i := ((vecToPoly n a).comp (Polynomial.X + 1)).coeff i.val
  map_add' a b := by
    funext i
    simp only [Pi.add_apply]
    have hadd : vecToPoly n (a + b) = vecToPoly n a + vecToPoly n b := by
      ext k; by_cases hk : k < n <;> simp [vecToPoly_coeff, hk]
    rw [hadd, Polynomial.add_comp, Polynomial.coeff_add]
  map_smul' c a := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsm : vecToPoly n (c • a) = Polynomial.C c * vecToPoly n a := by
      ext k; by_cases hk : k < n <;> simp [vecToPoly_coeff, Polynomial.coeff_C_mul, hk]
    rw [hsm, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.coeff_C_mul]
  left_inv a := by
    funext i
    dsimp only
    rw [vecToPoly_comp_X_add_one_eq, Polynomial.comp_assoc]
    have hinv : (Polynomial.X + (1 : Polynomial (ZMod 2))).comp (Polynomial.X + 1) = Polynomial.X := by
      rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, add_assoc]
      have h11 : (1 : Polynomial (ZMod 2)) + 1 = 0 := by
        rw [← map_one Polynomial.C, ← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
      rw [h11, add_zero]
    rw [hinv, Polynomial.comp_X, vecToPoly_coeff]; simp [i.isLt]
  right_inv a := by
    funext i
    dsimp only
    rw [vecToPoly_comp_X_add_one_eq, Polynomial.comp_assoc]
    have hinv : (Polynomial.X + (1 : Polynomial (ZMod 2))).comp (Polynomial.X + 1) = Polynomial.X := by
      rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, add_assoc]
      have h11 : (1 : Polynomial (ZMod 2)) + 1 = 0 := by
        rw [← map_one Polynomial.C, ← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
      rw [h11, add_zero]
    rw [hinv, Polynomial.comp_X, vecToPoly_coeff]; simp [i.isLt]

/-- The `t ↦ t + 1` involution on `Fin (n + n) → ZMod 2` acting on both `a` and `b`. -/
noncomputable def shiftEquiv (n : ℕ) : (Fin (n + n) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + n) → ZMod 2) where
  toFun x idx :=
    if h : idx.val < n then shiftVecEquiv n (fun i => x (Fin.castAdd n i)) ⟨idx.val, h⟩
    else shiftVecEquiv n (fun j => x (Fin.natAdd n j)) ⟨idx.val - n, by have := idx.isLt; omega⟩
  invFun x idx :=
    if h : idx.val < n then shiftVecEquiv n (fun i => x (Fin.castAdd n i)) ⟨idx.val, h⟩
    else shiftVecEquiv n (fun j => x (Fin.natAdd n j)) ⟨idx.val - n, by have := idx.isLt; omega⟩
  map_add' x y := by
    funext idx
    by_cases h : idx.val < n
    · simp only [h, ↓reduceDIte, Pi.add_apply]
      exact congrFun (map_add (shiftVecEquiv n) (fun i => x (Fin.castAdd n i)) (fun i => y (Fin.castAdd n i))) ⟨idx.val, h⟩
    · simp only [h, ↓reduceDIte, Pi.add_apply]
      exact congrFun (map_add (shiftVecEquiv n) (fun j => x (Fin.natAdd n j)) (fun j => y (Fin.natAdd n j)))
        ⟨idx.val - n, by have := idx.isLt; omega⟩
  map_smul' c x := by
    funext idx
    by_cases h : idx.val < n
    · simp only [h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      exact congrFun (map_smul (shiftVecEquiv n) c (fun i => x (Fin.castAdd n i))) ⟨idx.val, h⟩
    · simp only [h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      exact congrFun (map_smul (shiftVecEquiv n) c (fun j => x (Fin.natAdd n j)))
        ⟨idx.val - n, by have := idx.isLt; omega⟩
  left_inv x := by
    funext idx
    have ha : (fun i : Fin n => if h : (Fin.castAdd n i).val < n then
        shiftVecEquiv n (fun i' => x (Fin.castAdd n i')) ⟨(Fin.castAdd n i).val, h⟩ else
        shiftVecEquiv n (fun j' => x (Fin.natAdd n j')) ⟨(Fin.castAdd n i).val - n, by have := (Fin.castAdd n i).isLt; omega⟩) =
        shiftVecEquiv n (fun i => x (Fin.castAdd n i)) := by funext i; simp [i.isLt]
    have hb : (fun j : Fin n => if h : (Fin.natAdd n j).val < n then
        shiftVecEquiv n (fun i' => x (Fin.castAdd n i')) ⟨(Fin.natAdd n j).val, h⟩ else
        shiftVecEquiv n (fun j' => x (Fin.natAdd n j')) ⟨(Fin.natAdd n j).val - n, by have := (Fin.natAdd n j).isLt; omega⟩) =
        shiftVecEquiv n (fun j => x (Fin.natAdd n j)) := by
      funext j; have hnot : ¬ (Fin.natAdd n j).val < n := by simp
      simp only [hnot, ↓reduceDIte]
      exact congrArg (shiftVecEquiv n (fun j' => x (Fin.natAdd n j'))) (Fin.ext (by simp))
    by_cases h : idx.val < n
    · simp only [h, ↓reduceDIte, ha]
      have hinv := congrFun ((shiftVecEquiv n).left_inv (fun i => x (Fin.castAdd n i))) ⟨idx.val, h⟩
      change shiftVecEquiv n (shiftVecEquiv n fun i => x (Fin.castAdd n i)) ⟨idx.val, h⟩ = x (Fin.castAdd n ⟨idx.val, h⟩) at hinv
      rw [hinv]; exact congrArg x (Fin.ext rfl)
    · simp only [h, ↓reduceDIte, hb]
      have hinv := congrFun ((shiftVecEquiv n).left_inv (fun j => x (Fin.natAdd n j))) ⟨idx.val - n, by have := idx.isLt; omega⟩
      change shiftVecEquiv n (shiftVecEquiv n fun j => x (Fin.natAdd n j)) ⟨idx.val - n, by have := idx.isLt; omega⟩ =
        x (Fin.natAdd n ⟨idx.val - n, by have := idx.isLt; omega⟩) at hinv
      rw [hinv]; exact congrArg x (Fin.ext (by simp; omega))
  right_inv x := by
    funext idx
    have ha : (fun i : Fin n => if h : (Fin.castAdd n i).val < n then
        shiftVecEquiv n (fun i' => x (Fin.castAdd n i')) ⟨(Fin.castAdd n i).val, h⟩ else
        shiftVecEquiv n (fun j' => x (Fin.natAdd n j')) ⟨(Fin.castAdd n i).val - n, by have := (Fin.castAdd n i).isLt; omega⟩) =
        shiftVecEquiv n (fun i => x (Fin.castAdd n i)) := by funext i; simp [i.isLt]
    have hb : (fun j : Fin n => if h : (Fin.natAdd n j).val < n then
        shiftVecEquiv n (fun i' => x (Fin.castAdd n i')) ⟨(Fin.natAdd n j).val, h⟩ else
        shiftVecEquiv n (fun j' => x (Fin.natAdd n j')) ⟨(Fin.natAdd n j).val - n, by have := (Fin.natAdd n j).isLt; omega⟩) =
        shiftVecEquiv n (fun j => x (Fin.natAdd n j)) := by
      funext j; have hnot : ¬ (Fin.natAdd n j).val < n := by simp
      simp only [hnot, ↓reduceDIte]
      exact congrArg (shiftVecEquiv n (fun j' => x (Fin.natAdd n j'))) (Fin.ext (by simp))
    by_cases h : idx.val < n
    · simp only [h, ↓reduceDIte, ha]
      have hinv := congrFun ((shiftVecEquiv n).right_inv (fun i => x (Fin.castAdd n i))) ⟨idx.val, h⟩
      change shiftVecEquiv n (shiftVecEquiv n fun i => x (Fin.castAdd n i)) ⟨idx.val, h⟩ = x (Fin.castAdd n ⟨idx.val, h⟩) at hinv
      rw [hinv]; exact congrArg x (Fin.ext rfl)
    · simp only [h, ↓reduceDIte, hb]
      have hinv := congrFun ((shiftVecEquiv n).right_inv (fun j => x (Fin.natAdd n j))) ⟨idx.val - n, by have := idx.isLt; omega⟩
      change shiftVecEquiv n (shiftVecEquiv n fun j => x (Fin.natAdd n j)) ⟨idx.val - n, by have := idx.isLt; omega⟩ =
        x (Fin.natAdd n ⟨idx.val - n, by have := idx.isLt; omega⟩) at hinv
      rw [hinv]; exact congrArg x (Fin.ext (by simp; omega))

private theorem polyMulZ2Asym_eq_polyMul_coeff (n : ℕ) (x : Fin (n + n) → ZMod 2) (k : Fin (n + n - 1)) :
    polyMulZ2Asym n n x k =
      (vecToPoly n (fun i => x (Fin.castAdd n i)) * vecToPoly n (fun j => x (Fin.natAdd n j))).coeff k.val := by
  unfold polyMulZ2Asym
  rw [Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    (vecToPoly n (fun i' => x (Fin.castAdd n i'))).coeff i * (vecToPoly n (fun j' => x (Fin.natAdd n j'))).coeff j)]
  simp only [vecToPoly_coeff]
  have hL : (∑ i : Fin n, ∑ j : Fin n,
      if i.val + j.val = k.val then x (Fin.castAdd n i) * x (Fin.natAdd n j) else 0) =
      ∑ i : Fin n, if h : i.val ≤ k.val ∧ k.val - i.val < n then
        x (Fin.castAdd n i) * x (Fin.natAdd n ⟨k.val - i.val, h.2⟩) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.val ≤ k.val ∧ k.val - i.val < n
    · simp only [h]
      have ht : ∀ j : Fin n,
          (if i.val + j.val = k.val then x (Fin.castAdd n i) * x (Fin.natAdd n j) else 0) =
          if j = ⟨k.val - i.val, h.2⟩ then x (Fin.castAdd n i) * x (Fin.natAdd n ⟨k.val - i.val, h.2⟩) else 0 := fun j => by
        by_cases hj : j = ⟨k.val - i.val, h.2⟩
        · subst hj; have heq : i.val + (k.val - i.val) = k.val := by omega
          simp only [heq, ↓reduceIte]
        · have hne : i.val + j.val ≠ k.val := by intro he; apply hj; exact Fin.ext (by dsimp; omega)
          simp only [hj, hne, ↓reduceIte]
      simp_rw [ht]; simp
    · simp only [h, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : i.val + j.val ≠ k.val := by have := j.isLt; omega
      simp only [hne, ↓reduceIte]
  rw [hL]
  let M := max n (k.val + 1)
  have h1 : (∑ i : Fin n, if h : i.val ≤ k.val ∧ k.val - i.val < n then
      x (Fin.castAdd n i) * x (Fin.natAdd n ⟨k.val - i.val, h.2⟩) else 0) =
      ∑ i ∈ Finset.range M, if h : i < n ∧ i ≤ k.val ∧ k.val - i < n then
        x (Fin.castAdd n ⟨i, h.1⟩) * x (Fin.natAdd n ⟨k.val - i, h.2.2⟩) else 0 := by
    have h1a : (∑ i : Fin n, if h : i.val ≤ k.val ∧ k.val - i.val < n then
        x (Fin.castAdd n i) * x (Fin.natAdd n ⟨k.val - i.val, h.2⟩) else 0) =
        ∑ i : Fin n, if h : i.val < n ∧ i.val ≤ k.val ∧ k.val - i.val < n then
          x (Fin.castAdd n ⟨i.val, h.1⟩) * x (Fin.natAdd n ⟨k.val - i.val, h.2.2⟩) else 0 :=
      Finset.sum_congr rfl fun i _ => by
        by_cases h : i.val ≤ k.val ∧ k.val - i.val < n
        · simp [h, i.isLt]
        · simp [h]
    rw [h1a, Fin.sum_univ_eq_sum_range (fun i => if h : i < n ∧ i ≤ k.val ∧ k.val - i < n then
        x (Fin.castAdd n ⟨i, h.1⟩) * x (Fin.natAdd n ⟨k.val - i, h.2.2⟩) else 0) n]
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hni => ?_
    rw [Finset.mem_range] at hni; simp [hni]
  have h2 : (∑ i ∈ Finset.range (k.val + 1),
      (if h : i < n then x (Fin.castAdd n ⟨i, h⟩) else 0) *
      (if h : k.val - i < n then x (Fin.natAdd n ⟨k.val - i, h⟩) else 0)) =
      ∑ i ∈ Finset.range M, if h : i < n ∧ i ≤ k.val ∧ k.val - i < n then
        x (Fin.castAdd n ⟨i, h.1⟩) * x (Fin.natAdd n ⟨k.val - i, h.2.2⟩) else 0 := by
    trans (∑ i ∈ Finset.range (k.val + 1), if h : i < n ∧ i ≤ k.val ∧ k.val - i < n then
        x (Fin.castAdd n ⟨i, h.1⟩) * x (Fin.natAdd n ⟨k.val - i, h.2.2⟩) else 0)
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      by_cases h1 : i < n <;> by_cases h2 : k.val - i < n <;> simp [h1, h2, Nat.le_of_lt_succ hi]
    · refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hni => ?_
      rw [Finset.mem_range] at hni
      have hnot : ¬ (i < n ∧ i ≤ k.val ∧ k.val - i < n) := by omega
      simp [hnot]
  rw [h1, h2]

private theorem vecToPoly_shiftEquiv_left (n : ℕ) (x : Fin (n + n) → ZMod 2) :
    vecToPoly n (fun i => shiftEquiv n x (Fin.castAdd n i)) =
      (vecToPoly n (fun i => x (Fin.castAdd n i))).comp (Polynomial.X + 1) := by
  have h1 : (fun i : Fin n => shiftEquiv n x (Fin.castAdd n i)) =
      fun i => ((vecToPoly n (fun i' => x (Fin.castAdd n i'))).comp (Polynomial.X + 1)).coeff i.val := by
    funext i; simp [shiftEquiv, shiftVecEquiv, i.isLt]
  rw [h1]; exact vecToPoly_comp_X_add_one_eq n _

private theorem vecToPoly_shiftEquiv_right (n : ℕ) (x : Fin (n + n) → ZMod 2) :
    vecToPoly n (fun j => shiftEquiv n x (Fin.natAdd n j)) =
      (vecToPoly n (fun j => x (Fin.natAdd n j))).comp (Polynomial.X + 1) := by
  have h1 : (fun j : Fin n => shiftEquiv n x (Fin.natAdd n j)) =
      fun j => ((vecToPoly n (fun j' => x (Fin.natAdd n j'))).comp (Polynomial.X + 1)).coeff j.val := by
    funext j
    have hnot : ¬ (Fin.natAdd n j).val < n := by simp
    change (if h : (Fin.natAdd n j).val < n then shiftVecEquiv n (fun i => x (Fin.castAdd n i)) ⟨(Fin.natAdd n j).val, h⟩
      else shiftVecEquiv n (fun j' => x (Fin.natAdd n j')) ⟨(Fin.natAdd n j).val - n, by have := j.isLt; omega⟩) = _
    simp only [hnot, ↓reduceDIte, shiftVecEquiv]
    simp
  rw [h1]; exact vecToPoly_comp_X_add_one_eq n _

private theorem polyMul_natDegree_lt {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + n) → ZMod 2) :
    (vecToPoly n (fun i => x (Fin.castAdd n i)) * vecToPoly n (fun j => x (Fin.natAdd n j))).natDegree < n + n - 1 := by
  by_cases hA : vecToPoly n (fun i => x (Fin.castAdd n i)) = 0
  · rw [hA, zero_mul, Polynomial.natDegree_zero]; omega
  · by_cases hB : vecToPoly n (fun j => x (Fin.natAdd n j)) = 0
    · rw [hB, mul_zero, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.natDegree_mul hA hB]
      have := vecToPoly_natDegree_lt hn (fun i => x (Fin.castAdd n i))
      have := vecToPoly_natDegree_lt hn (fun j => x (Fin.natAdd n j))
      omega

private theorem poly_eq_sum_fin {m : ℕ} (P : Polynomial (ZMod 2)) (hdeg : P.natDegree < m) :
    P = ∑ r : Fin m, Polynomial.C (P.coeff r.val) * Polynomial.X ^ r.val := by
  ext k
  conv_rhs => rw [← Polynomial.lcoeff_apply, map_sum]
  have hsc : (∑ r : Fin m, (Polynomial.lcoeff (ZMod 2) k) (Polynomial.C (P.coeff r.val) * Polynomial.X ^ r.val)) =
      ∑ r : Fin m, P.coeff r.val * (if k = r.val then 1 else 0) :=
    Finset.sum_congr rfl fun r _ => by rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [hsc]
  by_cases hk : k < m
  · have ht : ∀ r : Fin m, P.coeff r.val * (if k = r.val then (1 : ZMod 2) else 0) =
        if r = ⟨k, hk⟩ then P.coeff k else 0 := fun r => by
      by_cases hr : r = ⟨k, hk⟩
      · subst hr; simp
      · have hne : k ≠ r.val := fun h => hr (Fin.ext h.symm); simp [hr, hne]
    simp_rw [ht]; simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    symm; refine Finset.sum_eq_zero fun r _ => ?_
    have : k ≠ r.val := by have := r.isLt; omega
    simp [this]

theorem polyMulZ2Asym_shiftEquiv_mem_ambient {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + n - 1)) :
    (fun x => polyMulZ2Asym n n (shiftEquiv n x) k) ∈ ambientSubspace (polyMulZ2Asym n n) := by
  let coef : Fin (n + n - 1) → ZMod 2 := fun r => ((Polynomial.X + (1 : Polynomial (ZMod 2))) ^ r.val).coeff k.val
  have heq : (fun x => polyMulZ2Asym n n (shiftEquiv n x) k) =
      mulQuadMask n n coef := by
    funext x
    rw [polyMulZ2Asym_eq_polyMul_coeff, vecToPoly_shiftEquiv_left, vecToPoly_shiftEquiv_right, ← Polynomial.mul_comp]
    set C := vecToPoly n (fun i => x (Fin.castAdd n i)) * vecToPoly n (fun j => x (Fin.natAdd n j))
    have hC_sum : C = ∑ r : Fin (n + n - 1), Polynomial.C (C.coeff r.val) * Polynomial.X ^ r.val :=
      poly_eq_sum_fin C (polyMul_natDegree_lt hn x)
    conv_lhs => rw [hC_sum, Polynomial.sum_comp]
    rw [← Polynomial.lcoeff_apply, map_sum]
    unfold mulQuadMask
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.lcoeff_apply, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coeff_C_mul, polyMulZ2Asym_eq_polyMul_coeff, mul_comm]
  rw [heq, ambientSubspace_polyMulZ2Asym_eq]
  exact Submodule.mem_sup_right ⟨coef, rfl⟩

theorem mulQuadMask_shiftEquiv_C0 {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + n) → ZMod 2) :
    mulQuadMask n n (maskC0 n n) (shiftEquiv n x) = mulQuadMask n n (maskC1 n n) x := by
  have h0 : mulQuadMask n n (maskC0 n n) (shiftEquiv n x) = polyMulZ2Asym n n (shiftEquiv n x) ⟨0, by omega⟩ := by
    unfold mulQuadMask maskC0
    have ht : ∀ k : Fin (n + n - 1), (if k.val = 0 then (1 : ZMod 2) else 0) * polyMulZ2Asym n n (shiftEquiv n x) k =
        if k = ⟨0, by omega⟩ then polyMulZ2Asym n n (shiftEquiv n x) ⟨0, by omega⟩ else 0 := fun k => by
      by_cases hk : k = ⟨0, by omega⟩
      · subst hk; simp
      · have : k.val ≠ 0 := fun h => hk (Fin.ext h); simp [hk, this]
    simp_rw [ht]; simp
  rw [h0, polyMulZ2Asym_eq_polyMul_coeff, vecToPoly_shiftEquiv_left, vecToPoly_shiftEquiv_right, ← Polynomial.mul_comp]
  set C := vecToPoly n (fun i => x (Fin.castAdd n i)) * vecToPoly n (fun j => x (Fin.natAdd n j))
  have hc0 : (C.comp (Polynomial.X + 1)).coeff 0 = C.eval 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]; simp
  rw [hc0, Polynomial.eval_eq_sum_range' (polyMul_natDegree_lt hn x), ← Fin.sum_univ_eq_sum_range]
  unfold mulQuadMask maskC1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, one_mul, polyMulZ2Asym_eq_polyMul_coeff]

theorem mulQuadMask_shiftEquiv_C1 {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + n) → ZMod 2) :
    mulQuadMask n n (maskC1 n n) (shiftEquiv n x) = mulQuadMask n n (maskC0 n n) x := by
  have h := mulQuadMask_shiftEquiv_C0 hn (shiftEquiv n x)
  have hinv : shiftEquiv n (shiftEquiv n x) = x := (shiftEquiv n).left_inv x
  rw [hinv] at h; exact h.symm

theorem mulQuadMask_shiftEquiv_CInf {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + n) → ZMod 2) :
    mulQuadMask n n (maskCInf n n) (shiftEquiv n x) = mulQuadMask n n (maskCInf n n) x := by
  have hInf : ∀ y, mulQuadMask n n (maskCInf n n) y = polyMulZ2Asym n n y ⟨n + n - 2, by omega⟩ := fun y => by
    unfold mulQuadMask maskCInf
    have ht : ∀ k : Fin (n + n - 1), (if k.val = n + n - 2 then (1 : ZMod 2) else 0) * polyMulZ2Asym n n y k =
        if k = ⟨n + n - 2, by omega⟩ then polyMulZ2Asym n n y ⟨n + n - 2, by omega⟩ else 0 := fun k => by
      by_cases hk : k = ⟨n + n - 2, by omega⟩
      · subst hk; simp
      · have : k.val ≠ n + n - 2 := fun h => hk (Fin.ext h); simp [hk, this]
    simp_rw [ht]; simp
  rw [hInf, hInf, polyMulZ2Asym_eq_polyMul_coeff, polyMulZ2Asym_eq_polyMul_coeff,
    vecToPoly_shiftEquiv_left, vecToPoly_shiftEquiv_right, ← Polynomial.mul_comp]
  set C := vecToPoly n (fun i => x (Fin.castAdd n i)) * vecToPoly n (fun j => x (Fin.natAdd n j))
  have hC_sum : C = ∑ r : Fin (n + n - 1), Polynomial.C (C.coeff r.val) * Polynomial.X ^ r.val :=
    poly_eq_sum_fin C (polyMul_natDegree_lt hn x)
  conv_lhs => rw [hC_sum, Polynomial.sum_comp]
  rw [← Polynomial.lcoeff_apply, map_sum]
  have hsc : (∑ r : Fin (n + n - 1), (Polynomial.lcoeff (ZMod 2) (n + n - 2))
      ((Polynomial.C (C.coeff r.val) * Polynomial.X ^ r.val).comp (Polynomial.X + 1))) =
      ∑ r : Fin (n + n - 1), C.coeff r.val * ((Polynomial.X + (1 : Polynomial (ZMod 2))) ^ r.val).coeff (n + n - 2) :=
    Finset.sum_congr rfl fun r _ => by
      rw [Polynomial.lcoeff_apply, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.coeff_C_mul]
  rw [hsc]
  have hmon : (Polynomial.X + (1 : Polynomial (ZMod 2))).Monic := Polynomial.monic_X_add_C 1
  have hdeg1 : (Polynomial.X + (1 : Polynomial (ZMod 2))).natDegree = 1 := Polynomial.natDegree_X_add_C 1
  have ht : ∀ r : Fin (n + n - 1),
      C.coeff r.val * ((Polynomial.X + (1 : Polynomial (ZMod 2))) ^ r.val).coeff (n + n - 2) =
      if r = ⟨n + n - 2, by omega⟩ then C.coeff (n + n - 2) else 0 := fun r => by
    by_cases hr : r = ⟨n + n - 2, by omega⟩
    · subst hr
      have hlead : ((Polynomial.X + (1 : Polynomial (ZMod 2))) ^ (n + n - 2)).coeff (n + n - 2) = 1 := by
        have hm := hmon.pow (n + n - 2)
        have hd : ((Polynomial.X + (1 : Polynomial (ZMod 2))) ^ (n + n - 2)).natDegree = n + n - 2 := by
          rw [hmon.natDegree_pow (n + n - 2), hdeg1, mul_one]
        simpa [hd] using hm.coeff_natDegree
      simp [hlead]
    · have hlt : r.val < n + n - 2 := by have := r.isLt; have : r.val ≠ n + n - 2 := fun h => hr (Fin.ext h); omega
      have h0 : ((Polynomial.X + (1 : Polynomial (ZMod 2))) ^ r.val).coeff (n + n - 2) = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have hd : ((Polynomial.X + (1 : Polynomial (ZMod 2))) ^ r.val).natDegree ≤ r.val := by
          calc _ ≤ r.val * (Polynomial.X + (1 : Polynomial (ZMod 2))).natDegree := Polynomial.natDegree_pow_le
            _ = r.val := by rw [hdeg1, mul_one]
        omega
      simp [hr, h0]
  simp_rw [ht]; simp

private theorem fin_sum_split_zero {n : ℕ} (hn : 1 ≤ n) {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    (∑ i : Fin n, f i) = f ⟨0, by omega⟩ + ∑ i : Fin (n - 1), f ⟨i.val + 1, by have := i.isLt; omega⟩ := by
  have heq : n = (n - 1) + 1 := by omega
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr heq.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
  congr 1

private theorem fin_sum_split_last {n : ℕ} (hn : 1 ≤ n) {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    (∑ i : Fin n, f i) = (∑ i : Fin (n - 1), f ⟨i.val, by have := i.isLt; omega⟩) + f ⟨n - 1, by omega⟩ := by
  have heq : n = (n - 1) + 1 := by omega
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr heq.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
  congr 1

/-- Concrete Drop 1: for `w = aff + mulQuadMask n n (maskC0 n n)` (`69 ≤ n`), there exists an
injective affine map `(L, t)` killing `w` whose pullback of `polyMulZ2Asym n n` is `SlackClosed 1`! -/
private theorem exists_drop_C0 {n : ℕ} (hn : 69 ≤ n) {aff : Z2Fun (n + n)} (haff : aff ∈ affineSubspace (n + n)) :
    ∃ (d' : ℕ) (L : (Fin d' → ZMod 2) →ₗ[ZMod 2] (Fin (n + n) → ZMod 2)) (t : Fin (n + n) → ZMod 2),
      Function.Injective L ∧
      (∀ x, (aff + mulQuadMask n n (maskC0 n n)) (L x + t) = 0) ∧
      SlackClosed 1 (polyMulPullback (na := n) (nb := n) L t) := by
  let ι₁ : (Fin ((n - 1) + n) → ZMod 2) →ₗ[ZMod 2] (Fin (n + n) → ZMod 2) :=
    { toFun := fun x idx =>
        if h0 : idx.val = 0 then 0
        else if hn1 : idx.val < n then x (Fin.castAdd n ⟨idx.val - 1, by omega⟩)
        else x (Fin.natAdd (n - 1) ⟨idx.val - n, by have := idx.isLt; omega⟩)
      map_add' := fun u v => by
        funext idx; by_cases h0 : idx.val = 0
        · simp [h0]
        · by_cases hn1 : idx.val < n <;> simp [h0, hn1]
      map_smul' := fun c u => by
        funext idx; by_cases h0 : idx.val = 0
        · simp [h0]
        · by_cases hn1 : idx.val < n <;> simp [h0, hn1] }
  have hι₁_inj : Function.Injective ι₁ := by
    intro u v h; funext idx
    by_cases hlt : idx.val < n - 1
    · have h1 := congrFun h ⟨idx.val + 1, by omega⟩
      simp only [ι₁, LinearMap.coe_mk, AddHom.coe_mk, show idx.val + 1 ≠ 0 by omega,
        show idx.val + 1 < n by omega, ↓reduceDIte] at h1
      have heq : Fin.castAdd n (⟨idx.val + 1 - 1, by omega⟩ : Fin (n - 1)) = idx := Fin.ext (by simp)
      rwa [heq] at h1
    · have h1 := congrFun h ⟨n + (idx.val - (n - 1)), by have := idx.isLt; omega⟩
      simp only [ι₁, LinearMap.coe_mk, AddHom.coe_mk, show n + (idx.val - (n - 1)) ≠ 0 by omega,
        show ¬ n + (idx.val - (n - 1)) < n by omega, ↓reduceDIte] at h1
      have heq : Fin.natAdd (n - 1) (⟨n + (idx.val - (n - 1)) - n, by have := idx.isLt; omega⟩ : Fin n) = idx :=
        Fin.ext (by simp; omega)
      rwa [heq] at h1
  have hpull1_amb : ∀ {d'' : ℕ} (L' : (Fin d'' → ZMod 2) →ₗ[ZMod 2] (Fin ((n - 1) + n) → ZMod 2))
      (t' : Fin ((n - 1) + n) → ZMod 2),
      ambientSubspace (polyMulPullback (na := n) (nb := n) (ι₁.comp L') (ι₁ t')) =
      ambientSubspace (polyMulPullback (na := n - 1) (nb := n) L' t') := by
    intro d'' L' t'
    have hmul_eq : ∀ (y : Fin ((n - 1) + n) → ZMod 2) (k : Fin (n + n - 1)),
        polyMulZ2Asym n n (ι₁ y) k =
          if hk : k.val = 0 then 0
          else polyMulZ2Asym (n - 1) n y ⟨k.val - 1, by have := k.isLt; omega⟩ := by
      intro y k
      unfold polyMulZ2Asym
      rw [fin_sum_split_zero (by omega)]
      have h0_term : (∑ j : Fin n, if (⟨0, by omega⟩ : Fin n).val + j.val = k.val then
          ι₁ y (Fin.castAdd n ⟨0, by omega⟩) * ι₁ y (Fin.natAdd n j) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hzero : ι₁ y (Fin.castAdd n ⟨0, by omega⟩) = 0 := by simp [ι₁]
        rw [hzero, zero_mul, ite_self]
      rw [h0_term, zero_add]
      by_cases hk : k.val = 0
      · simp only [hk, ↓reduceDIte]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        have hne : (i.val + 1) + j.val ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
      · simp only [hk, ↓reduceDIte]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have ha' : ι₁ y (Fin.castAdd n ⟨i.val + 1, by have := i.isLt; omega⟩) = y (Fin.castAdd n i) := by
          simp only [ι₁, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_castAdd,
            show i.val + 1 ≠ 0 by omega, show i.val + 1 < n by have := i.isLt; omega, ↓reduceDIte]
          exact congrArg y (Fin.ext (by simp))
        have hb' : ι₁ y (Fin.natAdd n j) = y (Fin.natAdd (n - 1) j) := by
          have hne0 : (Fin.natAdd n j).val ≠ 0 := by simp; omega
          have hnot : ¬ (Fin.natAdd n j).val < n := by simp
          simp only [ι₁, LinearMap.coe_mk, AddHom.coe_mk, hne0, hnot, ↓reduceDIte]
          exact congrArg y (Fin.ext (by simp))
        rw [ha', hb']
        have hcond : ((i.val + 1) + j.val = k.val) ↔ (i.val + j.val = k.val - 1) := by omega
        by_cases h : i.val + j.val = k.val - 1
        · simp [h, hcond.mpr h]
        · have h' : ¬ (i.val + 1) + j.val = k.val := fun hh => h (hcond.mp hh)
          simp [h, h']
    unfold ambientSubspace; congr 1
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      have hfun : (fun x => polyMulPullback (na := n) (nb := n) (ι₁.comp L') (ι₁ t') x k) =
          if hk : k.val = 0 then 0 else fun x => polyMulPullback (na := n - 1) (nb := n) L' t' x ⟨k.val - 1, by have := k.isLt; omega⟩ := by
        funext x; simp only [polyMulPullback, LinearMap.comp_apply, ← map_add, hmul_eq]
        split_ifs <;> rfl
      dsimp only; rw [hfun]; split_ifs
      · exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨_, rfl⟩
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      have hfun : (fun x => polyMulPullback (na := n - 1) (nb := n) L' t' x k) =
          fun x => polyMulPullback (na := n) (nb := n) (ι₁.comp L') (ι₁ t') x ⟨k.val + 1, by have := k.isLt; omega⟩ := by
        funext x; simp only [polyMulPullback, LinearMap.comp_apply, ← map_add, hmul_eq,
          show k.val + 1 ≠ 0 by omega, ↓reduceDIte]
        exact congrArg (polyMulZ2Asym (n - 1) n (L' x + t')) (Fin.ext (by simp))
      dsimp only; rw [hfun]; exact Submodule.subset_span ⟨_, rfl⟩
  by_cases hex0 : ∃ y : Fin ((n - 1) + n) → ZMod 2, aff (ι₁ y) = 0
  · have haff1 : (fun y => aff (ι₁ y)) ∈ affineSubspace ((n - 1) + n) := by
      simpa using comp_affine_mem_polySubspace haff ι₁ 0
    obtain ⟨d'', c', L', t', hdim', hcod', hL'inj, hzero'⟩ :=
      exists_lagrangian_affine_zero (polySubspace_mono (by omega) haff1) hex0
    have hc'1 : c' ≤ 1 := by rw [polarRank_eq_zero_of_affine haff1] at hcod'; omega
    refine ⟨d'', ι₁.comp L', ι₁ t', hι₁_inj.comp hL'inj, ?_, ?_⟩
    · intro x
      have hC0 : mulQuadMask n n (maskC0 n n) (ι₁ (L' x + t')) = 0 := by
        change mulQuadMask n n (maskE8 n n 0) (ι₁ (L' x + t')) = 0
        rw [mulQuadMask_maskE8_eq_Q16 (by omega) (by omega) 0]
        simp [Q16Basis, π16, placeForm, ι₁, show 0 < n by omega]
      change aff ((ι₁.comp L') x + ι₁ t') + mulQuadMask n n (maskC0 n n) ((ι₁.comp L') x + ι₁ t') = 0
      rw [LinearMap.comp_apply, ← map_add, hC0, add_zero]; exact hzero' x
    · have hS1 : SlackClosed 1 (polyMulPullback (na := n - 1) (nb := n) L' t') :=
        polyMulAsym_codim1_slackClosed1 (na := n - 1) (nb := n)
          (by omega) (by omega) (by omega) hc'1 L' t' hL'inj (by omega)
      have hamb := hpull1_amb L' t'
      exact fun {g} z hz hA hW => hS1 z hz (hamb ▸ hA) (hamb ▸ hW)
  · push Not at hex0
    have haff_ι₁ : ∀ y, aff (ι₁ y) = 1 := fun y => by
      rcases z2_eq_zero_or_one (aff (ι₁ y)) with h0 | h1
      · exact absurd h0 (hex0 y)
      · exact h1
    rcases (mem_affineSubspace_iff aff).mp haff with ⟨c0, w0, haff_eq⟩
    have hc0_one : c0 = 1 := by
      have h := haff_ι₁ 0; rw [haff_eq, map_zero] at h; simpa using h
    have hw_zero : ∀ idx : Fin (n + n), idx.val ≠ 0 → w0 idx = 0 := by
      intro idx hne
      have hmem : Pi.single idx (1 : ZMod 2) ∈ LinearMap.range ι₁ := by
        by_cases hlt : idx.val < n
        · refine ⟨Pi.single (Fin.castAdd n ⟨idx.val - 1, by omega⟩) 1, ?_⟩
          funext j
          by_cases hj0 : j.val = 0
          · simp only [ι₁, LinearMap.coe_mk, AddHom.coe_mk, hj0, ↓reduceDIte]
            have hji : j ≠ idx := fun h => hne (by rw [← h, hj0])
            rw [Pi.single_eq_of_ne hji]
          · by_cases hjn : j.val < n
            · simp only [ι₁, LinearMap.coe_mk, AddHom.coe_mk, hj0, hjn, ↓reduceDIte]
              by_cases hji : j = idx
              · subst hji; rw [Pi.single_eq_same, Pi.single_eq_same]
              · have hne' : Fin.castAdd n (⟨j.val - 1, by omega⟩ : Fin (n - 1)) ≠
                    Fin.castAdd n (⟨idx.val - 1, by omega⟩ : Fin (n - 1)) := fun he =>
                  hji (Fin.ext (by have := congrArg Fin.val he; simp at this; omega))
                rw [Pi.single_eq_of_ne hne', Pi.single_eq_of_ne hji]
            · simp only [ι₁, LinearMap.coe_mk, AddHom.coe_mk, hj0, hjn, ↓reduceDIte]
              have hji : j ≠ idx := fun h => hjn (h ▸ hlt)
              have hne' : Fin.natAdd (n - 1) (⟨j.val - n, by have := j.isLt; omega⟩ : Fin n) ≠
                  Fin.castAdd n (⟨idx.val - 1, by omega⟩ : Fin (n - 1)) := fun he => by
                have := congrArg Fin.val he; simp at this; omega
              rw [Pi.single_eq_of_ne hne', Pi.single_eq_of_ne hji]
        · refine ⟨Pi.single (Fin.natAdd (n - 1) ⟨idx.val - n, by have := idx.isLt; omega⟩) 1, ?_⟩
          funext j
          by_cases hj0 : j.val = 0
          · simp only [ι₁, LinearMap.coe_mk, AddHom.coe_mk, hj0, ↓reduceDIte]
            have hji : j ≠ idx := fun h => hne (by rw [← h, hj0])
            rw [Pi.single_eq_of_ne hji]
          · by_cases hjn : j.val < n
            · simp only [ι₁, LinearMap.coe_mk, AddHom.coe_mk, hj0, hjn, ↓reduceDIte]
              have hji : j ≠ idx := fun h => hlt (h ▸ hjn)
              have hne' : Fin.castAdd n (⟨j.val - 1, by omega⟩ : Fin (n - 1)) ≠
                  Fin.natAdd (n - 1) (⟨idx.val - n, by have := idx.isLt; omega⟩ : Fin n) := fun he => by
                have := congrArg Fin.val he; simp at this; omega
              rw [Pi.single_eq_of_ne hne', Pi.single_eq_of_ne hji]
            · simp only [ι₁, LinearMap.coe_mk, AddHom.coe_mk, hj0, hjn, ↓reduceDIte]
              by_cases hji : j = idx
              · subst hji; rw [Pi.single_eq_same, Pi.single_eq_same]
              · have hne' : Fin.natAdd (n - 1) (⟨j.val - n, by have := j.isLt; omega⟩ : Fin n) ≠
                    Fin.natAdd (n - 1) (⟨idx.val - n, by have := idx.isLt; omega⟩ : Fin n) := fun he =>
                  hji (Fin.ext (by have := congrArg Fin.val he; simp at this; omega))
                rw [Pi.single_eq_of_ne hne', Pi.single_eq_of_ne hji]
      rcases hmem with ⟨y, hy⟩
      have h1 := haff_ι₁ y
      rw [hy, haff_eq, hc0_one] at h1
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
      rcases z2_eq_zero_or_one (w0 idx) with h0 | h1'
      · exact h0
      · rw [h1'] at h1; exact absurd h1 (by decide)
    let ι₂ : (Fin ((n - 1) + (n - 1)) → ZMod 2) →ₗ[ZMod 2] (Fin (n + n) → ZMod 2) :=
      { toFun := fun x idx =>
          if h0 : idx.val = 0 then 0
          else if hn1 : idx.val < n then x (Fin.castAdd (n - 1) ⟨idx.val - 1, by omega⟩)
          else if hn2 : idx.val = n then 0
          else x (Fin.natAdd (n - 1) ⟨idx.val - n - 1, by have := idx.isLt; omega⟩)
        map_add' := fun u v => by
          funext idx; by_cases h0 : idx.val = 0
          · simp [h0]
          · by_cases hn1 : idx.val < n
            · simp [h0, hn1]
            · by_cases hn2 : idx.val = n <;> simp [h0, hn1, hn2]
        map_smul' := fun c u => by
          funext idx; by_cases h0 : idx.val = 0
          · simp [h0]
          · by_cases hn1 : idx.val < n
            · simp [h0, hn1]
            · by_cases hn2 : idx.val = n <;> simp [h0, hn1, hn2] }
    have hι₂_inj : Function.Injective ι₂ := by
      intro u v h; funext idx
      by_cases hlt : idx.val < n - 1
      · have h1 := congrFun h ⟨idx.val + 1, by omega⟩
        simp only [ι₂, LinearMap.coe_mk, AddHom.coe_mk, show idx.val + 1 ≠ 0 by omega,
          show idx.val + 1 < n by omega, ↓reduceDIte] at h1
        have heq : Fin.castAdd (n - 1) (⟨idx.val + 1 - 1, by omega⟩ : Fin (n - 1)) = idx := Fin.ext (by simp)
        rwa [heq] at h1
      · have h1 := congrFun h ⟨n + 1 + (idx.val - (n - 1)), by have := idx.isLt; omega⟩
        simp only [ι₂, LinearMap.coe_mk, AddHom.coe_mk, show n + 1 + (idx.val - (n - 1)) ≠ 0 by omega,
          show ¬ n + 1 + (idx.val - (n - 1)) < n by omega, show n + 1 + (idx.val - (n - 1)) ≠ n by omega,
          ↓reduceDIte] at h1
        have heq : Fin.natAdd (n - 1) (⟨n + 1 + (idx.val - (n - 1)) - n - 1, by have := idx.isLt; omega⟩ : Fin (n - 1)) = idx :=
          Fin.ext (by simp; omega)
        rwa [heq] at h1
    let t₂ : Fin (n + n) → ZMod 2 :=
      Pi.single ⟨0, by omega⟩ 1 + (w0 ⟨0, by omega⟩ + 1) • Pi.single ⟨n, by omega⟩ 1
    refine ⟨(n - 1) + (n - 1), ι₂, t₂, hι₂_inj, ?_, ?_⟩
    · intro x
      have ha0 : (ι₂ x + t₂) (Fin.castAdd n ⟨0, by omega⟩) = 1 := by
        simp [ι₂, t₂, show (0 : ℕ) ≠ n by omega]
      have hb0 : (ι₂ x + t₂) (Fin.natAdd n ⟨0, by omega⟩) = w0 ⟨0, by omega⟩ + 1 := by
        simp [ι₂, t₂, show n ≠ 0 by omega]
      have hC0 : mulQuadMask n n (maskC0 n n) (ι₂ x + t₂) = w0 ⟨0, by omega⟩ + 1 := by
        change mulQuadMask n n (maskE8 n n 0) (ι₂ x + t₂) = w0 ⟨0, by omega⟩ + 1
        rw [mulQuadMask_maskE8_eq_Q16 (by omega) (by omega) 0]
        change (if h : 0 < n then (ι₂ x + t₂) (Fin.castAdd n ⟨0, h⟩) else 0) *
          (if h : 0 < n then (ι₂ x + t₂) (Fin.natAdd n ⟨0, h⟩) else 0) = _
        simp only [show 0 < n by omega, ↓reduceDIte, ha0, hb0, one_mul]
      have haff_val : aff (ι₂ x + t₂) = 1 + w0 ⟨0, by omega⟩ := by
        rw [haff_eq, hc0_one]
        have hterm : ∀ idx : Fin (n + n), w0 idx * (ι₂ x + t₂) idx =
            if idx = ⟨0, by omega⟩ then w0 ⟨0, by omega⟩ else 0 := fun idx => by
          by_cases h0 : idx = ⟨0, by omega⟩
          · subst h0; have : (ι₂ x + t₂) ⟨0, by omega⟩ = 1 := ha0; simp [this]
          · rw [hw_zero idx (fun hv => h0 (Fin.ext hv))]; simp [h0]
        simp_rw [hterm]; simp
      change aff (ι₂ x + t₂) + mulQuadMask n n (maskC0 n n) (ι₂ x + t₂) = 0
      rw [haff_val, hC0]
      have h1 := z2_add_self (1 : ZMod 2); have h2 := z2_add_self (w0 ⟨0, by omega⟩)
      calc (1 + w0 ⟨0, by omega⟩) + (w0 ⟨0, by omega⟩ + 1)
          = (1 + 1) + (w0 ⟨0, by omega⟩ + w0 ⟨0, by omega⟩) := by ring
        _ = 0 := by rw [h1, h2, add_zero]
    · have hamb_eq : ambientSubspace (polyMulPullback (na := n) (nb := n) ι₂ t₂) =
          ambientSubspace (polyMulZ2Asym (n - 1) (n - 1)) := by
        have hdecomp : ∀ (k : Fin (n + n - 1)),
            ∃ affk ∈ affineSubspace ((n - 1) + (n - 1)),
              (fun x => polyMulPullback (na := n) (nb := n) ι₂ t₂ x k) =
                affk + if hk : 2 ≤ k.val then fun x => polyMulZ2Asym (n - 1) (n - 1) x ⟨k.val - 2, by have := k.isLt; omega⟩
                       else 0 := by
          intro k
          have hstep : ∀ x : Fin ((n - 1) + (n - 1)) → ZMod 2,
              polyMulZ2Asym n n (ι₂ x + t₂) k =
                (∑ j : Fin n, if 0 + j.val = k.val then
                  (ι₂ x + t₂) (Fin.castAdd n ⟨0, by omega⟩) * (ι₂ x + t₂) (Fin.natAdd n j) else 0) +
                (∑ i : Fin (n - 1), if (i.val + 1) + 0 = k.val then
                  (ι₂ x + t₂) (Fin.castAdd n ⟨i.val + 1, by have := i.isLt; omega⟩) * (ι₂ x + t₂) (Fin.natAdd n ⟨0, by omega⟩) else 0) +
                (if hk : 2 ≤ k.val then polyMulZ2Asym (n - 1) (n - 1) x ⟨k.val - 2, by have := k.isLt; omega⟩ else 0) := by
            intro x
            unfold polyMulZ2Asym
            rw [fin_sum_split_zero (by omega)]
            have hinner_sp : ∀ i : Fin (n - 1),
                (∑ j : Fin n, if (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin n).val + j.val = k.val then
                  (ι₂ x + t₂) (Fin.castAdd n ⟨i.val + 1, by have := i.isLt; omega⟩) * (ι₂ x + t₂) (Fin.natAdd n j) else 0) =
                (if (i.val + 1) + 0 = k.val then
                  (ι₂ x + t₂) (Fin.castAdd n ⟨i.val + 1, by have := i.isLt; omega⟩) * (ι₂ x + t₂) (Fin.natAdd n ⟨0, by omega⟩) else 0) +
                ∑ j : Fin (n - 1), if (i.val + 1) + (j.val + 1) = k.val then
                  (ι₂ x + t₂) (Fin.castAdd n ⟨i.val + 1, by have := i.isLt; omega⟩) * (ι₂ x + t₂) (Fin.natAdd n ⟨j.val + 1, by have := j.isLt; omega⟩) else 0 :=
              fun i => fin_sum_split_zero (by omega) _
            simp_rw [hinner_sp, Finset.sum_add_distrib]
            rw [← add_assoc]
            congr 1
            have ha' : ∀ i : Fin (n - 1), (ι₂ x + t₂) (Fin.castAdd n ⟨i.val + 1, by have := i.isLt; omega⟩) = x (Fin.castAdd (n - 1) i) := fun i => by
              have hι : ι₂ x (Fin.castAdd n ⟨i.val + 1, by have := i.isLt; omega⟩) = x (Fin.castAdd (n - 1) i) := by
                dsimp only [ι₂, LinearMap.coe_mk, AddHom.coe_mk]
                split_ifs with h1 h2 h3
                · simp at h1
                · exact congrArg x (Fin.ext (by simp))
                · exfalso; apply h2; simp; omega
                · exfalso; apply h2; simp; omega
              have ht : t₂ (Fin.castAdd n ⟨i.val + 1, by have := i.isLt; omega⟩) = 0 := by
                have hne_z : Fin.castAdd n (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; simp at this
                have hne_n : Fin.castAdd n (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin n) ≠ ⟨n, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; simp at this; omega
                simp only [t₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                  Pi.single_eq_of_ne hne_z, Pi.single_eq_of_ne hne_n, mul_zero, add_zero]
              simp only [Pi.add_apply, hι, ht, add_zero]
            have hb' : ∀ j : Fin (n - 1), (ι₂ x + t₂) (Fin.natAdd n ⟨j.val + 1, by have := j.isLt; omega⟩) = x (Fin.natAdd (n - 1) j) := fun j => by
              have hι : ι₂ x (Fin.natAdd n ⟨j.val + 1, by have := j.isLt; omega⟩) = x (Fin.natAdd (n - 1) j) := by
                dsimp only [ι₂, LinearMap.coe_mk, AddHom.coe_mk]
                split_ifs with h1 h2 h3
                · simp at h1
                · simp at h2
                · simp at h3
                · exact congrArg x (Fin.ext (by simp))
              have ht : t₂ (Fin.natAdd n ⟨j.val + 1, by have := j.isLt; omega⟩) = 0 := by
                have hne_z : Fin.natAdd n (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; simp at this
                have hne_n : Fin.natAdd n (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin n) ≠ ⟨n, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; simp at this
                simp only [t₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                  Pi.single_eq_of_ne hne_z, Pi.single_eq_of_ne hne_n, mul_zero, add_zero]
              simp only [Pi.add_apply, hι, ht, add_zero]
            by_cases hk : 2 ≤ k.val
            · simp only [hk, ↓reduceDIte]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [ha' i, hb' j]
              have hcond : ((i.val + 1) + (j.val + 1) = k.val) ↔ (i.val + j.val = k.val - 2) := by omega
              by_cases h : i.val + j.val = k.val - 2
              · simp [h, hcond.mpr h]
              · have h' : ¬ (i.val + 1) + (j.val + 1) = k.val := fun hh => h (hcond.mp hh)
                simp [h, h']
            · simp only [hk, ↓reduceDIte]
              refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
              have hne : (i.val + 1) + (j.val + 1) ≠ k.val := by omega
              simp only [hne, ↓reduceIte]
          have hlin1 : (fun x : Fin ((n - 1) + (n - 1)) → ZMod 2 =>
              ∑ j : Fin n, if 0 + j.val = k.val then
                (ι₂ x + t₂) (Fin.castAdd n ⟨0, by omega⟩) * (ι₂ x + t₂) (Fin.natAdd n j) else 0) ∈ affineSubspace _ := by
            have hconst : ∀ x, (ι₂ x + t₂) (Fin.castAdd n ⟨0, by omega⟩) = 1 := fun x => by
              simp [ι₂, t₂, show (0 : ℕ) ≠ n by omega]
            simp_rw [hconst, one_mul]
            rw [show (fun x => ∑ j : Fin n, if 0 + j.val = k.val then (ι₂ x + t₂) (Fin.natAdd n j) else 0) =
                ∑ j : Fin n, (fun x => if 0 + j.val = k.val then (ι₂ x + t₂) (Fin.natAdd n j) else 0) by
              funext x; simp [Finset.sum_apply]]
            refine Submodule.sum_mem _ fun j _ => ?_
            by_cases h : 0 + j.val = k.val
            · simp only [h, ↓reduceIte]
              exact comp_affine_mem_polySubspace (coord_mem_affineSubspace (Fin.natAdd n j)) ι₂ t₂
            · simp only [h, ↓reduceIte]; exact Submodule.zero_mem _
          have hlin2 : (fun x : Fin ((n - 1) + (n - 1)) → ZMod 2 =>
              ∑ i : Fin (n - 1), if (i.val + 1) + 0 = k.val then
                (ι₂ x + t₂) (Fin.castAdd n ⟨i.val + 1, by have := i.isLt; omega⟩) * (ι₂ x + t₂) (Fin.natAdd n ⟨0, by omega⟩) else 0) ∈ affineSubspace _ := by
            have hconst : ∀ x, (ι₂ x + t₂) (Fin.natAdd n ⟨0, by omega⟩) = w0 ⟨0, by omega⟩ + 1 := fun x => by
              simp [ι₂, t₂, show n ≠ 0 by omega]
            simp_rw [hconst]
            rw [show (fun x => ∑ i : Fin (n - 1), if (i.val + 1) + 0 = k.val then
                  (ι₂ x + t₂) (Fin.castAdd n ⟨i.val + 1, by have := i.isLt; omega⟩) * (w0 ⟨0, by omega⟩ + 1) else 0) =
                ∑ i : Fin (n - 1), (fun x => if (i.val + 1) + 0 = k.val then
                  (ι₂ x + t₂) (Fin.castAdd n ⟨i.val + 1, by have := i.isLt; omega⟩) * (w0 ⟨0, by omega⟩ + 1) else 0) by
              funext x; simp [Finset.sum_apply]]
            refine Submodule.sum_mem _ fun i _ => ?_
            split_ifs
            · have hsc : (fun x => (ι₂ x + t₂) (Fin.castAdd n ⟨i.val + 1, by have := i.isLt; omega⟩) * (w0 ⟨0, by omega⟩ + 1)) =
                  (w0 ⟨0, by omega⟩ + 1) • fun x => (ι₂ x + t₂) (Fin.castAdd n ⟨i.val + 1, by have := i.isLt; omega⟩) := by
                funext x; simp [mul_comm]
              rw [hsc]
              exact Submodule.smul_mem _ _ (comp_affine_mem_polySubspace (coord_mem_affineSubspace (Fin.castAdd n ⟨i.val + 1, by have := i.isLt; omega⟩)) ι₂ t₂)
            · exact Submodule.zero_mem _
          refine ⟨_, (affineSubspace _).add_mem hlin1 hlin2, ?_⟩
          funext x; simp only [polyMulPullback, Pi.add_apply]; rw [hstep x]; split_ifs <;> rfl
        apply le_antisymm
        · apply sup_le le_sup_left
          rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
          rcases hdecomp k with ⟨affk, haffk, heq⟩
          dsimp only; rw [heq]; split_ifs
          · exact Submodule.add_mem_sup haffk (Submodule.subset_span ⟨_, rfl⟩)
          · rw [add_zero]; exact Submodule.mem_sup_left haffk
        · apply sup_le le_sup_left
          rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
          rcases hdecomp ⟨k.val + 2, by have := k.isLt; omega⟩ with ⟨affk, haffk, heq⟩
          have h2le : 2 ≤ (⟨k.val + 2, by have := k.isLt; omega⟩ : Fin (n + n - 1)).val := by dsimp; omega
          simp only [h2le, ↓reduceDIte] at heq
          have hk_eq : (⟨k.val + 2 - 2, by have := k.isLt; omega⟩ : Fin ((n - 1) + (n - 1) - 1)) = k :=
            Fin.ext (by simp)
          rw [hk_eq] at heq
          have hrec : (fun x => polyMulZ2Asym (n - 1) (n - 1) x k) =
              affk + fun x => polyMulPullback (na := n) (nb := n) ι₂ t₂ x ⟨k.val + 2, by have := k.isLt; omega⟩ := by
            rw [heq]; funext x; simp only [Pi.add_apply]; rw [← add_assoc, z2_add_self, zero_add]
          dsimp only; rw [hrec]
          exact Submodule.add_mem_sup haffk (Submodule.subset_span ⟨_, rfl⟩)
      have hS0 : SlackClosed 1 (polyMulPullback (na := n - 1) (nb := n - 1) LinearMap.id 0) :=
        polyMulAsym_codim1_slackClosed1 (na := n - 1) (nb := n - 1) (c := 0)
          (by omega) (by omega) (by omega) (by omega) LinearMap.id 0 Function.injective_id (by omega)
      have hamb_eq' : ambientSubspace (polyMulPullback (na := n) (nb := n) ι₂ t₂) =
          ambientSubspace (polyMulPullback (na := n - 1) (nb := n - 1) LinearMap.id 0) := by
        rw [hamb_eq]; congr 1; funext x k; simp [polyMulPullback]
      exact fun {g} z hz hA hW => hS0 z hz (hamb_eq' ▸ hA) (hamb_eq' ▸ hW)

/-- Concrete Drop 2: for `w = aff + mulQuadMask n n (maskC0 n n + maskCInf n n)` (`69 ≤ n`),
setting `a_0 = wb 0 + 1, b_{n-1} = 0` turns `w` into a NON-CONSTANT affine function on `Mul_{n-1, n-1}`,
yielding a codim-1 hyperplane of `Mul_{n-1, n-1}` that kills `w` and is `SlackClosed 1`! -/
private theorem exists_drop_C0_add_CInf {n : ℕ} (hn : 69 ≤ n) {aff : Z2Fun (n + n)} (haff : aff ∈ affineSubspace (n + n)) :
    ∃ (d' : ℕ) (L : (Fin d' → ZMod 2) →ₗ[ZMod 2] (Fin (n + n) → ZMod 2)) (t : Fin (n + n) → ZMod 2),
      Function.Injective L ∧
      (∀ x, (aff + mulQuadMask n n (maskC0 n n + maskCInf n n)) (L x + t) = 0) ∧
      SlackClosed 1 (polyMulPullback (na := n) (nb := n) L t) := by
  rcases (mem_affineSubspace_iff aff).mp haff with ⟨c0, w0, haff_eq⟩
  let α : ZMod 2 := w0 (Fin.natAdd n ⟨0, by omega⟩) + 1
  -- Embedding `ι : Fin ((n - 1) + (n - 1)) →ₗ Fin (n + n)` keeping `a_1..a_{n-1}` and `b_0..b_{n-2}`,
  -- with `t₀` setting `a_0 = α, b_{n-1} = 0`!
  let ι : (Fin ((n - 1) + (n - 1)) → ZMod 2) →ₗ[ZMod 2] (Fin (n + n) → ZMod 2) :=
    { toFun := fun x idx =>
        if h0 : idx.val = 0 then 0
        else if hn1 : idx.val < n then x (Fin.castAdd (n - 1) ⟨idx.val - 1, by omega⟩)
        else if hlast : idx.val = n + n - 1 then 0
        else x (Fin.natAdd (n - 1) ⟨idx.val - n, by have := idx.isLt; omega⟩)
      map_add' := fun u v => by
        funext idx; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c u => by
        funext idx; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  have hι_inj : Function.Injective ι := by
    intro u v h; funext idx
    by_cases hlt : idx.val < n - 1
    · have h1 := congrFun h ⟨idx.val + 1, by omega⟩
      simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, show idx.val + 1 ≠ 0 by omega,
        show idx.val + 1 < n by omega, ↓reduceDIte] at h1
      have heq : Fin.castAdd (n - 1) (⟨idx.val + 1 - 1, by omega⟩ : Fin (n - 1)) = idx := Fin.ext (by simp)
      rwa [heq] at h1
    · have h1 := congrFun h ⟨n + (idx.val - (n - 1)), by have := idx.isLt; omega⟩
      simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, show n + (idx.val - (n - 1)) ≠ 0 by omega,
        show ¬ n + (idx.val - (n - 1)) < n by omega,
        show n + (idx.val - (n - 1)) ≠ n + n - 1 by have := idx.isLt; omega, ↓reduceDIte] at h1
      have heq : Fin.natAdd (n - 1) (⟨n + (idx.val - (n - 1)) - n, by have := idx.isLt; omega⟩ : Fin (n - 1)) = idx :=
        Fin.ext (by simp; omega)
      rwa [heq] at h1
  let t₀ : Fin (n + n) → ZMod 2 := α • Pi.single (Fin.castAdd n ⟨0, by omega⟩) 1
  let w_rest : Z2Fun ((n - 1) + (n - 1)) := fun y =>
    (aff + mulQuadMask n n (maskC0 n n + maskCInf n n)) (ι y + t₀)
  have hw_rest_eq : ∀ y, w_rest y = aff (ι y + t₀) + α * y (Fin.natAdd (n - 1) ⟨0, by omega⟩) := fun y => by
    change aff (ι y + t₀) + mulQuadMask n n (maskC0 n n + maskCInf n n) (ι y + t₀) = _
    congr 1
    change (mulQuadMaskLM n n (maskC0 n n + maskCInf n n)) (ι y + t₀) = _
    rw [map_add]
    have hC0 : mulQuadMask n n (maskC0 n n) (ι y + t₀) = α * y (Fin.natAdd (n - 1) ⟨0, by omega⟩) := by
      change mulQuadMask n n (maskE8 n n 0) (ι y + t₀) = _
      rw [mulQuadMask_maskE8_eq_Q16 (by omega) (by omega) 0]
      change (if h : 0 < n then (ι y + t₀) (Fin.castAdd n ⟨0, h⟩) else 0) *
        (if h : 0 < n then (ι y + t₀) (Fin.natAdd n ⟨0, h⟩) else 0) = _
      have ha0 : (ι y + t₀) (Fin.castAdd n ⟨0, by omega⟩) = α := by simp [ι, t₀]
      have hb0 : (ι y + t₀) (Fin.natAdd n ⟨0, by omega⟩) = y (Fin.natAdd (n - 1) ⟨0, by omega⟩) := by
        simp [ι, t₀, show n ≠ 0 by omega, show n ≠ n + n - 1 by omega]
      simp only [show 0 < n by omega, ↓reduceDIte, ha0, hb0]
    have hCInf : mulQuadMask n n (maskCInf n n) (ι y + t₀) = 0 := by
      change mulQuadMask n n (maskE8 n n 2) (ι y + t₀) = 0
      rw [mulQuadMask_maskE8_eq_Q16 (by omega) (by omega) 2]
      change (if h : 0 < n then (ι y + t₀) (Fin.castAdd n ⟨n - 1, by omega⟩) else 0) *
        (if h : 0 < n then (ι y + t₀) (Fin.natAdd n ⟨n - 1, by omega⟩) else 0) = 0
      have hbn : (ι y + t₀) (Fin.natAdd n ⟨n - 1, by omega⟩) = 0 := by
        have hne : Fin.natAdd n (⟨n - 1, by omega⟩ : Fin n) ≠ Fin.castAdd n ⟨0, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have hι0 : ι y (Fin.natAdd n ⟨n - 1, by omega⟩) = 0 := by
          dsimp only [ι, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs with h1 h2 h3
          · rfl
          · simp at h2
          · rfl
          · simp at h3; omega
        simp only [Pi.add_apply, hι0, zero_add, t₀, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_of_ne hne, mul_zero]
      simp only [show 0 < n by omega, ↓reduceDIte, hbn, mul_zero]
    change mulQuadMask n n (maskC0 n n) (ι y + t₀) + mulQuadMask n n (maskCInf n n) (ι y + t₀) = _
    rw [hC0, hCInf, add_zero]
  have hw_rest_aff : w_rest ∈ affineSubspace ((n - 1) + (n - 1)) := by
    have heq : w_rest = (fun y => aff (ι y + t₀)) + α • (fun y => y (Fin.natAdd (n - 1) ⟨0, by omega⟩)) := by
      funext y; exact hw_rest_eq y
    rw [heq]
    exact (affineSubspace _).add_mem (comp_affine_mem_polySubspace haff ι t₀)
      ((affineSubspace _).smul_mem α (coord_mem_affineSubspace _))
  -- `w_rest` has coefficient of `b_0` equal to `w0 (natAdd n 0) + α = 1 ≠ 0`, so `w_rest` has a zero!
  have hw_rest_zero : ∃ y₀, w_rest y₀ = 0 := by
    let e_b0 : Fin ((n - 1) + (n - 1)) → ZMod 2 := Pi.single (Fin.natAdd (n - 1) ⟨0, by omega⟩) 1
    have hdiff : w_rest e_b0 + w_rest 0 = 1 := by
      rw [hw_rest_eq, hw_rest_eq, haff_eq]
      have hι_eb0 : ι e_b0 = Pi.single (Fin.natAdd n ⟨0, by omega⟩) 1 := by
        funext j
        by_cases hj : j = Fin.natAdd n ⟨0, by omega⟩
        · subst hj
          simp [ι, e_b0, show n ≠ 0 by omega, show n ≠ n + n - 1 by omega]
        · rw [Pi.single_eq_of_ne hj]
          by_cases hj0 : j.val = 0
          · simp [ι, hj0]
          · by_cases hjn : j.val < n
            · simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, hj0, hjn, ↓reduceDIte, e_b0]
              have hne : Fin.castAdd (n - 1) (⟨j.val - 1, by omega⟩ : Fin (n - 1)) ≠
                  Fin.natAdd (n - 1) ⟨0, by omega⟩ := by
                intro h; have := congrArg Fin.val h; simp at this; omega
              exact Pi.single_eq_of_ne hne 1
            · by_cases hjlast : j.val = n + n - 1
              · dsimp only [ι, LinearMap.coe_mk, AddHom.coe_mk]
                split_ifs; rfl
              · simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, hj0, hjn, hjlast, ↓reduceDIte, e_b0]
                have hne : Fin.natAdd (n - 1) (⟨j.val - n, by have := j.isLt; omega⟩ : Fin (n - 1)) ≠
                    Fin.natAdd (n - 1) ⟨0, by omega⟩ := by
                  intro h; apply hj; apply Fin.ext; have := congrArg Fin.val h; simp at this ⊢; omega
                exact Pi.single_eq_of_ne hne 1
      rw [hι_eb0, map_zero, zero_add]
      have hsum_add : (∑ i : Fin (n + n), w0 i * ((Pi.single (Fin.natAdd n ⟨0, by omega⟩) (1 : ZMod 2) : Fin (n + n) → ZMod 2) + t₀) i) =
          w0 (Fin.natAdd n ⟨0, by omega⟩) + ∑ i : Fin (n + n), w0 i * t₀ i := by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        congr 1; simp [Pi.single_apply]
      dsimp only
      rw [hsum_add]
      have heb0_val : e_b0 (Fin.natAdd (n - 1) ⟨0, by omega⟩) = 1 := Pi.single_eq_same _ _
      simp only [heb0_val, mul_one, Pi.zero_apply, mul_zero, add_zero]
      have h2c := z2_add_self c0
      have h2t := z2_add_self (∑ i : Fin (n + n), w0 i * t₀ i)
      have h2w := z2_add_self (w0 (Fin.natAdd n ⟨0, by omega⟩))
      dsimp only [α]
      calc (c0 + (w0 (Fin.natAdd n ⟨0, by omega⟩) + ∑ i, w0 i * t₀ i) + (w0 (Fin.natAdd n ⟨0, by omega⟩) + 1)) +
            (c0 + ∑ i, w0 i * t₀ i)
          = (c0 + c0) + ((∑ i, w0 i * t₀ i) + ∑ i, w0 i * t₀ i) +
            (w0 (Fin.natAdd n ⟨0, by omega⟩) + w0 (Fin.natAdd n ⟨0, by omega⟩)) + 1 := by ring
        _ = 1 := by rw [h2c, h2t, h2w, zero_add, zero_add, zero_add]
    rcases z2_eq_zero_or_one (w_rest 0) with h0 | h1
    · exact ⟨0, h0⟩
    · refine ⟨e_b0, ?_⟩
      rw [h1] at hdiff
      rcases z2_eq_zero_or_one (w_rest e_b0) with he0 | he1
      · exact he0
      · rw [he1] at hdiff; exact absurd hdiff (by decide)
  obtain ⟨d'', c', L', t', hdim', hcod', hL'inj, hzero'⟩ :=
    exists_lagrangian_affine_zero (polySubspace_mono (by omega) hw_rest_aff) hw_rest_zero
  have hc'1 : c' ≤ 1 := by rw [polarRank_eq_zero_of_affine hw_rest_aff] at hcod'; omega
  refine ⟨d'', ι.comp L', ι t' + t₀, hι_inj.comp hL'inj, ?_, ?_⟩
  · intro x
    have hpt : (ι.comp L') x + (ι t' + t₀) = ι (L' x + t') + t₀ := by
      simp [map_add, add_assoc]
    rw [hpt]; exact hzero' x
  · -- Prove `ambientSubspace (polyMulPullback (ι.comp L') (ι t' + t₀)) = ambientSubspace (polyMulPullback L' t')`!
    have hamb_eq : ambientSubspace (polyMulPullback (na := n) (nb := n) (ι.comp L') (ι t' + t₀)) =
        ambientSubspace (polyMulPullback (na := n - 1) (nb := n - 1) L' t') := by
      -- For every `y`, `polyMulZ2Asym n n (ι y + t₀) k` = affine + (if `1 ≤ k ≤ 2n-3` then `polyMulZ2Asym (n-1) (n-1) y (k-1)` else `0`)!
      have hdecomp : ∀ (k : Fin (n + n - 1)),
          ∃ affk ∈ affineSubspace ((n - 1) + (n - 1)),
            (fun y => polyMulZ2Asym n n (ι y + t₀) k) =
              affk + if hk : 1 ≤ k.val ∧ k.val ≤ n + n - 3 then
                fun y => polyMulZ2Asym (n - 1) (n - 1) y ⟨k.val - 1, by omega⟩ else 0 := by
        intro k
        have hstep : ∀ y : Fin ((n - 1) + (n - 1)) → ZMod 2,
            polyMulZ2Asym n n (ι y + t₀) k =
              (∑ j : Fin n, if 0 + j.val = k.val then
                (ι y + t₀) (Fin.castAdd n ⟨0, by omega⟩) * (ι y + t₀) (Fin.natAdd n j) else 0) +
              (if hk : 1 ≤ k.val ∧ k.val ≤ n + n - 3 then
                polyMulZ2Asym (n - 1) (n - 1) y ⟨k.val - 1, by omega⟩ else 0) := by
          intro y
          unfold polyMulZ2Asym
          rw [fin_sum_split_zero (by omega)]
          congr 1
          have hlast0 : ∀ i : Fin (n - 1),
              (∑ j : Fin n, if (i.val + 1) + j.val = k.val then
                (ι y + t₀) (Fin.castAdd n ⟨i.val + 1, by have := i.isLt; omega⟩) * (ι y + t₀) (Fin.natAdd n j) else 0) =
              ∑ j : Fin (n - 1), if (i.val + 1) + j.val = k.val then
                y (Fin.castAdd (n - 1) i) * y (Fin.natAdd (n - 1) j) else 0 := fun i => by
            rw [fin_sum_split_last (by omega)]
            have hbn : (ι y + t₀) (Fin.natAdd n ⟨n - 1, by omega⟩) = 0 := by
              have hne : Fin.natAdd n (⟨n - 1, by omega⟩ : Fin n) ≠ Fin.castAdd n ⟨0, by omega⟩ := by
                intro h; have := congrArg Fin.val h; simp at this; omega
              have hι0 : ι y (Fin.natAdd n ⟨n - 1, by omega⟩) = 0 := by
                dsimp only [ι, LinearMap.coe_mk, AddHom.coe_mk]
                split_ifs with h1 h2 h3
                · rfl
                · simp at h2
                · rfl
                · simp at h3; omega
              simp only [Pi.add_apply, hι0, zero_add, t₀, Pi.smul_apply, smul_eq_mul,
                Pi.single_eq_of_ne hne, mul_zero]
            simp only [hbn, mul_zero, ite_self, add_zero]
            refine Finset.sum_congr rfl fun j _ => ?_
            have ha' : (ι y + t₀) (Fin.castAdd n ⟨i.val + 1, by have := i.isLt; omega⟩) = y (Fin.castAdd (n - 1) i) := by
              have hne : Fin.castAdd n (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin n) ≠ Fin.castAdd n ⟨0, by omega⟩ := by
                intro h; have := congrArg Fin.val h; simp at this
              simp only [Pi.add_apply, t₀, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne,
                mul_zero, add_zero, ι, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_castAdd,
                show i.val + 1 ≠ 0 by omega, show i.val + 1 < n by have := i.isLt; omega, ↓reduceDIte]
              exact congrArg y (Fin.ext (by simp))
            have hb' : (ι y + t₀) (Fin.natAdd n ⟨j.val, by have := j.isLt; omega⟩) = y (Fin.natAdd (n - 1) j) := by
              have hne : Fin.natAdd n (⟨j.val, by have := j.isLt; omega⟩ : Fin n) ≠ Fin.castAdd n ⟨0, by omega⟩ := by
                intro h; have := congrArg Fin.val h; simp at this; omega
              simp only [Pi.add_apply, t₀, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne,
                mul_zero, add_zero, ι, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_natAdd,
                show n + j.val ≠ 0 by omega, show ¬ n + j.val < n by omega,
                show n + j.val ≠ n + n - 1 by have := j.isLt; omega, ↓reduceDIte]
              exact congrArg y (Fin.ext (by simp))
            rw [ha', hb']
          simp_rw [hlast0]
          by_cases hk : 1 ≤ k.val ∧ k.val ≤ n + n - 3
          · simp only [hk.1, hk.2, and_self, ↓reduceDIte]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have hcond : ((i.val + 1) + j.val = k.val) ↔ (i.val + j.val = k.val - 1) := by omega
            by_cases h : i.val + j.val = k.val - 1
            · simp [h, hcond.mpr h]
            · have h' : ¬ (i.val + 1) + j.val = k.val := fun hh => h (hcond.mp hh)
              simp [h, h']
          · simp only [hk, ↓reduceDIte]
            refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
            have hne : (i.val + 1) + j.val ≠ k.val := by have := i.isLt; have := j.isLt; omega
            simp only [hne, ↓reduceIte]
        have hlin : (fun y : Fin ((n - 1) + (n - 1)) → ZMod 2 =>
            ∑ j : Fin n, if 0 + j.val = k.val then
              (ι y + t₀) (Fin.castAdd n ⟨0, by omega⟩) * (ι y + t₀) (Fin.natAdd n j) else 0) ∈ affineSubspace _ := by
          have hconst : ∀ y, (ι y + t₀) (Fin.castAdd n ⟨0, by omega⟩) = α := fun y => by
            simp [ι, t₀]
          simp_rw [hconst]
          rw [show (fun y => ∑ j : Fin n, if 0 + j.val = k.val then α * (ι y + t₀) (Fin.natAdd n j) else 0) =
              ∑ j : Fin n, (fun y => if 0 + j.val = k.val then α * (ι y + t₀) (Fin.natAdd n j) else 0) by
            funext y; simp [Finset.sum_apply]]
          refine Submodule.sum_mem _ fun j _ => ?_
          by_cases h : 0 + j.val = k.val
          · simp only [h, ↓reduceIte]
            exact Submodule.smul_mem _ α (comp_affine_mem_polySubspace (coord_mem_affineSubspace (Fin.natAdd n j)) ι t₀)
          · simp only [h, ↓reduceIte]; exact Submodule.zero_mem _
        refine ⟨_, hlin, funext fun y => by simp only [Pi.add_apply]; rw [hstep y]; split_ifs <;> rfl⟩
      apply le_antisymm
      · apply sup_le le_sup_left
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
        rcases hdecomp k with ⟨affk, haffk, heq⟩
        have hfun : (fun x => polyMulPullback (na := n) (nb := n) (ι.comp L') (ι t' + t₀) x k) =
            (fun x => affk (L' x + t')) +
            if hk : 1 ≤ k.val ∧ k.val ≤ n + n - 3 then
              fun x => polyMulPullback (na := n - 1) (nb := n - 1) L' t' x ⟨k.val - 1, by omega⟩ else 0 := by
          funext x
          have hpt : (ι.comp L') x + (ι t' + t₀) = ι (L' x + t') + t₀ := by simp [map_add, add_assoc]
          have h := congrFun heq (L' x + t')
          simp only [polyMulPullback, hpt]
          rw [h]; simp only [Pi.add_apply]; split_ifs <;> rfl
        dsimp only; rw [hfun]
        have haff' := comp_affine_mem_polySubspace haffk L' t'
        split_ifs
        · exact Submodule.add_mem_sup haff' (Submodule.subset_span ⟨_, rfl⟩)
        · rw [add_zero]; exact Submodule.mem_sup_left haff'
      · apply sup_le le_sup_left
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
        rcases hdecomp ⟨k.val + 1, by have := k.isLt; omega⟩ with ⟨affk, haffk, heq⟩
        have hk_in : 1 ≤ (⟨k.val + 1, by have := k.isLt; omega⟩ : Fin (n + n - 1)).val ∧
            (⟨k.val + 1, by have := k.isLt; omega⟩ : Fin (n + n - 1)).val ≤ n + n - 3 := by
          have := k.isLt; dsimp; omega
        simp only [hk_in.1, hk_in.2, and_self, ↓reduceDIte] at heq
        have hk_eq : (⟨k.val + 1 - 1, by omega⟩ : Fin ((n - 1) + (n - 1) - 1)) = k := Fin.ext (by simp)
        rw [hk_eq] at heq
        have hfun : (fun x => polyMulPullback (na := n - 1) (nb := n - 1) L' t' x k) =
            (fun x => affk (L' x + t')) +
            fun x => polyMulPullback (na := n) (nb := n) (ι.comp L') (ι t' + t₀) x ⟨k.val + 1, by have := k.isLt; omega⟩ := by
          funext x
          have hpt : (ι.comp L') x + (ι t' + t₀) = ι (L' x + t') + t₀ := by simp [map_add, add_assoc]
          have h := congrFun heq (L' x + t')
          simp only [polyMulPullback, hpt, Pi.add_apply]
          rw [h]; simp only [Pi.add_apply]; rw [← add_assoc, z2_add_self, zero_add]
        dsimp only; rw [hfun]
        exact Submodule.add_mem_sup (comp_affine_mem_polySubspace haffk L' t') (Submodule.subset_span ⟨_, rfl⟩)
    have hS1 : SlackClosed 1 (polyMulPullback (na := n - 1) (nb := n - 1) L' t') :=
      polyMulAsym_codim1_slackClosed1 (na := n - 1) (nb := n - 1)
        (by omega) (by omega) (by omega) hc'1 L' t' hL'inj (by omega)
    exact fun {g} z hz hA hW => hS1 z hz (hamb_eq ▸ hA) (hamb_eq ▸ hW)

/-- **Theorem 55.3C (`polyMulZ2Asym_slackClosed2` & `polyMulF2_mc_ge_two_n_plus_two`):**
Orbit-free universal 2-slack bound: for EVERY `n ≥ 69` and EVERY unrestricted Boolean `MCCircuit`
computing `polyMulF2 n`, **`2 * n + 2 ≤ C.mcSize`** (and `2 * n + 2 ≤ C.nonlinearGateCount` for `B2Circuit`)! -/
theorem polyMulZ2Asym_slackClosed2 {n : ℕ} (hn : 69 ≤ n) :
    SlackClosed 2 (polyMulZ2Asym n n) := by
  have hproper : ¬ ambientSubspace (polyMulZ2Asym n n) ≤ Vstar (ambientSubspace (polyMulZ2Asym n n)) := by
    intro hle
    have hmono := Submodule.finrank_mono hle
    have hbounds := polyMulPullback_bounds (na := n) (nb := n) (c := 0) LinearMap.id 0 Function.injective_id (by omega)
    have hpb : polyMulPullback (na := n) (nb := n) LinearMap.id 0 = polyMulZ2Asym n n := by
      funext x k; simp [polyMulPullback]
    rw [hpb] at hbounds
    have hA := finrank_ambientSubspace_polyMulZ2Asym (by omega : 1 ≤ n) (by omega : 1 ≤ n)
    have hV := hbounds.2.1 2
    rw [show (2 : ℕ) / 2 + 0 = 1 by decide] at hV
    have hD1 : Module.finrank (ZMod 2) (hankelLowRankSpan n n 1) ≤ 3 :=
      (hankel_span_dim_le_D (by omega) (by omega)).trans (by rw [D_hankel_one])
    change Module.finrank (ZMod 2) (Vstar (ambientSubspace (polyMulZ2Asym n n))) ≤ _ at hV
    omega
  apply slackClosed_succ_of_homomorphism_drop (polyMulZ2Asym n n)
    (ambientSubspace_polyMulZ2Asym_le_poly2 n n) hproper
  intro u₁ hu₁ v₁ hv₁ huv_notA
  obtain ⟨w, hw_mem, hw_rk⟩ := polyMulZ2Asym_Vstar_Rmin_le_four (by omega) (by omega) u₁ hu₁ v₁ hv₁
  -- `w` lies in `Vstar`, is NOT identically `1`, and killing `w` kills `u₁ * v₁`!
  have hw_Vstar : w ∈ Vstar (ambientSubspace (polyMulZ2Asym n n)) := by
    rcases hw_mem with rfl | rfl | rfl
    · exact hu₁
    · exact hv₁
    · exact Submodule.add_mem _ (Submodule.add_mem _ hu₁ hv₁)
        (affineSubspace_le_Vtrap le_sup_left 2 (const_mem_affineSubspace 1))
  have hw_not1 : ∃ x₀, w x₀ = 0 := by
    by_contra hall; push Not at hall
    have hw1 : w = fun _ => 1 := by
      funext pt; rcases z2_eq_zero_or_one (w pt) with h0 | h1
      · exact absurd h0 (hall pt)
      · exact h1
    apply huv_notA
    rcases hw_mem with rfl | rfl | rfl
    · have : w * v₁ = v₁ := by funext pt; simp [hw1]
      rw [this]; exact Vtrap_le _ 2 hv₁
    · have : u₁ * w = u₁ := by funext pt; simp [hw1]
      rw [this]; exact Vtrap_le _ 2 hu₁
    · have huv : u₁ = v₁ := by
        funext pt; have h := congrFun hw1 pt; simp only [Pi.add_apply] at h
        have : u₁ pt + v₁ pt = 0 := by
          calc u₁ pt + v₁ pt = (u₁ pt + v₁ pt + 1) + 1 := by rw [add_assoc, z2_add_self, add_zero]
            _ = 1 + 1 := by rw [h]
            _ = 0 := by decide
        exact z2_eq_of_add_eq_zero this
      have : u₁ * v₁ = u₁ := by rw [← huv, z2fun_mul_self]
      rw [this]; exact Vtrap_le _ 2 hu₁
  have hkill_prod : ∀ {d' : ℕ} (L : (Fin d' → ZMod 2) →ₗ[ZMod 2] (Fin (n + n) → ZMod 2))
      (t : Fin (n + n) → ZMod 2), (∀ x, w (L x + t) = 0) →
      (fun x => (u₁ * v₁) (L x + t)) ∈ ambientSubspace (fun x j => polyMulZ2Asym n n (L x + t) j) := by
    intro d' L t hzero
    have h0 : (fun x => (u₁ * v₁) (L x + t)) = 0 := by
      funext x
      have hzx := hzero x
      rcases hw_mem with rfl | rfl | rfl
      · simp [hzx]
      · simp [hzx]
      · simp only [Pi.add_apply] at hzx
        have hvu : v₁ (L x + t) = u₁ (L x + t) + 1 := by
          have : u₁ (L x + t) + 1 + v₁ (L x + t) = 0 := by
            calc u₁ (L x + t) + 1 + v₁ (L x + t) = u₁ (L x + t) + v₁ (L x + t) + 1 := by ring
              _ = 0 := hzx
          exact (z2_eq_of_add_eq_zero this).symm
        change u₁ (L x + t) * v₁ (L x + t) = 0
        rw [hvu, mul_add, mul_one, z2_mul_self, z2_add_self]
    rw [h0]; exact Submodule.zero_mem _
  -- Helper: pull a drop back through any automorphism `E` preserving `ambientSubspace (polyMulZ2Asym n n)`!
  have hlift_auto : ∀ (E : (Fin (n + n) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + n) → ZMod 2)),
      (∀ k, (fun x => polyMulZ2Asym n n (E x) k) ∈ ambientSubspace (polyMulZ2Asym n n)) →
      (∀ k, (fun x => polyMulZ2Asym n n (E.symm x) k) ∈ ambientSubspace (polyMulZ2Asym n n)) →
      ∀ (d' : ℕ) (L : (Fin d' → ZMod 2) →ₗ[ZMod 2] (Fin (n + n) → ZMod 2)) (t : Fin (n + n) → ZMod 2),
        Function.Injective L →
        (∀ x, w (E (L x + t)) = 0) →
        SlackClosed 1 (polyMulPullback (na := n) (nb := n) L t) →
        ∃ (d'' : ℕ) (L' : (Fin d'' → ZMod 2) →ₗ[ZMod 2] (Fin (n + n) → ZMod 2)) (t' : Fin (n + n) → ZMod 2),
          Function.Injective L' ∧
          (fun x => (u₁ * v₁) (L' x + t')) ∈ ambientSubspace (fun x j => polyMulZ2Asym n n (L' x + t') j) ∧
          SlackClosed 1 (fun x j => polyMulZ2Asym n n (L' x + t') j) := by
    intro E hE hEinv d' L t hLinj hzero hS
    refine ⟨d', E.toLinearMap.comp L, E t, E.injective.comp hLinj,
      hkill_prod _ _ (fun x => by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← map_add]; exact hzero x), ?_⟩
    -- Prove `ambientSubspace (polyMulPullback (E ∘ L) (E t)) = ambientSubspace (polyMulPullback L t)`!
    have hamb_eq : ambientSubspace (fun x j => polyMulZ2Asym n n ((E.toLinearMap.comp L) x + E t) j) =
        ambientSubspace (polyMulPullback (na := n) (nb := n) L t) := by
      let ρ : Z2Fun (n + n) →ₗ[ZMod 2] Z2Fun d' :=
        { toFun := fun f x => f (L x + t), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hρ_le : ∀ {F₁ : (Fin (n + n) → ZMod 2) → Fin (n + n - 1) → ZMod 2},
          (∀ k, (fun y => F₁ y k) ∈ ambientSubspace (polyMulZ2Asym n n)) →
          ambientSubspace (fun x k => F₁ (L x + t) k) ≤ ambientSubspace (polyMulPullback (na := n) (nb := n) L t) := by
        intro F₁ hF₁
        apply sup_le le_sup_left
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
        have hk := hF₁ k
        rw [ambientSubspace_polyMulZ2Asym_eq] at hk
        rcases Submodule.mem_sup.mp hk with ⟨a, ha, _, ⟨m, rfl⟩, heq⟩
        have hfun : (fun x => F₁ (L x + t) k) = (fun x => a (L x + t)) + fun x => mulQuadMask n n m (L x + t) := by
          funext x; exact congrFun heq.symm (L x + t)
        dsimp only; rw [hfun]
        change _ ∈ ambientSubspace (polyMulPullback (na := n) (nb := n) L t)
        rw [ambientSubspace_polyMulPullback_eq]
        exact Submodule.add_mem_sup (comp_affine_mem_polySubspace ha L t) ⟨m, rfl⟩
      apply le_antisymm
      · have h1 := hρ_le hE
        have heq1 : (fun x j => polyMulZ2Asym n n ((E.toLinearMap.comp L) x + E t) j) =
            fun x j => polyMulZ2Asym n n (E (L x + t)) j := by funext x j; simp [map_add]
        rw [heq1]; exact h1
      · apply sup_le le_sup_left
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
        have hk := hEinv k
        rw [ambientSubspace_polyMulZ2Asym_eq] at hk
        rcases Submodule.mem_sup.mp hk with ⟨a, ha, _, ⟨m, rfl⟩, heq⟩
        have hfun : (fun x => polyMulPullback (na := n) (nb := n) L t x k) =
            (fun x => a (E (L x + t))) + ∑ r : Fin (n + n - 1), m r • fun x => polyMulZ2Asym n n ((E.toLinearMap.comp L) x + E t) r := by
          funext x
          have h := congrFun heq.symm (E (L x + t))
          simp only [E.symm_apply_apply, Pi.add_apply, mulQuadMaskLM, LinearMap.coe_mk, AddHom.coe_mk,
            mulQuadMask] at h
          simpa [polyMulPullback, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_add] using h
        dsimp only; rw [hfun]
        exact Submodule.add_mem_sup (by
          have ha' := comp_affine_mem_polySubspace ha (E.toLinearMap.comp L) (E t)
          simpa [map_add] using ha')
          (Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩))
    exact fun {g} z hz hA hW => hS z hz (hamb_eq ▸ hA) (hamb_eq ▸ hW)
  have hrev_mem : ∀ k, (fun x => polyMulZ2Asym n n (revEquiv n x) k) ∈ ambientSubspace (polyMulZ2Asym n n) := fun k => by
    have heq : (fun x => polyMulZ2Asym n n (revEquiv n x) k) =
        fun x => polyMulZ2Asym n n x ⟨n + n - 2 - k.val, by have := k.isLt; omega⟩ :=
      funext fun x => polyMulZ2Asym_revEquiv x k
    rw [heq]; exact Submodule.mem_sup_right (Submodule.subset_span ⟨_, rfl⟩)
  have hsh_mem : ∀ k, (fun x => polyMulZ2Asym n n (shiftEquiv n x) k) ∈ ambientSubspace (polyMulZ2Asym n n) :=
    polyMulZ2Asym_shiftEquiv_mem_ambient (by omega)
  -- Classify `w = aff + c0 C0 + cInf CInf + c1 C1` (`polarRank w ≤ 4` rules out `(1, 1, 1)`!)!
  rcases (mem_Vstar_polyMulZ2Asym_iff (by omega) (by omega) w).mp hw_Vstar with ⟨aff, c0, cInf, c1, haff, hw_eq⟩
  have hnot111 : ¬ (c0 = 1 ∧ cInf = 1 ∧ c1 = 1) := by
    rintro ⟨rfl, rfl, rfl⟩
    have hrk6 : polarRank w = 6 := by
      rw [hw_eq, add_comm aff, polarRank_add_affine _ haff]
      let c8 : Fin 8 → ZMod 2 := ![1, 0, 1, 0, 1, 0, 0, 0]
      have hmeq : (1 : ZMod 2) • maskC0 n n + (1 : ZMod 2) • maskCInf n n + (1 : ZMod 2) • maskC1 n n =
          ∑ p : Fin 8, c8 p • maskE8 n n p := by
        funext k; rw [Fin.sum_univ_eight]; simp [c8, maskC0, maskCInf, maskC1, maskE8]
      rw [hmeq]
      have hqeq : mulQuadMask n n (∑ p : Fin 8, c8 p • maskE8 n n p) =
          fun y => Q16Mask c8 (π16 n n y + 0) := by
        funext y; rw [add_zero]
        change (mulQuadMaskLM n n (∑ p : Fin 8, c8 p • maskE8 n n p)) y = _
        rw [map_sum]; simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Q16Mask]
        refine Finset.sum_congr rfl fun p _ => ?_
        change c8 p * mulQuadMask n n (maskE8 n n p) y = c8 p * Q16Basis p (π16 n n y)
        rw [mulQuadMask_maskE8_eq_Q16 (by omega) (by omega)]
      rw [hqeq, polarRank_comp_surjective (Q16Mask_mem_polySubspace c8) (π16 n n) 0
        (π16_surjective (by omega) (by omega)), polarRank_Q16Mask]
      decide
    omega
  rcases z2_eq_zero_or_one c0 with rfl | rfl <;>
  rcases z2_eq_zero_or_one cInf with rfl | rfl <;>
  rcases z2_eq_zero_or_one c1 with rfl | rfl
  · -- `(0, 0, 0)`: `w = aff` is affine!
    have hw_aff : w ∈ affineSubspace (n + n) := by
      have : w = aff := by rw [hw_eq]; funext x; simp [mulQuadMask]
      rwa [this]
    obtain ⟨d', c', L, t, hdim', hcod', hLinj, hzero⟩ :=
      exists_lagrangian_affine_zero (polySubspace_mono (by omega) hw_aff) hw_not1
    have hc'1 : c' ≤ 1 := by rw [polarRank_eq_zero_of_affine hw_aff] at hcod'; omega
    exact ⟨d', L, t, hLinj, hkill_prod L t hzero,
      polyMulAsym_codim1_slackClosed1 (na := n) (nb := n) (by omega) (by omega) (by omega) hc'1 L t hLinj (by omega)⟩
  · -- `(0, 0, 1)`: pull back by `shiftEquiv n` → `(1, 0, 0)`!
    let aff' : Z2Fun (n + n) := fun x => aff (shiftEquiv n x)
    have haff' : aff' ∈ affineSubspace (n + n) := by
      simpa [aff'] using comp_affine_mem_polySubspace haff (shiftEquiv n).toLinearMap 0
    obtain ⟨d', L, t, hLinj, hzero, hS⟩ := exists_drop_C0 hn haff'
    exact hlift_auto (shiftEquiv n) hsh_mem hsh_mem d' L t hLinj (fun x => by
      have h := hzero x
      rw [hw_eq]; simp only [Pi.add_apply, aff', zero_smul, one_smul, zero_add] at h ⊢
      rw [mulQuadMask_shiftEquiv_C1 (by omega)]; exact h) hS
  · -- `(0, 1, 0)`: pull back by `revEquiv n` → `(1, 0, 0)`!
    let aff' : Z2Fun (n + n) := fun x => aff (revEquiv n x)
    have haff' : aff' ∈ affineSubspace (n + n) := by
      simpa [aff'] using comp_affine_mem_polySubspace haff (revEquiv n).toLinearMap 0
    obtain ⟨d', L, t, hLinj, hzero, hS⟩ := exists_drop_C0 hn haff'
    exact hlift_auto (revEquiv n) hrev_mem hrev_mem d' L t hLinj (fun x => by
      have h := hzero x
      rw [hw_eq]; simp only [Pi.add_apply, aff', zero_smul, one_smul, zero_add, add_zero] at h ⊢
      rw [mulQuadMask_revEquiv_CInf (by omega)]; exact h) hS
  · -- `(0, 1, 1)`: pull back by `shiftEquiv n` → `(1, 1, 0)`!
    let aff' : Z2Fun (n + n) := fun x => aff (shiftEquiv n x)
    have haff' : aff' ∈ affineSubspace (n + n) := by
      simpa [aff'] using comp_affine_mem_polySubspace haff (shiftEquiv n).toLinearMap 0
    obtain ⟨d', L, t, hLinj, hzero, hS⟩ := exists_drop_C0_add_CInf hn haff'
    exact hlift_auto (shiftEquiv n) hsh_mem hsh_mem d' L t hLinj (fun x => by
      have h := hzero x
      rw [hw_eq]; simp only [Pi.add_apply, aff', zero_smul, one_smul, zero_add] at h ⊢
      have hq : mulQuadMask n n (maskCInf n n + maskC1 n n) (shiftEquiv n (L x + t)) =
          mulQuadMask n n (maskC0 n n + maskCInf n n) (L x + t) := by
        change (mulQuadMaskLM n n (maskCInf n n + maskC1 n n)) (shiftEquiv n (L x + t)) =
          (mulQuadMaskLM n n (maskC0 n n + maskCInf n n)) (L x + t)
        rw [map_add (mulQuadMaskLM n n), map_add (mulQuadMaskLM n n)]; simp only [Pi.add_apply]
        change mulQuadMask n n (maskCInf n n) (shiftEquiv n (L x + t)) +
            mulQuadMask n n (maskC1 n n) (shiftEquiv n (L x + t)) =
            mulQuadMask n n (maskC0 n n) (L x + t) + mulQuadMask n n (maskCInf n n) (L x + t)
        rw [mulQuadMask_shiftEquiv_CInf (by omega), mulQuadMask_shiftEquiv_C1 (by omega), add_comm]
      rw [hq]; exact h) hS
  · -- `(1, 0, 0)`: direct Drop 1!
    obtain ⟨d', L, t, hLinj, hzero, hS⟩ := exists_drop_C0 hn haff
    exact ⟨d', L, t, hLinj, hkill_prod L t (fun x => by
      have h := hzero x; rw [hw_eq]; simpa using h), hS⟩
  · -- `(1, 0, 1)`: pull back by `E := (shiftEquiv n).trans (revEquiv n)`!
    let E := (shiftEquiv n).trans (revEquiv n)
    let aff' : Z2Fun (n + n) := fun x => aff (E x)
    have haff' : aff' ∈ affineSubspace (n + n) := by
      simpa [aff'] using comp_affine_mem_polySubspace haff E.toLinearMap 0
    obtain ⟨d', L, t, hLinj, hzero, hS⟩ := exists_drop_C0_add_CInf hn haff'
    have hE_mem : ∀ k, (fun x => polyMulZ2Asym n n (E x) k) ∈ ambientSubspace (polyMulZ2Asym n n) := fun k => by
      have heq : (fun x => polyMulZ2Asym n n (E x) k) =
          fun x => polyMulZ2Asym n n (shiftEquiv n x) ⟨n + n - 2 - k.val, by have := k.isLt; omega⟩ :=
        funext fun x => polyMulZ2Asym_revEquiv (shiftEquiv n x) k
      rw [heq]; exact hsh_mem _
    have hEinv_mem : ∀ k, (fun x => polyMulZ2Asym n n (E.symm x) k) ∈ ambientSubspace (polyMulZ2Asym n n) := fun k => by
      have hk := hsh_mem k
      rw [ambientSubspace_polyMulZ2Asym_eq] at hk
      rcases Submodule.mem_sup.mp hk with ⟨a, ha, _, ⟨m, rfl⟩, heq⟩
      have hfun : (fun x => polyMulZ2Asym n n (E.symm x) k) =
          (fun x => a (revEquiv n x)) + ∑ r : Fin (n + n - 1), m r • fun x => polyMulZ2Asym n n (revEquiv n x) r := by
        funext x
        change polyMulZ2Asym n n (shiftEquiv n (revEquiv n x)) k = _
        have h := congrFun heq.symm (revEquiv n x)
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulQuadMaskLM, mulQuadMask] using h
      rw [hfun]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (by simpa using comp_affine_mem_polySubspace ha (revEquiv n).toLinearMap 0))
        (Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hrev_mem r))
    exact hlift_auto E hE_mem hEinv_mem d' L t hLinj (fun x => by
      have h := hzero x
      rw [hw_eq]; simp only [Pi.add_apply, aff', zero_smul, one_smul, add_zero] at h ⊢
      have hq : mulQuadMask n n (maskC0 n n + maskC1 n n) (E (L x + t)) =
          mulQuadMask n n (maskC0 n n + maskCInf n n) (L x + t) := by
        change (mulQuadMaskLM n n (maskC0 n n + maskC1 n n)) (revEquiv n (shiftEquiv n (L x + t))) =
          (mulQuadMaskLM n n (maskC0 n n + maskCInf n n)) (L x + t)
        rw [map_add (mulQuadMaskLM n n), map_add (mulQuadMaskLM n n)]; simp only [Pi.add_apply]
        change mulQuadMask n n (maskC0 n n) (revEquiv n (shiftEquiv n (L x + t))) +
            mulQuadMask n n (maskC1 n n) (revEquiv n (shiftEquiv n (L x + t))) =
            mulQuadMask n n (maskC0 n n) (L x + t) + mulQuadMask n n (maskCInf n n) (L x + t)
        rw [mulQuadMask_revEquiv_C0 (by omega), mulQuadMask_revEquiv_C1,
          mulQuadMask_shiftEquiv_CInf (by omega), mulQuadMask_shiftEquiv_C1 (by omega), add_comm]
      rw [hq]; exact h) hS
  · -- `(1, 1, 0)`: direct Drop 2!
    obtain ⟨d', L, t, hLinj, hzero, hS⟩ := exists_drop_C0_add_CInf hn haff
    exact ⟨d', L, t, hLinj, hkill_prod L t (fun x => by
      have h := hzero x; rw [hw_eq]; simpa using h), hS⟩
  · exact absurd ⟨rfl, rfl, rfl⟩ hnot111

/-- **Theorem 55.3C (`polyMulF2_mc_ge_two_n_plus_two`):**
Orbit-free universal 2-slack bound: for EVERY `n ≥ 69` and EVERY unrestricted Boolean `MCCircuit`
computing `polyMulF2 n`, **`2 * n + 2 ≤ C.mcSize`**! -/
theorem polyMulF2_mc_ge_two_n_plus_two {n : ℕ} (hn : 69 ≤ n)
    (C : MCCircuit (n + n) (2 * n - 1)) (hC : C.computes (polyMulF2 n)) :
    2 * n + 2 ≤ C.mcSize := by
  have hslack_asym : SlackClosed 2 (polyMulZ2Asym n n) := polyMulZ2Asym_slackClosed2 hn
  have hslack : SlackClosed 2 (fun x j => boolToZ2 (polyMulF2 n (vecZ2ToBool x) j)) := by
    intro g z hz hA_le hW_rk
    have h1 : (fun x j => boolToZ2 (polyMulF2 n (vecZ2ToBool x) j)) = polyMulZ2 n := by
      funext x j; exact (polyMulZ2_eq_boolToZ2 n x j).symm
    rw [h1, ambientSubspace_polyMulZ2_eq] at hA_le hW_rk
    exact hslack_asym z hz hA_le hW_rk
  have hIndep : Module.finrank (ZMod 2)
      (ambientSubspace (fun x j => boolToZ2 (polyMulF2 n (vecZ2ToBool x) j))) =
      (n + n) + 1 + (2 * n - 1) := by
    have h1 : (fun x j => boolToZ2 (polyMulF2 n (vecZ2ToBool x) j)) = polyMulZ2 n := by
      funext x j; exact (polyMulZ2_eq_boolToZ2 n x j).symm
    rw [h1]; exact finrank_ambientSubspace_polyMulZ2 (by omega)
  have hmc := mc_ge_of_slackClosed (polyMulF2 n) hslack hIndep C hC
  omega

/-- Full-`B₂` transfer of Theorem 55.3C (`∀ n ≥ 69, MC_{B₂}(Mul_n) ≥ 2n + 2`). -/
theorem polyMulF2_b2Circuit_ge_two_n_plus_two {n : ℕ} (hn : 69 ≤ n)
    (C : B2Circuit (n + n) (2 * n - 1)) (hC : C.computes (polyMulF2 n)) :
    2 * n + 2 ≤ C.nonlinearGateCount := by
  let M := b2Circuit_to_mcCircuit C
  have hM : M.computes (polyMulF2 n) := fun x => (b2Circuit_to_mcCircuit_eval C x).trans (hC x)
  have h := polyMulF2_mc_ge_two_n_plus_two hn M hM
  rwa [b2Circuit_to_mcCircuit_mcSize] at h

/-- Bitmask helper: bit `k` of a `Nat` mask as `Bool`. -/
def natMaskBit (mask k : ℕ) : Bool :=
  (mask / (2 ^ k)) % 2 == 1

/-! ### 6.6 Zero-Gap Universal 1-Slack (`∀ n ≥ 4, MC(Mul_n) ≥ 2n + 1`) -/

/-! #### Automorphism Actions on `C'(0), C'(∞), C'(1)` & `Vtrap` Invariance -/

theorem mulQuadMask_revEquiv_C0' {n : ℕ} (hn : 2 ≤ n) (x : Fin (n + n) → ZMod 2) :
    mulQuadMask n n (maskE8 n n 1) (revEquiv n x) = mulQuadMask n n (maskE8 n n 3) x := by
  unfold mulQuadMask
  simp_rw [polyMulZ2Asym_revEquiv]
  have hL : (∑ k : Fin (n + n - 1), maskE8 n n 1 k *
      polyMulZ2Asym n n x ⟨n + n - 2 - k.val, by have := k.isLt; omega⟩) =
      polyMulZ2Asym n n x ⟨n + n - 3, by omega⟩ := by
    have ht : ∀ k : Fin (n + n - 1), maskE8 n n 1 k *
        polyMulZ2Asym n n x ⟨n + n - 2 - k.val, by have := k.isLt; omega⟩ =
        if k = ⟨1, by omega⟩ then polyMulZ2Asym n n x ⟨n + n - 3, by omega⟩ else 0 := fun k => by
      by_cases hk : k = ⟨1, by omega⟩
      · subst hk
        have hm1 : maskE8 n n 1 ⟨1, by omega⟩ = 1 := by simp [maskE8]
        rw [hm1, one_mul]; simp only [↓reduceIte]
        congr 1
      · have hne : k.val ≠ 1 := fun h => hk (Fin.ext h)
        simp [maskE8, hk, hne]
    simp_rw [ht]; simp
  have hR : (∑ k : Fin (n + n - 1), maskE8 n n 3 k * polyMulZ2Asym n n x k) =
      polyMulZ2Asym n n x ⟨n + n - 3, by omega⟩ := by
    have ht : ∀ k : Fin (n + n - 1), maskE8 n n 3 k * polyMulZ2Asym n n x k =
        if k = ⟨n + n - 3, by omega⟩ then polyMulZ2Asym n n x ⟨n + n - 3, by omega⟩ else 0 := fun k => by
      by_cases hk : k = ⟨n + n - 3, by omega⟩
      · subst hk; simp [maskE8]
      · have hne : k.val ≠ n + n - 3 := fun h => hk (Fin.ext h)
        simp [maskE8, hk, hne]
    simp_rw [ht]; simp
  rw [hL, hR]

theorem mulQuadMask_revEquiv_CInf' {n : ℕ} (hn : 2 ≤ n) (x : Fin (n + n) → ZMod 2) :
    mulQuadMask n n (maskE8 n n 3) (revEquiv n x) = mulQuadMask n n (maskE8 n n 1) x := by
  have h := mulQuadMask_revEquiv_C0' hn (revEquiv n x)
  have hinv : revEquiv n (revEquiv n x) = x := (revEquiv n).left_inv x
  rw [hinv] at h; exact h.symm

private theorem natCast_zmod2_eq_ite (m : ℕ) :
    (m : ZMod 2) = if m % 2 = 1 then 1 else 0 := by
  induction m with
  | zero => decide
  | succ k ih =>
      push_cast; rw [ih]
      by_cases h : k % 2 = 1
      · have h2 : (k + 1) % 2 ≠ 1 := by omega
        simp [h, h2, z2_add_self]
      · have h2 : (k + 1) % 2 = 1 := by omega
        simp [h, h2]

theorem mulQuadMask_shiftEquiv_C0' {n : ℕ} (hn : 2 ≤ n) (x : Fin (n + n) → ZMod 2) :
    mulQuadMask n n (maskE8 n n 1) (shiftEquiv n x) = mulQuadMask n n (maskE8 n n 5) x := by
  have h1 : mulQuadMask n n (maskE8 n n 1) (shiftEquiv n x) =
      polyMulZ2Asym n n (shiftEquiv n x) ⟨1, by omega⟩ := by
    unfold mulQuadMask
    have ht : ∀ k : Fin (n + n - 1), maskE8 n n 1 k * polyMulZ2Asym n n (shiftEquiv n x) k =
        if k = ⟨1, by omega⟩ then polyMulZ2Asym n n (shiftEquiv n x) ⟨1, by omega⟩ else 0 := fun k => by
      by_cases hk : k = ⟨1, by omega⟩
      · subst hk; simp [maskE8]
      · have hne : k.val ≠ 1 := fun h => hk (Fin.ext h)
        simp [maskE8, hk, hne]
    simp_rw [ht]; simp
  rw [h1, polyMulZ2Asym_eq_polyMul_coeff, vecToPoly_shiftEquiv_left, vecToPoly_shiftEquiv_right,
    ← Polynomial.mul_comp]
  set C := vecToPoly n (fun i => x (Fin.castAdd n i)) * vecToPoly n (fun j => x (Fin.natAdd n j))
  have hc1 : ∀ P : Polynomial (ZMod 2), P.coeff 1 = (Polynomial.derivative P).eval 0 := fun P => by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
  rw [hc1, Polynomial.derivative_comp]
  have hdX1 : Polynomial.derivative (Polynomial.X + (1 : Polynomial (ZMod 2))) = 1 := by
    rw [map_add, Polynomial.derivative_X, Polynomial.derivative_one, add_zero]
  rw [hdX1, one_mul, Polynomial.eval_comp]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, zero_add]
  have hC_sum : C = ∑ k : Fin (n + n - 1), Polynomial.C (C.coeff k.val) * Polynomial.X ^ k.val :=
    poly_eq_sum_fin C (polyMul_natDegree_lt (by omega) x)
  conv_lhs => rw [hC_sum, map_sum, ← Polynomial.coe_evalRingHom, map_sum]
  unfold mulQuadMask
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, mul_one]
  rw [natCast_zmod2_eq_ite, polyMulZ2Asym_eq_polyMul_coeff, mul_comm]
  rfl

theorem mulQuadMask_shiftEquiv_C1' {n : ℕ} (hn : 2 ≤ n) (x : Fin (n + n) → ZMod 2) :
    mulQuadMask n n (maskE8 n n 5) (shiftEquiv n x) = mulQuadMask n n (maskE8 n n 1) x := by
  have h := mulQuadMask_shiftEquiv_C0' hn (shiftEquiv n x)
  have hinv : shiftEquiv n (shiftEquiv n x) = x := (shiftEquiv n).left_inv x
  rw [hinv] at h; exact h.symm

private theorem auto_mem_ambient_of_mem {n : ℕ}
    (E : (Fin (n + n) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + n) → ZMod 2))
    (hE : ∀ k : Fin (n + n - 1), (fun x => polyMulZ2Asym n n (E x) k) ∈ ambientSubspace (polyMulZ2Asym n n))
    {f : Z2Fun (n + n)} (hf : f ∈ ambientSubspace (polyMulZ2Asym n n)) :
    (fun x => f (E x)) ∈ ambientSubspace (polyMulZ2Asym n n) := by
  rw [ambientSubspace_polyMulZ2Asym_eq] at hf
  rcases Submodule.mem_sup.mp hf with ⟨a, ha, _, ⟨m, rfl⟩, rfl⟩
  have hfun : (fun x => (a + mulQuadMaskLM n n m) (E x)) =
      (fun x => a (E x)) + ∑ k : Fin (n + n - 1), m k • fun x => polyMulZ2Asym n n (E x) k := by
    funext x; simp [mulQuadMaskLM, mulQuadMask, Finset.sum_apply]
  rw [hfun]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (by simpa using comp_affine_mem_polySubspace ha E.toLinearMap 0))
    (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hE k))

private theorem auto_mem_Vtrap {n r : ℕ}
    (E : (Fin (n + n) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + n) → ZMod 2))
    (hE : ∀ k : Fin (n + n - 1), (fun x => polyMulZ2Asym n n (E x) k) ∈ ambientSubspace (polyMulZ2Asym n n))
    {f : Z2Fun (n + n)} (hf : f ∈ Vtrap (ambientSubspace (polyMulZ2Asym n n)) r) :
    (fun x => f (E x)) ∈ Vtrap (ambientSubspace (polyMulZ2Asym n n)) r := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
      refine Submodule.subset_span ⟨auto_mem_ambient_of_mem E hE hg.1, ?_⟩
      have hq : g ∈ polySubspace (n + n) 2 := ambientSubspace_polyMulZ2Asym_le_poly2 n n hg.1
      have heq : (fun x => g (E x)) = fun x => g (E.toLinearMap x + 0) := by funext x; simp
      rw [heq, polarRank_comp_surjective hq E.toLinearMap 0 E.surjective]
      exact hg.2
  | zero => exact Submodule.zero_mem _
  | add x y _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx => exact Submodule.smul_mem _ c ihx

/-! #### 25-Wedge Plücker Independence on `E_8` (`n ≥ 5`, via `Fin 16` `I_25` + `n = 5, 6, 7` `decide` inverses) -/

/-- The 25 non-intra-place basis pairs `(p, q)` (`p < q`, `(p, q) ∉ {(0,1), (2,3), (4,5)}`) of `E_8`. -/
private def pairs25 : Fin 25 → Fin 8 × Fin 8
  | ⟨0, _⟩  => (0, 2) | ⟨1, _⟩  => (0, 3) | ⟨2, _⟩  => (0, 4) | ⟨3, _⟩  => (0, 5) | ⟨4, _⟩  => (0, 6)
  | ⟨5, _⟩  => (0, 7) | ⟨6, _⟩  => (1, 2) | ⟨7, _⟩  => (1, 3) | ⟨8, _⟩  => (1, 4) | ⟨9, _⟩  => (1, 5)
  | ⟨10, _⟩ => (1, 6) | ⟨11, _⟩ => (1, 7) | ⟨12, _⟩ => (2, 4) | ⟨13, _⟩ => (2, 5) | ⟨14, _⟩ => (2, 6)
  | ⟨15, _⟩ => (2, 7) | ⟨16, _⟩ => (3, 4) | ⟨17, _⟩ => (3, 5) | ⟨18, _⟩ => (3, 6) | ⟨19, _⟩ => (3, 7)
  | ⟨20, _⟩ => (4, 6) | ⟨21, _⟩ => (4, 7) | ⟨22, _⟩ => (5, 6) | ⟨23, _⟩ => (5, 7) | _       => (6, 7)

/-- 25 dual 4-tuples in `Fin 16` giving the LITERAL `25 × 25` identity matrix on `Q16Basis` wedges! -/
private def pluckerTuples16 : Fin 25 → Fin 16 × Fin 16 × Fin 16 × Fin 16
  | ⟨0, _⟩  => (0, 8, 2, 10)  | ⟨1, _⟩  => (0, 8, 2, 11)  | ⟨2, _⟩  => (0, 8, 4, 12)
  | ⟨3, _⟩  => (0, 8, 4, 13)  | ⟨4, _⟩  => (0, 8, 6, 14)  | ⟨5, _⟩  => (0, 8, 7, 15)
  | ⟨6, _⟩  => (0, 9, 2, 10)  | ⟨7, _⟩  => (0, 9, 2, 11)  | ⟨8, _⟩  => (0, 9, 4, 12)
  | ⟨9, _⟩  => (0, 9, 4, 13)  | ⟨10, _⟩ => (0, 9, 6, 14)  | ⟨11, _⟩ => (0, 9, 7, 15)
  | ⟨12, _⟩ => (2, 10, 4, 12) | ⟨13, _⟩ => (2, 10, 4, 13) | ⟨14, _⟩ => (2, 10, 6, 14)
  | ⟨15, _⟩ => (2, 10, 7, 15) | ⟨16, _⟩ => (2, 11, 4, 12) | ⟨17, _⟩ => (2, 11, 4, 13)
  | ⟨18, _⟩ => (2, 11, 6, 14) | ⟨19, _⟩ => (2, 11, 7, 15) | ⟨20, _⟩ => (4, 12, 6, 14)
  | ⟨21, _⟩ => (4, 12, 7, 15) | ⟨22, _⟩ => (4, 13, 6, 14) | ⟨23, _⟩ => (4, 13, 7, 15)
  | _       => (6, 7, 14, 15)

private def q16WedgeEntry (p q : Fin 8) (t : Fin 16 × Fin 16 × Fin 16 × Fin 16) : ZMod 2 :=
  let (x1, x2, x3, x4) := t
  q16BasisPolMat p x1 x2 * q16BasisPolMat q x3 x4 + q16BasisPolMat p x3 x4 * q16BasisPolMat q x1 x2 +
  q16BasisPolMat p x1 x3 * q16BasisPolMat q x2 x4 + q16BasisPolMat p x2 x4 * q16BasisPolMat q x1 x3 +
  q16BasisPolMat p x1 x4 * q16BasisPolMat q x2 x3 + q16BasisPolMat p x2 x3 * q16BasisPolMat q x1 x4

private theorem q16WedgeEntry_eq_identity :
    ∀ r c : Fin 25, q16WedgeEntry (pairs25 c).1 (pairs25 c).2 (pluckerTuples16 r) =
      if r = c then (1 : ZMod 2) else 0 := by
  decide

private def bipartiteWedgeEntry (n : ℕ) (m₁ m₂ : Fin (n + n - 1) → ZMod 2)
    (t : Fin n × Fin n × Fin n × Fin n) : ZMod 2 :=
  let (i1, i2, j1, j2) := t
  hankelMat n n m₁ i1 j1 * hankelMat n n m₂ i2 j2 +
  hankelMat n n m₁ i2 j2 * hankelMat n n m₂ i1 j1 +
  hankelMat n n m₁ i1 j2 * hankelMat n n m₂ i2 j1 +
  hankelMat n n m₁ i2 j1 * hankelMat n n m₂ i1 j2

private theorem polarForm_mulQuadMask_single_cast_cast {n : ℕ} (m : Fin (n + n - 1) → ZMod 2) (i₁ i₂ : Fin n) :
    polarForm (mulQuadMask n n m) (Pi.single (Fin.castAdd n i₁) 1) (Pi.single (Fin.castAdd n i₂) 1) = 0 := by
  rw [polarForm_mulQuadMask]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have h1 : Fin.natAdd n j ≠ Fin.castAdd n i₁ := fun h => by have := congrArg Fin.val h; simp at this; omega
  have h2 : Fin.natAdd n j ≠ Fin.castAdd n i₂ := fun h => by have := congrArg Fin.val h; simp at this; omega
  rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]; simp

private theorem polarForm_mulQuadMask_single_nat_nat {n : ℕ} (m : Fin (n + n - 1) → ZMod 2) (j₁ j₂ : Fin n) :
    polarForm (mulQuadMask n n m) (Pi.single (Fin.natAdd n j₁) 1) (Pi.single (Fin.natAdd n j₂) 1) = 0 := by
  rw [polarForm_mulQuadMask]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have h1 : Fin.castAdd n i ≠ Fin.natAdd n j₁ := fun h => by have := congrArg Fin.val h; simp at this; omega
  have h2 : Fin.castAdd n i ≠ Fin.natAdd n j₂ := fun h => by have := congrArg Fin.val h; simp at this; omega
  rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]; simp

private theorem polarForm_mulQuadMask_single_cast_nat {n : ℕ} (m : Fin (n + n - 1) → ZMod 2) (i₀ j₀ : Fin n) :
    polarForm (mulQuadMask n n m) (Pi.single (Fin.castAdd n i₀) 1) (Pi.single (Fin.natAdd n j₀) 1) =
      hankelMat n n m i₀ j₀ := by
  rw [polarForm_mulQuadMask]
  have hterm : ∀ i : Fin n, (∑ j : Fin n, hankelMat n n m i j *
      ((Pi.single (Fin.castAdd n i₀) (1 : ZMod 2) : Fin (n + n) → ZMod 2) (Fin.castAdd n i) *
       (Pi.single (Fin.natAdd n j₀) (1 : ZMod 2) : Fin (n + n) → ZMod 2) (Fin.natAdd n j) +
       (Pi.single (Fin.castAdd n i₀) (1 : ZMod 2) : Fin (n + n) → ZMod 2) (Fin.natAdd n j) *
       (Pi.single (Fin.natAdd n j₀) (1 : ZMod 2) : Fin (n + n) → ZMod 2) (Fin.castAdd n i))) =
      if i = i₀ then hankelMat n n m i₀ j₀ else 0 := fun i => by
    have hinner : ∀ j : Fin n, hankelMat n n m i j *
        ((Pi.single (Fin.castAdd n i₀) (1 : ZMod 2) : Fin (n + n) → ZMod 2) (Fin.castAdd n i) *
         (Pi.single (Fin.natAdd n j₀) (1 : ZMod 2) : Fin (n + n) → ZMod 2) (Fin.natAdd n j) +
         (Pi.single (Fin.castAdd n i₀) (1 : ZMod 2) : Fin (n + n) → ZMod 2) (Fin.natAdd n j) *
         (Pi.single (Fin.natAdd n j₀) (1 : ZMod 2) : Fin (n + n) → ZMod 2) (Fin.castAdd n i)) =
        if i = i₀ ∧ j = j₀ then hankelMat n n m i₀ j₀ else 0 := fun j => by
      have hne1 : Fin.natAdd n j ≠ Fin.castAdd n i₀ := fun h => by have := congrArg Fin.val h; simp at this; omega
      have hne2 : Fin.castAdd n i ≠ Fin.natAdd n j₀ := fun h => by have := congrArg Fin.val h; simp at this; omega
      rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, mul_zero, add_zero]
      by_cases hi : i = i₀
      · subst hi
        by_cases hj : j = j₀
        · subst hj; simp
        · have hnj : Fin.natAdd n j ≠ Fin.natAdd n j₀ := fun h => hj (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
          rw [Pi.single_eq_of_ne hnj]; simp [hj]
      · have hni : Fin.castAdd n i ≠ Fin.castAdd n i₀ := fun h => hi (Fin.ext (by simpa using congrArg Fin.val h))
        rw [Pi.single_eq_of_ne hni]; simp [hi]
    simp_rw [hinner]
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [hi]
  simp_rw [hterm]; simp

private theorem wedge22_bipartite_eq {n : ℕ} (m₁ m₂ : Fin (n + n - 1) → ZMod 2)
    (t : Fin n × Fin n × Fin n × Fin n) :
    wedge22 (polarForm (mulQuadMask n n m₁)) (polarForm (mulQuadMask n n m₂))
      (Pi.single (Fin.castAdd n t.1) 1) (Pi.single (Fin.castAdd n t.2.1) 1)
      (Pi.single (Fin.natAdd n t.2.2.1) 1) (Pi.single (Fin.natAdd n t.2.2.2) 1) =
    bipartiteWedgeEntry n m₁ m₂ t := by
  rcases t with ⟨i1, i2, j1, j2⟩
  unfold wedge22 bipartiteWedgeEntry
  simp only [polarForm_mulQuadMask_single_cast_cast, polarForm_mulQuadMask_single_nat_nat,
    polarForm_mulQuadMask_single_cast_nat, mul_zero, zero_add, add_zero]

private def pluckerPivs5 : Fin 25 → Fin 5 × Fin 5 × Fin 5 × Fin 5
  | ⟨0, _⟩  => (0, 1, 0, 1) | ⟨1, _⟩  => (0, 1, 0, 2) | ⟨2, _⟩  => (0, 1, 0, 3) | ⟨3, _⟩  => (0, 1, 0, 4)
  | ⟨4, _⟩  => (0, 1, 1, 2) | ⟨5, _⟩  => (0, 1, 1, 3) | ⟨6, _⟩  => (0, 1, 1, 4) | ⟨7, _⟩  => (0, 1, 2, 3)
  | ⟨8, _⟩  => (0, 1, 2, 4) | ⟨9, _⟩  => (0, 1, 3, 4) | ⟨10, _⟩ => (0, 2, 0, 4) | ⟨11, _⟩ => (0, 2, 1, 4)
  | ⟨12, _⟩ => (0, 2, 3, 4) | ⟨13, _⟩ => (0, 3, 0, 4) | ⟨14, _⟩ => (0, 3, 1, 4) | ⟨15, _⟩ => (0, 3, 2, 4)
  | ⟨16, _⟩ => (0, 3, 3, 4) | ⟨17, _⟩ => (0, 4, 0, 4) | ⟨18, _⟩ => (0, 4, 1, 4) | ⟨19, _⟩ => (0, 4, 2, 4)
  | ⟨20, _⟩ => (0, 4, 3, 4) | ⟨21, _⟩ => (1, 3, 3, 4) | ⟨22, _⟩ => (1, 4, 3, 4) | ⟨23, _⟩ => (2, 3, 3, 4)
  | _       => (2, 4, 3, 4)

private def pluckerInv5 : Fin 25 → ℕ
  | ⟨0, _⟩  => 0x1bb9001 | ⟨1, _⟩  => 0x081bc46 | ⟨2, _⟩  => 0x0001715 | ⟨3, _⟩  => 0x0000229
  | ⟨4, _⟩  => 0x0001395 | ⟨5, _⟩  => 0x0001a6f | ⟨6, _⟩  => 0x14d8950 | ⟨7, _⟩  => 0x0a0d930
  | ⟨8, _⟩  => 0x0000370 | ⟨9, _⟩  => 0x00016eb | ⟨10, _⟩ => 0x0001bf0 | ⟨11, _⟩ => 0x0000a20
  | ⟨12, _⟩ => 0x1718e7b | ⟨13, _⟩ => 0x1899f7b | ⟨14, _⟩ => 0x0c81e7b | ⟨15, _⟩ => 0x1799080
  | ⟨16, _⟩ => 0x0a11200 | ⟨17, _⟩ => 0x0808080 | ⟨18, _⟩ => 0x0208200 | ⟨19, _⟩ => 0x0a18dfb
  | ⟨20, _⟩ => 0x0001380 | ⟨21, _⟩ => 0x0000dfb | ⟨22, _⟩ => 0x0001ffb | ⟨23, _⟩ => 0x0001080
  | _       => 0x0001300

private theorem plucker5_inv_ok :
    ∀ i j : Fin 25,
      (∑ k : Fin 25, boolToZ2 (natMaskBit (pluckerInv5 i) k.val) *
        bipartiteWedgeEntry 5 (maskE8 5 5 (pairs25 j).1) (maskE8 5 5 (pairs25 j).2) (pluckerPivs5 k)) =
      if i = j then (1 : ZMod 2) else 0 := by
  decide

private def pluckerPivs6 : Fin 25 → Fin 6 × Fin 6 × Fin 6 × Fin 6
  | ⟨0, _⟩  => (0, 1, 0, 1) | ⟨1, _⟩  => (0, 1, 0, 2) | ⟨2, _⟩  => (0, 1, 0, 3) | ⟨3, _⟩  => (0, 1, 0, 4)
  | ⟨4, _⟩  => (0, 1, 0, 5) | ⟨5, _⟩  => (0, 1, 1, 2) | ⟨6, _⟩  => (0, 1, 1, 3) | ⟨7, _⟩  => (0, 1, 1, 4)
  | ⟨8, _⟩  => (0, 1, 1, 5) | ⟨9, _⟩  => (0, 1, 2, 3) | ⟨10, _⟩ => (0, 1, 2, 4) | ⟨11, _⟩ => (0, 1, 2, 5)
  | ⟨12, _⟩ => (0, 1, 3, 5) | ⟨13, _⟩ => (0, 4, 0, 5) | ⟨14, _⟩ => (0, 4, 1, 5) | ⟨15, _⟩ => (0, 4, 2, 5)
  | ⟨16, _⟩ => (0, 4, 3, 5) | ⟨17, _⟩ => (0, 4, 4, 5) | ⟨18, _⟩ => (0, 5, 0, 5) | ⟨19, _⟩ => (0, 5, 1, 5)
  | ⟨20, _⟩ => (0, 5, 2, 5) | ⟨21, _⟩ => (0, 5, 3, 5) | ⟨22, _⟩ => (0, 5, 4, 5) | ⟨23, _⟩ => (1, 4, 4, 5)
  | _       => (1, 5, 4, 5)

private def pluckerInv6 : Fin 25 → ℕ
  | ⟨0, _⟩  => 0x1b59624 | ⟨1, _⟩  => 0x081a3a2 | ⟨2, _⟩  => 0x0001dce | ⟨3, _⟩  => 0x0000932
  | ⟨4, _⟩  => 0x0001f5e | ⟨5, _⟩  => 0x0001cb4 | ⟨6, _⟩  => 0x1599b3b | ⟨7, _⟩  => 0x082c420
  | ⟨8, _⟩  => 0x0000d9b | ⟨9, _⟩  => 0x0001b20 | ⟨10, _⟩ => 0x0001a9b | ⟨11, _⟩ => 0x0000c3b
  | ⟨12, _⟩ => 0x1618d7b | ⟨13, _⟩ => 0x1919200 | ⟨14, _⟩ => 0x0d01b7b | ⟨15, _⟩ => 0x171977b
  | ⟨16, _⟩ => 0x0831400 | ⟨17, _⟩ => 0x0808000 | ⟨18, _⟩ => 0x0028c00 | ⟨19, _⟩ => 0x0839c00
  | ⟨20, _⟩ => 0x0001f7b | ⟨21, _⟩ => 0x000037b | ⟨22, _⟩ => 0x0001a00 | ⟨23, _⟩ => 0x0001200
  | _       => 0x0001d7b

private theorem plucker6_inv_ok :
    ∀ i j : Fin 25,
      (∑ k : Fin 25, boolToZ2 (natMaskBit (pluckerInv6 i) k.val) *
        bipartiteWedgeEntry 6 (maskE8 6 6 (pairs25 j).1) (maskE8 6 6 (pairs25 j).2) (pluckerPivs6 k)) =
      if i = j then (1 : ZMod 2) else 0 := by
  decide

private def pluckerPivs7 : Fin 25 → Fin 7 × Fin 7 × Fin 7 × Fin 7
  | ⟨0, _⟩  => (0, 1, 0, 1) | ⟨1, _⟩  => (0, 1, 0, 2) | ⟨2, _⟩  => (0, 1, 0, 3) | ⟨3, _⟩  => (0, 1, 0, 4)
  | ⟨4, _⟩  => (0, 1, 0, 5) | ⟨5, _⟩  => (0, 1, 1, 2) | ⟨6, _⟩  => (0, 1, 1, 3) | ⟨7, _⟩  => (0, 1, 1, 4)
  | ⟨8, _⟩  => (0, 1, 1, 5) | ⟨9, _⟩  => (0, 1, 2, 3) | ⟨10, _⟩ => (0, 1, 2, 4) | ⟨11, _⟩ => (0, 1, 2, 5)
  | ⟨12, _⟩ => (0, 1, 3, 5) | ⟨13, _⟩ => (0, 5, 0, 6) | ⟨14, _⟩ => (0, 5, 1, 6) | ⟨15, _⟩ => (0, 5, 2, 6)
  | ⟨16, _⟩ => (0, 5, 3, 6) | ⟨17, _⟩ => (0, 5, 4, 6) | ⟨18, _⟩ => (0, 5, 5, 6) | ⟨19, _⟩ => (0, 6, 0, 6)
  | ⟨20, _⟩ => (0, 6, 1, 6) | ⟨21, _⟩ => (0, 6, 2, 6) | ⟨22, _⟩ => (0, 6, 3, 6) | ⟨23, _⟩ => (0, 6, 4, 6)
  | _       => (0, 6, 5, 6)

private def pluckerInv7 : Fin 25 → ℕ
  | ⟨0, _⟩  => 0x16d8290 | ⟨1, _⟩  => 0x005a848 | ⟨2, _⟩  => 0x0001dce | ⟨3, _⟩  => 0x0000932
  | ⟨4, _⟩  => 0x0001f5e | ⟨5, _⟩  => 0x0001cb4 | ⟨6, _⟩  => 0x1b59700 | ⟨7, _⟩  => 0x006da80
  | ⟨8, _⟩  => 0x0000d9b | ⟨9, _⟩  => 0x0001b20 | ⟨10, _⟩ => 0x0001a9b | ⟨11, _⟩ => 0x0000c3b
  | ⟨12, _⟩ => 0x1c58000 | ⟨13, _⟩ => 0x1258000 | ⟨14, _⟩ => 0x0a00000 | ⟨15, _⟩ => 0x1e58000
  | ⟨16, _⟩ => 0x0070600 | ⟨17, _⟩ => 0x0048800 | ⟨18, _⟩ => 0x0028600 | ⟨19, _⟩ => 0x0079000
  | ⟨20, _⟩ => 0x0001f7b | ⟨21, _⟩ => 0x000037b | ⟨22, _⟩ => 0x0001a00 | ⟨23, _⟩ => 0x0001200
  | _       => 0x0001d7b

private theorem plucker7_inv_ok :
    ∀ i j : Fin 25,
      (∑ k : Fin 25, boolToZ2 (natMaskBit (pluckerInv7 i) k.val) *
        bipartiteWedgeEntry 7 (maskE8 7 7 (pairs25 j).1) (maskE8 7 7 (pairs25 j).2) (pluckerPivs7 k)) =
      if i = j then (1 : ZMod 2) else 0 := by
  decide

private theorem wedge22_maskE8_intra_eq_zero {n : ℕ} (hn : 4 ≤ n) :
    (∀ x₁ x₂ x₃ x₄, wedge22 (polarForm (mulQuadMask n n (maskE8 n n 0)))
      (polarForm (mulQuadMask n n (maskE8 n n 1))) x₁ x₂ x₃ x₄ = 0) ∧
    (∀ x₁ x₂ x₃ x₄, wedge22 (polarForm (mulQuadMask n n (maskE8 n n 2)))
      (polarForm (mulQuadMask n n (maskE8 n n 3))) x₁ x₂ x₃ x₄ = 0) ∧
    (∀ x₁ x₂ x₃ x₄, wedge22 (polarForm (mulQuadMask n n (maskE8 n n 4)))
      (polarForm (mulQuadMask n n (maskE8 n n 5))) x₁ x₂ x₃ x₄ = 0) := by
  have h01 : ∀ x₁ x₂ x₃ x₄, wedge22 (polarForm (mulQuadMask n n (maskE8 n n 0)))
      (polarForm (mulQuadMask n n (maskE8 n n 1))) x₁ x₂ x₃ x₄ = 0 := by
    intro x₁ x₂ x₃ x₄
    apply wedge22_eq_zero_of_mul_mem_poly3 (mulQuadMask_mem_polySubspace n n _) (mulQuadMask_mem_polySubspace n n _)
    have hprod : mulQuadMask n n (maskE8 n n 0) * mulQuadMask n n (maskE8 n n 1) =
        ((fun x => x (Fin.castAdd n ⟨0, by omega⟩)) + (fun x => x (Fin.natAdd n ⟨0, by omega⟩)) + (fun _ => 1)) *
        mulQuadMask n n (maskE8 n n 1) := by
      funext x
      have h0 : mulQuadMask n n (maskE8 n n 0) x =
          x (Fin.castAdd n ⟨0, by omega⟩) * x (Fin.natAdd n ⟨0, by omega⟩) := by
        rw [mulQuadMask_maskE8_eq_Q16 (by omega) (by omega) 0 x]
        simp [Q16Basis, π16, placeForm, show 0 < n by omega]
      have h1 : mulQuadMask n n (maskE8 n n 1) x =
          x (Fin.castAdd n ⟨0, by omega⟩) * x (Fin.natAdd n ⟨1, by omega⟩) +
          x (Fin.castAdd n ⟨1, by omega⟩) * x (Fin.natAdd n ⟨0, by omega⟩) := by
        rw [mulQuadMask_maskE8_eq_Q16 (by omega) (by omega) 1 x]
        simp [Q16Basis, π16, placeForm, show 0 < n by omega, show 1 < n by omega]
      simp only [Pi.mul_apply, Pi.add_apply, h0, h1]
      set a0 := x (Fin.castAdd n ⟨0, by omega⟩)
      set a1 := x (Fin.castAdd n ⟨1, by omega⟩)
      set b0 := x (Fin.natAdd n ⟨0, by omega⟩)
      set b1 := x (Fin.natAdd n ⟨1, by omega⟩)
      have ha0 := z2_mul_self a0; have hb0 := z2_mul_self b0
      have h21 := z2_add_self (a0 * b1); have h22 := z2_add_self (a1 * b0)
      calc (a0 * b0) * (a0 * b1 + a1 * b0)
          = (a0 * a0) * (b0 * b1) + a0 * a1 * (b0 * b0) := by ring
        _ = a0 * (b0 * b1) + a0 * a1 * b0 := by rw [ha0, hb0]
        _ = a0 * (b0 * b1) + a0 * a1 * b0 + (a0 * b1 + a0 * b1) + (a1 * b0 + a1 * b0) := by
            rw [h21, h22, add_zero, add_zero]
        _ = (a0 * a0) * b1 + a0 * a1 * b0 + a0 * (b0 * b1) + a1 * (b0 * b0) + a0 * b1 + a1 * b0 := by
            rw [ha0, hb0]; ring
        _ = (a0 + b0 + 1) * (a0 * b1 + a1 * b0) := by ring
    rw [hprod]
    have haff : ((fun x : Fin (n + n) → ZMod 2 => x (Fin.castAdd n ⟨0, by omega⟩)) +
        (fun x => x (Fin.natAdd n ⟨0, by omega⟩)) + (fun _ => 1)) ∈ affineSubspace (n + n) :=
      (affineSubspace _).add_mem
        ((affineSubspace _).add_mem (coord_mem_affineSubspace _) (coord_mem_affineSubspace _))
        (const_mem_affineSubspace 1)
    exact mul_mem_polySubspace haff (mulQuadMask_mem_polySubspace n n _)
  have hpull_w22 : ∀ (E : (Fin (n + n) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + n) → ZMod 2))
      (f g : Z2Fun (n + n)), f ∈ polySubspace (n + n) 2 → g ∈ polySubspace (n + n) 2 →
      (∀ y₁ y₂ y₃ y₄, wedge22 (polarForm f) (polarForm g) y₁ y₂ y₃ y₄ = 0) →
      ∀ x₁ x₂ x₃ x₄, wedge22 (polarForm (fun x => f (E x))) (polarForm (fun x => g (E x))) x₁ x₂ x₃ x₄ = 0 := by
    intro E f g hf hg h0 x₁ x₂ x₃ x₄
    have hpf : ∀ a b, polarForm (fun x => f (E x)) a b = polarForm f (E a) (E b) := fun a b => by
      have hf' : (fun x => f (E x)) = fun x => f (E.toLinearMap x + 0) := by funext x; simp
      rw [hf', polarForm_eq_polarVal (comp_affine_mem_polySubspace hf E.toLinearMap 0),
        polarForm_eq_polarVal hf]
      unfold polarVal; simp [map_add]
    have hpg : ∀ a b, polarForm (fun x => g (E x)) a b = polarForm g (E a) (E b) := fun a b => by
      have hg' : (fun x => g (E x)) = fun x => g (E.toLinearMap x + 0) := by funext x; simp
      rw [hg', polarForm_eq_polarVal (comp_affine_mem_polySubspace hg E.toLinearMap 0),
        polarForm_eq_polarVal hg]
      unfold polarVal; simp [map_add]
    unfold wedge22; simp only [hpf, hpg]; exact h0 (E x₁) (E x₂) (E x₃) (E x₄)
  refine ⟨h01, ?_, ?_⟩
  · have heq2 : mulQuadMask n n (maskE8 n n 2) = fun x => mulQuadMask n n (maskE8 n n 0) (revEquiv n x) :=
      funext fun x => (mulQuadMask_revEquiv_C0 (by omega) x).symm
    have heq3 : mulQuadMask n n (maskE8 n n 3) = fun x => mulQuadMask n n (maskE8 n n 1) (revEquiv n x) :=
      funext fun x => (mulQuadMask_revEquiv_C0' (by omega) x).symm
    rw [heq2, heq3]
    exact hpull_w22 (revEquiv n) _ _ (mulQuadMask_mem_polySubspace n n _) (mulQuadMask_mem_polySubspace n n _) h01
  · have heq4 : mulQuadMask n n (maskE8 n n 4) = fun x => mulQuadMask n n (maskE8 n n 0) (shiftEquiv n x) :=
      funext fun x => (mulQuadMask_shiftEquiv_C0 (by omega) x).symm
    have heq5 : mulQuadMask n n (maskE8 n n 5) = fun x => mulQuadMask n n (maskE8 n n 1) (shiftEquiv n x) :=
      funext fun x => (mulQuadMask_shiftEquiv_C0' (by omega) x).symm
    rw [heq4, heq5]
    exact hpull_w22 (shiftEquiv n) _ _ (mulQuadMask_mem_polySubspace n n _) (mulQuadMask_mem_polySubspace n n _) h01

private theorem wedge22_sum_E8 {n : ℕ} (hn : 4 ≤ n) (c d : Fin 8 → ZMod 2)
    (x₁ x₂ x₃ x₄ : Fin (n + n) → ZMod 2) :
    wedge22
      (polarForm (mulQuadMask n n (∑ p : Fin 8, c p • maskE8 n n p)))
      (polarForm (mulQuadMask n n (∑ q : Fin 8, d q • maskE8 n n q))) x₁ x₂ x₃ x₄ =
    ∑ idx : Fin 25,
      (c (pairs25 idx).1 * d (pairs25 idx).2 + c (pairs25 idx).2 * d (pairs25 idx).1) *
      wedge22 (polarForm (mulQuadMask n n (maskE8 n n (pairs25 idx).1)))
        (polarForm (mulQuadMask n n (maskE8 n n (pairs25 idx).2))) x₁ x₂ x₃ x₄ := by
  let B : Fin 8 → (Fin (n + n) → ZMod 2) →ₗ[ZMod 2] (Fin (n + n) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    fun p => polarForm (mulQuadMask n n (maskE8 n n p))
  have hlin : ∀ v : Fin 8 → ZMod 2,
      polarForm (mulQuadMask n n (∑ p : Fin 8, v p • maskE8 n n p)) = ∑ p : Fin 8, v p • B p := fun v => by
    change polarForm (mulQuadMaskLM n n (∑ p : Fin 8, v p • maskE8 n n p)) = _
    rw [map_sum, polarForm_finset_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, polarForm_smul]; rfl
  rw [hlin c, hlin d]
  have hw_bilin : ∀ (a b : Fin 8 → ZMod 2),
      wedge22 (∑ p : Fin 8, a p • B p) (∑ q : Fin 8, b q • B q) x₁ x₂ x₃ x₄ =
      ∑ p : Fin 8, ∑ q : Fin 8, (a p * b q) * wedge22 (B p) (B q) x₁ x₂ x₃ x₄ := fun a b => by
    unfold wedge22
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [hw_bilin c d]
  have hw_sym : ∀ p q : Fin 8, wedge22 (B q) (B p) x₁ x₂ x₃ x₄ = wedge22 (B p) (B q) x₁ x₂ x₃ x₄ := fun p q => by
    unfold wedge22; ring
  have hw_diag : ∀ p : Fin 8, wedge22 (B p) (B p) x₁ x₂ x₃ x₄ = 0 := fun p => by
    unfold wedge22
    have h1 := z2_add_self (B p x₁ x₂ * B p x₃ x₄)
    have h2 := z2_add_self (B p x₁ x₃ * B p x₂ x₄)
    have h3 := z2_add_self (B p x₁ x₄ * B p x₂ x₃)
    calc _ = (B p x₁ x₂ * B p x₃ x₄ + B p x₁ x₂ * B p x₃ x₄) +
             (B p x₁ x₃ * B p x₂ x₄ + B p x₁ x₃ * B p x₂ x₄) +
             (B p x₁ x₄ * B p x₂ x₃ + B p x₁ x₄ * B p x₂ x₃) := by ring
      _ = 0 := by rw [h1, h2, h3, add_zero, add_zero]
  have hintra := wedge22_maskE8_intra_eq_zero hn
  have h01 : wedge22 (B 0) (B 1) x₁ x₂ x₃ x₄ = 0 := hintra.1 x₁ x₂ x₃ x₄
  have h23 : wedge22 (B 2) (B 3) x₁ x₂ x₃ x₄ = 0 := hintra.2.1 x₁ x₂ x₃ x₄
  have h45 : wedge22 (B 4) (B 5) x₁ x₂ x₃ x₄ = 0 := hintra.2.2 x₁ x₂ x₃ x₄
  have h10 : wedge22 (B 1) (B 0) x₁ x₂ x₃ x₄ = 0 := by rw [hw_sym]; exact h01
  have h32 : wedge22 (B 3) (B 2) x₁ x₂ x₃ x₄ = 0 := by rw [hw_sym]; exact h23
  have h54 : wedge22 (B 5) (B 4) x₁ x₂ x₃ x₄ = 0 := by rw [hw_sym]; exact h45
  have hsum25 : ∀ f : Fin 25 → ZMod 2, (∑ idx : Fin 25, f idx) =
      f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + (f ⟨2, by decide⟩ + (f ⟨3, by decide⟩ +
      (f ⟨4, by decide⟩ + (f ⟨5, by decide⟩ + (f ⟨6, by decide⟩ + (f ⟨7, by decide⟩ +
      (f ⟨8, by decide⟩ + (f ⟨9, by decide⟩ + (f ⟨10, by decide⟩ + (f ⟨11, by decide⟩ +
      (f ⟨12, by decide⟩ + (f ⟨13, by decide⟩ + (f ⟨14, by decide⟩ + (f ⟨15, by decide⟩ +
      (f ⟨16, by decide⟩ + (f ⟨17, by decide⟩ + (f ⟨18, by decide⟩ + (f ⟨19, by decide⟩ +
      (f ⟨20, by decide⟩ + (f ⟨21, by decide⟩ + (f ⟨22, by decide⟩ + (f ⟨23, by decide⟩ +
      f ⟨24, by decide⟩))))))))))))))))))))))) := fun f => by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
  -- Expand 8×8 sum and 25-term sum and match pairwise!
  rw [hsum25]
  simp only [Fin.sum_univ_eight, pairs25, hw_diag, h01, h23, h45, h10, h32, h54, mul_zero, zero_add, add_zero]
  simp only [hw_sym 0 2, hw_sym 0 3, hw_sym 0 4, hw_sym 0 5, hw_sym 0 6, hw_sym 0 7,
    hw_sym 1 2, hw_sym 1 3, hw_sym 1 4, hw_sym 1 5, hw_sym 1 6, hw_sym 1 7,
    hw_sym 2 4, hw_sym 2 5, hw_sym 2 6, hw_sym 2 7,
    hw_sym 3 4, hw_sym 3 5, hw_sym 3 6, hw_sym 3 7,
    hw_sym 4 6, hw_sym 4 7, hw_sym 5 6, hw_sym 5 7, hw_sym 6 7]
  ring

/-- **Universal 25-Wedge Plücker Independence (`plucker_E8_coords_eq`, ALL `n ≥ 5`):**
Equality of `wedge22` on two pairs in `E_8` forces equality of ALL 25 Plücker coordinates! -/
private theorem plucker_E8_coords_eq {n : ℕ} (hn : 5 ≤ n) (a b c d : Fin 8 → ZMod 2)
    (hw : ∀ x₁ x₂ x₃ x₄ : Fin (n + n) → ZMod 2,
      wedge22 (polarForm (mulQuadMask n n (∑ p : Fin 8, c p • maskE8 n n p)))
        (polarForm (mulQuadMask n n (∑ q : Fin 8, d q • maskE8 n n q))) x₁ x₂ x₃ x₄ =
      wedge22 (polarForm (mulQuadMask n n (∑ p : Fin 8, a p • maskE8 n n p)))
        (polarForm (mulQuadMask n n (∑ q : Fin 8, b q • maskE8 n n q))) x₁ x₂ x₃ x₄) :
    ∀ idx : Fin 25,
      c (pairs25 idx).1 * d (pairs25 idx).2 + c (pairs25 idx).2 * d (pairs25 idx).1 =
      a (pairs25 idx).1 * b (pairs25 idx).2 + a (pairs25 idx).2 * b (pairs25 idx).1 := by
  let Δ : Fin 25 → ZMod 2 := fun idx =>
    (c (pairs25 idx).1 * d (pairs25 idx).2 + c (pairs25 idx).2 * d (pairs25 idx).1) +
    (a (pairs25 idx).1 * b (pairs25 idx).2 + a (pairs25 idx).2 * b (pairs25 idx).1)
  suffices hΔ : ∀ idx : Fin 25, Δ idx = 0 by
    intro idx; exact z2_eq_of_add_eq_zero (hΔ idx)
  have hzero : ∀ x₁ x₂ x₃ x₄ : Fin (n + n) → ZMod 2,
      ∑ idx : Fin 25, Δ idx *
        wedge22 (polarForm (mulQuadMask n n (maskE8 n n (pairs25 idx).1)))
          (polarForm (mulQuadMask n n (maskE8 n n (pairs25 idx).2))) x₁ x₂ x₃ x₄ = 0 := fun x₁ x₂ x₃ x₄ => by
    have h := hw x₁ x₂ x₃ x₄
    rw [wedge22_sum_E8 (by omega), wedge22_sum_E8 (by omega)] at h
    have hadd : (∑ idx : Fin 25, (c (pairs25 idx).1 * d (pairs25 idx).2 + c (pairs25 idx).2 * d (pairs25 idx).1) *
          wedge22 (polarForm (mulQuadMask n n (maskE8 n n (pairs25 idx).1)))
            (polarForm (mulQuadMask n n (maskE8 n n (pairs25 idx).2))) x₁ x₂ x₃ x₄) +
        (∑ idx : Fin 25, (a (pairs25 idx).1 * b (pairs25 idx).2 + a (pairs25 idx).2 * b (pairs25 idx).1) *
          wedge22 (polarForm (mulQuadMask n n (maskE8 n n (pairs25 idx).1)))
            (polarForm (mulQuadMask n n (maskE8 n n (pairs25 idx).2))) x₁ x₂ x₃ x₄) = 0 := by
      rw [h, z2_add_self]
    rw [← Finset.sum_add_distrib] at hadd
    simpa [Δ, add_mul] using hadd
  by_cases hn8 : 8 ≤ n
  · -- ALL `n ≥ 8`: pull back `pluckerTuples16` through surjective `π16 n n` (`I_25` identity)!
    have hsurj := π16_surjective hn8 hn8
    intro r
    rcases hpt : pluckerTuples16 r with ⟨i1, i2, i3, i4⟩
    obtain ⟨x1, hx1⟩ := hsurj (Pi.single i1 1)
    obtain ⟨x2, hx2⟩ := hsurj (Pi.single i2 1)
    obtain ⟨x3, hx3⟩ := hsurj (Pi.single i3 1)
    obtain ⟨x4, hx4⟩ := hsurj (Pi.single i4 1)
    have hpol : ∀ (p : Fin 8) (u v : Fin (n + n) → ZMod 2),
        polarForm (mulQuadMask n n (maskE8 n n p)) u v =
        polarForm (Q16Basis p) (π16 n n u) (π16 n n v) := fun p u v => by
      have heq : mulQuadMask n n (maskE8 n n p) = fun y => Q16Basis p (π16 n n y + 0) :=
        funext fun y => by rw [add_zero]; exact mulQuadMask_maskE8_eq_Q16 (by omega) (by omega) p y
      rw [heq, polarForm_eq_polarVal (comp_affine_mem_polySubspace (Q16Basis_mem_polySubspace p) (π16 n n) 0),
        polarForm_eq_polarVal (Q16Basis_mem_polySubspace p)]
      unfold polarVal; simp [map_add]
    have hbasis_mat : ∀ (p : Fin 8) (a b : Fin 16),
        polarForm (Q16Basis p) (Pi.single a 1) (Pi.single b 1) = q16BasisPolMat p a b := fun p a b => by
      rw [polarForm_eq_polarVal (Q16Basis_mem_polySubspace p)]; rfl
    have hz := hzero x1 x2 x3 x4
    have hterm : ∀ idx : Fin 25,
        wedge22 (polarForm (mulQuadMask n n (maskE8 n n (pairs25 idx).1)))
          (polarForm (mulQuadMask n n (maskE8 n n (pairs25 idx).2))) x1 x2 x3 x4 =
        if r = idx then (1 : ZMod 2) else 0 := fun idx => by
      have hq := q16WedgeEntry_eq_identity r idx
      rw [← hq, hpt]
      unfold wedge22 q16WedgeEntry
      simp only [hpol, hx1, hx2, hx3, hx4, hbasis_mat]
    simp_rw [hterm] at hz
    simpa using hz
  · -- `n ∈ {5, 6, 7}`: left-multiply by the `decide`-verified `25 × 25` GF(2) inverse!
    have hbip : ∀ (t : Fin n × Fin n × Fin n × Fin n),
        ∑ idx : Fin 25, Δ idx *
          bipartiteWedgeEntry n (maskE8 n n (pairs25 idx).1) (maskE8 n n (pairs25 idx).2) t = 0 := fun t => by
      have hz := hzero (Pi.single (Fin.castAdd n t.1) 1) (Pi.single (Fin.castAdd n t.2.1) 1)
        (Pi.single (Fin.natAdd n t.2.2.1) 1) (Pi.single (Fin.natAdd n t.2.2.2) 1)
      simp_rw [wedge22_bipartite_eq] at hz
      exact hz
    have h567 : n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases h567 with rfl | rfl | rfl
    · intro i
      have h0 : ∑ k : Fin 25, boolToZ2 (natMaskBit (pluckerInv5 i) k.val) *
          (∑ j : Fin 25, Δ j * bipartiteWedgeEntry 5 (maskE8 5 5 (pairs25 j).1) (maskE8 5 5 (pairs25 j).2) (pluckerPivs5 k)) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hbip (pluckerPivs5 k), mul_zero]
      simp_rw [Finset.mul_sum] at h0
      rw [Finset.sum_comm] at h0
      have hre : (∑ j : Fin 25, ∑ k : Fin 25, boolToZ2 (natMaskBit (pluckerInv5 i) k.val) *
            (Δ j * bipartiteWedgeEntry 5 (maskE8 5 5 (pairs25 j).1) (maskE8 5 5 (pairs25 j).2) (pluckerPivs5 k))) =
          ∑ j : Fin 25, Δ j * (if i = j then (1 : ZMod 2) else 0) :=
        Finset.sum_congr rfl fun j _ => by
          rw [← plucker5_inv_ok i j, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      rw [hre] at h0; simpa using h0
    · intro i
      have h0 : ∑ k : Fin 25, boolToZ2 (natMaskBit (pluckerInv6 i) k.val) *
          (∑ j : Fin 25, Δ j * bipartiteWedgeEntry 6 (maskE8 6 6 (pairs25 j).1) (maskE8 6 6 (pairs25 j).2) (pluckerPivs6 k)) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hbip (pluckerPivs6 k), mul_zero]
      simp_rw [Finset.mul_sum] at h0
      rw [Finset.sum_comm] at h0
      have hre : (∑ j : Fin 25, ∑ k : Fin 25, boolToZ2 (natMaskBit (pluckerInv6 i) k.val) *
            (Δ j * bipartiteWedgeEntry 6 (maskE8 6 6 (pairs25 j).1) (maskE8 6 6 (pairs25 j).2) (pluckerPivs6 k))) =
          ∑ j : Fin 25, Δ j * (if i = j then (1 : ZMod 2) else 0) :=
        Finset.sum_congr rfl fun j _ => by
          rw [← plucker6_inv_ok i j, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      rw [hre] at h0; simpa using h0
    · intro i
      have h0 : ∑ k : Fin 25, boolToZ2 (natMaskBit (pluckerInv7 i) k.val) *
          (∑ j : Fin 25, Δ j * bipartiteWedgeEntry 7 (maskE8 7 7 (pairs25 j).1) (maskE8 7 7 (pairs25 j).2) (pluckerPivs7 k)) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hbip (pluckerPivs7 k), mul_zero]
      simp_rw [Finset.mul_sum] at h0
      rw [Finset.sum_comm] at h0
      have hre : (∑ j : Fin 25, ∑ k : Fin 25, boolToZ2 (natMaskBit (pluckerInv7 i) k.val) *
            (Δ j * bipartiteWedgeEntry 7 (maskE8 7 7 (pairs25 j).1) (maskE8 7 7 (pairs25 j).2) (pluckerPivs7 k))) =
          ∑ j : Fin 25, Δ j * (if i = j then (1 : ZMod 2) else 0) :=
        Finset.sum_congr rfl fun j _ => by
          rw [← plucker7_inv_ok i j, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      rw [hre] at h0; simpa using h0

/-! #### Symbolic Plücker Classification & `p = 0` Collision Theorem (`n ≥ 5`) -/

/-- `GL_2(𝔽₂)` basis-change identity in `Z2Fun d`: changing `(u, v)` by any invertible `2 × 2`
matrix shifts `u * v` ONLY by a linear combination of `u` and `v`! -/
private theorem z2fun_gl2_mul {d : ℕ} (u v : Z2Fun d) (s₁ s₂ t₁ t₂ : ZMod 2)
    (hdet : s₁ * t₂ + s₂ * t₁ = 1) :
    (s₁ • u + s₂ • v) * (t₁ • u + t₂ • v) = u * v + (s₁ * t₁) • u + (s₂ * t₂) • v := by
  funext x
  simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hu := z2_mul_self (u x); have hv := z2_mul_self (v x)
  calc (s₁ * u x + s₂ * v x) * (t₁ * u x + t₂ * v x)
      = (s₁ * t₁) * (u x * u x) + (s₁ * t₂ + s₂ * t₁) * (u x * v x) + (s₂ * t₂) * (v x * v x) := by ring
    _ = (s₁ * t₁) * u x + 1 * (u x * v x) + (s₂ * t₂) * v x := by rw [hu, hv, hdet]
    _ = u x * v x + s₁ * t₁ * u x + s₂ * t₂ * v x := by ring

private theorem z2_vec3_dep_of_wedge_zero (a0 a2 a4 b0 b2 b4 : ZMod 2)
    (h1 : a0 * b2 + a2 * b0 ≠ 1) (h2 : a0 * b4 + a4 * b0 ≠ 1) (h3 : a2 * b4 + a4 * b2 ≠ 1) :
    (a0 = 0 ∧ a2 = 0 ∧ a4 = 0) ∨ (b0 = 0 ∧ b2 = 0 ∧ b4 = 0) ∨ (a0 = b0 ∧ a2 = b2 ∧ a4 = b4) := by
  revert a0 a2 a4 b0 b2 b4; decide

private theorem fin8_even_perm_cover (ep qhi qlo : Fin 8)
    (hep : ep = 0 ∨ ep = 2 ∨ ep = 4) (hhi : qhi = 0 ∨ qhi = 2 ∨ qhi = 4) (hlo : qlo = 0 ∨ qlo = 2 ∨ qlo = 4)
    (h1 : ep ≠ qhi) (h2 : ep ≠ qlo) (h3 : qhi ≠ qlo) :
    ∀ k : Fin 8, k = ep ∨ k = qhi ∨ k = qlo ∨ k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
  revert ep qhi qlo; decide

private theorem z2_vec2_eq_of_det_zero (x1 y1 x2 y2 : ZMod 2)
    (h1 : x1 ≠ 0 ∨ y1 ≠ 0) (h2 : x2 ≠ 0 ∨ y2 ≠ 0) (hd : x1 * y2 = x2 * y1) :
    x1 = x2 ∧ y1 = y2 := by
  revert x1 y1 x2 y2; decide

private theorem z2_det_mul_2x2 (ap aq bp bq xp xq yp yq : ZMod 2) :
    (bq * xp + bp * xq) * (ap * yq + aq * yp) + (ap * xq + aq * xp) * (bq * yp + bp * yq) =
      (ap * bq + aq * bp) * (xp * yq + xq * yp) := by
  revert ap aq bp bq xp xq yp yq; decide

private theorem z2_solve2_eq (ap aq bp bq xp xq : ZMod 2) (hab : ap * bq + aq * bp = 1) :
    xp = (bq * xp + bp * xq) * ap + (ap * xq + aq * xp) * bp ∧
    xq = (bq * xp + bp * xq) * aq + (ap * xq + aq * xp) * bq := by
  revert ap aq bp bq xp xq; decide

private theorem z2_plucker_lin_trans (s₁ s₂ t₁ t₂ ap ar bp br : ZMod 2) :
    (s₁ * ar + s₂ * br) * (t₁ * ap + t₂ * bp) + (t₁ * ar + t₂ * br) * (s₁ * ap + s₂ * bp) =
      (s₁ * t₂ + s₂ * t₁) * (ap * br + ar * bp) := by
  revert s₁ s₂ t₁ t₂ ap ar bp br; decide

private theorem plucker_E8_coll_step (a b x y : Fin 8 → ZMod 2)
    (ha_Q : a 1 = 0 ∧ a 3 = 0 ∧ a 5 = 0 ∧ a 6 = 0 ∧ a 7 = 0)
    (hb_Q : b 1 = 0 ∧ b 3 = 0 ∧ b 5 = 0 ∧ b 6 = 0 ∧ b 7 = 0)
    (h67 : (x 6 = 0 ∧ y 6 = 0) ∧ (x 7 = 0 ∧ y 7 = 0))
    (p : Fin 3) (q₁ q₂ : Fin 8)
    (hpq1 : (⟨2 * p.val, by omega⟩ : Fin 8) ≠ q₁)
    (hpq2 : (⟨2 * p.val, by omega⟩ : Fin 8) ≠ q₂)
    (hq12 : q₁ ≠ q₂)
    (hq1 : q₁ = 0 ∨ q₁ = 2 ∨ q₁ = 4) (hq2 : q₂ = 0 ∨ q₂ = 2 ∨ q₂ = 4)
    (hoth_odd : ∀ k : Fin 8, (k = 1 ∨ k = 3 ∨ k = 5) → k ≠ ⟨2 * p.val + 1, by omega⟩ → x k = 0 ∧ y k = 0)
    (hnz_odd : x ⟨2 * p.val + 1, by omega⟩ ≠ 0 ∨ y ⟨2 * p.val + 1, by omega⟩ ≠ 0)
    (hDq12 : x q₁ * y q₂ + x q₂ * y q₁ = 0)
    (hDq1o : x q₁ * y ⟨2 * p.val + 1, by omega⟩ + x ⟨2 * p.val + 1, by omega⟩ * y q₁ = 0)
    (hDq2o : x q₂ * y ⟨2 * p.val + 1, by omega⟩ + x ⟨2 * p.val + 1, by omega⟩ * y q₂ = 0)
    (hD_one : x ⟨2 * p.val, by omega⟩ * y q₁ + x q₁ * y ⟨2 * p.val, by omega⟩ = 1 ∨
              x ⟨2 * p.val, by omega⟩ * y q₂ + x q₂ * y ⟨2 * p.val, by omega⟩ = 1)
    (hDp1 : x ⟨2 * p.val, by omega⟩ * y q₁ + x q₁ * y ⟨2 * p.val, by omega⟩ =
            a ⟨2 * p.val, by omega⟩ * b q₁ + a q₁ * b ⟨2 * p.val, by omega⟩)
    (hDp2 : x ⟨2 * p.val, by omega⟩ * y q₂ + x q₂ * y ⟨2 * p.val, by omega⟩ =
            a ⟨2 * p.val, by omega⟩ * b q₂ + a q₂ * b ⟨2 * p.val, by omega⟩)
    (hD12_eq : x q₁ * y q₂ + x q₂ * y q₁ = a q₁ * b q₂ + a q₂ * b q₁) :
    ∃ (q : Fin 8 → ZMod 2),
      (q 1 = 0 ∧ q 3 = 0 ∧ q 5 = 0 ∧ q 6 = 0 ∧ q 7 = 0 ∧ q ⟨2 * p.val, by omega⟩ = 0 ∧ q ≠ 0) ∧
      (∃ s₁ s₂ t₁ t₂ : ZMod 2, s₁ * t₂ + s₂ * t₁ = 1 ∧
        Pi.single (⟨2 * p.val, by omega⟩ : Fin 8) (1 : ZMod 2) = s₁ • a + s₂ • b ∧
        q = t₁ • a + t₂ • b) ∧
      (∃ u₁ u₂ v₁ v₂ : ZMod 2, u₁ * v₂ + u₂ * v₁ = 1 ∧
        Pi.single (⟨2 * p.val, by omega⟩ : Fin 8) (1 : ZMod 2) = u₁ • x + u₂ • y ∧
        q + Pi.single (⟨2 * p.val + 1, by omega⟩ : Fin 8) (1 : ZMod 2) = v₁ • x + v₂ • y) := by
  let D : Fin 8 → Fin 8 → ZMod 2 := fun i j => x i * y j + x j * y i
  have hD_sym : ∀ i j, D i j = D j i := fun i j => by unfold D; ring
  set ep : Fin 8 := ⟨2 * p.val, by omega⟩
  set epo : Fin 8 := ⟨2 * p.val + 1, by omega⟩
  have hstep : ∀ (qhi qlo : Fin 8),
      ep ≠ qhi → ep ≠ qlo → qhi ≠ qlo →
      (qhi = 0 ∨ qhi = 2 ∨ qhi = 4) → (qlo = 0 ∨ qlo = 2 ∨ qlo = 4) →
      D ep qhi = 1 → D qhi qlo = 0 → D qhi epo = 0 →
      D ep qhi = a ep * b qhi + a qhi * b ep →
      D ep qlo = a ep * b qlo + a qlo * b ep →
      D qhi qlo = a qhi * b qlo + a qlo * b qhi →
      ∃ (q : Fin 8 → ZMod 2),
        (q 1 = 0 ∧ q 3 = 0 ∧ q 5 = 0 ∧ q 6 = 0 ∧ q 7 = 0 ∧ q ep = 0 ∧ q ≠ 0) ∧
        (∃ s₁ s₂ t₁ t₂ : ZMod 2, s₁ * t₂ + s₂ * t₁ = 1 ∧
          Pi.single ep (1 : ZMod 2) = s₁ • a + s₂ • b ∧ q = t₁ • a + t₂ • b) ∧
        (∃ u₁ u₂ v₁ v₂ : ZMod 2, u₁ * v₂ + u₂ * v₁ = 1 ∧
          Pi.single ep (1 : ZMod 2) = u₁ • x + u₂ • y ∧
          q + Pi.single epo (1 : ZMod 2) = v₁ • x + v₂ • y) := by
    intro qhi qlo hehi helo hhl hhi hlo hD1 hDhl hDho hE1 hE2 hE3
    set α : ZMod 2 := D ep qlo
    let q : Fin 8 → ZMod 2 := Pi.single qhi 1 + α • Pi.single qlo 1
    have hq_ne : q ≠ 0 := fun h0 => by
      have := congrFun h0 qhi; simp [q, Pi.single_eq_of_ne hhl] at this
    have hab1 : a ep * b qhi + a qhi * b ep = 1 := hE1.symm.trans hD1
    have hs_det : b qhi * a ep + a qhi * b ep = 1 := by rw [mul_comm (b qhi)]; exact hab1
    have h_ab_qlo : a qlo = α * a qhi ∧ b qlo = α * b qhi := by
      have hda : a qlo = α * a qhi := by
        have h1 : a qhi * b qlo = a qlo * b qhi := z2_eq_of_add_eq_zero (hE3.symm.trans hDhl)
        calc a qlo = (a ep * b qhi + a qhi * b ep) * a qlo := by rw [hab1, one_mul]
          _ = a ep * (a qlo * b qhi) + a qhi * (a qlo * b ep) := by ring
          _ = a ep * (a qhi * b qlo) + a qhi * (a qlo * b ep) := by rw [← h1]
          _ = (a ep * b qlo + a qlo * b ep) * a qhi := by ring
          _ = α * a qhi := by rw [← hE2]
      have hdb : b qlo = α * b qhi := by
        have h1 : a qhi * b qlo = a qlo * b qhi := z2_eq_of_add_eq_zero (hE3.symm.trans hDhl)
        calc b qlo = (a ep * b qhi + a qhi * b ep) * b qlo := by rw [hab1, one_mul]
          _ = b qhi * (a ep * b qlo) + b ep * (a qhi * b qlo) := by ring
          _ = b qhi * (a ep * b qlo) + b ep * (a qlo * b qhi) := by rw [h1]
          _ = (a ep * b qlo + a qlo * b ep) * b qhi := by ring
          _ = α * b qhi := by rw [← hE2]
      exact ⟨hda, hdb⟩
    have hu_det : y qhi * x ep + x qhi * y ep = 1 := by
      calc y qhi * x ep + x qhi * y ep = D ep qhi := by unfold D; ring
        _ = 1 := hD1
    have h_xy_qlo : x qlo = α * x qhi ∧ y qlo = α * y qhi := by
      have hdx : x qlo = α * x qhi := by
        have h1 : x qhi * y qlo = x qlo * y qhi := z2_eq_of_add_eq_zero hDhl
        calc x qlo = D ep qhi * x qlo := by rw [hD1, one_mul]
          _ = x ep * (x qlo * y qhi) + x qhi * (x qlo * y ep) := by unfold D; ring
          _ = x ep * (x qhi * y qlo) + x qhi * (x qlo * y ep) := by rw [← h1]
          _ = D ep qlo * x qhi := by unfold D; ring
      have hdy : y qlo = α * y qhi := by
        have h1 : x qhi * y qlo = x qlo * y qhi := z2_eq_of_add_eq_zero hDhl
        calc y qlo = D ep qhi * y qlo := by rw [hD1, one_mul]
          _ = y qhi * (x ep * y qlo) + y ep * (x qhi * y qlo) := by unfold D; ring
          _ = y qhi * (x ep * y qlo) + y ep * (x qlo * y qhi) := by rw [h1]
          _ = D ep qlo * y qhi := by unfold D; ring
      exact ⟨hdx, hdy⟩
    have h_xy_epo : x epo = x qhi ∧ y epo = y qhi := by
      have h1 : x qhi * y epo = x epo * y qhi := z2_eq_of_add_eq_zero hDho
      have hqhi_nz : x qhi ≠ 0 ∨ y qhi ≠ 0 := by
        by_contra hall; push Not at hall; simp [D, hall.1, hall.2] at hD1
      exact z2_vec2_eq_of_det_zero (x epo) (y epo) (x qhi) (y qhi) hnz_odd hqhi_nz h1.symm
    have hep_even : ep = 0 ∨ ep = 2 ∨ ep = 4 := by
      rcases p with ⟨pv, hpv⟩; interval_cases pv <;> simp [ep]
    have hq_odd : ∀ k : Fin 8, (k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 6 ∨ k = 7) → q k = 0 := fun k hk => by
      have hkhi : k ≠ qhi := by rcases hk with rfl|rfl|rfl|rfl|rfl <;> rcases hhi with rfl|rfl|rfl <;> decide
      have hklo : k ≠ qlo := by rcases hk with rfl|rfl|rfl|rfl|rfl <;> rcases hlo with rfl|rfl|rfl <;> decide
      simp [q, Pi.single_eq_of_ne hkhi, Pi.single_eq_of_ne hklo]
    have hepo_ne_even : epo ≠ ep ∧ epo ≠ qhi ∧ epo ≠ qlo := by
      have hepo_odd : epo = 1 ∨ epo = 3 ∨ epo = 5 := by
        rcases p with ⟨pv, hpv⟩; interval_cases pv <;> simp [epo]
      refine ⟨?_, ?_, ?_⟩
      · rcases hepo_odd with h1|h1|h1 <;> rcases hep_even with h2|h2|h2 <;> rw [h1, h2] <;> decide
      · rcases hepo_odd with h1|h1|h1 <;> rcases hhi with h2|h2|h2 <;> rw [h1, h2] <;> decide
      · rcases hepo_odd with h1|h1|h1 <;> rcases hlo with h2|h2|h2 <;> rw [h1, h2] <;> decide
    have hev_cover : ∀ k : Fin 8, k = ep ∨ k = qhi ∨ k = qlo ∨ k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 6 ∨ k = 7 :=
      fin8_even_perm_cover ep qhi qlo hep_even hhi hlo hehi helo hhl
    refine ⟨q, ⟨hq_odd 1 (by simp), hq_odd 3 (by simp), hq_odd 5 (by simp),
        hq_odd 6 (by simp), hq_odd 7 (by simp),
        by simp [q, Pi.single_eq_of_ne hehi, Pi.single_eq_of_ne helo], hq_ne⟩,
      ⟨b qhi, a qhi, b ep, a ep, hs_det, funext fun k => ?_, funext fun k => ?_⟩,
      ⟨y qhi, x qhi, y ep, x ep, hu_det, funext fun k => ?_, funext fun k => ?_⟩⟩
    · rcases hev_cover k with hk | hk | hk | hk | hk | hk | hk | hk <;> rw [hk]
      · simp [Pi.single_eq_same, hs_det]
      · simp [Pi.single_eq_of_ne hehi.symm, mul_comm, z2_add_self]
      · simp only [Pi.single_eq_of_ne helo.symm, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          h_ab_qlo.1, h_ab_qlo.2]
        calc (0 : ZMod 2) = α * (a qhi * b qhi) + α * (a qhi * b qhi) := (z2_add_self _).symm
          _ = b qhi * (α * a qhi) + a qhi * (α * b qhi) := by ring
      · simp [Pi.single_eq_of_ne (show (1 : Fin 8) ≠ ep by rcases hep_even with h|h|h <;> rw [h] <;> decide), ha_Q.1, hb_Q.1]
      · simp [Pi.single_eq_of_ne (show (3 : Fin 8) ≠ ep by rcases hep_even with h|h|h <;> rw [h] <;> decide), ha_Q.2.1, hb_Q.2.1]
      · simp [Pi.single_eq_of_ne (show (5 : Fin 8) ≠ ep by rcases hep_even with h|h|h <;> rw [h] <;> decide), ha_Q.2.2.1, hb_Q.2.2.1]
      · simp [Pi.single_eq_of_ne (show (6 : Fin 8) ≠ ep by rcases hep_even with h|h|h <;> rw [h] <;> decide), ha_Q.2.2.2.1, hb_Q.2.2.2.1]
      · simp [Pi.single_eq_of_ne (show (7 : Fin 8) ≠ ep by rcases hep_even with h|h|h <;> rw [h] <;> decide), ha_Q.2.2.2.2, hb_Q.2.2.2.2]
    · rcases hev_cover k with hk | hk | hk | hk | hk | hk | hk | hk <;> rw [hk]
      · simp [q, Pi.single_eq_of_ne hehi, Pi.single_eq_of_ne helo, mul_comm, z2_add_self]
      · simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne hhl, mul_zero, add_zero]
        calc (1 : ZMod 2) = a ep * b qhi + a qhi * b ep := hab1.symm
          _ = b ep * a qhi + a ep * b qhi := by ring
      · simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hhl.symm,
          Pi.single_eq_same, zero_add, mul_one, h_ab_qlo.1, h_ab_qlo.2]
        calc α = α * (a ep * b qhi + a qhi * b ep) := by rw [hab1, mul_one]
          _ = b ep * (α * a qhi) + a ep * (α * b qhi) := by ring
      · simp [hq_odd 1 (by simp), ha_Q.1, hb_Q.1]
      · simp [hq_odd 3 (by simp), ha_Q.2.1, hb_Q.2.1]
      · simp [hq_odd 5 (by simp), ha_Q.2.2.1, hb_Q.2.2.1]
      · simp [hq_odd 6 (by simp), ha_Q.2.2.2.1, hb_Q.2.2.2.1]
      · simp [hq_odd 7 (by simp), ha_Q.2.2.2.2, hb_Q.2.2.2.2]
    · rcases hev_cover k with hk | hk | hk | hk | hk | hk | hk | hk <;> rw [hk]
      · simp [Pi.single_eq_same, hu_det]
      · simp [Pi.single_eq_of_ne hehi.symm, mul_comm, z2_add_self]
      · simp only [Pi.single_eq_of_ne helo.symm, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          h_xy_qlo.1, h_xy_qlo.2]
        calc (0 : ZMod 2) = α * (x qhi * y qhi) + α * (x qhi * y qhi) := (z2_add_self _).symm
          _ = y qhi * (α * x qhi) + x qhi * (α * y qhi) := by ring
      · by_cases h1 : (1 : Fin 8) = epo
        · rw [h1, Pi.single_eq_of_ne hepo_ne_even.1]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            h_xy_epo.1, h_xy_epo.2]; rw [mul_comm (x qhi), z2_add_self]
        · have h0 := hoth_odd 1 (by simp) h1
          simp [Pi.single_eq_of_ne (show (1 : Fin 8) ≠ ep by rcases hep_even with h|h|h <;> rw [h] <;> decide), h0.1, h0.2]
      · by_cases h3 : (3 : Fin 8) = epo
        · rw [h3, Pi.single_eq_of_ne hepo_ne_even.1]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            h_xy_epo.1, h_xy_epo.2]; rw [mul_comm (x qhi), z2_add_self]
        · have h0 := hoth_odd 3 (by simp) h3
          simp [Pi.single_eq_of_ne (show (3 : Fin 8) ≠ ep by rcases hep_even with h|h|h <;> rw [h] <;> decide), h0.1, h0.2]
      · by_cases h5 : (5 : Fin 8) = epo
        · rw [h5, Pi.single_eq_of_ne hepo_ne_even.1]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            h_xy_epo.1, h_xy_epo.2]; rw [mul_comm (x qhi), z2_add_self]
        · have h0 := hoth_odd 5 (by simp) h5
          simp [Pi.single_eq_of_ne (show (5 : Fin 8) ≠ ep by rcases hep_even with h|h|h <;> rw [h] <;> decide), h0.1, h0.2]
      · simp [Pi.single_eq_of_ne (show (6 : Fin 8) ≠ ep by rcases hep_even with h|h|h <;> rw [h] <;> decide), h67.1.1, h67.1.2]
      · simp [Pi.single_eq_of_ne (show (7 : Fin 8) ≠ ep by rcases hep_even with h|h|h <;> rw [h] <;> decide), h67.2.1, h67.2.2]
    · rcases hev_cover k with hk | hk | hk | hk | hk | hk | hk | hk <;> rw [hk]
      · simp [q, Pi.single_eq_of_ne hehi, Pi.single_eq_of_ne helo, Pi.single_eq_of_ne hepo_ne_even.1.symm, mul_comm, z2_add_self]
      · simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne hhl, Pi.single_eq_of_ne hepo_ne_even.2.1.symm, mul_zero, add_zero]
        calc (1 : ZMod 2) = D ep qhi := hD1.symm
          _ = y ep * x qhi + x ep * y qhi := by unfold D; ring
      · simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hhl.symm,
          Pi.single_eq_same, Pi.single_eq_of_ne hepo_ne_even.2.2.symm, zero_add, mul_one, add_zero,
          h_xy_qlo.1, h_xy_qlo.2]
        calc α = α * D ep qhi := by rw [hD1, mul_one]
          _ = y ep * (α * x qhi) + x ep * (α * y qhi) := by unfold D; ring
      · by_cases h1 : (1 : Fin 8) = epo
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [hq_odd 1 (by simp), zero_add, h1, Pi.single_eq_same, h_xy_epo.1, h_xy_epo.2]
          calc (1 : ZMod 2) = D ep qhi := hD1.symm
            _ = y ep * x qhi + x ep * y qhi := by unfold D; ring
        · have h0 := hoth_odd 1 (by simp) h1
          simp [hq_odd 1 (by simp), Pi.single_eq_of_ne h1, h0.1, h0.2]
      · by_cases h3 : (3 : Fin 8) = epo
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [hq_odd 3 (by simp), zero_add, h3, Pi.single_eq_same, h_xy_epo.1, h_xy_epo.2]
          calc (1 : ZMod 2) = D ep qhi := hD1.symm
            _ = y ep * x qhi + x ep * y qhi := by unfold D; ring
        · have h0 := hoth_odd 3 (by simp) h3
          simp [hq_odd 3 (by simp), Pi.single_eq_of_ne h3, h0.1, h0.2]
      · by_cases h5 : (5 : Fin 8) = epo
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [hq_odd 5 (by simp), zero_add, h5, Pi.single_eq_same, h_xy_epo.1, h_xy_epo.2]
          calc (1 : ZMod 2) = D ep qhi := hD1.symm
            _ = y ep * x qhi + x ep * y qhi := by unfold D; ring
        · have h0 := hoth_odd 5 (by simp) h5
          simp [hq_odd 5 (by simp), Pi.single_eq_of_ne h5, h0.1, h0.2]
      · have hk6 : (6 : Fin 8) ≠ epo := by
          rcases p with ⟨pv, hpv⟩; interval_cases pv <;> simp [epo]
        simp [hq_odd 6 (by simp), Pi.single_eq_of_ne hk6, h67.1.1, h67.1.2]
      · have hk7 : (7 : Fin 8) ≠ epo := by
          rcases p with ⟨pv, hpv⟩; interval_cases pv <;> simp [epo]
        simp [hq_odd 7 (by simp), Pi.single_eq_of_ne hk7, h67.2.1, h67.2.2]
  rcases hD_one with h1 | h2
  · exact hstep q₁ q₂ hpq1 hpq2 hq12 hq1 hq2 h1 hDq12 hDq1o hDp1 hDp2 hD12_eq
  · exact hstep q₂ q₁ hpq2 hpq1 hq12.symm hq2 hq1 h2 (hD_sym q₂ q₁ ▸ hDq12) hDq2o hDp2 hDp1
      (by rw [show D q₂ q₁ = x q₁ * y q₂ + x q₂ * y q₁ by unfold D; ring, hD12_eq]; ring)

/-- Pure symbolic Plücker classification on `E_8`: if `(a, b)` is a linearly independent pair in `Q*`
and `(x, y)` in `E_8` has the SAME 25 Plücker coordinates on `pairs25`, then EITHER
`span{x, y} = span{a, b}` (`Π_B = Π_A`) OR `(span{a, b}, span{x, y})` is one of the 9 place collisions
`({e_{2p}, q}, {e_{2p}, q + e_{2p+1}})` for `p ∈ {0, 1, 2}` and `q ∈ span{e_{2r} | r ≠ p} \ {0}`! -/
private theorem plucker_E8_classify (a b x y : Fin 8 → ZMod 2)
    (ha_Q : a 1 = 0 ∧ a 3 = 0 ∧ a 5 = 0 ∧ a 6 = 0 ∧ a 7 = 0)
    (hb_Q : b 1 = 0 ∧ b 3 = 0 ∧ b 5 = 0 ∧ b 6 = 0 ∧ b 7 = 0)
    (hind : a 0 * b 2 + a 2 * b 0 = 1 ∨ a 0 * b 4 + a 4 * b 0 = 1 ∨ a 2 * b 4 + a 4 * b 2 = 1)
    (hpl : ∀ idx : Fin 25,
      x (pairs25 idx).1 * y (pairs25 idx).2 + x (pairs25 idx).2 * y (pairs25 idx).1 =
      a (pairs25 idx).1 * b (pairs25 idx).2 + a (pairs25 idx).2 * b (pairs25 idx).1) :
    (∃ s₁ s₂ t₁ t₂ : ZMod 2, s₁ * t₂ + s₂ * t₁ = 1 ∧
      x = s₁ • a + s₂ • b ∧ y = t₁ • a + t₂ • b) ∨
    (∃ (p : Fin 3) (q : Fin 8 → ZMod 2),
      (q 1 = 0 ∧ q 3 = 0 ∧ q 5 = 0 ∧ q 6 = 0 ∧ q 7 = 0 ∧ q ⟨2 * p.val, by omega⟩ = 0 ∧ q ≠ 0) ∧
      (∃ s₁ s₂ t₁ t₂ : ZMod 2, s₁ * t₂ + s₂ * t₁ = 1 ∧
        Pi.single (⟨2 * p.val, by omega⟩ : Fin 8) (1 : ZMod 2) = s₁ • a + s₂ • b ∧
        q = t₁ • a + t₂ • b) ∧
      (∃ u₁ u₂ v₁ v₂ : ZMod 2, u₁ * v₂ + u₂ * v₁ = 1 ∧
        Pi.single (⟨2 * p.val, by omega⟩ : Fin 8) (1 : ZMod 2) = u₁ • x + u₂ • y ∧
        q + Pi.single (⟨2 * p.val + 1, by omega⟩ : Fin 8) (1 : ZMod 2) = v₁ • x + v₂ • y)) := by
  let D : Fin 8 → Fin 8 → ZMod 2 := fun p q => x p * y q + x q * y p
  have hD_sym : ∀ p q, D p q = D q p := fun p q => by unfold D; ring
  have hD_cramer : ∀ p q r, D p q = 1 → D p r = 0 → D q r = 0 → x r = 0 ∧ y r = 0 := fun p q r hpq hpr hqr => by
    change x p * y q + x q * y p = 1 at hpq
    have hx : x r = 0 := by
      have h1 : x p * y r = x r * y p := z2_eq_of_add_eq_zero hpr
      have h2 : x q * y r = x r * y q := z2_eq_of_add_eq_zero hqr
      calc x r = (x p * y q + x q * y p) * x r := by rw [hpq, one_mul]
        _ = x p * (x r * y q) + x q * (x r * y p) := by ring
        _ = x p * (x q * y r) + x q * (x p * y r) := by rw [← h1, ← h2]
        _ = (x p * x q * y r) + (x p * x q * y r) := by ring
        _ = 0 := z2_add_self _
    have hy : y r = 0 := by
      have h1 : x p * y r = x r * y p := z2_eq_of_add_eq_zero hpr
      have h2 : x q * y r = x r * y q := z2_eq_of_add_eq_zero hqr
      calc y r = (x p * y q + x q * y p) * y r := by rw [hpq, one_mul]
        _ = y q * (x p * y r) + y p * (x q * y r) := by ring
        _ = y q * (x r * y p) + y p * (x r * y q) := by rw [h1, h2]
        _ = (x r * y p * y q) + (x r * y p * y q) := by ring
        _ = 0 := z2_add_self _
    exact ⟨hx, hy⟩
  have hD02 : D 0 2 = a 0 * b 2 + a 2 * b 0 := hpl ⟨0, by decide⟩
  have hD03 : D 0 3 = 0 := by have h : D 0 3 = a 0 * b 3 + a 3 * b 0 := hpl ⟨1, by decide⟩; rw [h, ha_Q.2.1, hb_Q.2.1]; ring
  have hD04 : D 0 4 = a 0 * b 4 + a 4 * b 0 := hpl ⟨2, by decide⟩
  have hD05 : D 0 5 = 0 := by have h : D 0 5 = a 0 * b 5 + a 5 * b 0 := hpl ⟨3, by decide⟩; rw [h, ha_Q.2.2.1, hb_Q.2.2.1]; ring
  have hD06 : D 0 6 = 0 := by have h : D 0 6 = a 0 * b 6 + a 6 * b 0 := hpl ⟨4, by decide⟩; rw [h, ha_Q.2.2.2.1, hb_Q.2.2.2.1]; ring
  have hD07 : D 0 7 = 0 := by have h : D 0 7 = a 0 * b 7 + a 7 * b 0 := hpl ⟨5, by decide⟩; rw [h, ha_Q.2.2.2.2, hb_Q.2.2.2.2]; ring
  have hD12 : D 1 2 = 0 := by have h : D 1 2 = a 1 * b 2 + a 2 * b 1 := hpl ⟨6, by decide⟩; rw [h, ha_Q.1, hb_Q.1]; ring
  have hD13 : D 1 3 = 0 := by have h : D 1 3 = a 1 * b 3 + a 3 * b 1 := hpl ⟨7, by decide⟩; rw [h, ha_Q.1, hb_Q.1]; ring
  have hD14 : D 1 4 = 0 := by have h : D 1 4 = a 1 * b 4 + a 4 * b 1 := hpl ⟨8, by decide⟩; rw [h, ha_Q.1, hb_Q.1]; ring
  have hD15 : D 1 5 = 0 := by have h : D 1 5 = a 1 * b 5 + a 5 * b 1 := hpl ⟨9, by decide⟩; rw [h, ha_Q.1, hb_Q.1]; ring
  have hD24 : D 2 4 = a 2 * b 4 + a 4 * b 2 := hpl ⟨12, by decide⟩
  have hD25 : D 2 5 = 0 := by have h : D 2 5 = a 2 * b 5 + a 5 * b 2 := hpl ⟨13, by decide⟩; rw [h, ha_Q.2.2.1, hb_Q.2.2.1]; ring
  have hD26 : D 2 6 = 0 := by have h : D 2 6 = a 2 * b 6 + a 6 * b 2 := hpl ⟨14, by decide⟩; rw [h, ha_Q.2.2.2.1, hb_Q.2.2.2.1]; ring
  have hD27 : D 2 7 = 0 := by have h : D 2 7 = a 2 * b 7 + a 7 * b 2 := hpl ⟨15, by decide⟩; rw [h, ha_Q.2.2.2.2, hb_Q.2.2.2.2]; ring
  have hD34 : D 3 4 = 0 := by have h : D 3 4 = a 3 * b 4 + a 4 * b 3 := hpl ⟨16, by decide⟩; rw [h, ha_Q.2.1, hb_Q.2.1]; ring
  have hD35 : D 3 5 = 0 := by have h : D 3 5 = a 3 * b 5 + a 5 * b 3 := hpl ⟨17, by decide⟩; rw [h, ha_Q.2.1, hb_Q.2.1]; ring
  have hD46 : D 4 6 = 0 := by have h : D 4 6 = a 4 * b 6 + a 6 * b 4 := hpl ⟨20, by decide⟩; rw [h, ha_Q.2.2.2.1, hb_Q.2.2.2.1]; ring
  have hD47 : D 4 7 = 0 := by have h : D 4 7 = a 4 * b 7 + a 7 * b 4 := hpl ⟨21, by decide⟩; rw [h, ha_Q.2.2.2.2, hb_Q.2.2.2.2]; ring
  have h67 : (x 6 = 0 ∧ y 6 = 0) ∧ (x 7 = 0 ∧ y 7 = 0) := by
    rcases hind with h | h | h
    · exact ⟨hD_cramer 0 2 6 (hD02.trans h) hD06 hD26, hD_cramer 0 2 7 (hD02.trans h) hD07 hD27⟩
    · exact ⟨hD_cramer 0 4 6 (hD04.trans h) hD06 hD46, hD_cramer 0 4 7 (hD04.trans h) hD07 hD47⟩
    · exact ⟨hD_cramer 2 4 6 (hD24.trans h) hD26 hD46, hD_cramer 2 4 7 (hD24.trans h) hD27 hD47⟩
  -- Helper: given a 2×2 invertible minor `(u, v)` of `(a, b)`, express `(x, y)` as `GL_2(a, b)` when `x, y ∈ Q*`!
  have hsame_of_Q : x 1 = 0 → y 1 = 0 → x 3 = 0 → y 3 = 0 → x 5 = 0 → y 5 = 0 →
      ∃ s₁ s₂ t₁ t₂ : ZMod 2, s₁ * t₂ + s₂ * t₁ = 1 ∧ x = s₁ • a + s₂ • b ∧ y = t₁ • a + t₂ • b := by
    intro hx1 hy1 hx3 hy3 hx5 hy5
    -- Helper for any invertible pair `(p, q)` among `{0, 2, 4}`!
    have hsolve : ∀ (p q r : Fin 8),
        (∀ k : Fin 8, k = p ∨ k = q ∨ k = r ∨ k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 6 ∨ k = 7) →
        a p * b q + a q * b p = 1 →
        D p q = a p * b q + a q * b p → D p r = a p * b r + a r * b p → D q r = a q * b r + a r * b q →
        ∃ s₁ s₂ t₁ t₂ : ZMod 2, s₁ * t₂ + s₂ * t₁ = 1 ∧ x = s₁ • a + s₂ • b ∧ y = t₁ • a + t₂ • b := by
      intro p q r hcov hab hDpq hDpr hDqr
      let s₁ := b q * x p + b p * x q
      let s₂ := a p * x q + a q * x p
      let t₁ := b q * y p + b p * y q
      let t₂ := a p * y q + a q * y p
      have hdet : s₁ * t₂ + s₂ * t₁ = 1 := by
        have hd : s₁ * t₂ + s₂ * t₁ = (a p * b q + a q * b p) * D p q :=
          z2_det_mul_2x2 (a p) (a q) (b p) (b q) (x p) (x q) (y p) (y q)
        rw [hd, hDpq, hab, mul_one]
      have hxpq := z2_solve2_eq (a p) (a q) (b p) (b q) (x p) (x q) hab
      have hypq := z2_solve2_eq (a p) (a q) (b p) (b q) (y p) (y q) hab
      have hxp : x p = s₁ * a p + s₂ * b p := hxpq.1
      have hxq : x q = s₁ * a q + s₂ * b q := hxpq.2
      have hyp : y p = t₁ * a p + t₂ * b p := hypq.1
      have hyq : y q = t₁ * a q + t₂ * b q := hypq.2
      have he1 : (s₁ * a r + s₂ * b r) * y p + (t₁ * a r + t₂ * b r) * x p = D p r := by
        rw [hDpr, hxp, hyp, z2_plucker_lin_trans s₁ s₂ t₁ t₂ (a p) (a r) (b p) (b r), hdet, one_mul]
      have he2 : (s₁ * a r + s₂ * b r) * y q + (t₁ * a r + t₂ * b r) * x q = D q r := by
        rw [hDqr, hxq, hyq, z2_plucker_lin_trans s₁ s₂ t₁ t₂ (a q) (a r) (b q) (b r), hdet, one_mul]
      have hxr : x r = s₁ * a r + s₂ * b r := by
        set dx := x r + (s₁ * a r + s₂ * b r)
        set dy := y r + (t₁ * a r + t₂ * b r)
        have hd1 : x p * dy + y p * dx = 0 := by
          calc x p * dy + y p * dx = D p r + ((s₁ * a r + s₂ * b r) * y p + (t₁ * a r + t₂ * b r) * x p) := by
                simp only [dx, dy, D]; ring
            _ = D p r + D p r := by rw [he1]
            _ = 0 := z2_add_self _
        have hd2 : x q * dy + y q * dx = 0 := by
          calc x q * dy + y q * dx = D q r + ((s₁ * a r + s₂ * b r) * y q + (t₁ * a r + t₂ * b r) * x q) := by
                simp only [dx, dy, D]; ring
            _ = D q r + D q r := by rw [he2]
            _ = 0 := z2_add_self _
        have hdx0 : dx = 0 := by
          have h1 : x p * dy = y p * dx := z2_eq_of_add_eq_zero hd1
          have h2 : x q * dy = y q * dx := z2_eq_of_add_eq_zero hd2
          calc dx = D p q * dx := by rw [hDpq, hab, one_mul]
            _ = x p * (y q * dx) + x q * (y p * dx) := by simp only [D]; ring
            _ = x p * (x q * dy) + x q * (x p * dy) := by rw [← h1, ← h2]
            _ = (x p * x q * dy) + (x p * x q * dy) := by ring
            _ = 0 := z2_add_self _
        exact z2_eq_of_add_eq_zero hdx0
      have hyr : y r = t₁ * a r + t₂ * b r := by
        set dy := y r + (t₁ * a r + t₂ * b r)
        have hd1 : x p * dy = 0 := by
          have hz := z2_add_self ((s₁ * a r + s₂ * b r) * y p)
          calc x p * dy = x p * dy + ((s₁ * a r + s₂ * b r) * y p + (s₁ * a r + s₂ * b r) * y p) := by
                rw [hz, add_zero]
            _ = (x p * y r + (s₁ * a r + s₂ * b r) * y p) +
                ((s₁ * a r + s₂ * b r) * y p + (t₁ * a r + t₂ * b r) * x p) := by simp only [dy]; ring
            _ = D p r + ((s₁ * a r + s₂ * b r) * y p + (t₁ * a r + t₂ * b r) * x p) := by
                simp only [D, hxr]
            _ = D p r + D p r := by rw [he1]
            _ = 0 := z2_add_self _
        have hd2 : x q * dy = 0 := by
          have hz := z2_add_self ((s₁ * a r + s₂ * b r) * y q)
          calc x q * dy = x q * dy + ((s₁ * a r + s₂ * b r) * y q + (s₁ * a r + s₂ * b r) * y q) := by
                rw [hz, add_zero]
            _ = (x q * y r + (s₁ * a r + s₂ * b r) * y q) +
                ((s₁ * a r + s₂ * b r) * y q + (t₁ * a r + t₂ * b r) * x q) := by simp only [dy]; ring
            _ = D q r + ((s₁ * a r + s₂ * b r) * y q + (t₁ * a r + t₂ * b r) * x q) := by
                simp only [D, hxr]
            _ = D q r + D q r := by rw [he2]
            _ = 0 := z2_add_self _
        have hdy0 : dy = 0 := by
          calc dy = D p q * dy := by rw [hDpq, hab, one_mul]
            _ = y q * (x p * dy) + y p * (x q * dy) := by simp only [D]; ring
            _ = 0 := by rw [hd1, hd2]; ring
        exact z2_eq_of_add_eq_zero hdy0
      refine ⟨s₁, s₂, t₁, t₂, hdet, funext fun k => ?_, funext fun k => ?_⟩
      · rcases hcov k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simpa using hxp
        · simpa using hxq
        · simpa using hxr
        · simp [hx1, ha_Q.1, hb_Q.1]
        · simp [hx3, ha_Q.2.1, hb_Q.2.1]
        · simp [hx5, ha_Q.2.2.1, hb_Q.2.2.1]
        · simp [h67.1.1, ha_Q.2.2.2.1, hb_Q.2.2.2.1]
        · simp [h67.2.1, ha_Q.2.2.2.2, hb_Q.2.2.2.2]
      · rcases hcov k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simpa using hyp
        · simpa using hyq
        · simpa using hyr
        · simp [hy1, ha_Q.1, hb_Q.1]
        · simp [hy3, ha_Q.2.1, hb_Q.2.1]
        · simp [hy5, ha_Q.2.2.1, hb_Q.2.2.1]
        · simp [h67.1.2, ha_Q.2.2.2.1, hb_Q.2.2.2.1]
        · simp [h67.2.2, ha_Q.2.2.2.2, hb_Q.2.2.2.2]
    rcases hind with h | h | h
    · exact hsolve 0 2 4 (by decide) h hD02 hD04 hD24
    · exact hsolve 0 4 2 (by decide) h hD04 hD02 (by rw [hD_sym, hD24]; ring)
    · exact hsolve 2 4 0 (by decide) h hD24 (by rw [hD_sym, hD02]; ring) (by rw [hD_sym, hD04]; ring)
  have hD20 : D 2 0 = a 2 * b 0 + a 0 * b 2 := by rw [hD_sym, hD02]; ring
  have hD40 : D 4 0 = a 4 * b 0 + a 0 * b 4 := by rw [hD_sym, hD04]; ring
  have hD42 : D 4 2 = a 4 * b 2 + a 2 * b 4 := by rw [hD_sym, hD24]; ring
  have hD21 : D 2 1 = 0 := by rw [hD_sym]; exact hD12
  have hD41 : D 4 1 = 0 := by rw [hD_sym]; exact hD14
  have hD43 : D 4 3 = 0 := by rw [hD_sym]; exact hD34
  -- Now split on `(D 0 2, D 0 4, D 2 4) ∈ (ZMod 2)^3 \ {(0,0,0)}` (7 cases)!
  rcases z2_eq_zero_or_one (D 0 2) with h02 | h02 <;>
  rcases z2_eq_zero_or_one (D 0 4) with h04 | h04 <;>
  rcases z2_eq_zero_or_one (D 2 4) with h24 | h24
  · exfalso; rcases hind with h | h | h
    · exact absurd (h02.symm.trans (hD02.trans h)) (by decide)
    · exact absurd (h04.symm.trans (hD04.trans h)) (by decide)
    · exact absurd (h24.symm.trans (hD24.trans h)) (by decide)
  · have h1z := hD_cramer 2 4 1 h24 hD21 hD41
    by_cases h3z : x 3 = 0 ∧ y 3 = 0
    · by_cases h5z : x 5 = 0 ∧ y 5 = 0
      · exact Or.inl (hsame_of_Q h1z.1 h1z.2 h3z.1 h3z.2 h5z.1 h5z.2)
      · have h5nz : x 5 ≠ 0 ∨ y 5 ≠ 0 := not_and_or.mp h5z
        refine Or.inr ⟨2, plucker_E8_coll_step a b x y ha_Q hb_Q h67 2 0 2 (by decide) (by decide) (by decide) (by simp) (by simp)
          (fun k hk hne => by rcases hk with rfl|rfl|rfl; exact h1z; exact h3z; exact absurd rfl hne)
          h5nz h02 hD05 hD25 (Or.inr (by change D 4 2 = 1; rw [hD_sym]; exact h24)) hD40 hD42 hD02⟩
    · have h3nz : x 3 ≠ 0 ∨ y 3 ≠ 0 := not_and_or.mp h3z
      have h5z : x 5 = 0 ∧ y 5 = 0 := by
        by_contra h5nz; have h5 : x 5 ≠ 0 ∨ y 5 ≠ 0 := not_and_or.mp h5nz
        have h3eq : x 3 = x 4 ∧ y 3 = y 4 := by
          have h1 : x 3 * y 4 = x 4 * y 3 := z2_eq_of_add_eq_zero hD34
          have h4nz : x 4 ≠ 0 ∨ y 4 ≠ 0 := by by_contra h; push Not at h; simp [D, h.1, h.2] at h24
          exact z2_vec2_eq_of_det_zero (x 3) (y 3) (x 4) (y 4) h3nz h4nz h1
        have h5eq : x 5 = x 2 ∧ y 5 = y 2 := by
          have h1 : x 2 * y 5 = x 5 * y 2 := z2_eq_of_add_eq_zero hD25
          have h2nz : x 2 ≠ 0 ∨ y 2 ≠ 0 := by by_contra h; push Not at h; simp [D, h.1, h.2] at h24
          exact z2_vec2_eq_of_det_zero (x 5) (y 5) (x 2) (y 2) h5 h2nz h1.symm
        have : D 3 5 = 1 := by
          calc D 3 5 = D 4 2 := by simp [D, h3eq.1, h3eq.2, h5eq.1, h5eq.2]
            _ = D 2 4 := hD_sym 4 2
            _ = 1 := h24
        exact absurd (hD35.symm.trans this) (by decide)
      refine Or.inr ⟨1, plucker_E8_coll_step a b x y ha_Q hb_Q h67 1 0 4 (by decide) (by decide) (by decide) (by simp) (by simp)
        (fun k hk hne => by rcases hk with rfl|rfl|rfl; exact h1z; exact absurd rfl hne; exact h5z)
        h3nz h04 hD03 hD43 (Or.inr h24) hD20 hD24 hD04⟩
  · have h3z := hD_cramer 0 4 3 h04 hD03 hD43
    by_cases h1z : x 1 = 0 ∧ y 1 = 0
    · by_cases h5z : x 5 = 0 ∧ y 5 = 0
      · exact Or.inl (hsame_of_Q h1z.1 h1z.2 h3z.1 h3z.2 h5z.1 h5z.2)
      · have h5nz : x 5 ≠ 0 ∨ y 5 ≠ 0 := not_and_or.mp h5z
        refine Or.inr ⟨2, plucker_E8_coll_step a b x y ha_Q hb_Q h67 2 0 2 (by decide) (by decide) (by decide) (by simp) (by simp)
          (fun k hk hne => by rcases hk with rfl|rfl|rfl; exact h1z; exact h3z; exact absurd rfl hne)
          h5nz h02 hD05 hD25 (Or.inl (by change D 4 0 = 1; rw [hD_sym]; exact h04)) hD40 hD42 hD02⟩
    · have h1nz : x 1 ≠ 0 ∨ y 1 ≠ 0 := not_and_or.mp h1z
      have h5z : x 5 = 0 ∧ y 5 = 0 := by
        by_contra h5nz; have h5 : x 5 ≠ 0 ∨ y 5 ≠ 0 := not_and_or.mp h5nz
        have h1eq : x 1 = x 4 ∧ y 1 = y 4 := by
          have h1 : x 1 * y 4 = x 4 * y 1 := z2_eq_of_add_eq_zero hD14
          have h4nz : x 4 ≠ 0 ∨ y 4 ≠ 0 := by by_contra h; push Not at h; simp [D, h.1, h.2] at h04
          exact z2_vec2_eq_of_det_zero (x 1) (y 1) (x 4) (y 4) h1nz h4nz h1
        have h5eq : x 5 = x 0 ∧ y 5 = y 0 := by
          have h1 : x 0 * y 5 = x 5 * y 0 := z2_eq_of_add_eq_zero hD05
          have h0nz : x 0 ≠ 0 ∨ y 0 ≠ 0 := by by_contra h; push Not at h; simp [D, h.1, h.2] at h04
          exact z2_vec2_eq_of_det_zero (x 5) (y 5) (x 0) (y 0) h5 h0nz h1.symm
        have : D 1 5 = 1 := by
          calc D 1 5 = D 4 0 := by simp [D, h1eq.1, h1eq.2, h5eq.1, h5eq.2]
            _ = D 0 4 := hD_sym 4 0
            _ = 1 := h04
        exact absurd (hD15.symm.trans this) (by decide)
      refine Or.inr ⟨0, plucker_E8_coll_step a b x y ha_Q hb_Q h67 0 2 4 (by decide) (by decide) (by decide) (by simp) (by simp)
        (fun k hk hne => by rcases hk with rfl|rfl|rfl; exact absurd rfl hne; exact h3z; exact h5z)
        h1nz h24 hD21 hD41 (Or.inr h04) hD02 hD04 hD24⟩
  · have h1z := hD_cramer 2 4 1 h24 hD21 hD41
    have h3z := hD_cramer 0 4 3 h04 hD03 hD43
    by_cases h5z : x 5 = 0 ∧ y 5 = 0
    · exact Or.inl (hsame_of_Q h1z.1 h1z.2 h3z.1 h3z.2 h5z.1 h5z.2)
    · have h5nz : x 5 ≠ 0 ∨ y 5 ≠ 0 := not_and_or.mp h5z
      refine Or.inr ⟨2, plucker_E8_coll_step a b x y ha_Q hb_Q h67 2 0 2 (by decide) (by decide) (by decide) (by simp) (by simp)
        (fun k hk hne => by rcases hk with rfl|rfl|rfl; exact h1z; exact h3z; exact absurd rfl hne)
        h5nz h02 hD05 hD25 (Or.inl (by change D 4 0 = 1; rw [hD_sym]; exact h04)) hD40 hD42 hD02⟩
  · have h5z := hD_cramer 0 2 5 h02 hD05 hD25
    by_cases h1z : x 1 = 0 ∧ y 1 = 0
    · by_cases h3z : x 3 = 0 ∧ y 3 = 0
      · exact Or.inl (hsame_of_Q h1z.1 h1z.2 h3z.1 h3z.2 h5z.1 h5z.2)
      · have h3nz : x 3 ≠ 0 ∨ y 3 ≠ 0 := not_and_or.mp h3z
        refine Or.inr ⟨1, plucker_E8_coll_step a b x y ha_Q hb_Q h67 1 0 4 (by decide) (by decide) (by decide) (by simp) (by simp)
          (fun k hk hne => by rcases hk with rfl|rfl|rfl; exact h1z; exact absurd rfl hne; exact h5z)
          h3nz h04 hD03 hD43 (Or.inl (by change D 2 0 = 1; rw [hD_sym]; exact h02)) hD20 hD24 hD04⟩
    · have h1nz : x 1 ≠ 0 ∨ y 1 ≠ 0 := not_and_or.mp h1z
      have h3z : x 3 = 0 ∧ y 3 = 0 := by
        by_contra h3nz; have h3 : x 3 ≠ 0 ∨ y 3 ≠ 0 := not_and_or.mp h3nz
        have h1eq : x 1 = x 2 ∧ y 1 = y 2 := by
          have h1 : x 1 * y 2 = x 2 * y 1 := z2_eq_of_add_eq_zero hD12
          have h2nz : x 2 ≠ 0 ∨ y 2 ≠ 0 := by by_contra h; push Not at h; simp [D, h.1, h.2] at h02
          exact z2_vec2_eq_of_det_zero (x 1) (y 1) (x 2) (y 2) h1nz h2nz h1
        have h3eq : x 3 = x 0 ∧ y 3 = y 0 := by
          have h1 : x 0 * y 3 = x 3 * y 0 := z2_eq_of_add_eq_zero hD03
          have h0nz : x 0 ≠ 0 ∨ y 0 ≠ 0 := by by_contra h; push Not at h; simp [D, h.1, h.2] at h02
          exact z2_vec2_eq_of_det_zero (x 3) (y 3) (x 0) (y 0) h3 h0nz h1.symm
        have : D 1 3 = 1 := by
          calc D 1 3 = D 2 0 := by simp [D, h1eq.1, h1eq.2, h3eq.1, h3eq.2]
            _ = D 0 2 := hD_sym 2 0
            _ = 1 := h02
        exact absurd (hD13.symm.trans this) (by decide)
      refine Or.inr ⟨0, plucker_E8_coll_step a b x y ha_Q hb_Q h67 0 2 4 (by decide) (by decide) (by decide) (by simp) (by simp)
        (fun k hk hne => by rcases hk with rfl|rfl|rfl; exact absurd rfl hne; exact h3z; exact h5z)
        h1nz h24 hD21 hD41 (Or.inl h02) hD02 hD04 hD24⟩
  · have h1z := hD_cramer 2 4 1 h24 hD21 hD41
    have h5z := hD_cramer 0 2 5 h02 hD05 hD25
    by_cases h3z : x 3 = 0 ∧ y 3 = 0
    · exact Or.inl (hsame_of_Q h1z.1 h1z.2 h3z.1 h3z.2 h5z.1 h5z.2)
    · have h3nz : x 3 ≠ 0 ∨ y 3 ≠ 0 := not_and_or.mp h3z
      refine Or.inr ⟨1, plucker_E8_coll_step a b x y ha_Q hb_Q h67 1 0 4 (by decide) (by decide) (by decide) (by simp) (by simp)
        (fun k hk hne => by rcases hk with rfl|rfl|rfl; exact h1z; exact absurd rfl hne; exact h5z)
        h3nz h04 hD03 hD43 (Or.inl (by change D 2 0 = 1; rw [hD_sym]; exact h02)) hD20 hD24 hD04⟩
  · have h3z := hD_cramer 0 4 3 h04 hD03 hD43
    have h5z := hD_cramer 0 2 5 h02 hD05 hD25
    by_cases h1z : x 1 = 0 ∧ y 1 = 0
    · exact Or.inl (hsame_of_Q h1z.1 h1z.2 h3z.1 h3z.2 h5z.1 h5z.2)
    · have h1nz : x 1 ≠ 0 ∨ y 1 ≠ 0 := not_and_or.mp h1z
      refine Or.inr ⟨0, plucker_E8_coll_step a b x y ha_Q hb_Q h67 0 2 4 (by decide) (by decide) (by decide) (by simp) (by simp)
        (fun k hk hne => by rcases hk with rfl|rfl|rfl; exact absurd rfl hne; exact h3z; exact h5z)
        h1nz h24 hD21 hD41 (Or.inl h02) hD02 hD04 hD24⟩
  · have h1z := hD_cramer 2 4 1 h24 hD21 hD41
    have h3z := hD_cramer 0 4 3 h04 hD03 hD43
    have h5z := hD_cramer 0 2 5 h02 hD05 hD25
    exact Or.inl (hsame_of_Q h1z.1 h1z.2 h3z.1 h3z.2 h5z.1 h5z.2)

/-- **Uniform `p = 0` Collision Cubic-Rigidity Lemma (ALL `n ≥ 4`!):**
For `q ∈ {CInf, C1, CInf + C1}`, if `u₀ = aff_u + C0`, `v₀ = aff_v + q`, `x₀ = u₀ + m₁`,
`y₀ = v₀ + C0' + m₂` (`m₁, m₂` affine) satisfy `u₀ * v₀ + x₀ * y₀ ∈ polySubspace (n + n) 2`,
then:
1. `m₁ * mulQuadMask n n q = s • mulQuadMask n n q` for some scalar `s : ZMod 2` (in particular
   `m₁(x) + m₁(0)` vanishes on `ker(polarForm q)`!), AND
2. `aff_u + m₁ = α • a₀ + β • b₀ + const` (so `u₀ + m₁ = (a₀ + β)(b₀ + α) + const`)! -/
private theorem collision_p0_rigidity {n : ℕ} (hn : 4 ≤ n)
    {cInf c1 : ZMod 2} (hne : cInf ≠ 0 ∨ c1 ≠ 0)
    {aff_u aff_v m₁ m₂ : Z2Fun (n + n)}
    (hau : aff_u ∈ affineSubspace (n + n)) (hav : aff_v ∈ affineSubspace (n + n))
    (hm₁ : m₁ ∈ affineSubspace (n + n)) (hm₂ : m₂ ∈ affineSubspace (n + n))
    (hdeg2 : (aff_u + mulQuadMask n n (maskE8 n n 0)) *
               (aff_v + mulQuadMask n n (cInf • maskE8 n n 2 + c1 • maskE8 n n 4)) +
             (aff_u + mulQuadMask n n (maskE8 n n 0) + m₁) *
               (aff_v + mulQuadMask n n (cInf • maskE8 n n 2 + c1 • maskE8 n n 4) +
                mulQuadMask n n (maskE8 n n 1) + m₂) ∈ polySubspace (n + n) 2) :
    (∃ s : ZMod 2, m₁ * mulQuadMask n n (cInf • maskE8 n n 2 + c1 • maskE8 n n 4) =
        s • mulQuadMask n n (cInf • maskE8 n n 2 + c1 • maskE8 n n 4)) ∧
    (∃ α β γ : ZMod 2,
      aff_u + m₁ = α • (fun x => x (Fin.castAdd n ⟨0, by omega⟩)) +
                   β • (fun x => x (Fin.natAdd n ⟨0, by omega⟩)) + (fun _ => γ)) ∧
    (∀ z : Fin (n + n) → ZMod 2,
      z (Fin.castAdd n ⟨n - 1, by omega⟩) = 0 → z (Fin.natAdd n ⟨n - 1, by omega⟩) = 0 →
      (∑ i : Fin n, z (Fin.castAdd n i)) = 0 → (∑ j : Fin n, z (Fin.natAdd n j)) = 0 →
      m₁ z + m₁ 0 = 0) := by
  set C0 := mulQuadMask n n (maskE8 n n 0)
  set C0' := mulQuadMask n n (maskE8 n n 1)
  set mq := cInf • maskE8 n n 2 + c1 • maskE8 n n 4
  set Q := mulQuadMask n n mq
  let a0f : Z2Fun (n + n) := fun x => x (Fin.castAdd n ⟨0, by omega⟩)
  let b0f : Z2Fun (n + n) := fun x => x (Fin.natAdd n ⟨0, by omega⟩)
  let L' : Z2Fun (n + n) := aff_u + m₁ + a0f + b0f + (fun _ => 1)
  have hL'_aff : L' ∈ affineSubspace (n + n) :=
    (affineSubspace _).add_mem ((affineSubspace _).add_mem ((affineSubspace _).add_mem
      ((affineSubspace _).add_mem hau hm₁) (coord_mem_affineSubspace _)) (coord_mem_affineSubspace _))
      (const_mem_affineSubspace 1)
  -- `C0 * C0' = (a0f + b0f + 1) * C0'` (already proved in `wedge22_maskE8_intra_eq_zero`)!
  have hC0_C0' : C0 * C0' = (a0f + b0f + fun _ => 1) * C0' := by
    funext x
    have h0 : C0 x = a0f x * b0f x := by
      change mulQuadMask n n (maskE8 n n 0) x = _
      rw [mulQuadMask_maskE8_eq_Q16 (by omega) (by omega) 0 x]
      simp [Q16Basis, π16, placeForm, a0f, b0f, show 0 < n by omega]
    have h1 : C0' x = a0f x * x (Fin.natAdd n ⟨1, by omega⟩) + x (Fin.castAdd n ⟨1, by omega⟩) * b0f x := by
      change mulQuadMask n n (maskE8 n n 1) x = _
      rw [mulQuadMask_maskE8_eq_Q16 (by omega) (by omega) 1 x]
      simp [Q16Basis, π16, placeForm, a0f, b0f, show 0 < n by omega, show 1 < n by omega]
    simp only [Pi.mul_apply, Pi.add_apply, h0, h1]
    set a0 := a0f x; set b0 := b0f x
    set a1 := x (Fin.castAdd n ⟨1, by omega⟩); set b1 := x (Fin.natAdd n ⟨1, by omega⟩)
    have ha0 := z2_mul_self a0; have hb0 := z2_mul_self b0
    have h21 := z2_add_self (a0 * b1); have h22 := z2_add_self (a1 * b0)
    calc (a0 * b0) * (a0 * b1 + a1 * b0)
        = (a0 * a0) * (b0 * b1) + a0 * a1 * (b0 * b0) := by ring
      _ = a0 * (b0 * b1) + a0 * a1 * b0 + (a0 * b1 + a0 * b1) + (a1 * b0 + a1 * b0) := by
          rw [ha0, hb0, h21, h22, add_zero, add_zero]
      _ = (a0 * a0) * b1 + a0 * a1 * b0 + a0 * (b0 * b1) + a1 * (b0 * b0) + a0 * b1 + a1 * b0 := by
          rw [ha0, hb0]; ring
      _ = (a0 + b0 + 1) * (a0 * b1 + a1 * b0) := by ring
  -- Hence `L' * C0' + m₂ * C0 + m₁ * Q ∈ polySubspace (n + n) 2`!
  have hcub2 : L' * C0' + m₂ * C0 + m₁ * Q ∈ polySubspace (n + n) 2 := by
    have heq : L' * C0' + m₂ * C0 + m₁ * Q =
        ((aff_u + C0) * (aff_v + Q) + (aff_u + C0 + m₁) * (aff_v + Q + C0' + m₂)) +
        ((aff_u + m₁) * m₂ + m₁ * aff_v) := by
      have h1 : (aff_u + C0) * (aff_v + Q) + (aff_u + C0 + m₁) * (aff_v + Q + C0' + m₂) =
          (aff_u + C0 + m₁) * (C0' + m₂) + m₁ * (aff_v + Q) := by
        funext x; simp only [Pi.add_apply, Pi.mul_apply]
        have h2 := z2_add_self ((aff_u x + C0 x) * (aff_v x + Q x))
        calc (aff_u x + C0 x) * (aff_v x + Q x) + (aff_u x + C0 x + m₁ x) * (aff_v x + Q x + C0' x + m₂ x)
            = ((aff_u x + C0 x) * (aff_v x + Q x) + (aff_u x + C0 x) * (aff_v x + Q x)) +
              (aff_u x + C0 x + m₁ x) * (C0' x + m₂ x) + m₁ x * (aff_v x + Q x) := by ring
          _ = (aff_u x + C0 x + m₁ x) * (C0' x + m₂ x) + m₁ x * (aff_v x + Q x) := by rw [h2, zero_add]
      rw [h1]
      funext x
      have hc := congrFun hC0_C0' x
      simp only [Pi.add_apply, Pi.mul_apply, L'] at hc ⊢
      have hz1 := z2_add_self ((aff_u x + m₁ x) * m₂ x)
      have hz2 := z2_add_self (m₁ x * aff_v x)
      calc (aff_u x + m₁ x + a0f x + b0f x + 1) * C0' x + m₂ x * C0 x + m₁ x * Q x
          = (aff_u x + m₁ x) * C0' x + (a0f x + b0f x + 1) * C0' x + m₂ x * C0 x + m₁ x * Q x := by ring
        _ = (aff_u x + m₁ x) * C0' x + C0 x * C0' x + m₂ x * C0 x + m₁ x * Q x := by rw [← hc]
        _ = (aff_u x + m₁ x) * C0' x + C0 x * C0' x + m₂ x * C0 x + m₁ x * Q x +
            ((aff_u x + m₁ x) * m₂ x + (aff_u x + m₁ x) * m₂ x) + (m₁ x * aff_v x + m₁ x * aff_v x) := by
            rw [hz1, hz2, add_zero, add_zero]
        _ = (aff_u x + C0 x + m₁ x) * (C0' x + m₂ x) + m₁ x * (aff_v x + Q x) +
            ((aff_u x + m₁ x) * m₂ x + m₁ x * aff_v x) := by ring
    rw [heq]
    exact (polySubspace _ 2).add_mem hdeg2
      ((polySubspace _ 2).add_mem (mul_mem_polySubspace ((affineSubspace _).add_mem hau hm₁) hm₂)
        (mul_mem_polySubspace hm₁ hav))
  -- Therefore the sum of `wedge12` terms vanishes on ALL `(x₁, x₂, x₃)`!
  have hw12_zero : ∀ x₁ x₂ x₃ : Fin (n + n) → ZMod 2,
      wedge12 (fun z => L' z + L' 0) (polarForm C0') x₁ x₂ x₃ +
      wedge12 (fun z => m₂ z + m₂ 0) (polarForm C0) x₁ x₂ x₃ +
      wedge12 (fun z => m₁ z + m₁ 0) (polarForm Q) x₁ x₂ x₃ = 0 := fun x₁ x₂ x₃ => by
    have h0 : dDeriv x₁ (dDeriv x₂ (dDeriv x₃ (L' * C0' + m₂ * C0 + m₁ * Q))) = 0 :=
      dDeriv_zero_of_polySubspace_zero x₁ (dDeriv_mem_polySubspace x₂ (dDeriv_mem_polySubspace x₃ hcub2))
    rw [dDeriv_add, dDeriv_add, dDeriv_add, dDeriv_add, dDeriv_add, dDeriv_add,
      dDeriv3_affine_mul_quad hL'_aff (mulQuadMask_mem_polySubspace n n _),
      dDeriv3_affine_mul_quad hm₂ (mulQuadMask_mem_polySubspace n n _),
      dDeriv3_affine_mul_quad hm₁ (mulQuadMask_mem_polySubspace n n _)] at h0
    exact congrFun h0 0
  -- Quick polarForm evaluators for `C0`, `C0'`, `Q`!
  have hB0 : ∀ u v, polarForm C0 u v = a0f u * b0f v + b0f u * a0f v := fun u v => by
    change polarForm (mulQuadMask n n (maskE8 n n 0)) u v = _
    rw [polarForm_mulQuadMask]
    have hterm : ∀ i : Fin n, (∑ j : Fin n, hankelMat n n (maskE8 n n 0) i j *
        (u (Fin.castAdd n i) * v (Fin.natAdd n j) + u (Fin.natAdd n j) * v (Fin.castAdd n i))) =
        if i = ⟨0, by omega⟩ then a0f u * b0f v + b0f u * a0f v else 0 := fun i => by
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi
        have hj : ∀ j : Fin n, hankelMat n n (maskE8 n n 0) ⟨0, by omega⟩ j *
            (u (Fin.castAdd n ⟨0, by omega⟩) * v (Fin.natAdd n j) + u (Fin.natAdd n j) * v (Fin.castAdd n ⟨0, by omega⟩)) =
            if j = ⟨0, by omega⟩ then a0f u * b0f v + b0f u * a0f v else 0 := fun j => by
          by_cases h : j = ⟨0, by omega⟩
          · subst h; simp [hankelMat, maskE8, a0f, b0f]
          · have hne : j.val ≠ 0 := fun hh => h (Fin.ext hh)
            simp [hankelMat, maskE8, h, hne]
        simp_rw [hj]; simp
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [hankelMat, maskE8, hi0]
    simp_rw [hterm]; simp
  have hB0' : ∀ u v, polarForm C0' u v =
      (a0f u * v (Fin.natAdd n ⟨1, by omega⟩) + u (Fin.natAdd n ⟨1, by omega⟩) * a0f v) +
      (u (Fin.castAdd n ⟨1, by omega⟩) * b0f v + b0f u * v (Fin.castAdd n ⟨1, by omega⟩)) := fun u v => by
    change polarForm (mulQuadMask n n (maskE8 n n 1)) u v = _
    rw [polarForm_mulQuadMask]
    have hterm : ∀ i : Fin n, (∑ j : Fin n, hankelMat n n (maskE8 n n 1) i j *
        (u (Fin.castAdd n i) * v (Fin.natAdd n j) + u (Fin.natAdd n j) * v (Fin.castAdd n i))) =
        if i = ⟨0, by omega⟩ then a0f u * v (Fin.natAdd n ⟨1, by omega⟩) + u (Fin.natAdd n ⟨1, by omega⟩) * a0f v
        else if i = ⟨1, by omega⟩ then u (Fin.castAdd n ⟨1, by omega⟩) * b0f v + b0f u * v (Fin.castAdd n ⟨1, by omega⟩)
        else 0 := fun i => by
      by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0
        have hj : ∀ j : Fin n, hankelMat n n (maskE8 n n 1) ⟨0, by omega⟩ j *
            (u (Fin.castAdd n ⟨0, by omega⟩) * v (Fin.natAdd n j) + u (Fin.natAdd n j) * v (Fin.castAdd n ⟨0, by omega⟩)) =
            if j = ⟨1, by omega⟩ then a0f u * v (Fin.natAdd n ⟨1, by omega⟩) + u (Fin.natAdd n ⟨1, by omega⟩) * a0f v else 0 := fun j => by
          by_cases h : j = ⟨1, by omega⟩
          · subst h; simp [hankelMat, maskE8, a0f]
          · have hne : j.val ≠ 1 := fun hh => h (Fin.ext hh)
            simp [hankelMat, maskE8, h, hne]
        simp_rw [hj]; simp
      · by_cases hi1 : i = ⟨1, by omega⟩
        · subst hi1
          have hj : ∀ j : Fin n, hankelMat n n (maskE8 n n 1) ⟨1, by omega⟩ j *
              (u (Fin.castAdd n ⟨1, by omega⟩) * v (Fin.natAdd n j) + u (Fin.natAdd n j) * v (Fin.castAdd n ⟨1, by omega⟩)) =
              if j = ⟨0, by omega⟩ then u (Fin.castAdd n ⟨1, by omega⟩) * b0f v + b0f u * v (Fin.castAdd n ⟨1, by omega⟩) else 0 := fun j => by
            by_cases h : j = ⟨0, by omega⟩
            · subst h; simp [hankelMat, maskE8, b0f]
            · have hj0 : j.val ≠ 0 := fun hh => h (Fin.ext hh)
              simp [hankelMat, maskE8, h, hj0]
          simp_rw [hj]; simp [hi0]
        · simp only [hi0, hi1, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : i.val + j.val ≠ 1 := by
            have h0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
            have h1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
            omega
          simp [hankelMat, maskE8, hne]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_ite]
    simp [Finset.filter_eq', Finset.filter_ne']
  have hBQ : ∀ u v, polarForm Q u v =
      cInf * (u (Fin.castAdd n ⟨n - 1, by omega⟩) * v (Fin.natAdd n ⟨n - 1, by omega⟩) +
              u (Fin.natAdd n ⟨n - 1, by omega⟩) * v (Fin.castAdd n ⟨n - 1, by omega⟩)) +
      c1 * ((∑ i : Fin n, u (Fin.castAdd n i)) * (∑ j : Fin n, v (Fin.natAdd n j)) +
            (∑ j : Fin n, u (Fin.natAdd n j)) * (∑ i : Fin n, v (Fin.castAdd n i))) := fun u v => by
    change polarForm (mulQuadMaskLM n n (cInf • maskE8 n n 2 + c1 • maskE8 n n 4)) u v = _
    rw [map_add, map_smul, map_smul, polarForm_add, polarForm_smul, polarForm_smul]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    congr 1
    · congr 1
      change polarForm (mulQuadMask n n (maskE8 n n 2)) u v = _
      rw [polarForm_mulQuadMask]
      have hterm : ∀ i : Fin n, (∑ j : Fin n, hankelMat n n (maskE8 n n 2) i j *
          (u (Fin.castAdd n i) * v (Fin.natAdd n j) + u (Fin.natAdd n j) * v (Fin.castAdd n i))) =
          if i = ⟨n - 1, by omega⟩ then
            u (Fin.castAdd n ⟨n - 1, by omega⟩) * v (Fin.natAdd n ⟨n - 1, by omega⟩) +
            u (Fin.natAdd n ⟨n - 1, by omega⟩) * v (Fin.castAdd n ⟨n - 1, by omega⟩)
          else 0 := fun i => by
        by_cases hi : i = ⟨n - 1, by omega⟩
        · subst hi
          have hj : ∀ j : Fin n, hankelMat n n (maskE8 n n 2) ⟨n - 1, by omega⟩ j *
              (u (Fin.castAdd n ⟨n - 1, by omega⟩) * v (Fin.natAdd n j) +
               u (Fin.natAdd n j) * v (Fin.castAdd n ⟨n - 1, by omega⟩)) =
              if j = ⟨n - 1, by omega⟩ then
                u (Fin.castAdd n ⟨n - 1, by omega⟩) * v (Fin.natAdd n ⟨n - 1, by omega⟩) +
                u (Fin.natAdd n ⟨n - 1, by omega⟩) * v (Fin.castAdd n ⟨n - 1, by omega⟩)
              else 0 := fun j => by
            by_cases h : j = ⟨n - 1, by omega⟩
            · subst h; simp [hankelMat, maskE8, show n - 1 + (n - 1) = n + n - 2 by omega]
            · have hne : n - 1 + j.val ≠ n + n - 2 := by
                have := j.isLt; have : j.val ≠ n - 1 := fun hh => h (Fin.ext hh); omega
              simp [hankelMat, maskE8, h, hne]
          simp_rw [hj]; simp
        · simp only [hi, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : i.val + j.val ≠ n + n - 2 := by
            have := i.isLt; have := j.isLt; have : i.val ≠ n - 1 := fun hh => hi (Fin.ext hh); omega
          simp [hankelMat, maskE8, hne]
      simp_rw [hterm]; simp
    · congr 1
      change polarForm (mulQuadMask n n (maskE8 n n 4)) u v = _
      rw [polarForm_mulQuadMask]
      have hm4 : ∀ k, maskE8 n n 4 k = 1 := fun _ => rfl
      simp only [hankelMat, hm4, one_mul, Finset.sum_add_distrib]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
  -- Step 1: On `x₁, x₂ ∈ {e_{a_i}, e_{b_j} : i, j ≥ 2}`, `polarForm C0` and `polarForm C0'` VANISH identically!
  have hkill00' : ∀ (x₁ x₂ z : Fin (n + n) → ZMod 2),
      x₁ (Fin.castAdd n ⟨0, by omega⟩) = 0 → x₁ (Fin.castAdd n ⟨1, by omega⟩) = 0 →
      x₁ (Fin.natAdd n ⟨0, by omega⟩) = 0 → x₁ (Fin.natAdd n ⟨1, by omega⟩) = 0 →
      x₂ (Fin.castAdd n ⟨0, by omega⟩) = 0 → x₂ (Fin.castAdd n ⟨1, by omega⟩) = 0 →
      x₂ (Fin.natAdd n ⟨0, by omega⟩) = 0 → x₂ (Fin.natAdd n ⟨1, by omega⟩) = 0 →
      wedge12 (fun w => m₁ w + m₁ 0) (polarForm Q) x₁ x₂ z = 0 := fun x₁ x₂ z ha1 ha1' hb1 hb1' ha2 ha2' hb2 hb2' => by
    have h := hw12_zero x₁ x₂ z
    have h1 : wedge12 (fun w => L' w + L' 0) (polarForm C0') x₁ x₂ z = 0 := by
      unfold wedge12
      simp only [hB0', a0f, b0f, ha1, ha1', hb1, hb1', ha2, ha2', hb2, hb2', mul_zero, zero_mul, add_zero]
    have h2 : wedge12 (fun w => m₂ w + m₂ 0) (polarForm C0) x₁ x₂ z = 0 := by
      unfold wedge12
      simp only [hB0, a0f, b0f, ha1, hb1, ha2, hb2, mul_zero, zero_mul, add_zero]
    rw [h1, h2, zero_add, zero_add] at h; exact h
  -- Extract `m₁` linear functional `ℓ₁ z := m₁ z + m₁ 0`!
  rcases (mem_affineSubspace_iff m₁).mp hm₁ with ⟨cm₁, wm₁, hm₁_eq⟩
  let ℓ₁ : (Fin (n + n) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun z => ∑ idx : Fin (n + n), wm₁ idx * z idx
      map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r u => by simp [Finset.mul_sum, mul_left_comm] }
  have hℓ₁_eq : ∀ z, m₁ z + m₁ 0 = ℓ₁ z := fun z => by
    rw [hm₁_eq]; simp [ℓ₁, add_comm cm₁, add_assoc, z2_add_self]
  -- Evaluate `hkill00'` on `q ∈ {CInf, C1, CInf + C1}` to prove `m₁ * Q = s • Q` AND `ℓ₁` vanishes on `ker(CInf) ∩ ker(C1)`!
  have hm₁_Q : (∃ s : ZMod 2, m₁ * Q = s • Q) ∧
      (∀ z : Fin (n + n) → ZMod 2,
        z (Fin.castAdd n ⟨n - 1, by omega⟩) = 0 → z (Fin.natAdd n ⟨n - 1, by omega⟩) = 0 →
        (∑ i : Fin n, z (Fin.castAdd n i)) = 0 → (∑ j : Fin n, z (Fin.natAdd n j)) = 0 →
        ℓ₁ z = 0) := by
    let e_a2 : Fin (n + n) → ZMod 2 := Pi.single (Fin.castAdd n ⟨2, by omega⟩) 1
    let e_b2 : Fin (n + n) → ZMod 2 := Pi.single (Fin.natAdd n ⟨2, by omega⟩) 1
    let e_an : Fin (n + n) → ZMod 2 := Pi.single (Fin.castAdd n ⟨n - 1, by omega⟩) 1
    let e_bn : Fin (n + n) → ZMod 2 := Pi.single (Fin.natAdd n ⟨n - 1, by omega⟩) 1
    have hne_idx : ∀ (p q : Fin (n + n)), p.val ≠ q.val → (Pi.single p (1 : ZMod 2) : Fin (n + n) → ZMod 2) q = 0 :=
      fun p q h => Pi.single_eq_of_ne (fun he => h (congrArg Fin.val he).symm) 1
    have hsum_single_cast : ∀ (i₀ : Fin n),
        (∑ i : Fin n, (Pi.single (Fin.castAdd n i₀) (1 : ZMod 2) : Fin (n + n) → ZMod 2) (Fin.castAdd n i)) = 1 ∧
        (∑ j : Fin n, (Pi.single (Fin.castAdd n i₀) (1 : ZMod 2) : Fin (n + n) → ZMod 2) (Fin.natAdd n j)) = 0 := fun i₀ => by
      constructor
      · have ht : ∀ i : Fin n, (Pi.single (Fin.castAdd n i₀) (1 : ZMod 2) : Fin (n + n) → ZMod 2) (Fin.castAdd n i) =
            if i = i₀ then 1 else 0 := fun i => by
          by_cases h : i = i₀
          · subst h; simp
          · simp only [h, ↓reduceIte]; exact hne_idx (Fin.castAdd n i₀) (Fin.castAdd n i) (by simp only [Fin.val_castAdd]; intro he; exact h (Fin.ext he.symm))
        simp_rw [ht]; simp
      · refine Finset.sum_eq_zero fun j _ => hne_idx (Fin.castAdd n i₀) (Fin.natAdd n j) (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
    have hsum_single_nat : ∀ (j₀ : Fin n),
        (∑ i : Fin n, (Pi.single (Fin.natAdd n j₀) (1 : ZMod 2) : Fin (n + n) → ZMod 2) (Fin.castAdd n i)) = 0 ∧
        (∑ j : Fin n, (Pi.single (Fin.natAdd n j₀) (1 : ZMod 2) : Fin (n + n) → ZMod 2) (Fin.natAdd n j)) = 1 := fun j₀ => by
      constructor
      · refine Finset.sum_eq_zero fun i _ => hne_idx (Fin.natAdd n j₀) (Fin.castAdd n i) (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
      · have ht : ∀ j : Fin n, (Pi.single (Fin.natAdd n j₀) (1 : ZMod 2) : Fin (n + n) → ZMod 2) (Fin.natAdd n j) =
            if j = j₀ then 1 else 0 := fun j => by
          by_cases h : j = j₀
          · subst h; simp
          · simp only [h, ↓reduceIte]; exact hne_idx (Fin.natAdd n j₀) (Fin.natAdd n j) (by simp only [Fin.val_natAdd]; intro he; exact h (Fin.ext (by omega)))
        simp_rw [ht]; simp
    rcases z2_eq_zero_or_one cInf with rfl | rfl <;> rcases z2_eq_zero_or_one c1 with rfl | rfl
    · rcases hne with h | h <;> exact absurd rfl h
    · -- `q = C1`: `ℓ₁ z = 0` whenever `∑ a_i = 0 ∧ ∑ b_j = 0`!
      have hℓ_ker : ∀ z : Fin (n + n) → ZMod 2,
          (∑ i : Fin n, z (Fin.castAdd n i)) = 0 → (∑ j : Fin n, z (Fin.natAdd n j)) = 0 → ℓ₁ z = 0 := fun z hza hzb => by
        have hk := hkill00' e_a2 e_b2 z
          (hne_idx _ _ (by simp only [Fin.val_castAdd]; omega)) (hne_idx _ _ (by simp only [Fin.val_castAdd]; omega))
          (hne_idx _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)) (hne_idx _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega))
          (hne_idx _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)) (hne_idx _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega))
          (hne_idx _ _ (by simp only [Fin.val_natAdd]; omega)) (hne_idx _ _ (by simp only [Fin.val_natAdd]; omega))
        unfold wedge12 at hk
        simp only [hℓ₁_eq, hBQ, zero_mul, zero_add, e_a2, e_b2,
          (hsum_single_cast ⟨2, by omega⟩).1, (hsum_single_cast ⟨2, by omega⟩).2,
          (hsum_single_nat ⟨2, by omega⟩).1, (hsum_single_nat ⟨2, by omega⟩).2,
          hza, hzb, mul_zero, add_zero, mul_one] at hk
        exact hk
      have hm₁_form : ∀ x, m₁ x = cm₁ + ℓ₁ e_a2 * (∑ i : Fin n, x (Fin.castAdd n i)) +
          ℓ₁ e_b2 * (∑ j : Fin n, x (Fin.natAdd n j)) := fun x => by
        let z := x + (∑ i : Fin n, x (Fin.castAdd n i)) • e_a2 + (∑ j : Fin n, x (Fin.natAdd n j)) • e_b2
        have hza : (∑ i : Fin n, z (Fin.castAdd n i)) = 0 := by
          simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
            e_a2, e_b2, (hsum_single_cast ⟨2, by omega⟩).1, (hsum_single_nat ⟨2, by omega⟩).1,
            mul_one, mul_zero, add_zero, z2_add_self]
        have hzb : (∑ j : Fin n, z (Fin.natAdd n j)) = 0 := by
          simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
            e_a2, e_b2, (hsum_single_cast ⟨2, by omega⟩).2, (hsum_single_nat ⟨2, by omega⟩).2,
            mul_one, mul_zero, add_zero, z2_add_self]
        have hz0 := hℓ_ker z hza hzb
        simp only [z, map_add, map_smul, smul_eq_mul] at hz0
        have hℓx : ℓ₁ x = ℓ₁ e_a2 * (∑ i : Fin n, x (Fin.castAdd n i)) + ℓ₁ e_b2 * (∑ j : Fin n, x (Fin.natAdd n j)) := by
          have := z2_eq_of_add_eq_zero (by simpa [add_assoc] using hz0)
          simpa [mul_comm] using this
        rw [hm₁_eq]; change cm₁ + ℓ₁ x = _; rw [hℓx]; ring
      refine ⟨⟨cm₁ + ℓ₁ e_a2 + ℓ₁ e_b2, funext fun x => ?_⟩, fun z _ _ ha hb => hℓ_ker z ha hb⟩
      have hQ_val : Q x = (∑ i : Fin n, x (Fin.castAdd n i)) * (∑ j : Fin n, x (Fin.natAdd n j)) := by
        have h1 : mq = maskE8 n n 4 := by simp [mq]
        change mulQuadMask n n mq x = _; rw [h1, mulQuadMask_maskE8_eq_Q16 (by omega) (by omega) 4 x]
        simp [Q16Basis, π16, placeForm]
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hm₁_form x, hQ_val]
      set sa := ∑ i : Fin n, x (Fin.castAdd n i); set sb := ∑ j : Fin n, x (Fin.natAdd n j)
      have hsa := z2_mul_self sa; have hsb := z2_mul_self sb
      calc (cm₁ + ℓ₁ e_a2 * sa + ℓ₁ e_b2 * sb) * (sa * sb)
          = cm₁ * (sa * sb) + ℓ₁ e_a2 * (sa * sa) * sb + ℓ₁ e_b2 * sa * (sb * sb) := by ring
        _ = (cm₁ + ℓ₁ e_a2 + ℓ₁ e_b2) * (sa * sb) := by rw [hsa, hsb]; ring
    · -- `q = CInf`: `ℓ₁ z = 0` whenever `z (a_{n-1}) = 0 ∧ z (b_{n-1}) = 0`!
      have hℓ_ker : ∀ z : Fin (n + n) → ZMod 2,
          z (Fin.castAdd n ⟨n - 1, by omega⟩) = 0 → z (Fin.natAdd n ⟨n - 1, by omega⟩) = 0 → ℓ₁ z = 0 := fun z hza hzb => by
        have hk := hkill00' e_an e_bn z
          (hne_idx _ _ (by simp; omega)) (hne_idx _ _ (by simp; omega)) (hne_idx _ _ (by simp; omega)) (hne_idx _ _ (by simp; omega))
          (hne_idx _ _ (by simp; omega)) (hne_idx _ _ (by simp; omega)) (hne_idx _ _ (by simp; omega)) (hne_idx _ _ (by simp; omega))
        unfold wedge12 at hk
        simp only [hℓ₁_eq, hBQ, zero_mul, add_zero, e_an, e_bn,
          Pi.single_eq_same, hne_idx _ _ (show (Fin.castAdd n ⟨n - 1, by omega⟩).val ≠ (Fin.natAdd n ⟨n - 1, by omega⟩).val by simp; omega),
          hne_idx _ _ (show (Fin.natAdd n ⟨n - 1, by omega⟩).val ≠ (Fin.castAdd n ⟨n - 1, by omega⟩).val by simp; omega),
          hza, hzb, mul_zero, zero_add, mul_one] at hk
        exact hk
      have hm₁_form : ∀ x, m₁ x = cm₁ + ℓ₁ e_an * x (Fin.castAdd n ⟨n - 1, by omega⟩) +
          ℓ₁ e_bn * x (Fin.natAdd n ⟨n - 1, by omega⟩) := fun x => by
        let z := x + x (Fin.castAdd n ⟨n - 1, by omega⟩) • e_an + x (Fin.natAdd n ⟨n - 1, by omega⟩) • e_bn
        have hza : z (Fin.castAdd n ⟨n - 1, by omega⟩) = 0 := by
          simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e_an, e_bn, Pi.single_eq_same,
            hne_idx _ _ (show (Fin.natAdd n ⟨n - 1, by omega⟩).val ≠ (Fin.castAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
            mul_one, mul_zero, add_zero, z2_add_self]
        have hzb : z (Fin.natAdd n ⟨n - 1, by omega⟩) = 0 := by
          simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e_an, e_bn, Pi.single_eq_same,
            hne_idx _ _ (show (Fin.castAdd n ⟨n - 1, by omega⟩).val ≠ (Fin.natAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
            mul_one, mul_zero, add_zero, z2_add_self]
        have hz0 := hℓ_ker z hza hzb
        simp only [z, map_add, map_smul, smul_eq_mul] at hz0
        have hℓx : ℓ₁ x = ℓ₁ e_an * x (Fin.castAdd n ⟨n - 1, by omega⟩) + ℓ₁ e_bn * x (Fin.natAdd n ⟨n - 1, by omega⟩) := by
          have := z2_eq_of_add_eq_zero (by simpa [add_assoc] using hz0)
          simpa [mul_comm] using this
        rw [hm₁_eq]; change cm₁ + ℓ₁ x = _; rw [hℓx]; ring
      refine ⟨⟨cm₁ + ℓ₁ e_an + ℓ₁ e_bn, funext fun x => ?_⟩, fun z ha hb _ _ => hℓ_ker z ha hb⟩
      have hQ_val : Q x = x (Fin.castAdd n ⟨n - 1, by omega⟩) * x (Fin.natAdd n ⟨n - 1, by omega⟩) := by
        have h1 : mq = maskE8 n n 2 := by simp [mq]
        change mulQuadMask n n mq x = _; rw [h1, mulQuadMask_maskE8_eq_Q16 (by omega) (by omega) 2 x]
        simp [Q16Basis, π16, placeForm, show 0 < n by omega]
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hm₁_form x, hQ_val]
      set an := x (Fin.castAdd n ⟨n - 1, by omega⟩); set bn := x (Fin.natAdd n ⟨n - 1, by omega⟩)
      have han := z2_mul_self an; have hbn := z2_mul_self bn
      calc (cm₁ + ℓ₁ e_an * an + ℓ₁ e_bn * bn) * (an * bn)
          = cm₁ * (an * bn) + ℓ₁ e_an * (an * an) * bn + ℓ₁ e_bn * an * (bn * bn) := by ring
        _ = (cm₁ + ℓ₁ e_an + ℓ₁ e_bn) * (an * bn) := by rw [han, hbn]; ring
    · -- `q = CInf + C1`: `ℓ₁ = 0` IDENTICALLY!!
      have hℓ_ker : ∀ z : Fin (n + n) → ZMod 2,
          z (Fin.castAdd n ⟨n - 1, by omega⟩) = 0 → z (Fin.natAdd n ⟨n - 1, by omega⟩) = 0 →
          (∑ i : Fin n, z (Fin.castAdd n i)) = 0 → (∑ j : Fin n, z (Fin.natAdd n j)) = 0 →
          ℓ₁ z = 0 := fun z hzan hzbn hza hzb => by
        have hk := hkill00' e_a2 e_b2 z
          (hne_idx _ _ (by simp only [Fin.val_castAdd]; omega)) (hne_idx _ _ (by simp only [Fin.val_castAdd]; omega))
          (hne_idx _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)) (hne_idx _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega))
          (hne_idx _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)) (hne_idx _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega))
          (hne_idx _ _ (by simp only [Fin.val_natAdd]; omega)) (hne_idx _ _ (by simp only [Fin.val_natAdd]; omega))
        unfold wedge12 at hk
        simp only [hℓ₁_eq, hBQ, e_a2, e_b2,
          hne_idx _ _ (show (Fin.castAdd n ⟨2, by omega⟩).val ≠ (Fin.castAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd]; omega),
          hne_idx _ _ (show (Fin.castAdd n ⟨2, by omega⟩).val ≠ (Fin.natAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
          hne_idx _ _ (show (Fin.natAdd n ⟨2, by omega⟩).val ≠ (Fin.castAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
          hne_idx _ _ (show (Fin.natAdd n ⟨2, by omega⟩).val ≠ (Fin.natAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_natAdd]; omega),
          (hsum_single_cast ⟨2, by omega⟩).1, (hsum_single_cast ⟨2, by omega⟩).2,
          (hsum_single_nat ⟨2, by omega⟩).1, (hsum_single_nat ⟨2, by omega⟩).2,
          hzan, hzbn, hza, hzb, mul_zero, add_zero, zero_add, mul_one] at hk
        exact hk
      -- Also `ℓ₁ e_a2 = ℓ₁ e_b2 = ℓ₁ e_an = ℓ₁ e_bn = 0` from 4 test triples!
      have h_ebn : ℓ₁ e_bn = 0 := by
        have hk := hkill00' e_an e_b2 e_bn
          (hne_idx _ _ (by simp only [Fin.val_castAdd]; omega)) (hne_idx _ _ (by simp only [Fin.val_castAdd]; omega))
          (hne_idx _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)) (hne_idx _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega))
          (hne_idx _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)) (hne_idx _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega))
          (hne_idx _ _ (by simp only [Fin.val_natAdd]; omega)) (hne_idx _ _ (by simp only [Fin.val_natAdd]; omega))
        unfold wedge12 at hk
        simp only [hℓ₁_eq, hBQ, e_an, e_b2, e_bn, Pi.single_eq_same,
          hne_idx _ _ (show (Fin.castAdd n ⟨n - 1, by omega⟩).val ≠ (Fin.natAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
          hne_idx _ _ (show (Fin.natAdd n ⟨n - 1, by omega⟩).val ≠ (Fin.castAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
          hne_idx _ _ (show (Fin.natAdd n ⟨2, by omega⟩).val ≠ (Fin.castAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
          hne_idx _ _ (show (Fin.natAdd n ⟨2, by omega⟩).val ≠ (Fin.natAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_natAdd]; omega),
          (hsum_single_cast ⟨n - 1, by omega⟩).1, (hsum_single_cast ⟨n - 1, by omega⟩).2,
          (hsum_single_nat ⟨2, by omega⟩).1, (hsum_single_nat ⟨2, by omega⟩).2,
          (hsum_single_nat ⟨n - 1, by omega⟩).1, (hsum_single_nat ⟨n - 1, by omega⟩).2,
          mul_zero, add_zero, zero_add, mul_one, z2_add_self] at hk
        exact hk
      have h_ean : ℓ₁ e_an = 0 := by
        have hk := hkill00' e_bn e_a2 e_an
          (hne_idx _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)) (hne_idx _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega))
          (hne_idx _ _ (by simp only [Fin.val_natAdd]; omega)) (hne_idx _ _ (by simp only [Fin.val_natAdd]; omega))
          (hne_idx _ _ (by simp only [Fin.val_castAdd]; omega)) (hne_idx _ _ (by simp only [Fin.val_castAdd]; omega))
          (hne_idx _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)) (hne_idx _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega))
        unfold wedge12 at hk
        simp only [hℓ₁_eq, hBQ, e_an, e_a2, e_bn, Pi.single_eq_same,
          hne_idx _ _ (show (Fin.castAdd n ⟨n - 1, by omega⟩).val ≠ (Fin.natAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
          hne_idx _ _ (show (Fin.natAdd n ⟨n - 1, by omega⟩).val ≠ (Fin.castAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
          hne_idx _ _ (show (Fin.castAdd n ⟨2, by omega⟩).val ≠ (Fin.castAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd]; omega),
          hne_idx _ _ (show (Fin.castAdd n ⟨2, by omega⟩).val ≠ (Fin.natAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
          (hsum_single_cast ⟨n - 1, by omega⟩).1, (hsum_single_cast ⟨n - 1, by omega⟩).2,
          (hsum_single_cast ⟨2, by omega⟩).1, (hsum_single_cast ⟨2, by omega⟩).2,
          (hsum_single_nat ⟨n - 1, by omega⟩).1, (hsum_single_nat ⟨n - 1, by omega⟩).2,
          mul_zero, add_zero, zero_add, mul_one, z2_add_self] at hk
        exact hk
      have h_ea2 : ℓ₁ e_a2 = 0 := by
        have hk := hkill00' e_a2 e_b2 e_an
          (hne_idx _ _ (by simp only [Fin.val_castAdd]; omega)) (hne_idx _ _ (by simp only [Fin.val_castAdd]; omega))
          (hne_idx _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)) (hne_idx _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega))
          (hne_idx _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)) (hne_idx _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega))
          (hne_idx _ _ (by simp only [Fin.val_natAdd]; omega)) (hne_idx _ _ (by simp only [Fin.val_natAdd]; omega))
        unfold wedge12 at hk
        simp only [hℓ₁_eq, hBQ, e_an, e_a2, e_b2, Pi.single_eq_same, h_ean,
          hne_idx _ _ (show (Fin.castAdd n ⟨2, by omega⟩).val ≠ (Fin.castAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd]; omega),
          hne_idx _ _ (show (Fin.castAdd n ⟨2, by omega⟩).val ≠ (Fin.natAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
          hne_idx _ _ (show (Fin.natAdd n ⟨2, by omega⟩).val ≠ (Fin.castAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
          hne_idx _ _ (show (Fin.natAdd n ⟨2, by omega⟩).val ≠ (Fin.natAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_natAdd]; omega),
          hne_idx _ _ (show (Fin.castAdd n ⟨n - 1, by omega⟩).val ≠ (Fin.natAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
          (hsum_single_cast ⟨n - 1, by omega⟩).1, (hsum_single_cast ⟨n - 1, by omega⟩).2,
          (hsum_single_cast ⟨2, by omega⟩).1, (hsum_single_cast ⟨2, by omega⟩).2,
          (hsum_single_nat ⟨2, by omega⟩).1, (hsum_single_nat ⟨2, by omega⟩).2,
          mul_zero, add_zero, zero_add, mul_one] at hk
        exact hk
      have h_eb2 : ℓ₁ e_b2 = 0 := by
        have hk := hkill00' e_a2 e_b2 e_bn
          (hne_idx _ _ (by simp only [Fin.val_castAdd]; omega)) (hne_idx _ _ (by simp only [Fin.val_castAdd]; omega))
          (hne_idx _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)) (hne_idx _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega))
          (hne_idx _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)) (hne_idx _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega))
          (hne_idx _ _ (by simp only [Fin.val_natAdd]; omega)) (hne_idx _ _ (by simp only [Fin.val_natAdd]; omega))
        unfold wedge12 at hk
        simp only [hℓ₁_eq, hBQ, e_bn, e_a2, e_b2, Pi.single_eq_same, h_ebn,
          hne_idx _ _ (show (Fin.castAdd n ⟨2, by omega⟩).val ≠ (Fin.castAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd]; omega),
          hne_idx _ _ (show (Fin.castAdd n ⟨2, by omega⟩).val ≠ (Fin.natAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
          hne_idx _ _ (show (Fin.natAdd n ⟨2, by omega⟩).val ≠ (Fin.castAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
          hne_idx _ _ (show (Fin.natAdd n ⟨2, by omega⟩).val ≠ (Fin.natAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_natAdd]; omega),
          hne_idx _ _ (show (Fin.natAdd n ⟨n - 1, by omega⟩).val ≠ (Fin.castAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
          (hsum_single_nat ⟨n - 1, by omega⟩).1, (hsum_single_nat ⟨n - 1, by omega⟩).2,
          (hsum_single_cast ⟨2, by omega⟩).1, (hsum_single_cast ⟨2, by omega⟩).2,
          (hsum_single_nat ⟨2, by omega⟩).1, (hsum_single_nat ⟨2, by omega⟩).2,
          mul_zero, add_zero, zero_add, mul_one] at hk
        exact hk
      have hℓ_all0 : ∀ x, ℓ₁ x = 0 := fun x => by
        set sa := ∑ i : Fin n, x (Fin.castAdd n i)
        set sb := ∑ j : Fin n, x (Fin.natAdd n j)
        set an := x (Fin.castAdd n ⟨n - 1, by omega⟩)
        set bn := x (Fin.natAdd n ⟨n - 1, by omega⟩)
        let z := x + an • e_an + bn • e_bn + (sa + an) • e_a2 + (sb + bn) • e_b2
        have hzan : z (Fin.castAdd n ⟨n - 1, by omega⟩) = 0 := by
          simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e_an, e_bn, e_a2, e_b2, Pi.single_eq_same,
            hne_idx _ _ (show (Fin.natAdd n ⟨n - 1, by omega⟩).val ≠ (Fin.castAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
            hne_idx _ _ (show (Fin.castAdd n ⟨2, by omega⟩).val ≠ (Fin.castAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd]; omega),
            hne_idx _ _ (show (Fin.natAdd n ⟨2, by omega⟩).val ≠ (Fin.castAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
            mul_one, mul_zero, add_zero, z2_add_self, an]
        have hzbn : z (Fin.natAdd n ⟨n - 1, by omega⟩) = 0 := by
          simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e_an, e_bn, e_a2, e_b2, Pi.single_eq_same,
            hne_idx _ _ (show (Fin.castAdd n ⟨n - 1, by omega⟩).val ≠ (Fin.natAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
            hne_idx _ _ (show (Fin.castAdd n ⟨2, by omega⟩).val ≠ (Fin.natAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
            hne_idx _ _ (show (Fin.natAdd n ⟨2, by omega⟩).val ≠ (Fin.natAdd n ⟨n - 1, by omega⟩).val by simp only [Fin.val_natAdd]; omega),
            mul_one, mul_zero, add_zero, z2_add_self, bn]
        have hza : (∑ i : Fin n, z (Fin.castAdd n i)) = 0 := by
          simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
            e_an, e_bn, e_a2, e_b2,
            (hsum_single_cast ⟨n - 1, by omega⟩).1, (hsum_single_nat ⟨n - 1, by omega⟩).1,
            (hsum_single_cast ⟨2, by omega⟩).1, (hsum_single_nat ⟨2, by omega⟩).1,
            mul_one, mul_zero, add_zero]
          calc sa + an + (sa + an) = (sa + sa) + (an + an) := by ring
            _ = 0 := by rw [z2_add_self, z2_add_self, add_zero]
        have hzb : (∑ j : Fin n, z (Fin.natAdd n j)) = 0 := by
          simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
            e_an, e_bn, e_a2, e_b2,
            (hsum_single_cast ⟨n - 1, by omega⟩).2, (hsum_single_nat ⟨n - 1, by omega⟩).2,
            (hsum_single_cast ⟨2, by omega⟩).2, (hsum_single_nat ⟨2, by omega⟩).2,
            mul_one, mul_zero, add_zero]
          calc sb + bn + (sb + bn) = (sb + sb) + (bn + bn) := by ring
            _ = 0 := by rw [z2_add_self, z2_add_self, add_zero]
        have hz0 := hℓ_ker z hzan hzbn hza hzb
        simp only [z, map_add, map_smul, smul_eq_mul, h_ean, h_ebn, h_ea2, h_eb2, mul_zero, add_zero] at hz0
        exact hz0
      refine ⟨⟨cm₁, funext fun x => ?_⟩, fun z _ _ _ _ => hℓ_all0 z⟩
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hm₁_eq]
      change (cm₁ + ℓ₁ x) * Q x = _; rw [hℓ_all0 x, add_zero]
  -- Step 2: Since `m₁ * Q = s • Q ∈ polySubspace (n + n) 2`, `wedge12 (m₁) Q = 0` EVERYWHERE!
  rcases hm₁_Q with ⟨⟨sQ, hm₁_Q_eq⟩, hℓ₁_van⟩
  have hw12_00' : ∀ x₁ x₂ x₃ : Fin (n + n) → ZMod 2,
      wedge12 (fun z => L' z + L' 0) (polarForm C0') x₁ x₂ x₃ +
      wedge12 (fun z => m₂ z + m₂ 0) (polarForm C0) x₁ x₂ x₃ = 0 := fun x₁ x₂ x₃ => by
    have hq0 : wedge12 (fun z => m₁ z + m₁ 0) (polarForm Q) x₁ x₂ x₃ = 0 :=
      wedge12_eq_zero_of_mul_mem_poly2 hm₁ (mulQuadMask_mem_polySubspace n n mq)
        (hm₁_Q_eq ▸ (polySubspace _ 2).smul_mem sQ (mulQuadMask_mem_polySubspace n n mq)) x₁ x₂ x₃
    have h := hw12_zero x₁ x₂ x₃; rw [hq0, add_zero] at h; exact h
  -- Step 3: Evaluate `hw12_00'` at `(e_{a0}, e_{b1}, z)` and `(e_{b0}, e_{a1}, e_{b1})` ⇒ `L' ∈ span{1, a0, b0}`!
  let e_a0 : Fin (n + n) → ZMod 2 := Pi.single (Fin.castAdd n ⟨0, by omega⟩) 1
  let e_a1 : Fin (n + n) → ZMod 2 := Pi.single (Fin.castAdd n ⟨1, by omega⟩) 1
  let e_b0 : Fin (n + n) → ZMod 2 := Pi.single (Fin.natAdd n ⟨0, by omega⟩) 1
  let e_b1 : Fin (n + n) → ZMod 2 := Pi.single (Fin.natAdd n ⟨1, by omega⟩) 1
  have hne_idx : ∀ (p q : Fin (n + n)), p.val ≠ q.val → (Pi.single p (1 : ZMod 2) : Fin (n + n) → ZMod 2) q = 0 :=
    fun p q h => Pi.single_eq_of_ne (fun he => h (congrArg Fin.val he).symm) 1
  have hL'_zero_of : ∀ z : Fin (n + n) → ZMod 2,
      z (Fin.castAdd n ⟨0, by omega⟩) = 0 → z (Fin.natAdd n ⟨0, by omega⟩) = 0 →
      z (Fin.natAdd n ⟨1, by omega⟩) = 0 → L' z + L' 0 = 0 := fun z ha0 hb0 hb1 => by
    have h := hw12_00' e_a0 e_b1 z
    unfold wedge12 at h
    simp only [hB0', hB0, a0f, b0f, e_a0, e_b1, Pi.single_eq_same,
      hne_idx _ _ (show (Fin.castAdd n ⟨0, by omega⟩).val ≠ (Fin.castAdd n ⟨1, by omega⟩).val by simp only [Fin.val_castAdd]; omega),
      hne_idx _ _ (show (Fin.castAdd n ⟨0, by omega⟩).val ≠ (Fin.natAdd n ⟨0, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
      hne_idx _ _ (show (Fin.castAdd n ⟨0, by omega⟩).val ≠ (Fin.natAdd n ⟨1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
      hne_idx _ _ (show (Fin.natAdd n ⟨1, by omega⟩).val ≠ (Fin.castAdd n ⟨0, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
      hne_idx _ _ (show (Fin.natAdd n ⟨1, by omega⟩).val ≠ (Fin.castAdd n ⟨1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
      hne_idx _ _ (show (Fin.natAdd n ⟨1, by omega⟩).val ≠ (Fin.natAdd n ⟨0, by omega⟩).val by simp only [Fin.val_natAdd]; omega),
      ha0, hb0, hb1, mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    exact h
  have hL'_eb1 : L' e_b1 + L' 0 = 0 := by
    have h := hw12_00' e_b0 e_a1 e_b1
    unfold wedge12 at h
    simp only [hB0', hB0, a0f, b0f, e_b0, e_a1, e_b1, Pi.single_eq_same,
      hne_idx _ _ (show (Fin.natAdd n ⟨0, by omega⟩).val ≠ (Fin.castAdd n ⟨0, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
      hne_idx _ _ (show (Fin.natAdd n ⟨0, by omega⟩).val ≠ (Fin.castAdd n ⟨1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
      hne_idx _ _ (show (Fin.natAdd n ⟨0, by omega⟩).val ≠ (Fin.natAdd n ⟨1, by omega⟩).val by simp only [Fin.val_natAdd]; omega),
      hne_idx _ _ (show (Fin.castAdd n ⟨1, by omega⟩).val ≠ (Fin.castAdd n ⟨0, by omega⟩).val by simp only [Fin.val_castAdd]; omega),
      hne_idx _ _ (show (Fin.castAdd n ⟨1, by omega⟩).val ≠ (Fin.natAdd n ⟨0, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
      hne_idx _ _ (show (Fin.castAdd n ⟨1, by omega⟩).val ≠ (Fin.natAdd n ⟨1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
      hne_idx _ _ (show (Fin.natAdd n ⟨1, by omega⟩).val ≠ (Fin.castAdd n ⟨0, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
      hne_idx _ _ (show (Fin.natAdd n ⟨1, by omega⟩).val ≠ (Fin.castAdd n ⟨1, by omega⟩).val by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega),
      hne_idx _ _ (show (Fin.natAdd n ⟨1, by omega⟩).val ≠ (Fin.natAdd n ⟨0, by omega⟩).val by simp only [Fin.val_natAdd]; omega),
      mul_zero, add_zero, zero_add, mul_one] at h
    exact h
  rcases (mem_affineSubspace_iff L').mp hL'_aff with ⟨cL, wL, hL'_eq⟩
  have hwL_zero : ∀ idx : Fin (n + n),
      idx ≠ Fin.castAdd n ⟨0, by omega⟩ → idx ≠ Fin.natAdd n ⟨0, by omega⟩ → wL idx = 0 := fun idx h1 h2 => by
    by_cases hb1 : idx = Fin.natAdd n ⟨1, by omega⟩
    · subst hb1
      have h := hL'_eb1
      rw [hL'_eq] at h
      simpa [e_b1, Pi.single_apply, add_comm cL, add_assoc, z2_add_self] using h
    · have h := hL'_zero_of (Pi.single idx 1)
        (Pi.single_eq_of_ne (Ne.symm h1) 1) (Pi.single_eq_of_ne (Ne.symm h2) 1)
        (Pi.single_eq_of_ne (Ne.symm hb1) 1)
      rw [hL'_eq] at h
      simpa [Pi.single_apply, add_comm cL, add_assoc, z2_add_self] using h
  refine ⟨⟨sQ, hm₁_Q_eq⟩, ⟨wL (Fin.castAdd n ⟨0, by omega⟩) + 1, wL (Fin.natAdd n ⟨0, by omega⟩) + 1, cL + 1, ?_⟩,
    fun z h1 h2 h3 h4 => by rw [hℓ₁_eq]; exact hℓ₁_van z h1 h2 h3 h4⟩
  funext x
  have hLx : L' x = cL + wL (Fin.castAdd n ⟨0, by omega⟩) * a0f x + wL (Fin.natAdd n ⟨0, by omega⟩) * b0f x := by
    rw [hL'_eq]; dsimp only
    have hsum : (∑ idx : Fin (n + n), wL idx * x idx) =
        wL (Fin.castAdd n ⟨0, by omega⟩) * a0f x + wL (Fin.natAdd n ⟨0, by omega⟩) * b0f x := by
      have hne0 : Fin.castAdd n (⟨0, by omega⟩ : Fin n) ≠ Fin.natAdd n ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have ht : ∀ idx : Fin (n + n), wL idx * x idx =
          if idx = Fin.castAdd n ⟨0, by omega⟩ then wL (Fin.castAdd n ⟨0, by omega⟩) * a0f x
          else if idx = Fin.natAdd n ⟨0, by omega⟩ then wL (Fin.natAdd n ⟨0, by omega⟩) * b0f x
          else 0 := fun idx => by
        by_cases h1 : idx = Fin.castAdd n ⟨0, by omega⟩
        · subst h1; simp only [↓reduceIte]; rfl
        · by_cases h2 : idx = Fin.natAdd n ⟨0, by omega⟩
          · subst h2; simp only [h1, ↓reduceIte]; rfl
          · simp only [h1, h2, ↓reduceIte]; rw [hwL_zero idx h1 h2, zero_mul]
      simp_rw [ht, Finset.sum_ite]
      rw [Finset.filter_eq', Finset.filter_ne', Finset.filter_eq']
      simp only [Finset.mem_univ, Finset.mem_erase, hne0.symm, ne_eq, not_false_eq_true, and_self,
        ↓reduceIte, Finset.sum_singleton, Finset.sum_const_zero, add_zero]
    rw [hsum]; ring
  have h1 := congrFun (show aff_u + m₁ = L' + a0f + b0f + (fun _ => 1) by
    funext y; simp only [L', Pi.add_apply]
    calc aff_u y + m₁ y = aff_u y + m₁ y + (a0f y + a0f y) + (b0f y + b0f y) + (1 + 1) := by
          rw [z2_add_self, z2_add_self, z2_add_self, add_zero, add_zero, add_zero]
      _ = _ := by ring) x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hLx] at h1 ⊢
  rw [h1]; ring

private theorem polarRank_mul_affine_le_two {d : ℕ} {u v : Z2Fun d}
    (hu : u ∈ affineSubspace d) (hv : v ∈ affineSubspace d) :
    polarRank (u * v) ≤ 2 := by
  rcases sharp_quad_prod_rigidity_affine_left hu (polySubspace_mono (by omega : 1 ≤ 2) hv)
      (mul_mem_polySubspace hu hv) with h | h
  · exact h
  · rwa [polarRank_add_affine _ hv] at h

/-- **Uniform `p = 0` Collision Closure in `V_8` (ALL `n ≥ 5`):**
In the `p = 0` collision (`u₀ = aff_u + C0`, `v₀ = aff_v + q`, `x₀ = u₀ + m₁`, `y₀ = v₀ + C0' + m₂`),
`f = u₀ * v₀ + x₀ * y₀ ∈ A` ALWAYS lands in `V_8 = Vtrap A 4`! -/
private theorem collision_p0_mem_V8 {n : ℕ} (hn : 5 ≤ n)
    {cInf c1 : ZMod 2} (hne : cInf ≠ 0 ∨ c1 ≠ 0)
    {aff_u aff_v m₁ m₂ : Z2Fun (n + n)}
    (hau : aff_u ∈ affineSubspace (n + n)) (hav : aff_v ∈ affineSubspace (n + n))
    (hm₁ : m₁ ∈ affineSubspace (n + n)) (hm₂ : m₂ ∈ affineSubspace (n + n))
    (hfA : (aff_u + mulQuadMask n n (maskE8 n n 0)) *
             (aff_v + mulQuadMask n n (cInf • maskE8 n n 2 + c1 • maskE8 n n 4)) +
           (aff_u + mulQuadMask n n (maskE8 n n 0) + m₁) *
             (aff_v + mulQuadMask n n (cInf • maskE8 n n 2 + c1 • maskE8 n n 4) +
              mulQuadMask n n (maskE8 n n 1) + m₂) ∈ ambientSubspace (polyMulZ2Asym n n)) :
    (aff_u + mulQuadMask n n (maskE8 n n 0)) *
      (aff_v + mulQuadMask n n (cInf • maskE8 n n 2 + c1 • maskE8 n n 4)) +
    (aff_u + mulQuadMask n n (maskE8 n n 0) + m₁) *
      (aff_v + mulQuadMask n n (cInf • maskE8 n n 2 + c1 • maskE8 n n 4) +
       mulQuadMask n n (maskE8 n n 1) + m₂) ∈ Vtrap (ambientSubspace (polyMulZ2Asym n n)) 4 := by
  set A := ambientSubspace (polyMulZ2Asym n n)
  set C0 := mulQuadMask n n (maskE8 n n 0)
  set C0' := mulQuadMask n n (maskE8 n n 1)
  set mq := cInf • maskE8 n n 2 + c1 • maskE8 n n 4
  set Q := mulQuadMask n n mq
  set f := (aff_u + C0) * (aff_v + Q) + (aff_u + C0 + m₁) * (aff_v + Q + C0' + m₂)
  obtain ⟨⟨sQ, hm₁_Q⟩, ⟨α, β, γ, hαβγ⟩, _⟩ :=
    collision_p0_rigidity (by omega) hne hau hav hm₁ hm₂ (ambientSubspace_polyMulZ2Asym_le_poly2 n n hfA)
  -- `u₀ + m₁ = (a₀ + β)(b₀ + α) + (γ + α*β)` is CONSTANT `c4 := γ + α*β` on the codim-1 hyperplane `{a₀ = β}`!
  set c4 : ZMod 2 := γ + α * β
  -- Codim-1 hyperplane embedding `L : Fin (n + n - 1) →ₗ Fin (n + n)` setting `a₀ = β`!
  let L : (Fin (n + n - 1) → ZMod 2) →ₗ[ZMod 2] (Fin (n + n) → ZMod 2) :=
    { toFun := fun y idx => if h : idx.val = 0 then 0 else y ⟨idx.val - 1, by have := idx.isLt; omega⟩
      map_add' := fun u v => by funext idx; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun r u => by funext idx; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  have hLinj : Function.Injective L := by
    intro u v h; funext j
    have h1 := congrFun h ⟨j.val + 1, by have := j.isLt; omega⟩
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, show j.val + 1 ≠ 0 by omega, ↓reduceDIte] at h1
    exact (congrArg u (Fin.ext (by simp))).symm.trans (h1.trans (congrArg v (Fin.ext (by simp))))
  let t : Fin (n + n) → ZMod 2 := β • Pi.single (Fin.castAdd n ⟨0, by omega⟩) 1
  -- On `x = L y + t`, `a₀(x) = β`, so `(aff_u + C0 + m₁)(L y + t) = c4`!
  have hu_const : ∀ y, (aff_u + C0 + m₁) (L y + t) = c4 := fun y => by
    have ha0 : (L y + t) (Fin.castAdd n ⟨0, by omega⟩) = β := by simp [L, t]
    have hC0 : C0 (L y + t) = β * (L y + t) (Fin.natAdd n ⟨0, by omega⟩) := by
      have h0 : C0 (L y + t) = (L y + t) (Fin.castAdd n ⟨0, by omega⟩) * (L y + t) (Fin.natAdd n ⟨0, by omega⟩) := by
        change mulQuadMask n n (maskE8 n n 0) (L y + t) = _
        rw [mulQuadMask_maskE8_eq_Q16 (by omega) (by omega) 0]
        simp [Q16Basis, π16, placeForm, show 0 < n by omega]
      rw [h0, ha0]
    have hm : aff_u (L y + t) + m₁ (L y + t) =
        α * β + β * (L y + t) (Fin.natAdd n ⟨0, by omega⟩) + γ := by
      have h1 := congrFun hαβγ (L y + t)
      change aff_u (L y + t) + m₁ (L y + t) =
        α * (L y + t) (Fin.castAdd n ⟨0, by omega⟩) + β * (L y + t) (Fin.natAdd n ⟨0, by omega⟩) + γ at h1
      rwa [ha0] at h1
    change aff_u (L y + t) + C0 (L y + t) + m₁ (L y + t) = c4
    calc aff_u (L y + t) + C0 (L y + t) + m₁ (L y + t)
        = (aff_u (L y + t) + m₁ (L y + t)) + C0 (L y + t) := by ring
      _ = (α * β + β * (L y + t) (Fin.natAdd n ⟨0, by omega⟩) + γ) +
          β * (L y + t) (Fin.natAdd n ⟨0, by omega⟩) := by rw [hm, hC0]
      _ = γ + α * β + (β * (L y + t) (Fin.natAdd n ⟨0, by omega⟩) + β * (L y + t) (Fin.natAdd n ⟨0, by omega⟩)) := by ring
      _ = c4 := by rw [z2_add_self, add_zero]
  -- Hence `(f + c4 • C0' + sQ • Q)(L y + t) = c4 * m₂(L y + t) + m₁(L y + t) * aff_v(L y + t)` (polarRank ≤ 2)!
  set f' := f + c4 • C0' + sQ • Q
  have hf'_pull : (fun y => f' (L y + t)) =
      c4 • (fun y => m₂ (L y + t)) + (fun y => m₁ (L y + t)) * (fun y => aff_v (L y + t)) := by
    funext y
    have hmq := congrFun hm₁_Q (L y + t)
    have huc := hu_const y
    simp only [f', f, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hmq huc ⊢
    have hf_step : (aff_u (L y + t) + C0 (L y + t)) * (aff_v (L y + t) + Q (L y + t)) +
        (aff_u (L y + t) + C0 (L y + t) + m₁ (L y + t)) * (aff_v (L y + t) + Q (L y + t) + C0' (L y + t) + m₂ (L y + t)) =
        (aff_u (L y + t) + C0 (L y + t) + m₁ (L y + t)) * (C0' (L y + t) + m₂ (L y + t)) +
        m₁ (L y + t) * (aff_v (L y + t) + Q (L y + t)) := by
      have hz := z2_add_self ((aff_u (L y + t) + C0 (L y + t)) * (aff_v (L y + t) + Q (L y + t)))
      calc (aff_u (L y + t) + C0 (L y + t)) * (aff_v (L y + t) + Q (L y + t)) +
            (aff_u (L y + t) + C0 (L y + t) + m₁ (L y + t)) * (aff_v (L y + t) + Q (L y + t) + C0' (L y + t) + m₂ (L y + t))
          = ((aff_u (L y + t) + C0 (L y + t)) * (aff_v (L y + t) + Q (L y + t)) +
             (aff_u (L y + t) + C0 (L y + t)) * (aff_v (L y + t) + Q (L y + t))) +
            ((aff_u (L y + t) + C0 (L y + t) + m₁ (L y + t)) * (C0' (L y + t) + m₂ (L y + t)) +
             m₁ (L y + t) * (aff_v (L y + t) + Q (L y + t))) := by ring
        _ = (aff_u (L y + t) + C0 (L y + t) + m₁ (L y + t)) * (C0' (L y + t) + m₂ (L y + t)) +
            m₁ (L y + t) * (aff_v (L y + t) + Q (L y + t)) := by rw [hz, zero_add]
    rw [hf_step, huc]
    calc c4 * (C0' (L y + t) + m₂ (L y + t)) + m₁ (L y + t) * (aff_v (L y + t) + Q (L y + t)) +
          c4 * C0' (L y + t) + sQ * Q (L y + t)
        = (c4 * C0' (L y + t) + c4 * C0' (L y + t)) + (m₁ (L y + t) * Q (L y + t) + sQ * Q (L y + t)) +
          (c4 * m₂ (L y + t) + m₁ (L y + t) * aff_v (L y + t)) := by ring
      _ = c4 * m₂ (L y + t) + m₁ (L y + t) * aff_v (L y + t) := by
          rw [hmq, z2_add_self, z2_add_self, zero_add, zero_add]
  have hf'_pull_rk : polarRank (fun y => f' (L y + t)) ≤ 2 := by
    rw [hf'_pull, add_comm (c4 • _), polarRank_add_affine _ ((affineSubspace _).smul_mem c4 (comp_affine_mem_polySubspace hm₂ L t))]
    exact polarRank_mul_affine_le_two (comp_affine_mem_polySubspace hm₁ L t) (comp_affine_mem_polySubspace hav L t)
  have hf'_quad : f' ∈ polySubspace (n + n) 2 :=
    (polySubspace _ 2).add_mem ((polySubspace _ 2).add_mem (ambientSubspace_polyMulZ2Asym_le_poly2 n n hfA)
      ((polySubspace _ 2).smul_mem c4 (mulQuadMask_mem_polySubspace n n _)))
      ((polySubspace _ 2).smul_mem sQ (mulQuadMask_mem_polySubspace n n _))
  have hf'_rk4 : polarRank f' ≤ 4 := by
    have hint := polarRank_le_polarRank_comp_add_two_mul_codim (c := 1) hf'_quad L t hLinj (by omega)
    omega
  have hC0'_V8 : C0' ∈ Vtrap A 4 := by
    have hC0'_A : C0' ∈ A := by
      rw [show A = ambientSubspace (polyMulZ2Asym n n) from rfl, ambientSubspace_polyMulZ2Asym_eq]
      exact Submodule.mem_sup_right ⟨maskE8 n n 1, rfl⟩
    refine Submodule.subset_span ⟨hC0'_A, ?_⟩
    have h1 : C0' = (fun x => x (Fin.castAdd n ⟨0, by omega⟩)) * (fun x => x (Fin.natAdd n ⟨1, by omega⟩)) +
        (fun x => x (Fin.castAdd n ⟨1, by omega⟩)) * (fun x => x (Fin.natAdd n ⟨0, by omega⟩)) := by
      funext x; change mulQuadMask n n (maskE8 n n 1) x = _
      rw [mulQuadMask_maskE8_eq_Q16 (by omega) (by omega) 1 x]
      simp [Q16Basis, π16, placeForm, show 0 < n by omega, show 1 < n by omega]
    rw [h1]
    exact (polarRank_add_le _ _).trans (Nat.add_le_add
      (polarRank_mul_affine_le_two (coord_mem_affineSubspace _) (coord_mem_affineSubspace _))
      (polarRank_mul_affine_le_two (coord_mem_affineSubspace _) (coord_mem_affineSubspace _)))
  have hQ_V8 : Q ∈ Vtrap A 4 := by
    have hQ_Vstar : Q ∈ Vstar A := by
      rw [mem_Vstar_polyMulZ2Asym_iff (by omega) (by omega)]
      refine ⟨0, 0, cInf, c1, (affineSubspace _).zero_mem, ?_⟩
      have hm2 : maskE8 n n 2 = maskCInf n n := rfl
      have hm4 : maskE8 n n 4 = maskC1 n n := rfl
      simp [Q, mq, hm2, hm4]
    exact Vtrap_mono A (by omega : 2 ≤ 4) hQ_Vstar
  have hf'_V8 : f' ∈ Vtrap A 4 :=
    Submodule.subset_span ⟨A.add_mem (A.add_mem hfA (A.smul_mem c4 (Vtrap_le A 4 hC0'_V8)))
      (A.smul_mem sQ (Vtrap_le A 4 hQ_V8)), hf'_rk4⟩
  have hf_eq : f = f' + c4 • C0' + sQ • Q := by
    funext x; simp only [f', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc f x = f x + (c4 * C0' x + c4 * C0' x) + (sQ * Q x + sQ * Q x) := by
          rw [z2_add_self, z2_add_self, add_zero, add_zero]
      _ = _ := by ring
  rw [hf_eq]
  exact (Vtrap A 4).add_mem ((Vtrap A 4).add_mem hf'_V8 ((Vtrap A 4).smul_mem c4 hC0'_V8))
    ((Vtrap A 4).smul_mem sQ hQ_V8)

private theorem polyMulZ2Asym_V8_char {n : ℕ} (hn : 5 ≤ n) {h : Z2Fun (n + n)}
    (hh : h ∈ Vtrap (ambientSubspace (polyMulZ2Asym n n)) 4) :
    ∃ (aff : Z2Fun (n + n)) (c : Fin 8 → ZMod 2),
      aff ∈ affineSubspace (n + n) ∧ h = aff + mulQuadMask n n (∑ p : Fin 8, c p • maskE8 n n p) := by
  induction hh using Submodule.span_induction with
  | mem f hf =>
      rcases hf with ⟨hfA, hfrk⟩
      rw [ambientSubspace_polyMulZ2Asym_eq] at hfA
      rcases Submodule.mem_sup.mp hfA with ⟨aff, haff, _, ⟨m, rfl⟩, rfl⟩
      have hmrk : Matrix.rank (hankelMat n n m) ≤ 2 := by
        have hrk_m : polarRank (mulQuadMask n n m) ≤ 4 := by
          change polarRank (aff + mulQuadMask n n m) ≤ 4 at hfrk
          rw [add_comm aff, polarRank_add_affine _ haff] at hfrk; exact hfrk
        rw [polarRank_mulQuadMask] at hrk_m; omega
      have hm_E8 : m ∈ hankelLowRankSpan n n 2 := Submodule.subset_span hmrk
      rw [hankelLowRankSpan_two_eq_E8 (by omega) (by omega) (by omega),
        Submodule.mem_span_range_iff_exists_fun] at hm_E8
      rcases hm_E8 with ⟨c, rfl⟩
      exact ⟨aff, c, haff, rfl⟩
  | zero => exact ⟨0, 0, (affineSubspace _).zero_mem, by funext x; simp [mulQuadMask]⟩
  | add x y _ _ ihx ihy =>
      rcases ihx with ⟨ax, cx, hax, rfl⟩; rcases ihy with ⟨ay, cy, hay, rfl⟩
      refine ⟨ax + ay, cx + cy, (affineSubspace _).add_mem hax hay, ?_⟩
      funext z
      have hm : mulQuadMask n n (∑ p : Fin 8, (cx + cy) p • maskE8 n n p) =
          mulQuadMask n n (∑ p : Fin 8, cx p • maskE8 n n p) +
          mulQuadMask n n (∑ p : Fin 8, cy p • maskE8 n n p) := by
        change mulQuadMaskLM n n _ = mulQuadMaskLM n n _ + mulQuadMaskLM n n _
        rw [← map_add]
        exact congrArg (mulQuadMaskLM n n) (by funext k; simp [add_smul, Finset.sum_add_distrib])
      rw [hm]; simp only [Pi.add_apply]; ring
  | smul r x _ ihx =>
      rcases ihx with ⟨ax, cx, hax, rfl⟩
      rcases z2_eq_zero_or_one r with rfl | rfl
      · exact ⟨0, 0, (affineSubspace _).zero_mem, by funext z; simp [mulQuadMask]⟩
      · exact ⟨ax, cx, hax, by rw [one_smul]⟩

private theorem polyMulZ2Asym_typeL_ge_5 {n : ℕ} (hn : 5 ≤ n)
    {u₀ v₀ x₀ y₀ f : Z2Fun (n + n)}
    (hu₀ : u₀ ∈ Vstar (ambientSubspace (polyMulZ2Asym n n)))
    (hv₀ : v₀ ∈ Vstar (ambientSubspace (polyMulZ2Asym n n)))
    (hx₀ : x₀ ∈ Vtrap (ambientSubspace (polyMulZ2Asym n n)) 4)
    (hy₀ : y₀ ∈ Vtrap (ambientSubspace (polyMulZ2Asym n n)) 4)
    (hfA : f ∈ ambientSubspace (polyMulZ2Asym n n))
    (hg₀notA : u₀ * v₀ ∉ ambientSubspace (polyMulZ2Asym n n))
    (hTypeL_eq : u₀ * v₀ + x₀ * y₀ = f) :
    f ∈ Vtrap (ambientSubspace (polyMulZ2Asym n n)) 4 := by
  set A := ambientSubspace (polyMulZ2Asym n n)
  set V8 := Vtrap A 4
  have hQuad : A ≤ polySubspace (n + n) 2 := ambientSubspace_polyMulZ2Asym_le_poly2 n n
  have hV8_le : V8 ≤ A := Vtrap_le A 4
  have hVstar_le_V8 : Vstar A ≤ V8 := Vtrap_mono A (by omega : 2 ≤ 4)
  have hrev_A : ∀ k, (fun x => polyMulZ2Asym n n (revEquiv n x) k) ∈ A := fun k => by
    have heq : (fun x => polyMulZ2Asym n n (revEquiv n x) k) =
        fun x => polyMulZ2Asym n n x ⟨n + n - 2 - k.val, by have := k.isLt; omega⟩ :=
      funext fun x => polyMulZ2Asym_revEquiv x k
    rw [heq]; exact Submodule.mem_sup_right (Submodule.subset_span ⟨_, rfl⟩)
  have hsh_A : ∀ k, (fun x => polyMulZ2Asym n n (shiftEquiv n x) k) ∈ A :=
    polyMulZ2Asym_shiftEquiv_mem_ambient (by omega)
  rcases (mem_Vstar_polyMulZ2Asym_iff (by omega) (by omega) u₀).mp hu₀ with ⟨aff_u, a0, a2, a4, haff_u, hu₀_eq⟩
  rcases (mem_Vstar_polyMulZ2Asym_iff (by omega) (by omega) v₀).mp hv₀ with ⟨aff_v, b0, b2, b4, haff_v, hv₀_eq⟩
  rcases polyMulZ2Asym_V8_char hn hx₀ with ⟨aff_x, cx, haff_x, hx₀_eq⟩
  rcases polyMulZ2Asym_V8_char hn hy₀ with ⟨aff_y, cy, haff_y, hy₀_eq⟩
  by_cases hind : a0 * b2 + a2 * b0 = 1 ∨ a0 * b4 + a4 * b0 = 1 ∨ a2 * b4 + a4 * b2 = 1
  · -- **2-Plane Type L (`(a0, a2, a4)` and `(b0, b2, b4)` linearly independent)!**
    let ca : Fin 8 → ZMod 2 := ![a0, 0, a2, 0, a4, 0, 0, 0]
    let cb : Fin 8 → ZMod 2 := ![b0, 0, b2, 0, b4, 0, 0, 0]
    have hca_eq : a0 • maskC0 n n + a2 • maskCInf n n + a4 • maskC1 n n = ∑ p : Fin 8, ca p • maskE8 n n p := by
      funext k; rw [Fin.sum_univ_eight]; simp [ca, maskC0, maskCInf, maskC1, maskE8]
    have hcb_eq : b0 • maskC0 n n + b2 • maskCInf n n + b4 • maskC1 n n = ∑ p : Fin 8, cb p • maskE8 n n p := by
      funext k; rw [Fin.sum_univ_eight]; simp [cb, maskC0, maskCInf, maskC1, maskE8]
    have hpf_u : polarForm u₀ = polarForm (mulQuadMask n n (∑ p : Fin 8, ca p • maskE8 n n p)) := by
      rw [hu₀_eq, hca_eq, polarForm_add, (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) haff_u)).mpr haff_u, zero_add]
    have hpf_v : polarForm v₀ = polarForm (mulQuadMask n n (∑ p : Fin 8, cb p • maskE8 n n p)) := by
      rw [hv₀_eq, hcb_eq, polarForm_add, (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) haff_v)).mpr haff_v, zero_add]
    have hpf_x : polarForm x₀ = polarForm (mulQuadMask n n (∑ p : Fin 8, cx p • maskE8 n n p)) := by
      rw [hx₀_eq, polarForm_add, (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) haff_x)).mpr haff_x, zero_add]
    have hpf_y : polarForm y₀ = polarForm (mulQuadMask n n (∑ p : Fin 8, cy p • maskE8 n n p)) := by
      rw [hy₀_eq, polarForm_add, (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) haff_y)).mpr haff_y, zero_add]
    have hw_eq : ∀ z₁ z₂ z₃ z₄ : Fin (n + n) → ZMod 2,
        wedge22 (polarForm (mulQuadMask n n (∑ p : Fin 8, cx p • maskE8 n n p)))
          (polarForm (mulQuadMask n n (∑ q : Fin 8, cy q • maskE8 n n q))) z₁ z₂ z₃ z₄ =
        wedge22 (polarForm (mulQuadMask n n (∑ p : Fin 8, ca p • maskE8 n n p)))
          (polarForm (mulQuadMask n n (∑ q : Fin 8, cb q • maskE8 n n q))) z₁ z₂ z₃ z₄ := by
      intro z₁ z₂ z₃ z₄
      rw [← hpf_x, ← hpf_y, ← hpf_u, ← hpf_v]
      have h0 : dDeriv z₁ (dDeriv z₂ (dDeriv z₃ (dDeriv z₄ (u₀ * v₀ + x₀ * y₀)))) = 0 := by
        rw [hTypeL_eq]
        exact dDeriv_zero_of_polySubspace_zero z₁ (dDeriv_mem_polySubspace z₂
          (dDeriv_mem_polySubspace z₃ (dDeriv_mem_polySubspace z₄ (polySubspace_mono (by omega) (hQuad hfA)))))
      rw [dDeriv_add, dDeriv_add, dDeriv_add, dDeriv_add,
        dDeriv4_quad_mul_quad (hQuad (Vtrap_le A 2 hu₀)) (hQuad (Vtrap_le A 2 hv₀)),
        dDeriv4_quad_mul_quad (hQuad (hV8_le hx₀)) (hQuad (hV8_le hy₀))] at h0
      exact (z2_eq_of_add_eq_zero (congrFun h0 0)).symm
    have hpl := plucker_E8_coords_eq hn ca cb cx cy hw_eq
    rcases plucker_E8_classify ca cb cx cy (by simp [ca]) (by simp [cb]) hind hpl with
      ⟨s₁, s₂, t₁, t₂, hdet, hcx_eq, hcy_eq⟩ |
      ⟨p, q, ⟨hq1, hq3, hq5, hq6, hq7, hqp, hqne⟩, ⟨s₁, s₂, t₁, t₂, hsdet, hsp, hsq⟩, ⟨r₁, r₂, w₁, w₂, hrdet, hrp, hrq⟩⟩
    · -- **Subcase `Π_B = Π_A`:** `x₀ = s₁ u₀ + s₂ v₀ + m₁`, `y₀ = t₁ u₀ + t₂ v₀ + m₂`!
      let m₁ : Z2Fun (n + n) := x₀ + (s₁ • u₀ + s₂ • v₀)
      let m₂ : Z2Fun (n + n) := y₀ + (t₁ • u₀ + t₂ • v₀)
      have hm₁_aff : m₁ ∈ affineSubspace (n + n) := by
        have hq_eq : mulQuadMask n n (∑ p : Fin 8, cx p • maskE8 n n p) =
            s₁ • mulQuadMask n n (∑ p : Fin 8, ca p • maskE8 n n p) +
            s₂ • mulQuadMask n n (∑ p : Fin 8, cb p • maskE8 n n p) := by
          change mulQuadMaskLM n n _ = s₁ • mulQuadMaskLM n n _ + s₂ • mulQuadMaskLM n n _
          rw [← map_smul, ← map_smul, ← map_add]
          exact congrArg (mulQuadMaskLM n n) (by rw [hcx_eq]; funext k; simp [Finset.sum_add_distrib, Finset.smul_sum, add_smul, mul_smul])
        have heq : m₁ = aff_x + s₁ • aff_u + s₂ • aff_v := by
          funext pt; simp only [m₁, hx₀_eq, hu₀_eq, hv₀_eq, hca_eq, hcb_eq, hq_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hz1 := z2_add_self (s₁ * mulQuadMask n n (∑ p : Fin 8, ca p • maskE8 n n p) pt)
          have hz2 := z2_add_self (s₂ * mulQuadMask n n (∑ p : Fin 8, cb p • maskE8 n n p) pt)
          calc _ = aff_x pt + s₁ * aff_u pt + s₂ * aff_v pt +
                (s₁ * mulQuadMask n n (∑ p : Fin 8, ca p • maskE8 n n p) pt +
                 s₁ * mulQuadMask n n (∑ p : Fin 8, ca p • maskE8 n n p) pt) +
                (s₂ * mulQuadMask n n (∑ p : Fin 8, cb p • maskE8 n n p) pt +
                 s₂ * mulQuadMask n n (∑ p : Fin 8, cb p • maskE8 n n p) pt) := by ring
            _ = _ := by rw [hz1, hz2, add_zero, add_zero]
        rw [heq]
        exact (affineSubspace _).add_mem ((affineSubspace _).add_mem haff_x ((affineSubspace _).smul_mem s₁ haff_u))
          ((affineSubspace _).smul_mem s₂ haff_v)
      have hm₂_aff : m₂ ∈ affineSubspace (n + n) := by
        have hq_eq : mulQuadMask n n (∑ p : Fin 8, cy p • maskE8 n n p) =
            t₁ • mulQuadMask n n (∑ p : Fin 8, ca p • maskE8 n n p) +
            t₂ • mulQuadMask n n (∑ p : Fin 8, cb p • maskE8 n n p) := by
          change mulQuadMaskLM n n _ = t₁ • mulQuadMaskLM n n _ + t₂ • mulQuadMaskLM n n _
          rw [← map_smul, ← map_smul, ← map_add]
          exact congrArg (mulQuadMaskLM n n) (by rw [hcy_eq]; funext k; simp [Finset.sum_add_distrib, Finset.smul_sum, add_smul, mul_smul])
        have heq : m₂ = aff_y + t₁ • aff_u + t₂ • aff_v := by
          funext pt; simp only [m₂, hy₀_eq, hu₀_eq, hv₀_eq, hca_eq, hcb_eq, hq_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hz1 := z2_add_self (t₁ * mulQuadMask n n (∑ p : Fin 8, ca p • maskE8 n n p) pt)
          have hz2 := z2_add_self (t₂ * mulQuadMask n n (∑ p : Fin 8, cb p • maskE8 n n p) pt)
          calc _ = aff_y pt + t₁ * aff_u pt + t₂ * aff_v pt +
                (t₁ * mulQuadMask n n (∑ p : Fin 8, ca p • maskE8 n n p) pt +
                 t₁ * mulQuadMask n n (∑ p : Fin 8, ca p • maskE8 n n p) pt) +
                (t₂ * mulQuadMask n n (∑ p : Fin 8, cb p • maskE8 n n p) pt +
                 t₂ * mulQuadMask n n (∑ p : Fin 8, cb p • maskE8 n n p) pt) := by ring
            _ = _ := by rw [hz1, hz2, add_zero, add_zero]
        rw [heq]
        exact (affineSubspace _).add_mem ((affineSubspace _).add_mem haff_y ((affineSubspace _).smul_mem t₁ haff_u))
          ((affineSubspace _).smul_mem t₂ haff_v)
      set f' := f + (s₁ * t₁) • u₀ + (s₂ * t₂) • v₀
      have hf'_eq : f' = m₁ * (t₁ • u₀ + t₂ • v₀) + m₂ * (s₁ • u₀ + s₂ • v₀) + m₁ * m₂ := by
        have hgl := z2fun_gl2_mul u₀ v₀ s₁ s₂ t₁ t₂ hdet
        have hx_eq : x₀ = (s₁ • u₀ + s₂ • v₀) + m₁ := by
          funext pt; simp only [m₁, Pi.add_apply]; rw [add_comm (x₀ pt), ← add_assoc, z2_add_self, zero_add]
        have hy_eq : y₀ = (t₁ • u₀ + t₂ • v₀) + m₂ := by
          funext pt; simp only [m₂, Pi.add_apply]; rw [add_comm (y₀ pt), ← add_assoc, z2_add_self, zero_add]
        funext pt
        have hf_pt := congrFun hTypeL_eq pt
        have hgl_pt := congrFun hgl pt
        have hx_pt := congrFun hx_eq pt
        have hy_pt := congrFun hy_eq pt
        simp only [f', Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hf_pt hgl_pt hx_pt hy_pt ⊢
        rw [← hf_pt, hx_pt, hy_pt]
        calc u₀ pt * v₀ pt + ((s₁ * u₀ pt + s₂ * v₀ pt + m₁ pt) * (t₁ * u₀ pt + t₂ * v₀ pt + m₂ pt)) +
              s₁ * t₁ * u₀ pt + s₂ * t₂ * v₀ pt
            = (s₁ * u₀ pt + s₂ * v₀ pt) * (t₁ * u₀ pt + t₂ * v₀ pt) +
              (u₀ pt * v₀ pt + s₁ * t₁ * u₀ pt + s₂ * t₂ * v₀ pt) +
              (m₁ pt * (t₁ * u₀ pt + t₂ * v₀ pt) + m₂ pt * (s₁ * u₀ pt + s₂ * v₀ pt) + m₁ pt * m₂ pt) := by ring
          _ = _ := by rw [hgl_pt, z2_add_self, zero_add]
      rcases (mem_affineSubspace_iff m₁).mp hm₁_aff with ⟨cm₁, wm₁, hm₁_def⟩
      rcases (mem_affineSubspace_iff m₂).mp hm₂_aff with ⟨cm₂, wm₂, hm₂_def⟩
      let φ : (Fin (n + n) → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
        { toFun := fun x i => if i = 0 then ∑ k, wm₁ k * x k else ∑ k, wm₂ k * x k
          map_add' := fun a b => by funext i; simp only [Pi.add_apply]; split_ifs <;> simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r a => by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp [Finset.mul_sum, mul_left_comm] }
      set K := LinearMap.ker φ
      have hK_dim : Module.finrank (ZMod 2) K + 2 ≥ n + n := by
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        rw [Module.finrank_fin_fun] at hrn
        change Module.finrank (ZMod 2) (LinearMap.range φ) + Module.finrank (ZMod 2) K = n + n at hrn
        have hrg : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 2 := by
          have h := Submodule.finrank_le (LinearMap.range φ); rwa [Module.finrank_fin_fun] at h
        omega
      set dK := Module.finrank (ZMod 2) K
      let bK := Module.finBasisOfFinrankEq (ZMod 2) K rfl
      let LK : (Fin dK → ZMod 2) →ₗ[ZMod 2] (Fin (n + n) → ZMod 2) :=
        K.subtype.comp bK.equivFun.symm.toLinearMap
      have hLK_inj : Function.Injective LK :=
        Subtype.val_injective.comp bK.equivFun.symm.injective
      set f'' := f' + cm₁ • (t₁ • u₀ + t₂ • v₀) + cm₂ • (s₁ • u₀ + s₂ • v₀)
      have hf''_const : ∀ y : Fin dK → ZMod 2, f'' (LK y + 0) = cm₁ * cm₂ := fun y => by
        have hmem : LK y ∈ K := (bK.equivFun.symm y).2
        have hm1_y : m₁ (LK y) = cm₁ := by
          have h0 := congrFun hmem 0; simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Pi.zero_apply] at h0
          rw [hm₁_def]; dsimp only; rw [h0, add_zero]
        have hm2_y : m₂ (LK y) = cm₂ := by
          have h1 := congrFun hmem 1; simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Pi.zero_apply] at h1
          rw [hm₂_def]; dsimp only; rw [h1, add_zero]
        rw [add_zero]
        have hf'y := congrFun hf'_eq (LK y)
        simp only [f'', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply] at hf'y ⊢
        rw [hf'y, hm1_y, hm2_y]
        calc cm₁ * (t₁ * u₀ (LK y) + t₂ * v₀ (LK y)) + cm₂ * (s₁ * u₀ (LK y) + s₂ * v₀ (LK y)) + cm₁ * cm₂ +
              cm₁ * (t₁ * u₀ (LK y) + t₂ * v₀ (LK y)) + cm₂ * (s₁ * u₀ (LK y) + s₂ * v₀ (LK y))
            = (cm₁ * (t₁ * u₀ (LK y) + t₂ * v₀ (LK y)) + cm₁ * (t₁ * u₀ (LK y) + t₂ * v₀ (LK y))) +
              (cm₂ * (s₁ * u₀ (LK y) + s₂ * v₀ (LK y)) + cm₂ * (s₁ * u₀ (LK y) + s₂ * v₀ (LK y))) + cm₁ * cm₂ := by ring
          _ = cm₁ * cm₂ := by rw [z2_add_self, z2_add_self, zero_add, zero_add]
      have hf''_rk : polarRank f'' ≤ 4 := by
        have hf''_quad : f'' ∈ polySubspace (n + n) 2 :=
          (polySubspace _ 2).add_mem ((polySubspace _ 2).add_mem
            ((polySubspace _ 2).add_mem ((polySubspace _ 2).add_mem (hQuad hfA)
              ((polySubspace _ 2).smul_mem _ (hQuad (Vtrap_le A 2 hu₀))))
              ((polySubspace _ 2).smul_mem _ (hQuad (Vtrap_le A 2 hv₀))))
            ((polySubspace _ 2).smul_mem _ ((polySubspace _ 2).add_mem
              ((polySubspace _ 2).smul_mem _ (hQuad (Vtrap_le A 2 hu₀)))
              ((polySubspace _ 2).smul_mem _ (hQuad (Vtrap_le A 2 hv₀))))))
            ((polySubspace _ 2).smul_mem _ ((polySubspace _ 2).add_mem
              ((polySubspace _ 2).smul_mem _ (hQuad (Vtrap_le A 2 hu₀)))
              ((polySubspace _ 2).smul_mem _ (hQuad (Vtrap_le A 2 hv₀)))))
        have hpull0 : polarRank (fun y => f'' (LK y + 0)) = 0 := by
          have hconst : (fun y => f'' (LK y + 0)) = fun _ => cm₁ * cm₂ := funext hf''_const
          rw [hconst]; exact polarRank_eq_zero_of_affine (const_mem_affineSubspace _)
        have hint := polarRank_le_polarRank_comp_add_two_mul_codim (c := (n + n) - dK) hf''_quad LK 0 hLK_inj
          (by have : dK ≤ n + n := by
                have := Submodule.finrank_le K; rwa [Module.finrank_fin_fun] at this
              omega)
        rw [hpull0, zero_add] at hint
        omega
      have hf''_A : f'' ∈ A :=
        A.add_mem (A.add_mem (A.add_mem (A.add_mem hfA (A.smul_mem _ (Vtrap_le A 2 hu₀)))
          (A.smul_mem _ (Vtrap_le A 2 hv₀)))
          (A.smul_mem _ (A.add_mem (A.smul_mem _ (Vtrap_le A 2 hu₀)) (A.smul_mem _ (Vtrap_le A 2 hv₀)))))
          (A.smul_mem _ (A.add_mem (A.smul_mem _ (Vtrap_le A 2 hu₀)) (A.smul_mem _ (Vtrap_le A 2 hv₀))))
      have hf''_V8 : f'' ∈ V8 := Submodule.subset_span ⟨hf''_A, hf''_rk⟩
      have hdiff_V8 : f + f'' ∈ V8 := by
        have heq : f + f'' = (s₁ * t₁) • u₀ + (s₂ * t₂) • v₀ +
            cm₁ • (t₁ • u₀ + t₂ • v₀) + cm₂ • (s₁ • u₀ + s₂ • v₀) := by
          funext pt; simp only [f'', f', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc f pt + (f pt + s₁ * t₁ * u₀ pt + s₂ * t₂ * v₀ pt + cm₁ * (t₁ * u₀ pt + t₂ * v₀ pt) + cm₂ * (s₁ * u₀ pt + s₂ * v₀ pt))
              = (f pt + f pt) + (s₁ * t₁ * u₀ pt + s₂ * t₂ * v₀ pt + cm₁ * (t₁ * u₀ pt + t₂ * v₀ pt) + cm₂ * (s₁ * u₀ pt + s₂ * v₀ pt)) := by ring
            _ = s₁ * t₁ * u₀ pt + s₂ * t₂ * v₀ pt + cm₁ * (t₁ * u₀ pt + t₂ * v₀ pt) + cm₂ * (s₁ * u₀ pt + s₂ * v₀ pt) := by rw [z2_add_self, zero_add]
        rw [heq]
        exact V8.add_mem (V8.add_mem (V8.add_mem (V8.smul_mem _ (hVstar_le_V8 hu₀)) (V8.smul_mem _ (hVstar_le_V8 hv₀)))
          (V8.smul_mem _ (V8.add_mem (V8.smul_mem _ (hVstar_le_V8 hu₀)) (V8.smul_mem _ (hVstar_le_V8 hv₀)))))
          (V8.smul_mem _ (V8.add_mem (V8.smul_mem _ (hVstar_le_V8 hu₀)) (V8.smul_mem _ (hVstar_le_V8 hv₀))))
      have hf_eq : f = f'' + (f + f'') := by
        funext pt; simp only [Pi.add_apply]; rw [add_comm (f pt), ← add_assoc, z2_add_self, zero_add]
      rw [hf_eq]; exact V8.add_mem hf''_V8 hdiff_V8
    · -- **Subcase 9 Collisions (`p ∈ {0, 1, 2}`):** GL_2-normalize + pull back to `p = 0` via `revEquiv`/`shiftEquiv`!
      let u' := s₁ • u₀ + s₂ • v₀
      let v' := t₁ • u₀ + t₂ • v₀
      let x' := r₁ • x₀ + r₂ • y₀
      let y' := w₁ • x₀ + w₂ • y₀
      have hgl_uv := z2fun_gl2_mul u₀ v₀ s₁ s₂ t₁ t₂ hsdet
      have hgl_xy := z2fun_gl2_mul x₀ y₀ r₁ r₂ w₁ w₂ hrdet
      set f_gl := u' * v' + x' * y'
      have hf_gl_diff : f + f_gl ∈ V8 := by
        have heq : f + f_gl = (s₁ * t₁) • u₀ + (s₂ * t₂) • v₀ + (r₁ * w₁) • x₀ + (r₂ * w₂) • y₀ := by
          funext pt
          have hf_pt := congrFun hTypeL_eq pt
          have h1 := congrFun hgl_uv pt; have h2 := congrFun hgl_xy pt
          simp only [f_gl, u', v', x', y', Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hf_pt h1 h2 ⊢
          rw [← hf_pt, h1, h2]
          calc u₀ pt * v₀ pt + x₀ pt * y₀ pt +
                ((u₀ pt * v₀ pt + s₁ * t₁ * u₀ pt + s₂ * t₂ * v₀ pt) +
                 (x₀ pt * y₀ pt + r₁ * w₁ * x₀ pt + r₂ * w₂ * y₀ pt))
              = (u₀ pt * v₀ pt + u₀ pt * v₀ pt) + (x₀ pt * y₀ pt + x₀ pt * y₀ pt) +
                (s₁ * t₁ * u₀ pt + s₂ * t₂ * v₀ pt + r₁ * w₁ * x₀ pt + r₂ * w₂ * y₀ pt) := by ring
            _ = _ := by rw [z2_add_self, z2_add_self, zero_add, zero_add]
        rw [heq]
        exact V8.add_mem (V8.add_mem (V8.add_mem (V8.smul_mem _ (hVstar_le_V8 hu₀)) (V8.smul_mem _ (hVstar_le_V8 hv₀)))
          (V8.smul_mem _ hx₀)) (V8.smul_mem _ hy₀)
      suffices hf_gl_V8 : f_gl ∈ V8 by
        have heq : f = f_gl + (f + f_gl) := by
          funext pt; simp only [Pi.add_apply]; rw [add_comm (f pt), ← add_assoc, z2_add_self, zero_add]
        rw [heq]; exact V8.add_mem hf_gl_V8 hf_gl_diff
      have hf_gl_A : f_gl ∈ A := by
        have heq : f_gl = f + (f + f_gl) := by
          funext pt; simp only [Pi.add_apply]; rw [← add_assoc, z2_add_self, zero_add]
        rw [heq]; exact A.add_mem hfA (hV8_le hf_gl_diff)
      let au' := s₁ • aff_u + s₂ • aff_v
      let av' := t₁ • aff_u + t₂ • aff_v
      let ax' := r₁ • aff_x + r₂ • aff_y
      let ay' := w₁ • aff_x + w₂ • aff_y
      have hau' : au' ∈ affineSubspace (n + n) :=
        (affineSubspace _).add_mem ((affineSubspace _).smul_mem s₁ haff_u) ((affineSubspace _).smul_mem s₂ haff_v)
      have hav' : av' ∈ affineSubspace (n + n) :=
        (affineSubspace _).add_mem ((affineSubspace _).smul_mem t₁ haff_u) ((affineSubspace _).smul_mem t₂ haff_v)
      have hax' : ax' ∈ affineSubspace (n + n) :=
        (affineSubspace _).add_mem ((affineSubspace _).smul_mem r₁ haff_x) ((affineSubspace _).smul_mem r₂ haff_y)
      have hay' : ay' ∈ affineSubspace (n + n) :=
        (affineSubspace _).add_mem ((affineSubspace _).smul_mem w₁ haff_x) ((affineSubspace _).smul_mem w₂ haff_y)
      have hcomb_mask : ∀ (c1 c2 : Fin 8 → ZMod 2) (k1 k2 : ZMod 2),
          k1 • mulQuadMask n n (∑ i : Fin 8, c1 i • maskE8 n n i) +
          k2 • mulQuadMask n n (∑ i : Fin 8, c2 i • maskE8 n n i) =
          mulQuadMask n n (∑ i : Fin 8, (k1 • c1 + k2 • c2) i • maskE8 n n i) := fun c1 c2 k1 k2 => by
        change k1 • mulQuadMaskLM n n _ + k2 • mulQuadMaskLM n n _ = mulQuadMaskLM n n _
        rw [← map_smul, ← map_smul, ← map_add]
        exact congrArg (mulQuadMaskLM n n) (by funext j; simp [Finset.sum_add_distrib, Finset.smul_sum, add_smul, mul_smul])
      have hsum_single_E8 : ∀ (idx : Fin 8),
          (∑ i : Fin 8, (Pi.single idx (1 : ZMod 2) : Fin 8 → ZMod 2) i • maskE8 n n i) = maskE8 n n idx := fun idx => by
        funext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hu'_eq : u' = au' + mulQuadMask n n (maskE8 n n ⟨2 * p.val, by omega⟩) := by
        simp only [u', hu₀_eq, hv₀_eq, hca_eq, hcb_eq, smul_add, au']
        rw [show s₁ • aff_u + s₁ • mulQuadMask n n _ + (s₂ • aff_v + s₂ • mulQuadMask n n _) =
            (s₁ • aff_u + s₂ • aff_v) + (s₁ • mulQuadMask n n _ + s₂ • mulQuadMask n n _) by abel]
        rw [hcomb_mask, ← hsp, hsum_single_E8]
      have hv'_eq : v' = av' + mulQuadMask n n (∑ i : Fin 8, q i • maskE8 n n i) := by
        simp only [v', hu₀_eq, hv₀_eq, hca_eq, hcb_eq, smul_add, av']
        rw [show t₁ • aff_u + t₁ • mulQuadMask n n _ + (t₂ • aff_v + t₂ • mulQuadMask n n _) =
            (t₁ • aff_u + t₂ • aff_v) + (t₁ • mulQuadMask n n _ + t₂ • mulQuadMask n n _) by abel]
        rw [hcomb_mask, ← hsq]
      have hx'_eq : x' = u' + (ax' + au') := by
        have hx1 : x' = ax' + mulQuadMask n n (maskE8 n n ⟨2 * p.val, by omega⟩) := by
          simp only [x', hx₀_eq, hy₀_eq, smul_add, ax']
          rw [show r₁ • aff_x + r₁ • mulQuadMask n n _ + (r₂ • aff_y + r₂ • mulQuadMask n n _) =
              (r₁ • aff_x + r₂ • aff_y) + (r₁ • mulQuadMask n n _ + r₂ • mulQuadMask n n _) by abel]
          rw [hcomb_mask, ← hrp, hsum_single_E8]
        rw [hx1, hu'_eq]; funext pt; simp only [Pi.add_apply]
        calc ax' pt + mulQuadMask n n (maskE8 n n ⟨2 * p.val, by omega⟩) pt
            = (au' pt + au' pt) + ax' pt + mulQuadMask n n (maskE8 n n ⟨2 * p.val, by omega⟩) pt := by
                rw [z2_add_self, zero_add]
          _ = _ := by ring
      have hy'_eq : y' = v' + mulQuadMask n n (maskE8 n n ⟨2 * p.val + 1, by omega⟩) + (ay' + av') := by
        have hy1 : y' = ay' + mulQuadMask n n (∑ i : Fin 8, q i • maskE8 n n i) +
            mulQuadMask n n (maskE8 n n ⟨2 * p.val + 1, by omega⟩) := by
          simp only [y', hx₀_eq, hy₀_eq, smul_add, ay']
          rw [show w₁ • aff_x + w₁ • mulQuadMask n n _ + (w₂ • aff_y + w₂ • mulQuadMask n n _) =
              (w₁ • aff_x + w₂ • aff_y) + (w₁ • mulQuadMask n n _ + w₂ • mulQuadMask n n _) by abel]
          rw [hcomb_mask, ← hrq]
          have hsp_add : mulQuadMask n n (∑ i : Fin 8, (q + (Pi.single (⟨2 * p.val + 1, by omega⟩ : Fin 8) (1 : ZMod 2) : Fin 8 → ZMod 2)) i • maskE8 n n i) =
              mulQuadMask n n (∑ i : Fin 8, q i • maskE8 n n i) +
              mulQuadMask n n (maskE8 n n ⟨2 * p.val + 1, by omega⟩) := by
            change mulQuadMaskLM n n _ = mulQuadMaskLM n n _ + mulQuadMaskLM n n _
            rw [← map_add]
            exact congrArg (mulQuadMaskLM n n) (by
              have hs := hsum_single_E8 ⟨2 * p.val + 1, by omega⟩
              funext k
              have hsk := congrFun hs k
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, add_mul,
                Finset.sum_add_distrib] at hsk ⊢
              rw [hsk])
          rw [hsp_add]; abel
        rw [hy1, hv'_eq]; funext pt; simp only [Pi.add_apply]
        calc _ = (av' pt + av' pt) + ay' pt + mulQuadMask n n (∑ i : Fin 8, q i • maskE8 n n i) pt +
              mulQuadMask n n (maskE8 n n ⟨2 * p.val + 1, by omega⟩) pt := by rw [z2_add_self, zero_add]
          _ = _ := by ring
      rcases p with ⟨pv, hpv⟩
      interval_cases pv
      · -- **`p = 0`:** direct `collision_p0_mem_V8`!
        have hq_eq : (∑ i : Fin 8, q i • maskE8 n n i) = q 2 • maskE8 n n 2 + q 4 • maskE8 n n 4 := by
          funext k; rw [Fin.sum_univ_eight]; simp [hq1, hq3, hq5, hq6, hq7, show q 0 = 0 from hqp]
        have hq_nz : q 2 ≠ 0 ∨ q 4 ≠ 0 := by
          by_contra hall; push Not at hall; apply hqne; funext i; fin_cases i
          · exact hqp
          · exact hq1
          · exact hall.1
          · exact hq3
          · exact hall.2
          · exact hq5
          · exact hq6
          · exact hq7
        have hfgl_eq : f_gl = (au' + mulQuadMask n n (maskE8 n n 0)) *
              (av' + mulQuadMask n n (q 2 • maskE8 n n 2 + q 4 • maskE8 n n 4)) +
            (au' + mulQuadMask n n (maskE8 n n 0) + (ax' + au')) *
              (av' + mulQuadMask n n (q 2 • maskE8 n n 2 + q 4 • maskE8 n n 4) +
               mulQuadMask n n (maskE8 n n 1) + (ay' + av')) := by
          simp only [f_gl, hx'_eq, hy'_eq, hu'_eq, hv'_eq, hq_eq]
          rfl
        rw [hfgl_eq] at hf_gl_A ⊢
        exact collision_p0_mem_V8 hn hq_nz hau' hav'
          ((affineSubspace _).add_mem hax' hau') ((affineSubspace _).add_mem hay' hav') hf_gl_A
      · -- **`p = 1` (`C(∞)`):** pull back by `revEquiv n` → `p = 0`!
        have hq_eq : (∑ i : Fin 8, q i • maskE8 n n i) = q 0 • maskE8 n n 0 + q 4 • maskE8 n n 4 := by
          funext k; rw [Fin.sum_univ_eight]; simp [hq1, hq3, hq5, hq6, hq7, show q 2 = 0 from hqp]
        have hq_nz : q 0 ≠ 0 ∨ q 4 ≠ 0 := by
          by_contra hall; push Not at hall; apply hqne; funext i; fin_cases i
          · exact hall.1
          · exact hq1
          · exact hqp
          · exact hq3
          · exact hall.2
          · exact hq5
          · exact hq6
          · exact hq7
        have hrev_pull : (fun x => f_gl (revEquiv n x)) ∈ V8 := by
          have hf_rev_A : (fun x => f_gl (revEquiv n x)) ∈ A := auto_mem_ambient_of_mem (revEquiv n) hrev_A hf_gl_A
          have heq_rev : (fun x => f_gl (revEquiv n x)) =
              ((fun x => au' (revEquiv n x)) + mulQuadMask n n (maskE8 n n 0)) *
                ((fun x => av' (revEquiv n x)) + mulQuadMask n n (q 0 • maskE8 n n 2 + q 4 • maskE8 n n 4)) +
              ((fun x => au' (revEquiv n x)) + mulQuadMask n n (maskE8 n n 0) + (fun x => (ax' + au') (revEquiv n x))) *
                ((fun x => av' (revEquiv n x)) + mulQuadMask n n (q 0 • maskE8 n n 2 + q 4 • maskE8 n n 4) +
                 mulQuadMask n n (maskE8 n n 1) + (fun x => (ay' + av') (revEquiv n x))) := by
            funext x
            have h2 : mulQuadMask n n (maskE8 n n ⟨2 * 1, by omega⟩) (revEquiv n x) = mulQuadMask n n (maskE8 n n 0) x :=
              mulQuadMask_revEquiv_CInf (by omega) x
            have h3 : mulQuadMask n n (maskE8 n n ⟨2 * 1 + 1, by omega⟩) (revEquiv n x) = mulQuadMask n n (maskE8 n n 1) x :=
              mulQuadMask_revEquiv_CInf' (by omega) x
            have hq_rev : mulQuadMask n n (q 0 • maskE8 n n 0 + q 4 • maskE8 n n 4) (revEquiv n x) =
                mulQuadMask n n (q 0 • maskE8 n n 2 + q 4 • maskE8 n n 4) x := by
              change (mulQuadMaskLM n n (q 0 • maskE8 n n 0 + q 4 • maskE8 n n 4)) (revEquiv n x) =
                (mulQuadMaskLM n n (q 0 • maskE8 n n 2 + q 4 • maskE8 n n 4)) x
              rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              change q 0 * mulQuadMask n n (maskC0 n n) (revEquiv n x) + q 4 * mulQuadMask n n (maskC1 n n) (revEquiv n x) =
                q 0 * mulQuadMask n n (maskCInf n n) x + q 4 * mulQuadMask n n (maskC1 n n) x
              rw [mulQuadMask_revEquiv_C0 (by omega), mulQuadMask_revEquiv_C1]
            simp only [f_gl, hx'_eq, hy'_eq, hu'_eq, hv'_eq, hq_eq, Pi.add_apply, Pi.mul_apply, h2, h3, hq_rev]
          rw [heq_rev] at hf_rev_A ⊢
          exact collision_p0_mem_V8 hn hq_nz
            (by simpa using comp_affine_mem_polySubspace hau' (revEquiv n).toLinearMap 0)
            (by simpa using comp_affine_mem_polySubspace hav' (revEquiv n).toLinearMap 0)
            (by simpa using comp_affine_mem_polySubspace ((affineSubspace _).add_mem hax' hau') (revEquiv n).toLinearMap 0)
            (by simpa using comp_affine_mem_polySubspace ((affineSubspace _).add_mem hay' hav') (revEquiv n).toLinearMap 0)
            hf_rev_A
        have hback := auto_mem_Vtrap (revEquiv n) hrev_A hrev_pull
        have heq : (fun x => f_gl (revEquiv n (revEquiv n x))) = f_gl := funext fun x => congrArg f_gl ((revEquiv n).left_inv x)
        rwa [heq] at hback
      · -- **`p = 2` (`C(1)`):** pull back by `shiftEquiv n` → `p = 0`!
        have hq_eq : (∑ i : Fin 8, q i • maskE8 n n i) = q 0 • maskE8 n n 0 + q 2 • maskE8 n n 2 := by
          funext k; rw [Fin.sum_univ_eight]; simp [hq1, hq3, hq5, hq6, hq7, show q 4 = 0 from hqp]
        have hq_nz : q 2 ≠ 0 ∨ q 0 ≠ 0 := by
          by_contra hall; push Not at hall; apply hqne; funext i; fin_cases i
          · exact hall.2
          · exact hq1
          · exact hall.1
          · exact hq3
          · exact hqp
          · exact hq5
          · exact hq6
          · exact hq7
        have hsh_pull : (fun x => f_gl (shiftEquiv n x)) ∈ V8 := by
          have hf_sh_A : (fun x => f_gl (shiftEquiv n x)) ∈ A := auto_mem_ambient_of_mem (shiftEquiv n) hsh_A hf_gl_A
          have heq_sh : (fun x => f_gl (shiftEquiv n x)) =
              ((fun x => au' (shiftEquiv n x)) + mulQuadMask n n (maskE8 n n 0)) *
                ((fun x => av' (shiftEquiv n x)) + mulQuadMask n n (q 2 • maskE8 n n 2 + q 0 • maskE8 n n 4)) +
              ((fun x => au' (shiftEquiv n x)) + mulQuadMask n n (maskE8 n n 0) + (fun x => (ax' + au') (shiftEquiv n x))) *
                ((fun x => av' (shiftEquiv n x)) + mulQuadMask n n (q 2 • maskE8 n n 2 + q 0 • maskE8 n n 4) +
                 mulQuadMask n n (maskE8 n n 1) + (fun x => (ay' + av') (shiftEquiv n x))) := by
            funext x
            have h4 : mulQuadMask n n (maskE8 n n ⟨2 * 2, by omega⟩) (shiftEquiv n x) = mulQuadMask n n (maskE8 n n 0) x :=
              mulQuadMask_shiftEquiv_C1 (by omega) x
            have h5 : mulQuadMask n n (maskE8 n n ⟨2 * 2 + 1, by omega⟩) (shiftEquiv n x) = mulQuadMask n n (maskE8 n n 1) x :=
              mulQuadMask_shiftEquiv_C1' (by omega) x
            have hq_sh : mulQuadMask n n (q 0 • maskE8 n n 0 + q 2 • maskE8 n n 2) (shiftEquiv n x) =
                mulQuadMask n n (q 2 • maskE8 n n 2 + q 0 • maskE8 n n 4) x := by
              change (mulQuadMaskLM n n (q 0 • maskE8 n n 0 + q 2 • maskE8 n n 2)) (shiftEquiv n x) =
                (mulQuadMaskLM n n (q 2 • maskE8 n n 2 + q 0 • maskE8 n n 4)) x
              rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              change q 0 * mulQuadMask n n (maskC0 n n) (shiftEquiv n x) + q 2 * mulQuadMask n n (maskCInf n n) (shiftEquiv n x) =
                q 2 * mulQuadMask n n (maskCInf n n) x + q 0 * mulQuadMask n n (maskC1 n n) x
              rw [mulQuadMask_shiftEquiv_C0 (by omega), mulQuadMask_shiftEquiv_CInf (by omega), add_comm]
            simp only [f_gl, hx'_eq, hy'_eq, hu'_eq, hv'_eq, hq_eq, Pi.add_apply, Pi.mul_apply, h4, h5, hq_sh]
          rw [heq_sh] at hf_sh_A ⊢
          exact collision_p0_mem_V8 hn hq_nz
            (by simpa using comp_affine_mem_polySubspace hau' (shiftEquiv n).toLinearMap 0)
            (by simpa using comp_affine_mem_polySubspace hav' (shiftEquiv n).toLinearMap 0)
            (by simpa using comp_affine_mem_polySubspace ((affineSubspace _).add_mem hax' hau') (shiftEquiv n).toLinearMap 0)
            (by simpa using comp_affine_mem_polySubspace ((affineSubspace _).add_mem hay' hav') (shiftEquiv n).toLinearMap 0)
            hf_sh_A
        have hback := auto_mem_Vtrap (shiftEquiv n) hsh_A hsh_pull
        have heq : (fun x => f_gl (shiftEquiv n (shiftEquiv n x))) = f_gl := funext fun x => congrArg f_gl ((shiftEquiv n).left_inv x)
        rwa [heq] at hback
  · -- **Cubic Type L (`(a0, a2, a4)` and `(b0, b2, b4)` linearly dependent):**
    have hmq0 : mulQuadMask n n 0 = 0 := funext fun _ => by simp [mulQuadMask]
    have hex_w : ∃ w : Z2Fun (n + n), (w = u₀ ∨ w = v₀ ∨ w = u₀ + v₀ + fun _ => 1) ∧ w ∈ affineSubspace (n + n) := by
      push Not at hind
      rcases z2_vec3_dep_of_wedge_zero a0 a2 a4 b0 b2 b4 hind.1 hind.2.1 hind.2.2 with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨u₀, Or.inl rfl, by rw [hu₀_eq]; simpa [hmq0] using haff_u⟩
      · exact ⟨v₀, Or.inr (Or.inl rfl), by rw [hv₀_eq]; simpa [hmq0] using haff_v⟩
      · refine ⟨u₀ + v₀ + fun _ => 1, Or.inr (Or.inr rfl), ?_⟩
        have heq : u₀ + v₀ + (fun _ => 1) = aff_u + aff_v + fun _ => 1 := by
          rw [hu₀_eq, hv₀_eq]; funext pt; simp only [Pi.add_apply]
          calc aff_u pt + mulQuadMask n n _ pt + (aff_v pt + mulQuadMask n n _ pt) + 1
              = aff_u pt + aff_v pt + 1 + (mulQuadMask n n _ pt + mulQuadMask n n _ pt) := by ring
            _ = _ := by rw [z2_add_self, add_zero]
        rw [heq]; exact (affineSubspace _).add_mem ((affineSubspace _).add_mem haff_u haff_v) (const_mem_affineSubspace 1)
    rcases hex_w with ⟨w, hw_mem, hw_aff⟩
    have hw_zero : ∃ x₀, w x₀ = 0 := by
      by_contra hall; push Not at hall
      have hw1 : w = fun _ => 1 := funext fun pt => by
        rcases z2_eq_zero_or_one (w pt) with h0 | h1
        · exact absurd h0 (hall pt)
        · exact h1
      apply hg₀notA
      rcases hw_mem with hw | hw | hw
      · have : u₀ * v₀ = v₀ := by rw [← hw, hw1]; funext pt; simp
        rw [this]; exact Vtrap_le A 2 hv₀
      · have : u₀ * v₀ = u₀ := by rw [← hw, hw1]; funext pt; simp
        rw [this]; exact Vtrap_le A 2 hu₀
      · have huv : u₀ = v₀ := funext fun pt => by
          have h := congrFun (hw.symm.trans hw1) pt; simp only [Pi.add_apply] at h
          have : u₀ pt + v₀ pt = 0 := by
            calc u₀ pt + v₀ pt = (u₀ pt + v₀ pt + 1) + 1 := by rw [add_assoc, z2_add_self, add_zero]
              _ = 1 + 1 := by rw [h]
              _ = 0 := by decide
          exact z2_eq_of_add_eq_zero this
        have : u₀ * v₀ = u₀ := by simp [← huv, z2fun_mul_self]
        rw [this]; exact Vtrap_le A 2 hu₀
    obtain ⟨d', c', L, t, hdim', hcod', hLinj, hzero⟩ :=
      exists_lagrangian_affine_zero (polySubspace_mono (by omega) hw_aff) hw_zero
    have hc'1 : c' ≤ 1 := by rw [polarRank_eq_zero_of_affine hw_aff] at hcod'; omega
    have hg₀_kill : ∀ y, (u₀ * v₀) (L y + t) = 0 := fun y => by
      have hzy := hzero y
      rcases hw_mem with rfl | rfl | rfl
      · simp [hzy]
      · simp [hzy]
      · simp only [Pi.add_apply] at hzy
        have hvu : v₀ (L y + t) = u₀ (L y + t) + 1 := by
          have : u₀ (L y + t) + 1 + v₀ (L y + t) = 0 := by
            calc u₀ (L y + t) + 1 + v₀ (L y + t) = u₀ (L y + t) + v₀ (L y + t) + 1 := by ring
              _ = 0 := hzy
          exact (z2_eq_of_add_eq_zero this).symm
        change u₀ (L y + t) * v₀ (L y + t) = 0
        rw [hvu, mul_add, mul_one, z2_mul_self, z2_add_self]
    have hpull_eq : (fun y => x₀ (L y + t)) * (fun y => y₀ (L y + t)) = fun y => f (L y + t) := by
      funext y; have h := congrFun hTypeL_eq (L y + t); simp only [Pi.add_apply, Pi.mul_apply] at h ⊢
      have hg0 := hg₀_kill y; change u₀ (L y + t) * v₀ (L y + t) = 0 at hg0
      rw [hg0, zero_add] at h; exact h
    obtain ⟨δ', hδ', hrk'⟩ := sharp_quad_prod_rigidity
      (comp_affine_mem_polySubspace (hQuad (hV8_le hx₀)) L t)
      (comp_affine_mem_polySubspace (hQuad (hV8_le hy₀)) L t)
      (hpull_eq ▸ comp_affine_mem_polySubspace (hQuad hfA) L t)
    obtain ⟨δ, hδV8, hδ_pull⟩ : ∃ δ ∈ V8, δ' = fun y => δ (L y + t) := by
      rcases hδ' with rfl | rfl | rfl
      · exact ⟨0, V8.zero_mem, rfl⟩
      · exact ⟨x₀, hx₀, rfl⟩
      · exact ⟨y₀, hy₀, rfl⟩
    have hfd_rk : polarRank (f + δ) ≤ 4 := by
      have hint := polarRank_le_polarRank_comp_add_two_mul_codim (c := c')
        ((polySubspace _ 2).add_mem (hQuad hfA) (hQuad (hV8_le hδV8))) L t hLinj (by omega)
      have hpull_fδ : (fun y => (f + δ) (L y + t)) = (fun y => x₀ (L y + t)) * (fun y => y₀ (L y + t)) + δ' := by
        funext y; rw [hδ_pull]; simp [← congrFun hpull_eq y]
      rw [hpull_fδ] at hint; omega
    have hfd_V8 : f + δ ∈ V8 := Submodule.subset_span ⟨A.add_mem hfA (hV8_le hδV8), hfd_rk⟩
    have hf_eq : f = (f + δ) + δ := by funext pt; simp only [Pi.add_apply]; rw [add_assoc, z2_add_self, add_zero]
    rw [hf_eq]; exact V8.add_mem hfd_V8 hδV8

/-- **Universal 1-Slack for ALL `n ≥ 5` (`polyMulZ2Asym_slackClosed1_of_ge_5`):**
Proves `SlackClosed 1 (polyMulZ2Asym n n)` uniformly for EVERY `n ≥ 5` via the 8-dim trap
`V_8 = Vtrap A 4` (`dim V_8 = 2n + 9 < 4n = dim A`!), Lemma E1 Type F, 25-wedge Plücker
uniqueness, and `S_3`-conjugate `p = 0` collision closure! -/
theorem polyMulZ2Asym_slackClosed1_of_ge_5 {n : ℕ} (hn : 5 ≤ n) :
    SlackClosed 1 (polyMulZ2Asym n n) := by
  set A := ambientSubspace (polyMulZ2Asym n n)
  set V8 := Vtrap A 4
  have hQuad : A ≤ polySubspace (n + n) 2 := ambientSubspace_polyMulZ2Asym_le_poly2 n n
  have hAff : affineSubspace (n + n) ≤ A := le_sup_left
  have hV8_le : V8 ≤ A := Vtrap_le A 4
  have hA_dim : Module.finrank (ZMod 2) A = 2 * (n + n) :=
    finrank_ambientSubspace_polyMulZ2Asym (by omega) (by omega)
  have hV8_dim : Module.finrank (ZMod 2) V8 ≤ (n + n + 1) + 8 := by
    have hbounds := polyMulPullback_bounds (na := n) (nb := n) (c := 0) LinearMap.id 0 Function.injective_id (by omega)
    have hpb : polyMulPullback (na := n) (nb := n) LinearMap.id 0 = polyMulZ2Asym n n := by
      funext x k; simp [polyMulPullback]
    rw [hpb] at hbounds
    have hV := hbounds.2.1 4
    rw [show (4 : ℕ) / 2 + 0 = 2 by decide] at hV
    have hD2 : Module.finrank (ZMod 2) (hankelLowRankSpan n n 2) ≤ 8 :=
      (hankel_span_dim_le_D (by omega) (by omega)).trans (by rw [D_hankel_two])
    change Module.finrank (ZMod 2) V8 ≤ _ at hV
    omega
  have hV8_lt : Module.finrank (ZMod 2) V8 < Module.finrank (ZMod 2) A := by omega
  have hnotA_le_V8 : ¬ A ≤ V8 := fun h => by have := Submodule.finrank_mono h; omega
  have hVstar_le_V8 : Vstar A ≤ V8 := Vtrap_mono A (by omega : 2 ≤ 4)
  have hVstar_proper : ¬ A ≤ Vstar A := fun hle => hnotA_le_V8 (hle.trans hVstar_le_V8)
  -- Main proof of `SlackClosed 1`:
  intro g z hz hA_le hW_dim
  change A ≤ gateSeqSpace z at hA_le
  change Module.finrank (ZMod 2) (gateSeqSpace z) ≤ Module.finrank (ZMod 2) A + 1 at hW_dim
  set W := gateSeqSpace z
  obtain ⟨u₀, v₀, hu₀, hv₀, hg₀W, hg₀notA⟩ := exists_first_escape_gate hAff hQuad hVstar_proper hz hA_le
  set g₀ := u₀ * v₀
  have hAg_le_W : A ⊔ Submodule.span (ZMod 2) {g₀} ≤ W :=
    sup_le hA_le (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hg₀W)
  have hAg_rk : Module.finrank (ZMod 2) ↥(A ⊔ Submodule.span (ZMod 2) {g₀}) =
      Module.finrank (ZMod 2) A + 1 :=
    finrank_sup_span_singleton A hg₀notA
  have hW_eq : W = A ⊔ Submodule.span (ZMod 2) {g₀} :=
    (Submodule.eq_of_le_of_finrank_le hAg_le_W (by omega)).symm
  -- **CASE 1: `g₀ ∈ polySubspace (n + n) 2`!**
  by_cases hg₀_quad : g₀ ∈ polySubspace (n + n) 2
  · have hW_quad : W ≤ polySubspace (n + n) 2 := by
      rw [hW_eq]; exact sup_le hQuad (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hg₀_quad)
    obtain ⟨δ, hδ, hδrk⟩ := sharp_quad_prod_rigidity (hQuad (Vtrap_le A 2 hu₀)) (hQuad (Vtrap_le A 2 hv₀)) hg₀_quad
    have hδV8 : δ ∈ V8 := by
      rcases hδ with rfl | rfl | rfl
      · exact V8.zero_mem
      · exact hVstar_le_V8 hu₀
      · exact hVstar_le_V8 hv₀
    have hW_le_VstarW : W ≤ Vstar W :=
      all_gates_mem_of_isMulClosedIn hz (affineSubspace_le_Vtrap (hAff.trans hA_le) 2) le_rfl (Vstar_isMulClosedIn hW_quad)
    have hVstarW_le : Vstar W ≤ V8 ⊔ Submodule.span (ZMod 2) {g₀} := by
      rw [Vstar, Vtrap, Submodule.span_le]
      rintro h ⟨hhW, hhrk⟩
      rw [hW_eq] at hhW
      rcases Submodule.mem_sup.mp hhW with ⟨f, hfA, _, hh_sp, rfl⟩
      rw [Submodule.mem_span_singleton] at hh_sp
      rcases hh_sp with ⟨c, rfl⟩
      have hfd_rk : polarRank (f + c • δ) ≤ 4 := by
        have heq : f + c • δ = (f + c • g₀) + c • (g₀ + δ) := by
          funext pt; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc f pt + c * δ pt = f pt + (c * g₀ pt + c * g₀ pt) + c * δ pt := by rw [z2_add_self, add_zero]
            _ = _ := by ring
        rw [heq]
        calc polarRank ((f + c • g₀) + c • (g₀ + δ))
            ≤ polarRank (f + c • g₀) + polarRank (c • (g₀ + δ)) := polarRank_add_le _ _
          _ ≤ 2 + polarRank (g₀ + δ) := Nat.add_le_add hhrk (polarRank_smul_le _ _)
          _ ≤ 2 + 2 := Nat.add_le_add_left hδrk 2
      have hfd_V8 : f + c • δ ∈ V8 :=
        Submodule.subset_span ⟨A.add_mem hfA (A.smul_mem c (hV8_le hδV8)), hfd_rk⟩
      have hf_V8 : f ∈ V8 := by
        have heq : f = (f + c • δ) + c • δ := by
          funext pt; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [add_assoc, z2_add_self, add_zero]
        rw [heq]; exact V8.add_mem hfd_V8 (V8.smul_mem c hδV8)
      exact Submodule.add_mem_sup hf_V8 (Submodule.smul_mem _ c (Submodule.subset_span rfl))
    exact not_le_sup_span_singleton hV8_le hnotA_le_V8 hg₀notA (hA_le.trans (hW_le_VstarW.trans hVstarW_le))
  -- **CASE 2: `g₀ ∉ polySubspace (n + n) 2`!** Show `W_trap := V8 ⊔ span{g₀}` is `IsMulClosedIn W`!
  · set W_trap := V8 ⊔ Submodule.span (ZMod 2) {g₀}
    have hWtrap_closed : IsMulClosedIn W W_trap := by
      intro X hX Y hY hXYW
      rcases Submodule.mem_sup.mp hX with ⟨x₀, hx₀, _, hαsp, rfl⟩
      rw [Submodule.mem_span_singleton] at hαsp; rcases hαsp with ⟨α, rfl⟩
      rcases Submodule.mem_sup.mp hY with ⟨y₀, hy₀, _, hβsp, rfl⟩
      rw [Submodule.mem_span_singleton] at hβsp; rcases hβsp with ⟨β, rfl⟩
      rw [hW_eq] at hXYW
      rcases Submodule.mem_sup.mp hXYW with ⟨f, hfA, _, hγsp, hXY_eq⟩
      rw [Submodule.mem_span_singleton] at hγsp; rcases hγsp with ⟨γ, rfl⟩
      -- **Type F helper (`(x₁ + g₀) * y₁ = f₁ + γ₁ • g₀` ⇒ `f₁ ∈ V8`)** via Lemma E1!
      have hTypeF : ∀ (x₁ y₁ f₁ : Z2Fun (n + n)) (γ₁ : ZMod 2),
          x₁ ∈ V8 → y₁ ∈ V8 → f₁ ∈ A →
          (x₁ + g₀) * y₁ = f₁ + γ₁ • g₀ → f₁ ∈ V8 := by
        intro x₁ y₁ f₁ γ₁ hx₁ hy₁ hf₁A hprod
        set y' : Z2Fun (n + n) := y₁ + γ₁ • (fun _ => 1)
        set f' : Z2Fun (n + n) := f₁ + γ₁ • x₁
        have hy'V : y' ∈ V8 := V8.add_mem hy₁ (V8.smul_mem γ₁ (affineSubspace_le_Vtrap hAff 4 (const_mem_affineSubspace 1)))
        have hf'A : f' ∈ A := A.add_mem hf₁A (A.smul_mem γ₁ (hV8_le hx₁))
        have hfy0 : f' * (y' + fun _ => 1) = 0 := by
          have hStep : (x₁ + g₀) * y' = f' := by
            funext pt
            have h := congrFun hprod pt
            simp only [y', f', Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
            calc (x₁ pt + g₀ pt) * (y₁ pt + γ₁ * 1)
                = (x₁ pt + g₀ pt) * y₁ pt + γ₁ * x₁ pt + γ₁ * g₀ pt := by ring
              _ = (f₁ pt + γ₁ * g₀ pt) + γ₁ * x₁ pt + γ₁ * g₀ pt := by rw [h]
              _ = f₁ pt + γ₁ * x₁ pt + (γ₁ * g₀ pt + γ₁ * g₀ pt) := by ring
              _ = f₁ pt + γ₁ * x₁ pt := by rw [z2_add_self, add_zero]
          funext pt
          have h := congrFun hStep pt
          simp only [Pi.mul_apply, Pi.add_apply, Pi.zero_apply] at h ⊢
          rw [← h, mul_assoc]
          have h1 : y' pt * (y' pt + 1) = 0 := by rw [mul_add, mul_one, z2_mul_self, z2_add_self]
          rw [h1, mul_zero]
        have hf'_V8 : f' ∈ V8 := by
          set yp1 := y' + fun _ => 1
          have hf'_quad : f' ∈ polySubspace (n + n) 2 := hQuad hf'A
          have hyp1_quad : yp1 ∈ polySubspace (n + n) 2 :=
            (polySubspace _ 2).add_mem (hQuad (hV8_le hy'V)) (polySubspace_mono (by omega) (const_mem_affineSubspace 1))
          have h0_quad : f' * yp1 ∈ polySubspace (n + n) 2 := by rw [hfy0]; exact (polySubspace _ 2).zero_mem
          by_cases hyp1_ne : yp1 = 0
          · exfalso; apply hg₀notA
            have hy'1 : y' = fun _ => 1 := by
              funext pt; have h := congrFun hyp1_ne pt; simp only [yp1, Pi.add_apply, Pi.zero_apply] at h
              exact z2_eq_of_add_eq_zero h
            have hStep : (x₁ + g₀) * y' = f' := by
              funext pt; have h := congrFun hprod pt
              simp only [y', f', Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
              calc (x₁ pt + g₀ pt) * (y₁ pt + γ₁ * 1)
                  = (x₁ pt + g₀ pt) * y₁ pt + γ₁ * x₁ pt + γ₁ * g₀ pt := by ring
                _ = (f₁ pt + γ₁ * g₀ pt) + γ₁ * x₁ pt + γ₁ * g₀ pt := by rw [h]
                _ = f₁ pt + γ₁ * x₁ pt + (γ₁ * g₀ pt + γ₁ * g₀ pt) := by ring
                _ = f₁ pt + γ₁ * x₁ pt := by rw [z2_add_self, add_zero]
            have hg_eq : g₀ = f' + x₁ := by
              funext pt; have h := congrFun hStep pt; rw [hy'1] at h
              simp only [Pi.mul_apply, Pi.add_apply, mul_one] at h ⊢
              calc g₀ pt = (x₁ pt + g₀ pt) + x₁ pt := by rw [add_comm (x₁ pt), add_assoc, z2_add_self, add_zero]
                _ = f' pt + x₁ pt := by rw [h]
            rw [hg_eq]; exact A.add_mem hf'A (hV8_le hx₁)
          · by_cases hrk0 : polarRank yp1 = 0
            · have hyp1_aff : yp1 ∈ affineSubspace (n + n) := by
                rw [← polarForm_eq_zero_iff_mem_affine hyp1_quad]
                unfold polarRank at hrk0
                have hbot := Submodule.finrank_eq_zero.mp hrk0
                refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
                have : polarForm yp1 a ∈ (⊥ : Submodule (ZMod 2) _) := hbot ▸ LinearMap.mem_range_self _ a
                rw [Submodule.mem_bot] at this; rw [this]; rfl
              rcases (mem_affineSubspace_iff yp1).mp hyp1_aff with ⟨c1, w1, hyp1_eq⟩
              by_cases hw1 : w1 = 0
              · subst hw1
                rcases z2_eq_zero_or_one c1 with rfl | rfl
                · exfalso; apply hyp1_ne; rw [hyp1_eq]; funext x; simp
                · have hf'0 : f' = 0 := by
                    funext pt; have h := congrFun hfy0 pt; rw [hyp1_eq] at h; simpa using h
                  rw [hf'0]; exact V8.zero_mem
              · let ℓ : (Fin (n + n) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
                  { toFun := fun a => ∑ i : Fin (n + n), w1 i * a i
                    map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib]
                    map_smul' := fun r a => by simp [Finset.mul_sum, mul_left_comm] }
                have hℓ_ne : ℓ ≠ 0 := by
                  intro h0; apply hw1; funext i
                  have hi := congrFun (congrArg DFunLike.coe h0) (Pi.single i 1)
                  simpa [ℓ, Pi.single_apply] using hi
                have hℓ_eq : ∀ a, yp1 a + yp1 0 = ℓ a := fun a => by
                  rw [hyp1_eq]; simp [ℓ, add_comm c1, add_assoc, z2_add_self]
                have hw12 : ∀ x₁ x₂ x₃, wedge12 ℓ (polarForm f') x₁ x₂ x₃ = 0 := fun x₁ x₂ x₃ => by
                  have h := wedge12_eq_zero_of_mul_mem_poly2 hyp1_aff hf'_quad
                    (by rw [mul_comm]; exact h0_quad) x₁ x₂ x₃
                  simpa [wedge12, hℓ_eq] using h
                have hrk_f' : polarRank f' ≤ 2 := polarRank_le_two_of_wedge12_eq_zero hℓ_ne hf'_quad hw12
                exact Submodule.subset_span ⟨hf'A, hrk_f'.trans (by omega)⟩
            · have hw22 : ∀ x₁ x₂ x₃ x₄, wedge22 (polarForm f') (polarForm yp1) x₁ x₂ x₃ x₄ = 0 :=
                fun x₁ x₂ x₃ x₄ => wedge22_eq_zero_of_mul_mem_poly3 hf'_quad hyp1_quad
                  (polySubspace_mono (by omega) h0_quad) x₁ x₂ x₃ x₄
              obtain ⟨ry, hry⟩ := even_polarRank yp1
              by_cases hrk6 : 6 ≤ polarRank yp1
              · rcases lemma_E1_rank_ge_six hrk6 hw22 with h0 | heq
                · have hf'_rk : polarRank f' = 0 := by unfold polarRank; rw [h0]; simp
                  exact Submodule.subset_span ⟨hf'A, by omega⟩
                · have hdiff_pol : polarForm (f' + yp1) = 0 := by
                    rw [polarForm_add, heq]; refine LinearMap.ext fun a => LinearMap.ext fun b => z2_add_self _
                  have hdiff_aff : f' + yp1 ∈ affineSubspace (n + n) :=
                    (polarForm_eq_zero_iff_mem_affine ((polySubspace _ 2).add_mem hf'_quad hyp1_quad)).mp hdiff_pol
                  have hf'_eq : f' = (f' + yp1) + (y' + fun _ => 1) := by
                    funext pt; simp only [yp1, Pi.add_apply]; rw [add_assoc, z2_add_self, add_zero]
                  rw [hf'_eq]
                  exact V8.add_mem (affineSubspace_le_Vtrap hAff 4 hdiff_aff)
                    (V8.add_mem hy'V (affineSubspace_le_Vtrap hAff 4 (const_mem_affineSubspace 1)))
              · by_cases hrk2 : polarRank yp1 = 2
                · exact Submodule.subset_span ⟨hf'A, lemma_E1_rank_eq_two hf'_quad hrk2 hw22⟩
                · have hrk4 : polarRank yp1 = 4 := by omega
                  exact Submodule.subset_span ⟨hf'A, lemma_E1_rank_eq_four_le hrk4 hw22⟩
        have hf1_eq : f₁ = f' + γ₁ • x₁ := by
          funext pt; simp only [f', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [add_assoc, z2_add_self, add_zero]
        rw [hf1_eq]; exact V8.add_mem hf'_V8 (V8.smul_mem γ₁ hx₁)
      -- Reduce all 4 cases of `(α, β)` to proving `f ∈ V8`!
      suffices hfV8 : f ∈ V8 by
        rw [← hXY_eq]; exact Submodule.add_mem_sup hfV8 (Submodule.smul_mem _ γ (Submodule.subset_span rfl))
      rcases z2_eq_zero_or_one α with rfl | rfl <;> rcases z2_eq_zero_or_one β with rfl | rfl
      · -- `(α, β) = (0, 0)`: `x₀ * y₀ = f + γ • g₀`
        simp only [zero_smul, add_zero] at hXY_eq
        rcases z2_eq_zero_or_one γ with rfl | rfl
        · -- `γ = 0`: `x₀ * y₀ = f ∈ A ≤ polySubspace 2`
          simp only [zero_smul, add_zero] at hXY_eq
          obtain ⟨δ, hδ, hrk⟩ := sharp_quad_prod_rigidity (hQuad (hV8_le hx₀)) (hQuad (hV8_le hy₀)) (hXY_eq ▸ hQuad hfA)
          have hδV8 : δ ∈ V8 := by rcases hδ with rfl | rfl | rfl; exact V8.zero_mem; exact hx₀; exact hy₀
          have hfd : f + δ ∈ V8 := Submodule.subset_span ⟨A.add_mem hfA (hV8_le hδV8), (hXY_eq ▸ hrk).trans (by omega)⟩
          have hf_eq : f = (f + δ) + δ := by funext pt; simp only [Pi.add_apply]; rw [add_assoc, z2_add_self, add_zero]
          rw [hf_eq]; exact V8.add_mem hfd hδV8
        · -- **`γ = 1` (Type L!): `u₀ * v₀ + x₀ * y₀ = f ∈ A`!**
          simp only [one_smul] at hXY_eq
          have hTypeL_eq : u₀ * v₀ + x₀ * y₀ = f := by
            funext pt; have h := congrFun hXY_eq pt; simp only [g₀, Pi.add_apply, Pi.mul_apply] at h ⊢
            calc u₀ pt * v₀ pt + x₀ pt * y₀ pt = u₀ pt * v₀ pt + (f pt + u₀ pt * v₀ pt) := by rw [h]
              _ = f pt + (u₀ pt * v₀ pt + u₀ pt * v₀ pt) := by ring
              _ = f pt := by rw [z2_add_self, add_zero]
          exact polyMulZ2Asym_typeL_ge_5 hn hu₀ hv₀ hx₀ hy₀ hfA hg₀notA hTypeL_eq
      · -- `(α, β) = (0, 1)`: `x₀ * (y₀ + g₀) = f + γ • g₀`
        simp only [zero_smul, one_smul, add_zero] at hXY_eq
        exact hTypeF y₀ x₀ f γ hy₀ hx₀ hfA (by rw [mul_comm]; exact hXY_eq.symm)
      · -- `(α, β) = (1, 0)`: `(x₀ + g₀) * y₀ = f + γ • g₀`
        simp only [zero_smul, one_smul, add_zero] at hXY_eq
        exact hTypeF x₀ y₀ f γ hx₀ hy₀ hfA hXY_eq.symm
      · -- `(α, β) = (1, 1)`: `(x₀ + g₀) * (x₀ + y₀ + 1) = (x₀ + g₀) * (y₀ + g₀) = f + γ • g₀` → Type F!
        simp only [one_smul] at hXY_eq
        have hrew : (x₀ + g₀) * (x₀ + y₀ + fun _ => 1) = f + γ • g₀ := by
          funext pt; have h := congrFun hXY_eq pt
          simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
          have hz3 : ∀ a b c : ZMod 2, (a + c) * (a + b + 1) = (a + c) * (b + c) := by decide
          rw [hz3 (x₀ pt) (y₀ pt) (g₀ pt), ← h]
        exact hTypeF x₀ (x₀ + y₀ + fun _ => 1) f γ hx₀
          (V8.add_mem (V8.add_mem hx₀ hy₀) (affineSubspace_le_Vtrap hAff 4 (const_mem_affineSubspace 1)))
          hfA hrew
    have hW_le_Wtrap : W ≤ W_trap :=
      all_gates_mem_of_isMulClosedIn hz ((affineSubspace_le_Vtrap hAff 4).trans le_sup_left) le_rfl hWtrap_closed
    exact not_le_sup_span_singleton hV8_le hnotA_le_V8 hg₀notA (hA_le.trans hW_le_Wtrap)

/-! #### Exact `n = 4` 1-Slack (`polyMulZ2Asym_4_slackClosed1`) via the `S_3`-Invariant 6-Dim Trap `Q_6` -/

private def natToMask4 (k : ℕ) : Fin 7 → ZMod 2 := fun i => boolToZ2 (natMaskBit k i.val)

private def mask4ToNat (m : Fin 7 → ZMod 2) : ℕ :=
  ∑ i : Fin 7, if m i = 1 then 2 ^ i.val else 0

private theorem mask4ToNat_spec (m : Fin 7 → ZMod 2) :
    mask4ToNat m < 128 ∧ natToMask4 (mask4ToNat m) = m := by
  have hdec : ∀ m0 m1 m2 m3 m4 m5 m6 : ZMod 2,
      let k := (if m0 = 1 then 1 else 0) + (if m1 = 1 then 2 else 0) + (if m2 = 1 then 4 else 0) +
               (if m3 = 1 then 8 else 0) + (if m4 = 1 then 16 else 0) + (if m5 = 1 then 32 else 0) +
               (if m6 = 1 then 64 else 0)
      k < 128 ∧
      natToMask4 k 0 = m0 ∧ natToMask4 k 1 = m1 ∧ natToMask4 k 2 = m2 ∧
      natToMask4 k 3 = m3 ∧ natToMask4 k 4 = m4 ∧ natToMask4 k 5 = m5 ∧ natToMask4 k 6 = m6 := by
    decide
  have h := hdec (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6)
  have hk : mask4ToNat m =
      (if m 0 = 1 then 1 else 0) + (if m 1 = 1 then 2 else 0) + (if m 2 = 1 then 4 else 0) +
      (if m 3 = 1 then 8 else 0) + (if m 4 = 1 then 16 else 0) + (if m 5 = 1 then 32 else 0) +
      (if m 6 = 1 then 64 else 0) := by
    unfold mask4ToNat; rw [Fin.sum_univ_seven]; simp
  rw [hk]
  refine ⟨h.1, funext fun i => ?_⟩
  fin_cases i
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2

private def natToVec8 (k : ℕ) : Fin 8 → ZMod 2 := fun i => boolToZ2 (natMaskBit k i.val)

private def vec8ToNat (v : Fin 8 → ZMod 2) : ℕ :=
  ∑ i : Fin 8, if v i = 1 then 2 ^ i.val else 0

private theorem vec8ToNat_spec (v : Fin 8 → ZMod 2) :
    vec8ToNat v < 256 ∧ natToVec8 (vec8ToNat v) = v := by
  have hdec : ∀ v0 v1 v2 v3 v4 v5 v6 v7 : ZMod 2,
      let k := (if v0 = 1 then 1 else 0) + (if v1 = 1 then 2 else 0) + (if v2 = 1 then 4 else 0) +
               (if v3 = 1 then 8 else 0) + (if v4 = 1 then 16 else 0) + (if v5 = 1 then 32 else 0) +
               (if v6 = 1 then 64 else 0) + (if v7 = 1 then 128 else 0)
      k < 256 ∧
      natToVec8 k 0 = v0 ∧ natToVec8 k 1 = v1 ∧ natToVec8 k 2 = v2 ∧ natToVec8 k 3 = v3 ∧
      natToVec8 k 4 = v4 ∧ natToVec8 k 5 = v5 ∧ natToVec8 k 6 = v6 ∧ natToVec8 k 7 = v7 := by
    decide
  have h := hdec (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
  have hk : vec8ToNat v =
      (if v 0 = 1 then 1 else 0) + (if v 1 = 1 then 2 else 0) + (if v 2 = 1 then 4 else 0) +
      (if v 3 = 1 then 8 else 0) + (if v 4 = 1 then 16 else 0) + (if v 5 = 1 then 32 else 0) +
      (if v 6 = 1 then 64 else 0) + (if v 7 = 1 then 128 else 0) := by
    unfold vec8ToNat; rw [Fin.sum_univ_eight]; simp
  rw [hk]
  refine ⟨h.1, funext fun i => ?_⟩
  fin_cases i
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2

private def va4 : Fin 8 → ZMod 2 :=
  Pi.single (Fin.castAdd 4 (1 : Fin 4)) 1 + Pi.single (Fin.castAdd 4 (2 : Fin 4)) 1

private def vb4 : Fin 8 → ZMod 2 :=
  Pi.single (Fin.natAdd 4 (1 : Fin 4)) 1 + Pi.single (Fin.natAdd 4 (2 : Fin 4)) 1

private theorem polarForm_mulQuadMask4_va4_vb4 (m : Fin 7 → ZMod 2) :
    polarForm (mulQuadMask 4 4 m) va4 vb4 = m 2 + m 4 := by
  unfold va4 vb4
  rw [map_add (polarForm (mulQuadMask 4 4 m)), LinearMap.add_apply, map_add, map_add,
    polarForm_mulQuadMask_single_cast_nat, polarForm_mulQuadMask_single_cast_nat,
    polarForm_mulQuadMask_single_cast_nat, polarForm_mulQuadMask_single_cast_nat]
  change m 2 + m 3 + (m 3 + m 4) = m 2 + m 4
  calc m 2 + m 3 + (m 3 + m 4) = m 2 + m 4 + (m 3 + m 3) := by ring
    _ = m 2 + m 4 := by rw [z2_add_self, add_zero]

private theorem polarVal_mul_of_inv {d : ℕ} (h g : Z2Fun d) (u v : Fin d → ZMod 2)
    (hu : h u = h 0) (hv : h v = h 0) (huv : h (u + v) = h 0) :
    polarVal (h * g) u v = h 0 * polarVal g u v := by
  unfold polarVal
  simp only [Pi.mul_apply, hu, hv, huv]
  ring

/-- The `S_3`-invariant 6-dimensional mask subspace `Q_6 := {m : Fin 7 → ZMod 2 | m 2 + m 4 = 0}`. -/
private def Q6Sub : Submodule (ZMod 2) (Fin 7 → ZMod 2) where
  carrier := {m | m 2 + m 4 = 0}
  add_mem' := fun {a b} ha hb => by
    change a 2 + b 2 + (a 4 + b 4) = 0
    calc a 2 + b 2 + (a 4 + b 4) = (a 2 + a 4) + (b 2 + b 4) := by ring
      _ = 0 := by rw [ha, hb, add_zero]
  zero_mem' := by change (0 : ZMod 2) + 0 = 0; decide
  smul_mem' := fun r {a} ha => by
    change r * a 2 + r * a 4 = 0
    rw [← mul_add, ha, mul_zero]

/-- The 15-dimensional `S_3`-invariant trap subspace `V_6 := affineSubspace 8 ⊔ mulQuadMaskLM 4 4 '' Q_6 < A_4`. -/
private def V6Sub : Submodule (ZMod 2) (Z2Fun 8) :=
  affineSubspace 8 ⊔ Submodule.map (mulQuadMaskLM 4 4) Q6Sub

private theorem V6Sub_le_A4 : V6Sub ≤ ambientSubspace (polyMulZ2Asym 4 4) := by
  rw [ambientSubspace_polyMulZ2Asym_eq]
  exact sup_le le_sup_left (fun _ ⟨m, _, hm⟩ => Submodule.mem_sup_right ⟨m, hm⟩)

private theorem mem_V6Sub_iff {f : Z2Fun 8} (hf : f ∈ ambientSubspace (polyMulZ2Asym 4 4)) :
    f ∈ V6Sub ↔ polarForm f va4 vb4 = 0 := by
  rw [ambientSubspace_polyMulZ2Asym_eq] at hf
  rcases Submodule.mem_sup.mp hf with ⟨aff, haff, _, ⟨m, rfl⟩, rfl⟩
  have hpf : polarForm (aff + mulQuadMaskLM 4 4 m) va4 vb4 = m 2 + m 4 := by
    rw [polarForm_add, (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) haff)).mpr haff,
      zero_add]
    exact polarForm_mulQuadMask4_va4_vb4 m
  constructor
  · intro hV6
    rcases Submodule.mem_sup.mp hV6 with ⟨aff', haff', _, ⟨m', hm', rfl⟩, heq⟩
    have hpf' : polarForm (aff' + mulQuadMaskLM 4 4 m') va4 vb4 = m' 2 + m' 4 := by
      rw [polarForm_add, (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) haff')).mpr haff',
        zero_add]
      exact polarForm_mulQuadMask4_va4_vb4 m'
    rw [← heq, hpf']
    exact hm'
  · intro h0
    rw [hpf] at h0
    exact Submodule.add_mem_sup haff ⟨m, h0, rfl⟩

private theorem not_A4_le_V6Sub : ¬ ambientSubspace (polyMulZ2Asym 4 4) ≤ V6Sub := by
  intro hle
  have hmem : mulQuadMask 4 4 (Pi.single 2 1) ∈ ambientSubspace (polyMulZ2Asym 4 4) := by
    rw [ambientSubspace_polyMulZ2Asym_eq]
    exact Submodule.mem_sup_right ⟨Pi.single 2 1, rfl⟩
  have h0 := (mem_V6Sub_iff hmem).mp (hle hmem)
  rw [polarForm_mulQuadMask4_va4_vb4] at h0
  simp at h0

private theorem Q6Sub_eq_span_E6 {m : Fin 7 → ZMod 2} (hm : m ∈ Q6Sub) :
    ∃ c : Fin 8 → ZMod 2, c 6 = 0 ∧ c 7 = 0 ∧ m = ∑ p : Fin 8, c p • maskE8 4 4 p := by
  have hm4 : m 4 = m 2 := (z2_eq_of_add_eq_zero hm).symm
  let c : Fin 8 → ZMod 2 := ![m 0 + m 2, m 1 + m 3, m 6 + m 2, m 5 + m 3, m 2, m 3 + m 2, 0, 0]
  have hE : ∀ k : Fin 7,
      (∑ p : Fin 8, c p • maskE8 4 4 p) k =
        c 0 * maskE8 4 4 0 k + c 1 * maskE8 4 4 1 k + c 2 * maskE8 4 4 2 k +
        c 3 * maskE8 4 4 3 k + c 4 * maskE8 4 4 4 k + c 5 * maskE8 4 4 5 k := fun k => by
    simp only [Finset.sum_apply, Fin.sum_univ_eight, Pi.smul_apply, smul_eq_mul, c,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero]
  have hm0 : ∀ k : Fin 7, maskE8 4 4 0 k = natToMask4 0x01 k := by decide
  have hm1 : ∀ k : Fin 7, maskE8 4 4 1 k = natToMask4 0x02 k := by decide
  have hm2 : ∀ k : Fin 7, maskE8 4 4 2 k = natToMask4 0x40 k := by decide
  have hm3 : ∀ k : Fin 7, maskE8 4 4 3 k = natToMask4 0x20 k := by decide
  have hm4' : ∀ k : Fin 7, maskE8 4 4 4 k = natToMask4 0x7f k := by decide
  have hm5 : ∀ k : Fin 7, maskE8 4 4 5 k = natToMask4 0x2a k := by decide
  refine ⟨c, rfl, rfl, funext fun k => ?_⟩
  rw [hE k, hm0 k, hm1 k, hm2 k, hm3 k, hm4' k, hm5 k]
  fin_cases k
  · change m 0 = c 0 * 1 + c 1 * 0 + c 2 * 0 + c 3 * 0 + c 4 * 1 + c 5 * 0
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, add_zero]
    calc m 0 = m 0 + (m 2 + m 2) := by rw [z2_add_self, add_zero]
      _ = _ := by ring
  · change m 1 = c 0 * 0 + c 1 * 1 + c 2 * 0 + c 3 * 0 + c 4 * 1 + c 5 * 1
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, add_zero, zero_add]
    calc m 1 = m 1 + (m 3 + m 3) + (m 2 + m 2) := by rw [z2_add_self, z2_add_self, add_zero, add_zero]
      _ = _ := by ring
  · change m 2 = c 0 * 0 + c 1 * 0 + c 2 * 0 + c 3 * 0 + c 4 * 1 + c 5 * 0
    simp [c]
  · change m 3 = c 0 * 0 + c 1 * 0 + c 2 * 0 + c 3 * 0 + c 4 * 1 + c 5 * 1
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, add_zero, zero_add]
    calc m 3 = m 3 + (m 2 + m 2) := by rw [z2_add_self, add_zero]
      _ = _ := by ring
  · change m 4 = c 0 * 0 + c 1 * 0 + c 2 * 0 + c 3 * 0 + c 4 * 1 + c 5 * 0
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, add_zero, zero_add]
    exact hm4
  · change m 5 = c 0 * 0 + c 1 * 0 + c 2 * 0 + c 3 * 1 + c 4 * 1 + c 5 * 1
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, add_zero, zero_add]
    calc m 5 = m 5 + (m 3 + m 3) + (m 2 + m 2) := by rw [z2_add_self, z2_add_self, add_zero, add_zero]
      _ = _ := by ring
  · change m 6 = c 0 * 0 + c 1 * 0 + c 2 * 1 + c 3 * 0 + c 4 * 1 + c 5 * 0
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, add_zero, zero_add]
    calc m 6 = m 6 + (m 2 + m 2) := by rw [z2_add_self, add_zero]
      _ = _ := by ring

private theorem V6Sub_char {h : Z2Fun 8} (hh : h ∈ V6Sub) :
    ∃ (aff : Z2Fun 8) (c : Fin 8 → ZMod 2),
      aff ∈ affineSubspace 8 ∧ c 6 = 0 ∧ c 7 = 0 ∧
      h = aff + mulQuadMask 4 4 (∑ p : Fin 8, c p • maskE8 4 4 p) := by
  rcases Submodule.mem_sup.mp hh with ⟨aff, haff, _, ⟨m, hm, rfl⟩, rfl⟩
  obtain ⟨c, h6, h7, rfl⟩ := Q6Sub_eq_span_E6 hm
  exact ⟨aff, c, haff, h6, h7, rfl⟩

private theorem A4_revEquiv {f : Z2Fun 8} (hf : f ∈ ambientSubspace (polyMulZ2Asym 4 4)) :
    (fun x => f (revEquiv 4 x)) ∈ ambientSubspace (polyMulZ2Asym 4 4) :=
  auto_mem_ambient_of_mem (revEquiv 4) (fun k => by
    have heq : (fun x => polyMulZ2Asym 4 4 (revEquiv 4 x) k) =
        fun x => polyMulZ2Asym 4 4 x ⟨6 - k.val, by have := k.isLt; omega⟩ :=
      funext fun x => polyMulZ2Asym_revEquiv x k
    rw [heq]; exact Submodule.mem_sup_right (Submodule.subset_span ⟨_, rfl⟩)) hf

private theorem A4_shiftEquiv {f : Z2Fun 8} (hf : f ∈ ambientSubspace (polyMulZ2Asym 4 4)) :
    (fun x => f (shiftEquiv 4 x)) ∈ ambientSubspace (polyMulZ2Asym 4 4) :=
  auto_mem_ambient_of_mem (shiftEquiv 4) (polyMulZ2Asym_shiftEquiv_mem_ambient (by omega)) hf

private theorem Vstar_A4_revEquiv {f : Z2Fun 8} (hf : f ∈ Vstar (ambientSubspace (polyMulZ2Asym 4 4))) :
    (fun x => f (revEquiv 4 x)) ∈ Vstar (ambientSubspace (polyMulZ2Asym 4 4)) :=
  auto_mem_Vtrap (revEquiv 4) (fun k => by
    have heq : (fun x => polyMulZ2Asym 4 4 (revEquiv 4 x) k) =
        fun x => polyMulZ2Asym 4 4 x ⟨6 - k.val, by have := k.isLt; omega⟩ :=
      funext fun x => polyMulZ2Asym_revEquiv x k
    rw [heq]; exact Submodule.mem_sup_right (Submodule.subset_span ⟨_, rfl⟩)) hf

private theorem Vstar_A4_shiftEquiv {f : Z2Fun 8} (hf : f ∈ Vstar (ambientSubspace (polyMulZ2Asym 4 4))) :
    (fun x => f (shiftEquiv 4 x)) ∈ Vstar (ambientSubspace (polyMulZ2Asym 4 4)) :=
  auto_mem_Vtrap (shiftEquiv 4) (polyMulZ2Asym_shiftEquiv_mem_ambient (by omega)) hf

private theorem mulQuadMask_shiftEquiv_4_CInf' (x : Fin 8 → ZMod 2) :
    mulQuadMask 4 4 (maskE8 4 4 3) (shiftEquiv 4 x) = mulQuadMask 4 4 (maskE8 4 4 3) x := by
  have h5 : ∀ y : Fin 8 → ZMod 2, mulQuadMask 4 4 (maskE8 4 4 3) y = polyMulZ2Asym 4 4 y ⟨5, by decide⟩ := fun y => by
    unfold mulQuadMask; rw [Fin.sum_univ_seven]; simp [maskE8]
  rw [h5, h5, polyMulZ2Asym_eq_polyMul_coeff, polyMulZ2Asym_eq_polyMul_coeff,
    vecToPoly_shiftEquiv_left, vecToPoly_shiftEquiv_right, ← Polynomial.mul_comp]
  set C := vecToPoly 4 (fun i => x (Fin.castAdd 4 i)) * vecToPoly 4 (fun j => x (Fin.natAdd 4 j))
  have hC_sum : C = ∑ k : Fin 7, Polynomial.C (C.coeff k.val) * Polynomial.X ^ k.val :=
    poly_eq_sum_fin C (polyMul_natDegree_lt (n := 4) (by omega) x)
  conv_lhs => rw [hC_sum, Polynomial.sum_comp]
  rw [← Polynomial.lcoeff_apply, map_sum]
  have hp2 : (Polynomial.X + (1 : Polynomial (ZMod 2))) ^ 2 = Polynomial.X ^ 2 + 1 := by
    have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
      rw [show (2 : Polynomial (ZMod 2)) = Polynomial.C (2 : ZMod 2) from rfl, show (2 : ZMod 2) = 0 by decide, map_zero]
    calc (Polynomial.X + 1) ^ 2 = Polynomial.X ^ 2 + 2 * Polynomial.X + 1 := by ring
      _ = Polynomial.X ^ 2 + 1 := by rw [h2, zero_mul, add_zero]
  have hp4 : (Polynomial.X + (1 : Polynomial (ZMod 2))) ^ 4 = Polynomial.X ^ 4 + 1 := by
    have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
      rw [show (2 : Polynomial (ZMod 2)) = Polynomial.C (2 : ZMod 2) from rfl, show (2 : ZMod 2) = 0 by decide, map_zero]
    calc (Polynomial.X + 1) ^ 4 = ((Polynomial.X + 1) ^ 2) ^ 2 := by ring
      _ = (Polynomial.X ^ 2 + 1) ^ 2 := by rw [hp2]
      _ = Polynomial.X ^ 4 + 2 * Polynomial.X ^ 2 + 1 := by ring
      _ = Polynomial.X ^ 4 + 1 := by rw [h2, zero_mul, add_zero]
  have hterm : ∀ k : Fin 7, ((Polynomial.C (C.coeff k.val) * Polynomial.X ^ k.val).comp (Polynomial.X + 1)).coeff 5 =
      if k = ⟨5, by decide⟩ then C.coeff 5 else 0 := fun k => by
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.coeff_C_mul]
    fin_cases k
    · simp [Polynomial.coeff_one]
    · simp [Polynomial.coeff_X, Polynomial.coeff_one]
    · rw [hp2]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
    · rw [show (Polynomial.X + (1 : Polynomial (ZMod 2))) ^ 3 = (Polynomial.X + 1) ^ 2 * (Polynomial.X + 1) by ring, hp2]
      rw [show (Polynomial.X ^ 2 + (1 : Polynomial (ZMod 2))) * (Polynomial.X + 1) = Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 by ring]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
    · rw [hp4]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
    · rw [show (Polynomial.X + (1 : Polynomial (ZMod 2))) ^ 5 = (Polynomial.X + 1) ^ 4 * (Polynomial.X + 1) by ring, hp4]
      rw [show (Polynomial.X ^ 4 + (1 : Polynomial (ZMod 2))) * (Polynomial.X + 1) = Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X + 1 by ring]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
    · rw [show (Polynomial.X + (1 : Polynomial (ZMod 2))) ^ 6 = (Polynomial.X + 1) ^ 4 * (Polynomial.X + 1) ^ 2 by ring, hp4, hp2]
      rw [show (Polynomial.X ^ 4 + (1 : Polynomial (ZMod 2))) * (Polynomial.X ^ 2 + 1) = Polynomial.X ^ 6 + Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1 by ring]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  simp_rw [Polynomial.lcoeff_apply, hterm]; simp

private theorem V6Sub_revEquiv {f : Z2Fun 8} (hf : f ∈ V6Sub) :
    (fun x => f (revEquiv 4 x)) ∈ V6Sub := by
  rcases V6Sub_char hf with ⟨aff, c, haff, h6, h7, rfl⟩
  have hA : (fun x => (aff + mulQuadMask 4 4 (∑ p : Fin 8, c p • maskE8 4 4 p)) (revEquiv 4 x)) ∈
      ambientSubspace (polyMulZ2Asym 4 4) := A4_revEquiv (V6Sub_le_A4 hf)
  rw [mem_V6Sub_iff hA]
  have hrev_v : revEquiv 4 va4 = va4 ∧ revEquiv 4 vb4 = vb4 := by
    constructor <;> funext i <;> fin_cases i <;> simp [revEquiv, va4, vb4]
  have hq : (aff + mulQuadMask 4 4 (∑ p : Fin 8, c p • maskE8 4 4 p)) ∈ polySubspace 8 2 :=
    ambientSubspace_polyMulZ2Asym_le_poly2 4 4 (V6Sub_le_A4 hf)
  have heq : (fun x => (aff + mulQuadMask 4 4 (∑ p : Fin 8, c p • maskE8 4 4 p)) (revEquiv 4 x)) =
      fun x => (aff + mulQuadMask 4 4 (∑ p : Fin 8, c p • maskE8 4 4 p)) ((revEquiv 4).toLinearMap x + 0) := by
    funext x; simp
  rw [heq, polarForm_eq_polarVal (comp_affine_mem_polySubspace hq (revEquiv 4).toLinearMap 0)]
  unfold polarVal
  simp only [map_add, map_zero, add_zero, LinearEquiv.coe_toLinearMap, hrev_v.1, hrev_v.2]
  change polarVal (aff + mulQuadMask 4 4 (∑ p : Fin 8, c p • maskE8 4 4 p)) va4 vb4 = 0
  rw [← polarForm_eq_polarVal hq]
  exact (mem_V6Sub_iff (V6Sub_le_A4 hf)).mp hf

private theorem V6Sub_shiftEquiv {f : Z2Fun 8} (hf : f ∈ V6Sub) :
    (fun x => f (shiftEquiv 4 x)) ∈ V6Sub := by
  rcases V6Sub_char hf with ⟨aff, c, haff, h6, h7, rfl⟩
  have hfun : (fun x => (aff + mulQuadMask 4 4 (∑ p : Fin 8, c p • maskE8 4 4 p)) (shiftEquiv 4 x)) =
      (fun x => aff (shiftEquiv 4 x)) +
      mulQuadMask 4 4 (c 0 • maskE8 4 4 4 + c 1 • maskE8 4 4 5 + c 2 • maskE8 4 4 2 +
        c 3 • maskE8 4 4 3 + c 4 • maskE8 4 4 0 + c 5 • maskE8 4 4 1) := by
    funext x
    simp only [Pi.add_apply]
    congr 1
    change (mulQuadMaskLM 4 4 (∑ p : Fin 8, c p • maskE8 4 4 p)) (shiftEquiv 4 x) =
      (mulQuadMaskLM 4 4 _) x
    rw [map_sum, Fin.sum_univ_eight]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h6, h7, zero_mul, add_zero]
    change c 0 * mulQuadMask 4 4 (maskC0 4 4) (shiftEquiv 4 x) +
      c 1 * mulQuadMask 4 4 (maskE8 4 4 1) (shiftEquiv 4 x) +
      c 2 * mulQuadMask 4 4 (maskCInf 4 4) (shiftEquiv 4 x) +
      c 3 * mulQuadMask 4 4 (maskE8 4 4 3) (shiftEquiv 4 x) +
      c 4 * mulQuadMask 4 4 (maskC1 4 4) (shiftEquiv 4 x) +
      c 5 * mulQuadMask 4 4 (maskE8 4 4 5) (shiftEquiv 4 x) = _
    rw [mulQuadMask_shiftEquiv_C0 (by omega), mulQuadMask_shiftEquiv_C0' (by omega),
      mulQuadMask_shiftEquiv_CInf (by omega), mulQuadMask_shiftEquiv_4_CInf',
      mulQuadMask_shiftEquiv_C1 (by omega), mulQuadMask_shiftEquiv_C1' (by omega)]
    rfl
  rw [hfun]
  refine Submodule.add_mem_sup (by simpa using comp_affine_mem_polySubspace haff (shiftEquiv 4).toLinearMap 0) ?_
  refine ⟨_, ?_, rfl⟩
  change (c 0 • maskE8 4 4 4 + c 1 • maskE8 4 4 5 + c 2 • maskE8 4 4 2 +
    c 3 • maskE8 4 4 3 + c 4 • maskE8 4 4 0 + c 5 • maskE8 4 4 1) 2 +
    (c 0 • maskE8 4 4 4 + c 1 • maskE8 4 4 5 + c 2 • maskE8 4 4 2 +
    c 3 • maskE8 4 4 3 + c 4 • maskE8 4 4 0 + c 5 • maskE8 4 4 1) 4 = 0
  simp [maskE8, z2_add_self]

/-! #### Exact `H1(4)` & `H2(4)` Rank Classification + `n = 4` Case 1 -/

private def pairs4 : Fin 6 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 1) | ⟨1, _⟩ => (0, 2) | ⟨2, _⟩ => (0, 3)
  | ⟨3, _⟩ => (1, 2) | ⟨4, _⟩ => (1, 3) | _      => (2, 3)

private def triples4 : Fin 4 → Fin 4 × Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 1, 2) | ⟨1, _⟩ => (0, 1, 3) | ⟨2, _⟩ => (0, 2, 3) | _ => (1, 2, 3)

private def det2Mat4 (H : Matrix (Fin 4) (Fin 4) (ZMod 2)) (r c : Fin 4 × Fin 4) : ZMod 2 :=
  H r.1 c.1 * H r.2 c.2 + H r.1 c.2 * H r.2 c.1

private def det3Mat4 (H : Matrix (Fin 4) (Fin 4) (ZMod 2)) (r c : Fin 4 × Fin 4 × Fin 4) : ZMod 2 :=
  H r.1 c.1 * (H r.2.1 c.2.1 * H r.2.2 c.2.2 + H r.2.1 c.2.2 * H r.2.2 c.2.1) +
  H r.1 c.2.1 * (H r.2.1 c.1 * H r.2.2 c.2.2 + H r.2.1 c.2.2 * H r.2.2 c.1) +
  H r.1 c.2.2 * (H r.2.1 c.1 * H r.2.2 c.2.1 + H r.2.1 c.2.1 * H r.2.2 c.1)

private theorem matrix_rank_ge_two_of_minor2 {H : Matrix (Fin 4) (Fin 4) (ZMod 2)}
    (r c : Fin 4 × Fin 4) (hdet : det2Mat4 H r c = 1) : 2 ≤ Matrix.rank H := by
  let v : Fin 2 → LinearMap.range H.mulVecLin := fun i =>
    if i = 0 then ⟨H.mulVec (Pi.single c.1 1), ⟨Pi.single c.1 1, rfl⟩⟩
    else ⟨H.mulVec (Pi.single c.2 1), ⟨Pi.single c.2 1, rfl⟩⟩
  have hli : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hr1 : g 0 * H r.1 c.1 + g 1 * H r.1 c.2 = 0 := by
      have h := congrFun (congrArg Subtype.val hg) r.1
      rw [Fin.sum_univ_two] at h
      simpa [v, Matrix.mulVec_single, mul_comm] using h
    have hr2 : g 0 * H r.2 c.1 + g 1 * H r.2 c.2 = 0 := by
      have h := congrFun (congrArg Subtype.val hg) r.2
      rw [Fin.sum_univ_two] at h
      simpa [v, Matrix.mulVec_single, mul_comm] using h
    have hsol : ∀ a11 a12 a21 a22 x y : ZMod 2,
        a11 * a22 + a12 * a21 = 1 → x * a11 + y * a12 = 0 → x * a21 + y * a22 = 0 → x = 0 ∧ y = 0 := by
      decide
    have h0 := hsol (H r.1 c.1) (H r.1 c.2) (H r.2 c.1) (H r.2 c.2) (g 0) (g 1) hdet hr1 hr2
    intro i; fin_cases i; exact h0.1; exact h0.2
  have hcard := hli.fintype_card_le_finrank
  simpa [Matrix.rank] using hcard

private theorem z2_det3_ker_zero (a11 a12 a13 a21 a22 a23 a31 a32 a33 x y z : ZMod 2)
    (hdet : a11 * (a22 * a33 + a23 * a32) + a12 * (a21 * a33 + a23 * a31) + a13 * (a21 * a32 + a22 * a31) = 1)
    (h1 : x * a11 + y * a12 + z * a13 = 0)
    (h2 : x * a21 + y * a22 + z * a23 = 0)
    (h3 : x * a31 + y * a32 + z * a33 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx : x = 0 := by
    let c1 := a22 * a33 + a23 * a32
    let c2 := a12 * a33 + a13 * a32
    let c3 := a12 * a23 + a13 * a22
    have hcy : c1 * a12 + c2 * a22 + c3 * a32 = 0 := by
      calc c1 * a12 + c2 * a22 + c3 * a32
          = (a12 * a22 * a33 + a12 * a22 * a33) + (a12 * a23 * a32 + a12 * a23 * a32) +
            (a13 * a22 * a32 + a13 * a22 * a32) := by simp only [c1, c2, c3]; ring
        _ = 0 := by simp only [z2_add_self, add_zero]
    have hcz : c1 * a13 + c2 * a23 + c3 * a33 = 0 := by
      calc c1 * a13 + c2 * a23 + c3 * a33
          = (a13 * a22 * a33 + a13 * a22 * a33) + (a13 * a23 * a32 + a13 * a23 * a32) +
            (a12 * a23 * a33 + a12 * a23 * a33) := by simp only [c1, c2, c3]; ring
        _ = 0 := by simp only [z2_add_self, add_zero]
    have hcx : c1 * a11 + c2 * a21 + c3 * a31 = 1 := by
      rw [← hdet]; simp only [c1, c2, c3]; ring
    calc x = (c1 * a11 + c2 * a21 + c3 * a31) * x + (c1 * a12 + c2 * a22 + c3 * a32) * y +
             (c1 * a13 + c2 * a23 + c3 * a33) * z := by rw [hcx, hcy, hcz, one_mul, zero_mul, zero_mul, add_zero, add_zero]
      _ = c1 * (x * a11 + y * a12 + z * a13) + c2 * (x * a21 + y * a22 + z * a23) +
          c3 * (x * a31 + y * a32 + z * a33) := by ring
      _ = 0 := by rw [h1, h2, h3]; ring
  have hy : y = 0 := by
    let c1 := a21 * a33 + a23 * a31
    let c2 := a11 * a33 + a13 * a31
    let c3 := a11 * a23 + a13 * a21
    have hcx : c1 * a11 + c2 * a21 + c3 * a31 = 0 := by
      calc c1 * a11 + c2 * a21 + c3 * a31
          = (a11 * a21 * a33 + a11 * a21 * a33) + (a11 * a23 * a31 + a11 * a23 * a31) +
            (a13 * a21 * a31 + a13 * a21 * a31) := by simp only [c1, c2, c3]; ring
        _ = 0 := by simp only [z2_add_self, add_zero]
    have hcz : c1 * a13 + c2 * a23 + c3 * a33 = 0 := by
      calc c1 * a13 + c2 * a23 + c3 * a33
          = (a13 * a21 * a33 + a13 * a21 * a33) + (a13 * a23 * a31 + a13 * a23 * a31) +
            (a11 * a23 * a33 + a11 * a23 * a33) := by simp only [c1, c2, c3]; ring
        _ = 0 := by simp only [z2_add_self, add_zero]
    have hcy : c1 * a12 + c2 * a22 + c3 * a32 = 1 := by
      rw [← hdet]; simp only [c1, c2, c3]; ring
    calc y = (c1 * a11 + c2 * a21 + c3 * a31) * x + (c1 * a12 + c2 * a22 + c3 * a32) * y +
             (c1 * a13 + c2 * a23 + c3 * a33) * z := by rw [hcx, hcy, hcz, one_mul, zero_mul, zero_mul, zero_add, add_zero]
      _ = c1 * (x * a11 + y * a12 + z * a13) + c2 * (x * a21 + y * a22 + z * a23) +
          c3 * (x * a31 + y * a32 + z * a33) := by ring
      _ = 0 := by rw [h1, h2, h3]; ring
  have hz : z = 0 := by
    let c1 := a21 * a32 + a22 * a31
    let c2 := a11 * a32 + a12 * a31
    let c3 := a11 * a22 + a12 * a21
    have hcx : c1 * a11 + c2 * a21 + c3 * a31 = 0 := by
      calc c1 * a11 + c2 * a21 + c3 * a31
          = (a11 * a21 * a32 + a11 * a21 * a32) + (a11 * a22 * a31 + a11 * a22 * a31) +
            (a12 * a21 * a31 + a12 * a21 * a31) := by simp only [c1, c2, c3]; ring
        _ = 0 := by simp only [z2_add_self, add_zero]
    have hcy : c1 * a12 + c2 * a22 + c3 * a32 = 0 := by
      calc c1 * a12 + c2 * a22 + c3 * a32
          = (a12 * a21 * a32 + a12 * a21 * a32) + (a12 * a22 * a31 + a12 * a22 * a31) +
            (a11 * a22 * a32 + a11 * a22 * a32) := by simp only [c1, c2, c3]; ring
        _ = 0 := by simp only [z2_add_self, add_zero]
    have hcz : c1 * a13 + c2 * a23 + c3 * a33 = 1 := by
      rw [← hdet]; simp only [c1, c2, c3]; ring
    calc z = (c1 * a11 + c2 * a21 + c3 * a31) * x + (c1 * a12 + c2 * a22 + c3 * a32) * y +
             (c1 * a13 + c2 * a23 + c3 * a33) * z := by rw [hcx, hcy, hcz, one_mul, zero_mul, zero_mul, zero_add, zero_add]
      _ = c1 * (x * a11 + y * a12 + z * a13) + c2 * (x * a21 + y * a22 + z * a23) +
          c3 * (x * a31 + y * a32 + z * a33) := by ring
      _ = 0 := by rw [h1, h2, h3]; ring
  exact ⟨hx, hy, hz⟩

private theorem matrix_rank_ge_three_of_minor3 {H : Matrix (Fin 4) (Fin 4) (ZMod 2)}
    (r c : Fin 4 × Fin 4 × Fin 4) (hdet : det3Mat4 H r c = 1) : 3 ≤ Matrix.rank H := by
  let v : Fin 3 → LinearMap.range H.mulVecLin := fun i =>
    if i = 0 then ⟨H.mulVec (Pi.single c.1 1), ⟨Pi.single c.1 1, rfl⟩⟩
    else if i = 1 then ⟨H.mulVec (Pi.single c.2.1 1), ⟨Pi.single c.2.1 1, rfl⟩⟩
    else ⟨H.mulVec (Pi.single c.2.2 1), ⟨Pi.single c.2.2 1, rfl⟩⟩
  have hli : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hr1 : g 0 * H r.1 c.1 + g 1 * H r.1 c.2.1 + g 2 * H r.1 c.2.2 = 0 := by
      have h := congrFun (congrArg Subtype.val hg) r.1
      rw [Fin.sum_univ_three] at h
      simpa [v, Matrix.mulVec_single, mul_comm] using h
    have hr2 : g 0 * H r.2.1 c.1 + g 1 * H r.2.1 c.2.1 + g 2 * H r.2.1 c.2.2 = 0 := by
      have h := congrFun (congrArg Subtype.val hg) r.2.1
      rw [Fin.sum_univ_three] at h
      simpa [v, Matrix.mulVec_single, mul_comm] using h
    have hr3 : g 0 * H r.2.2 c.1 + g 1 * H r.2.2 c.2.1 + g 2 * H r.2.2 c.2.2 = 0 := by
      have h := congrFun (congrArg Subtype.val hg) r.2.2
      rw [Fin.sum_univ_three] at h
      simpa [v, Matrix.mulVec_single, mul_comm] using h
    have h0 := z2_det3_ker_zero (H r.1 c.1) (H r.1 c.2.1) (H r.1 c.2.2)
      (H r.2.1 c.1) (H r.2.1 c.2.1) (H r.2.1 c.2.2) (H r.2.2 c.1) (H r.2.2 c.2.1) (H r.2.2 c.2.2)
      (g 0) (g 1) (g 2) hdet hr1 hr2 hr3
    intro i; fin_cases i; exact h0.1; exact h0.2.1; exact h0.2.2
  have hcard := hli.fintype_card_le_finrank
  simpa [Matrix.rank] using hcard

private def h1Mask4 (k : ℕ) : Bool :=
  k == 0 || k == 0x01 || k == 0x40 || k == 0x7f

private def h2Mask4 (k : ℕ) : Bool :=
  k == 0 || k == 0x01 || k == 0x02 || k == 0x03 || k == 0x20 || k == 0x2a || k == 0x36 || k == 0x3f ||
  k == 0x40 || k == 0x41 || k == 0x55 || k == 0x5b || k == 0x60 || k == 0x6d || k == 0x7e || k == 0x7f

private def qstarMask4 (k : ℕ) : Bool :=
  k == 0 || k == 0x01 || k == 0x3e || k == 0x3f || k == 0x40 || k == 0x41 || k == 0x7e || k == 0x7f

private theorem hankel4_not_h1_minor2 :
    ∀ k : Fin 128, h1Mask4 k.val = true ∨
      ∃ ri ci : Fin 6, det2Mat4 (hankelMat 4 4 (natToMask4 k.val)) (pairs4 ri) (pairs4 ci) = 1 := by
  decide

private theorem hankel4_not_h2_minor3 :
    ∀ k : Fin 128, h2Mask4 k.val = true ∨
      ∃ ri ci : Fin 4, det3Mat4 (hankelMat 4 4 (natToMask4 k.val)) (triples4 ri) (triples4 ci) = 1 := by
  decide

private theorem mask4_h1_of_rank_le_one {m : Fin 7 → ZMod 2} (hrk : Matrix.rank (hankelMat 4 4 m) ≤ 1) :
    h1Mask4 (mask4ToNat m) = true := by
  have hspec := mask4ToNat_spec m
  rcases hankel4_not_h1_minor2 ⟨mask4ToNat m, hspec.1⟩ with h | ⟨ri, ci, hdet⟩
  · exact h
  · rw [hspec.2] at hdet
    have := matrix_rank_ge_two_of_minor2 (pairs4 ri) (pairs4 ci) hdet
    omega

private theorem mask4_h2_of_rank_le_two {m : Fin 7 → ZMod 2} (hrk : Matrix.rank (hankelMat 4 4 m) ≤ 2) :
    h2Mask4 (mask4ToNat m) = true := by
  have hspec := mask4ToNat_spec m
  rcases hankel4_not_h2_minor3 ⟨mask4ToNat m, hspec.1⟩ with h | ⟨ri, ci, hdet⟩
  · exact h
  · rw [hspec.2] at hdet
    have := matrix_rank_ge_three_of_minor3 (triples4 ri) (triples4 ci) hdet
    omega

private theorem Vstar_A4_le_V6Sub : Vstar (ambientSubspace (polyMulZ2Asym 4 4)) ≤ V6Sub := by
  rw [Vstar, Vtrap, Submodule.span_le]
  rintro f ⟨hfA, hfrk⟩
  have hfA' := hfA
  rw [ambientSubspace_polyMulZ2Asym_eq] at hfA'
  rcases Submodule.mem_sup.mp hfA' with ⟨aff, haff, _, ⟨m, rfl⟩, rfl⟩
  have hmrk : Matrix.rank (hankelMat 4 4 m) ≤ 1 := by
    have hrk : polarRank (mulQuadMask 4 4 m) ≤ 2 := by
      change polarRank (aff + mulQuadMask 4 4 m) ≤ 2 at hfrk
      rw [add_comm aff, polarRank_add_affine _ haff] at hfrk; exact hfrk
    rw [polarRank_mulQuadMask] at hrk; omega
  have hh1 := mask4_h1_of_rank_le_one hmrk
  have hQ6 : ∀ k : Fin 128, h1Mask4 k.val = true → natToMask4 k.val 2 + natToMask4 k.val 4 = 0 := by decide
  have hspec := mask4ToNat_spec m
  have hmQ6 : m ∈ Q6Sub := by
    change m 2 + m 4 = 0
    have h0 := hQ6 ⟨mask4ToNat m, hspec.1⟩ hh1
    rwa [hspec.2] at h0
  exact Submodule.add_mem_sup haff ⟨m, hmQ6, rfl⟩

private theorem mask4_h2_not_Q6_eq {m : Fin 7 → ZMod 2}
    (hrk : Matrix.rank (hankelMat 4 4 m) ≤ 2) (hnotQ6 : m ∉ Q6Sub) :
    mask4ToNat m = 0x5b ∨ mask4ToNat m = 0x6d := by
  have hh2 := mask4_h2_of_rank_le_two hrk
  have hspec := mask4ToNat_spec m
  have hdec : ∀ k : Fin 128, h2Mask4 k.val = true → natToMask4 k.val 2 + natToMask4 k.val 4 ≠ 0 →
      k.val = 0x5b ∨ k.val = 0x6d := by decide
  have hne : natToMask4 (mask4ToNat m) 2 + natToMask4 (mask4ToNat m) 4 ≠ 0 := by
    rw [hspec.2]; exact hnotQ6
  exact hdec ⟨mask4ToNat m, hspec.1⟩ hh2 hne

private def dot7Nat (a b : ℕ) : ZMod 2 :=
  ∑ i : Fin 7, natToMask4 a i * natToMask4 b i

private def case1Pair4 (k : ℕ) : ℕ × ℕ :=
  if k == 0x02 || k == 0x03 then (0x0c, 0x14)
  else if k == 0x20 || k == 0x60 then (0x06, 0x0a)
  else if k == 0x2a || k == 0x55 then (0x0a, 0x14)
  else (0x12, 0x24)

private theorem case1Pair4_ok :
    ∀ k₀ : Fin 128, h2Mask4 k₀.val = true → qstarMask4 k₀.val = false →
      let (l1, l2) := case1Pair4 k₀.val
      l1 < 128 ∧ l2 < 128 ∧ l1 ≠ 0 ∧ l2 ≠ 0 ∧ l1 ≠ l2 ∧
      (∀ q : Fin 128, qstarMask4 q.val = true → dot7Nat l1 q.val = 0 ∧ dot7Nat l2 q.val = 0) ∧
      (∀ m : Fin 128, h2Mask4 m.val = true → h2Mask4 (m.val ^^^ k₀.val) = true →
        dot7Nat l1 m.val = 0 ∧ dot7Nat l2 m.val = 0) := by
  decide

private theorem mask4ToNat_natToMask4 :
    ∀ k : Fin 128, mask4ToNat (natToMask4 k.val) = k.val := by
  decide

private theorem mask4ToNat_add_eq_xor (m₁ m₂ : Fin 7 → ZMod 2) :
    mask4ToNat (m₁ + m₂) = mask4ToNat m₁ ^^^ mask4ToNat m₂ := by
  have h1 := mask4ToNat_spec m₁
  have h2 := mask4ToNat_spec m₂
  set a := mask4ToNat m₁
  set b := mask4ToNat m₂
  have hxor_lt : a ^^^ b < 128 := Nat.xor_lt_two_pow (n := 7) h1.1 h2.1
  have hbit : ∀ i : Fin 7, natToMask4 (a ^^^ b) i = (m₁ + m₂) i := by
    intro i
    have hm1 : m₁ i = natToMask4 a i := (congrFun h1.2 i).symm
    have hm2 : m₂ i = natToMask4 b i := (congrFun h2.2 i).symm
    simp only [Pi.add_apply, hm1, hm2, natToMask4, natMaskBit]
    have htest : ((a ^^^ b) / 2 ^ i.val) % 2 = ((a / 2 ^ i.val) % 2) ^^^ ((b / 2 ^ i.val) % 2) := by
      have h := Nat.testBit_xor a b i.val
      simp only [Nat.testBit_eq_decide_div_mod_eq] at h
      have ha : a / 2 ^ i.val % 2 < 2 := Nat.mod_lt _ (by positivity)
      have hb : b / 2 ^ i.val % 2 < 2 := Nat.mod_lt _ (by positivity)
      have hab : (a ^^^ b) / 2 ^ i.val % 2 < 2 := Nat.mod_lt _ (by positivity)
      set xa := a / 2 ^ i.val % 2
      set xb := b / 2 ^ i.val % 2
      set xab := (a ^^^ b) / 2 ^ i.val % 2
      interval_cases xa <;> interval_cases xb <;> interval_cases xab <;> simp_all
    rw [htest]
    have ha1 : (a / 2 ^ i.val) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hb1 : (b / 2 ^ i.val) % 2 < 2 := Nat.mod_lt _ (by omega)
    set xa := (a / 2 ^ i.val) % 2
    set xb := (b / 2 ^ i.val) % 2
    interval_cases xa <;> interval_cases xb <;> decide
  have heq : m₁ + m₂ = natToMask4 (a ^^^ b) := (funext hbit).symm
  rw [heq]
  exact mask4ToNat_natToMask4 ⟨a ^^^ b, hxor_lt⟩

private theorem polyMulZ2Asym_4_case1
    {g : ℕ} {z : Fin g → Z2Fun 8} (hz : IsGateSeq z)
    (hA_le : ambientSubspace (polyMulZ2Asym 4 4) ≤ gateSeqSpace z)
    {u₀ v₀ : Z2Fun 8}
    (hu₀ : u₀ ∈ Vstar (ambientSubspace (polyMulZ2Asym 4 4)))
    (hv₀ : v₀ ∈ Vstar (ambientSubspace (polyMulZ2Asym 4 4)))
    (hg₀notA : u₀ * v₀ ∉ ambientSubspace (polyMulZ2Asym 4 4))
    (hW_eq : gateSeqSpace z = ambientSubspace (polyMulZ2Asym 4 4) ⊔ Submodule.span (ZMod 2) {u₀ * v₀})
    (hg₀_quad : u₀ * v₀ ∈ polySubspace 8 2) : False := by
  set A := ambientSubspace (polyMulZ2Asym 4 4)
  set g₀ := u₀ * v₀
  have hQuad : A ≤ polySubspace 8 2 := ambientSubspace_polyMulZ2Asym_le_poly2 4 4
  have hAff : affineSubspace 8 ≤ A := le_sup_left
  obtain ⟨δ, hδ, hδrk⟩ := sharp_quad_prod_rigidity (hQuad (Vtrap_le A 2 hu₀)) (hQuad (Vtrap_le A 2 hv₀)) hg₀_quad
  have hδVstar : δ ∈ Vstar A := by
    rcases hδ with rfl | rfl | rfl
    · exact (Vstar A).zero_mem
    · exact hu₀
    · exact hv₀
  set g' := g₀ + δ
  have hg'_quad : g' ∈ polySubspace 8 2 := (polySubspace 8 2).add_mem hg₀_quad (hQuad (Vtrap_le A 2 hδVstar))
  have hg'_notA : g' ∉ A := by
    intro hmem; apply hg₀notA
    have : g₀ = g' + δ := by funext x; simp only [g', Pi.add_apply]; rw [add_assoc, z2_add_self, add_zero]
    rw [this]; exact A.add_mem hmem (Vtrap_le A 2 hδVstar)
  have hW_eq' : gateSeqSpace z = A ⊔ Submodule.span (ZMod 2) {g'} := by
    rw [hW_eq]; apply le_antisymm
    · refine sup_le le_sup_left (Submodule.span_singleton_le_iff_mem _ _ |>.mpr ?_)
      have : g₀ = δ + g' := by funext x; simp only [g', Pi.add_apply]; rw [add_comm (g₀ x), ← add_assoc, z2_add_self, zero_add]
      rw [this]; exact Submodule.add_mem_sup (Vtrap_le A 2 hδVstar) (Submodule.subset_span rfl)
    · refine sup_le le_sup_left (Submodule.span_singleton_le_iff_mem _ _ |>.mpr ?_)
      have : g' = δ + g₀ := by funext x; simp only [g', Pi.add_apply]; ring
      rw [this]; exact Submodule.add_mem_sup (Vtrap_le A 2 hδVstar) (Submodule.subset_span rfl)
  have hW_quad : gateSeqSpace z ≤ polySubspace 8 2 := by
    rw [hW_eq']; exact sup_le hQuad (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hg'_quad)
  have hW_le_VstarW : gateSeqSpace z ≤ Vstar (gateSeqSpace z) :=
    all_gates_mem_of_isMulClosedIn hz (affineSubspace_le_Vtrap (hAff.trans hA_le) 2) le_rfl (Vstar_isMulClosedIn hW_quad)
  -- Define `S := {m : Fin 7 → ZMod 2 | ∃ aff ∈ affineSubspace 8, polarRank (aff + mulQuadMask 4 4 m + g') ≤ 2}`.
  let S : Set (Fin 7 → ZMod 2) :=
    {m | ∃ aff ∈ affineSubspace 8, polarRank (aff + mulQuadMask 4 4 m + g') ≤ 2}
  -- Every `m₁, m₂ ∈ S` satisfies `m₁ + m₂ ∈ H2(4)`!
  have hS_diff : ∀ m₁ ∈ S, ∀ m₂ ∈ S, h2Mask4 (mask4ToNat (m₁ + m₂)) = true := by
    rintro m₁ ⟨a₁, ha₁, hr₁⟩ m₂ ⟨a₂, ha₂, hr₂⟩
    have hrk4 : polarRank (mulQuadMask 4 4 (m₁ + m₂)) ≤ 4 := by
      have heq : (a₁ + a₂) + mulQuadMask 4 4 (m₁ + m₂) =
          (a₁ + mulQuadMask 4 4 m₁ + g') + (a₂ + mulQuadMask 4 4 m₂ + g') := by
        have hm : mulQuadMask 4 4 (m₁ + m₂) = mulQuadMask 4 4 m₁ + mulQuadMask 4 4 m₂ := map_add (mulQuadMaskLM 4 4) m₁ m₂
        rw [hm]; funext x; simp only [Pi.add_apply]
        calc a₁ x + a₂ x + (mulQuadMask 4 4 m₁ x + mulQuadMask 4 4 m₂ x)
            = a₁ x + a₂ x + (mulQuadMask 4 4 m₁ x + mulQuadMask 4 4 m₂ x) + (g' x + g' x) := by rw [z2_add_self, add_zero]
          _ = _ := by ring
      have hpr := (polarRank_add_le _ _).trans (Nat.add_le_add hr₁ hr₂)
      rw [← heq, add_comm (a₁ + a₂), polarRank_add_affine _ ((affineSubspace 8).add_mem ha₁ ha₂)] at hpr
      exact hpr
    rw [polarRank_mulQuadMask] at hrk4
    exact mask4_h2_of_rank_le_two (by omega)
  -- Find a nonzero functional `ℓ : Fin 7 → ZMod 2` killing BOTH `Q*` AND `S`!
  have hex_orth : ∃ ℓ : Fin 7 → ZMod 2, ℓ ≠ 0 ∧
      (∀ q : Fin 7 → ZMod 2, qstarMask4 (mask4ToNat q) = true → ∑ i : Fin 7, ℓ i * q i = 0) ∧
      (∀ m ∈ S, ∑ i : Fin 7, ℓ i * m i = 0) := by
    by_cases hS_empty : ∀ m, m ∉ S
    · refine ⟨natToMask4 0x0c, by decide, fun q hq => ?_, fun m hm => absurd hm (hS_empty m)⟩
      have hspec := mask4ToNat_spec q
      have hdec : ∀ k : Fin 128, qstarMask4 k.val = true → dot7Nat 0x0c k.val = 0 := by decide
      simpa [dot7Nat, hspec.2] using hdec ⟨mask4ToNat q, hspec.1⟩ hq
    · push Not at hS_empty
      rcases hS_empty with ⟨m_a, hm_a⟩
      by_cases hall_q : ∀ m ∈ S, qstarMask4 (mask4ToNat (m + m_a)) = true
      · -- `S ⊆ m_a + Q*`: take two fixed vectors `0x06, 0x0c ∈ (Q*)^⊥` and pick `(c1, c2) ≠ (0, 0)` killing `m_a`!
        have hq_orth0 : ∀ q : Fin 128, qstarMask4 q.val = true → dot7Nat 0x06 q.val = 0 ∧ dot7Nat 0x0c q.val = 0 := by decide
        let ℓ₁ := natToMask4 0x06
        let ℓ₂ := natToMask4 0x0c
        let v1 := ∑ i : Fin 7, ℓ₁ i * m_a i
        let v2 := ∑ i : Fin 7, ℓ₂ i * m_a i
        let c1 : ZMod 2 := if v1 = 0 then 1 else v2
        let c2 : ZMod 2 := if v1 = 0 then 0 else 1
        have hkill_a : ∑ i : Fin 7, (c1 • ℓ₁ + c2 • ℓ₂) i * m_a i = 0 := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
          change c1 * v1 + c2 * v2 = 0
          rcases z2_eq_zero_or_one v1 with hv1 | hv1 <;> rcases z2_eq_zero_or_one v2 with hv2 | hv2 <;>
            simp [c1, c2, hv1, hv2, z2_add_self]
        have hℓ_ne : c1 • ℓ₁ + c2 • ℓ₂ ≠ 0 := by
          have h1 : ℓ₁ ≠ 0 := by intro h; exact absurd (congrFun h 1) (by decide)
          have h2 : ℓ₂ ≠ 0 := by intro h; exact absurd (congrFun h 2) (by decide)
          have h12 : ℓ₁ + ℓ₂ ≠ 0 := by intro h; exact absurd (congrFun h 1) (by decide)
          rcases z2_eq_zero_or_one v1 with hv1 | hv1 <;> rcases z2_eq_zero_or_one v2 with hv2 | hv2
          · simpa [c1, c2, hv1, hv2] using h1
          · simpa [c1, c2, hv1, hv2] using h1
          · simpa [c1, c2, hv1, hv2] using h2
          · simpa [c1, c2, hv1, hv2] using h12
        refine ⟨c1 • ℓ₁ + c2 • ℓ₂, hℓ_ne, fun q hq => ?_, fun m hm => ?_⟩
        · have hsq := mask4ToNat_spec q
          have ho := hq_orth0 ⟨mask4ToNat q, hsq.1⟩ hq
          have ho1 : ∑ i : Fin 7, ℓ₁ i * q i = 0 := by simpa [ℓ₁, dot7Nat, hsq.2] using ho.1
          have ho2 : ∑ i : Fin 7, ℓ₂ i * q i = 0 := by simpa [ℓ₂, dot7Nat, hsq.2] using ho.2
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, ho1, ho2, mul_zero, add_zero]
        · have hq := hall_q m hm
          set d := m + m_a
          have hsq := mask4ToNat_spec d
          have ho := hq_orth0 ⟨mask4ToNat d, hsq.1⟩ hq
          have ho1 : ∑ i : Fin 7, ℓ₁ i * d i = 0 := by simpa [ℓ₁, dot7Nat, hsq.2] using ho.1
          have ho2 : ∑ i : Fin 7, ℓ₂ i * d i = 0 := by simpa [ℓ₂, dot7Nat, hsq.2] using ho.2
          have hsum : ∑ i : Fin 7, (c1 • ℓ₁ + c2 • ℓ₂) i * d i = 0 := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, ho1, ho2, mul_zero, add_zero]
          have hsp : (∑ i : Fin 7, (c1 • ℓ₁ + c2 • ℓ₂) i * m i) + (∑ i : Fin 7, (c1 • ℓ₁ + c2 • ℓ₂) i * m_a i) = 0 := by
            rw [← Finset.sum_add_distrib]; simpa [d, mul_add] using hsum
          rwa [hkill_a, add_zero] at hsp
      · push Not at hall_q
        rcases hall_q with ⟨m_b, hm_b, hnotq⟩
        have hnotq' : qstarMask4 (mask4ToNat (m_b + m_a)) = false := by
          cases h : qstarMask4 (mask4ToNat (m_b + m_a))
          · rfl
          · exact absurd h hnotq
        set m₀ := m_b + m_a
        have hm₀_h2 : h2Mask4 (mask4ToNat m₀) = true := hS_diff m_b hm_b m_a hm_a
        have hm₀_spec := mask4ToNat_spec m₀
        have hp := case1Pair4_ok ⟨mask4ToNat m₀, hm₀_spec.1⟩ hm₀_h2 hnotq'
        dsimp only at hp
        set l1 := (case1Pair4 (mask4ToNat m₀)).1
        set l2 := (case1Pair4 (mask4ToNat m₀)).2
        rcases hp with ⟨hl1_lt, hl2_lt, hl1_ne, hl2_ne, hl12_ne, hq_orth, hnbr_orth⟩
        let ℓ₁ := natToMask4 l1
        let ℓ₂ := natToMask4 l2
        have hma_spec := mask4ToNat_spec m_a
        -- Pick `(c1, c2) ≠ (0, 0)` so `ℓ := c1 • ℓ₁ + c2 • ℓ₂` kills `m_a`!
        let v1 := ∑ i : Fin 7, ℓ₁ i * m_a i
        let v2 := ∑ i : Fin 7, ℓ₂ i * m_a i
        let c1 : ZMod 2 := if v1 = 0 then 1 else v2
        let c2 : ZMod 2 := if v1 = 0 then 0 else 1
        have hkill_a : ∑ i : Fin 7, (c1 • ℓ₁ + c2 • ℓ₂) i * m_a i = 0 := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
          change c1 * v1 + c2 * v2 = 0
          rcases z2_eq_zero_or_one v1 with hv1 | hv1 <;> rcases z2_eq_zero_or_one v2 with hv2 | hv2 <;>
            simp [c1, c2, hv1, hv2, z2_add_self]
        have hℓ_ne : c1 • ℓ₁ + c2 • ℓ₂ ≠ 0 := by
          have hnz_k : ∀ k : Fin 128, k.val ≠ 0 → natToMask4 k.val ≠ 0 := fun k hk h0 => by
            have := mask4ToNat_natToMask4 k; rw [h0] at this
            have h00 : mask4ToNat 0 = 0 := by decide
            rw [h00] at this; exact hk this.symm
          have hne_add : ℓ₁ + ℓ₂ ≠ 0 := fun h0 => by
            have heq : ℓ₁ = ℓ₂ := funext fun i => z2_eq_of_add_eq_zero (congrFun h0 i)
            have h1 := mask4ToNat_natToMask4 ⟨l1, hl1_lt⟩
            have h2 := mask4ToNat_natToMask4 ⟨l2, hl2_lt⟩
            exact hl12_ne (h1.symm.trans ((congrArg mask4ToNat heq).trans h2))
          rcases z2_eq_zero_or_one v1 with hv1 | hv1 <;> rcases z2_eq_zero_or_one v2 with hv2 | hv2
          · simpa [c1, c2, hv1, hv2, ℓ₁, ℓ₂] using hnz_k ⟨l1, hl1_lt⟩ hl1_ne
          · simpa [c1, c2, hv1, hv2, ℓ₁, ℓ₂] using hnz_k ⟨l1, hl1_lt⟩ hl1_ne
          · simpa [c1, c2, hv1, hv2, ℓ₁, ℓ₂] using hnz_k ⟨l2, hl2_lt⟩ hl2_ne
          · simpa [c1, c2, hv1, hv2, ℓ₁, ℓ₂] using hne_add
        refine ⟨c1 • ℓ₁ + c2 • ℓ₂, hℓ_ne, fun q hq => ?_, fun m hm => ?_⟩
        · have hsq := mask4ToNat_spec q
          have ho := hq_orth ⟨mask4ToNat q, hsq.1⟩ hq
          have ho1 : ∑ i : Fin 7, ℓ₁ i * q i = 0 := by simpa [ℓ₁, dot7Nat, hsq.2] using ho.1
          have ho2 : ∑ i : Fin 7, ℓ₂ i * q i = 0 := by simpa [ℓ₂, dot7Nat, hsq.2] using ho.2
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, ho1, ho2, mul_zero, add_zero]
        · have hm'_h2 : h2Mask4 (mask4ToNat (m + m_a)) = true := hS_diff m hm m_a hm_a
          have hmb_h2 : h2Mask4 (mask4ToNat (m + m_b)) = true := hS_diff m hm m_b hm_b
          have hxor : (mask4ToNat (m + m_a)) ^^^ (mask4ToNat m₀) = mask4ToNat (m + m_b) := by
            rw [← mask4ToNat_add_eq_xor]
            congr 1; funext i; simp only [m₀, Pi.add_apply]
            calc m i + m_a i + (m_b i + m_a i) = m i + m_b i + (m_a i + m_a i) := by ring
              _ = m i + m_b i := by rw [z2_add_self, add_zero]
          set d := m + m_a
          have hsm' := mask4ToNat_spec d
          have ho := hnbr_orth ⟨mask4ToNat d, hsm'.1⟩ hm'_h2 (hxor.symm ▸ hmb_h2)
          have ho1 : ∑ i : Fin 7, ℓ₁ i * d i = 0 := by simpa [ℓ₁, dot7Nat, hsm'.2] using ho.1
          have ho2 : ∑ i : Fin 7, ℓ₂ i * d i = 0 := by simpa [ℓ₂, dot7Nat, hsm'.2] using ho.2
          have hsum : ∑ i : Fin 7, (c1 • ℓ₁ + c2 • ℓ₂) i * d i = 0 := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, ho1, ho2, mul_zero, add_zero]
          have hsp : (∑ i : Fin 7, (c1 • ℓ₁ + c2 • ℓ₂) i * m i) + (∑ i : Fin 7, (c1 • ℓ₁ + c2 • ℓ₂) i * m_a i) = 0 := by
            rw [← Finset.sum_add_distrib]; simpa [d, mul_add] using hsum
          rwa [hkill_a, add_zero] at hsp
  -- Define proper subspace `A_ℓ ⊊ A` of functions `aff + mulQuadMask 4 4 m` with `∑ ℓ i * m i = 0`!
  rcases hex_orth with ⟨ℓ, hℓ_ne, hℓ_qstar, hℓ_S⟩
  let Qℓ : Submodule (ZMod 2) (Fin 7 → ZMod 2) :=
    { carrier := {m | ∑ i : Fin 7, ℓ i * m i = 0}
      add_mem' := fun {a b} ha hb => by
        change ∑ i : Fin 7, ℓ i * (a i + b i) = 0
        simp only [mul_add, Finset.sum_add_distrib]; rw [ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun r {a} ha => by
        change ∑ i : Fin 7, ℓ i * (r * a i) = 0
        have heq : (∑ i : Fin 7, ℓ i * (r * a i)) = r * ∑ i : Fin 7, ℓ i * a i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [heq, ha, mul_zero] }
  let Aℓ : Submodule (ZMod 2) (Z2Fun 8) := affineSubspace 8 ⊔ Submodule.map (mulQuadMaskLM 4 4) Qℓ
  have hAℓ_le : Aℓ ≤ A := by
    rw [show A = ambientSubspace (polyMulZ2Asym 4 4) from rfl, ambientSubspace_polyMulZ2Asym_eq]
    exact sup_le le_sup_left (fun _ ⟨m, _, hm⟩ => Submodule.mem_sup_right ⟨m, hm⟩)
  have hnotA_le_Aℓ : ¬ A ≤ Aℓ := by
    intro hle
    have hex_i : ∃ i₀ : Fin 7, ℓ i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hℓ_ne (funext h)
    rcases hex_i with ⟨i₀, hi₀⟩
    have hmem : mulQuadMask 4 4 (Pi.single i₀ 1) ∈ A := by
      rw [show A = ambientSubspace (polyMulZ2Asym 4 4) from rfl, ambientSubspace_polyMulZ2Asym_eq]
      exact Submodule.mem_sup_right ⟨Pi.single i₀ 1, rfl⟩
    rcases Submodule.mem_sup.mp (hle hmem) with ⟨aff, haff, _, ⟨m, hmQ, rfl⟩, hsum⟩
    have hm_eq : m = Pi.single i₀ 1 := by
      have hdiff : mulQuadMaskLM 4 4 (m + Pi.single i₀ 1) = aff := by
        rw [map_add]
        set qm := mulQuadMaskLM 4 4 m
        have hsum' : aff + qm = mulQuadMaskLM 4 4 (Pi.single i₀ 1) := hsum
        rw [← hsum']
        funext x; simp only [Pi.add_apply]
        rw [add_comm (aff x), ← add_assoc, z2_add_self, zero_add]
      have hpol0 : polarForm (mulQuadMask 4 4 (m + Pi.single i₀ 1)) = 0 := by
        have hdiff' : mulQuadMask 4 4 (m + Pi.single i₀ 1) = aff := hdiff
        rw [hdiff']; exact (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) haff)).mpr haff
      have h0 : m + Pi.single i₀ 1 = 0 := by
        funext k
        have hpair : ∃ i j : Fin 4, i.val + j.val = k.val := by
          fin_cases k
          · exact ⟨0, 0, rfl⟩
          · exact ⟨0, 1, rfl⟩
          · exact ⟨0, 2, rfl⟩
          · exact ⟨0, 3, rfl⟩
          · exact ⟨1, 3, rfl⟩
          · exact ⟨2, 3, rfl⟩
          · exact ⟨3, 3, rfl⟩
        rcases hpair with ⟨i, j, hij⟩
        have h := LinearMap.congr_fun (LinearMap.congr_fun hpol0 (Pi.single (Fin.castAdd 4 i) 1)) (Pi.single (Fin.natAdd 4 j) 1)
        simp only [LinearMap.zero_apply] at h
        rw [polarForm_mulQuadMask_single_cast_nat] at h
        unfold hankelMat at h
        have hidx : (⟨i.val + j.val, by omega⟩ : Fin 7) = k := Fin.ext hij
        rwa [hidx] at h
      exact funext fun k => z2_eq_of_add_eq_zero (congrFun h0 k)
    rw [hm_eq] at hmQ
    have : ∑ i : Fin 7, ℓ i * (Pi.single i₀ (1 : ZMod 2) : Fin 7 → ZMod 2) i = ℓ i₀ := by
      simp [Pi.single_apply]
    exact hi₀ (this.symm.trans hmQ)
  -- Show `Vstar (gateSeqSpace z) ≤ Aℓ ⊔ span{g'}` → contradicts `A ≤ Vstar W`!
  have hVstarW_le : Vstar (gateSeqSpace z) ≤ Aℓ ⊔ Submodule.span (ZMod 2) {g'} := by
    rw [Vstar, Vtrap, Submodule.span_le]
    rintro h ⟨hhW, hhrk⟩
    rw [hW_eq'] at hhW
    rcases Submodule.mem_sup.mp hhW with ⟨f, hfA, _, hsp, rfl⟩
    rw [Submodule.mem_span_singleton] at hsp; rcases hsp with ⟨c, rfl⟩
    rw [show A = ambientSubspace (polyMulZ2Asym 4 4) from rfl, ambientSubspace_polyMulZ2Asym_eq] at hfA
    rcases Submodule.mem_sup.mp hfA with ⟨aff, haff, _, ⟨m, rfl⟩, rfl⟩
    rcases z2_eq_zero_or_one c with rfl | rfl
    · simp only [zero_smul, add_zero] at hhrk ⊢
      have hmrk : Matrix.rank (hankelMat 4 4 m) ≤ 1 := by
        have hrk : polarRank (mulQuadMask 4 4 m) ≤ 2 := by
          change polarRank (aff + mulQuadMask 4 4 m) ≤ 2 at hhrk
          rw [add_comm aff, polarRank_add_affine _ haff] at hhrk; exact hhrk
        rw [polarRank_mulQuadMask] at hrk; omega
      have hh1 := mask4_h1_of_rank_le_one hmrk
      have hq : qstarMask4 (mask4ToNat m) = true := by
        have hdec : ∀ k : Fin 128, h1Mask4 k.val = true → qstarMask4 k.val = true := by decide
        exact hdec ⟨mask4ToNat m, (mask4ToNat_spec m).1⟩ hh1
      exact Submodule.mem_sup_left (Submodule.add_mem_sup haff ⟨m, hℓ_qstar m hq, rfl⟩)
    · simp only [one_smul] at hhrk ⊢
      have hmS : m ∈ S := ⟨aff, haff, hhrk⟩
      exact Submodule.add_mem_sup (Submodule.add_mem_sup haff ⟨m, hℓ_S m hmS, rfl⟩) (Submodule.subset_span rfl)
  exact not_le_sup_span_singleton hAℓ_le hnotA_le_Aℓ hg'_notA (hA_le.trans (hW_le_VstarW.trans hVstarW_le))

/-! #### `n = 4` Type F (`63`-entry `decide` dual witness) & `12`-Wedge Plücker Independence on `Q_6` -/

private def tuples4All : Fin 36 → Fin 4 × Fin 4 × Fin 4 × Fin 4
  | ⟨0, _⟩  => (0, 1, 0, 1) | ⟨1, _⟩  => (0, 1, 0, 2) | ⟨2, _⟩  => (0, 1, 0, 3) | ⟨3, _⟩  => (0, 1, 1, 2)
  | ⟨4, _⟩  => (0, 1, 1, 3) | ⟨5, _⟩  => (0, 1, 2, 3) | ⟨6, _⟩  => (0, 2, 0, 1) | ⟨7, _⟩  => (0, 2, 0, 2)
  | ⟨8, _⟩  => (0, 2, 0, 3) | ⟨9, _⟩  => (0, 2, 1, 2) | ⟨10, _⟩ => (0, 2, 1, 3) | ⟨11, _⟩ => (0, 2, 2, 3)
  | ⟨12, _⟩ => (0, 3, 0, 1) | ⟨13, _⟩ => (0, 3, 0, 2) | ⟨14, _⟩ => (0, 3, 0, 3) | ⟨15, _⟩ => (0, 3, 1, 2)
  | ⟨16, _⟩ => (0, 3, 1, 3) | ⟨17, _⟩ => (0, 3, 2, 3) | ⟨18, _⟩ => (1, 2, 0, 1) | ⟨19, _⟩ => (1, 2, 0, 2)
  | ⟨20, _⟩ => (1, 2, 0, 3) | ⟨21, _⟩ => (1, 2, 1, 2) | ⟨22, _⟩ => (1, 2, 1, 3) | ⟨23, _⟩ => (1, 2, 2, 3)
  | ⟨24, _⟩ => (1, 3, 0, 1) | ⟨25, _⟩ => (1, 3, 0, 2) | ⟨26, _⟩ => (1, 3, 0, 3) | ⟨27, _⟩ => (1, 3, 1, 2)
  | ⟨28, _⟩ => (1, 3, 1, 3) | ⟨29, _⟩ => (1, 3, 2, 3) | ⟨30, _⟩ => (2, 3, 0, 1) | ⟨31, _⟩ => (2, 3, 0, 2)
  | ⟨32, _⟩ => (2, 3, 0, 3) | ⟨33, _⟩ => (2, 3, 1, 2) | ⟨34, _⟩ => (2, 3, 1, 3) | _       => (2, 3, 2, 3)

private def idx6ToMask4 (idx : Fin 64) : Fin 7 → ZMod 2 :=
  let v := idx.val
  let b0 := v % 2
  let b1 := (v / 2) % 2
  let b2 := (v / 4) % 2
  let b3 := (v / 8) % 2
  let b5 := (v / 16) % 2
  let b6 := (v / 32) % 2
  natToMask4 (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b2 + 32 * b5 + 64 * b6)

private def typeF4Witness : Fin 64 → ℕ
  | ⟨0, _⟩  => 0x0        | ⟨1, _⟩  => 0x5        | ⟨2, _⟩  => 0x12       | ⟨3, _⟩  => 0x6
  | ⟨4, _⟩  => 0x20       | ⟨5, _⟩  => 0x5        | ⟨6, _⟩  => 0x17       | ⟨7, _⟩  => 0xd
  | ⟨8, _⟩  => 0x810      | ⟨9, _⟩  => 0xd        | ⟨10, _⟩ => 0x10       | ⟨11, _⟩ => 0xd
  | ⟨12, _⟩ => 0x20       | ⟨13, _⟩ => 0xd        | ⟨14, _⟩ => 0x15       | ⟨15, _⟩ => 0x6
  | ⟨16, _⟩ => 0x20000800 | ⟨17, _⟩ => 0x5        | ⟨18, _⟩ => 0x12       | ⟨19, _⟩ => 0x6
  | ⟨20, _⟩ => 0x20       | ⟨21, _⟩ => 0x5        | ⟨22, _⟩ => 0x17       | ⟨23, _⟩ => 0xd
  | ⟨24, _⟩ => 0x800      | ⟨25, _⟩ => 0xd        | ⟨26, _⟩ => 0x10       | ⟨27, _⟩ => 0xd
  | ⟨28, _⟩ => 0x20       | ⟨29, _⟩ => 0xd        | ⟨30, _⟩ => 0x15       | ⟨31, _⟩ => 0x6
  | ⟨32, _⟩ => 0x800020000 | ⟨33, _⟩ => 0x5       | ⟨34, _⟩ => 0x12       | ⟨35, _⟩ => 0x6
  | ⟨36, _⟩ => 0x20       | ⟨37, _⟩ => 0x5        | ⟨38, _⟩ => 0x17       | ⟨39, _⟩ => 0xd
  | ⟨40, _⟩ => 0x810      | ⟨41, _⟩ => 0xd        | ⟨42, _⟩ => 0x10       | ⟨43, _⟩ => 0xd
  | ⟨44, _⟩ => 0x20       | ⟨45, _⟩ => 0xd        | ⟨46, _⟩ => 0x15       | ⟨47, _⟩ => 0x6
  | ⟨48, _⟩ => 0x20020000 | ⟨49, _⟩ => 0x5        | ⟨50, _⟩ => 0x12       | ⟨51, _⟩ => 0x6
  | ⟨52, _⟩ => 0x20       | ⟨53, _⟩ => 0x5        | ⟨54, _⟩ => 0x17       | ⟨55, _⟩ => 0xd
  | ⟨56, _⟩ => 0x800      | ⟨57, _⟩ => 0xd        | ⟨58, _⟩ => 0x10       | ⟨59, _⟩ => 0xd
  | ⟨60, _⟩ => 0x20       | ⟨61, _⟩ => 0xd        | ⟨62, _⟩ => 0x15       | _       => 0x6

private theorem typeF4Witness_ok :
    ∀ idx : Fin 64, idx.val ≠ 0 →
      (∀ p : Fin 6, (∑ t : Fin 36, boolToZ2 (natMaskBit (typeF4Witness idx) t.val) *
        bipartiteWedgeEntry 4 (maskE8 4 4 ⟨p.val, by omega⟩) (idx6ToMask4 idx) (tuples4All t)) = 0) ∧
      (∑ t : Fin 36, boolToZ2 (natMaskBit (typeF4Witness idx) t.val) *
        bipartiteWedgeEntry 4 (natToMask4 0x04) (idx6ToMask4 idx) (tuples4All t)) = 1 := by
  decide

private theorem mask4_mem_Q6_of_wedge22_zero {mf my : Fin 7 → ZMod 2}
    (hmy_Q6 : my ∈ Q6Sub) (hmy_ne : my ≠ 0)
    (hw : ∀ t : Fin 36, bipartiteWedgeEntry 4 mf my (tuples4All t) = 0) :
    mf ∈ Q6Sub := by
  by_contra hnot
  have h1 : mf 2 + mf 4 = 1 := by
    rcases z2_eq_zero_or_one (mf 2 + mf 4) with h | h
    · exact absurd h hnot
    · exact h
  have hmf_Q6 : mf + natToMask4 0x04 ∈ Q6Sub := by
    change mf 2 + natToMask4 0x04 2 + (mf 4 + natToMask4 0x04 4) = 0
    have he2 : natToMask4 0x04 2 = 1 ∧ natToMask4 0x04 4 = 0 := by decide
    rw [he2.1, he2.2]
    calc mf 2 + 1 + (mf 4 + 0) = (mf 2 + mf 4) + 1 := by ring
      _ = 1 + 1 := by rw [h1]
      _ = 0 := by decide
  obtain ⟨c, h6, h7, hmf_eq⟩ := Q6Sub_eq_span_E6 hmf_Q6
  have hmf_decomp : mf = (∑ p : Fin 6, c ⟨p.val, by omega⟩ • maskE8 4 4 ⟨p.val, by omega⟩) + natToMask4 0x04 := by
    funext k
    have h := congrFun hmf_eq k
    simp only [Finset.sum_apply, Fin.sum_univ_eight, Fin.sum_univ_six, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      h6, h7, zero_mul, add_zero] at h ⊢
    calc mf k = (mf k + natToMask4 0x04 k) + natToMask4 0x04 k := by rw [add_assoc, z2_add_self, add_zero]
      _ = _ := by rw [h]; rfl
  -- Find `idx : Fin 64` with `idx6ToMask4 idx = my`!
  have hmy_spec := mask4ToNat_spec my
  have hmy_idx : ∃ idx : Fin 64, idx.val ≠ 0 ∧ idx6ToMask4 idx = my := by
    have hdec : ∀ k : Fin 128, k.val ≠ 0 → natToMask4 k.val 2 + natToMask4 k.val 4 = 0 →
        ∃ idx : Fin 64, idx.val ≠ 0 ∧ ∀ i : Fin 7, idx6ToMask4 idx i = natToMask4 k.val i := by decide
    have hkne : mask4ToNat my ≠ 0 := fun h0 => hmy_ne (by rw [← hmy_spec.2, h0]; funext i; fin_cases i <;> decide)
    have hkQ6 : natToMask4 (mask4ToNat my) 2 + natToMask4 (mask4ToNat my) 4 = 0 := by rw [hmy_spec.2]; exact hmy_Q6
    rcases hdec ⟨mask4ToNat my, hmy_spec.1⟩ hkne hkQ6 with ⟨idx, hidx_ne, hidx_eq⟩
    exact ⟨idx, hidx_ne, (funext hidx_eq).trans hmy_spec.2⟩
  rcases hmy_idx with ⟨idx, hidx_ne, rfl⟩
  have hok := typeF4Witness_ok idx hidx_ne
  -- Linearity of `bipartiteWedgeEntry 4 · my t` in the first argument!
  have hlin : ∀ (t : Fin 36),
      bipartiteWedgeEntry 4 mf (idx6ToMask4 idx) (tuples4All t) =
      (∑ p : Fin 6, c ⟨p.val, by omega⟩ * bipartiteWedgeEntry 4 (maskE8 4 4 ⟨p.val, by omega⟩) (idx6ToMask4 idx) (tuples4All t)) +
      bipartiteWedgeEntry 4 (natToMask4 0x04) (idx6ToMask4 idx) (tuples4All t) := fun t => by
    rcases tuples4All t with ⟨i1, i2, j1, j2⟩
    unfold bipartiteWedgeEntry hankelMat
    simp only [hmf_decomp, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_six]
    ring
  have h0 : ∑ t : Fin 36, boolToZ2 (natMaskBit (typeF4Witness idx) t.val) *
      bipartiteWedgeEntry 4 mf (idx6ToMask4 idx) (tuples4All t) = 0 :=
    Finset.sum_eq_zero fun t _ => by rw [hw t, mul_zero]
  simp_rw [hlin, mul_add, Finset.sum_add_distrib, Finset.mul_sum] at h0
  rw [Finset.sum_comm] at h0
  have hfirst : (∑ p : Fin 6, ∑ t : Fin 36, boolToZ2 (natMaskBit (typeF4Witness idx) t.val) *
      (c ⟨p.val, by omega⟩ * bipartiteWedgeEntry 4 (maskE8 4 4 ⟨p.val, by omega⟩) (idx6ToMask4 idx) (tuples4All t))) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    have heq : (∑ t : Fin 36, boolToZ2 (natMaskBit (typeF4Witness idx) t.val) *
        (c ⟨p.val, by omega⟩ * bipartiteWedgeEntry 4 (maskE8 4 4 ⟨p.val, by omega⟩) (idx6ToMask4 idx) (tuples4All t))) =
        c ⟨p.val, by omega⟩ * (∑ t : Fin 36, boolToZ2 (natMaskBit (typeF4Witness idx) t.val) *
        bipartiteWedgeEntry 4 (maskE8 4 4 ⟨p.val, by omega⟩) (idx6ToMask4 idx) (tuples4All t)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    rw [heq, hok.1 p, mul_zero]
  rw [hfirst, zero_add, hok.2] at h0
  exact absurd h0 (by decide)

private theorem polyMulZ2Asym_4_typeF
    {g₀ x₁ y₁ f₁ : Z2Fun 8} (γ₁ : ZMod 2)
    (hx₁ : x₁ ∈ V6Sub) (hy₁ : y₁ ∈ V6Sub) (hf₁A : f₁ ∈ ambientSubspace (polyMulZ2Asym 4 4))
    (hg₀notA : g₀ ∉ ambientSubspace (polyMulZ2Asym 4 4))
    (hprod : (x₁ + g₀) * y₁ = f₁ + γ₁ • g₀) : f₁ ∈ V6Sub := by
  set A := ambientSubspace (polyMulZ2Asym 4 4)
  have hQuad : A ≤ polySubspace 8 2 := ambientSubspace_polyMulZ2Asym_le_poly2 4 4
  have hAff : affineSubspace 8 ≤ A := le_sup_left
  set y' : Z2Fun 8 := y₁ + γ₁ • (fun _ => 1)
  set f' : Z2Fun 8 := f₁ + γ₁ • x₁
  have hy'V : y' ∈ V6Sub := V6Sub.add_mem hy₁ (V6Sub.smul_mem γ₁ (Submodule.mem_sup_left (const_mem_affineSubspace 1)))
  have hf'A : f' ∈ A := A.add_mem hf₁A (A.smul_mem γ₁ (V6Sub_le_A4 hx₁))
  have hStep : (x₁ + g₀) * y' = f' := by
    funext pt; have h := congrFun hprod pt
    simp only [y', f', Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    calc (x₁ pt + g₀ pt) * (y₁ pt + γ₁ * 1)
        = (x₁ pt + g₀ pt) * y₁ pt + γ₁ * x₁ pt + γ₁ * g₀ pt := by ring
      _ = (f₁ pt + γ₁ * g₀ pt) + γ₁ * x₁ pt + γ₁ * g₀ pt := by rw [h]
      _ = f₁ pt + γ₁ * x₁ pt + (γ₁ * g₀ pt + γ₁ * g₀ pt) := by ring
      _ = f₁ pt + γ₁ * x₁ pt := by rw [z2_add_self, add_zero]
  set yp1 : Z2Fun 8 := y' + fun _ => 1
  have hfy0 : f' * yp1 = 0 := by
    funext pt; have h := congrFun hStep pt
    simp only [yp1, Pi.mul_apply, Pi.add_apply, Pi.zero_apply] at h ⊢
    rw [← h, mul_assoc]
    have h1 : y' pt * (y' pt + 1) = 0 := by rw [mul_add, mul_one, z2_mul_self, z2_add_self]
    rw [h1, mul_zero]
  have hf'_V6 : f' ∈ V6Sub := by
    have hf'_quad : f' ∈ polySubspace 8 2 := hQuad hf'A
    have hyp1_V6 : yp1 ∈ V6Sub := V6Sub.add_mem hy'V (Submodule.mem_sup_left (const_mem_affineSubspace 1))
    have hyp1_quad : yp1 ∈ polySubspace 8 2 := hQuad (V6Sub_le_A4 hyp1_V6)
    have h0_quad : f' * yp1 ∈ polySubspace 8 2 := by rw [hfy0]; exact (polySubspace 8 2).zero_mem
    by_cases hyp1_zero : yp1 = 0
    · exfalso; apply hg₀notA
      have hy'1 : y' = fun _ => 1 := funext fun pt => z2_eq_of_add_eq_zero (by simpa [yp1] using congrFun hyp1_zero pt)
      have hg_eq : g₀ = f' + x₁ := by
        funext pt; have h := congrFun hStep pt; rw [hy'1] at h
        simp only [Pi.mul_apply, Pi.add_apply, mul_one] at h ⊢
        calc g₀ pt = (x₁ pt + g₀ pt) + x₁ pt := by rw [add_comm (x₁ pt), add_assoc, z2_add_self, add_zero]
          _ = f' pt + x₁ pt := by rw [h]
      rw [hg_eq]; exact A.add_mem hf'A (V6Sub_le_A4 hx₁)
    · by_cases hrk0 : polarRank yp1 = 0
      · have hyp1_aff : yp1 ∈ affineSubspace 8 := by
          rw [← polarForm_eq_zero_iff_mem_affine hyp1_quad]
          unfold polarRank at hrk0
          have hbot := Submodule.finrank_eq_zero.mp hrk0
          refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
          have : polarForm yp1 a ∈ (⊥ : Submodule (ZMod 2) _) := hbot ▸ LinearMap.mem_range_self _ a
          rw [Submodule.mem_bot] at this; rw [this]; rfl
        rcases (mem_affineSubspace_iff yp1).mp hyp1_aff with ⟨c1, w1, hyp1_eq⟩
        by_cases hw1 : w1 = 0
        · subst hw1
          rcases z2_eq_zero_or_one c1 with rfl | rfl
          · exfalso; apply hyp1_zero; rw [hyp1_eq]; funext x; simp
          · have hf'0 : f' = 0 := funext fun pt => by
              have h := congrFun hfy0 pt; rw [hyp1_eq] at h; simpa using h
            rw [hf'0]; exact V6Sub.zero_mem
        · let ℓ : (Fin 8 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
            { toFun := fun a => ∑ i : Fin 8, w1 i * a i
              map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib]
              map_smul' := fun r a => by simp [Finset.mul_sum, mul_left_comm] }
          have hℓ_ne : ℓ ≠ 0 := by
            intro h0; apply hw1; funext i
            have hi := congrFun (congrArg DFunLike.coe h0) (Pi.single i 1)
            simpa [ℓ, Pi.single_apply] using hi
          have hℓ_eq : ∀ a, yp1 a + yp1 0 = ℓ a := fun a => by
            rw [hyp1_eq]; simp [ℓ, add_comm c1, add_assoc, z2_add_self]
          have hw12 : ∀ a₁ a₂ a₃, wedge12 ℓ (polarForm f') a₁ a₂ a₃ = 0 := fun a₁ a₂ a₃ => by
            have h := wedge12_eq_zero_of_mul_mem_poly2 hyp1_aff hf'_quad (by rw [mul_comm]; exact h0_quad) a₁ a₂ a₃
            simpa [wedge12, hℓ_eq] using h
          have hrk_f' : polarRank f' ≤ 2 := polarRank_le_two_of_wedge12_eq_zero hℓ_ne hf'_quad hw12
          exact Vstar_A4_le_V6Sub (Submodule.subset_span ⟨hf'A, hrk_f'⟩)
      · -- `polarRank yp1 > 0` ⇒ `my ∈ Q_6 \ {0}` and `wedge22 (mf, my) = 0` ⇒ `mf ∈ Q_6`!
        have hf'A_eq := hf'A
        rw [show A = ambientSubspace (polyMulZ2Asym 4 4) from rfl, ambientSubspace_polyMulZ2Asym_eq] at hf'A_eq
        rcases Submodule.mem_sup.mp hf'A_eq with ⟨aff_f, haff_f, _, ⟨mf, rfl⟩, hf'_def⟩
        rcases Submodule.mem_sup.mp hyp1_V6 with ⟨aff_y, haff_y, _, ⟨my, hmy_Q6, rfl⟩, hyp1_def⟩
        have hmy_ne : my ≠ 0 := by
          intro h0; apply hrk0
          rw [← hyp1_def, h0, map_zero, add_zero]
          exact polarRank_eq_zero_of_affine haff_y
        have hpf_f : polarForm f' = polarForm (mulQuadMask 4 4 mf) := by
          rw [← hf'_def, polarForm_add, (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) haff_f)).mpr haff_f, zero_add]; rfl
        have hpf_y : polarForm yp1 = polarForm (mulQuadMask 4 4 my) := by
          rw [← hyp1_def, polarForm_add, (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) haff_y)).mpr haff_y, zero_add]; rfl
        have hmf_Q6 : mf ∈ Q6Sub := mask4_mem_Q6_of_wedge22_zero hmy_Q6 hmy_ne fun t => by
          rw [← wedge22_bipartite_eq, ← hpf_f, ← hpf_y]
          exact wedge22_eq_zero_of_mul_mem_poly3 hf'_quad hyp1_quad (polySubspace_mono (by omega) h0_quad) _ _ _ _
        rw [← hf'_def]
        exact Submodule.add_mem_sup haff_f ⟨mf, hmf_Q6, rfl⟩
  have hf1_eq : f₁ = f' + γ₁ • x₁ := by
    funext pt; simp only [f', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [add_assoc, z2_add_self, add_zero]
  rw [hf1_eq]; exact V6Sub.add_mem hf'_V6 (V6Sub.smul_mem γ₁ hx₁)

private def pairs12 : Fin 12 → Fin 8 × Fin 8
  | ⟨0, _⟩  => (0, 2) | ⟨1, _⟩  => (0, 3) | ⟨2, _⟩  => (0, 4) | ⟨3, _⟩  => (0, 5)
  | ⟨4, _⟩  => (1, 2) | ⟨5, _⟩  => (1, 3) | ⟨6, _⟩  => (1, 4) | ⟨7, _⟩  => (1, 5)
  | ⟨8, _⟩  => (2, 4) | ⟨9, _⟩  => (2, 5) | ⟨10, _⟩ => (3, 4) | _       => (3, 5)

private def pluckerPivs4 : Fin 12 → Fin 4 × Fin 4 × Fin 4 × Fin 4
  | ⟨0, _⟩  => (0, 1, 0, 1) | ⟨1, _⟩  => (0, 1, 0, 2) | ⟨2, _⟩  => (0, 1, 0, 3) | ⟨3, _⟩  => (0, 1, 1, 3)
  | ⟨4, _⟩  => (0, 2, 0, 3) | ⟨5, _⟩  => (0, 2, 1, 3) | ⟨6, _⟩  => (0, 2, 2, 3) | ⟨7, _⟩  => (0, 3, 0, 3)
  | ⟨8, _⟩  => (0, 3, 1, 3) | ⟨9, _⟩  => (0, 3, 2, 3) | ⟨10, _⟩ => (1, 2, 2, 3) | _       => (1, 3, 2, 3)

private def pluckerInv4 : Fin 12 → ℕ
  | ⟨0, _⟩  => 0x681 | ⟨1, _⟩  => 0x5a  | ⟨2, _⟩  => 0x1   | ⟨3, _⟩  => 0xb
  | ⟨4, _⟩  => 0x948 | ⟨5, _⟩  => 0x425 | ⟨6, _⟩  => 0x8   | ⟨7, _⟩  => 0xd
  | ⟨8, _⟩  => 0x600 | ⟨9, _⟩  => 0xe40 | ⟨10, _⟩ => 0x40  | _       => 0x440

private theorem plucker4_inv_ok :
    ∀ i j : Fin 12,
      (∑ k : Fin 12, boolToZ2 (natMaskBit (pluckerInv4 i) k.val) *
        bipartiteWedgeEntry 4 (maskE8 4 4 (pairs12 j).1) (maskE8 4 4 (pairs12 j).2) (pluckerPivs4 k)) =
      if i = j then (1 : ZMod 2) else 0 := by
  decide

private theorem plucker_Q6_coords_eq (a b c d : Fin 8 → ZMod 2)
    (ha67 : a 6 = 0 ∧ a 7 = 0) (hb67 : b 6 = 0 ∧ b 7 = 0)
    (hc67 : c 6 = 0 ∧ c 7 = 0) (hd67 : d 6 = 0 ∧ d 7 = 0)
    (hw : ∀ x₁ x₂ x₃ x₄ : Fin 8 → ZMod 2,
      wedge22 (polarForm (mulQuadMask 4 4 (∑ p : Fin 8, c p • maskE8 4 4 p)))
        (polarForm (mulQuadMask 4 4 (∑ q : Fin 8, d q • maskE8 4 4 q))) x₁ x₂ x₃ x₄ =
      wedge22 (polarForm (mulQuadMask 4 4 (∑ p : Fin 8, a p • maskE8 4 4 p)))
        (polarForm (mulQuadMask 4 4 (∑ q : Fin 8, b q • maskE8 4 4 q))) x₁ x₂ x₃ x₄) :
    ∀ idx : Fin 25,
      c (pairs25 idx).1 * d (pairs25 idx).2 + c (pairs25 idx).2 * d (pairs25 idx).1 =
      a (pairs25 idx).1 * b (pairs25 idx).2 + a (pairs25 idx).2 * b (pairs25 idx).1 := by
  let Δ12 : Fin 12 → ZMod 2 := fun j =>
    (c (pairs12 j).1 * d (pairs12 j).2 + c (pairs12 j).2 * d (pairs12 j).1) +
    (a (pairs12 j).1 * b (pairs12 j).2 + a (pairs12 j).2 * b (pairs12 j).1)
  have hzero12 : ∀ t : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      ∑ j : Fin 12, Δ12 j * bipartiteWedgeEntry 4 (maskE8 4 4 (pairs12 j).1) (maskE8 4 4 (pairs12 j).2) t = 0 := fun t => by
    rcases t with ⟨i1, i2, j1, j2⟩
    have h := hw (Pi.single (Fin.castAdd 4 i1) 1) (Pi.single (Fin.castAdd 4 i2) 1)
      (Pi.single (Fin.natAdd 4 j1) 1) (Pi.single (Fin.natAdd 4 j2) 1)
    rw [wedge22_sum_E8 (by omega), wedge22_sum_E8 (by omega)] at h
    have hwb : ∀ (m₁ m₂ : Fin 7 → ZMod 2),
        wedge22 (polarForm (mulQuadMask 4 4 m₁)) (polarForm (mulQuadMask 4 4 m₂))
          (Pi.single (Fin.castAdd 4 i1) 1) (Pi.single (Fin.castAdd 4 i2) 1)
          (Pi.single (Fin.natAdd 4 j1) 1) (Pi.single (Fin.natAdd 4 j2) 1) =
        bipartiteWedgeEntry 4 m₁ m₂ (i1, i2, j1, j2) := fun m₁ m₂ =>
      wedge22_bipartite_eq (n := 4) m₁ m₂ (i1, i2, j1, j2)
    simp_rw [hwb] at h
    have hadd : (∑ idx : Fin 25, ((c (pairs25 idx).1 * d (pairs25 idx).2 + c (pairs25 idx).2 * d (pairs25 idx).1) +
        (a (pairs25 idx).1 * b (pairs25 idx).2 + a (pairs25 idx).2 * b (pairs25 idx).1)) *
        bipartiteWedgeEntry 4 (maskE8 4 4 (pairs25 idx).1) (maskE8 4 4 (pairs25 idx).2) (i1, i2, j1, j2)) = 0 := by
      have hsplit : ∀ idx : Fin 25,
          ((c (pairs25 idx).1 * d (pairs25 idx).2 + c (pairs25 idx).2 * d (pairs25 idx).1) +
           (a (pairs25 idx).1 * b (pairs25 idx).2 + a (pairs25 idx).2 * b (pairs25 idx).1)) *
          bipartiteWedgeEntry 4 (maskE8 4 4 (pairs25 idx).1) (maskE8 4 4 (pairs25 idx).2) (i1, i2, j1, j2) =
          (c (pairs25 idx).1 * d (pairs25 idx).2 + c (pairs25 idx).2 * d (pairs25 idx).1) *
            bipartiteWedgeEntry 4 (maskE8 4 4 (pairs25 idx).1) (maskE8 4 4 (pairs25 idx).2) (i1, i2, j1, j2) +
          (a (pairs25 idx).1 * b (pairs25 idx).2 + a (pairs25 idx).2 * b (pairs25 idx).1) *
            bipartiteWedgeEntry 4 (maskE8 4 4 (pairs25 idx).1) (maskE8 4 4 (pairs25 idx).2) (i1, i2, j1, j2) :=
        fun idx => add_mul _ _ _
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, h, z2_add_self]
    have hsum25 : ∀ f : Fin 25 → ZMod 2, (∑ idx : Fin 25, f idx) =
        f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + (f ⟨2, by decide⟩ + (f ⟨3, by decide⟩ +
        (f ⟨4, by decide⟩ + (f ⟨5, by decide⟩ + (f ⟨6, by decide⟩ + (f ⟨7, by decide⟩ +
        (f ⟨8, by decide⟩ + (f ⟨9, by decide⟩ + (f ⟨10, by decide⟩ + (f ⟨11, by decide⟩ +
        (f ⟨12, by decide⟩ + (f ⟨13, by decide⟩ + (f ⟨14, by decide⟩ + (f ⟨15, by decide⟩ +
        (f ⟨16, by decide⟩ + (f ⟨17, by decide⟩ + (f ⟨18, by decide⟩ + (f ⟨19, by decide⟩ +
        (f ⟨20, by decide⟩ + (f ⟨21, by decide⟩ + (f ⟨22, by decide⟩ + (f ⟨23, by decide⟩ +
        f ⟨24, by decide⟩))))))))))))))))))))))) := fun f => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
    have hsum12 : ∀ f : Fin 12 → ZMod 2, (∑ j : Fin 12, f j) =
        f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + (f ⟨2, by decide⟩ + (f ⟨3, by decide⟩ +
        (f ⟨4, by decide⟩ + (f ⟨5, by decide⟩ + (f ⟨6, by decide⟩ + (f ⟨7, by decide⟩ +
        (f ⟨8, by decide⟩ + (f ⟨9, by decide⟩ + (f ⟨10, by decide⟩ + f ⟨11, by decide⟩)))))))))) := fun f => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
    rw [hsum25] at hadd
    rw [hsum12]
    simp only [pairs25, pairs12, Δ12, ha67.1, ha67.2, hb67.1, hb67.2, hc67.1, hc67.2, hd67.1, hd67.2,
      mul_zero, zero_mul, add_zero, zero_add] at hadd ⊢
    exact hadd
  have hΔ12 : ∀ i : Fin 12, Δ12 i = 0 := fun i => by
    have h0 : ∑ k : Fin 12, boolToZ2 (natMaskBit (pluckerInv4 i) k.val) *
        (∑ j : Fin 12, Δ12 j * bipartiteWedgeEntry 4 (maskE8 4 4 (pairs12 j).1) (maskE8 4 4 (pairs12 j).2) (pluckerPivs4 k)) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hzero12 (pluckerPivs4 k), mul_zero]
    simp_rw [Finset.mul_sum] at h0
    rw [Finset.sum_comm] at h0
    have hre : (∑ j : Fin 12, ∑ k : Fin 12, boolToZ2 (natMaskBit (pluckerInv4 i) k.val) *
          (Δ12 j * bipartiteWedgeEntry 4 (maskE8 4 4 (pairs12 j).1) (maskE8 4 4 (pairs12 j).2) (pluckerPivs4 k))) =
        ∑ j : Fin 12, Δ12 j * (if i = j then (1 : ZMod 2) else 0) :=
      Finset.sum_congr rfl fun j _ => by
        rw [← plucker4_inv_ok i j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    rw [hre] at h0; simpa using h0
  intro idx
  fin_cases idx
  · exact z2_eq_of_add_eq_zero (hΔ12 0)
  · exact z2_eq_of_add_eq_zero (hΔ12 1)
  · exact z2_eq_of_add_eq_zero (hΔ12 2)
  · exact z2_eq_of_add_eq_zero (hΔ12 3)
  · change c 0 * d 6 + c 6 * d 0 = a 0 * b 6 + a 6 * b 0; simp [ha67.1, hb67.1, hc67.1, hd67.1]
  · change c 0 * d 7 + c 7 * d 0 = a 0 * b 7 + a 7 * b 0; simp [ha67.2, hb67.2, hc67.2, hd67.2]
  · exact z2_eq_of_add_eq_zero (hΔ12 4)
  · exact z2_eq_of_add_eq_zero (hΔ12 5)
  · exact z2_eq_of_add_eq_zero (hΔ12 6)
  · exact z2_eq_of_add_eq_zero (hΔ12 7)
  · change c 1 * d 6 + c 6 * d 1 = a 1 * b 6 + a 6 * b 1; simp [ha67.1, hb67.1, hc67.1, hd67.1]
  · change c 1 * d 7 + c 7 * d 1 = a 1 * b 7 + a 7 * b 1; simp [ha67.2, hb67.2, hc67.2, hd67.2]
  · exact z2_eq_of_add_eq_zero (hΔ12 8)
  · exact z2_eq_of_add_eq_zero (hΔ12 9)
  · change c 2 * d 6 + c 6 * d 2 = a 2 * b 6 + a 6 * b 2; simp [ha67.1, hb67.1, hc67.1, hd67.1]
  · change c 2 * d 7 + c 7 * d 2 = a 2 * b 7 + a 7 * b 2; simp [ha67.2, hb67.2, hc67.2, hd67.2]
  · exact z2_eq_of_add_eq_zero (hΔ12 10)
  · exact z2_eq_of_add_eq_zero (hΔ12 11)
  · change c 3 * d 6 + c 6 * d 3 = a 3 * b 6 + a 6 * b 3; simp [ha67.1, hb67.1, hc67.1, hd67.1]
  · change c 3 * d 7 + c 7 * d 3 = a 3 * b 7 + a 7 * b 3; simp [ha67.2, hb67.2, hc67.2, hd67.2]
  · change c 4 * d 6 + c 6 * d 4 = a 4 * b 6 + a 6 * b 4; simp [ha67.1, hb67.1, hc67.1, hd67.1]
  · change c 4 * d 7 + c 7 * d 4 = a 4 * b 7 + a 7 * b 4; simp [ha67.2, hb67.2, hc67.2, hd67.2]
  · change c 5 * d 6 + c 6 * d 5 = a 5 * b 6 + a 6 * b 5; simp [ha67.1, hb67.1, hc67.1, hd67.1]
  · change c 5 * d 7 + c 7 * d 5 = a 5 * b 7 + a 7 * b 5; simp [ha67.2, hb67.2, hc67.2, hd67.2]
  · change c 6 * d 7 + c 7 * d 6 = a 6 * b 7 + a 7 * b 6; simp [ha67.1, hb67.1, hc67.1, hd67.1]

/-! #### `n = 4` Type L (2-Plane + Cubic) & Zero-Gap Universal 1-Slack (`∀ n ≥ 4`) -/

private def polar4Nat (m u v : ℕ) : ZMod 2 :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    natToMask4 m ⟨i.val + j.val, by omega⟩ *
      (natToVec8 u (Fin.castAdd 4 i) * natToVec8 v (Fin.natAdd 4 j) +
       natToVec8 v (Fin.castAdd 4 i) * natToVec8 u (Fin.natAdd 4 j))

private theorem polarForm_mulQuadMask4_nat (m u v : ℕ) :
    polarForm (mulQuadMask 4 4 (natToMask4 m)) (natToVec8 u) (natToVec8 v) = polar4Nat m u v := by
  rw [polarForm_mulQuadMask]
  unfold polar4Nat hankelMat
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private def polar4Basis (m : Fin 7 → ZMod 2) (a b : Fin 8) : ZMod 2 :=
  if h1 : a.val < 4 ∧ 4 ≤ b.val then m ⟨a.val + (b.val - 4), by omega⟩
  else if h2 : 4 ≤ a.val ∧ b.val < 4 then m ⟨(a.val - 4) + b.val, by omega⟩
  else 0

private theorem polarForm_mulQuadMask4_single (m : Fin 7 → ZMod 2) (a b : Fin 8) :
    polarForm (mulQuadMask 4 4 m) (Pi.single a 1) (Pi.single b 1) = polar4Basis m a b := by
  refine Fin.addCases (m := 4) (n := 4) (motive := fun a =>
    polarForm (mulQuadMask 4 4 m) (Pi.single a 1) (Pi.single b 1) = polar4Basis m a b) ?_ ?_ a
  · intro i
    refine Fin.addCases (m := 4) (n := 4) (motive := fun b =>
      polarForm (mulQuadMask 4 4 m) (Pi.single (Fin.castAdd 4 i) 1) (Pi.single b 1) =
        polar4Basis m (Fin.castAdd 4 i) b) ?_ ?_ b
    · intro j
      rw [polarForm_mulQuadMask_single_cast_cast (n := 4) m i j]
      unfold polar4Basis
      have h1 : ¬ ((Fin.castAdd 4 i).val < 4 ∧ 4 ≤ (Fin.castAdd 4 j).val) := by simp
      have h2 : ¬ (4 ≤ (Fin.castAdd 4 i).val ∧ (Fin.castAdd 4 j).val < 4) := by simp
      simp only [h1, h2, ↓reduceDIte]
    · intro j
      rw [polarForm_mulQuadMask_single_cast_nat (n := 4) m i j]
      unfold polar4Basis hankelMat
      have h1 : (Fin.castAdd 4 i).val < 4 ∧ 4 ≤ (Fin.natAdd 4 j).val := by simp
      simp only [h1]
      congr 1; apply Fin.ext; simp
  · intro i
    refine Fin.addCases (m := 4) (n := 4) (motive := fun b =>
      polarForm (mulQuadMask 4 4 m) (Pi.single (Fin.natAdd 4 i) 1) (Pi.single b 1) =
        polar4Basis m (Fin.natAdd 4 i) b) ?_ ?_ b
    · intro j
      rw [polarForm_symm, polarForm_mulQuadMask_single_cast_nat (n := 4) m j i]
      unfold polar4Basis hankelMat
      have h1 : ¬ ((Fin.natAdd 4 i).val < 4 ∧ 4 ≤ (Fin.castAdd 4 j).val) := by simp
      have h2 : 4 ≤ (Fin.natAdd 4 i).val ∧ (Fin.castAdd 4 j).val < 4 := by simp
      simp only [h1, h2, ↓reduceDIte]
      congr 1; apply Fin.ext; simp [add_comm]
    · intro j
      rw [polarForm_mulQuadMask_single_nat_nat (n := 4) m i j]
      unfold polar4Basis
      have h1 : ¬ ((Fin.natAdd 4 i).val < 4 ∧ 4 ≤ (Fin.natAdd 4 j).val) := by simp
      have h2 : ¬ (4 ≤ (Fin.natAdd 4 i).val ∧ (Fin.natAdd 4 j).val < 4) := by simp
      simp only [h1, h2, ↓reduceDIte]

private def linForm8 (w : Fin 8 → ZMod 2) : (Fin 8 → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ i : Fin 8, w i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum, mul_left_comm]

private theorem linForm8_single (w : Fin 8 → ZMod 2) (i : Fin 8) :
    linForm8 w (Pi.single i 1) = w i := by
  simp [linForm8, Pi.single_apply]

private theorem linForm8_linear (a b : ZMod 2) (u v x : Fin 8 → ZMod 2) :
    linForm8 (a • u + b • v) x = a * linForm8 u x + b * linForm8 v x := by
  simp only [linForm8, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => by ring
  · refine Finset.sum_congr rfl fun i _ => by ring

private def dot8Nat (w u : ℕ) : ZMod 2 :=
  ∑ i : Fin 8, natToVec8 w i * natToVec8 u i

private theorem va4_eq_natToVec8 : va4 = natToVec8 0x06 := by
  funext i; fin_cases i <;> decide

private theorem vb4_eq_natToVec8 : vb4 = natToVec8 0x60 := by
  funext i; fin_cases i <;> decide

private theorem wedge12_eq_of_sum_mul_mem_poly2 {d : ℕ} {u₁ u₂ v₁ v₂ : Z2Fun d}
    (hu₁ : u₁ ∈ affineSubspace d) (hu₂ : u₂ ∈ affineSubspace d)
    (hv₁ : v₁ ∈ polySubspace d 2) (hv₂ : v₂ ∈ polySubspace d 2)
    (hsum : u₁ * v₁ + u₂ * v₂ ∈ polySubspace d 2)
    (x₁ x₂ x₃ : Fin d → ZMod 2) :
    wedge12 (fun a => u₁ a + u₁ 0) (polarForm v₁) x₁ x₂ x₃ =
    wedge12 (fun a => u₂ a + u₂ 0) (polarForm v₂) x₁ x₂ x₃ := by
  have h0 : dDeriv x₁ (dDeriv x₂ (dDeriv x₃ (u₁ * v₁ + u₂ * v₂))) = 0 :=
    dDeriv_zero_of_polySubspace_zero x₁ (dDeriv_mem_polySubspace x₂ (dDeriv_mem_polySubspace x₃ hsum))
  rw [dDeriv_add, dDeriv_add, dDeriv_add,
    dDeriv3_affine_mul_quad hu₁ hv₁, dDeriv3_affine_mul_quad hu₂ hv₂] at h0
  exact z2_eq_of_add_eq_zero (congrFun h0 0)

private theorem collision_p0_mem_V6
    {cInf c1 : ZMod 2} (hne : cInf ≠ 0 ∨ c1 ≠ 0)
    {aff_u aff_v m₁ m₂ : Z2Fun 8}
    (hau : aff_u ∈ affineSubspace 8) (hav : aff_v ∈ affineSubspace 8)
    (hm₁ : m₁ ∈ affineSubspace 8) (hm₂ : m₂ ∈ affineSubspace 8)
    (hfA : (aff_u + mulQuadMask 4 4 (maskE8 4 4 0)) *
             (aff_v + mulQuadMask 4 4 (cInf • maskE8 4 4 2 + c1 • maskE8 4 4 4)) +
           (aff_u + mulQuadMask 4 4 (maskE8 4 4 0) + m₁) *
             (aff_v + mulQuadMask 4 4 (cInf • maskE8 4 4 2 + c1 • maskE8 4 4 4) +
              mulQuadMask 4 4 (maskE8 4 4 1) + m₂) ∈ ambientSubspace (polyMulZ2Asym 4 4)) :
    (aff_u + mulQuadMask 4 4 (maskE8 4 4 0)) *
      (aff_v + mulQuadMask 4 4 (cInf • maskE8 4 4 2 + c1 • maskE8 4 4 4)) +
    (aff_u + mulQuadMask 4 4 (maskE8 4 4 0) + m₁) *
      (aff_v + mulQuadMask 4 4 (cInf • maskE8 4 4 2 + c1 • maskE8 4 4 4) +
       mulQuadMask 4 4 (maskE8 4 4 1) + m₂) ∈ V6Sub := by
  set C0 := mulQuadMask 4 4 (maskE8 4 4 0)
  set C0' := mulQuadMask 4 4 (maskE8 4 4 1)
  set mq := cInf • maskE8 4 4 2 + c1 • maskE8 4 4 4
  set Q := mulQuadMask 4 4 mq
  set f := (aff_u + C0) * (aff_v + Q) + (aff_u + C0 + m₁) * (aff_v + Q + C0' + m₂)
  have hf_quad : f ∈ polySubspace 8 2 := ambientSubspace_polyMulZ2Asym_le_poly2 4 4 hfA
  obtain ⟨_, ⟨α, β, γ, hform⟩, hm₁_ker⟩ :=
    collision_p0_rigidity (by omega : 4 ≤ 4) hne hau hav hm₁ hm₂ hf_quad
  rw [mem_V6Sub_iff hfA, polarForm_eq_polarVal hf_quad]
  have hf_rew : f = (aff_u + C0 + m₁) * (C0' + m₂) + m₁ * (aff_v + Q) := by
    funext x; simp only [f, Pi.add_apply, Pi.mul_apply]
    have hself := z2_add_self ((aff_u x + C0 x) * (aff_v x + Q x))
    calc (aff_u x + C0 x) * (aff_v x + Q x) + (aff_u x + C0 x + m₁ x) * (aff_v x + Q x + C0' x + m₂ x)
        = ((aff_u x + C0 x) * (aff_v x + Q x) + (aff_u x + C0 x) * (aff_v x + Q x)) +
          ((aff_u x + C0 x + m₁ x) * (C0' x + m₂ x) + m₁ x * (aff_v x + Q x)) := by ring
      _ = _ := by rw [hself, zero_add]
  have hpol_add : ∀ g₁ g₂ : Z2Fun 8, polarVal (g₁ + g₂) va4 vb4 = polarVal g₁ va4 vb4 + polarVal g₂ va4 vb4 := fun g₁ g₂ => by
    unfold polarVal; simp only [Pi.add_apply]; ring
  rw [hf_rew, hpol_add]
  -- Term 1: `aff_u + C0 + m₁ = α a_0 + β b_0 + γ + a_0 b_0` is invariant on `{0, va4, vb4, va4 + vb4}`!
  have hh1_val : ∀ z : Fin 8 → ZMod 2,
      z (Fin.castAdd 4 (⟨0, by omega⟩ : Fin 4)) = 0 → z (Fin.natAdd 4 (⟨0, by omega⟩ : Fin 4)) = 0 →
      (aff_u + C0 + m₁) z = γ := fun z ha0 hb0 => by
    have hC0z : C0 z = 0 := by
      change mulQuadMask 4 4 (maskE8 4 4 0) z = 0
      rw [mulQuadMask_maskE8_eq_Q16 (na := 4) (nb := 4) (by omega) (by omega) 0 z]
      simp only [Q16Basis, π16, placeForm, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_zero,
        show (0 : ℕ) < 4 by omega, ↓reduceDIte]
      change z (Fin.castAdd 4 (⟨0, by omega⟩ : Fin 4)) * z (Fin.natAdd 4 (⟨0, by omega⟩ : Fin 4)) = 0
      rw [ha0, zero_mul]
    have h1 := congrFun hform z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [ha0, hb0, mul_zero, mul_zero, add_zero, zero_add] at h1
    simp only [Pi.add_apply, hC0z]
    calc aff_u z + 0 + m₁ z = aff_u z + m₁ z := by ring
      _ = γ := h1
  have h0_ab : (0 : Fin 8 → ZMod 2) (Fin.castAdd 4 (⟨0, by omega⟩ : Fin 4)) = 0 ∧ (0 : Fin 8 → ZMod 2) (Fin.natAdd 4 (⟨0, by omega⟩ : Fin 4)) = 0 := ⟨rfl, rfl⟩
  have hva_ab : va4 (Fin.castAdd 4 (⟨0, by omega⟩ : Fin 4)) = 0 ∧ va4 (Fin.natAdd 4 (⟨0, by omega⟩ : Fin 4)) = 0 := by
    rw [va4_eq_natToVec8]; decide
  have hvb_ab : vb4 (Fin.castAdd 4 (⟨0, by omega⟩ : Fin 4)) = 0 ∧ vb4 (Fin.natAdd 4 (⟨0, by omega⟩ : Fin 4)) = 0 := by
    rw [vb4_eq_natToVec8]; decide
  have hvab_ab : (va4 + vb4) (Fin.castAdd 4 (⟨0, by omega⟩ : Fin 4)) = 0 ∧ (va4 + vb4) (Fin.natAdd 4 (⟨0, by omega⟩ : Fin 4)) = 0 := by
    exact ⟨by change va4 _ + vb4 _ = 0; rw [hva_ab.1, hvb_ab.1, add_zero],
           by change va4 _ + vb4 _ = 0; rw [hva_ab.2, hvb_ab.2, add_zero]⟩
  have ht1_inv : polarVal ((aff_u + C0 + m₁) * (C0' + m₂)) va4 vb4 =
      (aff_u + C0 + m₁) 0 * polarVal (C0' + m₂) va4 vb4 :=
    polarVal_mul_of_inv (aff_u + C0 + m₁) (C0' + m₂) va4 vb4
      (by rw [hh1_val va4 hva_ab.1 hva_ab.2, hh1_val 0 h0_ab.1 h0_ab.2])
      (by rw [hh1_val vb4 hvb_ab.1 hvb_ab.2, hh1_val 0 h0_ab.1 h0_ab.2])
      (by rw [hh1_val (va4 + vb4) hvab_ab.1 hvab_ab.2, hh1_val 0 h0_ab.1 h0_ab.2])
  have hC0'_V6 : C0' + m₂ ∈ V6Sub := by
    have hcomm : C0' + m₂ = m₂ + C0' := add_comm _ _
    rw [hcomm]; refine Submodule.add_mem_sup hm₂ ⟨maskE8 4 4 1, ?_, rfl⟩
    change maskE8 4 4 1 2 + maskE8 4 4 1 4 = 0; decide
  have ht1_zero : polarVal (C0' + m₂) va4 vb4 = 0 := by
    rw [← polarForm_eq_polarVal (ambientSubspace_polyMulZ2Asym_le_poly2 4 4 (V6Sub_le_A4 hC0'_V6))]
    exact (mem_V6Sub_iff (V6Sub_le_A4 hC0'_V6)).mp hC0'_V6
  -- Term 2: `m₁` is invariant on `{0, va4, vb4, va4 + vb4}` by `hm₁_ker`!
  have hm1_va : m₁ va4 = m₁ 0 := z2_eq_of_add_eq_zero (hm₁_ker va4
    (by rw [va4_eq_natToVec8]; decide) (by rw [va4_eq_natToVec8]; decide)
    (by rw [va4_eq_natToVec8]; decide) (by rw [va4_eq_natToVec8]; decide))
  have hm1_vb : m₁ vb4 = m₁ 0 := z2_eq_of_add_eq_zero (hm₁_ker vb4
    (by rw [vb4_eq_natToVec8]; decide) (by rw [vb4_eq_natToVec8]; decide)
    (by rw [vb4_eq_natToVec8]; decide) (by rw [vb4_eq_natToVec8]; decide))
  have hm1_vab : m₁ (va4 + vb4) = m₁ 0 := by
    have hpol0 : polarVal m₁ va4 vb4 = 0 := by
      rw [← polarForm_eq_polarVal (polySubspace_mono (by omega) hm₁),
        (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) hm₁)).mpr hm₁]; rfl
    unfold polarVal at hpol0
    rw [hm1_va, hm1_vb] at hpol0
    have : m₁ (va4 + vb4) + m₁ 0 = 0 := by
      calc m₁ (va4 + vb4) + m₁ 0 = m₁ (va4 + vb4) + m₁ 0 + (m₁ 0 + m₁ 0) := by rw [z2_add_self, add_zero]
        _ = m₁ (va4 + vb4) + m₁ 0 + m₁ 0 + m₁ 0 := by ring
        _ = 0 := hpol0
    exact z2_eq_of_add_eq_zero this
  have ht2_inv : polarVal (m₁ * (aff_v + Q)) va4 vb4 = m₁ 0 * polarVal (aff_v + Q) va4 vb4 :=
    polarVal_mul_of_inv m₁ (aff_v + Q) va4 vb4 hm1_va hm1_vb hm1_vab
  have hQ_V6 : aff_v + Q ∈ V6Sub := by
    refine Submodule.add_mem_sup hav ⟨mq, ?_, rfl⟩
    change mq 2 + mq 4 = 0
    have h24 : maskE8 4 4 2 2 = 0 ∧ maskE8 4 4 2 4 = 0 ∧ maskE8 4 4 4 2 = 1 ∧ maskE8 4 4 4 4 = 1 := by decide
    simp only [mq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h24.1, h24.2.1, h24.2.2.1, h24.2.2.2,
      mul_zero, zero_add, mul_one, z2_add_self]
  have ht2_zero : polarVal (aff_v + Q) va4 vb4 = 0 := by
    rw [← polarForm_eq_polarVal (ambientSubspace_polyMulZ2Asym_le_poly2 4 4 (V6Sub_le_A4 hQ_V6))]
    exact (mem_V6Sub_iff (V6Sub_le_A4 hQ_V6)).mp hQ_V6
  rw [ht1_inv, ht1_zero, ht2_inv, ht2_zero, mul_zero, mul_zero, add_zero]

private def qstar7Nat : Fin 7 → ℕ
  | ⟨0, _⟩ => 0x01 | ⟨1, _⟩ => 0x3e | ⟨2, _⟩ => 0x3f | ⟨3, _⟩ => 0x40
  | ⟨4, _⟩ => 0x41 | ⟨5, _⟩ => 0x7e | _      => 0x7f

private def s8Vecs : Fin 8 → ℕ
  | ⟨0, _⟩ => 0x01 | ⟨1, _⟩ => 0x08 | ⟨2, _⟩ => 0x09 | ⟨3, _⟩ => 0x10
  | ⟨4, _⟩ => 0x20 | ⟨5, _⟩ => 0x30 | ⟨6, _⟩ => 0x80 | _      => 0x90

private def s8KillIdx : Fin 7 → Fin 7 → Fin 8 × Fin 8
  | ⟨0, _⟩, ⟨1, _⟩ => (0, 3) | ⟨0, _⟩, ⟨2, _⟩ => (0, 5) | ⟨0, _⟩, ⟨3, _⟩ => (0, 3)
  | ⟨0, _⟩, ⟨4, _⟩ => (2, 7) | ⟨0, _⟩, ⟨5, _⟩ => (0, 3) | ⟨0, _⟩, ⟨6, _⟩ => (0, 5)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, 4) | ⟨1, _⟩, ⟨2, _⟩ => (0, 5) | ⟨1, _⟩, ⟨3, _⟩ => (0, 4)
  | ⟨1, _⟩, ⟨4, _⟩ => (0, 4) | ⟨1, _⟩, ⟨5, _⟩ => (1, 7) | ⟨1, _⟩, ⟨6, _⟩ => (0, 5)
  | ⟨2, _⟩, ⟨0, _⟩ => (0, 4) | ⟨2, _⟩, ⟨1, _⟩ => (0, 3) | ⟨2, _⟩, ⟨3, _⟩ => (0, 3)
  | ⟨2, _⟩, ⟨4, _⟩ => (0, 4) | ⟨2, _⟩, ⟨5, _⟩ => (0, 3) | ⟨2, _⟩, ⟨6, _⟩ => (1, 7)
  | ⟨3, _⟩, ⟨0, _⟩ => (1, 6) | ⟨3, _⟩, ⟨1, _⟩ => (1, 6) | ⟨3, _⟩, ⟨2, _⟩ => (1, 6)
  | ⟨3, _⟩, ⟨4, _⟩ => (2, 7) | ⟨3, _⟩, ⟨5, _⟩ => (1, 7) | ⟨3, _⟩, ⟨6, _⟩ => (1, 7)
  | ⟨4, _⟩, ⟨0, _⟩ => (1, 6) | ⟨4, _⟩, ⟨1, _⟩ => (0, 3) | ⟨4, _⟩, ⟨2, _⟩ => (0, 5)
  | ⟨4, _⟩, ⟨3, _⟩ => (0, 3) | ⟨4, _⟩, ⟨5, _⟩ => (0, 3) | ⟨4, _⟩, ⟨6, _⟩ => (0, 5)
  | ⟨5, _⟩, ⟨0, _⟩ => (0, 4) | ⟨5, _⟩, ⟨1, _⟩ => (1, 6) | ⟨5, _⟩, ⟨2, _⟩ => (0, 5)
  | ⟨5, _⟩, ⟨3, _⟩ => (0, 4) | ⟨5, _⟩, ⟨4, _⟩ => (0, 4) | ⟨5, _⟩, ⟨6, _⟩ => (0, 5)
  | ⟨6, _⟩, ⟨0, _⟩ => (0, 4) | ⟨6, _⟩, ⟨1, _⟩ => (0, 3) | ⟨6, _⟩, ⟨2, _⟩ => (1, 6)
  | ⟨6, _⟩, ⟨3, _⟩ => (0, 3) | ⟨6, _⟩, ⟨4, _⟩ => (0, 4) | ⟨6, _⟩, ⟨5, _⟩ => (0, 3)
  | _, _           => (0, 0)

private theorem s8KillIdx_ok :
    ∀ i j : Fin 7, i ≠ j →
      let x1 := s8Vecs (s8KillIdx i j).1
      let x2 := s8Vecs (s8KillIdx i j).2
      polar4Nat (qstar7Nat i) x1 x2 = 1 ∧ polar4Nat (qstar7Nat j) x1 x2 = 0 ∧
      polar4Nat (qstar7Nat i) x1 0x06 = 0 ∧ polar4Nat (qstar7Nat i) x2 0x06 = 0 ∧
      polar4Nat (qstar7Nat j) x1 0x06 = 0 ∧ polar4Nat (qstar7Nat j) x2 0x06 = 0 ∧
      polar4Nat (qstar7Nat i) x1 0x60 = 0 ∧ polar4Nat (qstar7Nat i) x2 0x60 = 0 ∧
      polar4Nat (qstar7Nat j) x1 0x60 = 0 ∧ polar4Nat (qstar7Nat j) x2 0x60 = 0 := by
  decide

private theorem piB_eq_piA_4_mem_V6
    {u' v' m₁ m₂ : Z2Fun 8}
    {au0 au2 au4 av0 av2 av4 : ZMod 2}
    (hau : u' + mulQuadMask 4 4 (au0 • maskC0 4 4 + au2 • maskCInf 4 4 + au4 • maskC1 4 4) ∈ affineSubspace 8)
    (hav : v' + mulQuadMask 4 4 (av0 • maskC0 4 4 + av2 • maskCInf 4 4 + av4 • maskC1 4 4) ∈ affineSubspace 8)
    (hind : au0 * av2 + au2 * av0 = 1 ∨ au0 * av4 + au4 * av0 = 1 ∨ au2 * av4 + au4 * av2 = 1)
    (hm₁ : m₁ ∈ affineSubspace 8) (hm₂ : m₂ ∈ affineSubspace 8)
    (hfA : m₁ * u' + m₂ * v' + m₁ * m₂ ∈ ambientSubspace (polyMulZ2Asym 4 4)) :
    m₁ * u' + m₂ * v' + m₁ * m₂ ∈ V6Sub := by
  set q₁ := au0 • maskC0 4 4 + au2 • maskCInf 4 4 + au4 • maskC1 4 4
  set q₂ := av0 • maskC0 4 4 + av2 • maskCInf 4 4 + av4 • maskC1 4 4
  -- Map `q₁, q₂` into `qstar7Nat`!
  have hq_idx : ∀ a0 a2 a4 : ZMod 2, (a0 ≠ 0 ∨ a2 ≠ 0 ∨ a4 ≠ 0) →
      ∃ i : Fin 7, a0 • maskC0 4 4 + a2 • maskCInf 4 4 + a4 • maskC1 4 4 = natToMask4 (qstar7Nat i) := by
    have hdec : ∀ a0 a2 a4 : ZMod 2, (a0 ≠ 0 ∨ a2 ≠ 0 ∨ a4 ≠ 0) →
        ∃ i : Fin 7, ∀ k : Fin 7, (a0 • maskC0 4 4 + a2 • maskCInf 4 4 + a4 • maskC1 4 4) k =
          natToMask4 (qstar7Nat i) k := by decide
    intro a0 a2 a4 hne
    rcases hdec a0 a2 a4 hne with ⟨i, hi⟩
    exact ⟨i, funext hi⟩
  have hnz1 : au0 ≠ 0 ∨ au2 ≠ 0 ∨ au4 ≠ 0 := by
    by_contra h; push Not at h; rcases h with ⟨h0, h2, h4⟩
    simp [h0, h2, h4] at hind
  have hnz2 : av0 ≠ 0 ∨ av2 ≠ 0 ∨ av4 ≠ 0 := by
    by_contra h; push Not at h; rcases h with ⟨h0, h2, h4⟩
    simp [h0, h2, h4] at hind
  rcases hq_idx au0 au2 au4 hnz1 with ⟨i₁, hi₁⟩
  rcases hq_idx av0 av2 av4 hnz2 with ⟨i₂, hi₂⟩
  have hi12 : i₁ ≠ i₂ := by
    intro heq; subst heq
    have hqeq : q₁ = q₂ := hi₁.trans hi₂.symm
    have hdec_eq : ∀ a0 a2 a4 b0 b2 b4 : ZMod 2,
        (∀ k : Fin 7, (a0 • maskC0 4 4 + a2 • maskCInf 4 4 + a4 • maskC1 4 4) k =
          (b0 • maskC0 4 4 + b2 • maskCInf 4 4 + b4 • maskC1 4 4) k) →
        a0 * b2 + a2 * b0 = 0 ∧ a0 * b4 + a4 * b0 = 0 ∧ a2 * b4 + a4 * b2 = 0 := by decide
    have hz := hdec_eq au0 au2 au4 av0 av2 av4 (fun k => congrFun hqeq k)
    rcases hind with h | h | h
    · rw [hz.1] at h; exact absurd h (by decide)
    · rw [hz.2.1] at h; exact absurd h (by decide)
    · rw [hz.2.2] at h; exact absurd h (by decide)
  have hu'_quad : u' ∈ polySubspace 8 2 := by
    have : u' = (u' + mulQuadMask 4 4 q₁) + mulQuadMask 4 4 q₁ := by
      funext x; simp only [Pi.add_apply]; rw [add_assoc, z2_add_self, add_zero]
    rw [this]; exact (polySubspace 8 2).add_mem (polySubspace_mono (by omega) hau) (mulQuadMask_mem_polySubspace 4 4 q₁)
  have hv'_quad : v' ∈ polySubspace 8 2 := by
    have : v' = (v' + mulQuadMask 4 4 q₂) + mulQuadMask 4 4 q₂ := by
      funext x; simp only [Pi.add_apply]; rw [add_assoc, z2_add_self, add_zero]
    rw [this]; exact (polySubspace 8 2).add_mem (polySubspace_mono (by omega) hav) (mulQuadMask_mem_polySubspace 4 4 q₂)
  have hpf_u' : polarForm u' = polarForm (mulQuadMask 4 4 (natToMask4 (qstar7Nat i₁))) := by
    have : u' = (u' + mulQuadMask 4 4 q₁) + mulQuadMask 4 4 q₁ := by
      funext x; simp only [Pi.add_apply]; rw [add_assoc, z2_add_self, add_zero]
    rw [this, polarForm_add, (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) hau)).mpr hau, zero_add]
    rw [show q₁ = natToMask4 (qstar7Nat i₁) from hi₁]
  have hpf_v' : polarForm v' = polarForm (mulQuadMask 4 4 (natToMask4 (qstar7Nat i₂))) := by
    have : v' = (v' + mulQuadMask 4 4 q₂) + mulQuadMask 4 4 q₂ := by
      funext x; simp only [Pi.add_apply]; rw [add_assoc, z2_add_self, add_zero]
    rw [this, polarForm_add, (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) hav)).mpr hav, zero_add]
    rw [show q₂ = natToMask4 (qstar7Nat i₂) from hi₂]
  have hsum_deg2 : m₁ * u' + m₂ * v' ∈ polySubspace 8 2 := by
    have hm12 : m₁ * m₂ ∈ polySubspace 8 2 := mul_mem_polySubspace hm₁ hm₂
    have : m₁ * u' + m₂ * v' = (m₁ * u' + m₂ * v' + m₁ * m₂) + m₁ * m₂ := by
      funext x; simp only [Pi.add_apply]; rw [add_assoc, z2_add_self, add_zero]
    rw [this]; exact (polySubspace 8 2).add_mem (ambientSubspace_polyMulZ2Asym_le_poly2 4 4 hfA) hm12
  have hw := wedge12_eq_of_sum_mul_mem_poly2 hm₁ hm₂ hu'_quad hv'_quad hsum_deg2
  -- Kill `m₁ va4 + m₁ 0` and `m₁ vb4 + m₁ 0` via `s8KillIdx i₁ i₂`, and symmetrically for `m₂`!
  have hkill_m : ∀ (mA mB : Z2Fun 8) (jA jB : Fin 7), jA ≠ jB →
      (∀ x₁ x₂ x₃,
        wedge12 (fun a => mA a + mA 0) (polarForm (mulQuadMask 4 4 (natToMask4 (qstar7Nat jA)))) x₁ x₂ x₃ =
        wedge12 (fun a => mB a + mB 0) (polarForm (mulQuadMask 4 4 (natToMask4 (qstar7Nat jB)))) x₁ x₂ x₃) →
      mA va4 = mA 0 ∧ mA vb4 = mA 0 := by
    intro mA mB jA jB hjAB hwAB
    have hok := s8KillIdx_ok jA jB hjAB
    dsimp only at hok
    set x1 := s8Vecs (s8KillIdx jA jB).1
    set x2 := s8Vecs (s8KillIdx jA jB).2
    constructor
    · have h := hwAB (natToVec8 x1) (natToVec8 x2) va4
      rw [va4_eq_natToVec8] at h
      unfold wedge12 at h
      simp only [polarForm_mulQuadMask4_nat, hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1,
        hok.2.2.2.2.1, hok.2.2.2.2.2.1, mul_zero, add_zero, zero_add, mul_one] at h
      rw [← va4_eq_natToVec8] at h
      exact z2_eq_of_add_eq_zero h
    · have h := hwAB (natToVec8 x1) (natToVec8 x2) vb4
      rw [vb4_eq_natToVec8] at h
      unfold wedge12 at h
      simp only [polarForm_mulQuadMask4_nat, hok.1, hok.2.1, hok.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.1,
        hok.2.2.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.2.2, mul_zero, add_zero, zero_add, mul_one] at h
      rw [← vb4_eq_natToVec8] at h
      exact z2_eq_of_add_eq_zero h
  have hm1_inv := hkill_m m₁ m₂ i₁ i₂ hi12 (fun x₁ x₂ x₃ => by rw [← hpf_u', ← hpf_v']; exact hw x₁ x₂ x₃)
  have hm2_inv := hkill_m m₂ m₁ i₂ i₁ hi12.symm (fun x₁ x₂ x₃ => by rw [← hpf_u', ← hpf_v']; exact (hw x₁ x₂ x₃).symm)
  have haff_vab : ∀ m : Z2Fun 8, m ∈ affineSubspace 8 → m va4 = m 0 → m vb4 = m 0 → m (va4 + vb4) = m 0 := by
    intro m hm hva hvb
    have hpol0 : polarVal m va4 vb4 = 0 := by
      rw [← polarForm_eq_polarVal (polySubspace_mono (by omega) hm),
        (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) hm)).mpr hm]; rfl
    unfold polarVal at hpol0; rw [hva, hvb] at hpol0
    exact z2_eq_of_add_eq_zero (by
      calc m (va4 + vb4) + m 0 = m (va4 + vb4) + m 0 + (m 0 + m 0) := by rw [z2_add_self, add_zero]
        _ = m (va4 + vb4) + m 0 + m 0 + m 0 := by ring
        _ = 0 := hpol0)
  have hm1_vab := haff_vab m₁ hm₁ hm1_inv.1 hm1_inv.2
  have hm2_vab := haff_vab m₂ hm₂ hm2_inv.1 hm2_inv.2
  rw [mem_V6Sub_iff hfA, polarForm_eq_polarVal (ambientSubspace_polyMulZ2Asym_le_poly2 4 4 hfA)]
  have hpol_add : ∀ g₁ g₂ : Z2Fun 8, polarVal (g₁ + g₂) va4 vb4 = polarVal g₁ va4 vb4 + polarVal g₂ va4 vb4 := fun g₁ g₂ => by
    unfold polarVal; simp only [Pi.add_apply]; ring
  rw [hpol_add, hpol_add,
    polarVal_mul_of_inv m₁ u' va4 vb4 hm1_inv.1 hm1_inv.2 hm1_vab,
    polarVal_mul_of_inv m₂ v' va4 vb4 hm2_inv.1 hm2_inv.2 hm2_vab,
    polarVal_mul_of_inv m₁ m₂ va4 vb4 hm1_inv.1 hm1_inv.2 hm1_vab]
  have hQstar_v6 : ∀ i : Fin 7, polar4Nat (qstar7Nat i) 0x06 0x60 = 0 := by decide
  have hu'_0 : polarVal u' va4 vb4 = 0 := by
    rw [← polarForm_eq_polarVal hu'_quad, hpf_u', va4_eq_natToVec8, vb4_eq_natToVec8, polarForm_mulQuadMask4_nat]
    exact hQstar_v6 i₁
  have hv'_0 : polarVal v' va4 vb4 = 0 := by
    rw [← polarForm_eq_polarVal hv'_quad, hpf_v', va4_eq_natToVec8, vb4_eq_natToVec8, polarForm_mulQuadMask4_nat]
    exact hQstar_v6 i₂
  have hm2_0 : polarVal m₂ va4 vb4 = 0 := by
    rw [← polarForm_eq_polarVal (polySubspace_mono (by omega) hm₂),
      (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) hm₂)).mpr hm₂]; rfl
  rw [hu'_0, hv'_0, hm2_0]; ring

private theorem polyMulZ2Asym_4_typeL_2plane
    {u₀ v₀ x₀ y₀ f : Z2Fun 8}
    {aff_u aff_v : Z2Fun 8} {a0 a2 a4 b0 b2 b4 : ZMod 2}
    (haff_u : aff_u ∈ affineSubspace 8) (haff_v : aff_v ∈ affineSubspace 8)
    (hu₀_eq : u₀ = aff_u + mulQuadMask 4 4 (a0 • maskC0 4 4 + a2 • maskCInf 4 4 + a4 • maskC1 4 4))
    (hv₀_eq : v₀ = aff_v + mulQuadMask 4 4 (b0 • maskC0 4 4 + b2 • maskCInf 4 4 + b4 • maskC1 4 4))
    (hind : a0 * b2 + a2 * b0 = 1 ∨ a0 * b4 + a4 * b0 = 1 ∨ a2 * b4 + a4 * b2 = 1)
    (hx₀ : x₀ ∈ V6Sub) (hy₀ : y₀ ∈ V6Sub)
    (hfA : f ∈ ambientSubspace (polyMulZ2Asym 4 4))
    (hTypeL_eq : u₀ * v₀ + x₀ * y₀ = f) :
    f ∈ V6Sub := by
  set A := ambientSubspace (polyMulZ2Asym 4 4)
  have hQuad : A ≤ polySubspace 8 2 := ambientSubspace_polyMulZ2Asym_le_poly2 4 4
  have hu₀_V6 : u₀ ∈ V6Sub := by
    rw [hu₀_eq]; refine Submodule.add_mem_sup haff_u ⟨_, ?_, rfl⟩
    change (a0 • maskC0 4 4 + a2 • maskCInf 4 4 + a4 • maskC1 4 4) 2 +
      (a0 • maskC0 4 4 + a2 • maskCInf 4 4 + a4 • maskC1 4 4) 4 = 0
    simp [maskC0, maskCInf, maskC1, z2_add_self]
  have hv₀_V6 : v₀ ∈ V6Sub := by
    rw [hv₀_eq]; refine Submodule.add_mem_sup haff_v ⟨_, ?_, rfl⟩
    change (b0 • maskC0 4 4 + b2 • maskCInf 4 4 + b4 • maskC1 4 4) 2 +
      (b0 • maskC0 4 4 + b2 • maskCInf 4 4 + b4 • maskC1 4 4) 4 = 0
    simp [maskC0, maskCInf, maskC1, z2_add_self]
  rcases V6Sub_char hx₀ with ⟨aff_x, cx, haff_x, hcx6, hcx7, hx₀_eq⟩
  rcases V6Sub_char hy₀ with ⟨aff_y, cy, haff_y, hcy6, hcy7, hy₀_eq⟩
  let ca : Fin 8 → ZMod 2 := ![a0, 0, a2, 0, a4, 0, 0, 0]
  let cb : Fin 8 → ZMod 2 := ![b0, 0, b2, 0, b4, 0, 0, 0]
  have hca_eq : a0 • maskC0 4 4 + a2 • maskCInf 4 4 + a4 • maskC1 4 4 = ∑ p : Fin 8, ca p • maskE8 4 4 p := by
    funext k; rw [Fin.sum_univ_eight]; simp [ca, maskC0, maskCInf, maskC1, maskE8]
  have hcb_eq : b0 • maskC0 4 4 + b2 • maskCInf 4 4 + b4 • maskC1 4 4 = ∑ p : Fin 8, cb p • maskE8 4 4 p := by
    funext k; rw [Fin.sum_univ_eight]; simp [cb, maskC0, maskCInf, maskC1, maskE8]
  have hpf_u : polarForm u₀ = polarForm (mulQuadMask 4 4 (∑ p : Fin 8, ca p • maskE8 4 4 p)) := by
    rw [hu₀_eq, hca_eq, polarForm_add, (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) haff_u)).mpr haff_u, zero_add]
  have hpf_v : polarForm v₀ = polarForm (mulQuadMask 4 4 (∑ p : Fin 8, cb p • maskE8 4 4 p)) := by
    rw [hv₀_eq, hcb_eq, polarForm_add, (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) haff_v)).mpr haff_v, zero_add]
  have hpf_x : polarForm x₀ = polarForm (mulQuadMask 4 4 (∑ p : Fin 8, cx p • maskE8 4 4 p)) := by
    rw [hx₀_eq, polarForm_add, (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) haff_x)).mpr haff_x, zero_add]
  have hpf_y : polarForm y₀ = polarForm (mulQuadMask 4 4 (∑ p : Fin 8, cy p • maskE8 4 4 p)) := by
    rw [hy₀_eq, polarForm_add, (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) haff_y)).mpr haff_y, zero_add]
  have hw_eq : ∀ z₁ z₂ z₃ z₄ : Fin 8 → ZMod 2,
      wedge22 (polarForm (mulQuadMask 4 4 (∑ p : Fin 8, cx p • maskE8 4 4 p)))
        (polarForm (mulQuadMask 4 4 (∑ q : Fin 8, cy q • maskE8 4 4 q))) z₁ z₂ z₃ z₄ =
      wedge22 (polarForm (mulQuadMask 4 4 (∑ p : Fin 8, ca p • maskE8 4 4 p)))
        (polarForm (mulQuadMask 4 4 (∑ q : Fin 8, cb q • maskE8 4 4 q))) z₁ z₂ z₃ z₄ := by
    intro z₁ z₂ z₃ z₄
    rw [← hpf_x, ← hpf_y, ← hpf_u, ← hpf_v]
    have h0 : dDeriv z₁ (dDeriv z₂ (dDeriv z₃ (dDeriv z₄ (u₀ * v₀ + x₀ * y₀)))) = 0 := by
      rw [hTypeL_eq]
      exact dDeriv_zero_of_polySubspace_zero z₁ (dDeriv_mem_polySubspace z₂
        (dDeriv_mem_polySubspace z₃ (dDeriv_mem_polySubspace z₄ (polySubspace_mono (by omega) (hQuad hfA)))))
    rw [dDeriv_add, dDeriv_add, dDeriv_add, dDeriv_add,
      dDeriv4_quad_mul_quad (hQuad (V6Sub_le_A4 hu₀_V6)) (hQuad (V6Sub_le_A4 hv₀_V6)),
      dDeriv4_quad_mul_quad (hQuad (V6Sub_le_A4 hx₀)) (hQuad (V6Sub_le_A4 hy₀))] at h0
    exact (z2_eq_of_add_eq_zero (congrFun h0 0)).symm
  have hpl := plucker_Q6_coords_eq ca cb cx cy ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨hcx6, hcx7⟩ ⟨hcy6, hcy7⟩ hw_eq
  rcases plucker_E8_classify ca cb cx cy (by simp [ca]) (by simp [cb]) hind hpl with
    ⟨s₁, s₂, t₁, t₂, hdet, hcx_eq, hcy_eq⟩ |
    ⟨p, q, ⟨hq1, hq3, hq5, hq6, hq7, hqp, hqne⟩, ⟨s₁, s₂, t₁, t₂, hsdet, hsp, hsq⟩, ⟨r₁, r₂, w₁, w₂, hrdet, hrp, hrq⟩⟩
  · -- **Subcase `Π_B = Π_A`:** apply `piB_eq_piA_4_mem_V6`!
    let m₁ : Z2Fun 8 := x₀ + (s₁ • u₀ + s₂ • v₀)
    let m₂ : Z2Fun 8 := y₀ + (t₁ • u₀ + t₂ • v₀)
    have hm₁_aff : m₁ ∈ affineSubspace 8 := by
      have hq_eq : mulQuadMask 4 4 (∑ p : Fin 8, cx p • maskE8 4 4 p) =
          s₁ • mulQuadMask 4 4 (∑ p : Fin 8, ca p • maskE8 4 4 p) +
          s₂ • mulQuadMask 4 4 (∑ p : Fin 8, cb p • maskE8 4 4 p) := by
        change mulQuadMaskLM 4 4 _ = s₁ • mulQuadMaskLM 4 4 _ + s₂ • mulQuadMaskLM 4 4 _
        rw [← map_smul, ← map_smul, ← map_add]
        exact congrArg (mulQuadMaskLM 4 4) (by rw [hcx_eq]; funext k; simp [Finset.sum_add_distrib, Finset.smul_sum, add_smul, mul_smul])
      have heq : m₁ = aff_x + s₁ • aff_u + s₂ • aff_v := by
        funext pt; simp only [m₁, hx₀_eq, hu₀_eq, hv₀_eq, hca_eq, hcb_eq, hq_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hz1 := z2_add_self (s₁ * mulQuadMask 4 4 (∑ p : Fin 8, ca p • maskE8 4 4 p) pt)
        have hz2 := z2_add_self (s₂ * mulQuadMask 4 4 (∑ p : Fin 8, cb p • maskE8 4 4 p) pt)
        calc _ = aff_x pt + s₁ * aff_u pt + s₂ * aff_v pt +
              (s₁ * mulQuadMask 4 4 (∑ p : Fin 8, ca p • maskE8 4 4 p) pt +
               s₁ * mulQuadMask 4 4 (∑ p : Fin 8, ca p • maskE8 4 4 p) pt) +
              (s₂ * mulQuadMask 4 4 (∑ p : Fin 8, cb p • maskE8 4 4 p) pt +
               s₂ * mulQuadMask 4 4 (∑ p : Fin 8, cb p • maskE8 4 4 p) pt) := by ring
          _ = _ := by rw [hz1, hz2, add_zero, add_zero]
      rw [heq]; exact (affineSubspace 8).add_mem ((affineSubspace 8).add_mem haff_x ((affineSubspace 8).smul_mem s₁ haff_u))
        ((affineSubspace 8).smul_mem s₂ haff_v)
    have hm₂_aff : m₂ ∈ affineSubspace 8 := by
      have hq_eq : mulQuadMask 4 4 (∑ p : Fin 8, cy p • maskE8 4 4 p) =
          t₁ • mulQuadMask 4 4 (∑ p : Fin 8, ca p • maskE8 4 4 p) +
          t₂ • mulQuadMask 4 4 (∑ p : Fin 8, cb p • maskE8 4 4 p) := by
        change mulQuadMaskLM 4 4 _ = t₁ • mulQuadMaskLM 4 4 _ + t₂ • mulQuadMaskLM 4 4 _
        rw [← map_smul, ← map_smul, ← map_add]
        exact congrArg (mulQuadMaskLM 4 4) (by rw [hcy_eq]; funext k; simp [Finset.sum_add_distrib, Finset.smul_sum, add_smul, mul_smul])
      have heq : m₂ = aff_y + t₁ • aff_u + t₂ • aff_v := by
        funext pt; simp only [m₂, hy₀_eq, hu₀_eq, hv₀_eq, hca_eq, hcb_eq, hq_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hz1 := z2_add_self (t₁ * mulQuadMask 4 4 (∑ p : Fin 8, ca p • maskE8 4 4 p) pt)
        have hz2 := z2_add_self (t₂ * mulQuadMask 4 4 (∑ p : Fin 8, cb p • maskE8 4 4 p) pt)
        calc _ = aff_y pt + t₁ * aff_u pt + t₂ * aff_v pt +
              (t₁ * mulQuadMask 4 4 (∑ p : Fin 8, ca p • maskE8 4 4 p) pt +
               t₁ * mulQuadMask 4 4 (∑ p : Fin 8, ca p • maskE8 4 4 p) pt) +
              (t₂ * mulQuadMask 4 4 (∑ p : Fin 8, cb p • maskE8 4 4 p) pt +
               t₂ * mulQuadMask 4 4 (∑ p : Fin 8, cb p • maskE8 4 4 p) pt) := by ring
          _ = _ := by rw [hz1, hz2, add_zero, add_zero]
      rw [heq]; exact (affineSubspace 8).add_mem ((affineSubspace 8).add_mem haff_y ((affineSubspace 8).smul_mem t₁ haff_u))
        ((affineSubspace 8).smul_mem t₂ haff_v)
    set f' := f + (s₁ * t₁) • u₀ + (s₂ * t₂) • v₀
    have hf'_eq : f' = m₁ * (t₁ • u₀ + t₂ • v₀) + m₂ * (s₁ • u₀ + s₂ • v₀) + m₁ * m₂ := by
      have hgl := z2fun_gl2_mul u₀ v₀ s₁ s₂ t₁ t₂ hdet
      have hx_eq : x₀ = (s₁ • u₀ + s₂ • v₀) + m₁ := by
        funext pt; simp only [m₁, Pi.add_apply]; rw [add_comm (x₀ pt), ← add_assoc, z2_add_self, zero_add]
      have hy_eq : y₀ = (t₁ • u₀ + t₂ • v₀) + m₂ := by
        funext pt; simp only [m₂, Pi.add_apply]; rw [add_comm (y₀ pt), ← add_assoc, z2_add_self, zero_add]
      funext pt
      have hf_pt := congrFun hTypeL_eq pt
      have hgl_pt := congrFun hgl pt
      have hx_pt := congrFun hx_eq pt
      have hy_pt := congrFun hy_eq pt
      simp only [f', Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hf_pt hgl_pt hx_pt hy_pt ⊢
      rw [← hf_pt, hx_pt, hy_pt]
      calc u₀ pt * v₀ pt + ((s₁ * u₀ pt + s₂ * v₀ pt + m₁ pt) * (t₁ * u₀ pt + t₂ * v₀ pt + m₂ pt)) +
            s₁ * t₁ * u₀ pt + s₂ * t₂ * v₀ pt
          = (s₁ * u₀ pt + s₂ * v₀ pt) * (t₁ * u₀ pt + t₂ * v₀ pt) +
            (u₀ pt * v₀ pt + s₁ * t₁ * u₀ pt + s₂ * t₂ * v₀ pt) +
            (m₁ pt * (t₁ * u₀ pt + t₂ * v₀ pt) + m₂ pt * (s₁ * u₀ pt + s₂ * v₀ pt) + m₁ pt * m₂ pt) := by ring
        _ = _ := by rw [hgl_pt, z2_add_self, zero_add]
    have hf'_A : f' ∈ A :=
      A.add_mem (A.add_mem hfA (A.smul_mem _ (V6Sub_le_A4 hu₀_V6))) (A.smul_mem _ (V6Sub_le_A4 hv₀_V6))
    have hcomb3 : ∀ k1 k2 : ZMod 2,
        (k1 • u₀ + k2 • v₀) + mulQuadMask 4 4
          ((k1 * a0 + k2 * b0) • maskC0 4 4 + (k1 * a2 + k2 * b2) • maskCInf 4 4 +
           (k1 * a4 + k2 * b4) • maskC1 4 4) ∈ affineSubspace 8 := fun k1 k2 => by
      have heq : (k1 • u₀ + k2 • v₀) + mulQuadMask 4 4
          ((k1 * a0 + k2 * b0) • maskC0 4 4 + (k1 * a2 + k2 * b2) • maskCInf 4 4 +
           (k1 * a4 + k2 * b4) • maskC1 4 4) = k1 • aff_u + k2 • aff_v := by
        have hm : mulQuadMask 4 4 ((k1 * a0 + k2 * b0) • maskC0 4 4 + (k1 * a2 + k2 * b2) • maskCInf 4 4 +
              (k1 * a4 + k2 * b4) • maskC1 4 4) =
            k1 • mulQuadMask 4 4 (a0 • maskC0 4 4 + a2 • maskCInf 4 4 + a4 • maskC1 4 4) +
            k2 • mulQuadMask 4 4 (b0 • maskC0 4 4 + b2 • maskCInf 4 4 + b4 • maskC1 4 4) := by
          change mulQuadMaskLM 4 4 _ = k1 • mulQuadMaskLM 4 4 _ + k2 • mulQuadMaskLM 4 4 _
          rw [← map_smul, ← map_smul, ← map_add]
          exact congrArg (mulQuadMaskLM 4 4) (by funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
        rw [hu₀_eq, hv₀_eq, hm]; funext pt; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hz1 := z2_add_self (k1 * mulQuadMask 4 4 (a0 • maskC0 4 4 + a2 • maskCInf 4 4 + a4 • maskC1 4 4) pt)
        have hz2 := z2_add_self (k2 * mulQuadMask 4 4 (b0 • maskC0 4 4 + b2 • maskCInf 4 4 + b4 • maskC1 4 4) pt)
        calc _ = k1 * aff_u pt + k2 * aff_v pt +
              (k1 * mulQuadMask 4 4 (a0 • maskC0 4 4 + a2 • maskCInf 4 4 + a4 • maskC1 4 4) pt +
               k1 * mulQuadMask 4 4 (a0 • maskC0 4 4 + a2 • maskCInf 4 4 + a4 • maskC1 4 4) pt) +
              (k2 * mulQuadMask 4 4 (b0 • maskC0 4 4 + b2 • maskCInf 4 4 + b4 • maskC1 4 4) pt +
               k2 * mulQuadMask 4 4 (b0 • maskC0 4 4 + b2 • maskCInf 4 4 + b4 • maskC1 4 4) pt) := by ring
          _ = _ := by rw [hz1, hz2, add_zero, add_zero]
      rw [heq]; exact (affineSubspace 8).add_mem ((affineSubspace 8).smul_mem k1 haff_u) ((affineSubspace 8).smul_mem k2 haff_v)
    have hind' : (t₁ * a0 + t₂ * b0) * (s₁ * a2 + s₂ * b2) + (t₁ * a2 + t₂ * b2) * (s₁ * a0 + s₂ * b0) = 1 ∨
        (t₁ * a0 + t₂ * b0) * (s₁ * a4 + s₂ * b4) + (t₁ * a4 + t₂ * b4) * (s₁ * a0 + s₂ * b0) = 1 ∨
        (t₁ * a2 + t₂ * b2) * (s₁ * a4 + s₂ * b4) + (t₁ * a4 + t₂ * b4) * (s₁ * a2 + s₂ * b2) = 1 := by
      have hdet_mul : ∀ x y z w : ZMod 2, (t₁ * x + t₂ * y) * (s₁ * z + s₂ * w) + (t₁ * z + t₂ * w) * (s₁ * x + s₂ * y) =
          (s₁ * t₂ + s₂ * t₁) * (x * w + z * y) := fun x y z w => by
        have h1 := z2_add_self (t₁ * s₁ * x * z); have h2 := z2_add_self (t₂ * s₂ * y * w)
        calc (t₁ * x + t₂ * y) * (s₁ * z + s₂ * w) + (t₁ * z + t₂ * w) * (s₁ * x + s₂ * y)
            = (t₁ * s₁ * x * z + t₁ * s₁ * x * z) + (t₂ * s₂ * y * w + t₂ * s₂ * y * w) +
              (s₁ * t₂ + s₂ * t₁) * (x * w + z * y) := by ring
          _ = _ := by rw [h1, h2, zero_add, zero_add]
      rw [hdet_mul a0 b0 a2 b2, hdet_mul a0 b0 a4 b4, hdet_mul a2 b2 a4 b4, hdet, one_mul, one_mul, one_mul]
      exact hind
    have hf'_V6 : f' ∈ V6Sub := by
      rw [hf'_eq] at hf'_A ⊢
      exact piB_eq_piA_4_mem_V6 (hcomb3 t₁ t₂) (hcomb3 s₁ s₂) hind' hm₁_aff hm₂_aff hf'_A
    have hf_eq : f = f' + (s₁ * t₁) • u₀ + (s₂ * t₂) • v₀ := by
      funext pt; simp only [f', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc f pt = f pt + (s₁ * t₁ * u₀ pt + s₁ * t₁ * u₀ pt) + (s₂ * t₂ * v₀ pt + s₂ * t₂ * v₀ pt) := by
            rw [z2_add_self, z2_add_self, add_zero, add_zero]
        _ = _ := by ring
    rw [hf_eq]
    exact V6Sub.add_mem (V6Sub.add_mem hf'_V6 (V6Sub.smul_mem _ hu₀_V6)) (V6Sub.smul_mem _ hv₀_V6)
  · -- **Subcase 9 Collisions (`p ∈ {0, 1, 2}`):** GL_2-normalize + pull back to `p = 0` via `revEquiv`/`shiftEquiv`!
    let u' := s₁ • u₀ + s₂ • v₀
    let v' := t₁ • u₀ + t₂ • v₀
    let x' := r₁ • x₀ + r₂ • y₀
    let y' := w₁ • x₀ + w₂ • y₀
    have hgl_uv := z2fun_gl2_mul u₀ v₀ s₁ s₂ t₁ t₂ hsdet
    have hgl_xy := z2fun_gl2_mul x₀ y₀ r₁ r₂ w₁ w₂ hrdet
    set f_gl := u' * v' + x' * y'
    have hf_gl_diff : f + f_gl ∈ V6Sub := by
      have heq : f + f_gl = (s₁ * t₁) • u₀ + (s₂ * t₂) • v₀ + (r₁ * w₁) • x₀ + (r₂ * w₂) • y₀ := by
        funext pt
        have hf_pt := congrFun hTypeL_eq pt
        have h1 := congrFun hgl_uv pt; have h2 := congrFun hgl_xy pt
        simp only [f_gl, u', v', x', y', Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hf_pt h1 h2 ⊢
        rw [← hf_pt, h1, h2]
        calc u₀ pt * v₀ pt + x₀ pt * y₀ pt +
              ((u₀ pt * v₀ pt + s₁ * t₁ * u₀ pt + s₂ * t₂ * v₀ pt) +
               (x₀ pt * y₀ pt + r₁ * w₁ * x₀ pt + r₂ * w₂ * y₀ pt))
            = (u₀ pt * v₀ pt + u₀ pt * v₀ pt) + (x₀ pt * y₀ pt + x₀ pt * y₀ pt) +
              (s₁ * t₁ * u₀ pt + s₂ * t₂ * v₀ pt + r₁ * w₁ * x₀ pt + r₂ * w₂ * y₀ pt) := by ring
          _ = _ := by rw [z2_add_self, z2_add_self, zero_add, zero_add]
      rw [heq]
      exact V6Sub.add_mem (V6Sub.add_mem (V6Sub.add_mem (V6Sub.smul_mem _ hu₀_V6) (V6Sub.smul_mem _ hv₀_V6))
        (V6Sub.smul_mem _ hx₀)) (V6Sub.smul_mem _ hy₀)
    suffices hf_gl_V6 : f_gl ∈ V6Sub by
      have heq : f = f_gl + (f + f_gl) := by
        funext pt; simp only [Pi.add_apply]; rw [add_comm (f pt), ← add_assoc, z2_add_self, zero_add]
      rw [heq]; exact V6Sub.add_mem hf_gl_V6 hf_gl_diff
    have hf_gl_A : f_gl ∈ A := by
      have heq : f_gl = f + (f + f_gl) := by
        funext pt; simp only [Pi.add_apply]; rw [← add_assoc, z2_add_self, zero_add]
      rw [heq]; exact A.add_mem hfA (V6Sub_le_A4 hf_gl_diff)
    let au' := s₁ • aff_u + s₂ • aff_v
    let av' := t₁ • aff_u + t₂ • aff_v
    let ax' := r₁ • aff_x + r₂ • aff_y
    let ay' := w₁ • aff_x + w₂ • aff_y
    have hau' : au' ∈ affineSubspace 8 :=
      (affineSubspace 8).add_mem ((affineSubspace 8).smul_mem s₁ haff_u) ((affineSubspace 8).smul_mem s₂ haff_v)
    have hav' : av' ∈ affineSubspace 8 :=
      (affineSubspace 8).add_mem ((affineSubspace 8).smul_mem t₁ haff_u) ((affineSubspace 8).smul_mem t₂ haff_v)
    have hax' : ax' ∈ affineSubspace 8 :=
      (affineSubspace 8).add_mem ((affineSubspace 8).smul_mem r₁ haff_x) ((affineSubspace 8).smul_mem r₂ haff_y)
    have hay' : ay' ∈ affineSubspace 8 :=
      (affineSubspace 8).add_mem ((affineSubspace 8).smul_mem w₁ haff_x) ((affineSubspace 8).smul_mem w₂ haff_y)
    have hcomb_mask : ∀ (c1 c2 : Fin 8 → ZMod 2) (k1 k2 : ZMod 2),
        k1 • mulQuadMask 4 4 (∑ i : Fin 8, c1 i • maskE8 4 4 i) +
        k2 • mulQuadMask 4 4 (∑ i : Fin 8, c2 i • maskE8 4 4 i) =
        mulQuadMask 4 4 (∑ i : Fin 8, (k1 • c1 + k2 • c2) i • maskE8 4 4 i) := fun c1 c2 k1 k2 => by
      change k1 • mulQuadMaskLM 4 4 _ + k2 • mulQuadMaskLM 4 4 _ = mulQuadMaskLM 4 4 _
      rw [← map_smul, ← map_smul, ← map_add]
      exact congrArg (mulQuadMaskLM 4 4) (by funext j; simp [Finset.sum_add_distrib, Finset.smul_sum, add_smul, mul_smul])
    have hsum_single_E8 : ∀ (idx : Fin 8),
        (∑ i : Fin 8, (Pi.single idx (1 : ZMod 2) : Fin 8 → ZMod 2) i • maskE8 4 4 i) = maskE8 4 4 idx := fun idx => by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hu'_eq : u' = au' + mulQuadMask 4 4 (maskE8 4 4 ⟨2 * p.val, by omega⟩) := by
      simp only [u', hu₀_eq, hv₀_eq, hca_eq, hcb_eq, smul_add, au']
      rw [show s₁ • aff_u + s₁ • mulQuadMask 4 4 _ + (s₂ • aff_v + s₂ • mulQuadMask 4 4 _) =
          (s₁ • aff_u + s₂ • aff_v) + (s₁ • mulQuadMask 4 4 _ + s₂ • mulQuadMask 4 4 _) by abel]
      rw [hcomb_mask, ← hsp, hsum_single_E8]
    have hv'_eq : v' = av' + mulQuadMask 4 4 (∑ i : Fin 8, q i • maskE8 4 4 i) := by
      simp only [v', hu₀_eq, hv₀_eq, hca_eq, hcb_eq, smul_add, av']
      rw [show t₁ • aff_u + t₁ • mulQuadMask 4 4 _ + (t₂ • aff_v + t₂ • mulQuadMask 4 4 _) =
          (t₁ • aff_u + t₂ • aff_v) + (t₁ • mulQuadMask 4 4 _ + t₂ • mulQuadMask 4 4 _) by abel]
      rw [hcomb_mask, ← hsq]
    have hx'_eq : x' = u' + (ax' + au') := by
      have hx1 : x' = ax' + mulQuadMask 4 4 (maskE8 4 4 ⟨2 * p.val, by omega⟩) := by
        simp only [x', hx₀_eq, hy₀_eq, smul_add, ax']
        rw [show r₁ • aff_x + r₁ • mulQuadMask 4 4 _ + (r₂ • aff_y + r₂ • mulQuadMask 4 4 _) =
            (r₁ • aff_x + r₂ • aff_y) + (r₁ • mulQuadMask 4 4 _ + r₂ • mulQuadMask 4 4 _) by abel]
        rw [hcomb_mask, ← hrp, hsum_single_E8]
      rw [hx1, hu'_eq]; funext pt; simp only [Pi.add_apply]
      calc ax' pt + mulQuadMask 4 4 (maskE8 4 4 ⟨2 * p.val, by omega⟩) pt
          = (au' pt + au' pt) + ax' pt + mulQuadMask 4 4 (maskE8 4 4 ⟨2 * p.val, by omega⟩) pt := by
              rw [z2_add_self, zero_add]
        _ = _ := by ring
    have hy'_eq : y' = v' + mulQuadMask 4 4 (maskE8 4 4 ⟨2 * p.val + 1, by omega⟩) + (ay' + av') := by
      have hy1 : y' = ay' + mulQuadMask 4 4 (∑ i : Fin 8, q i • maskE8 4 4 i) +
          mulQuadMask 4 4 (maskE8 4 4 ⟨2 * p.val + 1, by omega⟩) := by
        simp only [y', hx₀_eq, hy₀_eq, smul_add, ay']
        rw [show w₁ • aff_x + w₁ • mulQuadMask 4 4 _ + (w₂ • aff_y + w₂ • mulQuadMask 4 4 _) =
            (w₁ • aff_x + w₂ • aff_y) + (w₁ • mulQuadMask 4 4 _ + w₂ • mulQuadMask 4 4 _) by abel]
        rw [hcomb_mask, ← hrq]
        have hsp_add : mulQuadMask 4 4 (∑ i : Fin 8, (q + (Pi.single (⟨2 * p.val + 1, by omega⟩ : Fin 8) (1 : ZMod 2) : Fin 8 → ZMod 2)) i • maskE8 4 4 i) =
            mulQuadMask 4 4 (∑ i : Fin 8, q i • maskE8 4 4 i) +
            mulQuadMask 4 4 (maskE8 4 4 ⟨2 * p.val + 1, by omega⟩) := by
          change mulQuadMaskLM 4 4 _ = mulQuadMaskLM 4 4 _ + mulQuadMaskLM 4 4 _
          rw [← map_add]
          exact congrArg (mulQuadMaskLM 4 4) (by
            have hs := hsum_single_E8 ⟨2 * p.val + 1, by omega⟩
            funext k; have hsk := congrFun hs k
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, add_mul, Finset.sum_add_distrib] at hsk ⊢
            rw [hsk])
        rw [hsp_add]; abel
      rw [hy1, hv'_eq]; funext pt; simp only [Pi.add_apply]
      calc _ = (av' pt + av' pt) + ay' pt + mulQuadMask 4 4 (∑ i : Fin 8, q i • maskE8 4 4 i) pt +
            mulQuadMask 4 4 (maskE8 4 4 ⟨2 * p.val + 1, by omega⟩) pt := by rw [z2_add_self, zero_add]
        _ = _ := by ring
    rcases p with ⟨pv, hpv⟩
    interval_cases pv
    · -- **`p = 0`:** direct `collision_p0_mem_V6`!
      have hq_eq : (∑ i : Fin 8, q i • maskE8 4 4 i) = q 2 • maskE8 4 4 2 + q 4 • maskE8 4 4 4 := by
        funext k; rw [Fin.sum_univ_eight]; simp [hq1, hq3, hq5, hq6, hq7, show q 0 = 0 from hqp]
      have hq_nz : q 2 ≠ 0 ∨ q 4 ≠ 0 := by
        by_contra hall; push Not at hall; apply hqne; funext i; fin_cases i
        · exact hqp
        · exact hq1
        · exact hall.1
        · exact hq3
        · exact hall.2
        · exact hq5
        · exact hq6
        · exact hq7
      have hfgl_eq : f_gl = (au' + mulQuadMask 4 4 (maskE8 4 4 0)) *
            (av' + mulQuadMask 4 4 (q 2 • maskE8 4 4 2 + q 4 • maskE8 4 4 4)) +
          (au' + mulQuadMask 4 4 (maskE8 4 4 0) + (ax' + au')) *
            (av' + mulQuadMask 4 4 (q 2 • maskE8 4 4 2 + q 4 • maskE8 4 4 4) +
             mulQuadMask 4 4 (maskE8 4 4 1) + (ay' + av')) := by
        simp only [f_gl, hx'_eq, hy'_eq, hu'_eq, hv'_eq, hq_eq]; rfl
      rw [hfgl_eq] at hf_gl_A ⊢
      exact collision_p0_mem_V6 hq_nz hau' hav'
        ((affineSubspace 8).add_mem hax' hau') ((affineSubspace 8).add_mem hay' hav') hf_gl_A
    · -- **`p = 1` (`C(∞)`):** pull back by `revEquiv 4` → `p = 0`!
      have hq_eq : (∑ i : Fin 8, q i • maskE8 4 4 i) = q 0 • maskE8 4 4 0 + q 4 • maskE8 4 4 4 := by
        funext k; rw [Fin.sum_univ_eight]; simp [hq1, hq3, hq5, hq6, hq7, show q 2 = 0 from hqp]
      have hq_nz : q 0 ≠ 0 ∨ q 4 ≠ 0 := by
        by_contra hall; push Not at hall; apply hqne; funext i; fin_cases i
        · exact hall.1
        · exact hq1
        · exact hqp
        · exact hq3
        · exact hall.2
        · exact hq5
        · exact hq6
        · exact hq7
      have hrev_pull : (fun x => f_gl (revEquiv 4 x)) ∈ V6Sub := by
        have hf_rev_A : (fun x => f_gl (revEquiv 4 x)) ∈ A := A4_revEquiv hf_gl_A
        have heq_rev : (fun x => f_gl (revEquiv 4 x)) =
            ((fun x => au' (revEquiv 4 x)) + mulQuadMask 4 4 (maskE8 4 4 0)) *
              ((fun x => av' (revEquiv 4 x)) + mulQuadMask 4 4 (q 0 • maskE8 4 4 2 + q 4 • maskE8 4 4 4)) +
            ((fun x => au' (revEquiv 4 x)) + mulQuadMask 4 4 (maskE8 4 4 0) + (fun x => (ax' + au') (revEquiv 4 x))) *
              ((fun x => av' (revEquiv 4 x)) + mulQuadMask 4 4 (q 0 • maskE8 4 4 2 + q 4 • maskE8 4 4 4) +
               mulQuadMask 4 4 (maskE8 4 4 1) + (fun x => (ay' + av') (revEquiv 4 x))) := by
          funext x
          have h2 : mulQuadMask 4 4 (maskE8 4 4 ⟨2 * 1, by omega⟩) (revEquiv 4 x) = mulQuadMask 4 4 (maskE8 4 4 0) x :=
            mulQuadMask_revEquiv_CInf (by omega) x
          have h3 : mulQuadMask 4 4 (maskE8 4 4 ⟨2 * 1 + 1, by omega⟩) (revEquiv 4 x) = mulQuadMask 4 4 (maskE8 4 4 1) x :=
            mulQuadMask_revEquiv_CInf' (by omega) x
          have hq_rev : mulQuadMask 4 4 (q 0 • maskE8 4 4 0 + q 4 • maskE8 4 4 4) (revEquiv 4 x) =
              mulQuadMask 4 4 (q 0 • maskE8 4 4 2 + q 4 • maskE8 4 4 4) x := by
            change (mulQuadMaskLM 4 4 (q 0 • maskE8 4 4 0 + q 4 • maskE8 4 4 4)) (revEquiv 4 x) =
              (mulQuadMaskLM 4 4 (q 0 • maskE8 4 4 2 + q 4 • maskE8 4 4 4)) x
            rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            change q 0 * mulQuadMask 4 4 (maskC0 4 4) (revEquiv 4 x) + q 4 * mulQuadMask 4 4 (maskC1 4 4) (revEquiv 4 x) =
              q 0 * mulQuadMask 4 4 (maskCInf 4 4) x + q 4 * mulQuadMask 4 4 (maskC1 4 4) x
            rw [mulQuadMask_revEquiv_C0 (by omega), mulQuadMask_revEquiv_C1]
          simp only [f_gl, hx'_eq, hy'_eq, hu'_eq, hv'_eq, hq_eq, Pi.add_apply, Pi.mul_apply, h2, h3, hq_rev]
        rw [heq_rev] at hf_rev_A ⊢
        exact collision_p0_mem_V6 hq_nz
          (by simpa using comp_affine_mem_polySubspace hau' (revEquiv 4).toLinearMap 0)
          (by simpa using comp_affine_mem_polySubspace hav' (revEquiv 4).toLinearMap 0)
          (by simpa using comp_affine_mem_polySubspace ((affineSubspace 8).add_mem hax' hau') (revEquiv 4).toLinearMap 0)
          (by simpa using comp_affine_mem_polySubspace ((affineSubspace 8).add_mem hay' hav') (revEquiv 4).toLinearMap 0)
          hf_rev_A
      have hback := V6Sub_revEquiv hrev_pull
      have heq : (fun x => f_gl (revEquiv 4 (revEquiv 4 x))) = f_gl := funext fun x => congrArg f_gl ((revEquiv 4).left_inv x)
      rwa [heq] at hback
    · -- **`p = 2` (`C(1)`):** pull back by `shiftEquiv 4` → `p = 0`!
      have hq_eq : (∑ i : Fin 8, q i • maskE8 4 4 i) = q 0 • maskE8 4 4 0 + q 2 • maskE8 4 4 2 := by
        funext k; rw [Fin.sum_univ_eight]; simp [hq1, hq3, hq5, hq6, hq7, show q 4 = 0 from hqp]
      have hq_nz : q 2 ≠ 0 ∨ q 0 ≠ 0 := by
        by_contra hall; push Not at hall; apply hqne; funext i; fin_cases i
        · exact hall.2
        · exact hq1
        · exact hall.1
        · exact hq3
        · exact hqp
        · exact hq5
        · exact hq6
        · exact hq7
      have hsh_pull : (fun x => f_gl (shiftEquiv 4 x)) ∈ V6Sub := by
        have hf_sh_A : (fun x => f_gl (shiftEquiv 4 x)) ∈ A := A4_shiftEquiv hf_gl_A
        have heq_sh : (fun x => f_gl (shiftEquiv 4 x)) =
            ((fun x => au' (shiftEquiv 4 x)) + mulQuadMask 4 4 (maskE8 4 4 0)) *
              ((fun x => av' (shiftEquiv 4 x)) + mulQuadMask 4 4 (q 2 • maskE8 4 4 2 + q 0 • maskE8 4 4 4)) +
            ((fun x => au' (shiftEquiv 4 x)) + mulQuadMask 4 4 (maskE8 4 4 0) + (fun x => (ax' + au') (shiftEquiv 4 x))) *
              ((fun x => av' (shiftEquiv 4 x)) + mulQuadMask 4 4 (q 2 • maskE8 4 4 2 + q 0 • maskE8 4 4 4) +
               mulQuadMask 4 4 (maskE8 4 4 1) + (fun x => (ay' + av') (shiftEquiv 4 x))) := by
          funext x
          have h4 : mulQuadMask 4 4 (maskE8 4 4 ⟨2 * 2, by omega⟩) (shiftEquiv 4 x) = mulQuadMask 4 4 (maskE8 4 4 0) x :=
            mulQuadMask_shiftEquiv_C1 (by omega) x
          have h5 : mulQuadMask 4 4 (maskE8 4 4 ⟨2 * 2 + 1, by omega⟩) (shiftEquiv 4 x) = mulQuadMask 4 4 (maskE8 4 4 1) x :=
            mulQuadMask_shiftEquiv_C1' (by omega) x
          have hq_sh : mulQuadMask 4 4 (q 0 • maskE8 4 4 0 + q 2 • maskE8 4 4 2) (shiftEquiv 4 x) =
              mulQuadMask 4 4 (q 2 • maskE8 4 4 2 + q 0 • maskE8 4 4 4) x := by
            change (mulQuadMaskLM 4 4 (q 0 • maskE8 4 4 0 + q 2 • maskE8 4 4 2)) (shiftEquiv 4 x) =
              (mulQuadMaskLM 4 4 (q 2 • maskE8 4 4 2 + q 0 • maskE8 4 4 4)) x
            rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            change q 0 * mulQuadMask 4 4 (maskC0 4 4) (shiftEquiv 4 x) + q 2 * mulQuadMask 4 4 (maskCInf 4 4) (shiftEquiv 4 x) =
              q 2 * mulQuadMask 4 4 (maskCInf 4 4) x + q 0 * mulQuadMask 4 4 (maskC1 4 4) x
            rw [mulQuadMask_shiftEquiv_C0 (by omega), mulQuadMask_shiftEquiv_CInf (by omega), add_comm]
          simp only [f_gl, hx'_eq, hy'_eq, hu'_eq, hv'_eq, hq_eq, Pi.add_apply, Pi.mul_apply, h4, h5, hq_sh]
        rw [heq_sh] at hf_sh_A ⊢
        exact collision_p0_mem_V6 hq_nz
          (by simpa using comp_affine_mem_polySubspace hau' (shiftEquiv 4).toLinearMap 0)
          (by simpa using comp_affine_mem_polySubspace hav' (shiftEquiv 4).toLinearMap 0)
          (by simpa using comp_affine_mem_polySubspace ((affineSubspace 8).add_mem hax' hau') (shiftEquiv 4).toLinearMap 0)
          (by simpa using comp_affine_mem_polySubspace ((affineSubspace 8).add_mem hay' hav') (shiftEquiv 4).toLinearMap 0)
          hf_sh_A
      have hback := V6Sub_shiftEquiv hsh_pull
      have heq : (fun x => f_gl (shiftEquiv 4 (shiftEquiv 4 x))) = f_gl := funext fun x => congrArg f_gl ((shiftEquiv 4).left_inv x)
      rwa [heq] at hback

private theorem plucker_Q6_zero_classify (cx cy : Fin 8 → ZMod 2)
    (hcx67 : cx 6 = 0 ∧ cx 7 = 0) (hcy67 : cy 6 = 0 ∧ cy 7 = 0)
    (hpl : ∀ idx : Fin 25,
      cx (pairs25 idx).1 * cy (pairs25 idx).2 + cx (pairs25 idx).2 * cy (pairs25 idx).1 = 0) :
    (cx = 0 ∨ cy = 0 ∨ cx = cy) ∨
    ∃ (p : Fin 3) (r₁ r₂ w₁ w₂ : ZMod 2),
      r₁ * w₂ + r₂ * w₁ = 1 ∧
      r₁ • cx + r₂ • cy = Pi.single (⟨2 * p.val, by omega⟩ : Fin 8) 1 ∧
      w₁ • cx + w₂ • cy = Pi.single (⟨2 * p.val + 1, by omega⟩ : Fin 8) 1 := by
  have hdiff : ∀ i j : Fin 6, i.val / 2 ≠ j.val / 2 →
      cx ⟨i.val, by omega⟩ * cy ⟨j.val, by omega⟩ + cx ⟨j.val, by omega⟩ * cy ⟨i.val, by omega⟩ = 0 := by
    intro i j hne
    fin_cases i <;> fin_cases j <;> dsimp only at hne ⊢
    all_goals first
      | omega
      | exact hpl 0 | exact hpl 1 | exact hpl 2 | exact hpl 3
      | exact hpl 6 | exact hpl 7 | exact hpl 8 | exact hpl 9
      | exact hpl 12 | exact hpl 13 | exact hpl 16 | exact hpl 17
      | (rw [add_comm]; exact hpl 0) | (rw [add_comm]; exact hpl 1)
      | (rw [add_comm]; exact hpl 2) | (rw [add_comm]; exact hpl 3)
      | (rw [add_comm]; exact hpl 6) | (rw [add_comm]; exact hpl 7)
      | (rw [add_comm]; exact hpl 8) | (rw [add_comm]; exact hpl 9)
      | (rw [add_comm]; exact hpl 12) | (rw [add_comm]; exact hpl 13)
      | (rw [add_comm]; exact hpl 16) | (rw [add_comm]; exact hpl 17)
  have hcross_eq : ∀ i j : Fin 6, i.val / 2 ≠ j.val / 2 →
      cx ⟨i.val, by omega⟩ = 1 → cy ⟨j.val, by omega⟩ = 1 → cx = cy := by
    intro i j hne hci hcj
    have hij := hdiff i j hne
    rw [hci, hcj, one_mul] at hij
    have hmul1 : cx ⟨j.val, by omega⟩ * cy ⟨i.val, by omega⟩ = 1 := by
      rcases z2_eq_zero_or_one (cx ⟨j.val, by omega⟩ * cy ⟨i.val, by omega⟩) with h0 | h1
      · rw [h0, add_zero] at hij; exact absurd hij (by decide)
      · exact h1
    have hcxj : cx ⟨j.val, by omega⟩ = 1 := by
      rcases z2_eq_zero_or_one (cx ⟨j.val, by omega⟩) with h0 | h1
      · rw [h0, zero_mul] at hmul1; exact absurd hmul1 (by decide)
      · exact h1
    have hcyi : cy ⟨i.val, by omega⟩ = 1 := by
      rcases z2_eq_zero_or_one (cy ⟨i.val, by omega⟩) with h0 | h1
      · rw [h0, mul_zero] at hmul1; exact absurd hmul1 (by decide)
      · exact h1
    funext k
    by_cases hk6 : k.val < 6
    · let kf : Fin 6 := ⟨k.val, hk6⟩
      have hkf : (⟨kf.val, by omega⟩ : Fin 8) = k := Fin.ext rfl
      rw [← hkf]
      by_cases hki : kf.val / 2 ≠ i.val / 2
      · have h := hdiff i kf hki.symm
        rw [hci, hcyi, one_mul, mul_one] at h
        exact (z2_eq_of_add_eq_zero h).symm
      · have hkj : kf.val / 2 ≠ j.val / 2 := by omega
        have h := hdiff j kf hkj.symm
        rw [hcxj, hcj, one_mul, mul_one] at h
        exact (z2_eq_of_add_eq_zero h).symm
    · have : k = 6 ∨ k = 7 := by rcases k with ⟨kv, hkv⟩; interval_cases kv <;> simp_all
      rcases this with rfl | rfl
      · rw [hcx67.1, hcy67.1]
      · rw [hcx67.2, hcy67.2]
  by_cases hcx0 : cx = 0
  · exact Or.inl (Or.inl hcx0)
  by_cases hcy0 : cy = 0
  · exact Or.inl (Or.inr (Or.inl hcy0))
  by_cases heq : cx = cy
  · exact Or.inl (Or.inr (Or.inr heq))
  have hex_i : ∃ i : Fin 6, cx ⟨i.val, by omega⟩ = 1 := by
    by_contra hall; push Not at hall; apply hcx0; funext k
    by_cases hk : k.val < 6
    · rcases z2_eq_zero_or_one (cx k) with h0 | h1
      · exact h0
      · exact absurd h1 (hall ⟨k.val, hk⟩)
    · have : k = 6 ∨ k = 7 := by rcases k with ⟨kv, hkv⟩; interval_cases kv <;> simp_all
      rcases this with rfl | rfl; exact hcx67.1; exact hcx67.2
  have hex_j : ∃ j : Fin 6, cy ⟨j.val, by omega⟩ = 1 := by
    by_contra hall; push Not at hall; apply hcy0; funext k
    by_cases hk : k.val < 6
    · rcases z2_eq_zero_or_one (cy k) with h0 | h1
      · exact h0
      · exact absurd h1 (hall ⟨k.val, hk⟩)
    · have : k = 6 ∨ k = 7 := by rcases k with ⟨kv, hkv⟩; interval_cases kv <;> simp_all
      rcases this with rfl | rfl; exact hcy67.1; exact hcy67.2
  rcases hex_i with ⟨i, hci⟩
  rcases hex_j with ⟨j, hcj⟩
  by_cases hij : i.val / 2 ≠ j.val / 2
  · exact Or.inl (Or.inr (Or.inr (hcross_eq i j hij hci hcj)))
  · push Not at hij
    let p : Fin 3 := ⟨i.val / 2, by omega⟩
    by_cases hout : ∃ k : Fin 6, k.val / 2 ≠ p.val ∧ (cx ⟨k.val, by omega⟩ = 1 ∨ cy ⟨k.val, by omega⟩ = 1)
    · rcases hout with ⟨k, hkp, hck | hck⟩
      · exact Or.inl (Or.inr (Or.inr (hcross_eq k j (by dsimp only [p] at hkp; omega) hck hcj)))
      · exact Or.inl (Or.inr (Or.inr (hcross_eq i k (by dsimp only [p] at hkp; omega) hci hck)))
    · push Not at hout
      have hsupp : ∀ k : Fin 8, k.val ≠ 2 * p.val → k.val ≠ 2 * p.val + 1 → cx k = 0 ∧ cy k = 0 := by
        intro k hk1 hk2
        by_cases hk6 : k.val < 6
        · have hkp : k.val / 2 ≠ p.val := by omega
          have h := hout ⟨k.val, hk6⟩ hkp
          constructor
          · rcases z2_eq_zero_or_one (cx k) with h0 | h1; exact h0; exact absurd h1 h.1
          · rcases z2_eq_zero_or_one (cy k) with h0 | h1; exact h0; exact absurd h1 h.2
        · have : k = 6 ∨ k = 7 := by rcases k with ⟨kv, hkv⟩; interval_cases kv <;> simp_all
          rcases this with rfl | rfl; exact ⟨hcx67.1, hcy67.1⟩; exact ⟨hcx67.2, hcy67.2⟩
      set e0 : Fin 8 := ⟨2 * p.val, by omega⟩
      set e1 : Fin 8 := ⟨2 * p.val + 1, by omega⟩
      have hdet : cx e0 * cy e1 + cx e1 * cy e0 = 1 := by
        have hnz_x : cx e0 ≠ 0 ∨ cx e1 ≠ 0 := by
          by_contra h; push Not at h; apply hcx0; funext k
          by_cases h0 : k = e0; · rw [h0]; exact h.1
          by_cases h1 : k = e1; · rw [h1]; exact h.2
          exact (hsupp k (fun hk => h0 (Fin.ext hk)) (fun hk => h1 (Fin.ext hk))).1
        have hnz_y : cy e0 ≠ 0 ∨ cy e1 ≠ 0 := by
          by_contra h; push Not at h; apply hcy0; funext k
          by_cases h0 : k = e0; · rw [h0]; exact h.1
          by_cases h1 : k = e1; · rw [h1]; exact h.2
          exact (hsupp k (fun hk => h0 (Fin.ext hk)) (fun hk => h1 (Fin.ext hk))).2
        have hne_xy : cx e0 ≠ cy e0 ∨ cx e1 ≠ cy e1 := by
          by_contra h; push Not at h; apply heq; funext k
          by_cases h0 : k = e0; · rw [h0]; exact h.1
          by_cases h1 : k = e1; · rw [h1]; exact h.2
          have hs := hsupp k (fun hk => h0 (Fin.ext hk)) (fun hk => h1 (Fin.ext hk))
          rw [hs.1, hs.2]
        have hdec : ∀ a b c d : ZMod 2, (a ≠ 0 ∨ b ≠ 0) → (c ≠ 0 ∨ d ≠ 0) → (a ≠ c ∨ b ≠ d) → a * d + b * c = 1 := by
          decide
        exact hdec (cx e0) (cx e1) (cy e0) (cy e1) hnz_x hnz_y hne_xy
      right
      refine ⟨p, cy e1, cx e1, cy e0, cx e0, by rw [← hdet]; ring, ?_, ?_⟩
      · funext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases h0 : k = e0
        · subst h0; rw [Pi.single_eq_same, ← hdet]; ring
        · by_cases h1 : k = e1
          · subst h1
            have hne : e1 ≠ e0 := fun h => by have := congrArg Fin.val h; dsimp [e0, e1] at this; omega
            rw [Pi.single_eq_of_ne hne, mul_comm (cy e1), z2_add_self]
          · have hs := hsupp k (fun hk => h0 (Fin.ext hk)) (fun hk => h1 (Fin.ext hk))
            rw [Pi.single_eq_of_ne h0, hs.1, hs.2, mul_zero, mul_zero, add_zero]
      · funext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases h1 : k = e1
        · subst h1; rw [Pi.single_eq_same, ← hdet]; ring
        · by_cases h0 : k = e0
          · subst h0
            have hne : e0 ≠ e1 := fun h => by have := congrArg Fin.val h; dsimp [e0, e1] at this; omega
            rw [Pi.single_eq_of_ne hne, mul_comm (cy e0), z2_add_self]
          · have hs := hsupp k (fun hk => h0 (Fin.ext hk)) (fun hk => h1 (Fin.ext hk))
            rw [Pi.single_eq_of_ne h1, hs.1, hs.2, mul_zero, mul_zero, add_zero]

private def LK0 : (Fin 6 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) where
  toFun y i :=
    if i = 0 ∨ i = 4 then 0
    else if h : i.val < 4 then y ⟨i.val - 1, by omega⟩
    else y ⟨i.val - 2, by omega⟩
  map_add' y₁ y₂ := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp [*]
  map_smul' r y := by funext i; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp [*]

private theorem LK0_single (idx : Fin 6) :
    LK0 (Pi.single idx 1) = Pi.single (if h : idx.val < 3 then ⟨idx.val + 1, by omega⟩ else ⟨idx.val + 2, by omega⟩) 1 := by
  funext i; fin_cases idx <;> fin_cases i <;> decide

private theorem cf4_polarRank_K_ge_four {f aff : Z2Fun 8} {m : Fin 7 → ZMod 2}
    (haff : aff ∈ affineSubspace 8) (hf : f = aff + mulQuadMask 4 4 m)
    (hm : mask4ToNat m = 0x5b ∨ mask4ToNat m = 0x6d) :
    4 ≤ polarRank (fun y => f (LK0 y)) := by
  have hfq : f ∈ polySubspace 8 2 := by
    rw [hf]; exact (polySubspace 8 2).add_mem (polySubspace_mono (by omega) haff) (mulQuadMask_mem_polySubspace 4 4 m)
  have hcomp_q : (fun y => f (LK0 y)) ∈ polySubspace 6 2 := by
    simpa using comp_affine_mem_polySubspace hfq LK0 0
  have hpf_pull : ∀ u v : Fin 6 → ZMod 2,
      polarForm (fun y => f (LK0 y)) u v = polarForm (mulQuadMask 4 4 m) (LK0 u) (LK0 v) := fun u v => by
    rw [polarForm_eq_polarVal hcomp_q]
    have h1 : polarVal (fun y => f (LK0 y)) u v = polarVal f (LK0 u) (LK0 v) := by
      unfold polarVal; simp only [map_add, map_zero]
    rw [h1, ← polarForm_eq_polarVal hfq, hf, polarForm_add,
      (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) haff)).mpr haff, zero_add]
  have hdet : m 2 * m 4 + m 3 * m 3 = 1 := by
    have hspec := mask4ToNat_spec m
    have hdec : ∀ k : ℕ, (k = 0x5b ∨ k = 0x6d) → natToMask4 k 2 * natToMask4 k 4 + natToMask4 k 3 * natToMask4 k 3 = 1 := by
      rintro k (rfl | rfl) <;> decide
    have h := hdec (mask4ToNat m) hm
    rwa [hspec.2] at h
  let B := polarForm (fun y => f (LK0 y))
  let e : Fin 4 → (Fin 6 → ZMod 2) := ![Pi.single 0 1, Pi.single 1 1, Pi.single 3 1, Pi.single 4 1]
  let v : Fin 4 → LinearMap.range B := fun k => ⟨B (e k), ⟨e k, rfl⟩⟩
  have he_LK : LK0 (e 0) = Pi.single 1 1 ∧ LK0 (e 1) = Pi.single 2 1 ∧
      LK0 (e 2) = Pi.single 5 1 ∧ LK0 (e 3) = Pi.single 6 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [e] using LK0_single 0
    · simpa [e] using LK0_single 1
    · simpa [e] using LK0_single 3
    · simpa [e] using LK0_single 4
  have hli_amb : LinearIndependent (ZMod 2) (fun k : Fin 4 => B (e k)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have heval : ∀ u : Fin 6 → ZMod 2,
        g 0 * B (e 0) u + g 1 * B (e 1) u + g 2 * B (e 2) u + g 3 * B (e 3) u = 0 := fun u => by
      have h := congrFun (congrArg DFunLike.coe hg) u
      rw [Fin.sum_univ_four] at h
      simpa using h
    have h2 : g 0 * m 2 + g 1 * m 3 = 0 := by
      have h := heval (e 2)
      simp only [B, hpf_pull, he_LK.1, he_LK.2.1, he_LK.2.2.1, he_LK.2.2.2,
        polarForm_mulQuadMask4_single, polar4Basis] at h
      simpa [show (1 : Fin 8).val < 4 ∧ 4 ≤ (5 : Fin 8).val by decide] using h
    have h3 : g 0 * m 3 + g 1 * m 4 = 0 := by
      have h := heval (e 3)
      simp only [B, hpf_pull, he_LK.1, he_LK.2.1, he_LK.2.2.1, he_LK.2.2.2,
        polarForm_mulQuadMask4_single, polar4Basis] at h
      simpa [show (1 : Fin 8).val < 4 ∧ 4 ≤ (6 : Fin 8).val by decide] using h
    have h0 : g 2 * m 2 + g 3 * m 3 = 0 := by
      have h := heval (e 0)
      simp only [B, hpf_pull, he_LK.1, he_LK.2.1, he_LK.2.2.1, he_LK.2.2.2,
        polarForm_mulQuadMask4_single, polar4Basis] at h
      simpa [show ¬((1 : Fin 8).val < 4 ∧ 4 ≤ (1 : Fin 8).val) by decide] using h
    have h1 : g 2 * m 3 + g 3 * m 4 = 0 := by
      have h := heval (e 1)
      simp only [B, hpf_pull, he_LK.1, he_LK.2.1, he_LK.2.2.1, he_LK.2.2.2,
        polarForm_mulQuadMask4_single, polar4Basis] at h
      simpa [show ¬((1 : Fin 8).val < 4 ∧ 4 ≤ (2 : Fin 8).val) by decide] using h
    have hsol : ∀ a b c x y : ZMod 2, a * c + b * b = 1 → x * a + y * b = 0 → x * b + y * c = 0 → x = 0 ∧ y = 0 := by
      decide
    have h01 := hsol (m 2) (m 3) (m 4) (g 0) (g 1) hdet h2 h3
    have h23 := hsol (m 2) (m 3) (m 4) (g 2) (g 3) hdet h0 h1
    intro i; fin_cases i
    · exact h01.1
    · exact h01.2
    · exact h23.1
    · exact h23.2
  have hli : LinearIndependent (ZMod 2) v :=
    LinearIndependent.of_comp (LinearMap.range B).subtype hli_amb
  have hcard := hli.fintype_card_le_finrank
  simpa [polarRank, B] using hcard

private def W4Vecs : Fin 15 → ℕ
  | ⟨0, _⟩  => 0x06 | ⟨1, _⟩  => 0x0b | ⟨2, _⟩  => 0x0d | ⟨3, _⟩  => 0x60 | ⟨4, _⟩  => 0x66
  | ⟨5, _⟩  => 0x6b | ⟨6, _⟩  => 0x6d | ⟨7, _⟩  => 0xb0 | ⟨8, _⟩  => 0xb6 | ⟨9, _⟩  => 0xbb
  | ⟨10, _⟩ => 0xbd | ⟨11, _⟩ => 0xd0 | ⟨12, _⟩ => 0xd6 | ⟨13, _⟩ => 0xdb | _       => 0xdd

private theorem cubic_typeL_extract_cf4
    {u₀ v₀ x₀ y₀ f : Z2Fun 8} {cu : ZMod 2} {wu : Fin 8 → ZMod 2}
    (hu₀_def : u₀ = fun x => cu + ∑ i : Fin 8, wu i * x i)
    (hv₀A : v₀ ∈ ambientSubspace (polyMulZ2Asym 4 4))
    (hx₀ : x₀ ∈ V6Sub) (hy₀ : y₀ ∈ V6Sub)
    (hfA : f ∈ ambientSubspace (polyMulZ2Asym 4 4))
    (hfnotV6 : f ∉ V6Sub)
    (hg₀notA : u₀ * v₀ ∉ ambientSubspace (polyMulZ2Asym 4 4))
    (hTypeL : u₀ * v₀ + x₀ * y₀ = f) :
    (∃ δ, (δ = 0 ∨ δ = x₀ ∨ δ = y₀) ∧ 4 ≤ polarRank (fun y => (f + δ) (LK0 y))) ∧
    (∃ idx : Fin 15, W4Vecs idx = vec8ToNat wu) := by
  set A := ambientSubspace (polyMulZ2Asym 4 4)
  have hQuad : A ≤ polySubspace 8 2 := ambientSubspace_polyMulZ2Asym_le_poly2 4 4
  have hwu_ne : wu ≠ 0 := by
    intro h0; subst h0; apply hg₀notA
    have hu_const : u₀ * v₀ = cu • v₀ := by funext x; rw [hu₀_def]; simp
    rw [hu_const]; exact A.smul_mem cu hv₀A
  have hex_i0 : ∃ i₀ : Fin 8, wu i₀ = 1 := by
    by_contra hall; push Not at hall; apply hwu_ne; funext i
    rcases z2_eq_zero_or_one (wu i) with h0 | h1; exact h0; exact absurd h1 (hall i)
  rcases hex_i0 with ⟨i₀, hi₀⟩
  let ℓ := linForm8 wu
  have hℓ_i0 : ℓ (Pi.single i₀ 1) = 1 := by simp [ℓ, linForm8, Pi.single_apply, hi₀]
  have hℓ_surj : LinearMap.range ℓ = ⊤ := by
    rw [eq_top_iff]; intro c _
    refine ⟨c • Pi.single i₀ 1, ?_⟩
    rw [map_smul, hℓ_i0, smul_eq_mul, mul_one]
  set H := LinearMap.ker ℓ
  have hH_dim : Module.finrank (ZMod 2) H = 7 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ℓ
    rw [hℓ_surj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
    change 1 + Module.finrank (ZMod 2) H = 8 at hrn
    omega
  let bH := Module.finBasisOfFinrankEq (ZMod 2) H hH_dim
  let L : (Fin 7 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := H.subtype.comp bH.equivFun.symm.toLinearMap
  have hLinj : Function.Injective L := Subtype.val_injective.comp bH.equivFun.symm.injective
  have hLrng : LinearMap.range L = H := by
    ext z; constructor
    · rintro ⟨y, rfl⟩; exact (bH.equivFun.symm y).2
    · intro hz; refine ⟨bH.equivFun ⟨z, hz⟩, ?_⟩; simp [L]
  let t : Fin 8 → ZMod 2 := cu • Pi.single i₀ 1
  have hu₀_zero : ∀ y : Fin 7 → ZMod 2, u₀ (L y + t) = 0 := fun y => by
    rw [hu₀_def]
    change cu + ℓ (L y + t) = 0
    have hLy : ℓ (L y) = 0 := (bH.equivFun.symm y).2
    rw [map_add, hLy, zero_add, map_smul, hℓ_i0, smul_eq_mul, mul_one, z2_add_self]
  have hpull_eq : (fun y => x₀ (L y + t)) * (fun y => y₀ (L y + t)) = fun y => f (L y + t) := by
    funext y; have h := congrFun hTypeL (L y + t); simp only [Pi.add_apply, Pi.mul_apply] at h ⊢
    rw [hu₀_zero y, zero_mul, zero_add] at h; exact h
  obtain ⟨δ', hδ', hrk'⟩ := sharp_quad_prod_rigidity
    (comp_affine_mem_polySubspace (hQuad (V6Sub_le_A4 hx₀)) L t)
    (comp_affine_mem_polySubspace (hQuad (V6Sub_le_A4 hy₀)) L t)
    (hpull_eq ▸ comp_affine_mem_polySubspace (hQuad hfA) L t)
  obtain ⟨δ, hδ_mem, hδ_pull⟩ : ∃ δ, (δ = 0 ∨ δ = x₀ ∨ δ = y₀) ∧ δ' = fun y => δ (L y + t) := by
    rcases hδ' with rfl | rfl | rfl
    · exact ⟨0, Or.inl rfl, rfl⟩
    · exact ⟨x₀, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨y₀, Or.inr (Or.inr rfl), rfl⟩
  have hδV6 : δ ∈ V6Sub := by rcases hδ_mem with rfl | rfl | rfl; exact V6Sub.zero_mem; exact hx₀; exact hy₀
  have hfd_A : f + δ ∈ A := A.add_mem hfA (V6Sub_le_A4 hδV6)
  have hfd_notV6 : f + δ ∉ V6Sub := fun hmem => hfnotV6 (by
    have : f = (f + δ) + δ := by funext pt; simp only [Pi.add_apply]; rw [add_assoc, z2_add_self, add_zero]
    rw [this]; exact V6Sub.add_mem hmem hδV6)
  have hfd_H_rk : polarRank (fun y => (f + δ) (L y + t)) ≤ 2 := by
    have heq : (fun y => (f + δ) (L y + t)) = (fun y => x₀ (L y + t)) * (fun y => y₀ (L y + t)) + δ' := by
      funext y; rw [hδ_pull]; simp [← congrFun hpull_eq y]
    rwa [heq]
  have hfd_rk4 : polarRank (f + δ) ≤ 4 := by
    have hint := polarRank_le_polarRank_comp_add_two_mul_codim (c := 1) (hQuad hfd_A) L t hLinj (by omega)
    omega
  have hfd_A' := hfd_A
  rw [show A = ambientSubspace (polyMulZ2Asym 4 4) from rfl, ambientSubspace_polyMulZ2Asym_eq] at hfd_A'
  rcases Submodule.mem_sup.mp hfd_A' with ⟨aff_f, haff_f, _, ⟨m_f, rfl⟩, hfd_def⟩
  have hmf_notQ6 : m_f ∉ Q6Sub := fun hmQ => hfd_notV6 (hfd_def ▸ Submodule.add_mem_sup haff_f ⟨m_f, hmQ, rfl⟩)
  have hmf_rk2 : Matrix.rank (hankelMat 4 4 m_f) ≤ 2 := by
    have h1 : polarRank (mulQuadMask 4 4 m_f) ≤ 4 := by
      rw [← hfd_def] at hfd_rk4
      change polarRank (aff_f + mulQuadMask 4 4 m_f) ≤ 4 at hfd_rk4
      rw [add_comm aff_f, polarRank_add_affine _ haff_f] at hfd_rk4; exact hfd_rk4
    rw [polarRank_mulQuadMask] at h1; omega
  have hmf_cf4 : mask4ToNat m_f = 0x5b ∨ mask4ToNat m_f = 0x6d := mask4_h2_not_Q6_eq hmf_rk2 hmf_notQ6
  have hK4 : 4 ≤ polarRank (fun y => (f + δ) (LK0 y)) := cf4_polarRank_K_ge_four haff_f hfd_def.symm hmf_cf4
  have hfull4 : 4 ≤ polarRank (f + δ) :=
    hK4.trans (by simpa using polarRank_comp_affine_le (hQuad hfd_A) LK0 0)
  -- Show `wu` kills all 4 kernel vectors `{0x07, 0x09, 0x70, 0x90}`!
  have hcf_ker : ∀ k : ℕ, (k = 0x07 ∨ k = 0x09 ∨ k = 0x70 ∨ k = 0x90) →
      natToVec8 k ∈ LinearMap.ker (polarForm (f + δ)) := by
    intro k hk
    change polarForm (f + δ) (natToVec8 k) = 0
    rw [← hfd_def, polarForm_add, (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) haff_f)).mpr haff_f, zero_add]
    have hspec := mask4ToNat_spec m_f
    refine LinearMap.ext fun z => ?_
    have hz : z = ∑ i : Fin 8, z i • Pi.single i 1 := by funext j; simp [Pi.single_apply]
    rw [hz, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    have h1 : polarForm (mulQuadMask 4 4 m_f) (natToVec8 k) (Pi.single i 1) = 0 := by
      have hsingle : Pi.single i (1 : ZMod 2) = natToVec8 (2 ^ i.val) := by
        funext j; fin_cases i <;> fin_cases j <;> decide
      rw [← hspec.2, hsingle, polarForm_mulQuadMask4_nat]
      have hdec : ∀ m : ℕ, (m = 0x5b ∨ m = 0x6d) →
          ∀ kv : ℕ, (kv = 0x07 ∨ kv = 0x09 ∨ kv = 0x70 ∨ kv = 0x90) →
          ∀ iv : Fin 8, polar4Nat m kv (2 ^ iv.val) = 0 := by
        rintro m (rfl | rfl) kv (rfl | rfl | rfl | rfl) iv <;> fin_cases iv <;> decide
      exact hdec (mask4ToNat m_f) hmf_cf4 k hk i
    change z i * polarForm (mulQuadMask 4 4 m_f) (natToVec8 k) (Pi.single i 1) = 0
    rw [h1, mul_zero]
  have hwu_kill : ∀ k : ℕ, (k = 0x07 ∨ k = 0x09 ∨ k = 0x70 ∨ k = 0x90) → dot8Nat (vec8ToNat wu) k = 0 := by
    intro k hk
    have hwspec := vec8ToNat_spec wu
    have heq : dot8Nat (vec8ToNat wu) k = ℓ (natToVec8 k) := by
      unfold dot8Nat; rw [hwspec.2]; rfl
    rw [heq]
    rcases z2_eq_zero_or_one (ℓ (natToVec8 k)) with h0 | h1
    · exact h0
    · exfalso
      have hstay := polarRank_comp_eq_of_ker_not_le_range (hQuad hfd_A) L t ℓ hLrng (hcf_ker k hk) h1
      omega
  have hwspec := vec8ToNat_spec wu
  have hwnz : vec8ToNat wu ≠ 0 := fun h0 => hwu_ne (by rw [← hwspec.2, h0]; funext i; fin_cases i <;> decide)
  have hdec_W4 : ∀ w : Fin 256, w.val ≠ 0 →
      dot8Nat w.val 0x07 = 0 → dot8Nat w.val 0x09 = 0 →
      dot8Nat w.val 0x70 = 0 → dot8Nat w.val 0x90 = 0 →
      ∃ idx : Fin 15, W4Vecs idx = w.val := by
    decide
  exact ⟨⟨δ, hδ_mem, hK4⟩, hdec_W4 ⟨vec8ToNat wu, hwspec.1⟩ hwnz
    (hwu_kill 0x07 (Or.inl rfl)) (hwu_kill 0x09 (Or.inr (Or.inl rfl)))
    (hwu_kill 0x70 (Or.inr (Or.inr (Or.inl rfl)))) (hwu_kill 0x90 (Or.inr (Or.inr (Or.inr rfl))))⟩

private theorem linForm8_mem_span_of_ker_inter_le (w₁ w₂ ψ : Fin 8 → ZMod 2)
    (h : ∀ x : Fin 8 → ZMod 2, linForm8 w₁ x = 0 → linForm8 w₂ x = 0 → linForm8 ψ x = 0) :
    ∃ a b : ZMod 2, ψ = a • w₁ + b • w₂ := by
  have hext : ∀ u v : Fin 8 → ZMod 2, (∀ x, linForm8 u x = linForm8 v x) → u = v := by
    intro u v huv; funext i
    have hi := huv (Pi.single i 1); simpa [linForm8, Pi.single_apply] using hi
  by_cases hw1 : w₁ = 0
  · subst hw1
    by_cases hw2 : w₂ = 0
    · subst hw2; refine ⟨0, 0, hext _ _ fun x => ?_⟩
      simp [linForm8]; exact h x (by simp [linForm8]) (by simp [linForm8])
    · have hex : ∃ p, linForm8 w₂ p = 1 := by
        by_contra hall; push Not at hall; apply hw2; funext i
        rcases z2_eq_zero_or_one (w₂ i) with h0 | h1; exact h0
        exact absurd (by simpa [linForm8, Pi.single_apply] using h1) (hall (Pi.single i 1))
      rcases hex with ⟨p, hp⟩
      refine ⟨0, linForm8 ψ p, hext _ _ fun x => ?_⟩
      have h0 := h (x + linForm8 w₂ x • p) (by simp [linForm8]) (by
        simp only [map_add, map_smul, hp, smul_eq_mul, mul_one, z2_add_self])
      rw [map_add, map_smul, smul_eq_mul] at h0
      rw [linForm8_linear, zero_mul, zero_add, mul_comm]
      exact z2_eq_of_add_eq_zero h0
  · by_cases hw2 : w₂ = 0 ∨ w₂ = w₁
    · have hex : ∃ p, linForm8 w₁ p = 1 := by
        by_contra hall; push Not at hall; apply hw1; funext i
        rcases z2_eq_zero_or_one (w₁ i) with h0 | h1; exact h0
        exact absurd (by simpa [linForm8, Pi.single_apply] using h1) (hall (Pi.single i 1))
      rcases hex with ⟨p, hp⟩
      refine ⟨linForm8 ψ p, 0, hext _ _ fun x => ?_⟩
      have h10 : linForm8 w₁ (x + linForm8 w₁ x • p) = 0 := by
        simp only [map_add, map_smul, hp, smul_eq_mul, mul_one, z2_add_self]
      have h20 : linForm8 w₂ (x + linForm8 w₁ x • p) = 0 := by
        rcases hw2 with rfl | rfl; simp [linForm8]; exact h10
      have h0 := h _ h10 h20
      rw [map_add, map_smul, smul_eq_mul] at h0
      rw [linForm8_linear, zero_mul, add_zero, mul_comm]
      exact z2_eq_of_add_eq_zero h0
    · push Not at hw2
      have hsep : ∀ u v : Fin 8 → ZMod 2, u ≠ 0 → v ≠ 0 → v ≠ u → ∃ p, linForm8 u p = 1 ∧ linForm8 v p = 0 := by
        intro u v hu hv hvu
        by_contra hall; push Not at hall
        have hex : ∃ q, linForm8 u q = 1 := by
          by_contra hq; push Not at hq; apply hu; funext i
          rcases z2_eq_zero_or_one (u i) with h0 | h1; exact h0
          exact absurd (by simpa [linForm8, Pi.single_apply] using h1) (hq (Pi.single i 1))
        rcases hex with ⟨q, hq⟩
        have hvq : linForm8 v q = 1 := by
          rcases z2_eq_zero_or_one (linForm8 v q) with h0 | h1; exact absurd h0 (hall q hq); exact h1
        have heq_uv : v = u := hext v u fun x => by
          rcases z2_eq_zero_or_one (linForm8 u x) with hx0 | hx1
          · have hxq : linForm8 u (x + q) = 1 := by rw [map_add, hx0, hq, zero_add]
            have hvxq : linForm8 v (x + q) = 1 := by
              rcases z2_eq_zero_or_one (linForm8 v (x + q)) with h0 | h1; exact absurd h0 (hall (x + q) hxq); exact h1
            rw [map_add, hvq] at hvxq
            rcases z2_eq_zero_or_one (linForm8 v x) with h0 | h1
            · rw [h0, hx0]
            · rw [h1, z2_add_self] at hvxq; exact absurd hvxq (by decide)
          · rcases z2_eq_zero_or_one (linForm8 v x) with h0 | h1
            · exact absurd h0 (hall x hx1)
            · rw [h1, hx1]
        exact hvu heq_uv
      rcases hsep w₁ w₂ hw1 hw2.1 hw2.2 with ⟨p₁, hp11, hp12⟩
      rcases hsep w₂ w₁ hw2.1 hw1 hw2.2.symm with ⟨p₂, hp22, hp21⟩
      refine ⟨linForm8 ψ p₁, linForm8 ψ p₂, hext _ _ fun x => ?_⟩
      let z := x + linForm8 w₁ x • p₁ + linForm8 w₂ x • p₂
      have hz1 : linForm8 w₁ z = 0 := by
        simp only [z, map_add, map_smul, smul_eq_mul, hp11, hp21, mul_one, mul_zero, add_zero, z2_add_self]
      have hz2 : linForm8 w₂ z = 0 := by
        simp only [z, map_add, map_smul, smul_eq_mul, hp12, hp22, mul_one, mul_zero, add_zero, z2_add_self]
      have h0 := h z hz1 hz2
      simp only [z, map_add, map_smul, smul_eq_mul] at h0
      rw [linForm8_linear]
      have hsum0 : linForm8 ψ x + (linForm8 ψ p₁ * linForm8 w₁ x + linForm8 ψ p₂ * linForm8 w₂ x) = 0 := by
        calc linForm8 ψ x + (linForm8 ψ p₁ * linForm8 w₁ x + linForm8 ψ p₂ * linForm8 w₂ x)
            = linForm8 ψ x + linForm8 w₁ x * linForm8 ψ p₁ + linForm8 w₂ x * linForm8 ψ p₂ := by ring
          _ = 0 := h0
      exact z2_eq_of_add_eq_zero hsum0

private def depA2Triples : Fin 11 → Fin 8 × Fin 8 × Fin 8
  | ⟨0, _⟩  => (1, 2, 5) | ⟨1, _⟩  => (3, 6, 7) | ⟨2, _⟩  => (2, 6, 7) | ⟨3, _⟩  => (1, 3, 6)
  | ⟨4, _⟩  => (1, 6, 7) | ⟨5, _⟩  => (1, 3, 7) | ⟨6, _⟩  => (2, 3, 6) | ⟨7, _⟩  => (3, 5, 7)
  | ⟨8, _⟩  => (1, 2, 7) | ⟨9, _⟩  => (1, 5, 6) | _       => (2, 3, 7)

private def depA2Mask (t : Fin 16) : ℕ :=
  let v := t.val
  let b2 := v % 2
  let b3 := (v / 2) % 2
  let b5 := (v / 4) % 2
  let b6 := (v / 8) % 2
  4 * b2 + 8 * b3 + 16 * b2 + 32 * b5 + 64 * b6

private theorem depA2_kill_ok :
    ∀ idx : Fin 15, ∀ t : Fin 16, t.val ≠ 0 →
      ∃ r : Fin 11,
        let tr := depA2Triples r
        let w := natToVec8 (W4Vecs idx)
        let m := natToMask4 (depA2Mask t)
        w tr.1 * polar4Basis m tr.2.1 tr.2.2 +
        w tr.2.1 * polar4Basis m tr.1 tr.2.2 +
        w tr.2.2 * polar4Basis m tr.1 tr.2.1 = 1 := by
  decide

private theorem polyMulZ2Asym_4_typeL_cubic_dep_C0
    {u₀ aff_v x₀ y₀ f : Z2Fun 8}
    (hu₀ : u₀ ∈ affineSubspace 8) (hav : aff_v ∈ affineSubspace 8)
    (hx₀ : x₀ ∈ affineSubspace 8) (hy₀ : y₀ ∈ V6Sub)
    (hfA : f ∈ ambientSubspace (polyMulZ2Asym 4 4))
    (hfnotV6 : f ∉ V6Sub)
    (hg₀notA : u₀ * (aff_v + mulQuadMask 4 4 (maskE8 4 4 0)) ∉ ambientSubspace (polyMulZ2Asym 4 4))
    (hTypeL : u₀ * (aff_v + mulQuadMask 4 4 (maskE8 4 4 0)) + x₀ * y₀ = f) : False := by
  set C0 := mulQuadMask 4 4 (maskE8 4 4 0)
  set v₀ := aff_v + C0
  have hv₀A : v₀ ∈ ambientSubspace (polyMulZ2Asym 4 4) := by
    rw [ambientSubspace_polyMulZ2Asym_eq]
    exact Submodule.add_mem_sup hav ⟨maskE8 4 4 0, rfl⟩
  rcases (mem_affineSubspace_iff u₀).mp hu₀ with ⟨cu, wu, hu₀_def⟩
  rcases (mem_affineSubspace_iff x₀).mp hx₀ with ⟨cx_c, wx, hx₀_def⟩
  rcases Submodule.mem_sup.mp hy₀ with ⟨aff_y, haff_y, _, ⟨qy, hqy_Q6, rfl⟩, hy₀_def⟩
  obtain ⟨⟨δ, hδ_mem, hK4⟩, ⟨idx, hidx⟩⟩ :=
    cubic_typeL_extract_cf4 hu₀_def hv₀A (Submodule.mem_sup_left hx₀) hy₀ hfA hfnotV6 hg₀notA hTypeL
  have hwu_eq : wu = natToVec8 (W4Vecs idx) := by rw [hidx, (vec8ToNat_spec wu).2]
  -- Exclude `wx = 0` and `wx = wu`!
  have hwx_ne0 : wx ≠ 0 := by
    intro h0; subst h0; apply hg₀notA
    have hx_const : x₀ = fun _ => cx_c := by rw [hx₀_def]; funext pt; simp
    have : u₀ * v₀ = f + cx_c • y₀ := by
      funext pt; have h := congrFun hTypeL pt; rw [hx_const] at h
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
      calc u₀ pt * v₀ pt = (u₀ pt * v₀ pt + cx_c * y₀ pt) + cx_c * y₀ pt := by rw [add_assoc, z2_add_self, add_zero]
        _ = f pt + cx_c * y₀ pt := by rw [h]
    rw [this]; exact (ambientSubspace (polyMulZ2Asym 4 4)).add_mem hfA ((ambientSubspace (polyMulZ2Asym 4 4)).smul_mem cx_c (V6Sub_le_A4 hy₀))
  have hwx_newu : wx ≠ wu := by
    intro heq; subst heq; apply hfnotV6
    set cdiff := cx_c + cu
    have hx_eq : x₀ = u₀ + fun _ => cdiff := by
      funext pt; rw [hx₀_def, hu₀_def]; simp only [cdiff, Pi.add_apply]
      calc cx_c + ∑ i, wx i * pt i = (cu + cu) + cx_c + ∑ i, wx i * pt i := by rw [z2_add_self, zero_add]
        _ = _ := by ring
    have hprod : u₀ * (v₀ + y₀) = f + cdiff • y₀ := by
      funext pt; have h := congrFun hTypeL pt; rw [hx_eq] at h
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
      calc u₀ pt * (v₀ pt + y₀ pt) = (u₀ pt * v₀ pt + (u₀ pt + cdiff) * y₀ pt) + cdiff * y₀ pt := by
            rw [mul_add, add_mul, ← add_assoc, add_assoc (u₀ pt * v₀ pt + u₀ pt * y₀ pt), z2_add_self, add_zero]
        _ = f pt + cdiff * y₀ pt := by rw [h]
    have hv₀V6 : v₀ ∈ V6Sub := Submodule.add_mem_sup hav ⟨maskE8 4 4 0, by change maskE8 4 4 0 2 + maskE8 4 4 0 4 = 0; decide, rfl⟩
    have hvyV6 : v₀ + y₀ ∈ V6Sub := V6Sub.add_mem hv₀V6 hy₀
    have hA_fc : f + cdiff • y₀ ∈ ambientSubspace (polyMulZ2Asym 4 4) :=
      (ambientSubspace (polyMulZ2Asym 4 4)).add_mem hfA ((ambientSubspace (polyMulZ2Asym 4 4)).smul_mem cdiff (V6Sub_le_A4 hy₀))
    obtain ⟨δ0, hδ0, hδ0rk⟩ := sharp_quad_prod_rigidity (polySubspace_mono (by omega) hu₀)
      (ambientSubspace_polyMulZ2Asym_le_poly2 4 4 (V6Sub_le_A4 hvyV6))
      (hprod ▸ ambientSubspace_polyMulZ2Asym_le_poly2 4 4 hA_fc)
    have hδ0V6 : δ0 ∈ V6Sub := by
      rcases hδ0 with rfl | rfl | rfl
      · exact V6Sub.zero_mem
      · exact Submodule.mem_sup_left hu₀
      · exact hvyV6
    have hfcdV6 : (f + cdiff • y₀) + δ0 ∈ V6Sub :=
      Vstar_A4_le_V6Sub (Submodule.subset_span ⟨(ambientSubspace (polyMulZ2Asym 4 4)).add_mem hA_fc (V6Sub_le_A4 hδ0V6), hprod ▸ hδ0rk⟩)
    have hfeq : f = ((f + cdiff • y₀) + δ0) + cdiff • y₀ + δ0 := by
      funext pt; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc f pt = f pt + (cdiff * y₀ pt + cdiff * y₀ pt) + (δ0 pt + δ0 pt) := by rw [z2_add_self, z2_add_self, add_zero, add_zero]
        _ = _ := by ring
    rw [hfeq]; exact V6Sub.add_mem (V6Sub.add_mem hfcdV6 (V6Sub.smul_mem cdiff hy₀)) hδ0V6
  -- Cubic identity: `wedge12 (linForm8 wu) (polarForm C0) = wedge12 (linForm8 wx) (polarForm (mulQuadMask 4 4 qy))`!
  have hw12 : ∀ a₁ a₂ a₃ : Fin 8 → ZMod 2,
      wedge12 (linForm8 wu) (polarForm C0) a₁ a₂ a₃ =
      wedge12 (linForm8 wx) (polarForm (mulQuadMask 4 4 qy)) a₁ a₂ a₃ := by
    have h0 := wedge12_eq_of_sum_mul_mem_poly2 hu₀ hx₀
      (ambientSubspace_polyMulZ2Asym_le_poly2 4 4 hv₀A)
      (ambientSubspace_polyMulZ2Asym_le_poly2 4 4 (V6Sub_le_A4 hy₀))
      (hTypeL ▸ ambientSubspace_polyMulZ2Asym_le_poly2 4 4 hfA)
    intro a₁ a₂ a₃
    have h := h0 a₁ a₂ a₃
    have hlu : ∀ a, u₀ a + u₀ 0 = linForm8 wu a := fun a => by
      rw [hu₀_def]; simp [linForm8, add_comm cu, add_assoc, z2_add_self]
    have hlx : ∀ a, x₀ a + x₀ 0 = linForm8 wx a := fun a => by
      rw [hx₀_def]; simp [linForm8, add_comm cx_c, add_assoc, z2_add_self]
    have hpf_v : polarForm v₀ = polarForm C0 := by
      rw [polarForm_add, (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) hav)).mpr hav, zero_add]
    have hpf_y : polarForm y₀ = polarForm (mulQuadMask 4 4 qy) := by
      rw [← hy₀_def, polarForm_add, (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) haff_y)).mpr haff_y, zero_add]; rfl
    simpa [wedge12, hlu, hlx, hpf_v, hpf_y] using h
  -- On `ker(linForm8 wu) ∩ ker(linForm8 wx)`, `polarForm C0` vanishes identically!
  have hsep : ∃ p, linForm8 wu p = 1 ∧ linForm8 wx p = 0 := by
    by_contra hall; push Not at hall
    have hle : ∀ x, linForm8 wu x = 0 → linForm8 wx x = 0 := fun x hx => by
      have hex : ∃ q, linForm8 wu q = 1 := by
        have : ∃ i, wu i = 1 := by
          rw [hwu_eq]; have hdec : ∀ idx : Fin 15, ∃ i : Fin 8, natToVec8 (W4Vecs idx) i = 1 := by decide
          exact hdec idx
        rcases this with ⟨i, hi⟩; exact ⟨Pi.single i 1, by simp [linForm8, Pi.single_apply, hi]⟩
      rcases hex with ⟨q, hq⟩
      have hxq : linForm8 wu (x + q) = 1 := by rw [map_add, hx, hq, zero_add]
      have hwxq : linForm8 wx (x + q) = 1 := by
        rcases z2_eq_zero_or_one (linForm8 wx (x + q)) with h0 | h1; exact absurd h0 (hall (x + q) hxq); exact h1
      have hwq : linForm8 wx q = 1 := by
        rcases z2_eq_zero_or_one (linForm8 wx q) with h0 | h1; exact absurd h0 (hall q hq); exact h1
      rw [map_add, hwq] at hwxq
      rcases z2_eq_zero_or_one (linForm8 wx x) with h0 | h1; exact h0
      rw [h1, z2_add_self] at hwxq; exact absurd hwxq (by decide)
    rcases linForm8_mem_span_of_ker_inter_le wu 0 wx (fun x h1 _ => hle x h1) with ⟨a, b, hab⟩
    rcases z2_eq_zero_or_one a with rfl | rfl
    · exact hwx_ne0 (by simpa using hab)
    · exact hwx_newu (by simpa using hab)
  rcases hsep with ⟨p, hpu, hpx⟩
  have hBC0_zero : ∀ a b : Fin 8 → ZMod 2,
      linForm8 wu a = 0 → linForm8 wx a = 0 → linForm8 wu b = 0 → linForm8 wx b = 0 →
      a 0 * b 4 + a 4 * b 0 = 0 := by
    intro a b hua hxa hub hxb
    have h := hw12 p a b
    unfold wedge12 at h
    rw [hpu, hua, hub, hpx, hxa, hxb] at h
    simp only [one_mul, zero_mul, add_zero] at h
    have hC0_val : polarForm C0 a b = a 0 * b 4 + a 4 * b 0 := by
      rw [polarForm_mulQuadMask]
      rw [Fin.sum_univ_four]
      simp [hankelMat, maskE8, Fin.castAdd, Fin.natAdd]
    rwa [hC0_val] at h
  -- Deduce `∃ α β, (α ≠ 0 ∨ β ≠ 0) ∧ ∀ x ∈ ker wu ∩ ker wx, α * x 0 + β * x 4 = 0`!
  have hex_ab : ∃ α β : ZMod 2, (α ≠ 0 ∨ β ≠ 0) ∧
      ∀ x : Fin 8 → ZMod 2, linForm8 wu x = 0 → linForm8 wx x = 0 → α * x 0 + β * x 4 = 0 := by
    by_contra hall; push Not at hall
    obtain ⟨a, hua, hxa, ha0⟩ := hall 1 0 (Or.inl (by decide))
    obtain ⟨b, hub, hxb, hb4⟩ := hall 0 1 (Or.inr (by decide))
    obtain ⟨c, huc, hxc, hc04⟩ := hall 1 1 (Or.inl (by decide))
    simp only [one_mul, zero_mul, add_zero, zero_add] at ha0 hb4 hc04
    have ha0' : a 0 = 1 := by rcases z2_eq_zero_or_one (a 0) with h | h; exact absurd h ha0; exact h
    have hb4' : b 4 = 1 := by rcases z2_eq_zero_or_one (b 4) with h | h; exact absurd h hb4; exact h
    have hc04' : c 0 + c 4 = 1 := by rcases z2_eq_zero_or_one (c 0 + c 4) with h | h; exact absurd h hc04; exact h
    have hab := hBC0_zero a b hua hxa hub hxb
    rw [ha0', hb4', one_mul] at hab
    have ha4' : a 4 = 1 := by
      rcases z2_eq_zero_or_one (a 4) with h | h
      · rw [h, zero_mul, add_zero] at hab; exact absurd hab (by decide)
      · exact h
    have hac := hBC0_zero a c hua hxa huc hxc
    rw [ha0', ha4', one_mul, one_mul, add_comm, hc04'] at hac
    exact absurd hac (by decide)
  rcases hex_ab with ⟨α, β, hab_nz, hab_kill⟩
  have hlin_ab : ∀ x, linForm8 (α • Pi.single 0 1 + β • Pi.single 4 1) x = α * x 0 + β * x 4 := fun x => by
    simp [linForm8, Fin.sum_univ_eight, Pi.single_apply]
  rcases linForm8_mem_span_of_ker_inter_le wu wx (α • Pi.single 0 1 + β • Pi.single 4 1)
    (fun x h1 h2 => by rw [hlin_ab]; exact hab_kill x h1 h2) with ⟨γ, η, hspan⟩
  have hη1 : η = 1 := by
    rcases z2_eq_zero_or_one η with rfl | rfl
    · exfalso
      simp only [zero_smul, add_zero] at hspan
      rcases z2_eq_zero_or_one γ with rfl | rfl
      · simp only [zero_smul] at hspan
        have h0 := congrFun hspan 0; have h4 := congrFun hspan 4
        simp at h0 h4
        rcases hab_nz with h | h; exact h h0; exact h h4
      · simp only [one_smul] at hspan
        rw [hwu_eq] at hspan
        have hdec : ∀ i : Fin 15, ∀ a b : ZMod 2, (a ≠ 0 ∨ b ≠ 0) →
            ∃ k : Fin 8,
              (a * (Pi.single 0 (1 : ZMod 2) : Fin 8 → ZMod 2) k + b * (Pi.single 4 (1 : ZMod 2) : Fin 8 → ZMod 2) k) ≠
              natToVec8 (W4Vecs i) k := by
          decide
        rcases hdec idx α β hab_nz with ⟨k, hk⟩
        exact hk (by simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hspan k)
    · rfl
  subst hη1
  have hwx_form : wx = γ • wu + α • Pi.single 0 1 + β • Pi.single 4 1 := by
    funext k; have h := congrFun hspan k; simp only [one_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    calc wx k = (γ * wu k + wx k) + γ * wu k := by rw [add_comm (γ * wu k), add_assoc, z2_add_self, add_zero]
      _ = (α * (Pi.single 0 (1 : ZMod 2) : Fin 8 → ZMod 2) k + β * (Pi.single 4 (1 : ZMod 2) : Fin 8 → ZMod 2) k) + γ * wu k := by rw [← h]
      _ = _ := by ring
  rcases z2_eq_zero_or_one γ with rfl | rfl
  · -- **Case A1 (`wx = α e_0 + β e_4`):** algebraic contradiction.
    simp only [zero_smul, zero_add] at hwx_form
    have hwx_single : ∀ i : Fin 8, linForm8 wx (Pi.single i 1) = wx i := linForm8_single wx
    have hwx_K0 : ∀ i : Fin 8, i ≠ 0 → i ≠ 4 → wx i = 0 := fun i h0 h4 => by
      rw [hwx_form]; simp [h0, h4]
    have hqy_zero : ∀ i j : Fin 8, i ≠ 0 → i ≠ 4 → j ≠ 0 → j ≠ 4 → polar4Basis qy i j = 0 := by
      intro i j hi0 hi4 hj0 hj4
      have hex_z : ∃ z : Fin 8, (z = 0 ∨ z = 4) ∧ wx z = 1 := by
        rcases hab_nz with hα | hβ
        · refine ⟨0, Or.inl rfl, ?_⟩
          rw [hwx_form]; simp
          rcases z2_eq_zero_or_one α with h0 | h1; exact absurd h0 hα; exact h1
        · refine ⟨4, Or.inr rfl, ?_⟩
          rw [hwx_form]; simp
          rcases z2_eq_zero_or_one β with h0 | h1; exact absurd h0 hβ; exact h1
      rcases hex_z with ⟨z, hz, hwxz⟩
      have h := hw12 (Pi.single z 1) (Pi.single i 1) (Pi.single j 1)
      unfold wedge12 at h
      simp only [C0, hwx_single, hwxz, hwx_K0 i hi0 hi4, hwx_K0 j hj0 hj4, polarForm_mulQuadMask4_single,
        zero_mul, one_mul, add_zero] at h
      have hC0_zero : ∀ a b : Fin 8, (a ≠ 0 ∧ a ≠ 4) ∨ (b ≠ 0 ∧ b ≠ 4) →
          polar4Basis (maskE8 4 4 0) a b = 0 := by decide
      rw [hC0_zero i j (Or.inl ⟨hi0, hi4⟩), hC0_zero z j (Or.inr ⟨hj0, hj4⟩), hC0_zero z i (Or.inr ⟨hi0, hi4⟩)] at h
      simpa using h.symm
    have hqy26 : qy 2 = 0 ∧ qy 3 = 0 ∧ qy 4 = 0 ∧ qy 5 = 0 ∧ qy 6 = 0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [polar4Basis] using hqy_zero 1 5 (by decide) (by decide) (by decide) (by decide)
      · simpa [polar4Basis] using hqy_zero 1 6 (by decide) (by decide) (by decide) (by decide)
      · simpa [polar4Basis] using hqy_zero 1 7 (by decide) (by decide) (by decide) (by decide)
      · simpa [polar4Basis] using hqy_zero 2 7 (by decide) (by decide) (by decide) (by decide)
      · simpa [polar4Basis] using hqy_zero 3 7 (by decide) (by decide) (by decide) (by decide)
    have hex_k : ∃ k : Fin 8, (k = 2 ∨ k = 3 ∨ k = 6 ∨ k = 7) ∧ wu k = 1 := by
      rw [hwu_eq]
      have hdec : ∀ i : Fin 15, ∃ k : Fin 8, (k = 2 ∨ k = 3 ∨ k = 6 ∨ k = 7) ∧ natToVec8 (W4Vecs i) k = 1 := by decide
      exact hdec idx
    rcases hex_k with ⟨k, hk, hwuk⟩
    have h := hw12 (Pi.single 0 1) (Pi.single 4 1) (Pi.single k 1)
    unfold wedge12 at h
    simp only [C0, hwx_single, linForm8_single, hwuk, polarForm_mulQuadMask4_single] at h
    have hC0_04k : ∀ kv : Fin 8, (kv = 2 ∨ kv = 3 ∨ kv = 6 ∨ kv = 7) →
        polar4Basis (maskE8 4 4 0) 4 kv = 0 ∧ polar4Basis (maskE8 4 4 0) 0 kv = 0 ∧
        polar4Basis (maskE8 4 4 0) 0 4 = 1 := by decide
    have hc0v := hC0_04k k hk
    rw [hc0v.1, hc0v.2.1, hc0v.2.2, mul_zero, mul_zero, zero_add, zero_add, one_mul] at h
    rcases hk with rfl | rfl | rfl | rfl
    · rw [hwx_K0 2 (by decide) (by decide), zero_mul, add_zero] at h
      simp only [polar4Basis, show ¬ ((4 : Fin 8).val < 4 ∧ 4 ≤ (2 : Fin 8).val) by decide,
        show (4 : Fin 8).val ≥ 4 ∧ (2 : Fin 8).val < 4 by decide,
        show ¬ ((0 : Fin 8).val < 4 ∧ 4 ≤ (2 : Fin 8).val) by decide, ↓reduceDIte] at h
      change 1 = wx 0 * qy 2 + wx 4 * 0 at h
      rw [hqy26.1, mul_zero, mul_zero, add_zero] at h; exact absurd h (by decide)
    · rw [hwx_K0 3 (by decide) (by decide), zero_mul, add_zero] at h
      simp only [polar4Basis, show ¬ ((4 : Fin 8).val < 4 ∧ 4 ≤ (3 : Fin 8).val) by decide,
        show (4 : Fin 8).val ≥ 4 ∧ (3 : Fin 8).val < 4 by decide,
        show ¬ ((0 : Fin 8).val < 4 ∧ 4 ≤ (3 : Fin 8).val) by decide, ↓reduceDIte] at h
      change 1 = wx 0 * qy 3 + wx 4 * 0 at h
      rw [hqy26.2.1, mul_zero, mul_zero, add_zero] at h; exact absurd h (by decide)
    · rw [hwx_K0 6 (by decide) (by decide), zero_mul, add_zero] at h
      simp only [polar4Basis,
        show ¬ ((4 : Fin 8).val ≥ 4 ∧ (6 : Fin 8).val < 4) by decide,
        show (0 : Fin 8).val < 4 ∧ 4 ≤ (6 : Fin 8).val by decide, ↓reduceDIte] at h
      change 1 = wx 0 * 0 + wx 4 * qy 2 at h
      rw [hqy26.1, mul_zero, mul_zero, add_zero] at h; exact absurd h (by decide)
    · rw [hwx_K0 7 (by decide) (by decide), zero_mul, add_zero] at h
      simp only [polar4Basis,
        show ¬ ((4 : Fin 8).val ≥ 4 ∧ (7 : Fin 8).val < 4) by decide,
        show (0 : Fin 8).val < 4 ∧ 4 ≤ (7 : Fin 8).val by decide, ↓reduceDIte] at h
      change 1 = wx 0 * 0 + wx 4 * qy 3 at h
      rw [hqy26.2.1, mul_zero, mul_zero, add_zero] at h; exact absurd h (by decide)
  · -- **Case A2 (`wx = wu + α e_0 + β e_4`):** 11-triple `decide` proves `qy|_K = 0` → `polarRank (f'|_K) ≤ 2`!
    simp only [one_smul] at hwx_form
    have hqy26 : qy 2 = 0 ∧ qy 3 = 0 ∧ qy 4 = 0 ∧ qy 5 = 0 ∧ qy 6 = 0 := by
      let tval : ℕ := (if qy 2 = 1 then 1 else 0) + (if qy 3 = 1 then 2 else 0) +
        (if qy 5 = 1 then 4 else 0) + (if qy 6 = 1 then 8 else 0)
      have ht_lt : tval < 16 := by dsimp [tval]; split_ifs <;> omega
      have hqy4 : qy 4 = qy 2 := (z2_eq_of_add_eq_zero hqy_Q6).symm
      have hqy_match : ∀ a b : Fin 8, a ≠ 0 → a ≠ 4 → b ≠ 0 → b ≠ 4 →
          polar4Basis qy a b = polar4Basis (natToMask4 (depA2Mask ⟨tval, ht_lt⟩)) a b := by
        intro a b ha0 ha4 hb0 hb4
        have hbits : qy 2 = natToMask4 (depA2Mask ⟨tval, ht_lt⟩) 2 ∧
            qy 3 = natToMask4 (depA2Mask ⟨tval, ht_lt⟩) 3 ∧
            qy 4 = natToMask4 (depA2Mask ⟨tval, ht_lt⟩) 4 ∧
            qy 5 = natToMask4 (depA2Mask ⟨tval, ht_lt⟩) 5 ∧
            qy 6 = natToMask4 (depA2Mask ⟨tval, ht_lt⟩) 6 := by
          have hdec : ∀ b2 b3 b5 b6 : ZMod 2,
              let tv := (if b2 = 1 then 1 else 0) + (if b3 = 1 then 2 else 0) +
                (if b5 = 1 then 4 else 0) + (if b6 = 1 then 8 else 0)
              let mk := 4 * (tv % 2) + 8 * ((tv / 2) % 2) + 16 * (tv % 2) + 32 * ((tv / 4) % 2) + 64 * ((tv / 8) % 2)
              b2 = natToMask4 mk 2 ∧ b3 = natToMask4 mk 3 ∧ b2 = natToMask4 mk 4 ∧
              b5 = natToMask4 mk 5 ∧ b6 = natToMask4 mk 6 := by decide
          simpa [depA2Mask, tval, hqy4] using hdec (qy 2) (qy 3) (qy 5) (qy 6)
        have hs_eq : ∀ s : Fin 7, 2 ≤ s.val → qy s = natToMask4 (depA2Mask ⟨tval, ht_lt⟩) s := by
          intro s hs; fin_cases s
          · exact absurd hs (by decide)
          · exact absurd hs (by decide)
          · exact hbits.1
          · exact hbits.2.1
          · exact hbits.2.2.1
          · exact hbits.2.2.2.1
          · exact hbits.2.2.2.2
        unfold polar4Basis
        split_ifs with h1 h2
        · exact hs_eq _ (by
            have : a.val ≠ 0 := fun h => ha0 (Fin.ext h)
            have : b.val ≠ 4 := fun h => hb4 (Fin.ext h)
            dsimp only; omega)
        · exact hs_eq _ (by
            have : a.val ≠ 4 := fun h => ha4 (Fin.ext h)
            have : b.val ≠ 0 := fun h => hb0 (Fin.ext h)
            dsimp only; omega)
        · rfl
      have ht0 : tval = 0 := by
        by_contra hne
        obtain ⟨r, hr⟩ := depA2_kill_ok idx ⟨tval, ht_lt⟩ hne
        set tr := depA2Triples r
        have htr_K : tr.1 ≠ 0 ∧ tr.1 ≠ 4 ∧ tr.2.1 ≠ 0 ∧ tr.2.1 ≠ 4 ∧ tr.2.2 ≠ 0 ∧ tr.2.2 ≠ 4 := by
          fin_cases r <;> decide
        have h := hw12 (Pi.single tr.1 1) (Pi.single tr.2.1 1) (Pi.single tr.2.2 1)
        unfold wedge12 at h
        have hwx_s : ∀ i : Fin 8, i ≠ 0 → i ≠ 4 → linForm8 wx (Pi.single i 1) = wu i := fun i h0 h4 => by
          rw [linForm8_single, hwx_form]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h4,
            mul_zero, add_zero]
        simp only [C0, linForm8_single, hwx_s tr.1 htr_K.1 htr_K.2.1, hwx_s tr.2.1 htr_K.2.2.1 htr_K.2.2.2.1,
          hwx_s tr.2.2 htr_K.2.2.2.2.1 htr_K.2.2.2.2.2, polarForm_mulQuadMask4_single] at h
        have hC0_K : ∀ a b : Fin 8, a ≠ 0 → a ≠ 4 → b ≠ 0 → b ≠ 4 → polar4Basis (maskE8 4 4 0) a b = 0 := by decide
        rw [hC0_K tr.2.1 tr.2.2 htr_K.2.2.1 htr_K.2.2.2.1 htr_K.2.2.2.2.1 htr_K.2.2.2.2.2,
          hC0_K tr.1 tr.2.2 htr_K.1 htr_K.2.1 htr_K.2.2.2.2.1 htr_K.2.2.2.2.2,
          hC0_K tr.1 tr.2.1 htr_K.1 htr_K.2.1 htr_K.2.2.1 htr_K.2.2.2.1,
          hqy_match tr.2.1 tr.2.2 htr_K.2.2.1 htr_K.2.2.2.1 htr_K.2.2.2.2.1 htr_K.2.2.2.2.2,
          hqy_match tr.1 tr.2.2 htr_K.1 htr_K.2.1 htr_K.2.2.2.2.1 htr_K.2.2.2.2.2,
          hqy_match tr.1 tr.2.1 htr_K.1 htr_K.2.1 htr_K.2.2.1 htr_K.2.2.2.1, hwu_eq] at h
        simp only [mul_zero, add_zero] at h
        have hr' : natToVec8 (W4Vecs idx) tr.1 * polar4Basis (natToMask4 (depA2Mask ⟨tval, ht_lt⟩)) tr.2.1 tr.2.2 +
            natToVec8 (W4Vecs idx) tr.2.1 * polar4Basis (natToMask4 (depA2Mask ⟨tval, ht_lt⟩)) tr.1 tr.2.2 +
            natToVec8 (W4Vecs idx) tr.2.2 * polar4Basis (natToMask4 (depA2Mask ⟨tval, ht_lt⟩)) tr.1 tr.2.1 = 1 := hr
        rw [← h] at hr'; exact absurd hr' (by decide)
      have h0s : qy 2 = 0 ∧ qy 3 = 0 ∧ qy 5 = 0 ∧ qy 6 = 0 := by
        dsimp [tval] at ht0
        have hdec : ∀ b2 b3 b5 b6 : ZMod 2,
            (if b2 = 1 then 1 else 0) + (if b3 = 1 then 2 else 0) +
            (if b5 = 1 then 4 else 0) + (if b6 = 1 then 8 else 0) = 0 →
            b2 = 0 ∧ b3 = 0 ∧ b5 = 0 ∧ b6 = 0 := by decide
        exact hdec (qy 2) (qy 3) (qy 5) (qy 6) ht0
      exact ⟨h0s.1, h0s.2.1, hqy4.trans h0s.1, h0s.2.2.1, h0s.2.2.2⟩
    -- Now on `LK0`: `C0 (LK0 y) = 0`, `mulQuadMask 4 4 qy (LK0 y) = 0`, `x₀ (LK0 y) = u₀ (LK0 y) + (cx_c + cu)`!
    have hC0_LK : ∀ y, C0 (LK0 y) = 0 := fun y => by
      change mulQuadMask 4 4 (maskE8 4 4 0) (LK0 y) = 0
      rw [mulQuadMask_eq_bilinear, Fin.sum_univ_four]
      simp [hankelMat, maskE8, LK0, Fin.castAdd, Fin.natAdd]
    have hqy_LK : ∀ y, mulQuadMask 4 4 qy (LK0 y) = 0 := fun y => by
      rw [mulQuadMask_eq_bilinear]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      fin_cases i <;> fin_cases j <;>
        simp [hankelMat, LK0, Fin.castAdd, Fin.natAdd, hqy26.1, hqy26.2.1, hqy26.2.2.1, hqy26.2.2.2.1, hqy26.2.2.2.2]
    have hx_LK : ∀ y, x₀ (LK0 y) = u₀ (LK0 y) + (cx_c + cu) := fun y => by
      rw [hx₀_def, hu₀_def]
      dsimp only
      have hsum : ∑ i : Fin 8, wx i * LK0 y i = ∑ i : Fin 8, wu i * LK0 y i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        fin_cases i <;> simp [hwx_form, LK0]
      rw [hsum]
      calc cx_c + ∑ i : Fin 8, wu i * LK0 y i
          = (cu + cu) + cx_c + ∑ i : Fin 8, wu i * LK0 y i := by rw [z2_add_self, zero_add]
        _ = _ := by ring
    have hδ_LK_aff : (fun y => δ (LK0 y)) ∈ affineSubspace 6 := by
      rcases hδ_mem with hδ | hδ | hδ
      · rw [hδ]; exact (affineSubspace 6).zero_mem
      · rw [hδ]; simpa using comp_affine_mem_polySubspace hx₀ LK0 0
      · rw [hδ]
        have hy_eq : (fun y => y₀ (LK0 y)) = fun y => aff_y (LK0 y) := funext fun y => by
          rw [← hy₀_def]; simp only [Pi.add_apply]; change aff_y (LK0 y) + mulQuadMask 4 4 qy (LK0 y) = _; rw [hqy_LK, add_zero]
        rw [hy_eq]; simpa using comp_affine_mem_polySubspace haff_y LK0 0
    have hfd_LK : (fun y => (f + δ) (LK0 y)) =
        (fun y => u₀ (LK0 y)) * (fun y => (aff_v + aff_y) (LK0 y)) +
        ((cx_c + cu) • (fun y => aff_y (LK0 y)) + fun y => δ (LK0 y)) := by
      funext y
      have hf_y := congrFun hTypeL (LK0 y)
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, v₀] at hf_y ⊢
      rw [← hf_y, hC0_LK, add_zero, hx_LK, ← hy₀_def]
      simp only [Pi.add_apply]
      change u₀ (LK0 y) * aff_v (LK0 y) + (u₀ (LK0 y) + (cx_c + cu)) * (aff_y (LK0 y) + mulQuadMask 4 4 qy (LK0 y)) + δ (LK0 y) = _
      rw [hqy_LK, add_zero]; ring
    have hrk_le2 : polarRank (fun y => (f + δ) (LK0 y)) ≤ 2 := by
      rw [hfd_LK, polarRank_add_affine _ ((affineSubspace 6).add_mem
        ((affineSubspace 6).smul_mem _ (by simpa using comp_affine_mem_polySubspace haff_y LK0 0)) hδ_LK_aff)]
      exact polarRank_mul_affine_le_two (by simpa using comp_affine_mem_polySubspace hu₀ LK0 0)
        (by simpa using comp_affine_mem_polySubspace ((affineSubspace 8).add_mem hav haff_y) LK0 0)
    omega

private def collBTriples : Fin 6 → Fin 8 × Fin 8 × Fin 8
  | ⟨0, _⟩ => (2, 3, 7) | ⟨1, _⟩ => (3, 6, 7) | ⟨2, _⟩ => (2, 7, 5)
  | ⟨3, _⟩ => (3, 7, 1) | ⟨4, _⟩ => (2, 3, 4) | _      => (3, 7, 4)

private def qstarNoC0 : Fin 6 → ℕ
  | ⟨0, _⟩ => 0x3e | ⟨1, _⟩ => 0x3f | ⟨2, _⟩ => 0x40
  | ⟨3, _⟩ => 0x41 | ⟨4, _⟩ => 0x7e | _      => 0x7f

private theorem collB_kill_ok :
    ∀ idx : Fin 15, ∀ j : Fin 6,
      ∃ r : Fin 6,
        let tr := collBTriples r
        let w := natToVec8 (W4Vecs idx)
        let m := natToMask4 (qstarNoC0 j)
        w tr.1 * polar4Basis m tr.2.1 tr.2.2 +
        w tr.2.1 * polar4Basis m tr.1 tr.2.2 +
        w tr.2.2 * polar4Basis m tr.1 tr.2.1 = 1 := by
  decide

private theorem polyMulZ2Asym_4_typeL_cubic_coll_p0
    {u₀ aff_v aff_x aff_y f : Z2Fun 8} {b0 b2 b4 : ZMod 2}
    (hu₀ : u₀ ∈ affineSubspace 8) (hav : aff_v ∈ affineSubspace 8)
    (hax : aff_x ∈ affineSubspace 8) (hay : aff_y ∈ affineSubspace 8)
    (hfA : f ∈ ambientSubspace (polyMulZ2Asym 4 4))
    (hfnotV6 : f ∉ V6Sub)
    (hg₀notA : u₀ * (aff_v + mulQuadMask 4 4 (b0 • maskC0 4 4 + b2 • maskCInf 4 4 + b4 • maskC1 4 4)) ∉
      ambientSubspace (polyMulZ2Asym 4 4))
    (hTypeL : u₀ * (aff_v + mulQuadMask 4 4 (b0 • maskC0 4 4 + b2 • maskCInf 4 4 + b4 • maskC1 4 4)) +
      (aff_x + mulQuadMask 4 4 (maskE8 4 4 0)) * (aff_y + mulQuadMask 4 4 (maskE8 4 4 1)) = f) : False := by
  set C0 := mulQuadMask 4 4 (maskE8 4 4 0)
  set C0' := mulQuadMask 4 4 (maskE8 4 4 1)
  set qv := b0 • maskC0 4 4 + b2 • maskCInf 4 4 + b4 • maskC1 4 4
  set v₀ := aff_v + mulQuadMask 4 4 qv
  set x₀ := aff_x + C0
  set y₀ := aff_y + C0'
  have hv₀A : v₀ ∈ ambientSubspace (polyMulZ2Asym 4 4) := by
    rw [ambientSubspace_polyMulZ2Asym_eq]; exact Submodule.add_mem_sup hav ⟨qv, rfl⟩
  have hx₀V6 : x₀ ∈ V6Sub := Submodule.add_mem_sup hax ⟨maskE8 4 4 0, by change maskE8 4 4 0 2 + maskE8 4 4 0 4 = 0; decide, rfl⟩
  have hy₀V6 : y₀ ∈ V6Sub := Submodule.add_mem_sup hay ⟨maskE8 4 4 1, by change maskE8 4 4 1 2 + maskE8 4 4 1 4 = 0; decide, rfl⟩
  rcases (mem_affineSubspace_iff u₀).mp hu₀ with ⟨cu, wu, hu₀_def⟩
  obtain ⟨⟨δ, hδ_mem, hK4⟩, ⟨idx, hidx⟩⟩ :=
    cubic_typeL_extract_cf4 hu₀_def hv₀A hx₀V6 hy₀V6 hfA hfnotV6 hg₀notA hTypeL
  have hwu_eq : wu = natToVec8 (W4Vecs idx) := by rw [hidx, (vec8ToNat_spec wu).2]
  -- Rewrite cubic part: `u₀ * mulQuadMask qv + L' * C0' + aff_y * C0 ∈ polySubspace 8 2` where `L' = aff_x + a₀ + b₀ + 1`!
  let a0f : Z2Fun 8 := fun x => x (Fin.castAdd 4 (0 : Fin 4))
  let b0f : Z2Fun 8 := fun x => x (Fin.natAdd 4 (0 : Fin 4))
  let L' : Z2Fun 8 := aff_x + a0f + b0f + (fun _ => 1)
  have hL'_aff : L' ∈ affineSubspace 8 :=
    (affineSubspace 8).add_mem ((affineSubspace 8).add_mem ((affineSubspace 8).add_mem hax
      (coord_mem_affineSubspace _)) (coord_mem_affineSubspace _)) (const_mem_affineSubspace 1)
  have hC0_C0' : C0 * C0' = (a0f + b0f + fun _ => 1) * C0' := by
    funext x
    have h0 : C0 x = a0f x * b0f x := by
      change mulQuadMask 4 4 (maskE8 4 4 0) x = _
      rw [mulQuadMask_maskE8_eq_Q16 (na := 4) (nb := 4) (by omega) (by omega) 0 x]
      simp [Q16Basis, π16, placeForm, a0f, b0f]
    have h1 : C0' x = a0f x * x (Fin.natAdd 4 (1 : Fin 4)) + x (Fin.castAdd 4 (1 : Fin 4)) * b0f x := by
      change mulQuadMask 4 4 (maskE8 4 4 1) x = _
      rw [mulQuadMask_maskE8_eq_Q16 (na := 4) (nb := 4) (by omega) (by omega) 1 x]
      simp [Q16Basis, π16, placeForm, a0f, b0f]
    simp only [Pi.mul_apply, Pi.add_apply, h0, h1]
    set a0 := a0f x; set b0v := b0f x
    set a1 := x (Fin.castAdd 4 (1 : Fin 4)); set b1 := x (Fin.natAdd 4 (1 : Fin 4))
    have ha0 := z2_mul_self a0; have hb0 := z2_mul_self b0v
    have h21 := z2_add_self (a0 * b1); have h22 := z2_add_self (a1 * b0v)
    calc (a0 * b0v) * (a0 * b1 + a1 * b0v)
        = (a0 * a0) * (b0v * b1) + a0 * a1 * (b0v * b0v) := by ring
      _ = a0 * (b0v * b1) + a0 * a1 * b0v + (a0 * b1 + a0 * b1) + (a1 * b0v + a1 * b0v) := by
          rw [ha0, hb0, h21, h22, add_zero, add_zero]
      _ = (a0 * a0) * b1 + a0 * a1 * b0v + a0 * (b0v * b1) + a1 * (b0v * b0v) + a0 * b1 + a1 * b0v := by
          rw [ha0, hb0]; ring
      _ = (a0 + b0v + 1) * (a0 * b1 + a1 * b0v) := by ring
  have hcub2 : u₀ * mulQuadMask 4 4 qv + (L' * C0' + aff_y * C0) ∈ polySubspace 8 2 := by
    have heq : u₀ * mulQuadMask 4 4 qv + (L' * C0' + aff_y * C0) = f + u₀ * aff_v + aff_x * aff_y := by
      funext pt
      have hf_pt := congrFun hTypeL pt
      have hcc_pt := congrFun hC0_C0' pt
      simp only [L', v₀, x₀, y₀, Pi.add_apply, Pi.mul_apply] at hf_pt hcc_pt ⊢
      rw [← hf_pt]
      have h1 := z2_add_self (u₀ pt * aff_v pt); have h2 := z2_add_self (aff_x pt * aff_y pt)
      calc u₀ pt * mulQuadMask 4 4 qv pt + ((aff_x pt + a0f pt + b0f pt + 1) * C0' pt + aff_y pt * C0 pt)
          = u₀ pt * mulQuadMask 4 4 qv pt + aff_x pt * C0' pt + (a0f pt + b0f pt + 1) * C0' pt + aff_y pt * C0 pt := by ring
        _ = u₀ pt * mulQuadMask 4 4 qv pt + aff_x pt * C0' pt + C0 pt * C0' pt + aff_y pt * C0 pt := by rw [← hcc_pt]
        _ = u₀ pt * mulQuadMask 4 4 qv pt + aff_x pt * C0' pt + C0 pt * C0' pt + aff_y pt * C0 pt +
            (u₀ pt * aff_v pt + u₀ pt * aff_v pt) + (aff_x pt * aff_y pt + aff_x pt * aff_y pt) := by
              rw [h1, h2, add_zero, add_zero]
        _ = _ := by ring
    rw [heq]
    exact (polySubspace 8 2).add_mem ((polySubspace 8 2).add_mem (ambientSubspace_polyMulZ2Asym_le_poly2 4 4 hfA)
      (mul_mem_polySubspace hu₀ hav)) (mul_mem_polySubspace hax hay)
  have hw3 : ∀ x₁ x₂ x₃ : Fin 8 → ZMod 2,
      wedge12 (linForm8 wu) (polarForm (mulQuadMask 4 4 qv)) x₁ x₂ x₃ +
      wedge12 (fun a => L' a + L' 0) (polarForm C0') x₁ x₂ x₃ +
      wedge12 (fun a => aff_y a + aff_y 0) (polarForm C0) x₁ x₂ x₃ = 0 := fun x₁ x₂ x₃ => by
    have h0 := dDeriv_zero_of_polySubspace_zero x₁ (dDeriv_mem_polySubspace x₂ (dDeriv_mem_polySubspace x₃ hcub2))
    rw [dDeriv_add, dDeriv_add, dDeriv_add, dDeriv_add, dDeriv_add, dDeriv_add,
      dDeriv3_affine_mul_quad hu₀ (mulQuadMask_mem_polySubspace 4 4 qv),
      dDeriv3_affine_mul_quad hL'_aff (mulQuadMask_mem_polySubspace 4 4 _),
      dDeriv3_affine_mul_quad hay (mulQuadMask_mem_polySubspace 4 4 _)] at h0
    have hlu : ∀ a, u₀ a + u₀ 0 = linForm8 wu a := fun a => by
      rw [hu₀_def]; simp [linForm8, add_comm cu, add_assoc, z2_add_self]
    have h := congrFun h0 0
    simp only [Pi.add_apply, Pi.zero_apply] at h
    simpa [wedge12, hlu, add_assoc] using h
  -- Step 1: On `collBTriples`, `C0` and `C0'` BOTH vanish (`i, j ∈ {2, 3, 6, 7}`), forcing `b2 = 0 ∧ b4 = 0`!
  have hb24 : b2 = 0 ∧ b4 = 0 := by
    by_contra hnot
    have hex_j : ∃ j : Fin 6, qv = natToMask4 (qstarNoC0 j) := by
      have hdec : ∀ c0 c2 c4 : ZMod 2, ¬ (c2 = 0 ∧ c4 = 0) →
          ∃ j : Fin 6, ∀ k : Fin 7, (c0 • maskC0 4 4 + c2 • maskCInf 4 4 + c4 • maskC1 4 4) k =
            natToMask4 (qstarNoC0 j) k := by decide
      rcases hdec b0 b2 b4 hnot with ⟨j, hj⟩
      exact ⟨j, funext hj⟩
    rcases hex_j with ⟨j, hqv_eq⟩
    obtain ⟨r, hr⟩ := collB_kill_ok idx j
    set tr := collBTriples r
    have h0 := hw3 (Pi.single tr.1 1) (Pi.single tr.2.1 1) (Pi.single tr.2.2 1)
    have hC0_zero : polarForm C0 (Pi.single tr.2.1 1) (Pi.single tr.2.2 1) = 0 ∧
        polarForm C0 (Pi.single tr.1 1) (Pi.single tr.2.2 1) = 0 ∧
        polarForm C0 (Pi.single tr.1 1) (Pi.single tr.2.1 1) = 0 := by
      simp only [C0, polarForm_mulQuadMask4_single]; fin_cases r <;> decide
    have hC0'_zero : polarForm C0' (Pi.single tr.2.1 1) (Pi.single tr.2.2 1) = 0 ∧
        polarForm C0' (Pi.single tr.1 1) (Pi.single tr.2.2 1) = 0 ∧
        polarForm C0' (Pi.single tr.1 1) (Pi.single tr.2.1 1) = 0 := by
      simp only [C0', polarForm_mulQuadMask4_single]; fin_cases r <;> decide
    unfold wedge12 at h0
    rw [hC0_zero.1, hC0_zero.2.1, hC0_zero.2.2, hC0'_zero.1, hC0'_zero.2.1, hC0'_zero.2.2] at h0
    simp only [mul_zero, add_zero] at h0
    simp only [linForm8_single, hwu_eq, hqv_eq, polarForm_mulQuadMask4_single] at h0
    have hr' : natToVec8 (W4Vecs idx) tr.1 * polar4Basis (natToMask4 (qstarNoC0 j)) tr.2.1 tr.2.2 +
        natToVec8 (W4Vecs idx) tr.2.1 * polar4Basis (natToMask4 (qstarNoC0 j)) tr.1 tr.2.2 +
        natToVec8 (W4Vecs idx) tr.2.2 * polar4Basis (natToMask4 (qstarNoC0 j)) tr.1 tr.2.1 = 1 := hr
    rw [h0] at hr'; exact absurd hr' (by decide)
  -- Step 2: Since `qv = b0 • maskC0 4 4`, `L' * C0' + (b0 • u₀ + aff_y) * C0 ∈ polySubspace 8 2`,
  -- forcing `L' (e_k) + L' 0 = 0` for all `k ∈ {1, 2, 3, 5, 6, 7}`!
  have hqv_eq : qv = b0 • maskE8 4 4 0 := by
    simp only [qv, hb24.1, hb24.2, zero_smul, add_zero]; rfl
  have hC0_qv : mulQuadMask 4 4 qv = b0 • C0 := by
    change mulQuadMaskLM 4 4 qv = b0 • mulQuadMaskLM 4 4 (maskE8 4 4 0)
    rw [hqv_eq, map_smul]
  have hw2 : ∀ x₁ x₂ x₃ : Fin 8 → ZMod 2,
      wedge12 (fun a => L' a + L' 0) (polarForm C0') x₁ x₂ x₃ +
      wedge12 (fun a => b0 * linForm8 wu a + (aff_y a + aff_y 0)) (polarForm C0) x₁ x₂ x₃ = 0 := fun x₁ x₂ x₃ => by
    have h := hw3 x₁ x₂ x₃
    have hpf_qv : polarForm (mulQuadMask 4 4 qv) = b0 • polarForm C0 := by
      rw [hC0_qv, polarForm_smul]
    rw [hpf_qv] at h
    unfold wedge12 at h ⊢
    simp only [LinearMap.smul_apply, smul_eq_mul] at h
    calc (L' x₁ + L' 0) * polarForm C0' x₂ x₃ + (L' x₂ + L' 0) * polarForm C0' x₁ x₃ + (L' x₃ + L' 0) * polarForm C0' x₁ x₂ +
          ((b0 * linForm8 wu x₁ + (aff_y x₁ + aff_y 0)) * polarForm C0 x₂ x₃ +
           (b0 * linForm8 wu x₂ + (aff_y x₂ + aff_y 0)) * polarForm C0 x₁ x₃ +
           (b0 * linForm8 wu x₃ + (aff_y x₃ + aff_y 0)) * polarForm C0 x₁ x₂)
        = (linForm8 wu x₁ * (b0 * polarForm C0 x₂ x₃) + linForm8 wu x₂ * (b0 * polarForm C0 x₁ x₃) +
           linForm8 wu x₃ * (b0 * polarForm C0 x₁ x₂)) +
          ((L' x₁ + L' 0) * polarForm C0' x₂ x₃ + (L' x₂ + L' 0) * polarForm C0' x₁ x₃ + (L' x₃ + L' 0) * polarForm C0' x₁ x₂) +
          ((aff_y x₁ + aff_y 0) * polarForm C0 x₂ x₃ + (aff_y x₂ + aff_y 0) * polarForm C0 x₁ x₃ +
           (aff_y x₃ + aff_y 0) * polarForm C0 x₁ x₂) := by ring
      _ = 0 := h
  have hL'_kill : ∀ k : Fin 8, k ≠ 0 → k ≠ 4 → L' (Pi.single k 1) + L' 0 = 0 := by
    intro k hk0 hk4
    by_cases hk5 : k = 5
    · subst hk5
      have h := hw2 (Pi.single 4 1) (Pi.single 1 1) (Pi.single 5 1)
      unfold wedge12 at h
      simp only [C0, C0', polarForm_mulQuadMask4_single] at h
      have hvals : polar4Basis (maskE8 4 4 1) 1 5 = 0 ∧ polar4Basis (maskE8 4 4 1) 4 5 = 0 ∧
          polar4Basis (maskE8 4 4 1) 4 1 = 1 ∧
          polar4Basis (maskE8 4 4 0) 1 5 = 0 ∧ polar4Basis (maskE8 4 4 0) 4 5 = 0 ∧
          polar4Basis (maskE8 4 4 0) 4 1 = 0 := by decide
      rw [hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, hvals.2.2.2.2.1, hvals.2.2.2.2.2] at h
      simpa using h
    · have h := hw2 (Pi.single 0 1) (Pi.single 5 1) (Pi.single k 1)
      unfold wedge12 at h
      simp only [C0, C0', polarForm_mulQuadMask4_single] at h
      have hvals : polar4Basis (maskE8 4 4 1) 5 k = 0 ∧ polar4Basis (maskE8 4 4 1) 0 k = 0 ∧
          polar4Basis (maskE8 4 4 1) 0 5 = 1 ∧
          polar4Basis (maskE8 4 4 0) 5 k = 0 ∧ polar4Basis (maskE8 4 4 0) 0 k = 0 ∧
          polar4Basis (maskE8 4 4 0) 0 5 = 0 := by
        have hdec : ∀ kv : Fin 8, kv ≠ 0 → kv ≠ 4 → kv ≠ 5 →
            polar4Basis (maskE8 4 4 1) 5 kv = 0 ∧ polar4Basis (maskE8 4 4 1) 0 kv = 0 ∧
            polar4Basis (maskE8 4 4 1) 0 5 = 1 ∧
            polar4Basis (maskE8 4 4 0) 5 kv = 0 ∧ polar4Basis (maskE8 4 4 0) 0 kv = 0 ∧
            polar4Basis (maskE8 4 4 0) 0 5 = 0 := by decide
        exact hdec k hk0 hk4 hk5
      rw [hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, hvals.2.2.2.2.1, hvals.2.2.2.2.2] at h
      simpa using h
  -- Step 3: Restrict `f + δ` to `LK0`: `C0 (LK0 y) = 0`, `C0' (LK0 y) = 0`, `aff_x (LK0 y) = const`!
  have hC0_LK : ∀ y, C0 (LK0 y) = 0 := fun y => by
    change mulQuadMask 4 4 (maskE8 4 4 0) (LK0 y) = 0
    rw [mulQuadMask_eq_bilinear, Fin.sum_univ_four]
    simp [hankelMat, maskE8, LK0, Fin.castAdd, Fin.natAdd]
  have hC0'_LK : ∀ y, C0' (LK0 y) = 0 := fun y => by
    change mulQuadMask 4 4 (maskE8 4 4 1) (LK0 y) = 0
    rw [mulQuadMask_eq_bilinear]
    simp_rw [Fin.sum_univ_four]
    simp [hankelMat, maskE8, LK0, Fin.castAdd, Fin.natAdd]
  have haffx_LK_const : ∀ y, aff_x (LK0 y) = aff_x 0 := by
    rcases (mem_affineSubspace_iff L').mp hL'_aff with ⟨cL, wL, hL'_def⟩
    have hwL_zero : ∀ k : Fin 8, k ≠ 0 → k ≠ 4 → wL k = 0 := fun k hk0 hk4 => by
      have h := hL'_kill k hk0 hk4
      rw [hL'_def] at h
      simpa [Pi.single_apply, add_comm cL, add_assoc, z2_add_self] using h
    intro y
    have hL'_y : L' (LK0 y) = L' 0 := by
      rw [hL'_def]
      have hsum : ∑ i : Fin 8, wL i * LK0 y i = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases h0 : i = 0; · subst h0; simp [LK0]
        by_cases h4 : i = 4; · subst h4; simp [LK0]
        rw [hwL_zero i h0 h4, zero_mul]
      simp [hsum]
    have ha0_y : a0f (LK0 y) = 0 := by simp [a0f, LK0]
    have hb0_y : b0f (LK0 y) = 0 := by simp [b0f, LK0]
    have ha0_0 : a0f 0 = 0 := rfl
    have hb0_0 : b0f 0 = 0 := rfl
    simp only [L', Pi.add_apply, ha0_y, hb0_y, ha0_0, hb0_0, add_zero] at hL'_y
    have hadd : aff_x (LK0 y) + aff_x 0 = 0 := by
      calc aff_x (LK0 y) + aff_x 0 = (aff_x (LK0 y) + 1) + (aff_x 0 + 1) := by
            calc aff_x (LK0 y) + aff_x 0 = aff_x (LK0 y) + aff_x 0 + (1 + 1) := by rw [z2_add_self, add_zero]
              _ = _ := by ring
        _ = (aff_x 0 + 1) + (aff_x 0 + 1) := by rw [hL'_y]
        _ = 0 := z2_add_self _
    exact z2_eq_of_add_eq_zero hadd
  have hδ_LK_aff : (fun y => δ (LK0 y)) ∈ affineSubspace 6 := by
    rcases hδ_mem with hδ | hδ | hδ
    · rw [hδ]; exact (affineSubspace 6).zero_mem
    · rw [hδ]
      have : (fun y => x₀ (LK0 y)) = fun _ => aff_x 0 := funext fun y => by
        simp only [x₀, Pi.add_apply, hC0_LK, add_zero, haffx_LK_const]
      rw [this]; exact const_mem_affineSubspace _
    · rw [hδ]
      have : (fun y => y₀ (LK0 y)) = fun y => aff_y (LK0 y) := funext fun y => by
        simp only [y₀, Pi.add_apply, hC0'_LK, add_zero]
      rw [this]; simpa using comp_affine_mem_polySubspace hay LK0 0
  have hfd_LK : (fun y => (f + δ) (LK0 y)) =
      (fun y => u₀ (LK0 y)) * (fun y => aff_v (LK0 y)) +
      (aff_x 0 • (fun y => aff_y (LK0 y)) + fun y => δ (LK0 y)) := by
    funext y
    have hf_y := congrFun hTypeL (LK0 y)
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hf_y ⊢
    rw [← hf_y]
    simp only [v₀, x₀, y₀, Pi.add_apply]
    rw [hC0_qv]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hC0_LK, hC0'_LK, haffx_LK_const]; ring
  have hrk_le2 : polarRank (fun y => (f + δ) (LK0 y)) ≤ 2 := by
    rw [hfd_LK, polarRank_add_affine _ ((affineSubspace 6).add_mem
      ((affineSubspace 6).smul_mem _ (by simpa using comp_affine_mem_polySubspace hay LK0 0)) hδ_LK_aff)]
    exact polarRank_mul_affine_le_two (by simpa using comp_affine_mem_polySubspace hu₀ LK0 0)
      (by simpa using comp_affine_mem_polySubspace hav LK0 0)
  omega

private def rk4Mask : Fin 3 → ℕ
  | ⟨0, _⟩ => 0x41 | ⟨1, _⟩ => 0x7e | _ => 0x3f

private def rk4Ker : Fin 3 → Fin 4 → ℕ
  | ⟨0, _⟩, ⟨0, _⟩ => 0x02 | ⟨0, _⟩, ⟨1, _⟩ => 0x04 | ⟨0, _⟩, ⟨2, _⟩ => 0x20 | ⟨0, _⟩, _ => 0x40
  | ⟨1, _⟩, ⟨0, _⟩ => 0x06 | ⟨1, _⟩, ⟨1, _⟩ => 0x0a | ⟨1, _⟩, ⟨2, _⟩ => 0x60 | ⟨1, _⟩, _ => 0xa0
  | _,      ⟨0, _⟩ => 0x03 | _,      ⟨1, _⟩ => 0x05 | _,      ⟨2, _⟩ => 0x30 | _,      _ => 0x50

private theorem rk4_ker_ok :
    ∀ q : Fin 3, ∀ j : Fin 4, ∀ u : Fin 8, polar4Nat (rk4Mask q) (rk4Ker q j) (2 ^ u.val) = 0 := by
  decide

private theorem rk4_W4_noninc :
    ∀ q : Fin 3, ∀ idx : Fin 15, ∃ j : Fin 4, dot8Nat (W4Vecs idx) (rk4Ker q j) = 1 := by
  decide

private theorem rk4_minor2_ok :
    ∀ q : Fin 3, ∃ ri ci : Fin 6, det2Mat4 (hankelMat 4 4 (natToMask4 (rk4Mask q))) (pairs4 ri) (pairs4 ci) = 1 := by
  decide

private theorem rk6_minor3_ok :
    det3Mat4 (hankelMat 4 4 (natToMask4 0x3e)) (0, 1, 3) (0, 1, 3) = 1 := by
  decide

private theorem polyMulZ2Asym_4_typeL_cubic_dep_rk4 (q : Fin 3)
    {u₀ v₀ x' y' f aff_v : Z2Fun 8} {qv : Fin 7 → ZMod 2}
    (hu₀ : u₀ ∈ affineSubspace 8) (hav : aff_v ∈ affineSubspace 8)
    (hv₀_eq : v₀ = aff_v + mulQuadMask 4 4 qv) (hqv_eq : qv = natToMask4 (rk4Mask q))
    (hx'_aff : x' ∈ affineSubspace 8) (hy'_V6 : y' ∈ V6Sub)
    (hfA : f ∈ ambientSubspace (polyMulZ2Asym 4 4)) (hfnotV6 : f ∉ V6Sub)
    (hg₀notA : u₀ * v₀ ∉ ambientSubspace (polyMulZ2Asym 4 4))
    (hTypeL' : u₀ * v₀ + x' * y' = f) : False := by
  set A := ambientSubspace (polyMulZ2Asym 4 4)
  have hQuad : A ≤ polySubspace 8 2 := ambientSubspace_polyMulZ2Asym_le_poly2 4 4
  have hv₀A : v₀ ∈ A := by
    rw [hv₀_eq, show A = ambientSubspace (polyMulZ2Asym 4 4) from rfl, ambientSubspace_polyMulZ2Asym_eq]
    exact Submodule.add_mem_sup hav ⟨qv, rfl⟩
  have hv₀V6 : v₀ ∈ V6Sub := by
    rw [hv₀_eq]; refine Submodule.add_mem_sup hav ⟨qv, ?_, rfl⟩
    rw [hqv_eq]; change natToMask4 (rk4Mask q) 2 + natToMask4 (rk4Mask q) 4 = 0
    fin_cases q <;> decide
  rcases (mem_affineSubspace_iff u₀).mp hu₀ with ⟨cu, wu, hu₀_def⟩
  rcases (mem_affineSubspace_iff x').mp hx'_aff with ⟨cx_c, wx, hx'_def⟩
  obtain ⟨_, ⟨idx, hidx⟩⟩ :=
    cubic_typeL_extract_cf4 hu₀_def hv₀A (Submodule.mem_sup_left hx'_aff) hy'_V6 hfA hfnotV6 hg₀notA hTypeL'
  have hwu_eq : wu = natToVec8 (W4Vecs idx) := by rw [hidx, (vec8ToNat_spec wu).2]
  have hwx_ne0 : wx ≠ 0 := by
    intro h0; subst h0; apply hg₀notA
    have hx_const : x' = fun _ => cx_c := by rw [hx'_def]; funext pt; simp
    have : u₀ * v₀ = f + cx_c • y' := by
      funext pt; have h := congrFun hTypeL' pt; rw [hx_const] at h
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
      calc u₀ pt * v₀ pt = (u₀ pt * v₀ pt + cx_c * y' pt) + cx_c * y' pt := by rw [add_assoc, z2_add_self, add_zero]
        _ = f pt + cx_c * y' pt := by rw [h]
    rw [this]; exact A.add_mem hfA (A.smul_mem cx_c (V6Sub_le_A4 hy'_V6))
  have hwx_newu : wx ≠ wu := by
    intro heq; subst heq; apply hfnotV6
    set cdiff := cx_c + cu
    have hx_eq : x' = u₀ + fun _ => cdiff := by
      funext pt; rw [hx'_def, hu₀_def]; simp only [cdiff, Pi.add_apply]
      calc cx_c + ∑ i, wx i * pt i = (cu + cu) + cx_c + ∑ i, wx i * pt i := by rw [z2_add_self, zero_add]
        _ = _ := by ring
    have hprod : u₀ * (v₀ + y') = f + cdiff • y' := by
      funext pt; have h := congrFun hTypeL' pt; rw [hx_eq] at h
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
      calc u₀ pt * (v₀ pt + y' pt) = (u₀ pt * v₀ pt + (u₀ pt + cdiff) * y' pt) + cdiff * y' pt := by
            rw [mul_add, add_mul, ← add_assoc, add_assoc (u₀ pt * v₀ pt + u₀ pt * y' pt), z2_add_self, add_zero]
        _ = f pt + cdiff * y' pt := by rw [h]
    have hvyV6 : v₀ + y' ∈ V6Sub := V6Sub.add_mem hv₀V6 hy'_V6
    have hA_fc : f + cdiff • y' ∈ A := A.add_mem hfA (A.smul_mem cdiff (V6Sub_le_A4 hy'_V6))
    obtain ⟨δ0, hδ0, hδ0rk⟩ := sharp_quad_prod_rigidity (polySubspace_mono (by omega) hu₀)
      (hQuad (V6Sub_le_A4 hvyV6)) (hprod ▸ hQuad hA_fc)
    have hδ0V6 : δ0 ∈ V6Sub := by rcases hδ0 with rfl | rfl | rfl; exact V6Sub.zero_mem; exact Submodule.mem_sup_left hu₀; exact hvyV6
    have hfcdV6 : (f + cdiff • y') + δ0 ∈ V6Sub :=
      Vstar_A4_le_V6Sub (Submodule.subset_span ⟨A.add_mem hA_fc (V6Sub_le_A4 hδ0V6), hprod ▸ hδ0rk⟩)
    have hfeq : f = ((f + cdiff • y') + δ0) + cdiff • y' + δ0 := by
      funext pt; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc f pt = f pt + (cdiff * y' pt + cdiff * y' pt) + (δ0 pt + δ0 pt) := by rw [z2_add_self, z2_add_self, add_zero, add_zero]
        _ = _ := by ring
    rw [hfeq]; exact V6Sub.add_mem (V6Sub.add_mem hfcdV6 (V6Sub.smul_mem cdiff hy'_V6)) hδ0V6
  have hsep : ∃ p, linForm8 wu p = 1 ∧ linForm8 wx p = 0 := by
    by_contra hall; push Not at hall
    have hle : ∀ x, linForm8 wu x = 0 → linForm8 wx x = 0 := fun x hx => by
      have hex : ∃ q0, linForm8 wu q0 = 1 := by
        rw [hwu_eq]; have hdec : ∀ i : Fin 15, ∃ k : Fin 8, natToVec8 (W4Vecs i) k = 1 := by decide
        rcases hdec idx with ⟨k, hk⟩; exact ⟨Pi.single k 1, by simp [linForm8, Pi.single_apply, hk]⟩
      rcases hex with ⟨q0, hq0⟩
      have hxq : linForm8 wu (x + q0) = 1 := by rw [map_add, hx, hq0, zero_add]
      have hwxq : linForm8 wx (x + q0) = 1 := by
        rcases z2_eq_zero_or_one (linForm8 wx (x + q0)) with h0 | h1; exact absurd h0 (hall (x + q0) hxq); exact h1
      have hwq : linForm8 wx q0 = 1 := by
        rcases z2_eq_zero_or_one (linForm8 wx q0) with h0 | h1; exact absurd h0 (hall q0 hq0); exact h1
      rw [map_add, hwq] at hwxq
      rcases z2_eq_zero_or_one (linForm8 wx x) with h0 | h1; exact h0
      rw [h1, z2_add_self] at hwxq; exact absurd hwxq (by decide)
    rcases linForm8_mem_span_of_ker_inter_le wu 0 wx (fun x h1 _ => hle x h1) with ⟨a, _, hab⟩
    rcases z2_eq_zero_or_one a with rfl | rfl
    · exact hwx_ne0 (by simpa using hab)
    · exact hwx_newu (by simpa using hab)
  rcases hsep with ⟨p, hpu, hpx⟩
  have hBq_zero : ∀ a b, linForm8 wu a = 0 → linForm8 wx a = 0 → linForm8 wu b = 0 → linForm8 wx b = 0 →
      polarForm (mulQuadMask 4 4 qv) a b = 0 := by
    intro a b hua hxa hub hxb
    have h0 := wedge12_eq_of_sum_mul_mem_poly2 hu₀ hx'_aff (hQuad hv₀A) (hQuad (V6Sub_le_A4 hy'_V6))
      (hTypeL' ▸ hQuad hfA) p a b
    have hlu : ∀ z, u₀ z + u₀ 0 = linForm8 wu z := fun z => by rw [hu₀_def]; simp [linForm8, add_comm cu, add_assoc, z2_add_self]
    have hlx : ∀ z, x' z + x' 0 = linForm8 wx z := fun z => by rw [hx'_def]; simp [linForm8, add_comm cx_c, add_assoc, z2_add_self]
    have hpfv : polarForm v₀ = polarForm (mulQuadMask 4 4 qv) := by
      rw [hv₀_eq, polarForm_add, (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) hav)).mpr hav, zero_add]
    unfold wedge12 at h0; simp only [hlu, hlx, hpfv, hpu, hpx, hua, hxa, hub, hxb, one_mul, zero_mul, add_zero] at h0
    exact h0
  have hwu_surj : LinearMap.range (linForm8 wu) = ⊤ := by
    rw [hwu_eq]; have hdec : ∀ i : Fin 15, ∃ k : Fin 8, natToVec8 (W4Vecs i) k = 1 := by decide
    rcases hdec idx with ⟨k, hk⟩
    rw [eq_top_iff]; intro c _; refine ⟨c • Pi.single k 1, ?_⟩; simp [linForm8, Pi.single_apply, hk]
  set H := LinearMap.ker (linForm8 wu)
  have hH_dim : Module.finrank (ZMod 2) H = 7 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (linForm8 wu)
    rw [hwu_surj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
    change 1 + Module.finrank (ZMod 2) H = 8 at hrn; omega
  let bH := Module.finBasisOfFinrankEq (ZMod 2) H hH_dim
  let LH : (Fin 7 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := H.subtype.comp bH.equivFun.symm.toLinearMap
  have hLH_rng : LinearMap.range LH = H := by
    ext z; constructor
    · rintro ⟨y, rfl⟩; exact (bH.equivFun.symm y).2
    · intro hz; refine ⟨bH.equivFun ⟨z, hz⟩, by simp [LH]⟩
  have hrk4_full : 4 ≤ polarRank (mulQuadMask 4 4 qv) := by
    rw [hqv_eq, polarRank_mulQuadMask]
    obtain ⟨ri, ci, hdet⟩ := rk4_minor2_ok q
    have := matrix_rank_ge_two_of_minor2 (pairs4 ri) (pairs4 ci) hdet; omega
  obtain ⟨jker, hjker⟩ := rk4_W4_noninc q idx
  have hv0_ker : natToVec8 (rk4Ker q jker) ∈ LinearMap.ker (polarForm (mulQuadMask 4 4 qv)) := by
    change polarForm (mulQuadMask 4 4 qv) (natToVec8 (rk4Ker q jker)) = 0
    refine LinearMap.ext fun z => ?_
    have hz : z = ∑ i : Fin 8, z i • Pi.single i 1 := by funext k; simp [Pi.single_apply]
    rw [hz, map_sum]; refine Finset.sum_eq_zero fun i _ => ?_; rw [map_smul, smul_eq_mul]
    have hsingle : Pi.single i (1 : ZMod 2) = natToVec8 (2 ^ i.val) := by funext k; fin_cases i <;> fin_cases k <;> decide
    change z i * polarForm (mulQuadMask 4 4 qv) (natToVec8 (rk4Ker q jker)) (Pi.single i 1) = 0
    rw [hqv_eq, hsingle, polarForm_mulQuadMask4_nat, rk4_ker_ok q jker i, mul_zero]
  have hv0_h : linForm8 wu (natToVec8 (rk4Ker q jker)) = 1 := by rw [hwu_eq]; exact hjker
  have hrk_H : 4 ≤ polarRank (fun y => mulQuadMask 4 4 qv (LH y + 0)) := by
    rw [polarRank_comp_eq_of_ker_not_le_range (mulQuadMask_mem_polySubspace 4 4 qv) LH 0 (linForm8 wu) hLH_rng hv0_ker hv0_h]
    exact hrk4_full
  set K2 := LinearMap.ker ((linForm8 wx).comp LH)
  set d2 := Module.finrank (ZMod 2) K2
  have hd2_ge : d2 + 1 ≥ 7 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ((linForm8 wx).comp LH)
    rw [Module.finrank_fin_fun] at hrn
    have hrg : Module.finrank (ZMod 2) (LinearMap.range ((linForm8 wx).comp LH)) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range ((linForm8 wx).comp LH)); rwa [Module.finrank_self] at this
    change Module.finrank (ZMod 2) _ + d2 = 7 at hrn; omega
  have hd2_le : d2 ≤ 7 := by have := Submodule.finrank_le K2; rwa [Module.finrank_fin_fun] at this
  let b2 := Module.finBasisOfFinrankEq (ZMod 2) K2 rfl
  let L2 : (Fin d2 → ZMod 2) →ₗ[ZMod 2] (Fin 7 → ZMod 2) := K2.subtype.comp b2.equivFun.symm.toLinearMap
  have hL2_inj : Function.Injective L2 := Subtype.val_injective.comp b2.equivFun.symm.injective
  have hrk_K2 : polarRank (fun z => mulQuadMask 4 4 qv (LH (L2 z + 0) + 0)) = 0 := by
    have hqH : (fun y => mulQuadMask 4 4 qv (LH y + 0)) ∈ polySubspace 7 2 :=
      comp_affine_mem_polySubspace (mulQuadMask_mem_polySubspace 4 4 qv) LH 0
    have hqK : (fun z => mulQuadMask 4 4 qv (LH (L2 z + 0) + 0)) ∈ polySubspace d2 2 :=
      comp_affine_mem_polySubspace hqH L2 0
    have hpf0 : polarForm (fun z => mulQuadMask 4 4 qv (LH (L2 z + 0) + 0)) = 0 := by
      refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
      rw [polarForm_eq_polarVal hqK]
      have h1 : polarVal (fun z => mulQuadMask 4 4 qv (LH (L2 z + 0) + 0)) a b =
          polarVal (mulQuadMask 4 4 qv) (LH (L2 a)) (LH (L2 b)) := by
        unfold polarVal; simp only [add_zero, map_add, map_zero]
      rw [h1, ← polarForm_eq_polarVal (mulQuadMask_mem_polySubspace 4 4 qv)]
      exact hBq_zero (LH (L2 a)) (LH (L2 b)) (bH.equivFun.symm (L2 a)).2 (b2.equivFun.symm a).2
        (bH.equivFun.symm (L2 b)).2 (b2.equivFun.symm b).2
    unfold polarRank; rw [hpf0]; simp
  have hint := polarRank_le_polarRank_comp_add_two_mul_codim (c := 7 - d2)
    (comp_affine_mem_polySubspace (mulQuadMask_mem_polySubspace 4 4 qv) LH 0) L2 0 hL2_inj (by omega)
  rw [hrk_K2, zero_add] at hint; omega

private theorem polyMulZ2Asym_4_typeL_cubic_dep_rk6
    {u₀ v₀ x' y' f aff_v : Z2Fun 8} {qv : Fin 7 → ZMod 2}
    (hu₀ : u₀ ∈ affineSubspace 8) (hav : aff_v ∈ affineSubspace 8)
    (hv₀_eq : v₀ = aff_v + mulQuadMask 4 4 qv) (hqv_eq : qv = natToMask4 0x3e)
    (hx'_aff : x' ∈ affineSubspace 8) (hy'_V6 : y' ∈ V6Sub)
    (hfA : f ∈ ambientSubspace (polyMulZ2Asym 4 4)) (hfnotV6 : f ∉ V6Sub)
    (hg₀notA : u₀ * v₀ ∉ ambientSubspace (polyMulZ2Asym 4 4))
    (hTypeL' : u₀ * v₀ + x' * y' = f) : False := by
  set A := ambientSubspace (polyMulZ2Asym 4 4)
  have hQuad : A ≤ polySubspace 8 2 := ambientSubspace_polyMulZ2Asym_le_poly2 4 4
  have hv₀A : v₀ ∈ A := by
    rw [hv₀_eq, show A = ambientSubspace (polyMulZ2Asym 4 4) from rfl, ambientSubspace_polyMulZ2Asym_eq]
    exact Submodule.add_mem_sup hav ⟨qv, rfl⟩
  have hv₀V6 : v₀ ∈ V6Sub := by
    rw [hv₀_eq]; refine Submodule.add_mem_sup hav ⟨qv, ?_, rfl⟩
    rw [hqv_eq]; change natToMask4 0x3e 2 + natToMask4 0x3e 4 = 0; decide
  rcases (mem_affineSubspace_iff u₀).mp hu₀ with ⟨cu, wu, hu₀_def⟩
  rcases (mem_affineSubspace_iff x').mp hx'_aff with ⟨cx_c, wx, hx'_def⟩
  obtain ⟨_, ⟨idx, hidx⟩⟩ :=
    cubic_typeL_extract_cf4 hu₀_def hv₀A (Submodule.mem_sup_left hx'_aff) hy'_V6 hfA hfnotV6 hg₀notA hTypeL'
  have hwu_eq : wu = natToVec8 (W4Vecs idx) := by rw [hidx, (vec8ToNat_spec wu).2]
  have hwx_ne0 : wx ≠ 0 := by
    intro h0; subst h0; apply hg₀notA
    have hx_const : x' = fun _ => cx_c := by rw [hx'_def]; funext pt; simp
    have : u₀ * v₀ = f + cx_c • y' := by
      funext pt; have h := congrFun hTypeL' pt; rw [hx_const] at h
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
      calc u₀ pt * v₀ pt = (u₀ pt * v₀ pt + cx_c * y' pt) + cx_c * y' pt := by rw [add_assoc, z2_add_self, add_zero]
        _ = f pt + cx_c * y' pt := by rw [h]
    rw [this]; exact A.add_mem hfA (A.smul_mem cx_c (V6Sub_le_A4 hy'_V6))
  have hwx_newu : wx ≠ wu := by
    intro heq; subst heq; apply hfnotV6
    set cdiff := cx_c + cu
    have hx_eq : x' = u₀ + fun _ => cdiff := by
      funext pt; rw [hx'_def, hu₀_def]; simp only [cdiff, Pi.add_apply]
      calc cx_c + ∑ i, wx i * pt i = (cu + cu) + cx_c + ∑ i, wx i * pt i := by rw [z2_add_self, zero_add]
        _ = _ := by ring
    have hprod : u₀ * (v₀ + y') = f + cdiff • y' := by
      funext pt; have h := congrFun hTypeL' pt; rw [hx_eq] at h
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
      calc u₀ pt * (v₀ pt + y' pt) = (u₀ pt * v₀ pt + (u₀ pt + cdiff) * y' pt) + cdiff * y' pt := by
            rw [mul_add, add_mul, ← add_assoc, add_assoc (u₀ pt * v₀ pt + u₀ pt * y' pt), z2_add_self, add_zero]
        _ = f pt + cdiff * y' pt := by rw [h]
    have hvyV6 : v₀ + y' ∈ V6Sub := V6Sub.add_mem hv₀V6 hy'_V6
    have hA_fc : f + cdiff • y' ∈ A := A.add_mem hfA (A.smul_mem cdiff (V6Sub_le_A4 hy'_V6))
    obtain ⟨δ0, hδ0, hδ0rk⟩ := sharp_quad_prod_rigidity (polySubspace_mono (by omega) hu₀)
      (hQuad (V6Sub_le_A4 hvyV6)) (hprod ▸ hQuad hA_fc)
    have hδ0V6 : δ0 ∈ V6Sub := by rcases hδ0 with rfl | rfl | rfl; exact V6Sub.zero_mem; exact Submodule.mem_sup_left hu₀; exact hvyV6
    have hfcdV6 : (f + cdiff • y') + δ0 ∈ V6Sub :=
      Vstar_A4_le_V6Sub (Submodule.subset_span ⟨A.add_mem hA_fc (V6Sub_le_A4 hδ0V6), hprod ▸ hδ0rk⟩)
    have hfeq : f = ((f + cdiff • y') + δ0) + cdiff • y' + δ0 := by
      funext pt; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc f pt = f pt + (cdiff * y' pt + cdiff * y' pt) + (δ0 pt + δ0 pt) := by rw [z2_add_self, z2_add_self, add_zero, add_zero]
        _ = _ := by ring
    rw [hfeq]; exact V6Sub.add_mem (V6Sub.add_mem hfcdV6 (V6Sub.smul_mem cdiff hy'_V6)) hδ0V6
  have hsep : ∃ p, linForm8 wu p = 1 ∧ linForm8 wx p = 0 := by
    by_contra hall; push Not at hall
    have hle : ∀ x, linForm8 wu x = 0 → linForm8 wx x = 0 := fun x hx => by
      have hex : ∃ q0, linForm8 wu q0 = 1 := by
        rw [hwu_eq]; have hdec : ∀ i : Fin 15, ∃ k : Fin 8, natToVec8 (W4Vecs i) k = 1 := by decide
        rcases hdec idx with ⟨k, hk⟩; exact ⟨Pi.single k 1, by simp [linForm8, Pi.single_apply, hk]⟩
      rcases hex with ⟨q0, hq0⟩
      have hxq : linForm8 wu (x + q0) = 1 := by rw [map_add, hx, hq0, zero_add]
      have hwxq : linForm8 wx (x + q0) = 1 := by
        rcases z2_eq_zero_or_one (linForm8 wx (x + q0)) with h0 | h1; exact absurd h0 (hall (x + q0) hxq); exact h1
      have hwq : linForm8 wx q0 = 1 := by
        rcases z2_eq_zero_or_one (linForm8 wx q0) with h0 | h1; exact absurd h0 (hall q0 hq0); exact h1
      rw [map_add, hwq] at hwxq
      rcases z2_eq_zero_or_one (linForm8 wx x) with h0 | h1; exact h0
      rw [h1, z2_add_self] at hwxq; exact absurd hwxq (by decide)
    rcases linForm8_mem_span_of_ker_inter_le wu 0 wx (fun x h1 _ => hle x h1) with ⟨a, _, hab⟩
    rcases z2_eq_zero_or_one a with rfl | rfl
    · exact hwx_ne0 (by simpa using hab)
    · exact hwx_newu (by simpa using hab)
  rcases hsep with ⟨p, hpu, hpx⟩
  have hBq_zero : ∀ a b, linForm8 wu a = 0 → linForm8 wx a = 0 → linForm8 wu b = 0 → linForm8 wx b = 0 →
      polarForm (mulQuadMask 4 4 qv) a b = 0 := by
    intro a b hua hxa hub hxb
    have h0 := wedge12_eq_of_sum_mul_mem_poly2 hu₀ hx'_aff (hQuad hv₀A) (hQuad (V6Sub_le_A4 hy'_V6))
      (hTypeL' ▸ hQuad hfA) p a b
    have hlu : ∀ z, u₀ z + u₀ 0 = linForm8 wu z := fun z => by rw [hu₀_def]; simp [linForm8, add_comm cu, add_assoc, z2_add_self]
    have hlx : ∀ z, x' z + x' 0 = linForm8 wx z := fun z => by rw [hx'_def]; simp [linForm8, add_comm cx_c, add_assoc, z2_add_self]
    have hpfv : polarForm v₀ = polarForm (mulQuadMask 4 4 qv) := by
      rw [hv₀_eq, polarForm_add, (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) hav)).mpr hav, zero_add]
    unfold wedge12 at h0; simp only [hlu, hlx, hpfv, hpu, hpx, hua, hxa, hub, hxb, one_mul, zero_mul, add_zero] at h0
    exact h0
  have hrk6 : 6 ≤ polarRank (mulQuadMask 4 4 qv) := by
    rw [hqv_eq, polarRank_mulQuadMask]
    have := matrix_rank_ge_three_of_minor3 (0, 1, 3) (0, 1, 3) rk6_minor3_ok; omega
  let φ : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    { toFun := fun x i => if i = 0 then linForm8 wu x else linForm8 wx x
      map_add' := fun a b => by funext i; fin_cases i <;> simp
      map_smul' := fun r a => by funext i; fin_cases i <;> simp }
  set K2 := LinearMap.ker φ
  set d2 := Module.finrank (ZMod 2) K2
  have hd2_ge : d2 + 2 ≥ 8 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [Module.finrank_fin_fun] at hrn
    have hrg : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 2 := by
      have := Submodule.finrank_le (LinearMap.range φ); rwa [Module.finrank_fin_fun] at this
    change Module.finrank (ZMod 2) _ + d2 = 8 at hrn; omega
  have hd2_le : d2 ≤ 8 := by have := Submodule.finrank_le K2; rwa [Module.finrank_fin_fun] at this
  let b2 := Module.finBasisOfFinrankEq (ZMod 2) K2 rfl
  let L2 : (Fin d2 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := K2.subtype.comp b2.equivFun.symm.toLinearMap
  have hL2_inj : Function.Injective L2 := Subtype.val_injective.comp b2.equivFun.symm.injective
  have hrk_K2 : polarRank (fun z => mulQuadMask 4 4 qv (L2 z + 0)) = 0 := by
    have hqK := comp_affine_mem_polySubspace (mulQuadMask_mem_polySubspace 4 4 qv) L2 0
    have hpf0 : polarForm (fun z => mulQuadMask 4 4 qv (L2 z + 0)) = 0 := by
      refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
      rw [polarForm_eq_polarVal hqK]
      have h1 : polarVal (fun z => mulQuadMask 4 4 qv (L2 z + 0)) a b =
          polarVal (mulQuadMask 4 4 qv) (L2 a) (L2 b) := by
        unfold polarVal; simp only [add_zero, map_add, map_zero]
      rw [h1, ← polarForm_eq_polarVal (mulQuadMask_mem_polySubspace 4 4 qv)]
      have ha : φ (L2 a) = 0 := (b2.equivFun.symm a).2
      have hb : φ (L2 b) = 0 := (b2.equivFun.symm b).2
      exact hBq_zero (L2 a) (L2 b)
        (by simpa [φ] using congrFun ha 0) (by simpa [φ] using congrFun ha 1)
        (by simpa [φ] using congrFun hb 0) (by simpa [φ] using congrFun hb 1)
    unfold polarRank; rw [hpf0]; simp
  have hint := polarRank_le_polarRank_comp_add_two_mul_codim (c := 8 - d2)
    (mulQuadMask_mem_polySubspace 4 4 qv) L2 0 hL2_inj (by omega)
  rw [hrk_K2, zero_add] at hint; omega

private theorem polyMulZ2Asym_4_typeL_cubic
    {u₀ v₀ x₀ y₀ f : Z2Fun 8}
    {aff_v : Z2Fun 8} {b0 b2 b4 : ZMod 2}
    (hu₀ : u₀ ∈ affineSubspace 8) (hav : aff_v ∈ affineSubspace 8)
    (hv₀_eq : v₀ = aff_v + mulQuadMask 4 4 (b0 • maskC0 4 4 + b2 • maskCInf 4 4 + b4 • maskC1 4 4))
    (hx₀ : x₀ ∈ V6Sub) (hy₀ : y₀ ∈ V6Sub)
    (hfA : f ∈ ambientSubspace (polyMulZ2Asym 4 4))
    (hg₀notA : u₀ * v₀ ∉ ambientSubspace (polyMulZ2Asym 4 4))
    (hg₀notPoly2 : u₀ * v₀ ∉ polySubspace 8 2)
    (hTypeL : u₀ * v₀ + x₀ * y₀ = f) :
    f ∈ V6Sub := by
  by_contra hfnotV6
  set A := ambientSubspace (polyMulZ2Asym 4 4)
  have hQuad : A ≤ polySubspace 8 2 := ambientSubspace_polyMulZ2Asym_le_poly2 4 4
  set qv := b0 • maskC0 4 4 + b2 • maskCInf 4 4 + b4 • maskC1 4 4
  have hv₀A : v₀ ∈ A := by
    rw [hv₀_eq, show A = ambientSubspace (polyMulZ2Asym 4 4) from rfl, ambientSubspace_polyMulZ2Asym_eq]
    exact Submodule.add_mem_sup hav ⟨qv, rfl⟩
  rcases V6Sub_char hx₀ with ⟨aff_x, cx, haff_x, hcx6, hcx7, hx₀_eq⟩
  rcases V6Sub_char hy₀ with ⟨aff_y, cy, haff_y, hcy6, hcy7, hy₀_eq⟩
  have hw22_0 : ∀ z₁ z₂ z₃ z₄ : Fin 8 → ZMod 2,
      wedge22 (polarForm (mulQuadMask 4 4 (∑ p : Fin 8, cx p • maskE8 4 4 p)))
        (polarForm (mulQuadMask 4 4 (∑ q : Fin 8, cy q • maskE8 4 4 q))) z₁ z₂ z₃ z₄ =
      wedge22 (polarForm (mulQuadMask 4 4 (∑ p : Fin 8, (0 : Fin 8 → ZMod 2) p • maskE8 4 4 p)))
        (polarForm (mulQuadMask 4 4 (∑ q : Fin 8, (0 : Fin 8 → ZMod 2) q • maskE8 4 4 q))) z₁ z₂ z₃ z₄ := by
    intro z₁ z₂ z₃ z₄
    have hxy3 : x₀ * y₀ ∈ polySubspace 8 3 := by
      have heq : x₀ * y₀ = f + u₀ * v₀ := by
        funext pt; have h := congrFun hTypeL pt; simp only [Pi.add_apply, Pi.mul_apply] at h ⊢
        calc x₀ pt * y₀ pt = (u₀ pt * v₀ pt + x₀ pt * y₀ pt) + u₀ pt * v₀ pt := by
              rw [add_comm (u₀ pt * v₀ pt), add_assoc, z2_add_self, add_zero]
          _ = f pt + u₀ pt * v₀ pt := by rw [h]
      rw [heq]
      exact (polySubspace 8 3).add_mem (polySubspace_mono (by omega) (hQuad hfA))
        (mul_mem_polySubspace hu₀ (hQuad hv₀A))
    have hpf_x : polarForm x₀ = polarForm (mulQuadMask 4 4 (∑ p : Fin 8, cx p • maskE8 4 4 p)) := by
      rw [hx₀_eq, polarForm_add, (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) haff_x)).mpr haff_x, zero_add]
    have hpf_y : polarForm y₀ = polarForm (mulQuadMask 4 4 (∑ q : Fin 8, cy q • maskE8 4 4 q)) := by
      rw [hy₀_eq, polarForm_add, (polarForm_eq_zero_iff_mem_affine (polySubspace_mono (by omega) haff_y)).mpr haff_y, zero_add]
    have h0 := wedge22_eq_zero_of_mul_mem_poly3 (hQuad (V6Sub_le_A4 hx₀)) (hQuad (V6Sub_le_A4 hy₀)) hxy3 z₁ z₂ z₃ z₄
    rw [hpf_x, hpf_y] at h0
    have hmq0 : (∑ p : Fin 8, (0 : Fin 8 → ZMod 2) p • maskE8 4 4 p) = 0 := by funext k; simp
    have hpf0 : polarForm (mulQuadMask 4 4 0) = 0 := by
      have : mulQuadMask 4 4 (0 : Fin 7 → ZMod 2) = 0 := funext fun _ => by simp [mulQuadMask]
      rw [this]; exact (polarForm_eq_zero_iff_mem_affine (polySubspace 8 2).zero_mem).mpr (affineSubspace 8).zero_mem
    rw [hmq0, hpf0, h0]; simp [wedge22]
  have hpl0 := plucker_Q6_coords_eq 0 0 cx cy ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨hcx6, hcx7⟩ ⟨hcy6, hcy7⟩ hw22_0
  have hpl0' : ∀ idx : Fin 25, cx (pairs25 idx).1 * cy (pairs25 idx).2 + cx (pairs25 idx).2 * cy (pairs25 idx).1 = 0 := by
    intro idx; simpa using hpl0 idx
  rcases plucker_Q6_zero_classify cx cy ⟨hcx6, hcx7⟩ ⟨hcy6, hcy7⟩ hpl0' with
    hdep | ⟨p, r₁, r₂, w₁, w₂, hdet, hrp, hrq⟩
  · -- **Case A (`cx = 0 ∨ cy = 0 ∨ cx = cy`):** normalize `(x₀, y₀)` so `x' ∈ affineSubspace 8`, `y' ∈ V6Sub`, `x' * y' = x₀ * y₀`!
    obtain ⟨x', y', hx'_aff, hy'_V6, hxy'_eq⟩ : ∃ x' y' : Z2Fun 8, x' ∈ affineSubspace 8 ∧ y' ∈ V6Sub ∧ x' * y' = x₀ * y₀ := by
      have hmq0 : mulQuadMask 4 4 (∑ p : Fin 8, (0 : Fin 8 → ZMod 2) p • maskE8 4 4 p) = 0 := by
        funext pt; simp [mulQuadMask]
      rcases hdep with rfl | rfl | heq
      · exact ⟨x₀, y₀, by rw [hx₀_eq, hmq0, add_zero]; exact haff_x, hy₀, rfl⟩
      · exact ⟨y₀, x₀, by rw [hy₀_eq, hmq0, add_zero]; exact haff_y, hx₀, mul_comm y₀ x₀⟩
      · refine ⟨x₀ + y₀ + fun _ => 1, y₀, ?_, hy₀, ?_⟩
        · have heq' : x₀ + y₀ + (fun _ => 1) = aff_x + aff_y + fun _ => 1 := by
            rw [hx₀_eq, hy₀_eq, heq]; funext pt; simp only [Pi.add_apply]
            calc aff_x pt + mulQuadMask 4 4 _ pt + (aff_y pt + mulQuadMask 4 4 _ pt) + 1
                = aff_x pt + aff_y pt + 1 + (mulQuadMask 4 4 _ pt + mulQuadMask 4 4 _ pt) := by ring
              _ = _ := by rw [z2_add_self, add_zero]
          rw [heq']; exact (affineSubspace 8).add_mem ((affineSubspace 8).add_mem haff_x haff_y) (const_mem_affineSubspace 1)
        · funext pt; simp only [Pi.mul_apply, Pi.add_apply]
          have h := z2_mul_self (y₀ pt)
          calc (x₀ pt + y₀ pt + 1) * y₀ pt = x₀ pt * y₀ pt + (y₀ pt * y₀ pt + y₀ pt) := by ring
            _ = x₀ pt * y₀ pt := by rw [h, z2_add_self, add_zero]
    have hTypeL' : u₀ * v₀ + x' * y' = f := by rw [hxy'_eq]; exact hTypeL
    rcases z2_eq_zero_or_one b0 with rfl | rfl <;>
    rcases z2_eq_zero_or_one b2 with rfl | rfl <;>
    rcases z2_eq_zero_or_one b4 with rfl | rfl
    · apply hg₀notPoly2
      have hqv0 : qv = 0 := by simp [qv]
      have hv_aff : v₀ = aff_v := by rw [hv₀_eq, hqv0]; funext pt; simp [mulQuadMask]
      rw [hv_aff]; exact mul_mem_polySubspace hu₀ hav
    · have hqv1 : qv = maskC1 4 4 := by simp [qv]
      have hv_sh : (fun x => v₀ (shiftEquiv 4 x)) = (fun x => aff_v (shiftEquiv 4 x)) + mulQuadMask 4 4 (maskE8 4 4 0) := by
        funext x; rw [hv₀_eq, hqv1]; simp only [Pi.add_apply]
        exact congrArg (aff_v (shiftEquiv 4 x) + ·) (mulQuadMask_shiftEquiv_C1 (by omega) x)
      have hTypeL_sh : (fun x => u₀ (shiftEquiv 4 x)) * ((fun x => aff_v (shiftEquiv 4 x)) + mulQuadMask 4 4 (maskE8 4 4 0)) +
          (fun x => x' (shiftEquiv 4 x)) * (fun x => y' (shiftEquiv 4 x)) = fun x => f (shiftEquiv 4 x) := by
        rw [← hv_sh]; funext x; exact congrFun hTypeL' (shiftEquiv 4 x)
      have hf_sh_notV6 : (fun x => f (shiftEquiv 4 x)) ∉ V6Sub := fun h => hfnotV6 (by
        have hb := V6Sub_shiftEquiv h
        have heq : (fun x => f (shiftEquiv 4 (shiftEquiv 4 x))) = f := funext fun x => congrArg f ((shiftEquiv 4).left_inv x)
        rwa [heq] at hb)
      have hg_sh_notA : (fun x => u₀ (shiftEquiv 4 x)) * ((fun x => aff_v (shiftEquiv 4 x)) + mulQuadMask 4 4 (maskE8 4 4 0)) ∉ A := fun h => hg₀notA (by
        have h' : (fun x => (u₀ * v₀) (shiftEquiv 4 x)) ∈ A := by
          have : (fun x => (u₀ * v₀) (shiftEquiv 4 x)) =
              (fun x => u₀ (shiftEquiv 4 x)) * ((fun x => aff_v (shiftEquiv 4 x)) + mulQuadMask 4 4 (maskE8 4 4 0)) := by
            rw [← hv_sh]; rfl
          rwa [this]
        have hb := A4_shiftEquiv h'
        have heq : (fun x => (u₀ * v₀) (shiftEquiv 4 (shiftEquiv 4 x))) = u₀ * v₀ :=
          funext fun x => congrArg (u₀ * v₀) ((shiftEquiv 4).left_inv x)
        rwa [heq] at hb)
      exact polyMulZ2Asym_4_typeL_cubic_dep_C0
        (by simpa using comp_affine_mem_polySubspace hu₀ (shiftEquiv 4).toLinearMap 0)
        (by simpa using comp_affine_mem_polySubspace hav (shiftEquiv 4).toLinearMap 0)
        (by simpa using comp_affine_mem_polySubspace hx'_aff (shiftEquiv 4).toLinearMap 0)
        (V6Sub_shiftEquiv hy'_V6) (A4_shiftEquiv hfA) hf_sh_notV6 hg_sh_notA hTypeL_sh
    · have hqvInf : qv = maskCInf 4 4 := by simp [qv]
      have hv_rev : (fun x => v₀ (revEquiv 4 x)) = (fun x => aff_v (revEquiv 4 x)) + mulQuadMask 4 4 (maskE8 4 4 0) := by
        funext x; rw [hv₀_eq, hqvInf]; simp only [Pi.add_apply]
        exact congrArg (aff_v (revEquiv 4 x) + ·) (mulQuadMask_revEquiv_CInf (by omega) x)
      have hTypeL_rev : (fun x => u₀ (revEquiv 4 x)) * ((fun x => aff_v (revEquiv 4 x)) + mulQuadMask 4 4 (maskE8 4 4 0)) +
          (fun x => x' (revEquiv 4 x)) * (fun x => y' (revEquiv 4 x)) = fun x => f (revEquiv 4 x) := by
        rw [← hv_rev]; funext x; exact congrFun hTypeL' (revEquiv 4 x)
      have hf_rev_notV6 : (fun x => f (revEquiv 4 x)) ∉ V6Sub := fun h => hfnotV6 (by
        have hb := V6Sub_revEquiv h
        have heq : (fun x => f (revEquiv 4 (revEquiv 4 x))) = f := funext fun x => congrArg f ((revEquiv 4).left_inv x)
        rwa [heq] at hb)
      have hg_rev_notA : (fun x => u₀ (revEquiv 4 x)) * ((fun x => aff_v (revEquiv 4 x)) + mulQuadMask 4 4 (maskE8 4 4 0)) ∉ A := fun h => hg₀notA (by
        have h' : (fun x => (u₀ * v₀) (revEquiv 4 x)) ∈ A := by
          have : (fun x => (u₀ * v₀) (revEquiv 4 x)) =
              (fun x => u₀ (revEquiv 4 x)) * ((fun x => aff_v (revEquiv 4 x)) + mulQuadMask 4 4 (maskE8 4 4 0)) := by
            rw [← hv_rev]; rfl
          rwa [this]
        have hb := A4_revEquiv h'
        have heq : (fun x => (u₀ * v₀) (revEquiv 4 (revEquiv 4 x))) = u₀ * v₀ :=
          funext fun x => congrArg (u₀ * v₀) ((revEquiv 4).left_inv x)
        rwa [heq] at hb)
      exact polyMulZ2Asym_4_typeL_cubic_dep_C0
        (by simpa using comp_affine_mem_polySubspace hu₀ (revEquiv 4).toLinearMap 0)
        (by simpa using comp_affine_mem_polySubspace hav (revEquiv 4).toLinearMap 0)
        (by simpa using comp_affine_mem_polySubspace hx'_aff (revEquiv 4).toLinearMap 0)
        (V6Sub_revEquiv hy'_V6) (A4_revEquiv hfA) hf_rev_notV6 hg_rev_notA hTypeL_rev
    · exact polyMulZ2Asym_4_typeL_cubic_dep_rk4 2 hu₀ hav hv₀_eq (by funext k; fin_cases k <;> decide)
        hx'_aff hy'_V6 hfA hfnotV6 hg₀notA hTypeL'
    · have hqv0 : qv = maskE8 4 4 0 := by simp [qv]; rfl
      have hv_eq' : v₀ = aff_v + mulQuadMask 4 4 (maskE8 4 4 0) := by rw [hv₀_eq, hqv0]
      rw [hv_eq'] at hg₀notA hTypeL'
      exact polyMulZ2Asym_4_typeL_cubic_dep_C0 hu₀ hav hx'_aff hy'_V6 hfA hfnotV6 hg₀notA hTypeL'
    · exact polyMulZ2Asym_4_typeL_cubic_dep_rk4 1 hu₀ hav hv₀_eq (by funext k; fin_cases k <;> decide)
        hx'_aff hy'_V6 hfA hfnotV6 hg₀notA hTypeL'
    · exact polyMulZ2Asym_4_typeL_cubic_dep_rk4 0 hu₀ hav hv₀_eq (by funext k; fin_cases k <;> decide)
        hx'_aff hy'_V6 hfA hfnotV6 hg₀notA hTypeL'
    · exact polyMulZ2Asym_4_typeL_cubic_dep_rk6 hu₀ hav hv₀_eq (by funext k; fin_cases k <;> decide)
        hx'_aff hy'_V6 hfA hfnotV6 hg₀notA hTypeL'
  · -- **Case B (`p ∈ Fin 3`, `GL_2` sends `(cx, cy)` to `(e_{2p}, e_{2p+1})`):**
    let x' := r₁ • x₀ + r₂ • y₀
    let y' := w₁ • x₀ + w₂ • y₀
    have hgl := z2fun_gl2_mul x₀ y₀ r₁ r₂ w₁ w₂ hdet
    set f_gl := u₀ * v₀ + x' * y'
    have hf_gl_diff : f + f_gl ∈ V6Sub := by
      have heq : f + f_gl = (r₁ * w₁) • x₀ + (r₂ * w₂) • y₀ := by
        funext pt; have h1 := congrFun hTypeL pt; have h2 := congrFun hgl pt
        simp only [f_gl, x', y', Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
        rw [← h1, h2]
        calc u₀ pt * v₀ pt + x₀ pt * y₀ pt + (u₀ pt * v₀ pt + (x₀ pt * y₀ pt + r₁ * w₁ * x₀ pt + r₂ * w₂ * y₀ pt))
            = (u₀ pt * v₀ pt + u₀ pt * v₀ pt) + (x₀ pt * y₀ pt + x₀ pt * y₀ pt) + (r₁ * w₁ * x₀ pt + r₂ * w₂ * y₀ pt) := by ring
          _ = _ := by rw [z2_add_self, z2_add_self, zero_add, zero_add]
      rw [heq]; exact V6Sub.add_mem (V6Sub.smul_mem _ hx₀) (V6Sub.smul_mem _ hy₀)
    have hf_gl_A : f_gl ∈ A := by
      have : f_gl = f + (f + f_gl) := by funext pt; simp only [Pi.add_apply]; rw [← add_assoc, z2_add_self, zero_add]
      rw [this]; exact A.add_mem hfA (V6Sub_le_A4 hf_gl_diff)
    have hf_gl_notV6 : f_gl ∉ V6Sub := fun h => hfnotV6 (by
      have : f = f_gl + (f + f_gl) := by funext pt; simp only [Pi.add_apply]; rw [add_comm (f pt), ← add_assoc, z2_add_self, zero_add]
      rw [this]; exact V6Sub.add_mem h hf_gl_diff)
    let ax' := r₁ • aff_x + r₂ • aff_y
    let ay' := w₁ • aff_x + w₂ • aff_y
    have hax' : ax' ∈ affineSubspace 8 := (affineSubspace 8).add_mem ((affineSubspace 8).smul_mem r₁ haff_x) ((affineSubspace 8).smul_mem r₂ haff_y)
    have hay' : ay' ∈ affineSubspace 8 := (affineSubspace 8).add_mem ((affineSubspace 8).smul_mem w₁ haff_x) ((affineSubspace 8).smul_mem w₂ haff_y)
    have hcomb_mask : ∀ (k1 k2 : ZMod 2),
        k1 • mulQuadMask 4 4 (∑ i : Fin 8, cx i • maskE8 4 4 i) +
        k2 • mulQuadMask 4 4 (∑ i : Fin 8, cy i • maskE8 4 4 i) =
        mulQuadMask 4 4 (∑ i : Fin 8, (k1 • cx + k2 • cy) i • maskE8 4 4 i) := fun k1 k2 => by
      change k1 • mulQuadMaskLM 4 4 _ + k2 • mulQuadMaskLM 4 4 _ = mulQuadMaskLM 4 4 _
      rw [← map_smul, ← map_smul, ← map_add]
      exact congrArg (mulQuadMaskLM 4 4) (by funext j; simp [Finset.sum_add_distrib, Finset.smul_sum, add_smul, mul_smul])
    have hsum_single : ∀ (idx : Fin 8),
        (∑ i : Fin 8, (Pi.single idx (1 : ZMod 2) : Fin 8 → ZMod 2) i • maskE8 4 4 i) = maskE8 4 4 idx := fun idx => by
      funext k; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hx'_eq : x' = ax' + mulQuadMask 4 4 (maskE8 4 4 ⟨2 * p.val, by omega⟩) := by
      simp only [x', hx₀_eq, hy₀_eq, smul_add, ax']
      rw [show r₁ • aff_x + r₁ • mulQuadMask 4 4 _ + (r₂ • aff_y + r₂ • mulQuadMask 4 4 _) =
          (r₁ • aff_x + r₂ • aff_y) + (r₁ • mulQuadMask 4 4 _ + r₂ • mulQuadMask 4 4 _) by abel]
      rw [hcomb_mask, hrp, hsum_single]
    have hy'_eq : y' = ay' + mulQuadMask 4 4 (maskE8 4 4 ⟨2 * p.val + 1, by omega⟩) := by
      simp only [y', hx₀_eq, hy₀_eq, smul_add, ay']
      rw [show w₁ • aff_x + w₁ • mulQuadMask 4 4 _ + (w₂ • aff_y + w₂ • mulQuadMask 4 4 _) =
          (w₁ • aff_x + w₂ • aff_y) + (w₁ • mulQuadMask 4 4 _ + w₂ • mulQuadMask 4 4 _) by abel]
      rw [hcomb_mask, hrq, hsum_single]
    rcases p with ⟨pv, hpv⟩
    interval_cases pv
    · -- `p = 0`: direct `polyMulZ2Asym_4_typeL_cubic_coll_p0`!
      have hT : u₀ * (aff_v + mulQuadMask 4 4 qv) + (ax' + mulQuadMask 4 4 (maskE8 4 4 0)) * (ay' + mulQuadMask 4 4 (maskE8 4 4 1)) = f_gl := by
        simp only [f_gl, hv₀_eq, hx'_eq, hy'_eq]; rfl
      exact polyMulZ2Asym_4_typeL_cubic_coll_p0 hu₀ hav hax' hay' hf_gl_A hf_gl_notV6 (hv₀_eq ▸ hg₀notA) hT
    · -- `p = 1`: pull back by `revEquiv 4` → `p = 0`!
      have hv_rev : (fun x => v₀ (revEquiv 4 x)) =
          (fun x => aff_v (revEquiv 4 x)) + mulQuadMask 4 4 (b2 • maskC0 4 4 + b0 • maskCInf 4 4 + b4 • maskC1 4 4) := by
        funext x; rw [hv₀_eq]; simp only [Pi.add_apply]
        refine congrArg (aff_v (revEquiv 4 x) + ·) ?_
        change (mulQuadMaskLM 4 4 (b0 • maskC0 4 4 + b2 • maskCInf 4 4 + b4 • maskC1 4 4)) (revEquiv 4 x) =
          (mulQuadMaskLM 4 4 (b2 • maskC0 4 4 + b0 • maskCInf 4 4 + b4 • maskC1 4 4)) x
        rw [map_add, map_add, map_smul, map_smul, map_smul, map_add, map_add, map_smul, map_smul, map_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        change b0 * mulQuadMask 4 4 (maskC0 4 4) (revEquiv 4 x) + b2 * mulQuadMask 4 4 (maskCInf 4 4) (revEquiv 4 x) +
          b4 * mulQuadMask 4 4 (maskC1 4 4) (revEquiv 4 x) =
          b2 * mulQuadMask 4 4 (maskC0 4 4) x + b0 * mulQuadMask 4 4 (maskCInf 4 4) x + b4 * mulQuadMask 4 4 (maskC1 4 4) x
        rw [mulQuadMask_revEquiv_C0 (by omega), mulQuadMask_revEquiv_CInf (by omega), mulQuadMask_revEquiv_C1]; ring
      have hT_rev : (fun x => u₀ (revEquiv 4 x)) *
            ((fun x => aff_v (revEquiv 4 x)) + mulQuadMask 4 4 (b2 • maskC0 4 4 + b0 • maskCInf 4 4 + b4 • maskC1 4 4)) +
          ((fun x => ax' (revEquiv 4 x)) + mulQuadMask 4 4 (maskE8 4 4 0)) *
            ((fun x => ay' (revEquiv 4 x)) + mulQuadMask 4 4 (maskE8 4 4 1)) = fun x => f_gl (revEquiv 4 x) := by
        rw [← hv_rev]; funext x
        have h2 : mulQuadMask 4 4 (maskE8 4 4 2) (revEquiv 4 x) = mulQuadMask 4 4 (maskE8 4 4 0) x :=
          mulQuadMask_revEquiv_CInf (n := 4) (by omega) x
        have h3 : mulQuadMask 4 4 (maskE8 4 4 3) (revEquiv 4 x) = mulQuadMask 4 4 (maskE8 4 4 1) x :=
          mulQuadMask_revEquiv_CInf' (n := 4) (by omega) x
        change u₀ (revEquiv 4 x) * v₀ (revEquiv 4 x) +
          (ax' (revEquiv 4 x) + mulQuadMask 4 4 (maskE8 4 4 0) x) * (ay' (revEquiv 4 x) + mulQuadMask 4 4 (maskE8 4 4 1) x) = _
        rw [← h2, ← h3]
        have hx'p : x' (revEquiv 4 x) = ax' (revEquiv 4 x) + mulQuadMask 4 4 (maskE8 4 4 2) (revEquiv 4 x) :=
          congrFun hx'_eq (revEquiv 4 x)
        have hy'p : y' (revEquiv 4 x) = ay' (revEquiv 4 x) + mulQuadMask 4 4 (maskE8 4 4 3) (revEquiv 4 x) :=
          congrFun hy'_eq (revEquiv 4 x)
        rw [← hx'p, ← hy'p]; rfl
      have hf_rev_notV6 : (fun x => f_gl (revEquiv 4 x)) ∉ V6Sub := fun h => hf_gl_notV6 (by
        have hb := V6Sub_revEquiv h
        have heq : (fun x => f_gl (revEquiv 4 (revEquiv 4 x))) = f_gl := funext fun x => congrArg f_gl ((revEquiv 4).left_inv x)
        rwa [heq] at hb)
      have hg_rev_notA : (fun x => u₀ (revEquiv 4 x)) *
          ((fun x => aff_v (revEquiv 4 x)) + mulQuadMask 4 4 (b2 • maskC0 4 4 + b0 • maskCInf 4 4 + b4 • maskC1 4 4)) ∉ A := fun h => hg₀notA (by
        have h' : (fun x => (u₀ * v₀) (revEquiv 4 x)) ∈ A := by
          have heq_uv : (fun x => (u₀ * v₀) (revEquiv 4 x)) =
              (fun x => u₀ (revEquiv 4 x)) *
              ((fun x => aff_v (revEquiv 4 x)) + mulQuadMask 4 4 (b2 • maskC0 4 4 + b0 • maskCInf 4 4 + b4 • maskC1 4 4)) := by
            rw [← hv_rev]; rfl
          rwa [heq_uv]
        have hb := A4_revEquiv h'
        have heq : (fun x => (u₀ * v₀) (revEquiv 4 (revEquiv 4 x))) = u₀ * v₀ :=
          funext fun x => congrArg (u₀ * v₀) ((revEquiv 4).left_inv x)
        rwa [heq] at hb)
      exact polyMulZ2Asym_4_typeL_cubic_coll_p0
        (by simpa using comp_affine_mem_polySubspace hu₀ (revEquiv 4).toLinearMap 0)
        (by simpa using comp_affine_mem_polySubspace hav (revEquiv 4).toLinearMap 0)
        (by simpa using comp_affine_mem_polySubspace hax' (revEquiv 4).toLinearMap 0)
        (by simpa using comp_affine_mem_polySubspace hay' (revEquiv 4).toLinearMap 0)
        (A4_revEquiv hf_gl_A) hf_rev_notV6 hg_rev_notA hT_rev
    · -- `p = 2`: pull back by `shiftEquiv 4` → `p = 0`!
      have hv_sh : (fun x => v₀ (shiftEquiv 4 x)) =
          (fun x => aff_v (shiftEquiv 4 x)) + mulQuadMask 4 4 (b4 • maskC0 4 4 + b2 • maskCInf 4 4 + b0 • maskC1 4 4) := by
        funext x; rw [hv₀_eq]; simp only [Pi.add_apply]
        refine congrArg (aff_v (shiftEquiv 4 x) + ·) ?_
        change (mulQuadMaskLM 4 4 (b0 • maskC0 4 4 + b2 • maskCInf 4 4 + b4 • maskC1 4 4)) (shiftEquiv 4 x) =
          (mulQuadMaskLM 4 4 (b4 • maskC0 4 4 + b2 • maskCInf 4 4 + b0 • maskC1 4 4)) x
        rw [map_add, map_add, map_smul, map_smul, map_smul, map_add, map_add, map_smul, map_smul, map_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        change b0 * mulQuadMask 4 4 (maskC0 4 4) (shiftEquiv 4 x) + b2 * mulQuadMask 4 4 (maskCInf 4 4) (shiftEquiv 4 x) +
          b4 * mulQuadMask 4 4 (maskC1 4 4) (shiftEquiv 4 x) =
          b4 * mulQuadMask 4 4 (maskC0 4 4) x + b2 * mulQuadMask 4 4 (maskCInf 4 4) x + b0 * mulQuadMask 4 4 (maskC1 4 4) x
        rw [mulQuadMask_shiftEquiv_C0 (by omega), mulQuadMask_shiftEquiv_CInf (by omega), mulQuadMask_shiftEquiv_C1 (by omega)]; ring
      have hT_sh : (fun x => u₀ (shiftEquiv 4 x)) *
            ((fun x => aff_v (shiftEquiv 4 x)) + mulQuadMask 4 4 (b4 • maskC0 4 4 + b2 • maskCInf 4 4 + b0 • maskC1 4 4)) +
          ((fun x => ax' (shiftEquiv 4 x)) + mulQuadMask 4 4 (maskE8 4 4 0)) *
            ((fun x => ay' (shiftEquiv 4 x)) + mulQuadMask 4 4 (maskE8 4 4 1)) = fun x => f_gl (shiftEquiv 4 x) := by
        rw [← hv_sh]; funext x
        have h4 : mulQuadMask 4 4 (maskE8 4 4 4) (shiftEquiv 4 x) = mulQuadMask 4 4 (maskE8 4 4 0) x :=
          mulQuadMask_shiftEquiv_C1 (n := 4) (by omega) x
        have h5 : mulQuadMask 4 4 (maskE8 4 4 5) (shiftEquiv 4 x) = mulQuadMask 4 4 (maskE8 4 4 1) x :=
          mulQuadMask_shiftEquiv_C1' (n := 4) (by omega) x
        change u₀ (shiftEquiv 4 x) * v₀ (shiftEquiv 4 x) +
          (ax' (shiftEquiv 4 x) + mulQuadMask 4 4 (maskE8 4 4 0) x) * (ay' (shiftEquiv 4 x) + mulQuadMask 4 4 (maskE8 4 4 1) x) = _
        rw [← h4, ← h5]
        have hx'p : x' (shiftEquiv 4 x) = ax' (shiftEquiv 4 x) + mulQuadMask 4 4 (maskE8 4 4 4) (shiftEquiv 4 x) :=
          congrFun hx'_eq (shiftEquiv 4 x)
        have hy'p : y' (shiftEquiv 4 x) = ay' (shiftEquiv 4 x) + mulQuadMask 4 4 (maskE8 4 4 5) (shiftEquiv 4 x) :=
          congrFun hy'_eq (shiftEquiv 4 x)
        rw [← hx'p, ← hy'p]; rfl
      have hf_sh_notV6 : (fun x => f_gl (shiftEquiv 4 x)) ∉ V6Sub := fun h => hf_gl_notV6 (by
        have hb := V6Sub_shiftEquiv h
        have heq : (fun x => f_gl (shiftEquiv 4 (shiftEquiv 4 x))) = f_gl := funext fun x => congrArg f_gl ((shiftEquiv 4).left_inv x)
        rwa [heq] at hb)
      have hg_sh_notA : (fun x => u₀ (shiftEquiv 4 x)) *
          ((fun x => aff_v (shiftEquiv 4 x)) + mulQuadMask 4 4 (b4 • maskC0 4 4 + b2 • maskCInf 4 4 + b0 • maskC1 4 4)) ∉ A := fun h => hg₀notA (by
        have h' : (fun x => (u₀ * v₀) (shiftEquiv 4 x)) ∈ A := by
          have heq_uv : (fun x => (u₀ * v₀) (shiftEquiv 4 x)) =
              (fun x => u₀ (shiftEquiv 4 x)) *
              ((fun x => aff_v (shiftEquiv 4 x)) + mulQuadMask 4 4 (b4 • maskC0 4 4 + b2 • maskCInf 4 4 + b0 • maskC1 4 4)) := by
            rw [← hv_sh]; rfl
          rwa [heq_uv]
        have hb := A4_shiftEquiv h'
        have heq : (fun x => (u₀ * v₀) (shiftEquiv 4 (shiftEquiv 4 x))) = u₀ * v₀ :=
          funext fun x => congrArg (u₀ * v₀) ((shiftEquiv 4).left_inv x)
        rwa [heq] at hb)
      exact polyMulZ2Asym_4_typeL_cubic_coll_p0
        (by simpa using comp_affine_mem_polySubspace hu₀ (shiftEquiv 4).toLinearMap 0)
        (by simpa using comp_affine_mem_polySubspace hav (shiftEquiv 4).toLinearMap 0)
        (by simpa using comp_affine_mem_polySubspace hax' (shiftEquiv 4).toLinearMap 0)
        (by simpa using comp_affine_mem_polySubspace hay' (shiftEquiv 4).toLinearMap 0)
        (A4_shiftEquiv hf_gl_A) hf_sh_notV6 hg_sh_notA hT_sh

private theorem polyMulZ2Asym_4_typeL
    {u₀ v₀ x₀ y₀ f : Z2Fun 8}
    (hu₀ : u₀ ∈ Vstar (ambientSubspace (polyMulZ2Asym 4 4)))
    (hv₀ : v₀ ∈ Vstar (ambientSubspace (polyMulZ2Asym 4 4)))
    (hx₀ : x₀ ∈ V6Sub) (hy₀ : y₀ ∈ V6Sub)
    (hfA : f ∈ ambientSubspace (polyMulZ2Asym 4 4))
    (hg₀notA : u₀ * v₀ ∉ ambientSubspace (polyMulZ2Asym 4 4))
    (hg₀notPoly2 : u₀ * v₀ ∉ polySubspace 8 2)
    (hTypeL_eq : u₀ * v₀ + x₀ * y₀ = f) :
    f ∈ V6Sub := by
  rcases (mem_Vstar_polyMulZ2Asym_iff (na := 4) (nb := 4) (by omega) (by omega) u₀).mp hu₀ with ⟨aff_u, a0, a2, a4, haff_u, hu₀_eq⟩
  rcases (mem_Vstar_polyMulZ2Asym_iff (na := 4) (nb := 4) (by omega) (by omega) v₀).mp hv₀ with ⟨aff_v, b0, b2, b4, haff_v, hv₀_eq⟩
  by_cases hind : a0 * b2 + a2 * b0 = 1 ∨ a0 * b4 + a4 * b0 = 1 ∨ a2 * b4 + a4 * b2 = 1
  · exact polyMulZ2Asym_4_typeL_2plane haff_u haff_v hu₀_eq hv₀_eq hind hx₀ hy₀ hfA hTypeL_eq
  · push Not at hind
    have hmq0 : mulQuadMask 4 4 (0 : Fin 7 → ZMod 2) = 0 := funext fun _ => by simp [mulQuadMask]
    rcases z2_vec3_dep_of_wedge_zero a0 a2 a4 b0 b2 b4 hind.1 hind.2.1 hind.2.2 with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hu_aff : u₀ ∈ affineSubspace 8 := by rw [hu₀_eq]; simpa [hmq0] using haff_u
      exact polyMulZ2Asym_4_typeL_cubic hu_aff haff_v hv₀_eq hx₀ hy₀ hfA hg₀notA hg₀notPoly2 hTypeL_eq
    · have hv_aff : v₀ ∈ affineSubspace 8 := by rw [hv₀_eq]; simpa [hmq0] using haff_v
      rw [mul_comm u₀ v₀] at hg₀notA hg₀notPoly2 hTypeL_eq
      exact polyMulZ2Asym_4_typeL_cubic hv_aff haff_u hu₀_eq hx₀ hy₀ hfA hg₀notA hg₀notPoly2 hTypeL_eq
    · let u' := u₀ + v₀ + fun _ => 1
      have hu'_aff : u' ∈ affineSubspace 8 := by
        have heq : u' = aff_u + aff_v + fun _ => 1 := by
          dsimp only [u']; rw [hu₀_eq, hv₀_eq]; funext pt; simp only [Pi.add_apply]
          calc aff_u pt + mulQuadMask 4 4 _ pt + (aff_v pt + mulQuadMask 4 4 _ pt) + 1
              = aff_u pt + aff_v pt + 1 + (mulQuadMask 4 4 _ pt + mulQuadMask 4 4 _ pt) := by ring
            _ = _ := by rw [z2_add_self, add_zero]
        rw [heq]; exact (affineSubspace 8).add_mem ((affineSubspace 8).add_mem haff_u haff_v) (const_mem_affineSubspace 1)
      have huv_eq : u' * v₀ = u₀ * v₀ := by
        funext pt; simp only [u', Pi.mul_apply, Pi.add_apply]
        have h := z2_mul_self (v₀ pt)
        calc (u₀ pt + v₀ pt + 1) * v₀ pt = u₀ pt * v₀ pt + (v₀ pt * v₀ pt + v₀ pt) := by ring
          _ = u₀ pt * v₀ pt := by rw [h, z2_add_self, add_zero]
      rw [← huv_eq] at hg₀notA hg₀notPoly2 hTypeL_eq
      exact polyMulZ2Asym_4_typeL_cubic hu'_aff haff_v hv₀_eq hx₀ hy₀ hfA hg₀notA hg₀notPoly2 hTypeL_eq

/-- **Exact `n = 4` 1-Slack (`polyMulZ2Asym_4_slackClosed1`):**
Closes the last small case `n = 4` (`MC(Mul_4) ≥ 9`) via the `S_3`-invariant 6-dim trap `V_6 < A_4`,
`H2(4)` dual-functional Case 1 exclusion, `63`-entry Type F `decide` witness, `12`-wedge Plücker
uniqueness, `p = 0` collision closure, and `W_{\mathbb{F}_4}` cubic Type L exclusion! -/
theorem polyMulZ2Asym_4_slackClosed1 : SlackClosed 1 (polyMulZ2Asym 4 4) := by
  set A := ambientSubspace (polyMulZ2Asym 4 4)
  have hQuad : A ≤ polySubspace 8 2 := ambientSubspace_polyMulZ2Asym_le_poly2 4 4
  have hAff : affineSubspace 8 ≤ A := le_sup_left
  have hVstar_proper : ¬ A ≤ Vstar A := fun hle => not_A4_le_V6Sub (hle.trans Vstar_A4_le_V6Sub)
  intro g z hz hA_le hW_dim
  change A ≤ gateSeqSpace z at hA_le
  change Module.finrank (ZMod 2) (gateSeqSpace z) ≤ Module.finrank (ZMod 2) A + 1 at hW_dim
  set W := gateSeqSpace z
  obtain ⟨u₀, v₀, hu₀, hv₀, hg₀W, hg₀notA⟩ := exists_first_escape_gate hAff hQuad hVstar_proper hz hA_le
  set g₀ := u₀ * v₀
  have hAg_le_W : A ⊔ Submodule.span (ZMod 2) {g₀} ≤ W :=
    sup_le hA_le (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hg₀W)
  have hAg_rk : Module.finrank (ZMod 2) ↥(A ⊔ Submodule.span (ZMod 2) {g₀}) =
      Module.finrank (ZMod 2) A + 1 :=
    finrank_sup_span_singleton A hg₀notA
  have hW_eq : W = A ⊔ Submodule.span (ZMod 2) {g₀} :=
    (Submodule.eq_of_le_of_finrank_le hAg_le_W (by omega)).symm
  by_cases hg₀_quad : g₀ ∈ polySubspace 8 2
  · exact polyMulZ2Asym_4_case1 hz hA_le hu₀ hv₀ hg₀notA hW_eq hg₀_quad
  · set W_trap := V6Sub ⊔ Submodule.span (ZMod 2) {g₀}
    have hWtrap_closed : IsMulClosedIn W W_trap := by
      intro X hX Y hY hXYW
      rcases Submodule.mem_sup.mp hX with ⟨x₀, hx₀, _, hαsp, rfl⟩
      rw [Submodule.mem_span_singleton] at hαsp; rcases hαsp with ⟨α, rfl⟩
      rcases Submodule.mem_sup.mp hY with ⟨y₀, hy₀, _, hβsp, rfl⟩
      rw [Submodule.mem_span_singleton] at hβsp; rcases hβsp with ⟨β, rfl⟩
      rw [hW_eq] at hXYW
      rcases Submodule.mem_sup.mp hXYW with ⟨f, hfA, _, hγsp, hXY_eq⟩
      rw [Submodule.mem_span_singleton] at hγsp; rcases hγsp with ⟨γ, rfl⟩
      suffices hfV6 : f ∈ V6Sub by
        rw [← hXY_eq]; exact Submodule.add_mem_sup hfV6 (Submodule.smul_mem _ γ (Submodule.subset_span rfl))
      rcases z2_eq_zero_or_one α with rfl | rfl <;> rcases z2_eq_zero_or_one β with rfl | rfl
      · simp only [zero_smul, add_zero] at hXY_eq
        rcases z2_eq_zero_or_one γ with rfl | rfl
        · simp only [zero_smul, add_zero] at hXY_eq
          obtain ⟨δ, hδ, hrk⟩ := sharp_quad_prod_rigidity (hQuad (V6Sub_le_A4 hx₀)) (hQuad (V6Sub_le_A4 hy₀)) (hXY_eq ▸ hQuad hfA)
          have hδV6 : δ ∈ V6Sub := by rcases hδ with rfl | rfl | rfl; exact V6Sub.zero_mem; exact hx₀; exact hy₀
          have hfd : f + δ ∈ V6Sub := Vstar_A4_le_V6Sub (Submodule.subset_span ⟨A.add_mem hfA (V6Sub_le_A4 hδV6), hXY_eq ▸ hrk⟩)
          have hf_eq : f = (f + δ) + δ := by funext pt; simp only [Pi.add_apply]; rw [add_assoc, z2_add_self, add_zero]
          rw [hf_eq]; exact V6Sub.add_mem hfd hδV6
        · simp only [one_smul] at hXY_eq
          have hTypeL_eq : u₀ * v₀ + x₀ * y₀ = f := by
            funext pt; have h := congrFun hXY_eq pt; simp only [g₀, Pi.add_apply, Pi.mul_apply] at h ⊢
            calc u₀ pt * v₀ pt + x₀ pt * y₀ pt = u₀ pt * v₀ pt + (f pt + u₀ pt * v₀ pt) := by rw [h]
              _ = f pt + (u₀ pt * v₀ pt + u₀ pt * v₀ pt) := by ring
              _ = f pt := by rw [z2_add_self, add_zero]
          exact polyMulZ2Asym_4_typeL hu₀ hv₀ hx₀ hy₀ hfA hg₀notA hg₀_quad hTypeL_eq
      · simp only [zero_smul, one_smul, add_zero] at hXY_eq
        exact polyMulZ2Asym_4_typeF γ hy₀ hx₀ hfA hg₀notA (by rw [mul_comm]; exact hXY_eq.symm)
      · simp only [zero_smul, one_smul, add_zero] at hXY_eq
        exact polyMulZ2Asym_4_typeF γ hx₀ hy₀ hfA hg₀notA hXY_eq.symm
      · simp only [one_smul] at hXY_eq
        have hrew : (x₀ + g₀) * (x₀ + y₀ + fun _ => 1) = f + γ • g₀ := by
          funext pt; have h := congrFun hXY_eq pt
          simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
          have hz3 : ∀ a b c : ZMod 2, (a + c) * (a + b + 1) = (a + c) * (b + c) := by decide
          rw [hz3 (x₀ pt) (y₀ pt) (g₀ pt), ← h]
        exact polyMulZ2Asym_4_typeF γ hx₀
          (V6Sub.add_mem (V6Sub.add_mem hx₀ hy₀) (Submodule.mem_sup_left (const_mem_affineSubspace 1)))
          hfA hg₀notA hrew
    have hW_le_Wtrap : W ≤ W_trap :=
      all_gates_mem_of_isMulClosedIn hz ((le_sup_left : affineSubspace 8 ≤ V6Sub).trans le_sup_left) le_rfl hWtrap_closed
    exact not_le_sup_span_singleton V6Sub_le_A4 not_A4_le_V6Sub hg₀notA (hA_le.trans hW_le_Wtrap)

/-- **Zero-Gap Universal 1-Slack (`polyMulZ2Asym_slackClosed1`):**
For EVERY `n ≥ 4`, `SlackClosed 1 (polyMulZ2Asym n n)`. -/
theorem polyMulZ2Asym_slackClosed1 {n : ℕ} (hn : 4 ≤ n) :
    SlackClosed 1 (polyMulZ2Asym n n) := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact polyMulZ2Asym_4_slackClosed1
  · exact polyMulZ2Asym_slackClosed1_of_ge_5 (by omega)

/-- **Zero-Gap Universal `2n + 1` Multiplicative Complexity Floor (`polyMulF2_mc_ge_two_n_plus_one`):**
For every `n ≥ 4` (sharp threshold: `MC(Mul_3) ≤ 6 = 2·3` via Karatsuba, matching Morse's exact
`MC(Mul_3) = 6`) and every unrestricted Boolean `MCCircuit` computing `polyMulF2 n`,
`2 * n + 1 ≤ C.mcSize`. -/
theorem polyMulF2_mc_ge_two_n_plus_one {n : ℕ} (hn : 4 ≤ n)
    (C : MCCircuit (n + n) (2 * n - 1)) (hC : C.computes (polyMulF2 n)) :
    2 * n + 1 ≤ C.mcSize := by
  have hslack_asym : SlackClosed 1 (polyMulZ2Asym n n) := polyMulZ2Asym_slackClosed1 hn
  have hslack : SlackClosed 1 (fun x j => boolToZ2 (polyMulF2 n (vecZ2ToBool x) j)) := by
    intro g z hz hA_le hW_rk
    have h1 : (fun x j => boolToZ2 (polyMulF2 n (vecZ2ToBool x) j)) = polyMulZ2 n := by
      funext x j; exact (polyMulZ2_eq_boolToZ2 n x j).symm
    rw [h1, ambientSubspace_polyMulZ2_eq] at hA_le hW_rk
    exact hslack_asym z hz hA_le hW_rk
  have hIndep : Module.finrank (ZMod 2)
      (ambientSubspace (fun x j => boolToZ2 (polyMulF2 n (vecZ2ToBool x) j))) =
      (n + n) + 1 + (2 * n - 1) := by
    have h1 : (fun x j => boolToZ2 (polyMulF2 n (vecZ2ToBool x) j)) = polyMulZ2 n := by
      funext x j; exact (polyMulZ2_eq_boolToZ2 n x j).symm
    rw [h1]; exact finrank_ambientSubspace_polyMulZ2 (by omega)
  have hmc := mc_ge_of_slackClosed (polyMulF2 n) hslack hIndep C hC
  omega

/-- Full-`B₂` transfer of the zero-gap `2n + 1` floor (`∀ n ≥ 4, MC_{B₂}(Mul_n) ≥ 2n + 1`). -/
theorem polyMulF2_b2Circuit_ge_two_n_plus_one {n : ℕ} (hn : 4 ≤ n)
    (C : B2Circuit (n + n) (2 * n - 1)) (hC : C.computes (polyMulF2 n)) :
    2 * n + 1 ≤ C.nonlinearGateCount := by
  let M := b2Circuit_to_mcCircuit C
  have hM : M.computes (polyMulF2 n) := fun x => (b2Circuit_to_mcCircuit_eval C x).trans (hC x)
  have h := polyMulF2_mc_ge_two_n_plus_one hn M hM
  rwa [b2Circuit_to_mcCircuit_mcSize] at h


/-! ## Section 7: Explicit `22`-AND CRT Bilinear Upper Bound for `Mul_7` (`polyMulF2_7_mc_le_22`) -/

/-- Exact 22-gate CRT bilinear decomposition `(U_t, V_t, W_t)` for `Mul_7 : 𝔽₂¹⁴ → 𝔽₂¹³`
(`M(x) = x(x+1)(x²+x+1)(x³+x+1)(x³+x²+1)` + top 3 terms = `1+1+3+6+6+5 = 22` AND gates). -/
def mul7CrtTriples : Fin 22 → ℕ × ℕ × ℕ
  | ⟨0, _⟩  => (0x01, 0x01, 0x0387)
  | ⟨1, _⟩  => (0x7f, 0x7f, 0x02fa)
  | ⟨2, _⟩  => (0x6d, 0x6d, 0x0306)
  | ⟨3, _⟩  => (0x36, 0x36, 0x0102)
  | ⟨4, _⟩  => (0x5b, 0x5b, 0x0204)
  | ⟨5, _⟩  => (0x69, 0x69, 0x03e2)
  | ⟨6, _⟩  => (0x3a, 0x3a, 0x00ca)
  | ⟨7, _⟩  => (0x74, 0x74, 0x0194)
  | ⟨8, _⟩  => (0x53, 0x53, 0x0328)
  | ⟨9, _⟩  => (0x1d, 0x1d, 0x015e)
  | ⟨10, _⟩ => (0x4e, 0x4e, 0x02bc)
  | ⟨11, _⟩ => (0x39, 0x39, 0x0298)
  | ⟨12, _⟩ => (0x72, 0x72, 0x023e)
  | ⟨13, _⟩ => (0x5c, 0x5c, 0x0372)
  | ⟨14, _⟩ => (0x4b, 0x4b, 0x03d4)
  | ⟨15, _⟩ => (0x65, 0x65, 0x00a6)
  | ⟨16, _⟩ => (0x2e, 0x2e, 0x014c)
  | ⟨17, _⟩ => (0x40, 0x40, 0x1b36)
  | ⟨18, _⟩ => (0x20, 0x20, 0x0e1c)
  | ⟨19, _⟩ => (0x60, 0x60, 0x0912)
  | ⟨20, _⟩ => (0x10, 0x40, 0x070e)
  | _       => (0x40, 0x10, 0x070e)

/-- Build a pure bilinear `MCProgram` from a table of `g` input-mask pairs `(u_t, v_t)`. -/
def bilinearMCProgram (n : ℕ) : ∀ (g : ℕ), (Fin g → ℕ × ℕ) → MCProgram (n + n) g
  | 0, _ => .empty
  | g + 1, spec =>
      let prev := bilinearMCProgram n g (fun t => spec t.castSucc)
      let uv := spec (Fin.last g)
      let lhs : MCAffine (n + n + g) :=
        ⟨false, fun idx => if idx.val < n then natMaskBit uv.1 idx.val else false⟩
      let rhs : MCAffine (n + n + g) :=
        ⟨false, fun idx => if n ≤ idx.val ∧ idx.val < n + n then natMaskBit uv.2 (idx.val - n) else false⟩
      prev.gate ⟨lhs, rhs⟩

private theorem bilinearMCProgram_gate_eval {n : ℕ} :
    ∀ {g : ℕ} (spec : Fin g → ℕ × ℕ) (x : Fin (n + n) → Bool) (t : Fin g),
      boolToZ2 ((bilinearMCProgram n g spec).allWires x ⟨n + n + t.val, by omega⟩) =
        (∑ i : Fin n, boolToZ2 (natMaskBit (spec t).1 i.val) * boolToZ2 (x (Fin.castAdd n i))) *
        (∑ j : Fin n, boolToZ2 (natMaskBit (spec t).2 j.val) * boolToZ2 (x (Fin.natAdd n j)))
  | 0, _, _, t => Fin.elim0 t
  | g + 1, spec, x, t => by
      cases t using Fin.lastCases with
      | last =>
          simp only [bilinearMCProgram, MCProgram.allWires]
          rw [show (⟨n + n + (Fin.last g).val, _⟩ : Fin (n + n + (g + 1))) = Fin.last (n + n + g) from
              Fin.ext (by simp [Fin.val_last])]
          have hsn := Fin.snoc_last (α := fun _ => Bool)
            ((⟨false, fun idx : Fin (n + n + g) => if idx.val < n then natMaskBit (spec (Fin.last g)).1 idx.val else false⟩ : MCAffine (n + n + g)).eval
              ((bilinearMCProgram n g fun t => spec t.castSucc).allWires x) &&
             (⟨false, fun idx : Fin (n + n + g) => if n ≤ idx.val ∧ idx.val < n + n then natMaskBit (spec (Fin.last g)).2 (idx.val - n) else false⟩ : MCAffine (n + n + g)).eval
              ((bilinearMCProgram n g fun t => spec t.castSucc).allWires x))
            ((bilinearMCProgram n g fun t => spec t.castSucc).allWires x)
          rw [hsn, boolToZ2_and]
          have hEvalL : boolToZ2 ((⟨false, fun idx : Fin (n + n + g) =>
              if idx.val < n then natMaskBit (spec (Fin.last g)).1 idx.val else false⟩ : MCAffine (n + n + g)).eval
              ((bilinearMCProgram n g fun t => spec t.castSucc).allWires x)) =
              ∑ i : Fin n, boolToZ2 (natMaskBit (spec (Fin.last g)).1 i.val) * boolToZ2 (x (Fin.castAdd n i)) := by
            rw [MCAffine.boolToZ2_eval, MCAffine.evalZ2]
            simp only [boolToZ2, Bool.false_eq_true, ↓reduceIte, zero_add]
            let prev := bilinearMCProgram n g fun t => spec t.castSucc
            have hsplit : (∑ idx : Fin (n + n + g),
                (if (if idx.val < n then natMaskBit (spec (Fin.last g)).1 idx.val else false) = true then (1 : ZMod 2) else 0) *
                (if prev.allWires x idx = true then 1 else 0)) =
                ∑ idx ∈ Finset.univ.image (fun i : Fin n => (⟨i.val, by omega⟩ : Fin (n + n + g))),
                  (if (if idx.val < n then natMaskBit (spec (Fin.last g)).1 idx.val else false) = true then (1 : ZMod 2) else 0) *
                  (if prev.allWires x idx = true then 1 else 0) := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hni => ?_
              have hge : ¬ idx.val < n := fun hlt => hni (Finset.mem_image.mpr ⟨⟨idx.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              simp [hge]
            rw [hsplit, Finset.sum_image (by intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; exact this))]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hi : i.val < n := i.isLt
            have hwire : prev.allWires x ⟨i.val, by omega⟩ = x (Fin.castAdd n i) := by
              have h := prev.allWires_input x (Fin.castAdd n i)
              simpa using h
            simp [hi, hwire]
          have hEvalR : boolToZ2 ((⟨false, fun idx : Fin (n + n + g) =>
              if n ≤ idx.val ∧ idx.val < n + n then natMaskBit (spec (Fin.last g)).2 (idx.val - n) else false⟩ : MCAffine (n + n + g)).eval
              ((bilinearMCProgram n g fun t => spec t.castSucc).allWires x)) =
              ∑ j : Fin n, boolToZ2 (natMaskBit (spec (Fin.last g)).2 j.val) * boolToZ2 (x (Fin.natAdd n j)) := by
            rw [MCAffine.boolToZ2_eval, MCAffine.evalZ2]
            simp only [boolToZ2, Bool.false_eq_true, ↓reduceIte, zero_add]
            let prev := bilinearMCProgram n g fun t => spec t.castSucc
            have hsplit : (∑ idx : Fin (n + n + g),
                (if (if n ≤ idx.val ∧ idx.val < n + n then natMaskBit (spec (Fin.last g)).2 (idx.val - n) else false) = true then (1 : ZMod 2) else 0) *
                (if prev.allWires x idx = true then 1 else 0)) =
                ∑ idx ∈ Finset.univ.image (fun j : Fin n => (⟨n + j.val, by omega⟩ : Fin (n + n + g))),
                  (if (if n ≤ idx.val ∧ idx.val < n + n then natMaskBit (spec (Fin.last g)).2 (idx.val - n) else false) = true then (1 : ZMod 2) else 0) *
                  (if prev.allWires x idx = true then 1 else 0) := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hni => ?_
              have hnot : ¬ (n ≤ idx.val ∧ idx.val < n + n) := fun h =>
                hni (Finset.mem_image.mpr ⟨⟨idx.val - n, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
              simp [hnot]
            rw [hsplit, Finset.sum_image (by intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hcond : n ≤ n + j.val ∧ n + j.val < n + n := by have := j.isLt; omega
            have hwire : prev.allWires x ⟨n + j.val, by omega⟩ = x (Fin.natAdd n j) := by
              have hidx : (⟨n + j.val, by omega⟩ : Fin (n + n + g)) = Fin.castAdd g (Fin.natAdd n j) :=
                Fin.ext (by simp [add_comm])
              rw [hidx]; exact prev.allWires_input x (Fin.natAdd n j)
            simp [hcond, hwire]
          rw [hEvalL, hEvalR]
      | cast t' =>
          simp only [bilinearMCProgram, MCProgram.allWires]
          rw [show (⟨n + n + t'.castSucc.val, _⟩ : Fin (n + n + (g + 1))) =
              Fin.castSucc (⟨n + n + t'.val, by have := t'.isLt; omega⟩ : Fin (n + n + g)) from Fin.ext rfl,
            Fin.snoc_castSucc]
          exact bilinearMCProgram_gate_eval (fun s => spec s.castSucc) x t'

/-- Explicit `22`-AND `MCCircuit 14 13` computing `polyMulF2 7`. -/
def mul7Circuit22 : MCCircuit (7 + 7) (2 * 7 - 1) where
  mcSize := 22
  program := bilinearMCProgram 7 22 (fun t => ((mul7CrtTriples t).1, (mul7CrtTriples t).2.1))
  outputs := fun r =>
    ⟨false, fun idx =>
      if h : 14 ≤ idx.val then natMaskBit (mul7CrtTriples ⟨idx.val - 14, by have := idx.isLt; omega⟩).2.2 r.val
      else false⟩

/-- Algebraic 637-entry bilinear tensor identity for `mul7CrtTriples`, proved by kernel `decide`
(checks all `13 × 7 × 7 = 637` entries). -/
private theorem mul7CrtTriples_tensor_exact :
    ∀ (r : Fin 13) (i j : Fin 7),
      (∑ t : Fin 22,
        boolToZ2 (natMaskBit (mul7CrtTriples t).2.2 r.val) *
        (boolToZ2 (natMaskBit (mul7CrtTriples t).1 i.val) *
         boolToZ2 (natMaskBit (mul7CrtTriples t).2.1 j.val))) =
      if i.val + j.val = r.val then (1 : ZMod 2) else 0 := by
  decide

/-- **Verified `22`-AND Upper Bound for `Mul_7` (`polyMulF2_7_mc_le_22`):**
There exists an explicit `MCCircuit (7 + 7) (2 * 7 - 1)` computing `polyMulF2 7` with `C.mcSize = 22`!
(Proved algebraically on ALL `2¹⁴ = 16,384` inputs via the 637-entry tensor identity) -/
theorem polyMulF2_7_mc_le_22 :
    ∃ C : MCCircuit (7 + 7) (2 * 7 - 1), C.computes (polyMulF2 7) ∧ C.mcSize = 22 := by
  refine ⟨mul7Circuit22, fun x => funext fun r => ?_, rfl⟩
  apply boolToZ2_injective
  have hL : boolToZ2 (mul7Circuit22.eval x r) =
      ∑ t : Fin 22,
        boolToZ2 (natMaskBit (mul7CrtTriples t).2.2 r.val) *
        ((∑ i : Fin 7, boolToZ2 (natMaskBit (mul7CrtTriples t).1 i.val) * boolToZ2 (x (Fin.castAdd 7 i))) *
         (∑ j : Fin 7, boolToZ2 (natMaskBit (mul7CrtTriples t).2.1 j.val) * boolToZ2 (x (Fin.natAdd 7 j)))) := by
    unfold MCCircuit.eval mul7Circuit22
    rw [MCAffine.boolToZ2_eval, MCAffine.evalZ2]
    simp only [boolToZ2, Bool.false_eq_true, ↓reduceIte, zero_add]
    let P := bilinearMCProgram 7 22 fun t => ((mul7CrtTriples t).1, (mul7CrtTriples t).2.1)
    have hsplit : (∑ idx : Fin (14 + 22),
        (if (if h : 14 ≤ idx.val then natMaskBit (mul7CrtTriples ⟨idx.val - 14, by have := idx.isLt; omega⟩).2.2 r.val else false) = true then (1 : ZMod 2) else 0) *
        (if P.allWires x idx = true then 1 else 0)) =
        ∑ idx ∈ Finset.univ.image (fun t : Fin 22 => (⟨14 + t.val, by omega⟩ : Fin (14 + 22))),
          (if (if h : 14 ≤ idx.val then natMaskBit (mul7CrtTriples ⟨idx.val - 14, by have := idx.isLt; omega⟩).2.2 r.val else false) = true then (1 : ZMod 2) else 0) *
          (if P.allWires x idx = true then 1 else 0) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hni => ?_
      have hnot : ¬ 14 ≤ idx.val := fun hge =>
        hni (Finset.mem_image.mpr ⟨⟨idx.val - 14, by have := idx.isLt; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      simp [hnot]
    rw [hsplit, Finset.sum_image (by intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hge : 14 ≤ 14 + t.val := by omega
    have hsub : (⟨14 + t.val - 14, by omega⟩ : Fin 22) = t := Fin.ext (by simp)
    have hgate := bilinearMCProgram_gate_eval (n := 7) (fun t => ((mul7CrtTriples t).1, (mul7CrtTriples t).2.1)) x t
    simpa [P, hge, hsub, boolToZ2] using congrArg (fun v => boolToZ2 (natMaskBit (mul7CrtTriples t).2.2 r.val) * v) hgate
  rw [hL]
  -- Expand and swap sums to apply `mul7CrtTriples_tensor_exact`!
  have hexpand : (∑ t : Fin 22,
      boolToZ2 (natMaskBit (mul7CrtTriples t).2.2 r.val) *
      ((∑ i : Fin 7, boolToZ2 (natMaskBit (mul7CrtTriples t).1 i.val) * boolToZ2 (x (Fin.castAdd 7 i))) *
       (∑ j : Fin 7, boolToZ2 (natMaskBit (mul7CrtTriples t).2.1 j.val) * boolToZ2 (x (Fin.natAdd 7 j))))) =
      ∑ i : Fin 7, ∑ j : Fin 7,
        (∑ t : Fin 22,
          boolToZ2 (natMaskBit (mul7CrtTriples t).2.2 r.val) *
          (boolToZ2 (natMaskBit (mul7CrtTriples t).1 i.val) *
           boolToZ2 (natMaskBit (mul7CrtTriples t).2.1 j.val))) *
        (boolToZ2 (x (Fin.castAdd 7 i)) * boolToZ2 (x (Fin.natAdd 7 j))) := by
    have hinner : ∀ t : Fin 22,
        boolToZ2 (natMaskBit (mul7CrtTriples t).2.2 r.val) *
        ((∑ i : Fin 7, boolToZ2 (natMaskBit (mul7CrtTriples t).1 i.val) * boolToZ2 (x (Fin.castAdd 7 i))) *
         (∑ j : Fin 7, boolToZ2 (natMaskBit (mul7CrtTriples t).2.1 j.val) * boolToZ2 (x (Fin.natAdd 7 j)))) =
        ∑ i : Fin 7, ∑ j : Fin 7,
          (boolToZ2 (natMaskBit (mul7CrtTriples t).2.2 r.val) *
            (boolToZ2 (natMaskBit (mul7CrtTriples t).1 i.val) *
             boolToZ2 (natMaskBit (mul7CrtTriples t).2.1 j.val))) *
          (boolToZ2 (x (Fin.castAdd 7 i)) * boolToZ2 (x (Fin.natAdd 7 j))) := fun t => by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
  rw [hexpand]
  unfold polyMulF2
  rw [boolToZ2_z2ToBool]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul7CrtTriples_tensor_exact r i j]
  split_ifs <;> simp

end MulMCAllN.PolynomialBounds

