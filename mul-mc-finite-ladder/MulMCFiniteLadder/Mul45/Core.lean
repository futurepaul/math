module

public import MulMCFiniteLadder.Mul6.Core
public import MulMCFiniteLadder.Mul56.Core

/-!
# Wave 43-Mac — Unconditional Lower-Bound Core: `11 ≤ MC(Mul_{4,5} : 𝔽₂⁹ → 𝔽₂⁸) ≤ 12` & `11 ≤ C_{B₂}^{nl}(Mul_{4,5})`

This core module builds strictly read-only on `MulMCFiniteLadder.Mul6.Core` and
`MulMCFiniteLadder.Mul56.Core` (zero edits to any pre-existing file) and supplies the
complete, pure-kernel Lean 4 machinery for the final missing link of the unbroken
`Mul_2..Mul_7` multiplicative complexity finite ladder:

1. **Section 1 — `Mul_{4,5}` Geometry, `S_3` Action, Q-Orb 1&2 (`Mul_4`, `Mul_{3,5}`) & Q-Orb 3
   Cross-Mixed Symplectic Lagrangian (`Lag 12..14` of `Sp_4(𝔽₂)`) Embeddings, and Explicit
   `12`-AND Upper Bound (`polyMulF2Asym_4_5_mc_le_12`).**
2. **Section 2 — Generalized Pure-Kernel Profile Certificate (`GenProfileCert`) Structures &
   Checker:** supports arbitrary `dim(Q*) ∈ {2, 3, 4, 5}`, direct `(α, β)` rank-2 Type-F
   factorization, homogeneous v3 `hkPlaneDeg3` kills, `deg_4 = 0` 2-plane Type-L (`b4InSetA`
   `pf4TT` + `b4OutSetA` `ResidueWit` + `b4Disjoint`), Tier-3 `l₁`-refined `.fixedL1`, Tier-4
   pure-ANF `.splitL2 (.anf)`, and Tier-4 exact 64-bit truth-table `.splitL2 (.tt6)`.
3. **Section 3 — Master Pure-Kernel Soundness Engine:**
   - `oneSlackSealed_of_genProfileCert`
   - `oneSlackSealed_mul_hypEmbed_of_genProfileCert`
   - `oneSlackSealed_lag_hypEmbed_of_genProfileCert`
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace MulMCFiniteLadder.Mul45.Core

open scoped BigOperators Matrix
open MulMCFiniteLadder
open MulMCFiniteLadder.Foundation
open MulMCFiniteLadder.Mul6.Core
open MulMCFiniteLadder.Mul56.Core

/-! ## Section 1: `Mul_{4,5}` Rank-2 Basis, `S_3`, Q-Orb 1&2, Symplectic Lagrangians `Lag 12..14`, & `12`-AND Circuit -/

theorem checkPascalValid_4_4 : checkPascalValid 4 4 = true := by decide +kernel
theorem checkPascalValid_3_5 : checkPascalValid 3 5 = true := by decide +kernel

/-- The three rank-2 quadratic forms of `Mul_{4,5}`: `q₀ = a₀ b₀`, `q_∞ = a₃ b₄`, `q₁ = (∑ a_i)(∑ b_j)`. -/
def mul45Q0 : F2Fun 9 := linForm (natToVec 9 1) * linForm (natToVec 9 16)
def mul45QInf : F2Fun 9 := linForm (natToVec 9 8) * linForm (natToVec 9 256)
def mul45Q1 : F2Fun 9 := linForm (natToVec 9 15) * linForm (natToVec 9 496)

private theorem linForm_natToVec_two_pow_45 {d k : ℕ} (hk : k < d) (x : Fin d → Bool) :
    linForm (natToVec d (1 <<< k)) x = boolToZ2 (x ⟨k, hk⟩) := by
  unfold linForm
  rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin d)]
  · have htb : (1 <<< k : ℕ).testBit k = true := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_self]
    simp [natToVec, htb]
  · intro i _ hi
    have hne : k ≠ i.val := fun h => hi (Fin.ext h.symm)
    have htb : (1 <<< k : ℕ).testBit i.val = false := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]; exact decide_eq_false hne
    simp [natToVec, htb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mul45Q0_apply (x : Fin 9 → Bool) :
    mul45Q0 x = boolToZ2 (x ⟨0, by omega⟩) * boolToZ2 (x ⟨4, by omega⟩) := by
  show linForm (natToVec 9 (1 <<< 0)) x * linForm (natToVec 9 (1 <<< 4)) x = _
  rw [linForm_natToVec_two_pow_45 (by omega), linForm_natToVec_two_pow_45 (by omega)]

theorem mul45QInf_apply (x : Fin 9 → Bool) :
    mul45QInf x = boolToZ2 (x ⟨3, by omega⟩) * boolToZ2 (x ⟨8, by omega⟩) := by
  show linForm (natToVec 9 (1 <<< 3)) x * linForm (natToVec 9 (1 <<< 8)) x = _
  rw [linForm_natToVec_two_pow_45 (by omega), linForm_natToVec_two_pow_45 (by omega)]

theorem pullbackLin_mulSymP_mul45Q0 : pullbackLin (mulSymP 4 5) mul45Q0 = mul45Q1 := by
  unfold mul45Q0 mul45Q1
  rw [pullbackLin_mul]
  have h1 : pullbackLin (mulSymP 4 5) (linForm (natToVec 9 1)) = linForm (natToVec 9 15) := by
    funext x; exact (mulSymGen_linForm 4 5 .P 1 x).trans (by
      have : symActGen 4 5 .P 1 = 15 := by decide
      rw [this])
  have h2 : pullbackLin (mulSymP 4 5) (linForm (natToVec 9 16)) = linForm (natToVec 9 496) := by
    funext x; exact (mulSymGen_linForm 4 5 .P 16 x).trans (by
      have : symActGen 4 5 .P 16 = 496 := by decide
      rw [this])
  rw [h1, h2]

theorem pullbackLin_mulSymP_mul45Q1 : pullbackLin (mulSymP 4 5) mul45Q1 = mul45Q0 := by
  rw [← pullbackLin_mulSymP_mul45Q0]
  funext x
  change mul45Q0 (mulSymGen 4 5 .P (mulSymGen 4 5 .P x)) = mul45Q0 x
  rw [mulSymGen_invol checkPascalValid_4_5 .P x]

theorem pullbackLin_mulSymP_mul45QInf : pullbackLin (mulSymP 4 5) mul45QInf = mul45QInf := by
  unfold mul45QInf
  rw [pullbackLin_mul]
  have h1 : pullbackLin (mulSymP 4 5) (linForm (natToVec 9 8)) = linForm (natToVec 9 8) := by
    funext x; exact (mulSymGen_linForm 4 5 .P 8 x).trans (by
      have : symActGen 4 5 .P 8 = 8 := by decide
      rw [this])
  have h2 : pullbackLin (mulSymP 4 5) (linForm (natToVec 9 256)) = linForm (natToVec 9 256) := by
    funext x; exact (mulSymGen_linForm 4 5 .P 256 x).trans (by
      have : symActGen 4 5 .P 256 = 256 := by decide
      rw [this])
  rw [h1, h2]

theorem pullbackLin_mulSymR_mul45Q0 : pullbackLin (mulSymR 4 5) mul45Q0 = mul45QInf := by
  unfold mul45Q0 mul45QInf
  rw [pullbackLin_mul]
  have h1 : pullbackLin (mulSymR 4 5) (linForm (natToVec 9 1)) = linForm (natToVec 9 8) := by
    funext x; exact (mulSymGen_linForm 4 5 .R 1 x).trans (by
      have : symActGen 4 5 .R 1 = 8 := by decide
      rw [this])
  have h2 : pullbackLin (mulSymR 4 5) (linForm (natToVec 9 16)) = linForm (natToVec 9 256) := by
    funext x; exact (mulSymGen_linForm 4 5 .R 16 x).trans (by
      have : symActGen 4 5 .R 16 = 256 := by decide
      rw [this])
  rw [h1, h2]

theorem pullbackLin_mulSymR_mul45QInf : pullbackLin (mulSymR 4 5) mul45QInf = mul45Q0 := by
  rw [← pullbackLin_mulSymR_mul45Q0]
  funext x
  change mul45Q0 (mulSymGen 4 5 .R (mulSymGen 4 5 .R x)) = mul45Q0 x
  rw [mulSymGen_invol checkPascalValid_4_5 .R x]

theorem pullbackLin_mulSymR_mul45Q1 : pullbackLin (mulSymR 4 5) mul45Q1 = mul45Q1 := by
  unfold mul45Q1
  rw [pullbackLin_mul]
  have h1 : pullbackLin (mulSymR 4 5) (linForm (natToVec 9 15)) = linForm (natToVec 9 15) := by
    funext x; exact (mulSymGen_linForm 4 5 .R 15 x).trans (by
      have : symActGen 4 5 .R 15 = 15 := by decide
      rw [this])
  have h2 : pullbackLin (mulSymR 4 5) (linForm (natToVec 9 496)) = linForm (natToVec 9 496) := by
    funext x; exact (mulSymGen_linForm 4 5 .R 496 x).trans (by
      have : symActGen 4 5 .R 496 = 496 := by decide
      rw [this])
  rw [h1, h2]

/-- `b₀ = c₀` affine embedding `(Fin 8 → Bool) → (Fin 9 → Bool)` reducing `Mul_{4,5}` to `Mul_4`. -/
def embedMul45B0 (c0 : Bool) (y : Fin 8 → Bool) (v : Fin 9) : Bool :=
  if hv : v.val < 4 then y ⟨v.val, by omega⟩
  else if hv4 : v.val = 4 then c0
  else y ⟨v.val - 1, by omega⟩

/-- `a₀ = c₀` affine embedding `(Fin 8 → Bool) → (Fin 9 → Bool)` reducing `Mul_{4,5}` to `Mul_{3,5}`. -/
def embedMul45A0 (c0 : Bool) (y : Fin 8 → Bool) (v : Fin 9) : Bool :=
  if hv0 : v.val = 0 then c0
  else y ⟨v.val - 1, by omega⟩

def projMul45B0 (l : ℕ) (c0 : Bool) : ℕ :=
  ((l &&& 15) ^^^ (if c0 then 1 else 0)) ||| (((l >>> 5) &&& 15) <<< 4)

def projMul45A0 (l : ℕ) (c0 : Bool) : ℕ :=
  ((l >>> 1) &&& 255) ^^^ (if c0 then 8 else 0)

theorem embedMul45B0_isAffineMap (c0 : Bool) : IsAffineMap (embedMul45B0 c0) := by
  intro v; unfold embedMul45B0
  split_ifs
  · exact coord_mem_affineSubspace _ _
  · exact constFun_mem_affineSubspace _
  · exact coord_mem_affineSubspace _ _

theorem embedMul45A0_isAffineMap (c0 : Bool) : IsAffineMap (embedMul45A0 c0) := by
  intro v; unfold embedMul45A0
  split_ifs
  · exact constFun_mem_affineSubspace _
  · exact coord_mem_affineSubspace _ _

theorem projMul45B0_lt (l : ℕ) (c0 : Bool) : projMul45B0 l c0 < 2 ^ 8 := by
  unfold projMul45B0
  have h1 : (l &&& 15) < 2 ^ 4 := by
    rw [show (15 : ℕ) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have h2 : ((l &&& 15) ^^^ (if c0 then 1 else 0)) < 2 ^ 8 :=
    lt_of_lt_of_le (Nat.xor_lt_two_pow h1 (by cases c0 <;> decide)) (by decide)
  have h3 : ((l >>> 5) &&& 15) < 2 ^ 4 := by
    rw [show (15 : ℕ) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have h4 : (((l >>> 5) &&& 15) <<< 4) < 2 ^ 8 := by
    rw [Nat.shiftLeft_eq]; omega
  exact Nat.or_lt_two_pow h2 h4

theorem projMul45A0_lt (l : ℕ) (c0 : Bool) : projMul45A0 l c0 < 2 ^ 8 := by
  unfold projMul45A0
  have h1 : (l >>> 1) &&& 255 < 2 ^ 8 := by
    rw [show (255 : ℕ) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  exact Nat.xor_lt_two_pow h1 (by cases c0 <;> decide)

theorem ambientSubspace_embedMul45B0 (c0 : Bool) :
    ambientSubspace (fun y => polyMulF2Asym 4 5 (embedMul45B0 c0 y)) =
      ambientSubspace (polyMulF2Asym 4 4) := by
  have hout0 : boolFunToZ2 (fun y => polyMulF2Asym 4 5 (embedMul45B0 c0 y) ⟨0, by omega⟩) ∈ affineSubspace 8 := by
    have heq : boolFunToZ2 (fun y => polyMulF2Asym 4 5 (embedMul45B0 c0 y) ⟨0, by omega⟩) =
        boolToZ2 c0 • (fun y : Fin 8 → Bool => boolToZ2 (y ⟨0, by omega⟩)) := by
      funext y
      simp only [boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 4)]
      · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 5)]
        · simp [embedMul45B0, mul_comm]
        · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [hi0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]; exact Submodule.smul_mem _ _ (coord_mem_affineSubspace 8 _)
  have houtS : ∀ r : Fin 7,
      boolFunToZ2 (fun y => polyMulF2Asym 4 5 (embedMul45B0 c0 y) ⟨r.val + 1, by omega⟩) +
        boolFunToZ2 (fun y => polyMulF2Asym 4 4 y r) ∈ affineSubspace 8 := by
    intro r
    have hdiff : boolFunToZ2 (fun y => polyMulF2Asym 4 5 (embedMul45B0 c0 y) ⟨r.val + 1, by omega⟩) =
        boolFunToZ2 (fun y => polyMulF2Asym 4 4 y r) +
        ∑ i : Fin 4, if i.val = r.val + 1 then
          boolToZ2 c0 • (fun y => boolToZ2 (y (Fin.castAdd 4 i)))
        else 0 := by
      funext y
      simp only [boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool, Pi.add_apply, Finset.sum_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_succ, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hiff : (i.val + j.succ.val = r.val + 1) ↔ (i.val + j.val = r.val) := by simp; omega
        simp only [hiff]
        split_ifs
        · have hi1 : (Fin.castAdd 5 i).val < 4 := by simp
          have hj1 : ¬ (Fin.natAdd 4 j.succ).val < 4 := by simp
          have hj2 : (Fin.natAdd 4 j.succ).val ≠ 4 := by simp
          simp only [embedMul45B0, hi1, hj1, hj2, ↓reduceDIte]
          apply congrArg (· * _); apply congrArg boolToZ2; apply congrArg y; ext; simp
        · rfl
      · simp only [Fin.val_zero, add_zero]
        split_ifs
        · have hi1 : (Fin.castAdd 5 i).val < 4 := by simp
          have hj2 : (Fin.natAdd 4 (0 : Fin 5)).val = 4 := by simp
          simp only [embedMul45B0, hi1, hj2, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
          rw [mul_comm]; rfl
        · rfl
    rw [hdiff, add_comm (boolFunToZ2 _), add_assoc, f2fun_add_self, add_zero]
    refine Submodule.sum_mem _ fun i _ => ?_
    split_ifs
    · exact Submodule.smul_mem _ _ (coord_mem_affineSubspace 8 _)
    · exact Submodule.zero_mem _
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    by_cases hr0 : r.val = 0
    · have : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [this]; exact Submodule.mem_sup_left hout0
    · let r' : Fin 7 := ⟨r.val - 1, by omega⟩
      have hr : r = ⟨r'.val + 1, by omega⟩ := Fin.ext (by dsimp [r']; omega)
      have heq : boolFunToZ2 (fun y => polyMulF2Asym 4 5 (embedMul45B0 c0 y) ⟨r'.val + 1, by omega⟩) =
          (boolFunToZ2 (fun y => polyMulF2Asym 4 5 (embedMul45B0 c0 y) ⟨r'.val + 1, by omega⟩) +
           boolFunToZ2 (fun y => polyMulF2Asym 4 4 y r')) +
          boolFunToZ2 (fun y => polyMulF2Asym 4 4 y r') := by
        rw [add_assoc, f2fun_add_self, add_zero]
      dsimp only; rw [hr, heq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (houtS r'))
        (Submodule.mem_sup_right (Submodule.subset_span ⟨r', rfl⟩))
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r', rfl⟩
    have heq : boolFunToZ2 (fun y => polyMulF2Asym 4 4 y r') =
        (boolFunToZ2 (fun y => polyMulF2Asym 4 5 (embedMul45B0 c0 y) ⟨r'.val + 1, by omega⟩) +
         boolFunToZ2 (fun y => polyMulF2Asym 4 4 y r')) +
        boolFunToZ2 (fun y => polyMulF2Asym 4 5 (embedMul45B0 c0 y) ⟨r'.val + 1, by omega⟩) := by
      rw [add_comm (boolFunToZ2 (fun y => polyMulF2Asym 4 5 _ _)), add_assoc, f2fun_add_self, add_zero]
    dsimp only; rw [heq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (houtS r'))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨r'.val + 1, by omega⟩, rfl⟩))

theorem ambientSubspace_embedMul45A0 (c0 : Bool) :
    ambientSubspace (fun y => polyMulF2Asym 4 5 (embedMul45A0 c0 y)) =
      ambientSubspace (polyMulF2Asym 3 5) := by
  have hout0 : boolFunToZ2 (fun y => polyMulF2Asym 4 5 (embedMul45A0 c0 y) ⟨0, by omega⟩) ∈ affineSubspace 8 := by
    have heq : boolFunToZ2 (fun y => polyMulF2Asym 4 5 (embedMul45A0 c0 y) ⟨0, by omega⟩) =
        boolToZ2 c0 • (fun y : Fin 8 → Bool => boolToZ2 (y ⟨3, by omega⟩)) := by
      funext y
      simp only [boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 4)]
      · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 5)]
        · simp [embedMul45A0]
        · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [hi0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]; exact Submodule.smul_mem _ _ (coord_mem_affineSubspace 8 _)
  have houtS : ∀ r : Fin 7,
      boolFunToZ2 (fun y => polyMulF2Asym 4 5 (embedMul45A0 c0 y) ⟨r.val + 1, by omega⟩) +
        boolFunToZ2 (fun y => polyMulF2Asym 3 5 y r) ∈ affineSubspace 8 := by
    intro r
    have hdiff : boolFunToZ2 (fun y => polyMulF2Asym 4 5 (embedMul45A0 c0 y) ⟨r.val + 1, by omega⟩) =
        boolFunToZ2 (fun y => polyMulF2Asym 3 5 y r) +
        ∑ j : Fin 5, if j.val = r.val + 1 then
          boolToZ2 c0 • (fun y => boolToZ2 (y (Fin.natAdd 3 j)))
        else 0 := by
      funext y
      simp only [boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool, Pi.add_apply, Finset.sum_apply]
      rw [Fin.sum_univ_succ, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hiff : (i.succ.val + j.val = r.val + 1) ↔ (i.val + j.val = r.val) := by simp; omega
        simp only [hiff]
        split_ifs
        · have hi0 : (Fin.castAdd 5 i.succ).val ≠ 0 := by simp
          have hj0 : (Fin.natAdd 4 j).val ≠ 0 := by simp
          simp only [embedMul45A0, hi0, hj0, ↓reduceDIte]
          congr 2; apply congrArg y; ext; simp
        · rfl
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.val_zero, zero_add]
        split_ifs
        · have hj0 : (Fin.natAdd 4 j).val ≠ 0 := by simp
          simp only [embedMul45A0, hj0, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
          congr 2; apply congrArg y; ext; simp
        · rfl
    rw [hdiff, add_comm (boolFunToZ2 _), add_assoc, f2fun_add_self, add_zero]
    refine Submodule.sum_mem _ fun j _ => ?_
    split_ifs
    · exact Submodule.smul_mem _ _ (coord_mem_affineSubspace 8 _)
    · exact Submodule.zero_mem _
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    by_cases hr0 : r.val = 0
    · have : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [this]; exact Submodule.mem_sup_left hout0
    · let r' : Fin 7 := ⟨r.val - 1, by omega⟩
      have hr : r = ⟨r'.val + 1, by omega⟩ := Fin.ext (by dsimp [r']; omega)
      have heq : boolFunToZ2 (fun y => polyMulF2Asym 4 5 (embedMul45A0 c0 y) ⟨r'.val + 1, by omega⟩) =
          (boolFunToZ2 (fun y => polyMulF2Asym 4 5 (embedMul45A0 c0 y) ⟨r'.val + 1, by omega⟩) +
           boolFunToZ2 (fun y => polyMulF2Asym 3 5 y r')) +
          boolFunToZ2 (fun y => polyMulF2Asym 3 5 y r') := by
        rw [add_assoc, f2fun_add_self, add_zero]
      dsimp only; rw [hr, heq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (houtS r'))
        (Submodule.mem_sup_right (Submodule.subset_span ⟨r', rfl⟩))
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r', rfl⟩
    have heq : boolFunToZ2 (fun y => polyMulF2Asym 3 5 y r') =
        (boolFunToZ2 (fun y => polyMulF2Asym 4 5 (embedMul45A0 c0 y) ⟨r'.val + 1, by omega⟩) +
         boolFunToZ2 (fun y => polyMulF2Asym 3 5 y r')) +
        boolFunToZ2 (fun y => polyMulF2Asym 4 5 (embedMul45A0 c0 y) ⟨r'.val + 1, by omega⟩) := by
      rw [add_comm (boolFunToZ2 (fun y => polyMulF2Asym 4 5 _ _)), add_assoc, f2fun_add_self, add_zero]
    dsimp only; rw [heq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (houtS r'))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨r'.val + 1, by omega⟩, rfl⟩))

theorem pullbackLin_embedMul45B0_q0 (l : ℕ) (c : ZMod 2) (c0 : Bool) :
    ∃ c' : ZMod 2,
      pullbackLin (embedMul45B0 c0) (mul45Q0 + linForm (natToVec 9 l) + constFun c) =
        constFun c' + linForm (natToVec 8 (projMul45B0 l c0)) := by
  refine ⟨c + natToVec 9 l ⟨4, by omega⟩ * boolToZ2 c0, ?_⟩
  funext y
  simp only [pullbackLin_apply, Pi.add_apply, constFun, mul45Q0_apply, linForm, natToVec, embedMul45B0]
  have h15 : ∀ k : ℕ, k < 4 → (15 : ℕ).testBit k = true := by
    intro k hk; interval_cases k <;> decide
  have h15_ge : ∀ k : ℕ, 4 ≤ k → (15 : ℕ).testBit k = false := by
    intro k hk
    have hlt : 15 < 2 ^ k := lt_of_lt_of_le (by decide : 15 < 2 ^ 4) (Nat.pow_le_pow_right (by omega) hk)
    exact Nat.testBit_lt_two_pow hlt
  have haux : ∀ (b1 b2 : Bool),
      (if xor b1 b2 = true then (1 : ZMod 2) else 0) =
      (if b1 = true then 1 else 0) + (if b2 = true then 1 else 0) := by decide
  have hL : (∑ i : Fin 9, (if l.testBit i.val = true then (1 : ZMod 2) else 0) *
      boolToZ2 (if hv : i.val < 4 then y ⟨i.val, by omega⟩ else if hv4 : i.val = 4 then c0 else y ⟨i.val - 1, by omega⟩)) =
      (if l.testBit 4 = true then (1 : ZMod 2) else 0) * boolToZ2 c0 +
      (∑ i : Fin 4, (if l.testBit i.val = true then (1 : ZMod 2) else 0) * boolToZ2 (y ⟨i.val, by omega⟩)) +
      (∑ j : Fin 4, (if l.testBit (j.val + 5) = true then (1 : ZMod 2) else 0) * boolToZ2 (y ⟨j.val + 4, by omega⟩)) := by
    have h9 : ∀ f : Fin 9 → ZMod 2, ∑ i : Fin 9, f i =
        f ⟨4, by omega⟩ + (∑ i : Fin 4, f ⟨i.val, by omega⟩) + (∑ j : Fin 4, f ⟨j.val + 5, by omega⟩) := by
      intro f
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
      change f ⟨0, by omega⟩ + (f ⟨1, by omega⟩ + (f ⟨2, by omega⟩ + (f ⟨3, by omega⟩ +
          (f ⟨4, by omega⟩ + (f ⟨5, by omega⟩ + (f ⟨6, by omega⟩ + (f ⟨7, by omega⟩ + f ⟨8, by omega⟩))))))) =
        f ⟨4, by omega⟩ + (f ⟨0, by omega⟩ + (f ⟨1, by omega⟩ + (f ⟨2, by omega⟩ + f ⟨3, by omega⟩))) +
          (f ⟨5, by omega⟩ + (f ⟨6, by omega⟩ + (f ⟨7, by omega⟩ + f ⟨8, by omega⟩)))
      ring
    rw [h9]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · simp
    · refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    · refine Finset.sum_congr rfl fun j _ => by
        have h1 : ¬ j.val + 5 < 4 := by omega
        have h2 : j.val + 5 ≠ 4 := by omega
        simp [h1, h2]
  have hR : (∑ i : Fin 8, (if (projMul45B0 l c0).testBit i.val = true then (1 : ZMod 2) else 0) * boolToZ2 (y i)) =
      (∑ i : Fin 4, (if (projMul45B0 l c0).testBit i.val = true then (1 : ZMod 2) else 0) * boolToZ2 (y ⟨i.val, by omega⟩)) +
      (∑ j : Fin 4, (if (projMul45B0 l c0).testBit (j.val + 4) = true then (1 : ZMod 2) else 0) * boolToZ2 (y ⟨j.val + 4, by omega⟩)) := by
    have h8 : ∀ f : Fin 8 → ZMod 2, ∑ i : Fin 8, f i =
        (∑ i : Fin 4, f ⟨i.val, by omega⟩) + (∑ j : Fin 4, f ⟨j.val + 4, by omega⟩) := by
      intro f
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
      change f ⟨0, by omega⟩ + (f ⟨1, by omega⟩ + (f ⟨2, by omega⟩ + (f ⟨3, by omega⟩ +
          (f ⟨4, by omega⟩ + (f ⟨5, by omega⟩ + (f ⟨6, by omega⟩ + f ⟨7, by omega⟩)))))) =
        (f ⟨0, by omega⟩ + (f ⟨1, by omega⟩ + (f ⟨2, by omega⟩ + f ⟨3, by omega⟩))) +
          (f ⟨4, by omega⟩ + (f ⟨5, by omega⟩ + (f ⟨6, by omega⟩ + f ⟨7, by omega⟩)))
      ring
    exact h8 _
  rw [hL, hR]
  have hA : (∑ i : Fin 4, (if (projMul45B0 l c0).testBit i.val = true then (1 : ZMod 2) else 0) * boolToZ2 (y ⟨i.val, by omega⟩)) =
      boolToZ2 (y ⟨0, by omega⟩) * boolToZ2 c0 +
      (∑ i : Fin 4, (if l.testBit i.val = true then (1 : ZMod 2) else 0) * boolToZ2 (y ⟨i.val, by omega⟩)) := by
    have h0 : boolToZ2 (y ⟨0, by omega⟩) * boolToZ2 c0 =
        ∑ i : Fin 4, (if i.val = 0 then boolToZ2 c0 else 0) * boolToZ2 (y ⟨i.val, by omega⟩) := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 4)]
      · simp [mul_comm]
      · intro i _ hi; have : i.val ≠ 0 := fun h => hi (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul]; congr 1
    unfold projMul45B0
    rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, h15 i.val i.isLt, Bool.and_true,
        Nat.testBit_shiftLeft, decide_eq_false (by omega : ¬ 4 ≤ i.val), Bool.false_and, Bool.or_false]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]
      cases c0
      · simp [boolToZ2]
      · simp only [↓reduceIte, boolToZ2, show (1 : ℕ).testBit 0 = true from rfl, Bool.xor_true]
        generalize l.testBit 0 = b; cases b <;> decide
    · have h1f : (if c0 = true then (1 : ℕ) else 0).testBit i.val = false := by
        cases c0
        · simp
        · cases hi : i.val with | zero => omega | succ k => rw [Nat.testBit_succ]; simp
      simp [hi0, h1f]
  have hB : (∑ j : Fin 4, (if (projMul45B0 l c0).testBit (j.val + 4) = true then (1 : ZMod 2) else 0) * boolToZ2 (y ⟨j.val + 4, by omega⟩)) =
      (∑ j : Fin 4, (if l.testBit (j.val + 5) = true then (1 : ZMod 2) else 0) * boolToZ2 (y ⟨j.val + 4, by omega⟩)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; unfold projMul45B0
    rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, h15_ge (j.val + 4) (by omega), Bool.and_false]
    have h1f : (if c0 = true then (1 : ℕ) else 0).testBit (j.val + 4) = false := by
      cases c0
      · simp
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 4) (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h1f, Bool.false_xor, Bool.false_or, Nat.testBit_shiftLeft, decide_eq_true (by omega : 4 ≤ j.val + 4), Bool.true_and,
        show j.val + 4 - 4 = j.val by omega, Nat.testBit_and, h15 j.val j.isLt, Bool.and_true,
        Nat.testBit_shiftRight, show 5 + j.val = j.val + 5 by omega]
  simp only [Nat.reduceLT, ↓reduceDIte, show ¬ (4 : ℕ) < 4 by omega, hA, hB]; ring

theorem pullbackLin_embedMul45A0_q0 (l : ℕ) (c : ZMod 2) (c0 : Bool) :
    ∃ c' : ZMod 2,
      pullbackLin (embedMul45A0 c0) (mul45Q0 + linForm (natToVec 9 l) + constFun c) =
        constFun c' + linForm (natToVec 8 (projMul45A0 l c0)) := by
  refine ⟨c + natToVec 9 l ⟨0, by omega⟩ * boolToZ2 c0, ?_⟩
  funext y
  simp only [pullbackLin_apply, Pi.add_apply, constFun, mul45Q0_apply, linForm, natToVec, embedMul45A0]
  have h255 : ∀ k : ℕ, k < 8 → (255 : ℕ).testBit k = true := by
    intro k hk; interval_cases k <;> decide
  have haux : ∀ (b1 b2 : Bool),
      (if xor b1 b2 = true then (1 : ZMod 2) else 0) =
      (if b1 = true then 1 else 0) + (if b2 = true then 1 else 0) := by decide
  have hL : (∑ i : Fin 9, (if l.testBit i.val = true then (1 : ZMod 2) else 0) *
      boolToZ2 (if hv0 : i.val = 0 then c0 else y ⟨i.val - 1, by omega⟩)) =
      (if l.testBit 0 = true then (1 : ZMod 2) else 0) * boolToZ2 c0 +
      (∑ i : Fin 8, (if l.testBit (i.val + 1) = true then (1 : ZMod 2) else 0) * boolToZ2 (y i)) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
  rw [hL]
  have hR : (∑ i : Fin 8, (if (projMul45A0 l c0).testBit i.val = true then (1 : ZMod 2) else 0) * boolToZ2 (y i)) =
      boolToZ2 c0 * boolToZ2 (y ⟨3, by omega⟩) +
      (∑ i : Fin 8, (if l.testBit (i.val + 1) = true then (1 : ZMod 2) else 0) * boolToZ2 (y i)) := by
    have h3 : boolToZ2 c0 * boolToZ2 (y ⟨3, by omega⟩) =
        ∑ i : Fin 8, (if i.val = 3 then boolToZ2 c0 else 0) * boolToZ2 (y i) := by
      rw [Finset.sum_eq_single (⟨3, by omega⟩ : Fin 8)]
      · simp
      · intro i _ hi; have : i.val ≠ 3 := fun h => hi (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul]; congr 1
    unfold projMul45A0
    rw [Nat.testBit_xor, Nat.testBit_and, h255 i.val i.isLt, Bool.and_true,
        Nat.testBit_shiftRight, show 1 + i.val = i.val + 1 by omega]
    by_cases hi3 : i.val = 3
    · simp only [hi3, ↓reduceIte]
      have h83 : (8 : ℕ).testBit 3 = true := rfl
      cases c0
      · simp [boolToZ2]
      · simp only [↓reduceIte, boolToZ2, h83, Bool.xor_true]
        generalize l.testBit 4 = b; cases b <;> decide
    · have h8f : (if c0 = true then (8 : ℕ) else 0).testBit i.val = false := by
        cases c0
        · simp
        · simp only [↓reduceIte, show (8 : ℕ) = 2 ^ 3 from rfl, Nat.testBit_two_pow]
          exact decide_eq_false (Ne.symm hi3)
      simp [hi3, h8f]
  simp only [↓reduceDIte, show (4 : ℕ) ≠ 0 by omega, hR]; ring

/-! ### 1.2 Cross-Mixed Symplectic Lagrangian Embeddings `Lag 12..14` of `Sp_4(𝔽₂)` (`d = 9 → 7 → 6`) -/

/-- Unified affine embedding for the three cross-mixed symplectic Lagrangians of `a₀ b₀ + a₃ b₄`
(`lid = 0`: `Lag 12 (0x18, 0x101)`, `lid = 1`: `Lag 13 (0x18, 0x111)`, `lid = 2`: `Lag 14 (0x19, 0x101)`).
Free coordinates `y : Fin 7 → Bool` correspond to `(a₁, a₂, b₀, b₁, b₂, b₃, b₄)`. -/
def embedMul45Lag (lid : Fin 3) (c1 c2 : Bool) (y : Fin 7 → Bool) (v : Fin 9) : Bool :=
  match v.val with
  | 0 =>
      match lid.val with
      | 1 => xor (xor (y ⟨2, by omega⟩) (y ⟨6, by omega⟩)) c2
      | _ => xor (y ⟨6, by omega⟩) c2
  | 1 => y ⟨0, by omega⟩
  | 2 => y ⟨1, by omega⟩
  | 3 =>
      match lid.val with
      | 2 => xor (xor (y ⟨2, by omega⟩) (y ⟨6, by omega⟩)) (xor c1 c2)
      | _ => xor (y ⟨2, by omega⟩) c1
  | 4 => y ⟨2, by omega⟩
  | 5 => y ⟨3, by omega⟩
  | 6 => y ⟨4, by omega⟩
  | 7 => y ⟨5, by omega⟩
  | _ => y ⟨6, by omega⟩

/-- The `7`-bit linear mask of coordinate `v` under `embedMul45Lag lid c1 c2` (independent of `c1, c2`). -/
def lagOrigLin (lid : Fin 3) (v : ℕ) : ℕ :=
  match v with
  | 0 => if lid.val == 1 then 68 else 64
  | 1 => 1
  | 2 => 2
  | 3 => if lid.val == 2 then 68 else 4
  | 4 => 4
  | 5 => 8
  | 6 => 16
  | 7 => 32
  | _ => 64

/-- Constant shift of coordinate `v` under `embedMul45Lag lid c1 c2`. -/
def lagConst (lid : Fin 3) (c1 c2 : Bool) (v : Fin 9) : ZMod 2 :=
  match v.val with
  | 0 => boolToZ2 c2
  | 3 => if lid.val == 2 then boolToZ2 (xor c1 c2) else boolToZ2 c1
  | _ => 0

private theorem boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> decide

private theorem embedMul45Lag_coord_z2 (lid : Fin 3) (c1 c2 : Bool) (y : Fin 7 → Bool) (v : Fin 9) :
    boolToZ2 (embedMul45Lag lid c1 c2 y v) =
      lagConst lid c1 c2 v + linForm (natToVec 7 (lagOrigLin lid v.val)) y := by
  have hlin : ∀ (m : ℕ) (a b : Fin 7),
      m = (1 <<< a.val) ||| (1 <<< b.val) → a ≠ b →
      linForm (natToVec 7 m) y = boolToZ2 (y a) + boolToZ2 (y b) := by
    intro m a b hm hab
    have hxor : natToVec 7 m = natToVec 7 (1 <<< a.val) + natToVec 7 (1 <<< b.val) := by
      funext k
      have hne : ¬ (a.val = k.val ∧ b.val = k.val) := fun ⟨h1, h2⟩ => hab (Fin.ext (h1.trans h2.symm))
      simp only [natToVec, Pi.add_apply, hm, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
      by_cases ha : a.val = k.val <;> by_cases hb : b.val = k.val <;> simp [ha, hb] at hne ⊢
    rw [hxor]
    have hadd : linForm (natToVec 7 (1 <<< a.val) + natToVec 7 (1 <<< b.val)) y =
        linForm (natToVec 7 (1 <<< a.val)) y + linForm (natToVec 7 (1 <<< b.val)) y := by
      simp [linForm, add_mul, Finset.sum_add_distrib]
    rw [hadd, linForm_natToVec_two_pow_45 a.isLt, linForm_natToVec_two_pow_45 b.isLt]
  have hv := v.isLt
  have hlid := lid.isLt
  interval_cases hv' : v.val
  · interval_cases hl : lid.val
    · simp only [embedMul45Lag, hv', hl, lagConst, lagOrigLin, beq_iff_eq, show (0 : ℕ) ≠ 1 by omega, ↓reduceIte]
      rw [show (64 : ℕ) = 1 <<< 6 from rfl, linForm_natToVec_two_pow_45 (by omega), boolToZ2_xor]; ring
    · simp only [embedMul45Lag, hv', hl, lagConst, lagOrigLin, beq_self_eq_true, ↓reduceIte]
      have h68 : (68 : ℕ) = (1 <<< (⟨2, by omega⟩ : Fin 7).val) ||| (1 <<< (⟨6, by omega⟩ : Fin 7).val) := by
        show (68 : ℕ) = (1 <<< 2) ||| (1 <<< 6); decide
      rw [hlin 68 ⟨2, by omega⟩ ⟨6, by omega⟩ h68 (by simp [Fin.ext_iff]), boolToZ2_xor, boolToZ2_xor]; ring
    · simp only [embedMul45Lag, hv', hl, lagConst, lagOrigLin, beq_iff_eq, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
      rw [show (64 : ℕ) = 1 <<< 6 from rfl, linForm_natToVec_two_pow_45 (by omega), boolToZ2_xor]; ring
  · simp only [embedMul45Lag, hv', lagConst, lagOrigLin, zero_add]
    exact (linForm_natToVec_two_pow_45 (k := 0) (by omega) y).symm
  · simp only [embedMul45Lag, hv', lagConst, lagOrigLin, zero_add]
    exact (linForm_natToVec_two_pow_45 (k := 1) (by omega) y).symm
  · interval_cases hl : lid.val
    · simp only [embedMul45Lag, hv', hl, lagConst, lagOrigLin, beq_iff_eq, show (0 : ℕ) ≠ 2 by omega, ↓reduceIte]
      rw [show (4 : ℕ) = 1 <<< 2 from rfl, linForm_natToVec_two_pow_45 (by omega), boolToZ2_xor]; ring
    · simp only [embedMul45Lag, hv', hl, lagConst, lagOrigLin, beq_iff_eq, show (1 : ℕ) ≠ 2 by omega, ↓reduceIte]
      rw [show (4 : ℕ) = 1 <<< 2 from rfl, linForm_natToVec_two_pow_45 (by omega), boolToZ2_xor]; ring
    · simp only [embedMul45Lag, hv', hl, lagConst, lagOrigLin, beq_self_eq_true, ↓reduceIte]
      have h68 : (68 : ℕ) = (1 <<< (⟨2, by omega⟩ : Fin 7).val) ||| (1 <<< (⟨6, by omega⟩ : Fin 7).val) := by
        show (68 : ℕ) = (1 <<< 2) ||| (1 <<< 6); decide
      rw [hlin 68 ⟨2, by omega⟩ ⟨6, by omega⟩ h68 (by simp [Fin.ext_iff]), boolToZ2_xor, boolToZ2_xor]; ring
  · simp only [embedMul45Lag, hv', lagConst, lagOrigLin, zero_add]
    exact (linForm_natToVec_two_pow_45 (k := 2) (by omega) y).symm
  · simp only [embedMul45Lag, hv', lagConst, lagOrigLin, zero_add]
    exact (linForm_natToVec_two_pow_45 (k := 3) (by omega) y).symm
  · simp only [embedMul45Lag, hv', lagConst, lagOrigLin, zero_add]
    exact (linForm_natToVec_two_pow_45 (k := 4) (by omega) y).symm
  · simp only [embedMul45Lag, hv', lagConst, lagOrigLin, zero_add]
    exact (linForm_natToVec_two_pow_45 (k := 5) (by omega) y).symm
  · simp only [embedMul45Lag, hv', lagConst, lagOrigLin, zero_add]
    exact (linForm_natToVec_two_pow_45 (k := 6) (by omega) y).symm

theorem embedMul45Lag_isAffineMap (lid : Fin 3) (c1 c2 : Bool) : IsAffineMap (embedMul45Lag lid c1 c2) := by
  intro v
  have heq : (fun y => boolToZ2 (embedMul45Lag lid c1 c2 y v)) =
      constFun (lagConst lid c1 c2 v) + linForm (natToVec 7 (lagOrigLin lid v.val)) := by
    funext y; exact embedMul45Lag_coord_z2 lid c1 c2 y v
  rw [heq]
  exact Submodule.add_mem _ (constFun_mem_affineSubspace _) (linForm_mem_affineSubspace _)

/-- `7`-bit projected linear mask of `q₀ + q_∞ + l` on `Lag (12 + lid)` at affine shift `(c1, c2)`. -/
def projMul45Lag (lid : Fin 3) (l : ℕ) (c1 c2 : Bool) : ℕ :=
  let linPart :=
    (if l.testBit 0 then lagOrigLin lid 0 else 0) ^^^
    (if l.testBit 1 then 1 else 0) ^^^
    (if l.testBit 2 then 2 else 0) ^^^
    (if l.testBit 3 then lagOrigLin lid 3 else 0) ^^^
    (((l >>> 4) &&& 31) <<< 2)
  let qRes :=
    match lid.val with
    | 0 => (if c2 then 4 else 0) ^^^ (if c1 then 64 else 0)
    | 1 => (if !c2 then 4 else 0) ^^^ (if c1 then 64 else 0)
    | _ => (if c2 then 4 else 0) ^^^ (if !(xor c1 c2) then 64 else 0)
  linPart ^^^ qRes

theorem projMul45Lag_lt (lid : Fin 3) (l : ℕ) (c1 c2 : Bool) : projMul45Lag lid l c1 c2 < 2 ^ 7 := by
  unfold projMul45Lag lagOrigLin
  have h1 : ((l >>> 4) &&& 31) < 2 ^ 5 := by
    rw [show (31 : ℕ) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have h2 : (((l >>> 4) &&& 31) <<< 2) < 2 ^ 7 := by rw [Nat.shiftLeft_eq]; omega
  have hA : (if l.testBit 0 then (if lid.val == 1 then 68 else 64) else 0) < 2 ^ 7 := by
    cases l.testBit 0 <;> cases (lid.val == 1) <;> decide
  have hB : (if l.testBit 1 then 1 else 0) < 2 ^ 7 := by cases l.testBit 1 <;> decide
  have hC : (if l.testBit 2 then 2 else 0) < 2 ^ 7 := by cases l.testBit 2 <;> decide
  have hD : (if l.testBit 3 then (if lid.val == 2 then 68 else 4) else 0) < 2 ^ 7 := by
    cases l.testBit 3 <;> cases (lid.val == 2) <;> decide
  have hlin : ((((if l.testBit 0 then (if lid.val == 1 then 68 else 64) else 0) ^^^
      (if l.testBit 1 then 1 else 0)) ^^^ (if l.testBit 2 then 2 else 0)) ^^^
      (if l.testBit 3 then (if lid.val == 2 then 68 else 4) else 0)) ^^^
      (((l >>> 4) &&& 31) <<< 2) < 2 ^ 7 :=
    Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hA hB) hC) hD) h2
  have hQ : (match lid.val with
      | 0 => (if c2 then 4 else 0) ^^^ (if c1 then 64 else 0)
      | 1 => (if !c2 then 4 else 0) ^^^ (if c1 then 64 else 0)
      | _ => (if c2 then 4 else 0) ^^^ (if !(xor c1 c2) then 64 else 0)) < 2 ^ 7 := by
    have hl := lid.isLt
    interval_cases lid.val <;> cases c1 <;> cases c2 <;> decide
  exact Nat.xor_lt_two_pow hlin hQ

theorem pullbackLin_embedMul45Lag_q0inf (lid : Fin 3) (l : ℕ) (c : ZMod 2) (c1 c2 : Bool) :
    ∃ c' : ZMod 2,
      pullbackLin (embedMul45Lag lid c1 c2) (mul45Q0 + mul45QInf + linForm (natToVec 9 l) + constFun c) =
        constFun c' + linForm (natToVec 7 (projMul45Lag lid l c1 c2)) := by
  refine ⟨c + ∑ v : Fin 9, natToVec 9 l v * lagConst lid c1 c2 v, ?_⟩
  funext y
  have hlin_xor : ∀ a b : ℕ, linForm (natToVec 7 (a ^^^ b)) y =
      linForm (natToVec 7 a) y + linForm (natToVec 7 b) y := by
    intro a b; rw [natToVec_xor]; simp [linForm, add_mul, Finset.sum_add_distrib]
  have hlin_ite : ∀ (p : Bool) (m : ℕ),
      linForm (natToVec 7 (if p then m else 0)) y =
        (if p = true then (1 : ZMod 2) else 0) * linForm (natToVec 7 m) y := by
    intro p m; cases p <;> simp [natToVec_zero, linForm_zero]
  have hq : mul45Q0 (embedMul45Lag lid c1 c2 y) + mul45QInf (embedMul45Lag lid c1 c2 y) =
      linForm (natToVec 7 (match lid.val with
        | 0 => (if c2 then 4 else 0) ^^^ (if c1 then 64 else 0)
        | 1 => (if !c2 then 4 else 0) ^^^ (if c1 then 64 else 0)
        | _ => (if c2 then 4 else 0) ^^^ (if !(xor c1 c2) then 64 else 0))) y := by
    simp only [mul45Q0_apply, mul45QInf_apply]
    have hl := lid.isLt
    have hsq : ∀ b : Bool, boolToZ2 b * boolToZ2 b = boolToZ2 b := fun b => by cases b <;> decide
    have h4 : linForm (natToVec 7 4) y = boolToZ2 (y ⟨2, by omega⟩) :=
      linForm_natToVec_two_pow_45 (k := 2) (by omega) y
    have h64 : linForm (natToVec 7 64) y = boolToZ2 (y ⟨6, by omega⟩) :=
      linForm_natToVec_two_pow_45 (k := 6) (by omega) y
    interval_cases hlv : lid.val <;>
    · simp only [embedMul45Lag, hlv, boolToZ2_xor, hlin_xor, hlin_ite, h4, h64]
      generalize y ⟨2, by omega⟩ = b2
      generalize y ⟨6, by omega⟩ = b6
      cases b2 <;> cases b6 <;> cases c1 <;> cases c2 <;> decide
  have hlin9 : linForm (natToVec 9 l) (embedMul45Lag lid c1 c2 y) =
      (∑ v : Fin 9, natToVec 9 l v * lagConst lid c1 c2 v) +
      linForm (natToVec 7 (
        (if l.testBit 0 then lagOrigLin lid 0 else 0) ^^^
        (if l.testBit 1 then 1 else 0) ^^^
        (if l.testBit 2 then 2 else 0) ^^^
        (if l.testBit 3 then lagOrigLin lid 3 else 0) ^^^
        (((l >>> 4) &&& 31) <<< 2))) y := by
    have hexp : linForm (natToVec 9 l) (embedMul45Lag lid c1 c2 y) =
        (∑ v : Fin 9, natToVec 9 l v * lagConst lid c1 c2 v) +
        (∑ v : Fin 9, natToVec 9 l v * linForm (natToVec 7 (lagOrigLin lid v.val)) y) := by
      conv_lhs => unfold linForm
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [embedMul45Lag_coord_z2, mul_add]
    rw [hexp]; refine congrArg ((∑ v : Fin 9, natToVec 9 l v * lagConst lid c1 c2 v) + ·) ?_
    rw [hlin_xor, hlin_xor, hlin_xor, hlin_xor, hlin_ite, hlin_ite, hlin_ite, hlin_ite]
    have hhi : linForm (natToVec 7 (((l >>> 4) &&& 31) <<< 2)) y =
        (if l.testBit 4 then (1 : ZMod 2) else 0) * boolToZ2 (y ⟨2, by omega⟩) +
        ((if l.testBit 5 then (1 : ZMod 2) else 0) * boolToZ2 (y ⟨3, by omega⟩) +
        ((if l.testBit 6 then (1 : ZMod 2) else 0) * boolToZ2 (y ⟨4, by omega⟩) +
        ((if l.testBit 7 then (1 : ZMod 2) else 0) * boolToZ2 (y ⟨5, by omega⟩) +
        (if l.testBit 8 then (1 : ZMod 2) else 0) * boolToZ2 (y ⟨6, by omega⟩)))) := by
      unfold linForm natToVec
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
      have hb : ∀ k : ℕ, k < 7 → ((((l >>> 4) &&& 31) <<< 2)).testBit k =
          if k < 2 then false else l.testBit (k + 2) := by
        intro k hk
        rw [Nat.testBit_shiftLeft]
        by_cases hk2 : k < 2
        · simp [show ¬ 2 ≤ k by omega, hk2]
        · have hge : 2 ≤ k := by omega
          have h31 : (31 : ℕ).testBit (k - 2) = true := by
            have : k - 2 < 5 := by omega
            interval_cases (k - 2) <;> decide
          simp [hge, hk2, Nat.testBit_and, h31, Nat.testBit_shiftRight, show 4 + (k - 2) = k + 2 by omega]
      change (if (((l >>> 4) &&& 31) <<< 2).testBit 0 = true then (1 : ZMod 2) else 0) * boolToZ2 (y ⟨0, by omega⟩) +
        ((if (((l >>> 4) &&& 31) <<< 2).testBit 1 = true then 1 else 0) * boolToZ2 (y ⟨1, by omega⟩) +
        ((if (((l >>> 4) &&& 31) <<< 2).testBit 2 = true then 1 else 0) * boolToZ2 (y ⟨2, by omega⟩) +
        ((if (((l >>> 4) &&& 31) <<< 2).testBit 3 = true then 1 else 0) * boolToZ2 (y ⟨3, by omega⟩) +
        ((if (((l >>> 4) &&& 31) <<< 2).testBit 4 = true then 1 else 0) * boolToZ2 (y ⟨4, by omega⟩) +
        ((if (((l >>> 4) &&& 31) <<< 2).testBit 5 = true then 1 else 0) * boolToZ2 (y ⟨5, by omega⟩) +
        (if (((l >>> 4) &&& 31) <<< 2).testBit 6 = true then 1 else 0) * boolToZ2 (y ⟨6, by omega⟩)))))) = _
      simp only [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
            hb 4 (by omega), hb 5 (by omega), hb 6 (by omega)]
      simp only [Nat.reduceLT, ↓reduceIte, Bool.false_eq_true, zero_mul, zero_add, show ¬ (2 : ℕ) < 2 by omega,
            show ¬ (3 : ℕ) < 2 by omega, show ¬ (4 : ℕ) < 2 by omega, show ¬ (5 : ℕ) < 2 by omega,
            show ¬ (6 : ℕ) < 2 by omega]
    rw [hhi]
    have h9 : ∀ f : Fin 9 → ZMod 2, ∑ v : Fin 9, f v =
        f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
        (f ⟨4, by omega⟩ + (f ⟨5, by omega⟩ + (f ⟨6, by omega⟩ + (f ⟨7, by omega⟩ + f ⟨8, by omega⟩)))) := by
      intro f
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      change f ⟨0, by omega⟩ + (f ⟨1, by omega⟩ + (f ⟨2, by omega⟩ + (f ⟨3, by omega⟩ +
        (f ⟨4, by omega⟩ + (f ⟨5, by omega⟩ + (f ⟨6, by omega⟩ + (f ⟨7, by omega⟩ + f ⟨8, by omega⟩))))))) = _
      simp only [add_assoc]
    rw [h9]
    have hk2 : linForm (natToVec 7 (lagOrigLin lid 4)) y = boolToZ2 (y ⟨2, by omega⟩) :=
      linForm_natToVec_two_pow_45 (d := 7) (k := 2) (by omega) y
    have hk3 : linForm (natToVec 7 (lagOrigLin lid 5)) y = boolToZ2 (y ⟨3, by omega⟩) :=
      linForm_natToVec_two_pow_45 (d := 7) (k := 3) (by omega) y
    have hk4 : linForm (natToVec 7 (lagOrigLin lid 6)) y = boolToZ2 (y ⟨4, by omega⟩) :=
      linForm_natToVec_two_pow_45 (d := 7) (k := 4) (by omega) y
    have hk5 : linForm (natToVec 7 (lagOrigLin lid 7)) y = boolToZ2 (y ⟨5, by omega⟩) :=
      linForm_natToVec_two_pow_45 (d := 7) (k := 5) (by omega) y
    have hk6 : linForm (natToVec 7 (lagOrigLin lid 8)) y = boolToZ2 (y ⟨6, by omega⟩) :=
      linForm_natToVec_two_pow_45 (d := 7) (k := 6) (by omega) y
    have h1l : lagOrigLin lid 1 = 1 := rfl
    have h2l : lagOrigLin lid 2 = 2 := rfl
    rw [hk2, hk3, hk4, hk5, hk6, h1l, h2l]
    rfl
  simp only [pullbackLin_apply, Pi.add_apply, constFun, projMul45Lag]
  rw [hlin_xor, hq, hlin9]
  exact (by decide : ∀ a b d e : ZMod 2, a + (b + d) + e = e + b + (d + a)) _ _ _ _

/-- Raw packed alternating matrices of `polyMulF2Asym 4 5` restricted to `Lag (12 + lid)`
(when `h3 = none`, `d = 7`) or its hyperplane `h3` (when `h3 = some h`, `d = 6`). -/
def rawRestrictedLagAlts (lid : Fin 3) (h3 : Option ℕ) : List Nat :=
  let dSub := match h3 with | none => 7 | some _ => 6
  let origLin : ℕ → ℕ := match h3 with
    | none => fun v => lagOrigLin lid v
    | some h => fun v => hypRestrictLin 7 h (lagOrigLin lid v)
  (List.range 8).map fun r => rawMulAltRowGo 4 5 dSub origLin r 4 0

private theorem lagOrigLin_lt (lid : Fin 3) (v : ℕ) : lagOrigLin lid v < 2 ^ 7 := by
  unfold lagOrigLin
  split <;> (try split) <;> omega

private theorem hypRestrictLin_lt_aux {d h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ d) (l : ℕ) :
    ∀ (m acc : ℕ), m ≤ d → acc < 2 ^ (d - 1) → hypRestrictLinGo d h l m acc < 2 ^ (d - 1)
  | 0, acc, _, hacc => hacc
  | m + 1, acc, hm, hacc => by
      simp only [hypRestrictLinGo]
      apply hypRestrictLin_lt_aux hpos hlt l m _ (by omega)
      split_ifs
      · exact Nat.xor_lt_two_pow hacc (hypOrigLin_lt hpos hlt (by omega))
      · exact hacc

private theorem hypRestrictLin_lt {d h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ d) (l : ℕ) :
    hypRestrictLin d h l < 2 ^ (d - 1) :=
  hypRestrictLin_lt_aux hpos hlt l d 0 le_rfl (Nat.two_pow_pos _)

private theorem hypRestrictLin_linForm {d h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ d) (γ : Bool)
    (l : ℕ) : ∃ c : ZMod 2, ∀ y : Fin (d - 1) → Bool,
      linForm (natToVec d l) (hypEmbed d h γ y) = c + linForm (natToVec (d - 1) (hypRestrictLin d h l)) y := by
  have hgo : ∀ (m acc : ℕ), m ≤ d →
      ∃ c : ZMod 2, ∀ y : Fin (d - 1) → Bool,
        (∑ i : Fin d, if i.val < m then natToVec d l i * boolToZ2 (hypEmbed d h γ y i) else 0) +
          linForm (natToVec (d - 1) acc) y =
        c + linForm (natToVec (d - 1) (hypRestrictLinGo d h l m acc)) y := by
    intro m; induction m with
    | zero => intro acc _; exact ⟨0, fun y => by simp [hypRestrictLinGo]⟩
    | succ m ih =>
        intro acc hm
        let acc' := if l.testBit m then acc ^^^ hypOrigLin d h m else acc
        obtain ⟨c1, hc1⟩ := ih acc' (by omega)
        let cm : ZMod 2 := if l.testBit m then (if m = lsbIdx d h then boolToZ2 γ else 0) else 0
        refine ⟨cm + c1, fun y => ?_⟩
        have hstep := hc1 y
        simp only [hypRestrictLinGo]
        dsimp only [acc'] at hstep
        rw [add_assoc, ← hstep]
        have hsplit : (∑ i : Fin d, if i.val < m + 1 then natToVec d l i * boolToZ2 (hypEmbed d h γ y i) else 0) =
            natToVec d l ⟨m, by omega⟩ * boolToZ2 (hypEmbed d h γ y ⟨m, by omega⟩) +
            (∑ i : Fin d, if i.val < m then natToVec d l i * boolToZ2 (hypEmbed d h γ y i) else 0) := by
          have hsing : natToVec d l ⟨m, by omega⟩ * boolToZ2 (hypEmbed d h γ y ⟨m, by omega⟩) =
              ∑ i : Fin d, if i.val = m then natToVec d l i * boolToZ2 (hypEmbed d h γ y i) else 0 := by
            rw [Finset.sum_eq_single ⟨m, by omega⟩]
            · simp
            · intro i _ hi; have : i.val ≠ m := fun h => hi (Fin.ext h); simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsing, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> first | rfl | omega | simp
        rw [hsplit]
        have hcoord := hypEmbed_coord_z2 hpos hlt γ y ⟨m, by omega⟩
        dsimp only [acc', cm]
        cases htb : l.testBit m
        · simp [natToVec, htb]
        · simp only [natToVec, htb, ↓reduceIte, one_mul]
          rw [hcoord, natToVec_xor]
          have hlin : linForm (natToVec (d - 1) acc + natToVec (d - 1) (hypOrigLin d h m)) y =
              linForm (natToVec (d - 1) acc) y + linForm (natToVec (d - 1) (hypOrigLin d h m)) y := by
            simp [linForm, add_mul, Finset.sum_add_distrib]
          rw [hlin]; ring
  obtain ⟨c, hc⟩ := hgo d 0 le_rfl
  refine ⟨c, fun y => ?_⟩
  have hy := hc y
  simp only [Fin.isLt, ↓reduceIte, natToVec_zero, linForm_zero, Pi.zero_apply, add_zero] at hy
  exact hy

private theorem natToAltMat_rawMulAltRowGo_45 (na nb dSub : ℕ) (hd : dSub ≤ 16)
    (origLin : ℕ → ℕ) (hlin_lt : ∀ v < na + nb, origLin v < 2 ^ dSub) (r : ℕ) :
    ∀ (n acc : ℕ), n ≤ na →
      natToAltMat dSub (rawMulAltRowGo na nb dSub origLin r n acc) =
        natToAltMat dSub acc +
          ∑ i : Fin na, if i.val < n then
            ∑ j : Fin nb, if i.val + j.val = r then
              wedgeMat (natToVec dSub (origLin i.val)) (natToVec dSub (origLin (na + j.val)))
            else 0
          else 0
  | 0, acc, _ => by simp [rawMulAltRowGo]
  | n + 1, acc, hn => by
      simp only [rawMulAltRowGo]
      rw [natToAltMat_rawMulAltRowGo_45 na nb dSub hd origLin hlin_lt r n _ (by omega)]
      have hsplit : (∑ i : Fin na, if i.val < n + 1 then
            ∑ j : Fin nb, if i.val + j.val = r then
              wedgeMat (natToVec dSub (origLin i.val)) (natToVec dSub (origLin (na + j.val)))
            else 0
          else 0) =
          (∑ j : Fin nb, if n + j.val = r then
              wedgeMat (natToVec dSub (origLin n)) (natToVec dSub (origLin (na + j.val)))
            else 0) +
          (∑ i : Fin na, if i.val < n then
            ∑ j : Fin nb, if i.val + j.val = r then
              wedgeMat (natToVec dSub (origLin i.val)) (natToVec dSub (origLin (na + j.val)))
            else 0
          else 0) := by
        have hsing : (∑ j : Fin nb, if n + j.val = r then
              wedgeMat (natToVec dSub (origLin n)) (natToVec dSub (origLin (na + j.val))) else 0) =
            ∑ i : Fin na, if i.val = n then
              ∑ j : Fin nb, if i.val + j.val = r then
                wedgeMat (natToVec dSub (origLin i.val)) (natToVec dSub (origLin (na + j.val))) else 0
            else 0 := by
          rw [Finset.sum_eq_single (⟨n, by omega⟩ : Fin na)]
          · simp
          · intro i _ hi; have : i.val ≠ n := fun h => hi (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsing, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> first | rfl | omega | simp
      rw [hsplit]
      by_cases hcond : n ≤ r ∧ r - n < nb
      · have hcb : (n ≤ r && r - n < nb) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hcond
        simp only [hcb, ↓reduceIte]
        rw [natToAltMat_xor, natToAltMat_wedgePacked hd (hlin_lt n (by omega)) (hlin_lt (na + (r - n)) (by omega))]
        have hjsum : (∑ j : Fin nb, if n + j.val = r then
            wedgeMat (natToVec dSub (origLin n)) (natToVec dSub (origLin (na + j.val)))
          else 0) = wedgeMat (natToVec dSub (origLin n)) (natToVec dSub (origLin (na + (r - n)))) := by
          rw [Finset.sum_eq_single ⟨r - n, hcond.2⟩]
          · simp [show n + (r - n) = r by omega]
          · intro j _ hj; have : n + j.val ≠ r := fun h => hj (Fin.ext (by dsimp; omega)); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hjsum, add_assoc]
      · have hcb : (n ≤ r && r - n < nb) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [hcb, Bool.false_eq_true, ↓reduceIte]
        have hjsum : (∑ j : Fin nb, if n + j.val = r then
            wedgeMat (natToVec dSub (origLin n)) (natToVec dSub (origLin (na + j.val)))
          else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have : n + j.val ≠ r := by omega
          simp [this]
        rw [hjsum, zero_add]

private theorem altMat_polyMulF2Asym_affine_comp_45 {na nb dSub : ℕ} (hd : dSub ≤ 16)
    (φ : (Fin dSub → Bool) → (Fin (na + nb) → Bool))
    (cVec : Fin (na + nb) → ZMod 2) (origLin : ℕ → ℕ)
    (hlin_lt : ∀ v < na + nb, origLin v < 2 ^ dSub)
    (hφ_eq : ∀ (y : Fin dSub → Bool) (v : Fin (na + nb)),
      boolToZ2 (φ y v) = cVec v + linForm (natToVec dSub (origLin v.val)) y)
    (r : Fin (na + nb - 1)) :
    altMat (boolFunToZ2 (fun y => polyMulF2Asym na nb (φ y) r)) =
      natToAltMat dSub (rawMulAltRowGo na nb dSub origLin r.val na 0) := by
  have hfun : boolFunToZ2 (fun y => polyMulF2Asym na nb (φ y) r) =
      ∑ i : Fin na, ∑ j : Fin nb,
        if i.val + j.val = r.val then
          (constFun (cVec (Fin.castAdd nb i)) + linForm (natToVec dSub (origLin i.val))) *
          (constFun (cVec (Fin.natAdd na j)) + linForm (natToVec dSub (origLin (na + j.val))))
        else 0 := by
    funext y
    simp only [boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [Pi.mul_apply, Pi.add_apply, constFun]
      rw [hφ_eq y (Fin.castAdd nb i), hφ_eq y (Fin.natAdd na j)]; rfl
    · rfl
  rw [hfun, altMat_sum]
  have h1 : (∑ i : Fin na, altMat (∑ j : Fin nb,
      if i.val + j.val = r.val then
        (constFun (cVec (Fin.castAdd nb i)) + linForm (natToVec dSub (origLin i.val))) *
        (constFun (cVec (Fin.natAdd na j)) + linForm (natToVec dSub (origLin (na + j.val))))
      else 0)) =
      ∑ i : Fin na, ∑ j : Fin nb,
        if i.val + j.val = r.val then
          wedgeMat (natToVec dSub (origLin i.val)) (natToVec dSub (origLin (na + j.val)))
        else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [altMat_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · have hexp :
          (constFun (cVec (Fin.castAdd nb i)) + linForm (natToVec dSub (origLin i.val))) *
          (constFun (cVec (Fin.natAdd na j)) + linForm (natToVec dSub (origLin (na + j.val)))) =
          (constFun (cVec (Fin.castAdd nb i) * cVec (Fin.natAdd na j)) +
           cVec (Fin.castAdd nb i) • linForm (natToVec dSub (origLin (na + j.val))) +
           cVec (Fin.natAdd na j) • linForm (natToVec dSub (origLin i.val))) +
          linForm (natToVec dSub (origLin i.val)) * linForm (natToVec dSub (origLin (na + j.val))) := by
        funext y; simp [constFun]; ring
      rw [hexp, altMat_add, altMat_eq_zero_of_affine, zero_add, altMat_linForm_mul_linForm]
      exact Submodule.add_mem _ (Submodule.add_mem _ (constFun_mem_affineSubspace _)
        (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
        (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))
    · exact altMat_eq_zero_of_affine (Submodule.zero_mem _)
  rw [h1]
  have hraw := natToAltMat_rawMulAltRowGo_45 na nb dSub hd origLin hlin_lt r.val na 0 le_rfl
  have hz : natToAltMat dSub 0 = 0 := by ext a b; simp [natToAltMat, matBit]
  simpa [hz] using hraw.symm

theorem altMat_polyMulF2Asym_lag (lid : Fin 3) (c1 c2 : Bool) (r : Fin 8) :
    altMat (boolFunToZ2 (fun y => polyMulF2Asym 4 5 (embedMul45Lag lid c1 c2 y) r)) =
      natToAltMat 7 ((rawRestrictedLagAlts lid none)[r.val]'(by simp [rawRestrictedLagAlts])) := by
  have h := altMat_polyMulF2Asym_affine_comp_45 (na := 4) (nb := 5) (dSub := 7) (by omega)
    (embedMul45Lag lid c1 c2) (lagConst lid c1 c2) (lagOrigLin lid)
    (fun v _ => lagOrigLin_lt lid v) (embedMul45Lag_coord_z2 lid c1 c2) r
  simpa [rawRestrictedLagAlts] using h

theorem altMat_polyMulF2Asym_lag_hypEmbed (lid : Fin 3) (c1 c2 γ : Bool)
    {h3 : ℕ} (hpos : 0 < h3) (hlt : h3 < 2 ^ 7) (r : Fin 8) :
    altMat (boolFunToZ2 (fun y => polyMulF2Asym 4 5 (embedMul45Lag lid c1 c2 (hypEmbed 7 h3 γ y)) r)) =
      natToAltMat 6 ((rawRestrictedLagAlts lid (some h3))[r.val]'(by simp [rawRestrictedLagAlts])) := by
  have hc : ∀ v : Fin 9, ∃ cV : ZMod 2, ∀ y : Fin 6 → Bool,
      boolToZ2 (embedMul45Lag lid c1 c2 (hypEmbed 7 h3 γ y) v) =
        cV + linForm (natToVec 6 (hypRestrictLin 7 h3 (lagOrigLin lid v.val))) y := by
    intro v
    obtain ⟨cL, hcL⟩ := hypRestrictLin_linForm hpos hlt γ (lagOrigLin lid v.val)
    refine ⟨lagConst lid c1 c2 v + cL, fun y => ?_⟩
    rw [embedMul45Lag_coord_z2, hcL y]; ring
  choose cVec hcVec using hc
  have h := altMat_polyMulF2Asym_affine_comp_45 (na := 4) (nb := 5) (dSub := 6) (by omega)
    (fun y => embedMul45Lag lid c1 c2 (hypEmbed 7 h3 γ y)) cVec
    (fun v => hypRestrictLin 7 h3 (lagOrigLin lid v))
    (fun v _ => hypRestrictLin_lt hpos hlt (lagOrigLin lid v)) (fun y v => hcVec v y) r
  simpa [rawRestrictedLagAlts] using h

def checkRestrictedLagMatchT1 (lid : Fin 3) (h3 : Option ℕ) (c : Tier1Cert)
    (basisCoords outCoords : List Nat) : Bool :=
  let dSub := match h3 with | none => 7 | some _ => 6
  let rawAlts := rawRestrictedLagAlts lid h3
  c.d == dSub &&
  basisCoords.length == c.basisS.length &&
  (c.basisS.zip basisCoords).all (fun (S, m) => xorList rawAlts m 0 == S) &&
  outCoords.length == rawAlts.length &&
  (rawAlts.zip outCoords).all (fun (R, m) => xorList c.basisS m 0 == R)

private theorem polyMulF2Asym_mem_polySubspace_two_45 {na nb dSub : ℕ}
    {φ : (Fin dSub → Bool) → (Fin (na + nb) → Bool)} (hφ : IsAffineMap φ)
    (r : Fin (na + nb - 1)) :
    boolFunToZ2 (fun y => polyMulF2Asym na nb (φ y) r) ∈ polySubspace dSub 2 := by
  have heq : boolFunToZ2 (fun y => polyMulF2Asym na nb (φ y) r) =
      ∑ i : Fin na, ∑ j : Fin nb,
        if i.val + j.val = r.val then
          (fun y => boolToZ2 (φ y (Fin.castAdd nb i))) * (fun y => boolToZ2 (φ y (Fin.natAdd na j)))
        else 0 := by
    funext y
    simp only [boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  rw [heq]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  split_ifs
  · have h1 : (fun y => boolToZ2 (φ y (Fin.castAdd nb i))) ∈ polySubspace dSub 1 := by
      rw [polySubspace_one_eq_affineSubspace]; exact hφ _
    have h2 : (fun y => boolToZ2 (φ y (Fin.natAdd na j))) ∈ polySubspace dSub 1 := by
      rw [polySubspace_one_eq_affineSubspace]; exact hφ _
    exact polySubspace_mul_mem h1 h2
  · exact Submodule.zero_mem _

private theorem ambientSubspace_eq_of_altMat_match_45 {d r₁ : ℕ}
    (basisS : List Nat) (F : (Fin d → Bool) → Fin r₁ → Bool)
    (hF_p2 : ∀ r : Fin r₁, boolFunToZ2 (fun y => F y r) ∈ polySubspace d 2)
    (rawAlts : List Nat) (hraw_len : rawAlts.length = r₁)
    (hF_alt : ∀ r : Fin r₁, altMat (boolFunToZ2 (fun y => F y r)) =
      natToAltMat d (rawAlts[r.val]'(by omega)))
    (basisCoords outCoords : List Nat)
    (hbc_len : basisCoords.length = basisS.length)
    (hbc_ok : (basisS.zip basisCoords).all (fun (S, m) => xorList rawAlts m 0 == S) = true)
    (hoc_len : outCoords.length = rawAlts.length)
    (hoc_ok : (rawAlts.zip outCoords).all (fun (R, m) => xorList basisS m 0 == R) = true) :
    (affineSubspace d ⊔ Submodule.span (ZMod 2)
      (Set.range fun j : Fin basisS.length => quadFunOfAlt (natToAltMat d basisS[j.val]))) =
      ambientSubspace F := by
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    let S := basisS[j.val]
    let m := basisCoords[j.val]'(by omega)
    have hpair : (S, m) ∈ basisS.zip basisCoords :=
      List.mem_iff_getElem.mpr ⟨j.val, by simp [hbc_len], by simp [S, m]⟩
    have hSeq : xorList rawAlts m 0 = S :=
      beq_iff_eq.mp (List.all_eq_true.mp hbc_ok (S, m) hpair)
    let g : F2Fun d := ∑ r : Fin r₁, if m.testBit r.val then boolFunToZ2 (fun y => F y r) else 0
    have hgA : g ∈ ambientSubspace F := Submodule.sum_mem _ fun r _ => by
      split_ifs
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨r, rfl⟩)
      · exact Submodule.zero_mem _
    have hgP2 : g ∈ polySubspace d 2 := Submodule.sum_mem _ fun r _ => by
      split_ifs
      · exact hF_p2 r
      · exact Submodule.zero_mem _
    have hgAlt : altMat g = natToAltMat d S := by
      rw [← hSeq, natToAltMat_xorList]
      dsimp only [g]
      rw [altMat_sum]
      refine Finset.sum_equiv (finCongr hraw_len.symm) (fun _ => by simp) fun r _ => ?_
      change altMat (if m.testBit r.val = true then boolFunToZ2 (fun y => F y r) else 0) =
        (if m.testBit r.val = true then (1 : ZMod 2) else 0) • natToAltMat d (rawAlts[r.val]'(by omega))
      by_cases hbit : m.testBit r.val = true
      · simp only [hbit, ↓reduceIte, one_smul]; exact hF_alt r
      · have hbf : m.testBit r.val = false := Bool.eq_false_iff.mpr hbit
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, zero_smul]
        exact altMat_eq_zero_of_affine (Submodule.zero_mem _)
    obtain ⟨aff, haff, hgeq⟩ := eq_quadFunOfAlt_add_affine hgP2
    rw [hgAlt] at hgeq
    have hqeq : quadFunOfAlt (natToAltMat d S) = g + aff := by
      rw [hgeq, add_assoc, f2fun_add_self, add_zero]
    change quadFunOfAlt (natToAltMat d S) ∈ ambientSubspace F
    rw [hqeq]
    exact Submodule.add_mem _ hgA (Submodule.mem_sup_left haff)
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    let R := rawAlts[r.val]'(by omega)
    let m := outCoords[r.val]'(by omega)
    have hpair : (R, m) ∈ rawAlts.zip outCoords :=
      List.mem_iff_getElem.mpr ⟨r.val, by simp [hoc_len, hraw_len], by simp [R, m]⟩
    have hReq : xorList basisS m 0 = R :=
      beq_iff_eq.mp (List.all_eq_true.mp hoc_ok (R, m) hpair)
    obtain ⟨aff, haff, hfeq⟩ := eq_quadFunOfAlt_add_affine (hF_p2 r)
    rw [hF_alt r] at hfeq
    change boolFunToZ2 (fun y => F y r) = quadFunOfAlt (natToAltMat d R) + aff at hfeq
    rw [← hReq] at hfeq
    dsimp only; rw [hfeq]
    exact Submodule.add_mem _ (Submodule.mem_sup_right (quadFunOfAlt_xorList_mem_span basisS m))
      (Submodule.mem_sup_left haff)

private theorem oneSlackSealed_cast_45 {d₁ d₂ : ℕ} (h : d₁ = d₂) {A : Submodule (ZMod 2) (F2Fun d₁)}
    (hS : OneSlackSealed A) : OneSlackSealed (h ▸ A) := by
  subst h; exact hS

theorem oneSlackSealed_lag_of_tier1Cert (lid : Fin 3) (c : Tier1Cert)
    (basisCoords outCoords : List Nat)
    (hchk : checkTier1Cert c = true)
    (hmatch : checkRestrictedLagMatchT1 lid none c basisCoords outCoords = true) :
    ∀ c1 c2 : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym 4 5 (embedMul45Lag lid c1 c2 y))) := by
  intro c1 c2
  have hseal := oneSlackSealed_of_tier1Cert c hchk
  unfold checkRestrictedLagMatchT1 at hmatch
  dsimp only at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨⟨hD, hbc_len⟩, hbc_ok⟩, hoc_len⟩, hoc_ok⟩
  cases c with
  | mk cd cr1 cbasisS crk2 chas cqp cqt cm4 cm6 ccase1 cqf ctf cql ct3 ck0p ck0d ck0f ck0fc ck0w cqpe cpw cal crk4 =>
  dsimp only at hD hseal hbc_len hbc_ok hoc_len hoc_ok
  subst hD
  have heq : certAmbientSubspace ⟨7, cr1, cbasisS, crk2, chas, cqp, cqt, cm4, cm6, ccase1, cqf, ctf, cql, ct3, ck0p, ck0d, ck0f, ck0fc, ck0w, cqpe, cpw, cal, crk4⟩ =
      ambientSubspace (fun y => polyMulF2Asym 4 5 (embedMul45Lag lid c1 c2 y)) :=
    ambientSubspace_eq_of_altMat_match_45 cbasisS
      (fun y => polyMulF2Asym 4 5 (embedMul45Lag lid c1 c2 y))
      (fun r => polyMulF2Asym_mem_polySubspace_two_45 (embedMul45Lag_isAffineMap lid c1 c2) r)
      (rawRestrictedLagAlts lid none) (by simp [rawRestrictedLagAlts])
      (fun r => altMat_polyMulF2Asym_lag lid c1 c2 r) basisCoords outCoords
      hbc_len hbc_ok hoc_len hoc_ok
  exact heq ▸ hseal

/-! ### 1.3 Explicit `12`-AND Upper Bound for `Mul_{4,5}` (`MC(Mul_{4,5}) ≤ 12`) -/

def mul45GateU (g : Fin 12) : ℕ :=
  match g.val with
  | 0 => 10 | 1 => 3 | 2 => 5 | 3 => 11 | 4 => 8 | 5 => 14
  | 6 => 1 | 7 => 7 | 8 => 4 | 9 => 2 | 10 => 12 | _ => 8

def mul45GateV (g : Fin 12) : ℕ :=
  match g.val with
  | 0 => 19 | 1 => 2 | 2 => 13 | 3 => 25 | 4 => 31 | 5 => 6
  | 6 => 1 | 7 => 31 | 8 => 24 | 9 => 3 | 10 => 8 | _ => 15

def mul45OutGates (r : Fin 8) : List (Fin 12) :=
  match r.val with
  | 0 => [⟨6, by omega⟩]
  | 1 => [⟨1, by omega⟩, ⟨9, by omega⟩]
  | 2 => [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩]
  | 3 => [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨11, by omega⟩]
  | 4 => [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩]
  | 5 => [⟨0, by omega⟩, ⟨4, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩]
  | 6 => [⟨8, by omega⟩, ⟨10, by omega⟩]
  | _ => [⟨4, by omega⟩, ⟨11, by omega⟩]

/-- **Explicit `12`-AND Upper Bound for `Mul_{4,5}` (`MC(Mul_{4,5}) ≤ 12`).** -/
theorem polyMulF2Asym_4_5_mc_le_12 :
    ∃ C : MCCircuit 9 8, C.mcSize ≤ 12 ∧ ∀ x, C.eval x = polyMulF2Asym 4 5 x :=
  polyMulF2Asym_mc_upper_of_bilinear 4 5 12 mul45GateU mul45GateV mul45OutGates
    (by decide +kernel) (by decide +kernel)

/-! ## Section 2: Generalized Pure-Kernel Profile Certificate (`GenProfileCert`) Structures & Checker -/

/-- All canonical `2`-planes `(a, b)` in `𝔽₂^k` with `0 < a < b < (a ^^^ b) < 2^k`. -/
def canonicalPlanePairsK (k : Nat) : List (Nat × Nat) :=
  let lim := 1 <<< k
  (List.range lim).flatMap fun a =>
    (List.range lim).filterMap fun b =>
      if 0 < a && a < b && b < (a ^^^ b) && (a ^^^ b) < lim then some (a, b) else none

/-- Check that `deg_4(S1, S2) = 0` across all ordered 4-tuples `a < b < c < e < d`. -/
def checkDeg4Zero (d S1 S2 : Nat) : Bool :=
  (List.range d).all fun a =>
    (List.range d).all fun b =>
      !(a < b) ||
      (List.range d).all fun c =>
        !(b < c) ||
        (List.range d).all fun e =>
          !(c < e) || !deg4Packed S1 S2 a b c e

/-- Check inconsistency of a multi-block degree-3 affine linear system `A x = rhsFn` via a linear combination `tris`. -/
def checkD3Incons (d : Nat) (Ss : List Nat) (rhsFn : Nat → Bool) (tris : List Nat) : Bool :=
  tris.all (tripleOrdered d) &&
  tris.foldl (fun acc tri => acc ^^^ packD3Row d Ss tri) 0 == 0 &&
  tris.foldl (fun acc tri => xor acc (rhsFn tri)) false == true

/-! ### 2.1 Exact 64-Bit Truth-Table Primitives (`d = 6`, for `Lag 12 h₃ = 71`) -/

def popOddGo : Nat → Nat → Bool → Bool
  | 0, _, acc => acc
  | n + 1, x, acc => popOddGo n x (xor acc (x.testBit n))

def popOdd64 (x : Nat) : Bool := popOddGo 64 x false

def bitMask6Go (k : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | x + 1, acc => bitMask6Go k x (if x.testBit k then acc ||| (1 <<< x) else acc)

/-- Affine basis 64-bit truth tables on `𝔽₂⁶`: `0 ↦ 1`, `k + 1 ↦ x_k` (`k = 0..5`). -/
def affTT6 (k : Nat) : Nat :=
  match k with
  | 0 => (1 <<< 64) - 1
  | k' + 1 => bitMask6Go k' 64 0

def linTT6Go (l : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => linTT6Go l k (if l.testBit k then acc ^^^ affTT6 (k + 1) else acc)

/-- 64-bit truth table of `linForm (natToVec 6 l) + constFun (boolToZ2 c)`. -/
def linTT6 (l : Nat) (c : Bool) : Nat :=
  linTT6Go l 6 (if c then affTT6 0 else 0)

def quadTT6GoJ (S i : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | j + 1, acc =>
      quadTT6GoJ S i j (if i < j && matBit S i j then acc ^^^ (affTT6 (i + 1) &&& affTT6 (j + 1)) else acc)

def quadTT6GoI (S : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc => quadTT6GoI S i (quadTT6GoJ S i 6 acc)

/-- 64-bit truth table of `quadFunOfAlt (natToAltMat 6 S)`. -/
def quadTT6 (S : Nat) : Nat := quadTT6GoI S 6 0

/-! ### 2.2 Generalized Certificate Data Structures -/

/-- Type-F witness for a Cubic Tier-2 profile (direct `(α, β)` rank-2 factorization). -/
inductive GenCubicTFWit where
  | deg4 (wits : List (List Nat))
  | hk (α β : Nat) (sel : List (Nat × Nat)) (ker pivs dual frees fcombs wits : List Nat)

/-- Type-F witness for a Plane profile (supports pure `deg_4`, `hkPlane`, and v3 homogeneous `hkPlaneDeg3`). -/
inductive GenPlaneTFWit where
  | deg4 (wits : List (List Nat))
  | hkPlane (α β side quad : Nat)
  | hkPlaneDeg3 (α β part0 : Nat) (sel : List (Nat × Nat)) (ker pivs dual frees fcombs wits : List Nat)

/-- Type-F witness for a fixed-`l₁` (Tier-3 or Tier-4 ANF) cubic profile. -/
inductive FixedL1TFWit where
  | deg4 (wits : List (List Nat))
  | hkL1 (α β side tri : Nat)

/-- Branch-1 Type-L witness for a fixed-`l₁` (Tier-3 / Tier-4) cubic profile (`qB ∈ Q_trap \ {0}`). -/
inductive FixedL1B1 where
  | incons (qBIdx : Nat) (tris : List Nat)
  | sols (qBIdx part : Nat) (tris ker pivs dual frees fcombs wits : List Nat)
      (solWits : List (Nat × ResidueWit))

/-- Branch-2 Type-L witness for a fixed-`l₁` (Tier-3 / Tier-4) cubic profile (`deg_4(q3, q4) = 0`). -/
inductive FixedL1B2 where
  | incons (q3 q4 : Nat) (tris : List Nat)
  | sols (q3 q4 part : Nat) (tris ker pivs dual frees fcombs wits : List Nat)
      (solWits : List (Nat × ResidueWit))

/-- Exact 64-bit truth-table Type-F witness for one `(c_α, c_β)` shift on `d = 6`. -/
inductive TT6CaseWit where
  | incons (M : Nat)
  | dual (Ms : List Nat)

/-- Exact 64-bit truth-table Type-F witness for one nonzero `qy ∈ Q_trap` on `d = 6`. -/
inductive TT6ZWit where
  | deg4 (wits : List (List Nat))
  | rk2TT6 (α β : Nat) (cases : List TT6CaseWit)

/-- Type-F specification for a Tier-4 `(l₁, l₂)` coset. -/
inductive SplitL2TFSpec where
  | anf (tfWits : List FixedL1TFWit)
  | tt6 (zWits : List TT6ZWit)

/-- Tier-4 concrete-`g` entry for one canonical `l₂ ≤ (l₂ ^^^ l₁)`. -/
structure GenL2Entry where
  l2 : Nat
  qprime : List Nat
  qtDual : List Nat
  tfSpec : SplitL2TFSpec
  b1Wits : List FixedL1B1
  quadsNz : List Nat
  b2Wits : List FixedL1B2

/-- Tier-3 (`fixedL1`) vs Tier-4 (`splitL2`) specification for one nonzero `l₁ ∉ ker(deg₃(q₂ ·))`. -/
inductive GenL1Spec where
  | fixedL1 (qprime qtDual : List Nat) (tfWits : List FixedL1TFWit)
      (b1Wits : List FixedL1B1) (quadsNz : List Nat) (b2Wits : List FixedL1B2)
  | splitL2 (l2Entries : List GenL2Entry)

structure GenL1Entry where
  l1 : Nat
  spec : GenL1Spec

/-- Tier-2 cubic profile certificate (identical to `CubicProfCert` but with `GenCubicTFWit`). -/
structure GenCubicT2 where
  qprime : List Nat
  qtDual : List Nat
  tfWits : List GenCubicTFWit
  k2Tris : List Nat
  k2Ker : List Nat
  k2Pivs : List Nat
  k2Dual : List Nat
  k2Frees : List Nat
  k2Fcombs : List Nat
  k2Wits : List Nat
  sameWits : List SameK2Entry
  b1Other : List CubicB1Entry
  quadsNz : List Nat
  b2a : List CubicB2aEntry
  b2b : List CubicB2bEntry

inductive GenCubicSpec where
  | tier2 (cp : GenCubicT2)
  | tier3 (l1Entries : List GenL1Entry)

structure GenCubicProf where
  idx : Nat
  spec : GenCubicSpec

/-- Branch 1a (`q4 ∈ {q1, q2, q1 ^^^ q2}`) unified `2d`-var `pf4TT` witness for a `deg_4 = 0` 2-plane. -/
structure PlaneB4InSetA where
  part : Nat
  tris : List Nat
  ker : List Nat
  pivs : List Nat
  dual : List Nat
  frees : List Nat
  fcombs : List Nat
  wits : List Nat
  solWits : List (Nat × List Nat)

/-- Branch 1b (`q4 ∉ {q1, q2, q1 ^^^ q2}`) witness for a `deg_4 = 0` 2-plane. -/
inductive PlaneB4OutSetA where
  | incons (q4Idx : Nat) (tris : List Nat)
  | sols (q4Idx part : Nat) (tris ker pivs dual frees fcombs wits : List Nat)
      (solWits : List (Nat × ResidueWit))

/-- Disjoint equal-`deg_4` plane witness `(q3, q4)` disjoint from `{q1, q2, q1 ^^^ q2}`. -/
inductive PlaneB4Disjoint where
  | incons (q3 q4 : Nat) (tris : List Nat)
  | sols (q3 q4 part : Nat) (tris ker pivs dual frees fcombs wits : List Nat)
      (solWits : List (Nat × ResidueWit))

/-- Degree-4 branch specification for a 2-plane profile `(i1, i2)`. -/
inductive PlaneD4Spec where
  | nz (quadsSep : List Nat)
  | zero (quadsNz : List Nat) (b4InSetA : PlaneB4InSetA) (b4OutSetA : List PlaneB4OutSetA)

/-- Complete generalized 2-plane profile certificate `(i1, i2)`. -/
structure GenPlaneProf where
  i1 : Nat
  i2 : Nat
  qprime : List Nat
  qtDual : List Nat
  tfWits : List GenPlaneTFWit
  d4Spec : PlaneD4Spec
  b4Same : PlaneB4Same
  b4Inter1 : List PlaneB4Inter1
  b4Disjoint : List PlaneB4Disjoint

/-! ### 2.2.1 Zero-Loop 128-Bit SWAR Kernel Primitives (`d ≤ 8`) -/

def rep16Const : Nat → Nat
  | 0 => 0
  | 1 => 0x0001
  | 2 => 0x00010001
  | 3 => 0x000100010001
  | 4 => 0x0001000100010001
  | 5 => 0x00010001000100010001
  | 6 => 0x000100010001000100010001
  | 7 => 0x0001000100010001000100010001
  | 8 => 0x00010001000100010001000100010001
  | _ => 0

def upperMaskConst : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0x0002
  | 3 => 0x00040006
  | 4 => 0x0008000c000e
  | 5 => 0x00100018001c001e
  | 6 => 0x0000002000300038003c003e
  | 7 => 0x00000040006000700078007c007e
  | 8 => 0x0000008000c000e000f000f800fc00fe
  | _ => 0

def diagMaskConst : Nat → Nat
  | 0 => 0
  | 1 => 0x0001
  | 2 => 0x00020001
  | 3 => 0x000400020001
  | 4 => 0x0008000400020001
  | 5 => 0x00100008000400020001
  | 6 => 0x002000100008000400020001
  | 7 => 0x0040002000100008000400020001
  | 8 => 0x00800040002000100008000400020001
  | _ => 0

def boxMaskConst : Nat → Nat
  | 0 => 0
  | 1 => 0x0001
  | 2 => 0x00030003
  | 3 => 0x000700070007
  | 4 => 0x000f000f000f000f
  | 5 => 0x001f001f001f001f001f
  | 6 => 0x003f003f003f003f003f003f
  | 7 => 0x007f007f007f007f007f007f007f
  | 8 => 0x00ff00ff00ff00ff00ff00ff00ff00ff
  | _ => 0

def diagMul15 : Nat := 0x00000200040008001000200040008001

def parity128 (x : Nat) : Bool :=
  let x := x ^^^ (x >>> 64)
  let x := x ^^^ (x >>> 32)
  let x := x ^^^ (x >>> 16)
  let x := x ^^^ (x >>> 8)
  let x := x ^^^ (x >>> 4)
  let x := x ^^^ (x >>> 2)
  let x := x ^^^ (x >>> 1)
  (x &&& 1) == 1

def altInnerFast (d M S : Nat) : Bool :=
  parity128 (M &&& S &&& upperMaskConst d)

def checkMatMulVecZeroFast (d M w : Nat) : Bool :=
  let r := rep16Const d
  let w' := w &&& ((1 <<< d) - 1)
  let x := M &&& (w' * r)
  let x := x ^^^ (x >>> 4)
  let x := x ^^^ (x >>> 2)
  let x := x ^^^ (x >>> 1)
  (x &&& r) == 0

def transpose8 (x : Nat) : Nat :=
  let t1 := (x ^^^ (x >>> 15)) &&& 0x000000aa000000aa000000aa000000aa
  let x := x ^^^ t1 ^^^ (t1 <<< 15)
  let t2 := (x ^^^ (x >>> 30)) &&& 0x0000000000cc00cc0000000000cc00cc
  let x := x ^^^ t2 ^^^ (t2 <<< 30)
  let t3 := (x ^^^ (x >>> 60)) &&& 0x000000000000000000f000f000f000f0
  x ^^^ t3 ^^^ (t3 <<< 60)

def isPackedAltMatFast (d M : Nat) : Bool :=
  let B := M &&& boxMaskConst d
  (B &&& diagMaskConst d) == 0 && B == transpose8 B

def d2QuadMulLinSWAR (d S w : Nat) : Nat :=
  let r := rep16Const d
  let maskD := (1 <<< d) - 1
  let w' := w &&& maskD
  S &&& ((((w' * diagMul15) &&& r) * maskD) ^^^ (w' * r))

def wedgePackedSWAR (d u v : Nat) : Nat :=
  let r := rep16Const d
  let maskD := (1 <<< d) - 1
  let u' := u &&& maskD
  let v' := v &&& maskD
  (((u' * diagMul15) &&& r) * v') ^^^ (((v' * diagMul15) &&& r) * u')

private def xorBitSum (n x : ℕ) : ZMod 2 :=
  ∑ k : Fin n, if x.testBit k.val then 1 else 0

private theorem xorBitSum_double (n x : ℕ) :
    xorBitSum (2 * n) x = xorBitSum n (x ^^^ (x >>> n)) := by
  unfold xorBitSum
  have h2 : 2 * n = n + n := by omega
  rw [h2, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Fin.val_castAdd, Fin.val_natAdd, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm n k.val]
  exact (by decide : ∀ a b : Bool,
    (if a = true then (1 : ZMod 2) else 0) + (if b = true then 1 else 0) =
    if (a ^^ b) = true then 1 else 0) (x.testBit k.val) (x.testBit (k.val + n))

private theorem parity128_z2 (x : ℕ) :
    (if parity128 x then (1 : ZMod 2) else 0) = xorBitSum 128 x := by
  unfold parity128
  let x1 := x ^^^ (x >>> 64)
  let x2 := x1 ^^^ (x1 >>> 32)
  let x3 := x2 ^^^ (x2 >>> 16)
  let x4 := x3 ^^^ (x3 >>> 8)
  let x5 := x4 ^^^ (x4 >>> 4)
  let x6 := x5 ^^^ (x5 >>> 2)
  let x7 := x6 ^^^ (x6 >>> 1)
  have h128 : xorBitSum 128 x = xorBitSum 1 x7 :=
    calc xorBitSum 128 x = xorBitSum 64 x1 := xorBitSum_double 64 x
      _ = xorBitSum 32 x2 := xorBitSum_double 32 x1
      _ = xorBitSum 16 x3 := xorBitSum_double 16 x2
      _ = xorBitSum 8 x4 := xorBitSum_double 8 x3
      _ = xorBitSum 4 x5 := xorBitSum_double 4 x4
      _ = xorBitSum 2 x6 := xorBitSum_double 2 x5
      _ = xorBitSum 1 x7 := xorBitSum_double 1 x6
  change (if (x7 &&& 1 == 1) = true then (1 : ZMod 2) else 0) = xorBitSum 128 x
  rw [h128]
  unfold xorBitSum
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, Nat.testBit_zero, Nat.and_one_is_mod]
  cases Nat.mod_two_eq_zero_or_one x7 with
  | inl h => simp [h]
  | inr h => simp [h]

private theorem upperMaskConst_testBit :
    ((List.range 9).all fun d =>
      (List.range 128).all fun k =>
        (upperMaskConst d).testBit k == (decide (k / 16 < k % 16) && decide (k % 16 < d))) = true := by
  decide +kernel

theorem altInnerFast_eq_altInner {d : ℕ} (hd8 : d ≤ 8) (M S : ℕ) :
    altInnerFast d M S = altInner d M S := by
  suffices h : (if altInnerFast d M S then (1 : ZMod 2) else 0) =
               (if altInner d M S then (1 : ZMod 2) else 0) by
    cases ha : altInnerFast d M S <;> cases hb : altInner d M S <;> simp_all
  rw [altInner_z2, altInnerFast, parity128_z2, xorBitSum]
  have h128 : (∑ k : Fin 128, if (M &&& S &&& upperMaskConst d).testBit k.val then (1 : ZMod 2) else 0) =
      ∑ a : Fin 8, ∑ b : Fin 16, if (M &&& S &&& upperMaskConst d).testBit (a.val * 16 + b.val) then (1 : ZMod 2) else 0 := by
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_equiv (Equiv.symm (finProdFinEquiv (m := 8) (n := 16))) (fun _ => by simp) fun k _ => ?_
    have hdiv : k.val / 16 * 16 + k.val % 16 = k.val := by omega
    simp [finProdFinEquiv, hdiv]
  rw [h128]
  have htb : ∀ (a : Fin 8) (b : Fin 16),
      (upperMaskConst d).testBit (a.val * 16 + b.val) = (decide (a.val < b.val) && decide (b.val < d)) := by
    intro a b
    have hk : a.val * 16 + b.val < 128 := by omega
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp upperMaskConst_testBit d (List.mem_range.mpr (by omega)))
      (a.val * 16 + b.val) (List.mem_range.mpr hk)
    have hd1 : (a.val * 16 + b.val) / 16 = a.val := by omega
    have hm1 : (a.val * 16 + b.val) % 16 = b.val := by omega
    simpa [hd1, hm1] using beq_iff_eq.mp h1
  have hsplit : (∑ a : Fin 8, ∑ b : Fin 16, if (M &&& S &&& upperMaskConst d).testBit (a.val * 16 + b.val) then (1 : ZMod 2) else 0) =
      ∑ a : Fin 8, if ha : a.val < d then
        ∑ b : Fin 16, if hb : b.val < d then
          if a.val < b.val then natToAltMat d M ⟨a.val, ha⟩ ⟨b.val, hb⟩ * natToAltMat d S ⟨a.val, ha⟩ ⟨b.val, hb⟩
          else 0
        else 0
      else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases had : a.val < d
    · simp only [had, ↓reduceDIte]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Nat.testBit_and, Nat.testBit_and, htb a b]
      by_cases hbd : b.val < d
      · simp only [hbd, ↓reduceDIte, decide_true, Bool.and_true]
        by_cases hab : a.val < b.val
        · simp only [hab, ↓reduceIte, decide_true, Bool.and_true, natToAltMat, Matrix.of_apply, matBit,
            Nat.shiftLeft_eq, show a.val * 2 ^ 4 = a.val * 16 by omega]
          cases M.testBit (a.val * 16 + b.val) <;> cases S.testBit (a.val * 16 + b.val) <;> decide
        · simp [hab]
      · simp [hbd]
    · simp only [had, ↓reduceDIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Nat.testBit_and, Nat.testBit_and, htb a b]
      have hbf : (decide (a.val < b.val) && decide (b.val < d)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp [hbf]
  rw [hsplit]
  unfold altInnerZ2
  have hsum_cast : ∀ (n m : ℕ) (hnm : n ≤ m) (f : ∀ i : ℕ, i < n → ZMod 2),
      (∑ i : Fin m, if hi : i.val < n then f i.val hi else 0) = ∑ i : Fin n, f i.val i.isLt := by
    intro n m hnm f
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun i : Fin m => i.val < n)))]
    · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
        (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩)
        (fun a ha => by simp [(Finset.mem_filter.mp ha).2])
    · intro i _ hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
  have houter := hsum_cast d 8 hd8 (fun a ha => ∑ b : Fin 16, if hb : b.val < d then
    if a < b.val then natToAltMat d M ⟨a, ha⟩ ⟨b.val, hb⟩ * natToAltMat d S ⟨a, ha⟩ ⟨b.val, hb⟩ else 0 else 0)
  rw [houter]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact hsum_cast d 16 (by omega) (fun b hb => if a.val < b then natToAltMat d M a ⟨b, hb⟩ * natToAltMat d S a ⟨b, hb⟩ else 0)

private theorem rep16Const_mul_testBit :
    ((List.range 9).all fun d =>
      (List.range (1 <<< d)).all fun w =>
        (List.range d).all fun a =>
          (List.range 16).all fun b =>
            (w * rep16Const d).testBit (a * 16 + b) == (decide (b < d) && w.testBit b)) = true := by
  decide +kernel

private theorem rep16Const_testBit_diag :
    ((List.range 9).all fun d =>
      (List.range d).all fun a => (rep16Const d).testBit (a * 16)) = true := by
  decide +kernel

theorem checkMatMulVecZeroFast_sound {d M w : ℕ} (hd8 : d ≤ 8)
    (h : checkMatMulVecZeroFast d M w = true) :
    checkMatMulVecZero d M w = true := by
  unfold checkMatMulVecZeroFast at h
  dsimp only at h
  have hbeq := beq_iff_eq.mp h
  let w' := w &&& ((1 <<< d) - 1)
  have hw'_lt : w' < 2 ^ d := by
    dsimp only [w']; rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos d) (by omega))
  let x := M &&& (w' * rep16Const d)
  have hx_bit : ∀ a < d, ∀ b < 16, x.testBit (a * 16 + b) =
      (decide (b < d) && ((((M >>> (a <<< 4)) &&& ((1 <<< d) - 1)) &&& w).testBit b)) := by
    intro a ha b hb
    have hmul := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp rep16Const_mul_testBit d (List.mem_range.mpr (by omega)))
        w' (List.mem_range.mpr (by simpa [Nat.shiftLeft_eq] using hw'_lt)))
      a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb))
    dsimp only [x]
    rw [Nat.testBit_and, hmul]
    by_cases hbd : b < d
    · simp only [hbd, decide_true, Bool.true_and, Nat.testBit_and, Nat.testBit_shiftRight,
        Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, w', Bool.and_true]
    · simp [hbd]
  unfold checkMatMulVecZero
  refine List.all_eq_true.mpr fun a ha_mem => ?_
  have ha : a < d := List.mem_range.mp ha_mem
  have hdiag : (rep16Const d).testBit (a * 16) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp rep16Const_testBit_diag d (List.mem_range.mpr (by omega))) a (List.mem_range.mpr ha)
  have hbit0 := congrArg (fun n => n.testBit (a * 16)) hbeq
  simp only [Nat.testBit_and, hdiag, Bool.and_true, Nat.zero_testBit] at hbit0
  have hsum_fold : ∀ y : ℕ,
      (if (((y ^^^ (y >>> 4)) ^^^ ((y ^^^ (y >>> 4)) >>> 2)) ^^^ (((y ^^^ (y >>> 4)) ^^^ ((y ^^^ (y >>> 4)) >>> 2)) >>> 1)).testBit (a * 16)
        then (1 : ZMod 2) else 0) =
      ∑ b : Fin 8, if y.testBit (a * 16 + b.val) then (1 : ZMod 2) else 0 := by
    intro y
    let y0 := y >>> (a * 16)
    let y1 := y0 ^^^ (y0 >>> 4)
    let y2 := y1 ^^^ (y1 >>> 2)
    let y3 := y2 ^^^ (y2 >>> 1)
    have h8 : (∑ b : Fin 8, if y.testBit (a * 16 + b.val) then (1 : ZMod 2) else 0) = xorBitSum 1 y3 :=
      calc (∑ b : Fin 8, if y.testBit (a * 16 + b.val) then (1 : ZMod 2) else 0)
          = xorBitSum 8 y0 := by
              unfold xorBitSum; refine Finset.sum_congr rfl fun b _ => ?_
              simp [y0, Nat.testBit_shiftRight]
        _ = xorBitSum 4 y1 := xorBitSum_double 4 y0
        _ = xorBitSum 2 y2 := xorBitSum_double 2 y1
        _ = xorBitSum 1 y3 := xorBitSum_double 1 y2
    rw [h8]
    unfold xorBitSum; rw [Fin.sum_univ_one]
    have hbit_eq :
        (((y ^^^ (y >>> 4)) ^^^ ((y ^^^ (y >>> 4)) >>> 2)) ^^^ (((y ^^^ (y >>> 4)) ^^^ ((y ^^^ (y >>> 4)) >>> 2)) >>> 1)).testBit (a * 16) =
        y3.testBit 0 := by
      simp only [y3, y2, y1, y0, Nat.testBit_xor, Nat.testBit_shiftRight]
      have harg : ∀ m n : ℕ, m = n → y.testBit m = y.testBit n := fun _ _ h => congrArg y.testBit h
      have hxor : ∀ a1 a2 b1 b2 : Bool, a1 = a2 → b1 = b2 → (a1 ^^ b1) = (a2 ^^ b2) :=
        fun _ _ _ _ h1 h2 => by rw [h1, h2]
      refine hxor _ _ _ _
        (hxor _ _ _ _ (hxor _ _ _ _ (harg _ _ (by omega)) (harg _ _ (by omega)))
                      (hxor _ _ _ _ (harg _ _ (by omega)) (harg _ _ (by omega))))
        (hxor _ _ _ _ (hxor _ _ _ _ (harg _ _ (by omega)) (harg _ _ (by omega)))
                      (hxor _ _ _ _ (harg _ _ (by omega)) (harg _ _ (by omega))))
    rw [hbit_eq]; rfl
  have hfold := hsum_fold x
  change (if (((x ^^^ (x >>> 4)) ^^^ ((x ^^^ (x >>> 4)) >>> 2)) ^^^
      (((x ^^^ (x >>> 4)) ^^^ ((x ^^^ (x >>> 4)) >>> 2)) >>> 1)).testBit (a * 16) then (1 : ZMod 2) else 0) = _ at hfold
  rw [hbit0] at hfold
  simp only [Bool.false_eq_true, ↓reduceIte] at hfold
  have hpar := parityNat_and_eq_dotProduct (d := d) ((M >>> (a <<< 4)) &&& ((1 <<< d) - 1)) w
  have hdp : dotProduct (natToVec d ((M >>> (a <<< 4)) &&& ((1 <<< d) - 1))) (natToVec d w) =
      ∑ b : Fin d, if (((M >>> (a <<< 4)) &&& ((1 <<< d) - 1)) &&& w).testBit b.val then (1 : ZMod 2) else 0 := by
    unfold dotProduct natToVec
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Nat.testBit_and (((M >>> (a <<< 4)) &&& ((1 <<< d) - 1))) w b.val]
    cases (((M >>> (a <<< 4)) &&& ((1 <<< d) - 1)).testBit b.val) <;> cases (w.testBit b.val) <;> decide
  have hsum_eq : (∑ b : Fin 8, if x.testBit (a * 16 + b.val) then (1 : ZMod 2) else 0) =
      ∑ b : Fin d, if (((M >>> (a <<< 4)) &&& ((1 <<< d) - 1)) &&& w).testBit b.val then (1 : ZMod 2) else 0 := by
    have h1 : (∑ b : Fin 8, if x.testBit (a * 16 + b.val) then (1 : ZMod 2) else 0) =
        ∑ b : Fin 8, if b.val < d then if (((M >>> (a <<< 4)) &&& ((1 <<< d) - 1)) &&& w).testBit b.val then (1 : ZMod 2) else 0 else 0 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hx_bit a ha b.val (by omega)]
      by_cases hbd : b.val < d <;> simp [hbd]
    rw [h1, ← Finset.sum_filter]
    refine Finset.sum_bij (fun b hb => ⟨b.val, (Finset.mem_filter.mp hb).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun b1 _ b2 _ h => Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
      (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hsum_eq, ← hdp, ← hpar] at hfold
  cases hp : parityNat d (((M >>> (a <<< 4)) &&& ((1 <<< d) - 1)) &&& w) false
  · rfl
  · rw [hp] at hfold; exact absurd hfold (by decide)

private theorem deltaSwap_testBit (x M Δ k : ℕ) (hM : ∀ i, M.testBit i = true → M.testBit (i + Δ) = false) :
    let t := (x ^^^ (x >>> Δ)) &&& M
    (x ^^^ t ^^^ (t <<< Δ)).testBit k =
      if M.testBit k then x.testBit (k + Δ)
      else if Δ ≤ k ∧ M.testBit (k - Δ) then x.testBit (k - Δ)
      else x.testBit k := by
  dsimp only
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hmk : M.testBit k = true
  · have hnd : ¬ (Δ ≤ k ∧ M.testBit (k - Δ) = true) := by
      rintro ⟨hle, hm⟩
      have := hM (k - Δ) hm
      rw [show k - Δ + Δ = k by omega, hmk] at this
      exact absurd this (by decide)
    simp only [hmk, ↓reduceIte, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
      Bool.and_true, Nat.add_comm Δ k]
    by_cases hle : Δ ≤ k
    · have hm0 : M.testBit (k - Δ) = false := Bool.eq_false_iff.mpr fun hm => hnd ⟨hle, hm⟩
      simp only [hle, decide_true, hm0, Bool.and_false, Bool.xor_false]
      cases x.testBit k <;> cases x.testBit (k + Δ) <;> decide
    · simp only [hle, decide_false, Bool.false_and, Bool.xor_false]
      cases x.testBit k <;> cases x.testBit (k + Δ) <;> decide
  · have hmkf : M.testBit k = false := Bool.eq_false_iff.mpr hmk
    simp only [hmkf, Bool.false_eq_true, ↓reduceIte, Nat.testBit_and, Bool.and_false, Bool.xor_false]
    by_cases hle : Δ ≤ k
    · by_cases hmd : M.testBit (k - Δ) = true
      · simp only [hle, hmd, and_self, ↓reduceIte, decide_true, Bool.true_and, Bool.and_true,
          Nat.testBit_xor, Nat.testBit_shiftRight, show Δ + (k - Δ) = k by omega]
        cases x.testBit k <;> cases x.testBit (k - Δ) <;> decide
      · have hmdf : M.testBit (k - Δ) = false := Bool.eq_false_iff.mpr hmd
        simp [hle, hmdf]
    · simp [hle]

private theorem transpose8_masks_disj :
    ((List.range 128).all fun i =>
      (!(0x000000aa000000aa000000aa000000aa : Nat).testBit i || !(0x000000aa000000aa000000aa000000aa : Nat).testBit (i + 15)) &&
      (!(0x0000000000cc00cc0000000000cc00cc : Nat).testBit i || !(0x0000000000cc00cc0000000000cc00cc : Nat).testBit (i + 30)) &&
      (!(0x000000000000000000f000f000f000f0 : Nat).testBit i || !(0x000000000000000000f000f000f000f0 : Nat).testBit (i + 60))) = true := by
  decide +kernel

private theorem transpose8_perm_check :
    let step (M Δ k : ℕ) : ℕ :=
      if M.testBit k then k + Δ else if Δ ≤ k && M.testBit (k - Δ) then k - Δ else k
    ((List.range 8).all fun i =>
      (List.range 8).all fun j =>
        step 0x000000aa000000aa000000aa000000aa 15
          (step 0x0000000000cc00cc0000000000cc00cc 30
            (step 0x000000000000000000f000f000f000f0 60 (i * 16 + j))) == j * 16 + i) = true := by
  decide +kernel

private theorem transpose8_testBit (x : ℕ) {i j : ℕ} (hi : i < 8) (hj : j < 8) :
    (transpose8 x).testBit (i * 16 + j) = x.testBit (j * 16 + i) := by
  have hm_lt : ∀ M < 2 ^ 128, ∀ k, 128 ≤ k → M.testBit k = false :=
    fun M hM k hk => Nat.testBit_lt_two_pow (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by omega) hk))
  have hd1 : ∀ k, (0x000000aa000000aa000000aa000000aa : Nat).testBit k = true →
      (0x000000aa000000aa000000aa000000aa : Nat).testBit (k + 15) = false := by
    intro k hk
    by_cases h128 : k < 128
    · have := List.all_eq_true.mp transpose8_masks_disj k (List.mem_range.mpr h128)
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
      rcases this.1.1 with h0 | h0
      · rw [hk] at h0; exact absurd h0 (by decide)
      · exact h0
    · rw [hm_lt _ (by decide) k (by omega)] at hk; exact absurd hk (by decide)
  have hd2 : ∀ k, (0x0000000000cc00cc0000000000cc00cc : Nat).testBit k = true →
      (0x0000000000cc00cc0000000000cc00cc : Nat).testBit (k + 30) = false := by
    intro k hk
    by_cases h128 : k < 128
    · have := List.all_eq_true.mp transpose8_masks_disj k (List.mem_range.mpr h128)
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
      rcases this.1.2 with h0 | h0
      · rw [hk] at h0; exact absurd h0 (by decide)
      · exact h0
    · rw [hm_lt _ (by decide) k (by omega)] at hk; exact absurd hk (by decide)
  have hd3 : ∀ k, (0x000000000000000000f000f000f000f0 : Nat).testBit k = true →
      (0x000000000000000000f000f000f000f0 : Nat).testBit (k + 60) = false := by
    intro k hk
    by_cases h128 : k < 128
    · have := List.all_eq_true.mp transpose8_masks_disj k (List.mem_range.mpr h128)
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
      rcases this.2 with h0 | h0
      · rw [hk] at h0; exact absurd h0 (by decide)
      · exact h0
    · rw [hm_lt _ (by decide) k (by omega)] at hk; exact absurd hk (by decide)
  have hstep : ∀ (y M Δ k : ℕ), (∀ r, M.testBit r = true → M.testBit (r + Δ) = false) →
      let t := (y ^^^ (y >>> Δ)) &&& M
      (y ^^^ t ^^^ (t <<< Δ)).testBit k =
        y.testBit (if M.testBit k then k + Δ else if Δ ≤ k && M.testBit (k - Δ) then k - Δ else k) := by
    intro y M Δ k hM
    dsimp only
    rw [deltaSwap_testBit y M Δ k hM]
    by_cases h1 : M.testBit k = true
    · simp [h1]
    · by_cases h2 : Δ ≤ k ∧ M.testBit (k - Δ) = true
      · simp [h1, h2.1, h2.2]
      · have h2f : (decide (Δ ≤ k) && M.testBit (k - Δ)) = false := by
          cases hle : decide (Δ ≤ k) <;> cases hmd : M.testBit (k - Δ) <;> simp_all; omega
        simp [h1, h2, h2f]
  unfold transpose8
  dsimp only
  rw [hstep _ _ 60 _ hd3, hstep _ _ 30 _ hd2, hstep _ _ 15 _ hd1]
  have hp := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp transpose8_perm_check i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj))
  dsimp only at hp
  rw [hp]

private theorem diag_box_mask_check :
    ((List.range 9).all fun d =>
      (List.range d).all fun i =>
        (diagMaskConst d).testBit (i * 16 + i) &&
        (List.range d).all fun j => (boxMaskConst d).testBit (i * 16 + j)) = true := by
  decide +kernel

theorem isPackedAltMatFast_sound {d M : ℕ} (hd8 : d ≤ 8) (h : isPackedAltMatFast d M = true) :
    isPackedAltMat d M = true := by
  unfold isPackedAltMatFast at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hdiag, hsym⟩
  unfold isPackedAltMat
  refine List.all_eq_true.mpr fun i hi_mem => ?_
  have hi : i < d := List.mem_range.mp hi_mem
  have hdb := List.all_eq_true.mp (List.all_eq_true.mp diag_box_mask_check d (List.mem_range.mpr (by omega))) i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at hdb
  rcases hdb with ⟨hdm, _⟩
  have hbox_ij : ∀ a < d, ∀ b < d, (boxMaskConst d).testBit (a * 16 + b) = true := fun a ha b hb => by
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp diag_box_mask_check d (List.mem_range.mpr (by omega))) a (List.mem_range.mpr ha)
    simp only [Bool.and_eq_true] at h1
    exact List.all_eq_true.mp h1.2 b (List.mem_range.mpr hb)
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨?_, List.all_eq_true.mpr fun j hj_mem => ?_⟩
  · have hd0 := congrArg (fun n => n.testBit (i * 16 + i)) hdiag
    simp only [Nat.testBit_and, hdm, hbox_ij i hi i hi, Bool.and_true, Nat.zero_testBit] at hd0
    simpa [matBit, Nat.shiftLeft_eq, show i * 2 ^ 4 = i * 16 by omega] using hd0
  · have hj : j < d := List.mem_range.mp hj_mem
    have hs := congrArg (fun n => n.testBit (i * 16 + j)) hsym
    rw [transpose8_testBit _ (by omega) (by omega), Nat.testBit_and, Nat.testBit_and,
        hbox_ij i hi j hj, hbox_ij j hj i hi, Bool.and_true, Bool.and_true] at hs
    simp only [beq_iff_eq, matBit, Nat.shiftLeft_eq,
      show i * 2 ^ 4 = i * 16 by omega, show j * 2 ^ 4 = j * 16 by omega]
    exact hs

private theorem swar_d2_mask_bit :
    ((List.range 9).all fun d =>
      let r := rep16Const d
      let maskD := (1 <<< d) - 1
      (List.range (1 <<< d)).all fun w =>
        let m := (((w * diagMul15) &&& r) * maskD) ^^^ (w * r)
        (List.range d).all fun a =>
          (List.range d).all fun b =>
            m.testBit (a * 16 + b) == xor (w.testBit a) (w.testBit b)) = true := by
  decide +kernel

private theorem d2QuadMulLinGoJ_tb (S w i a b : ℕ) (hb : b < 16) :
    ∀ (m : ℕ), m ≤ 16 → ∀ (acc : ℕ),
      (d2QuadMulLinGoJ S w i m acc).testBit ((a <<< 4) + b) =
        (acc.testBit ((a <<< 4) + b) ||
          (decide (a = i) && decide (b < m) && matBit S i b && xor (w.testBit i) (w.testBit b)))
  | 0, _, acc => by simp [d2QuadMulLinGoJ]
  | m + 1, hm, acc => by
      simp only [d2QuadMulLinGoJ]
      rw [d2QuadMulLinGoJ_tb S w i a b hb m (by omega)]
      by_cases hab : a = i ∧ b = m
      · rcases hab with ⟨rfl, rfl⟩
        cases hcond : matBit S a b && xor (w.testBit a) (w.testBit b)
        · simp [hcond]
        · simp only [↓reduceIte, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
            Nat.testBit_two_pow_self, Bool.or_true, Bool.true_or, Nat.lt_succ_self, decide_true, Bool.true_and]
          simp [hcond]
      · have hne : (a <<< 4) + b ≠ (i <<< 4) + m := by
          simp only [Nat.shiftLeft_eq]; omega
        have hlt_iff : decide (b < m + 1) = decide (b < m) ∨ a ≠ i := by
          by_cases hai : a = i
          · left; have hbm : b ≠ m := fun h => hab ⟨hai, h⟩
            by_cases h1 : b < m <;> simp [h1, show (b < m + 1) ↔ (b < m) by omega]
          · right; exact hai
        cases hcond : matBit S i m && xor (w.testBit i) (w.testBit m)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rcases hlt_iff with hl | hai
          · rw [hl]
          · simp [hai]
        · have hne2 : ¬ (i * 2 ^ 4 + m = a * 2 ^ 4 + b) := by
            simp only [Nat.shiftLeft_eq] at hne; omega
          simp only [↓reduceIte, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
            Nat.testBit_two_pow, hne2, decide_false, Bool.or_false]
          rcases hlt_iff with hl | hai
          · rw [hl]
          · simp [hai]

private theorem d2QuadMulLinGoI_tb (d S w a b : ℕ) (hd : d ≤ 16) (hb : b < d) :
    ∀ (m : ℕ), m ≤ d → ∀ (acc : ℕ),
      (d2QuadMulLinGoI d S w m acc).testBit ((a <<< 4) + b) =
        (acc.testBit ((a <<< 4) + b) ||
          (decide (a < m) && matBit S a b && xor (w.testBit a) (w.testBit b)))
  | 0, _, acc => by simp [d2QuadMulLinGoI]
  | m + 1, hm, acc => by
      simp only [d2QuadMulLinGoI]
      rw [d2QuadMulLinGoI_tb d S w a b hd hb m (by omega),
          d2QuadMulLinGoJ_tb S w m a b (by omega) d (by omega)]
      by_cases ham : a < m
      · simp [ham, show a < m + 1 by omega, show a ≠ m by omega]
      · by_cases hae : a = m
        · subst hae; simp [hb]
        · simp [ham, hae, show ¬ a < m + 1 by omega]

theorem natToAltMat_d2QuadMulLinSWAR {d S w : ℕ} (hd8 : d ≤ 8) :
    natToAltMat d (d2QuadMulLinSWAR d S w) = natToAltMat d (d2QuadMulLin d S w) := by
  ext a b
  let w' := w &&& ((1 <<< d) - 1)
  have hw'_lt : w' < 2 ^ d := by
    dsimp only [w']; rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos d) (by omega))
  have hm := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp swar_d2_mask_bit d (List.mem_range.mpr (by omega)))
    w' (List.mem_range.mpr (by simpa [Nat.shiftLeft_eq] using hw'_lt)))
    a.val (List.mem_range.mpr a.isLt)) b.val (List.mem_range.mpr b.isLt))
  have hwa : w'.testBit a.val = w.testBit a.val := by
    dsimp only [w']; rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; simp [a.isLt]
  have hwb : w'.testBit b.val = w.testBit b.val := by
    dsimp only [w']; rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; simp [b.isLt]
  rw [hwa, hwb] at hm
  have h1 : matBit (d2QuadMulLinSWAR d S w) a.val b.val =
      (matBit S a.val b.val && xor (w.testBit a.val) (w.testBit b.val)) := by
    unfold d2QuadMulLinSWAR matBit
    dsimp only
    rw [Nat.testBit_and, show (a.val <<< 4) + b.val = a.val * 16 + b.val by rw [Nat.shiftLeft_eq]]
    exact congrArg (S.testBit (a.val * 16 + b.val) && ·) hm
  have h2 : matBit (d2QuadMulLin d S w) a.val b.val =
      (matBit S a.val b.val && xor (w.testBit a.val) (w.testBit b.val)) := by
    change (d2QuadMulLin d S w).testBit ((a.val <<< 4) + b.val) = _
    unfold d2QuadMulLin
    rw [d2QuadMulLinGoI_tb d S w a.val b.val (by omega) b.isLt d le_rfl 0]
    simp [a.isLt]
  simp only [natToAltMat, Matrix.of_apply, h1, h2]

private def spread16Rec (u : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => spread16Rec u i + (if u.testBit i then 1 <<< (i <<< 4) else 0)

private theorem spread16_eq_rec :
    ((List.range 9).all fun d =>
      (List.range (1 <<< d)).all fun u =>
        ((u * diagMul15) &&& rep16Const d) == spread16Rec u d) = true := by
  decide +kernel

private theorem spread16Rec_mul_lt (u v : ℕ) (hv : v < 2 ^ 16) :
    ∀ m, spread16Rec u m * v < 2 ^ (16 * m)
  | 0 => by simp [spread16Rec]
  | m + 1 => by
      have ih := spread16Rec_mul_lt u v hv m
      simp only [spread16Rec, Nat.add_mul, Nat.shiftLeft_eq, Nat.one_mul]
      have h16 : m * 2 ^ 4 = 16 * m := by omega
      rw [h16]
      split_ifs
      · have h2 : 2 ^ (16 * (m + 1)) = 2 ^ (16 * m) * 2 ^ 16 := by
          rw [← pow_add, show 16 * (m + 1) = 16 * m + 16 by omega]
        have hv1 : v + 1 ≤ 2 ^ 16 := hv
        have hstep : 2 ^ (16 * m) + 2 ^ (16 * m) * v ≤ 2 ^ (16 * m) * 2 ^ 16 := by
          calc 2 ^ (16 * m) + 2 ^ (16 * m) * v = 2 ^ (16 * m) * (v + 1) := by ring
            _ ≤ 2 ^ (16 * m) * 2 ^ 16 := Nat.mul_le_mul_left _ hv1
        omega
      · rw [zero_mul, add_zero]
        exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by omega) (by omega))

private theorem spread16Rec_mul_testBit (u v a b : ℕ) (hv : v < 2 ^ 16) (hb : b < 16) :
    ∀ m, (spread16Rec u m * v).testBit (a * 16 + b) = (decide (a < m) && u.testBit a && v.testBit b)
  | 0 => by simp [spread16Rec]
  | m + 1 => by
      have ih := spread16Rec_mul_testBit u v a b hv hb m
      have hlt := spread16Rec_mul_lt u v hv m
      simp only [spread16Rec, Nat.add_mul, Nat.shiftLeft_eq, Nat.one_mul, show m * 2 ^ 4 = 16 * m by omega]
      split_ifs with hbit
      · have hterm : 2 ^ (16 * m) * v = v <<< (16 * m) := by rw [Nat.shiftLeft_eq, mul_comm]
        rw [hterm, Nat.add_comm (spread16Rec u m * v) (v <<< (16 * m)),
            Nat.shiftLeft_add_eq_or_of_lt hlt, Nat.testBit_or, Nat.testBit_shiftLeft, ih]
        by_cases ham : a < m
        · have hnot : ¬ (16 * m ≤ a * 16 + b) := by omega
          simp [ham, show a < m + 1 by omega, hnot]
        · by_cases heq : a = m
          · subst heq
            have hle : 16 * a ≤ a * 16 + b := by omega
            have hsub : a * 16 + b - 16 * a = b := by omega
            simp [hle, hsub, hbit]
          · have hge : 16 * m ≤ a * 16 + b := by omega
            have hsub : 16 ≤ a * 16 + b - 16 * m := by omega
            have hv0 : v.testBit (a * 16 + b - 16 * m) = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hsub))
            simp [show ¬ (a < m) by omega, show ¬ (a < m + 1) by omega, hv0]
      · rw [zero_mul, add_zero, ih]
        by_cases ham : a < m
        · simp [ham, show a < m + 1 by omega]
        · by_cases heq : a = m
          · subst heq; simp [hbit]
          · simp [show ¬ (a < m) by omega, show ¬ (a < m + 1) by omega]

private theorem matBit_wedgePackedSWAR {d u v : ℕ} (hd8 : d ≤ 8) (a b : Fin d) :
    matBit (wedgePackedSWAR d u v) a.val b.val =
      xor (u.testBit a.val && v.testBit b.val) (v.testBit a.val && u.testBit b.val) := by
  let u' := u &&& ((1 <<< d) - 1)
  let v' := v &&& ((1 <<< d) - 1)
  have hu'_lt : u' < 2 ^ d := by
    dsimp only [u']; rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos d) (by omega))
  have hv'_lt : v' < 2 ^ d := by
    dsimp only [v']; rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos d) (by omega))
  have hu_eq := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp spread16_eq_rec d (List.mem_range.mpr (by omega)))
    u' (List.mem_range.mpr (by simpa [Nat.shiftLeft_eq] using hu'_lt)))
  have hv_eq := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp spread16_eq_rec d (List.mem_range.mpr (by omega)))
    v' (List.mem_range.mpr (by simpa [Nat.shiftLeft_eq] using hv'_lt)))
  have h2d : 2 ^ d ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
  unfold wedgePackedSWAR matBit
  dsimp only
  rw [Nat.testBit_xor, show (a.val <<< 4) + b.val = a.val * 16 + b.val by rw [Nat.shiftLeft_eq]]
  dsimp only [u', v'] at hu_eq hv_eq
  rw [hu_eq, hv_eq]
  have h1 := spread16Rec_mul_testBit u' v' a.val b.val (lt_of_lt_of_le hv'_lt h2d) (by omega) d
  have h2 := spread16Rec_mul_testBit v' u' a.val b.val (lt_of_lt_of_le hu'_lt h2d) (by omega) d
  dsimp only [u', v'] at h1 h2
  rw [h1, h2]
  have hua : u'.testBit a.val = u.testBit a.val := by
    dsimp only [u']; rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; simp [a.isLt]
  have hub : u'.testBit b.val = u.testBit b.val := by
    dsimp only [u']; rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; simp [b.isLt]
  have hva : v'.testBit a.val = v.testBit a.val := by
    dsimp only [v']; rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; simp [a.isLt]
  have hvb : v'.testBit b.val = v.testBit b.val := by
    dsimp only [v']; rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; simp [b.isLt]
  dsimp only [u', v'] at hua hub hva hvb
  simp only [a.isLt, decide_true, Bool.true_and, hua, hub, hva, hvb]

theorem natToAltMat_wedgePackedSWAR {d u v : ℕ} (hd8 : d ≤ 8) :
    natToAltMat d (wedgePackedSWAR d u v) = wedgeMat (natToVec d u) (natToVec d v) := by
  apply Matrix.ext; intro a b
  have hmb := matBit_wedgePackedSWAR (u := u) (v := v) hd8 a b
  unfold natToAltMat wedgeMat natToVec
  rw [Matrix.of_apply, Matrix.of_apply, hmb]
  cases u.testBit a.val <;> cases v.testBit b.val <;> cases v.testBit a.val <;> cases u.testBit b.val <;> decide

/-- Balanced binary tree banking verified dual alternating matrices `(M, sig)` once per
certificate (`sig` is the `r₁`-bit inner-product signature against `basisS`), giving `O(log N)`
kernel lookup and eliminating redundant `isPackedAltMat` and `basisS` inner-product checks. -/
inductive BankTree where
  | leaf (M sig : Nat)
  | node (l r : BankTree)

def BankTree.get : BankTree → Nat → Nat × Nat
  | .leaf M sig, _ => (M, sig)
  | .node l r, idx => if idx % 2 == 0 then l.get (idx / 2) else r.get (idx / 2)

def BankTree.allValid (d r1 : Nat) (basisS : List Nat) : BankTree → Bool
  | .leaf M sig =>
      isPackedAltMatFast d M &&
      ((List.range r1).zip basisS).all (fun (r, B) => altInnerFast d M B == sig.testBit r)
  | .node l r => l.allValid d r1 basisS && r.allValid d r1 basisS

theorem BankTree.get_valid {d r1 : Nat} (hd8 : d ≤ 8) {basisS : List Nat} :
    ∀ (t : BankTree), t.allValid d r1 basisS = true → ∀ idx,
      isPackedAltMat d (t.get idx).1 = true ∧
      ((List.range r1).zip basisS).all (fun (r, B) => altInner d (t.get idx).1 B == (t.get idx).2.testBit r) = true
  | .leaf M sig, h, _ => by
      simp only [BankTree.allValid, Bool.and_eq_true] at h
      refine ⟨isPackedAltMatFast_sound hd8 h.1, ?_⟩
      refine List.all_eq_true.mpr fun ⟨r, B⟩ hmem => ?_
      have hrb := List.all_eq_true.mp h.2 (r, B) hmem
      rwa [altInnerFast_eq_altInner hd8] at hrb
  | .node l r, h, idx => by
      simp only [BankTree.allValid, Bool.and_eq_true] at h
      simp only [BankTree.get]
      split_ifs
      · exact BankTree.get_valid hd8 l h.1 (idx / 2)
      · exact BankTree.get_valid hd8 r h.2 (idx / 2)

/-- Fast banked SWAR residue witness check: `ResidueWit` carries indices into `bank : BankTree`. -/
def checkBankResWit (d : Nat) (bank : BankTree) (qtrapDual : List Nat) (r0 : Nat)
    (wList : List Nat) : ResidueWit → Bool
  | .incons idx =>
      let p := bank.get idx
      p.2 == 0 && wList.all (checkMatMulVecZeroFast d p.1) && altInnerFast d p.1 r0
  | .dual idxs =>
      idxs.length == qtrapDual.length &&
      (qtrapDual.zip idxs).all fun (dj, idx) =>
        let p := bank.get idx
        p.2 == dj && wList.all (checkMatMulVecZeroFast d p.1) && !altInnerFast d p.1 r0

theorem checkBankResWit_to_checkResidueWit {d r1 : Nat} (hd8 : d ≤ 8) {basisS qtrapDual : List Nat}
    (hbLen : basisS.length = r1) {bank : BankTree} (hBank : bank.allValid d r1 basisS = true)
    {r0 : Nat} {wList : List Nat} {wit : ResidueWit}
    (hchk : checkBankResWit d bank qtrapDual r0 wList wit = true) :
    ∃ wit' : ResidueWit, checkResidueWit d r1 basisS qtrapDual r0 wList wit' = true := by
  cases wit with
  | incons idx =>
      refine ⟨.incons (bank.get idx).1, ?_⟩
      obtain ⟨hAlt, hB⟩ := BankTree.get_valid hd8 bank hBank idx
      simp only [checkBankResWit, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨hsig0, hW⟩, hR⟩
      have hW' : wList.all (checkMatMulVecZero d (bank.get idx).1) = true :=
        List.all_eq_true.mpr fun w hw => checkMatMulVecZeroFast_sound hd8 (List.all_eq_true.mp hW w hw)
      have hR' : altInner d (bank.get idx).1 r0 = true := by rwa [altInnerFast_eq_altInner hd8] at hR
      simp only [checkResidueWit, Bool.and_eq_true, hAlt, hW', hR', true_and, and_true]
      refine List.all_eq_true.mpr fun B hBmem => ?_
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hBmem
      have hpair : (r, basisS[r]) ∈ (List.range r1).zip basisS :=
        List.mem_iff_getElem.mpr ⟨r, by simp [hbLen]; omega, by simp⟩
      have hrb := beq_iff_eq.mp (List.all_eq_true.mp hB _ hpair)
      rw [hsig0] at hrb
      simp [hrb]
  | dual idxs =>
      refine ⟨.dual (idxs.map fun idx => (bank.get idx).1), ?_⟩
      simp only [checkBankResWit, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨hlen, hall⟩
      simp only [checkResidueWit, Bool.and_eq_true, beq_iff_eq, List.length_map, hlen, true_and]
      refine List.all_eq_true.mpr fun ⟨dj, Mj⟩ hmem => ?_
      rw [List.mem_iff_getElem] at hmem
      rcases hmem with ⟨k, hk, heq⟩
      simp only [List.length_zip, List.length_map, hlen, min_self] at hk
      simp only [List.getElem_zip, List.getElem_map, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hp : (qtrapDual[k], idxs[k]'(by omega)) ∈ qtrapDual.zip idxs :=
        List.mem_iff_getElem.mpr ⟨k, by simp [hlen, hk], by simp⟩
      have hok := List.all_eq_true.mp hall _ hp
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      rcases hok with ⟨⟨hsig, hW⟩, hR⟩
      obtain ⟨hAlt, hB⟩ := BankTree.get_valid hd8 bank hBank (idxs[k]'(by omega))
      have hW' : wList.all (checkMatMulVecZero d (bank.get (idxs[k]'(by omega))).1) = true :=
        List.all_eq_true.mpr fun w hw => checkMatMulVecZeroFast_sound hd8 (List.all_eq_true.mp hW w hw)
      have hR' : (!altInner d (bank.get (idxs[k]'(by omega))).1 r0) = true := by
        rwa [altInnerFast_eq_altInner hd8] at hR
      rw [hsig] at hB
      simp [hAlt, hB, hW', hR']

/-- Generalized pure-kernel 1-slack certificate supporting arbitrary `dim(Q*) ∈ {2..5}` and Tiers 2, 3, 4. -/
structure GenProfileCert where
  d : Nat
  r1 : Nat
  basisS : List Nat
  rk2Basis : List (Nat × Nat × Nat)
  m4 : List Nat
  m6 : List Nat
  case1 : Case1Cert
  matBank : BankTree
  cubicProfs : List GenCubicProf
  planeProfs : List GenPlaneProf

/-! ### 2.3 Pure-`Bool` Kernel Checkers for `GenProfileCert` -/

def checkFixedL1TF (d : Nat) (basisS qt qtDual : List Nat) (S_q2 l1 : Nat)
    (tfWits : List FixedL1TFWit) : Bool :=
  let limD := 1 <<< d
  tfWits.length == (1 <<< qt.length) - 1 &&
  ((List.range tfWits.length).zip tfWits).all fun (k, tw) =>
    let qy := xorList qt (k + 1) 0
    let S_qy := xorList basisS qy 0
    match tw with
    | .deg4 wits => checkDeg4TFWits d basisS qtDual S_qy wits
    | .hkL1 α β side tri =>
        α < limD && β < limD &&
        S_qy == wedgePacked d α β &&
        (side == 0 || side == 1) &&
        tripleOrdered (d - 1) tri &&
        let hS := if side == 0 then α else β
        let rOverL := hypD3RowOverL d hS (d3RowPacked (hypRestrictAlt d S_q2 hS) tri)
        parityNat d (rOverL &&& l1) false

def checkTT6Case (basisS qtQuads qtDual : List Nat) (gTT zTT : Nat) (cw : TT6CaseWit) : Bool :=
  let affs := (List.range 7).map affTT6
  let bTTs := basisS.map quadTT6
  let qtTTs := qtQuads.map quadTT6
  let orthZ := fun M =>
    affs.all (fun a => !popOdd64 (M &&& (a &&& zTT))) &&
    qtTTs.all (fun q => !popOdd64 (M &&& (q &&& zTT)))
  match cw with
  | .incons M =>
      affs.all (fun a => !popOdd64 (M &&& a)) &&
      bTTs.all (fun q => !popOdd64 (M &&& q)) &&
      orthZ M &&
      popOdd64 (M &&& (gTT &&& zTT))
  | .dual Ms =>
      Ms.length == qtDual.length &&
      (qtDual.zip Ms).all fun (dj, M) =>
        affs.all (fun a => !popOdd64 (M &&& a)) &&
        ((List.range basisS.length).zip bTTs).all (fun (r, q) => popOdd64 (M &&& q) == dj.testBit r) &&
        orthZ M &&
        !popOdd64 (M &&& (gTT &&& zTT))

def checkTT6TF (d : Nat) (basisS qt qtDual : List Nat) (S_q2 l1 l2 : Nat)
    (zWits : List TT6ZWit) : Bool :=
  d == 6 &&
  zWits.length == (1 <<< qt.length) - 1 &&
  let gTT := linTT6 l1 false &&& (quadTT6 S_q2 ^^^ linTT6 l2 false)
  let qtQuads := qt.map fun m => xorList basisS m 0
  ((List.range zWits.length).zip zWits).all fun (k, zw) =>
    let qy := xorList qt (k + 1) 0
    let S_qy := xorList basisS qy 0
    match zw with
    | .deg4 wits => checkDeg4TFWits 6 basisS qtDual S_qy wits
    | .rk2TT6 α β cases =>
        α < 64 && β < 64 &&
        S_qy == wedgePacked 6 α β &&
        cases.length == 4 &&
        ([(false, false), (false, true), (true, false), (true, true)].zip cases).all fun ((ca, cb), cw) =>
          let zTT := ((1 <<< 64) - 1) ^^^ (linTT6 α ca &&& linTT6 β cb)
          checkTT6Case basisS qtQuads qtDual gTT zTT cw

def checkFixedL1TypeL (d r1 : Nat) (basisS : List Nat) (bank : BankTree)
    (qt qtDual : List Nat) (q2 S_q2 l1 : Nat)
    (d2_g : Nat) (extraW : List Nat) (b1Wits : List FixedL1B1) (quadsNz : List Nat)
    (b2Wits : List FixedL1B2) : Bool :=
  let limR1 := 1 <<< r1
  let limD := 1 <<< d
  let maskD := limD - 1
  let qtrapTT := spanTT qt
  let d3_g := fun tri => parityNat d (d3RowPacked S_q2 tri &&& l1) false
  let okB1 :=
    (List.range ((1 <<< qt.length) - 1)).all (fun k =>
      let qBIdx := k + 1
      b1Wits.any fun e => match e with | .incons i _ => i == qBIdx | .sols i _ _ _ _ _ _ _ _ _ => i == qBIdx) &&
    b1Wits.all fun e =>
      match e with
      | .incons qBIdx tris =>
          let qB := xorList qt qBIdx 0
          let S_qB := xorList basisS qB 0
          checkD3Incons d [S_qB] d3_g tris
      | .sols qBIdx part tris ker pivs dual frees fcombs wits solWits =>
          let qB := xorList qt qBIdx 0
          let S_qB := xorList basisS qB 0
          part < limD &&
          checkD3PartSol d [S_qB] d3_g part &&
          checkD3HomRref d [S_qB] tris ker pivs dual frees fcombs wits &&
          (spanList ker [0]).all (fun off =>
            let lB := part ^^^ off
            (qB == q2 && lB == l1) || solWits.any (fun p => p.1 == lB)) &&
          solWits.all fun (lB, wit) =>
            let r0 := d2_g ^^^ d2QuadMulLinSWAR d S_qB lB
            checkBankResWit d bank qtDual r0 (extraW ++ [lB]) wit
  let sp := (spanList qt [0]).tail!
  let okB2Planes :=
    quadsNz.all (quadOrdered d) &&
    sp.all fun q3 =>
      let S3 := xorList basisS q3 0
      sp.all fun q4 =>
        !(q3 < q4 && q4 < (q3 ^^^ q4)) ||
        let S4 := xorList basisS q4 0
        quadsNz.any (fun q => deg4Packed S3 S4
          (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15)) ||
        b2Wits.any fun e => match e with
          | .incons a b _ => a == q3 && b == q4
          | .sols a b _ _ _ _ _ _ _ _ _ => a == q3 && b == q4
  let okB2 :=
    b2Wits.all fun e =>
      match e with
      | .incons q3 q4 tris =>
          let S3 := xorList basisS q3 0
          let S4 := xorList basisS q4 0
          q3 < limR1 && q4 < limR1 && qtrapTT.testBit q3 && qtrapTT.testBit q4 &&
          checkD3Incons d [S4, S3] (fun tri => xor (d3_g tri) (d3QuadMulQuad S3 S4 tri)) tris
      | .sols q3 q4 part tris ker pivs dual frees fcombs wits solWits =>
          let S3 := xorList basisS q3 0
          let S4 := xorList basisS q4 0
          q3 < limR1 && q4 < limR1 && qtrapTT.testBit q3 && qtrapTT.testBit q4 &&
          part < (1 <<< (2 * d)) &&
          checkD3PartSol d [S4, S3] (fun tri => xor (d3_g tri) (d3QuadMulQuad S3 S4 tri)) part &&
          checkD3HomRref d [S4, S3] tris ker pivs dual frees fcombs wits &&
          (spanList ker [0]).all (fun off => solWits.any (fun p => p.1 == (part ^^^ off))) &&
          solWits.all fun (sol, wit) =>
            let l3 := sol &&& maskD
            let l4 := (sol >>> d) &&& maskD
            let r0 := d2_g ^^^ (S3 &&& S4) ^^^ d2QuadMulLinSWAR d S4 l3 ^^^ d2QuadMulLinSWAR d S3 l4 ^^^
              wedgePackedSWAR d l3 l4
            checkBankResWit d bank qtDual r0 extraW wit
  okB1 && okB2Planes && okB2

def checkGenCubicT2 (c : GenProfileCert) (eTT : List (List Nat)) (bitTTs : List Nat)
    (allOnes : Nat) (idx : Nat) (cp : GenCubicT2) : Bool :=
  let limR1 := 1 <<< c.r1
  let limD := 1 <<< c.d
  let maskD := limD - 1
  let rk2Masks := c.rk2Basis.map (·.1)
  let q2 := xorList rk2Masks idx 0
  let S_q2 := xorList c.basisS q2 0
  let qt := rk2Masks ++ cp.qprime
  let qtrapTT := spanTT qt
  let okQt :=
    cp.qprime.all (· < limR1) &&
    cp.qtDual.all (· < limR1) &&
    qtrapTT < allOnes &&
    cp.qtDual.foldl (fun acc H => acc &&& (allOnes ^^^ xorList bitTTs H 0)) allOnes == qtrapTT
  let okTF :=
    cp.tfWits.length == (1 <<< qt.length) - 1 &&
    ((List.range cp.tfWits.length).zip cp.tfWits).all fun (k, tw) =>
      let qy := xorList qt (k + 1) 0
      let S_qy := xorList c.basisS qy 0
      match tw with
      | .deg4 wits => checkDeg4TFWits c.d c.basisS cp.qtDual S_qy wits
      | .hk α β sel ker pivs dual frees fcombs wits =>
          α < limD && β < limD &&
          S_qy == wedgePacked c.d α β &&
          sel.all (fun (side, tri) => (side == 0 || side == 1) && tripleOrdered (c.d - 1) tri) &&
          let S_a := hypRestrictAlt c.d S_q2 α
          let S_b := hypRestrictAlt c.d S_q2 β
          let rows := sel.map fun (side, tri) =>
            if side == 0 then hypD3RowOverL c.d α (d3RowPacked S_a tri)
            else hypD3RowOverL c.d β (d3RowPacked S_b tri)
          wits.length == dual.length &&
          (dual.zip wits).all (fun (E, w) => xorList rows w 0 == E) &&
          ker.all (fun v => v < limD && checkDeg3QLZero c.d S_q2 v) &&
          checkRrefDual c.d ker pivs dual frees fcombs
  let okSame :=
    checkD3HomRref c.d [S_q2] cp.k2Tris cp.k2Ker cp.k2Pivs cp.k2Dual cp.k2Frees cp.k2Fcombs cp.k2Wits &&
    (spanList cp.k2Ker [0]).tail!.all (fun mVec => cp.sameWits.any (fun e => e.mVec == mVec)) &&
    cp.sameWits.all fun e =>
      let S_d2 := d2QuadMulLin c.d S_q2 e.mVec
      let eTT_sh := shiftEdgeTT c.d allOnes eTT S_d2
      let cov6 := e.pf6Hexes.foldl (fun acc hx => acc ||| pf6TT eTT_sh hx) 0
      let covExc := e.pf4kerExcs.foldl (fun acc x => acc ||| (1 <<< x.1)) 0
      e.pf6Hexes.all (hexValid c.d) &&
      ((cov6 ||| qtrapTT ||| covExc) == allOnes) &&
      e.pf4kerExcs.all (fun (mf, q, v) =>
        mf < limR1 && checkRank4MWit c.d (xorList c.basisS mf 0 ^^^ S_d2) e.mVec (.pf4ker q v))
  let okB1 :=
    (List.range ((1 <<< qt.length) - 1)).all (fun k =>
      let qBIdx := k + 1
      xorList qt qBIdx 0 == q2 || cp.b1Other.any (fun e => e.qBIdx == qBIdx)) &&
    cp.b1Other.all fun e =>
      let qB := xorList qt e.qBIdx 0
      let S_qB := xorList c.basisS qB 0
      checkD3HomRref c.d [S_q2, S_qB] e.tris e.ker e.pivs e.dual e.frees e.fcombs e.wits &&
      (spanList e.ker [0]).all (fun sol =>
        checkDeg3QLZero c.d S_q2 (sol &&& maskD) || e.solWits.any (fun p => p.1 == sol)) &&
      e.solWits.all fun (sol, wit) =>
        let l1 := sol &&& maskD
        let lB := (sol >>> c.d) &&& maskD
        let r0 := d2QuadMulLinSWAR c.d S_q2 l1 ^^^ d2QuadMulLinSWAR c.d S_qB lB
        checkBankResWit c.d c.matBank cp.qtDual r0 [l1, lB] wit
  let sp := (spanList qt [0]).tail!
  let okB2Planes :=
    cp.quadsNz.all (quadOrdered c.d) &&
    sp.all fun q3 =>
      let S3 := xorList c.basisS q3 0
      sp.all fun q4 =>
        !(q3 < q4 && q4 < (q3 ^^^ q4)) ||
        let S4 := xorList c.basisS q4 0
        cp.quadsNz.any (fun q => deg4Packed S3 S4
          (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15)) ||
        (if q2 == q3 || q2 == q4 || q2 == (q3 ^^^ q4) then
          cp.b2a.any (fun e => e.qOth == q3 || e.qOth == q4 || e.qOth == (q3 ^^^ q4))
        else
          cp.b2b.any (fun e => e.q3 == q3 && e.q4 == q4))
  let okB2a :=
    cp.b2a.all fun e =>
      let S_o := xorList c.basisS e.qOth 0
      e.qOth != 0 && e.qOth != q2 && e.qOth < limR1 && qtrapTT.testBit e.qOth &&
      e.part < (1 <<< (2 * c.d)) &&
      checkD3PartSol c.d [S_q2, S_o] (d3QuadMulQuad S_q2 S_o) e.part &&
      checkD3HomRref c.d [S_q2, S_o] e.tris e.ker e.pivs e.dual e.frees e.fcombs e.wits &&
      (spanList e.ker [0]).all (fun off => e.solWits.any (fun p => p.1 == (e.part ^^^ off))) &&
      e.solWits.all fun (sol, pf4Qs, rk2Excs) =>
        let mVec := sol &&& maskD
        let l3 := (sol >>> c.d) &&& maskD
        let r0 := (S_q2 &&& S_o) ^^^ d2QuadMulLin c.d S_q2 mVec ^^^ d2QuadMulLin c.d S_o l3 ^^^
          wedgePacked c.d l3 mVec
        let eTT_sh := shiftEdgeTT c.d allOnes eTT r0
        let cov4 := pf4Qs.foldl (fun acc q => acc ||| pf4TT eTT_sh q) 0
        let covExc := rk2Excs.foldl (fun acc x => acc ||| (1 <<< x.1)) 0
        pf4Qs.all (quadValid c.d) &&
        ((cov4 ||| qtrapTT ||| covExc) == allOnes) &&
        rk2Excs.all (fun (mf, a, b) =>
          mf < limR1 && checkRk2Deg3Wit c.d (xorList c.basisS mf 0 ^^^ r0) S_q2 (.rk2ker a b))
  let okB2b :=
    cp.b2b.all fun e =>
      let S3 := xorList c.basisS e.q3 0
      let S4 := xorList c.basisS e.q4 0
      e.q3 < limR1 && e.q4 < limR1 && qtrapTT.testBit e.q3 && qtrapTT.testBit e.q4 &&
      e.part < (1 <<< (3 * c.d)) &&
      checkD3PartSol c.d [S_q2, S4, S3] (d3QuadMulQuad S3 S4) e.part &&
      checkD3HomRref c.d [S_q2, S4, S3] e.tris e.ker e.pivs e.dual e.frees e.fcombs e.wits &&
      (spanList e.ker [0]).all (fun off =>
        let sol := e.part ^^^ off
        checkDeg3QLZero c.d S_q2 (sol &&& maskD) || e.solWits.any (fun p => p.1 == sol)) &&
      e.solWits.all fun (sol, wit) =>
        let l1 := sol &&& maskD
        let l3 := (sol >>> c.d) &&& maskD
        let l4 := (sol >>> (2 * c.d)) &&& maskD
        let r0 := (S3 &&& S4) ^^^ d2QuadMulLinSWAR c.d S_q2 l1 ^^^ d2QuadMulLinSWAR c.d S4 l3 ^^^
          d2QuadMulLinSWAR c.d S3 l4 ^^^ wedgePackedSWAR c.d l3 l4
        checkBankResWit c.d c.matBank cp.qtDual r0 [l1] wit
  okQt && okTF && okSame && okB1 && okB2Planes && okB2a && okB2b

def checkGenL2Entry (c : GenProfileCert) (bitTTs : List Nat) (allOnes : Nat)
    (idx l1 : Nat) (e2 : GenL2Entry) : Bool :=
  let limR1 := 1 <<< c.r1
  let limD := 1 <<< c.d
  let rk2Masks := c.rk2Basis.map (·.1)
  let q2 := xorList rk2Masks idx 0
  let S_q2 := xorList c.basisS q2 0
  e2.l2 < limD &&
  let qt := rk2Masks ++ e2.qprime
  let qtrapTT := spanTT qt
  e2.qprime.all (· < limR1) &&
  e2.qtDual.all (· < limR1) &&
  qtrapTT < allOnes &&
  e2.qtDual.foldl (fun acc H => acc &&& (allOnes ^^^ xorList bitTTs H 0)) allOnes == qtrapTT &&
  (match e2.tfSpec with
   | .anf tfWits => checkFixedL1TF c.d c.basisS qt e2.qtDual S_q2 l1 tfWits
   | .tt6 zWits => checkTT6TF c.d c.basisS qt e2.qtDual S_q2 l1 e2.l2 zWits) &&
  checkFixedL1TypeL c.d c.r1 c.basisS c.matBank qt e2.qtDual q2 S_q2 l1
    (d2QuadMulLin c.d S_q2 l1 ^^^ wedgePacked c.d l1 e2.l2) []
    e2.b1Wits e2.quadsNz e2.b2Wits

def checkGenL1Entry (c : GenProfileCert) (bitTTs : List Nat) (allOnes : Nat)
    (idx : Nat) (e : GenL1Entry) : Bool :=
  let limR1 := 1 <<< c.r1
  let limD := 1 <<< c.d
  let rk2Masks := c.rk2Basis.map (·.1)
  let q2 := xorList rk2Masks idx 0
  let S_q2 := xorList c.basisS q2 0
  e.l1 < limD &&
  match e.spec with
  | .fixedL1 qprime qtDual tfWits b1Wits quadsNz b2Wits =>
      let qt := rk2Masks ++ qprime
      let qtrapTT := spanTT qt
      qprime.all (· < limR1) &&
      qtDual.all (· < limR1) &&
      qtrapTT < allOnes &&
      qtDual.foldl (fun acc H => acc &&& (allOnes ^^^ xorList bitTTs H 0)) allOnes == qtrapTT &&
      checkFixedL1TF c.d c.basisS qt qtDual S_q2 e.l1 tfWits &&
      checkFixedL1TypeL c.d c.r1 c.basisS c.matBank qt qtDual q2 S_q2 e.l1
        (d2QuadMulLin c.d S_q2 e.l1) [e.l1] b1Wits quadsNz b2Wits
  | .splitL2 l2Entries =>
      (List.range limD).all (fun l2 =>
        !(l2 ≤ (l2 ^^^ e.l1)) || l2Entries.any (fun e2 => e2.l2 == l2)) &&
      l2Entries.all (checkGenL2Entry c bitTTs allOnes idx e.l1)

def checkGenCubicT3 (c : GenProfileCert) (bitTTs : List Nat) (allOnes : Nat)
    (idx : Nat) (l1Entries : List GenL1Entry) : Bool :=
  let limD := 1 <<< c.d
  let rk2Masks := c.rk2Basis.map (·.1)
  let q2 := xorList rk2Masks idx 0
  let S_q2 := xorList c.basisS q2 0
  let okCovL1 :=
    (List.range limD).all fun l1 =>
      checkDeg3QLZero c.d S_q2 l1 || l1Entries.any (fun e => e.l1 == l1)
  okCovL1 && l1Entries.all (checkGenL1Entry c bitTTs allOnes idx)

def checkGenPlaneProf (c : GenProfileCert) (eTT : List (List Nat)) (bitTTs : List Nat)
    (allOnes : Nat) (pp : GenPlaneProf) : Bool :=
  let limR1 := 1 <<< c.r1
  let limD := 1 <<< c.d
  let maskD := limD - 1
  let rk2Masks := c.rk2Basis.map (·.1)
  let q1 := xorList rk2Masks pp.i1 0
  let q2 := xorList rk2Masks pp.i2 0
  let S1 := xorList c.basisS q1 0
  let S2 := xorList c.basisS q2 0
  let qt := rk2Masks ++ pp.qprime
  let qtrapTT := spanTT qt
  let okQt :=
    pp.qprime.all (· < limR1) &&
    pp.qtDual.all (· < limR1) &&
    qtrapTT < allOnes &&
    pp.qtDual.foldl (fun acc H => acc &&& (allOnes ^^^ xorList bitTTs H 0)) allOnes == qtrapTT
  let okTF :=
    pp.tfWits.length == (1 <<< qt.length) - 1 &&
    ((List.range pp.tfWits.length).zip pp.tfWits).all fun (k, tw) =>
      let qy := xorList qt (k + 1) 0
      let S_qy := xorList c.basisS qy 0
      match tw with
      | .deg4 wits => checkDeg4TFWits c.d c.basisS pp.qtDual S_qy wits
      | .hkPlane α β side quad =>
          α < limD && β < limD &&
          S_qy == wedgePacked c.d α β &&
          (side == 0 || side == 1) &&
          quadOrdered (c.d - 1) quad &&
          let hS := if side == 0 then α else β
          deg4Packed (hypRestrictAlt c.d S1 hS) (hypRestrictAlt c.d S2 hS)
            (quad &&& 15) ((quad >>> 4) &&& 15) ((quad >>> 8) &&& 15) ((quad >>> 12) &&& 15)
      | .hkPlaneDeg3 α β part0 sel ker pivs dual frees fcombs wits =>
          checkDeg4Zero c.d S1 S2 &&
          α < limD && β < limD &&
          S_qy == wedgePacked c.d α β &&
          part0 < (1 <<< (2 * c.d)) &&
          checkD3PartSol c.d [S2, S1] (d3QuadMulQuad S1 S2) part0 &&
          sel.all (fun (side, tri) => (side == 0 || side == 1) && tripleOrdered (c.d - 1) tri) &&
          let S1_a := hypRestrictAlt c.d S1 α
          let S2_a := hypRestrictAlt c.d S2 α
          let S1_b := hypRestrictAlt c.d S1 β
          let S2_b := hypRestrictAlt c.d S2 β
          let rows := sel.map fun (side, tri) =>
            if side == 0 then
              hypD3RowOverL c.d α (d3RowPacked S2_a tri) ||| (hypD3RowOverL c.d α (d3RowPacked S1_a tri) <<< c.d)
            else
              hypD3RowOverL c.d β (d3RowPacked S2_b tri) ||| (hypD3RowOverL c.d β (d3RowPacked S1_b tri) <<< c.d)
          wits.length == dual.length &&
          (dual.zip wits).all (fun (E, w) => xorList rows w 0 == E) &&
          ker.all (fun v => v < (1 <<< (2 * c.d)) && checkD3PartSol c.d [S2, S1] (fun _ => false) v) &&
          checkRrefDual (2 * c.d) ker pivs dual frees fcombs
  let sp := (spanList qt [0]).tail!
  let hasDisj := fun q3 q4 =>
    pp.b4Disjoint.any fun e => match e with
      | .incons a b _ => samePlane3 a b q3 q4
      | .sols a b _ _ _ _ _ _ _ _ _ => samePlane3 a b q3 q4
  let okD4 :=
    match pp.d4Spec with
    | .nz quadsSep =>
        quadsSep.all (quadOrdered c.d) &&
        quadsSep.any (fun q => deg4Packed S1 S2 (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15)) &&
        sp.all fun q3 =>
          let S3 := xorList c.basisS q3 0
          sp.all fun q4 =>
            !(q3 < q4 && q4 < (q3 ^^^ q4)) ||
            let S4 := xorList c.basisS q4 0
            quadsSep.any (fun q =>
              deg4Packed S3 S4
                (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) !=
              deg4Packed S1 S2 (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15)) ||
            samePlane3 q1 q2 q3 q4 ||
            pp.b4Inter1.any (fun e => samePlane3 e.qa e.qd q3 q4) ||
            hasDisj q3 q4
    | .zero quadsNz b4In b4Out =>
        checkDeg4Zero c.d S1 S2 &&
        quadsNz.all (quadOrdered c.d) &&
        (sp.all fun q3 =>
          let S3 := xorList c.basisS q3 0
          sp.all fun q4 =>
            !(q3 < q4 && q4 < (q3 ^^^ q4)) ||
            let S4 := xorList c.basisS q4 0
            quadsNz.any (fun q => deg4Packed S3 S4
              (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15)) ||
            samePlane3 q1 q2 q3 q4 ||
            pp.b4Inter1.any (fun e => samePlane3 e.qa e.qd q3 q4) ||
            hasDisj q3 q4) &&
        -- Branch 1a (`q4 ∈ {q1, q2, q1 ^^^ q2}`) unified `2d`-var `pf4TT` check:
        b4In.part < (1 <<< (2 * c.d)) &&
        checkD3PartSol c.d [S2, S1] (d3QuadMulQuad S1 S2) b4In.part &&
        checkD3HomRref c.d [S2, S1] b4In.tris b4In.ker b4In.pivs b4In.dual b4In.frees b4In.fcombs b4In.wits &&
        (spanList b4In.ker [0]).all (fun off => b4In.solWits.any (fun p => p.1 == (b4In.part ^^^ off))) &&
        (b4In.solWits.all fun (sol, pf4Qs) =>
          let m1 := sol &&& maskD
          let m2 := (sol >>> c.d) &&& maskD
          let r0 := (S1 &&& S2) ^^^ d2QuadMulLin c.d S2 m1 ^^^ d2QuadMulLin c.d S1 m2 ^^^ wedgePacked c.d m1 m2
          let eTT_sh := shiftEdgeTT c.d allOnes eTT r0
          let cov4 := pf4Qs.foldl (fun acc q => acc ||| pf4TT eTT_sh q) 0
          pf4Qs.all (quadValid c.d) && ((cov4 ||| qtrapTT) == allOnes)) &&
        -- Branch 1b (`q4 ∉ {q1, q2, q1 ^^^ q2}`):
        ((List.range ((1 <<< qt.length) - 1)).all fun k =>
          let q4Idx := k + 1
          let q4 := xorList qt q4Idx 0
          q4 == q1 || q4 == q2 || q4 == (q1 ^^^ q2) ||
          b4Out.any fun e => match e with | .incons i _ => i == q4Idx | .sols i _ _ _ _ _ _ _ _ _ => i == q4Idx) &&
        (b4Out.all fun e =>
          match e with
          | .incons q4Idx tris =>
              let S4 := xorList c.basisS (xorList qt q4Idx 0) 0
              checkD3Incons c.d [S2, S1, S4] (d3QuadMulQuad S1 S2) tris
          | .sols q4Idx part tris ker pivs dual frees fcombs wits solWits =>
              let S4 := xorList c.basisS (xorList qt q4Idx 0) 0
              part < (1 <<< (3 * c.d)) &&
              checkD3PartSol c.d [S2, S1, S4] (d3QuadMulQuad S1 S2) part &&
              checkD3HomRref c.d [S2, S1, S4] tris ker pivs dual frees fcombs wits &&
              (spanList ker [0]).all (fun off =>
                let sol := part ^^^ off
                let l3 := (sol >>> (2 * c.d)) &&& maskD
                checkDeg3QLZero c.d S4 l3 || solWits.any (fun p => p.1 == sol)) &&
              solWits.all fun (sol, wit) =>
                let l1 := sol &&& maskD
                let l2 := (sol >>> c.d) &&& maskD
                let l3 := (sol >>> (2 * c.d)) &&& maskD
                let r0 := (S1 &&& S2) ^^^ d2QuadMulLinSWAR c.d S2 l1 ^^^ d2QuadMulLinSWAR c.d S1 l2 ^^^
                  d2QuadMulLinSWAR c.d S4 l3 ^^^ wedgePackedSWAR c.d l1 l2
                checkBankResWit c.d c.matBank pp.qtDual r0 [l3] wit)
  let s := pp.b4Same
  let okSame :=
    checkD3HomRref c.d [S2, S1] s.tris s.ker s.pivs s.dual s.frees s.fcombs s.wits &&
    (spanList s.ker [0]).tail!.all (fun sol => s.solWits.any (fun p => p.1 == sol)) &&
    s.solWits.all fun (sol, wit) =>
      let m1 := sol &&& maskD
      let m2 := (sol >>> c.d) &&& maskD
      let r0 := d2QuadMulLinSWAR c.d S2 m1 ^^^ d2QuadMulLinSWAR c.d S1 m2
      checkBankResWit c.d c.matBank pp.qtDual r0 [m1, m2] wit
  let okInter1 :=
    pp.b4Inter1.all fun e =>
      let Sa := xorList c.basisS e.qa 0
      let Sb := xorList c.basisS e.qb 0
      let Sd := xorList c.basisS e.qd 0
      e.qa != 0 && e.qb != 0 && e.qd != 0 && e.qa != e.qb && e.qa != e.qd &&
      samePlane3 q1 q2 e.qa e.qb &&
      e.qa < limR1 && e.qb < limR1 && e.qd < limR1 &&
      qtrapTT.testBit e.qa && qtrapTT.testBit e.qd &&
      e.part < (1 <<< (3 * c.d)) &&
      checkD3PartSol c.d [Sa, Sb, Sd] (fun tri => xor (d3QuadMulQuad Sa Sb tri) (d3QuadMulQuad Sa Sd tri)) e.part &&
      checkD3HomRref c.d [Sa, Sb, Sd] e.tris e.ker e.pivs e.dual e.frees e.fcombs e.wits &&
      (spanList e.ker [0]).all (fun off => e.solWits.any (fun p => p.1 == (e.part ^^^ off))) &&
      e.solWits.all fun (sol, wit) =>
        let m2 := sol &&& maskD
        let la := (sol >>> c.d) &&& maskD
        let lap := (sol >>> (2 * c.d)) &&& maskD
        let r0 := (Sa &&& Sb) ^^^ (Sa &&& Sd) ^^^ d2QuadMulLinSWAR c.d Sa m2 ^^^
          d2QuadMulLinSWAR c.d Sb la ^^^ d2QuadMulLinSWAR c.d Sd lap ^^^ wedgePackedSWAR c.d la m2
        checkBankResWit c.d c.matBank pp.qtDual r0 [la ^^^ lap] wit
  let okDisj :=
    pp.b4Disjoint.all fun e =>
      match e with
      | .incons q3 q4 tris =>
          let S3 := xorList c.basisS q3 0
          let S4 := xorList c.basisS q4 0
          q3 < limR1 && q4 < limR1 && qtrapTT.testBit q3 && qtrapTT.testBit q4 &&
          checkD3Incons c.d [S2, S1, S4, S3] (fun tri => xor (d3QuadMulQuad S1 S2 tri) (d3QuadMulQuad S3 S4 tri)) tris
      | .sols q3 q4 part tris ker pivs dual frees fcombs wits solWits =>
          let S3 := xorList c.basisS q3 0
          let S4 := xorList c.basisS q4 0
          q3 < limR1 && q4 < limR1 && qtrapTT.testBit q3 && qtrapTT.testBit q4 &&
          part < (1 <<< (4 * c.d)) &&
          checkD3PartSol c.d [S2, S1, S4, S3] (fun tri => xor (d3QuadMulQuad S1 S2 tri) (d3QuadMulQuad S3 S4 tri)) part &&
          checkD3HomRref c.d [S2, S1, S4, S3] tris ker pivs dual frees fcombs wits &&
          (spanList ker [0]).all (fun off => solWits.any (fun p => p.1 == (part ^^^ off))) &&
          solWits.all fun (sol, wit) =>
            let l1 := sol &&& maskD
            let l2 := (sol >>> c.d) &&& maskD
            let l3 := (sol >>> (2 * c.d)) &&& maskD
            let l4 := (sol >>> (3 * c.d)) &&& maskD
            let r0 := (S1 &&& S2) ^^^ (S3 &&& S4) ^^^ d2QuadMulLinSWAR c.d S2 l1 ^^^ d2QuadMulLinSWAR c.d S1 l2 ^^^
              d2QuadMulLinSWAR c.d S4 l3 ^^^ d2QuadMulLinSWAR c.d S3 l4 ^^^ wedgePackedSWAR c.d l1 l2 ^^^ wedgePackedSWAR c.d l3 l4
            checkBankResWit c.d c.matBank pp.qtDual r0 [] wit
  okQt && okTF && okD4 && okSame && okInter1 && okDisj

def checkGenProfileHeader (c : GenProfileCert) (eTT : List (List Nat)) (bitTTs : List Nat) (allOnes : Nat) : Bool :=
  if !(1 ≤ c.d && c.d ≤ 8 && 1 ≤ c.r1 && c.r1 ≤ 10 &&
       c.basisS.length == c.r1 && 1 ≤ c.rk2Basis.length && c.rk2Basis.length ≤ 5) then false
  else if !(c.basisS.all (isPackedAltMat c.d)) then false
  else if !(c.matBank.allValid c.d c.r1 c.basisS) then false
  else
  let limR1 := 1 <<< c.r1
  let limD := 1 <<< c.d
  let nzTT := eTT.foldl (fun acc row => row.foldl (fun a x => a ||| x) acc) 0
  if nzTT != (allOnes ^^^ 1) then false
  else
  let rk2Masks := c.rk2Basis.map (·.1)
  let okRk2 := c.rk2Basis.all fun (cj, aj, bj) =>
    cj < limR1 && 0 < aj && aj < limD && 0 < bj && bj < limD &&
    xorList c.basisS cj 0 == wedgePacked c.d aj bj
  let okRk2Indep := (spanList rk2Masks [0]).tail!.all (· != 0)
  let qstarTT := spanTT rk2Masks
  let okM4Valid := c.m4.all (quadValid c.d)
  let pf4Cov := c.m4.foldl (fun acc q => acc ||| pf4TT eTT q) 0
  if !(okRk2 && okRk2Indep && qstarTT < allOnes && okM4Valid && ((pf4Cov ||| qstarTT) == allOnes)) then false
  else
  let okM6Valid := c.m6.all (hexValid c.d)
  if !okM6Valid then false
  else
  let covM6 := c.m6.foldl (fun acc q => acc ||| pf6TT eTT q) 0
  let maskD := limD - 1
  match c.case1 with
    | .univ lam =>
        0 < lam && lam < limR1 &&
        rk2Masks.all (fun b => !parityNat c.r1 (lam &&& b) false) &&
        ((covM6 ||| (allOnes ^^^ xorList bitTTs lam 0)) == allOnes)
    | .ch1 lam0 rk4Out ch1Planes =>
        let rk4TT := rk4Out.foldl (fun acc e => acc ||| (1 <<< e.1)) 0
        let rk4Packed := rk4Out.map fun e => (e.1, xorList c.basisS e.1 0)
        let lookupSm (m : Nat) : Nat :=
          match rk4Packed.find? (fun p => p.1 == m) with | some p => p.2 | none => 0
        let wedgeBST := NatBST.ofList (ch1Planes.map fun (u, v, _, _) => wedgePacked c.d u v)
        let okRk4 := rk4Out.all fun (m, b4, colMasks) =>
          let Sm := lookupSm m
          m < limR1 && b4.length == 4 && b4.all (· < limD) && colMasks.length == c.d &&
          ((List.range c.d).zip colMasks).all (fun (j, cm) => ((Sm >>> (j <<< 4)) &&& maskD) == xorList b4 cm 0) &&
          let sp := (spanList b4 [0]).tail!
          sp.all fun x => sp.all fun y =>
            !(x < y && y < (x ^^^ y)) || wedgeBST.mem (wedgePacked c.d x y)
        let okPlanes := ch1Planes.all fun (u, v, lamp, kl) =>
          let Sg := wedgePacked c.d u v
          u < limD && v < limD && 0 < lamp && lamp < limR1 &&
          rk2Masks.all (fun b => !parityNat c.r1 (lamp &&& b) false) &&
          rk4Out.all fun (m, _, _) =>
            !parityNat c.r1 (lamp &&& m) false ||
            kl.any fun (m', q) => m' == m && quadValid c.d q && pf4Packed (lookupSm m ^^^ Sg) q
        0 < lam0 && lam0 < limR1 &&
        rk2Masks.all (fun b => !parityNat c.r1 (lam0 &&& b) false) &&
        ((covM6 ||| qstarTT ||| rk4TT) == allOnes) && okRk4 && okPlanes

def checkGenProfileCert (c : GenProfileCert) : Bool :=
  let bitTTs := (List.range c.r1).map (bitTT c.r1)
  let eTT := mkEdgeTT c.d c.basisS bitTTs
  let allOnes := (1 <<< (1 <<< c.r1)) - 1
  if !(checkGenProfileHeader c eTT bitTTs allOnes) then false
  else
  let nCubics := (1 <<< c.rk2Basis.length) - 1
  let okCubics :=
    c.cubicProfs.length == nCubics &&
    ((List.range nCubics).zip c.cubicProfs).all fun (k, cp) =>
      cp.idx == k + 1 &&
      match cp.spec with
      | .tier2 t2 => checkGenCubicT2 c eTT bitTTs allOnes cp.idx t2
      | .tier3 l1s => checkGenCubicT3 c bitTTs allOnes cp.idx l1s
  if !okCubics then false
  else
  let canonPairs := canonicalPlanePairsK c.rk2Basis.length
  let okPlanes :=
    c.planeProfs.length == canonPairs.length &&
    (canonPairs.zip c.planeProfs).all fun (p, pp) =>
      pp.i1 == p.1 && pp.i2 == p.2 &&
      checkGenPlaneProf c eTT bitTTs allOnes pp
  okPlanes

theorem bool_and_true_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

theorem list_all_nil_true {α : Type*} {f : α → Bool} : ([] : List α).all f = true := rfl

theorem list_all_cons_true {α : Type*} {f : α → Bool} {x : α} {xs : List α}
    (hx : f x = true) (hxs : xs.all f = true) : (x :: xs).all f = true := by
  simp [hx, hxs]

theorem list_all_append_true {α : Type*} {f : α → Bool} {xs ys : List α}
    (hx : xs.all f = true) (hy : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append, hx, hy]; rfl

theorem list_zip_all_of_eq {α β : Type*} {f : α × β → Bool} {xs xs' : List α} {ys : List β}
    (hxs : xs = xs') (hall : (xs'.zip ys).all f = true) : (xs.zip ys).all f = true :=
  hxs ▸ hall

theorem list_zip_all_nil_true {α β : Type*} {f : α × β → Bool} :
    (([] : List α).zip ([] : List β)).all f = true := rfl

theorem list_zip_all_cons_true {α β : Type*} {f : α × β → Bool} {a : α} {xs : List α} {b : β} {ys : List β}
    (h : f (a, b) = true) (hs : (xs.zip ys).all f = true) : ((a :: xs).zip (b :: ys)).all f = true := by
  simp [h, hs]

theorem checkGenL1Entry_splitL2_of_parts (c : GenProfileCert) (bitTTs : List Nat) (allOnes : Nat)
    (idx l1 : Nat) (l2Entries : List GenL2Entry)
    (hl1 : (l1 < (1 <<< c.d)) = true)
    (hCov : ((List.range (1 <<< c.d)).all fun l2 =>
      !(l2 ≤ (l2 ^^^ l1)) || l2Entries.any (fun e2 => e2.l2 == l2)) = true)
    (hAll : l2Entries.all (checkGenL2Entry c bitTTs allOnes idx l1) = true) :
    checkGenL1Entry c bitTTs allOnes idx ⟨l1, .splitL2 l2Entries⟩ = true := by
  unfold checkGenL1Entry
  simp [hl1, hCov, hAll]

theorem checkGenCubicT3_of_parts (c : GenProfileCert) (bitTTs : List Nat) (allOnes : Nat)
    (idx : Nat) (l1Entries : List GenL1Entry)
    (hCov : ((List.range (1 <<< c.d)).all fun l1 =>
      checkDeg3QLZero c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) idx 0) 0) l1 ||
        l1Entries.any (fun e => e.l1 == l1)) = true)
    (hEntries : l1Entries.all (checkGenL1Entry c bitTTs allOnes idx) = true) :
    checkGenCubicT3 c bitTTs allOnes idx l1Entries = true := by
  unfold checkGenCubicT3
  simp [hCov, hEntries]

def checkGenCubicItem (c : GenProfileCert) (eTT : List (List Nat)) (bitTTs : List Nat) (allOnes : Nat) :
    Nat × GenCubicProf → Bool
  | (k, cp) =>
      cp.idx == k + 1 &&
      match cp.spec with
      | .tier2 t2 => checkGenCubicT2 c eTT bitTTs allOnes cp.idx t2
      | .tier3 l1s => checkGenCubicT3 c bitTTs allOnes cp.idx l1s

def checkGenPlaneItem (c : GenProfileCert) (eTT : List (List Nat)) (bitTTs : List Nat) (allOnes : Nat) :
    (Nat × Nat) × GenPlaneProf → Bool
  | (p, pp) =>
      pp.i1 == p.1 && pp.i2 == p.2 &&
      checkGenPlaneProf c eTT bitTTs allOnes pp

theorem checkGenCubicItem_tier3 (c : GenProfileCert) (eTT : List (List Nat)) (bitTTs : List Nat)
    (allOnes k : Nat) (l1s : List GenL1Entry)
    (h : checkGenCubicT3 c bitTTs allOnes (k + 1) l1s = true) :
    checkGenCubicItem c eTT bitTTs allOnes (k, ⟨k + 1, .tier3 l1s⟩) = true := by
  simp [checkGenCubicItem, h]

theorem checkGenProfileCert_of_parts (c : GenProfileCert)
    (bitTTs : List Nat) (eTT : List (List Nat)) (allOnes : Nat)
    (hBit : (List.range c.r1).map (bitTT c.r1) = bitTTs)
    (hETT : mkEdgeTT c.d c.basisS bitTTs = eTT)
    (hOnes : (1 <<< (1 <<< c.r1)) - 1 = allOnes)
    (hHdr : checkGenProfileHeader c eTT bitTTs allOnes = true)
    (hCLen : (c.cubicProfs.length == (1 <<< c.rk2Basis.length) - 1) = true)
    (hCAll : ((List.range ((1 <<< c.rk2Basis.length) - 1)).zip c.cubicProfs).all
      (checkGenCubicItem c eTT bitTTs allOnes) = true)
    (hPLen : (c.planeProfs.length == (canonicalPlanePairsK c.rk2Basis.length).length) = true)
    (hPAll : ((canonicalPlanePairsK c.rk2Basis.length).zip c.planeProfs).all
      (checkGenPlaneItem c eTT bitTTs allOnes) = true) :
    checkGenProfileCert c = true := by
  unfold checkGenProfileCert
  dsimp only
  rw [hBit, hETT, hOnes]
  have hCAll' : (((List.range ((1 <<< c.rk2Basis.length) - 1)).zip c.cubicProfs).all fun (k, cp) =>
      cp.idx == k + 1 &&
      match cp.spec with
      | .tier2 t2 => checkGenCubicT2 c eTT bitTTs allOnes cp.idx t2
      | .tier3 l1s => checkGenCubicT3 c bitTTs allOnes cp.idx l1s) = true := hCAll
  have hPAll' : (((canonicalPlanePairsK c.rk2Basis.length).zip c.planeProfs).all fun (p, pp) =>
      pp.i1 == p.1 && pp.i2 == p.2 &&
      checkGenPlaneProf c eTT bitTTs allOnes pp) = true := hPAll
  simp [hHdr, hCLen, hCAll', hPLen, hPAll']

def checkRestrictedMulMatchGen (na nb : ℕ) (h : Option ℕ) (c : GenProfileCert)
    (basisCoords outCoords : List Nat) : Bool :=
  let dSub := match h with | none => na + nb | some _ => na + nb - 1
  let rawAlts := rawRestrictedMulAlts na nb h
  c.d == dSub &&
  basisCoords.length == c.basisS.length &&
  (c.basisS.zip basisCoords).all (fun (S, m) => xorList rawAlts m 0 == S) &&
  outCoords.length == rawAlts.length &&
  (rawAlts.zip outCoords).all (fun (R, m) => xorList c.basisS m 0 == R)

def checkRestrictedLagMatchGen (lid : Fin 3) (h3 : Option ℕ) (c : GenProfileCert)
    (basisCoords outCoords : List Nat) : Bool :=
  let dSub := match h3 with | none => 7 | some _ => 6
  let rawAlts := rawRestrictedLagAlts lid h3
  c.d == dSub &&
  basisCoords.length == c.basisS.length &&
  (c.basisS.zip basisCoords).all (fun (S, m) => xorList rawAlts m 0 == S) &&
  outCoords.length == rawAlts.length &&
  (rawAlts.zip outCoords).all (fun (R, m) => xorList c.basisS m 0 == R)

def genAmbientSubspace (c : GenProfileCert) : Submodule (ZMod 2) (F2Fun c.d) :=
  affineSubspace c.d ⊔ Submodule.span (ZMod 2)
    (Set.range fun j : Fin c.basisS.length => quadFunOfAlt (natToAltMat c.d c.basisS[j.val]))

def genQstarP (c : GenProfileCert) : List Nat :=
  (c.rk2Basis.map (·.1)).map fun m => xorList c.basisS m 0

def genQstarSpace (c : GenProfileCert) : Submodule (ZMod 2) (F2Fun c.d) :=
  affineSubspace c.d ⊔ Submodule.span (ZMod 2)
    (Set.range fun j : Fin (genQstarP c).length => quadFunOfAlt (natToAltMat c.d (genQstarP c)[j.val]))

def genQtP (c : GenProfileCert) (qprime : List Nat) : List Nat :=
  (c.rk2Basis.map (·.1) ++ qprime).map fun m => xorList c.basisS m 0

def genQtrapSpace (c : GenProfileCert) (qprime : List Nat) : Submodule (ZMod 2) (F2Fun c.d) :=
  affineSubspace c.d ⊔ Submodule.span (ZMod 2)
    (Set.range fun j : Fin (genQtP c qprime).length => quadFunOfAlt (natToAltMat c.d (genQtP c qprime)[j.val]))

/-! ## Section 3: Pure-Kernel Soundness Engine for `GenProfileCert` -/

private theorem gen_mem_quadSpan_iff {d : ℕ} (xs : List Nat) (f : F2Fun d) :
    f ∈ affineSubspace d ⊔ Submodule.span (ZMod 2) (Set.range fun j : Fin xs.length =>
      quadFunOfAlt (natToAltMat d (xs[j.val]'j.isLt))) ↔
    ∃ idx < 2 ^ xs.length, ∃ a ∈ affineSubspace d,
      f = quadFunOfAlt (natToAltMat d (xorList xs idx 0)) + a := by
  constructor
  · intro hf
    rw [Submodule.mem_sup] at hf
    rcases hf with ⟨a, ha, q, hq, rfl⟩
    have hq_ex : ∃ idx < 2 ^ xs.length, q = quadFunOfAlt (natToAltMat d (xorList xs idx 0)) := by
      refine Submodule.span_induction
        (p := fun u _ => ∃ idx < 2 ^ xs.length, u = quadFunOfAlt (natToAltMat d (xorList xs idx 0)))
        ?_ ?_ ?_ ?_ hq
      · rintro _ ⟨j, rfl⟩
        refine ⟨1 <<< j.val, ?_, ?_⟩
        · simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) j.isLt
        · rw [xorList_two_pow xs j.val j.isLt]
      · refine ⟨0, Nat.two_pow_pos _, ?_⟩
        have hx0 : xorList xs 0 0 = 0 := by cases xs <;> rfl
        rw [hx0, natToAltMat_zero, quadFunOfAlt_zero]
      · rintro u₁ u₂ _ _ ⟨i₁, hi₁, rfl⟩ ⟨i₂, hi₂, rfl⟩
        exact ⟨i₁ ^^^ i₂, Nat.xor_lt_two_pow hi₁ hi₂, by rw [xorList_xor, natToAltMat_xor, quadFunOfAlt_add]⟩
      · rintro r u _ ⟨i, hi, rfl⟩
        rcases z2_eq_zero_or_one r with rfl | rfl
        · refine ⟨0, Nat.two_pow_pos _, ?_⟩
          have hx0 : xorList xs 0 0 = 0 := by cases xs <;> rfl
          rw [zero_smul, hx0, natToAltMat_zero, quadFunOfAlt_zero]
        · exact ⟨i, hi, by simp⟩
    rcases hq_ex with ⟨idx, hidx, rfl⟩
    exact ⟨idx, hidx, a, ha, add_comm _ _⟩
  · rintro ⟨idx, _, a, ha, rfl⟩
    exact Submodule.add_mem _ (Submodule.mem_sup_right (quadFunOfAlt_xorList_mem_span xs idx))
      (Submodule.mem_sup_left ha)

private theorem gen_mem_ambient_iff (c : GenProfileCert) (hbLen : c.basisS.length = c.r1) (f : F2Fun c.d) :
    f ∈ genAmbientSubspace c ↔
    ∃ m < 2 ^ c.r1, ∃ a ∈ affineSubspace c.d,
      f = quadFunOfAlt (natToAltMat c.d (xorList c.basisS m 0)) + a := by
  unfold genAmbientSubspace
  rw [gen_mem_quadSpan_iff, hbLen]

private theorem gen_inj (c : GenProfileCert) (hbLen : c.basisS.length = c.r1)
    (hinj : (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))).foldl
      (fun acc row => row.foldl (· ||| ·) acc) 0 = ((1 <<< (1 <<< c.r1)) - 1) ^^^ 1) :
    ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0 := by
  intro m hm hzero
  by_contra hmne
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hmne
  have hm_ltN : m < 1 <<< c.r1 := by simpa [Nat.shiftLeft_eq] using hm
  have hbit_true : ((mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))).foldl
      (fun acc (row : List Nat) => row.foldl (· ||| ·) acc) 0).testBit m = true := by
    rw [hinj, Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
        decide_eq_true hm_ltN]
    cases m with
    | zero => omega
    | succ m' => rw [Nat.testBit_succ]; simp
  have hfold_rows : ∀ (rows : List (List Nat)) (acc : Nat),
      (rows.foldl (fun a (row : List Nat) => row.foldl (· ||| ·) a) acc).testBit m = true ↔
      acc.testBit m = true ∨ ∃ row ∈ rows, ∃ e ∈ row, e.testBit m = true := by
    intro rows
    induction rows with
    | nil => intro acc; simp
    | cons r rs ih =>
        intro acc
        simp only [List.foldl_cons, ih, List.mem_cons]
        rw [foldl_or_testBit (fun x : Nat => x) r acc m]
        constructor
        · rintro ((ha | ⟨e, he, hte⟩) | ⟨row, hrow, e, he, hte⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨r, Or.inl rfl, e, he, hte⟩
          · exact Or.inr ⟨row, Or.inr hrow, e, he, hte⟩
        · rintro (ha | ⟨row, rfl | hrow, e, he, hte⟩)
          · exact Or.inl (Or.inl ha)
          · exact Or.inl (Or.inr ⟨e, he, hte⟩)
          · exact Or.inr ⟨row, hrow, e, he, hte⟩
  rw [hfold_rows] at hbit_true
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hbit_true
  rcases hbit_true with ⟨row, hrow_mem, e, he_mem, hte⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow_mem
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he_mem
  have hlen_eTT : (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))).length = c.d := by
    simp [mkEdgeTT]
  have hi_d : i < c.d := hlen_eTT ▸ hi
  have hj_d : j < c.d := by
    have : ((mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1)))[i]'hi).length = c.d := by
      simp [mkEdgeTT]
    exact this ▸ hj
  have hget_eq : ((mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1)))[i]'hi)[j]'hj =
      (((mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))).getD i []).getD j 0) := by
    have hi' : (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))).getD i [] =
        (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1)))[i]'hi := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    rw [hi', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  rw [hget_eq, mkEdgeTT_testBit hbLen hi_d hj_d hm] at hte
  have hmat := congrFun (congrFun hzero ⟨i, hi_d⟩) ⟨j, hj_d⟩
  simp only [natToAltMat, Matrix.of_apply, Matrix.zero_apply, hte, ↓reduceIte] at hmat
  exact absurd hmat (by decide)

private theorem gen_coord_unique (c : GenProfileCert)
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    {m₁ m₂ : ℕ} (hm₁ : m₁ < 2 ^ c.r1) (hm₂ : m₂ < 2 ^ c.r1)
    (heq : natToAltMat c.d (xorList c.basisS m₁ 0) = natToAltMat c.d (xorList c.basisS m₂ 0)) :
    m₁ = m₂ := by
  have h0 : natToAltMat c.d (xorList c.basisS (m₁ ^^^ m₂) 0) = 0 := by
    rw [xorList_xor, natToAltMat_xor, heq]
    ext i j; simp [MulMCFiniteLadder.z2_add_self]
  have hx0 := hinj (m₁ ^^^ m₂) (Nat.xor_lt_two_pow hm₁ hm₂) h0
  apply Nat.eq_of_testBit_eq; intro k
  have hk := congrArg (fun n => n.testBit k) hx0
  rw [Nat.testBit_xor, Nat.zero_testBit] at hk
  cases h1 : m₁.testBit k <;> cases h2 : m₂.testBit k <;> simp [h1, h2] at hk ⊢

private theorem gen_altMat_of_rep (c : GenProfileCert)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    {f a : F2Fun c.d} {m : ℕ} (ha : a ∈ affineSubspace c.d)
    (hf : f = quadFunOfAlt (natToAltMat c.d (xorList c.basisS m 0)) + a) :
    altMat f = natToAltMat c.d (xorList c.basisS m 0) := by
  rw [hf, altMat_add, altMat_eq_zero_of_affine ha, add_zero,
      altMat_quadFunOfAlt (isAltMat_xorList hbAlt m)]

private theorem gen_rk2Closure_eq_qstar (c : GenProfileCert) (hd : c.d ≤ 16)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hokRk2 : c.rk2Basis.all (fun (cj, aj, bj) =>
      cj < (1 <<< c.r1) && 0 < aj && aj < (1 <<< c.d) && 0 < bj && bj < (1 <<< c.d) &&
      xorList c.basisS cj 0 == wedgePacked c.d aj bj) = true)
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : (c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1))) = (1 <<< (1 <<< c.r1)) - 1) :
    rk2Closure (genAmbientSubspace c) = genQstarSpace c := by
  have hqlen : (genQstarP c).length = c.rk2Basis.length := by simp [genQstarP]
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro f ⟨hfA, a, b, ha, hb, rfl⟩
    obtain ⟨m, hm, aff, haff, hrep⟩ := (gen_mem_ambient_iff c hbLen (a * b)).mp hfA
    have halt := gen_altMat_of_rep c hbAlt haff hrep
    have hrk2 : HasAltRankLe 2 (altMat (a * b)) := hasAltRankLe_aff_mul_aff ha hb
    have hbit := congrArg (fun n => n.testBit m) hm4Cov
    have hm_ltN : m < 1 <<< c.r1 := by simpa [Nat.shiftLeft_eq] using hm
    rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
        decide_eq_true hm_ltN, Bool.or_eq_true] at hbit
    rcases hbit with hpf | hqs
    · exfalso
      rw [foldl_or_testBit] at hpf
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hpf
      rcases hpf with ⟨q, hq_mem, hq_bit⟩
      have hq_val := List.all_eq_true.mp hm4Valid q hq_mem
      have hpf_z2 := pf4TT_testBit hbLen hq_val hm
      rw [hq_bit, ← halt] at hpf_z2
      simp only [↓reduceIte] at hpf_z2
      have h4 := four_le_finrank_colSpace_of_pfaff4_ne_zero (altMat_isAltMat (a * b))
        (by rw [← hpf_z2]; decide)
      unfold HasAltRankLe at hrk2; omega
    · rw [spanTT_testBit] at hqs
      rcases hqs with ⟨idx, hidx, rfl⟩
      rw [SetLike.mem_coe, gen_mem_quadSpan_iff]
      refine ⟨idx, by simpa [genQstarP] using hidx, aff, haff, ?_⟩
      rw [hrep, genQstarP, xorList_xorList_map]
      have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
      rw [hx0, Nat.zero_xor]
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hj' : j.val < c.rk2Basis.length := by rw [← hqlen]; exact j.isLt
    have hok := List.all_eq_true.mp hokRk2 _ (List.getElem_mem hj')
    rcases hrel : c.rk2Basis[j.val]'hj' with ⟨cj, aj, bj⟩
    rw [hrel] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.shiftLeft_eq, Nat.one_mul] at hok
    rcases hok with ⟨⟨⟨⟨⟨hcj, _⟩, haj⟩, _⟩, hbj⟩, hSj⟩
    have hget : (genQstarP c)[j.val]'j.isLt = xorList c.basisS cj 0 := by
      simp [genQstarP, hrel]
    have hprod_eq : quadFunOfAlt (natToAltMat c.d ((genQstarP c)[j.val]'j.isLt)) =
        linForm (natToVec c.d aj) * linForm (natToVec c.d bj) +
        linForm (hadamardVec (natToVec c.d aj) (natToVec c.d bj)) := by
      rw [hget, hSj, natToAltMat_wedgePacked hd haj hbj, linForm_mul_linForm_eq, add_assoc, f2fun_add_self, add_zero]
    have hq_memA : quadFunOfAlt (natToAltMat c.d ((genQstarP c)[j.val]'j.isLt)) ∈ genAmbientSubspace c := by
      rw [gen_mem_ambient_iff c hbLen]
      exact ⟨cj, hcj, 0, Submodule.zero_mem _, by rw [hget, add_zero]⟩
    have hprod_memA : linForm (natToVec c.d aj) * linForm (natToVec c.d bj) ∈ genAmbientSubspace c := by
      have : linForm (natToVec c.d aj) * linForm (natToVec c.d bj) =
          quadFunOfAlt (natToAltMat c.d ((genQstarP c)[j.val]'j.isLt)) +
          linForm (hadamardVec (natToVec c.d aj) (natToVec c.d bj)) := by
        rw [hprod_eq, add_assoc, f2fun_add_self, add_zero]
      rw [this]
      exact Submodule.add_mem _ hq_memA (Submodule.mem_sup_left (linForm_mem_affineSubspace _))
    dsimp only; rw [SetLike.mem_coe, hprod_eq]
    exact Submodule.add_mem _
      (Submodule.mem_sup_right (Submodule.subset_span ⟨hprod_memA, _, _, linForm_mem_affineSubspace _, linForm_mem_affineSubspace _, rfl⟩))
      (Submodule.mem_sup_left (linForm_mem_affineSubspace _))

private theorem gen_qtrap_le_ambient (c : GenProfileCert) (qprime : List Nat) :
    genQtrapSpace c qprime ≤ genAmbientSubspace c := by
  apply sup_le le_sup_left
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  have hget : (genQtP c qprime)[j.val]'j.isLt =
      xorList c.basisS ((c.rk2Basis.map (·.1) ++ qprime)[j.val]'(by simpa [genQtP] using j.isLt)) 0 :=
    List.getElem_map _
  dsimp only; rw [SetLike.mem_coe, hget]
  exact Submodule.mem_sup_right (quadFunOfAlt_xorList_mem_span c.basisS _)

private theorem gen_qstar_le_qtrap (c : GenProfileCert) (qprime : List Nat) :
    genQstarSpace c ≤ genQtrapSpace c qprime := by
  apply sup_le le_sup_left
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  have hj_lt : j.val < (c.rk2Basis.map (·.1)).length := by
    simpa [genQstarP] using j.isLt
  have hj_qt : j.val < (genQtP c qprime).length := by
    rw [genQtP, List.length_map, List.length_append]
    omega
  have hget : (genQtP c qprime)[j.val]'hj_qt = (genQstarP c)[j.val]'j.isLt := by
    have h1 : (genQtP c qprime)[j.val]'hj_qt =
        xorList c.basisS ((c.rk2Basis.map (·.1) ++ qprime)[j.val]'(by rw [List.length_append]; omega)) 0 :=
      List.getElem_map _
    have h2 : (genQstarP c)[j.val]'j.isLt =
        xorList c.basisS ((c.rk2Basis.map (·.1))[j.val]'hj_lt) 0 :=
      List.getElem_map _
    rw [h1, h2, List.getElem_append_left hj_lt]
  dsimp only; rw [SetLike.mem_coe, ← hget]
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨j.val, hj_qt⟩, rfl⟩)

private theorem gen_qtrap_iff (c : GenProfileCert) (qprime qtDual : List Nat)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hQpLt : ∀ m ∈ qprime, m < 2 ^ c.r1)
    (hDualEq : qtDual.foldl (fun acc H => acc &&& (((1 <<< (1 <<< c.r1)) - 1) ^^^ xorList ((List.range c.r1).map (bitTT c.r1)) H 0))
        ((1 <<< (1 <<< c.r1)) - 1) = spanTT (c.rk2Basis.map (·.1) ++ qprime)) :
    ∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 →
      f ∈ genAmbientSubspace c → altMat f = natToAltMat c.d (xorList c.basisS m 0) →
      (f ∈ genQtrapSpace c qprime ↔ (spanTT (c.rk2Basis.map (·.1) ++ qprime)).testBit m = true) ∧
      (f ∈ genQtrapSpace c qprime ↔ ∀ H ∈ qtDual, parityNat c.r1 (H &&& m) false = false) ∧
      (f ∈ genQstarSpace c ↔ (spanTT (c.rk2Basis.map (·.1))).testBit m = true) := by
  intro f m hm hfA halt
  have hqt_lt : ∀ x ∈ c.rk2Basis.map (·.1) ++ qprime, x < 2 ^ c.r1 := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · exact hRk2Lt x h1
    · exact hQpLt x h2
  have hqtrap_span : f ∈ genQtrapSpace c qprime ↔ (spanTT (c.rk2Basis.map (·.1) ++ qprime)).testBit m = true := by
    rw [genQtrapSpace, gen_mem_quadSpan_iff, spanTT_testBit]
    constructor
    · rintro ⟨idx, hidx, a, ha, hrep⟩
      have hidx' : idx < 2 ^ (c.rk2Basis.map (·.1) ++ qprime).length := by
        simpa [genQtP] using hidx
      have hrep_m : natToAltMat c.d (xorList c.basisS m 0) =
          natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1) ++ qprime) idx 0) 0) := by
        rw [← halt, hrep, altMat_add, altMat_eq_zero_of_affine ha, add_zero,
            altMat_quadFunOfAlt (isAltMat_xorList (fun S hS => by
              simp only [genQtP, List.mem_map] at hS; rcases hS with ⟨x, _, rfl⟩; exact isAltMat_xorList hbAlt x) idx),
            genQtP, xorList_xorList_map]
        have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
        rw [hx0, Nat.zero_xor]
      have hm_eq := gen_coord_unique c hinj hm
        (xorList_lt_two_pow _ idx 0 hqt_lt (Nat.two_pow_pos _)) hrep_m
      exact ⟨idx, hidx', hm_eq⟩
    · rintro ⟨idx, hidx, rfl⟩
      obtain ⟨m', hm', a, ha, hrep⟩ := (gen_mem_ambient_iff c hbLen f).mp hfA
      have halt' := gen_altMat_of_rep c hbAlt ha hrep
      have hm_eq := gen_coord_unique c hinj hm' hm (halt'.symm.trans halt)
      subst hm_eq
      refine ⟨idx, by simpa [genQtP] using hidx, a, ha, ?_⟩
      rw [hrep, genQtP, xorList_xorList_map]
      have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
      rw [hx0, Nat.zero_xor]
  have hqstar_span : f ∈ genQstarSpace c ↔ (spanTT (c.rk2Basis.map (·.1))).testBit m = true := by
    rw [genQstarSpace, gen_mem_quadSpan_iff, spanTT_testBit]
    constructor
    · rintro ⟨idx, hidx, a, ha, hrep⟩
      have hidx' : idx < 2 ^ (c.rk2Basis.map (·.1)).length := by simpa [genQstarP] using hidx
      have hrep_m : natToAltMat c.d (xorList c.basisS m 0) =
          natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) idx 0) 0) := by
        rw [← halt, hrep, altMat_add, altMat_eq_zero_of_affine ha, add_zero,
            altMat_quadFunOfAlt (isAltMat_xorList (fun S hS => by
              simp only [genQstarP, List.mem_map] at hS; rcases hS with ⟨x, _, rfl⟩; exact isAltMat_xorList hbAlt x) idx),
            genQstarP, xorList_xorList_map]
        have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
        rw [hx0, Nat.zero_xor]
      have hm_eq := gen_coord_unique c hinj hm
        (xorList_lt_two_pow _ idx 0 hRk2Lt (Nat.two_pow_pos _)) hrep_m
      exact ⟨idx, hidx', hm_eq⟩
    · rintro ⟨idx, hidx, rfl⟩
      obtain ⟨m', hm', a, ha, hrep⟩ := (gen_mem_ambient_iff c hbLen f).mp hfA
      have halt' := gen_altMat_of_rep c hbAlt ha hrep
      have hm_eq := gen_coord_unique c hinj hm' hm (halt'.symm.trans halt)
      subst hm_eq
      refine ⟨idx, by simpa [genQstarP] using hidx, a, ha, ?_⟩
      rw [hrep, genQstarP, xorList_xorList_map]
      have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
      rw [hx0, Nat.zero_xor]
  refine ⟨hqtrap_span, ?_, hqstar_span⟩
  rw [hqtrap_span, ← hDualEq, foldl_and_testBit]
  have hm_ltN : m < 1 <<< c.r1 := by simpa [Nat.shiftLeft_eq] using hm
  have hall_m : ((1 <<< (1 <<< c.r1)) - 1).testBit m = true := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hm_ltN
  simp only [hall_m, true_and]
  refine forall_congr' fun H => imp_congr_right fun _ => ?_
  rw [Nat.testBit_xor, hall_m, xorList_bitTTs_testBit hm]
  cases parityNat c.r1 (H &&& m) false <;> decide

/-! #### 3.3.2 Case 1 (`u * v ∈ Poly_2(d)`) for `GenProfileCert` -/

private def t2KerLam (c : GenProfileCert) (lam : Nat) : Submodule (ZMod 2) (F2Fun c.d) where
  carrier := {f : F2Fun c.d | ∃ m < 2 ^ c.r1, ∃ a ∈ affineSubspace c.d,
    f = quadFunOfAlt (natToAltMat c.d (xorList c.basisS m 0)) + a ∧
    parityNat c.r1 (lam &&& m) false = false}
  zero_mem' := ⟨0, Nat.two_pow_pos _, 0, Submodule.zero_mem _, by
    have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
    rw [hx0, natToAltMat_zero, quadFunOfAlt_zero, add_zero],
    by cases c.r1 <;> simp [parityNat]⟩
  add_mem' := by
    rintro _ _ ⟨m₁, hm₁, a₁, ha₁, rfl, hp₁⟩ ⟨m₂, hm₂, a₂, ha₂, rfl, hp₂⟩
    refine ⟨m₁ ^^^ m₂, Nat.xor_lt_two_pow hm₁ hm₂, a₁ + a₂, Submodule.add_mem _ ha₁ ha₂, ?_, ?_⟩
    · rw [xorList_xor, natToAltMat_xor, quadFunOfAlt_add]; ring
    · have hz : (if parityNat c.r1 (lam &&& (m₁ ^^^ m₂)) false then (1 : ZMod 2) else 0) = 0 := by
        rw [parityNat_and_eq_dotProduct, natToVec_xor, dotProduct_add,
            ← parityNat_and_eq_dotProduct, ← parityNat_and_eq_dotProduct, hp₁, hp₂]
        simp
      cases hp : parityNat c.r1 (lam &&& (m₁ ^^^ m₂)) false
      · rfl
      · rw [hp] at hz; exact absurd hz (by decide)
  smul_mem' := by
    rintro r _ ⟨m, hm, a, ha, rfl, hp⟩
    rcases z2_eq_zero_or_one r with rfl | rfl
    · refine ⟨0, Nat.two_pow_pos _, 0, Submodule.zero_mem _, ?_, by cases c.r1 <;> simp [parityNat]⟩
      have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
      rw [zero_smul, hx0, natToAltMat_zero, quadFunOfAlt_zero, add_zero]
    · exact ⟨m, hm, a, ha, by simp, hp⟩

private theorem t2KerLam_props (c : GenProfileCert)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    {lam : Nat} (hlam_pos : 0 < lam) (hlam_lt : lam < 2 ^ c.r1)
    (hlam_perp : (c.rk2Basis.map (·.1)).all (fun b => !parityNat c.r1 (lam &&& b) false) = true) :
    t2KerLam c lam ≤ genAmbientSubspace c ∧
    genQstarSpace c ≤ t2KerLam c lam ∧
    (∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 → f ∈ genAmbientSubspace c →
      altMat f = natToAltMat c.d (xorList c.basisS m 0) →
      (f ∈ t2KerLam c lam ↔ parityNat c.r1 (lam &&& m) false = false)) ∧
    (∀ g : F2Fun c.d, g ∉ genAmbientSubspace c →
      ¬ genAmbientSubspace c ≤ t2KerLam c lam ⊔ Submodule.span (ZMod 2) {g}) := by
  have hleA : t2KerLam c lam ≤ genAmbientSubspace c := by
    rintro f ⟨m, hm, a, ha, hrep, _⟩
    exact (gen_mem_ambient_iff c hbLen f).mpr ⟨m, hm, a, ha, hrep⟩
  have hqstar_le : genQstarSpace c ≤ t2KerLam c lam := by
    intro f hf
    rw [genQstarSpace, gen_mem_quadSpan_iff] at hf
    rcases hf with ⟨idx, hidx, a, ha, rfl⟩
    let m := xorList (c.rk2Basis.map (·.1)) idx 0
    have hm_lt : m < 2 ^ c.r1 := xorList_lt_two_pow _ idx 0 hRk2Lt (Nat.two_pow_pos _)
    have hpar : parityNat c.r1 (lam &&& m) false = false := by
      have hz : (if parityNat c.r1 (lam &&& m) false then (1 : ZMod 2) else 0) = 0 := by
        rw [parityNat_and_eq_dotProduct, natToVec_xorList, dotProduct_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [dotProduct_smul, ← parityNat_and_eq_dotProduct]
        have hok := List.all_eq_true.mp hlam_perp _ (List.getElem_mem j.isLt)
        simp only [Bool.not_eq_true'] at hok; rw [hok]; simp
      cases hp : parityNat c.r1 (lam &&& m) false
      · rfl
      · rw [hp] at hz; exact absurd hz (by decide)
    refine ⟨m, hm_lt, a, ha, ?_, hpar⟩
    rw [genQstarP, xorList_xorList_map]
    have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
    rw [hx0, Nat.zero_xor]
  refine ⟨hleA, hqstar_le, fun {f m} hm hfA halt => ?_, fun g hgA hle => ?_⟩
  · constructor
    · rintro ⟨m', hm', a', ha', hrep', hp'⟩
      have halt' := gen_altMat_of_rep c hbAlt ha' hrep'
      have heq := gen_coord_unique c hinj hm hm' (halt.symm.trans halt')
      rwa [heq]
    · intro hp
      obtain ⟨m', hm', a', ha', hrep'⟩ := (gen_mem_ambient_iff c hbLen _).mp hfA
      have halt' := gen_altMat_of_rep c hbAlt ha' hrep'
      have heq := gen_coord_unique c hinj hm hm' (halt.symm.trans halt')
      exact ⟨m, hm, a', ha', heq ▸ hrep', hp⟩
  · have hbit_ex : ∃ j < c.r1, lam.testBit j = true := by
      by_contra hnone; push Not at hnone
      have h0 : lam = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.zero_testBit]
        by_cases hk : k < c.r1
        · exact Bool.eq_false_iff.mpr (hnone k hk)
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlam_lt (Nat.pow_le_pow_right (by omega) (by omega)))
      omega
    rcases hbit_ex with ⟨j, hj, hlam_j⟩
    let ej : F2Fun c.d := quadFunOfAlt (natToAltMat c.d (xorList c.basisS (1 <<< j) 0))
    have hej_lt : 1 <<< j < 2 ^ c.r1 := by simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hj
    have hej_A : ej ∈ genAmbientSubspace c :=
      (gen_mem_ambient_iff c hbLen ej).mpr ⟨1 <<< j, hej_lt, 0, Submodule.zero_mem _, by rw [add_zero]⟩
    have hmem := hle hej_A
    rw [Submodule.mem_sup] at hmem
    rcases hmem with ⟨k, hk, s, hs, heq⟩
    rw [Submodule.mem_span_singleton] at hs
    rcases hs with ⟨γ, rfl⟩
    rcases z2_eq_zero_or_one γ with rfl | rfl
    · simp only [zero_smul, add_zero] at heq
      rw [heq] at hk
      rcases hk with ⟨m', hm', a', ha', hrep', hp'⟩
      have halt_ej : altMat ej = natToAltMat c.d (xorList c.basisS (1 <<< j) 0) :=
        altMat_quadFunOfAlt (isAltMat_xorList hbAlt _)
      have halt' := gen_altMat_of_rep c hbAlt ha' hrep'
      have hm_eq := gen_coord_unique c hinj hej_lt hm' (halt_ej.symm.trans halt')
      rw [← hm_eq] at hp'
      have hz : (if parityNat c.r1 (lam &&& (1 <<< j)) false then (1 : ZMod 2) else 0) = 1 := by
        rw [parityNat_and_eq_dotProduct, dotProduct, Finset.sum_eq_single ⟨j, hj⟩]
        · simp [natToVec, hlam_j, Nat.shiftLeft_eq]
        · intro i _ hij
          have hne : j ≠ i.val := fun h => hij (Fin.ext h.symm)
          simp [natToVec, Nat.shiftLeft_eq, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hp'] at hz; exact absurd hz (by decide)
    · simp only [one_smul] at heq
      have hg_eq : g = ej + k := by
        rw [← heq, add_comm k g, add_assoc, f2fun_add_self, add_zero]
      exact hgA (hg_eq ▸ Submodule.add_mem _ hej_A (hleA hk))

private theorem gen_case1_sealed (c : GenProfileCert) (hd : c.d ≤ 16)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hRk2Eq : rk2Closure (genAmbientSubspace c) = genQstarSpace c)
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : (c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1))) = (1 <<< (1 <<< c.r1)) - 1)
    (hm6Valid : c.m6.all (hexValid c.d) = true)
    (hokCase1 : (let eTT := mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))
      let limR1 := 1 <<< c.r1; let limD := 1 <<< c.d; let maskD := limD - 1
      let allOnes := (1 <<< limR1) - 1; let bitTTs := (List.range c.r1).map (bitTT c.r1)
      let rk2Masks := c.rk2Basis.map (·.1); let qstarTT := spanTT rk2Masks
      let covM6 := c.m6.foldl (fun acc q => acc ||| pf6TT eTT q) 0
      match c.case1 with
      | .univ lam =>
          0 < lam && lam < limR1 &&
          rk2Masks.all (fun b => !parityNat c.r1 (lam &&& b) false) &&
          ((covM6 ||| (allOnes ^^^ xorList bitTTs lam 0)) == allOnes)
      | .ch1 lam0 rk4Out ch1Planes =>
          let rk4TT := rk4Out.foldl (fun acc e => acc ||| (1 <<< e.1)) 0
          let rk4Packed := rk4Out.map fun e => (e.1, xorList c.basisS e.1 0)
          let lookupSm (m : Nat) : Nat :=
            match rk4Packed.find? (fun p => p.1 == m) with | some p => p.2 | none => 0
          let wedgeBST := NatBST.ofList (ch1Planes.map fun (u, v, _, _) => wedgePacked c.d u v)
          let okRk4 := rk4Out.all fun (m, b4, colMasks) =>
            let Sm := lookupSm m
            m < limR1 && b4.length == 4 && b4.all (· < limD) && colMasks.length == c.d &&
            ((List.range c.d).zip colMasks).all (fun (j, cm) => ((Sm >>> (j <<< 4)) &&& maskD) == xorList b4 cm 0) &&
            let sp := (spanList b4 [0]).tail!
            sp.all fun x => sp.all fun y =>
              !(x < y && y < (x ^^^ y)) || wedgeBST.mem (wedgePacked c.d x y)
          let okPlanes := ch1Planes.all fun (u, v, lamp, kl) =>
            let Sg := wedgePacked c.d u v
            u < limD && v < limD && 0 < lamp && lamp < limR1 &&
            rk2Masks.all (fun b => !parityNat c.r1 (lamp &&& b) false) &&
            rk4Out.all fun (m, _, _) =>
              !parityNat c.r1 (lamp &&& m) false ||
              kl.any fun (m', q) => m' == m && quadValid c.d q && pf4Packed (lookupSm m ^^^ Sg) q
          0 < lam0 && lam0 < limR1 &&
          rk2Masks.all (fun b => !parityNat c.r1 (lam0 &&& b) false) &&
          ((covM6 ||| qstarTT ||| rk4TT) == allOnes) && okRk4 && okPlanes) = true)
    {u v : F2Fun c.d} (hu : u ∈ rk2Closure (genAmbientSubspace c))
    (hv : v ∈ rk2Closure (genAmbientSubspace c))
    (hgA : u * v ∉ genAmbientSubspace c) (hgP2 : u * v ∈ polySubspace c.d 2) :
    ∃ W : Submodule (ZMod 2) (F2Fun c.d),
      rk2Closure (genAmbientSubspace c) ⊔ Submodule.span (ZMod 2) {u * v} ≤ W ∧
      IsMulClosedIn (genAmbientSubspace c ⊔ Submodule.span (ZMod 2) {u * v}) W ∧
      ¬ genAmbientSubspace c ≤ W := by
  let g := u * v
  have hA_le_P2 : genAmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  have hqstar_le_A : genQstarSpace c ≤ genAmbientSubspace c := by
    rw [← hRk2Eq]
    apply sup_le le_sup_left
    apply Submodule.span_le.mpr; rintro f ⟨hfA, _⟩; exact hfA
  have huP2 : u ∈ polySubspace c.d 2 := hA_le_P2 (hqstar_le_A (hRk2Eq ▸ hu))
  have hvP2 : v ∈ polySubspace c.d 2 := hA_le_P2 (hqstar_le_A (hRk2Eq ▸ hv))
  have hg_ab : ∃ a_g b_g : F2Fun c.d, a_g ∈ affineSubspace c.d ∧ b_g ∈ affineSubspace c.d ∧ g = a_g * b_g := by
    rcases quad_prod_rigidity u v huP2 hvP2 hgP2 with h1 | ⟨α, β, cc, hlin⟩
    · exact h1
    · exfalso; apply hgA
      have hmem : α • u + β • v + cc • (1 : F2Fun c.d) ∈ genAmbientSubspace c :=
        Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ α (hqstar_le_A (hRk2Eq ▸ hu)))
          (Submodule.smul_mem _ β (hqstar_le_A (hRk2Eq ▸ hv))))
          (Submodule.smul_mem _ cc (Submodule.mem_sup_left (one_mem_affineSubspace c.d)))
      exact hlin ▸ hmem
  rcases hg_ab with ⟨a_g, b_g, ha_g, hb_g, hg_eq⟩
  obtain ⟨ca, u_g, rfl⟩ := affineSubspace_eq_const_add_linForm ha_g
  obtain ⟨cb, v_g, rfl⟩ := affineSubspace_eq_const_add_linForm hb_g
  have halt_g : altMat g = wedgeMat u_g v_g := by
    rw [hg_eq]
    have hexp : (constFun ca + linForm u_g) * (constFun cb + linForm v_g) =
        linForm u_g * linForm v_g + (constFun (ca * cb) + ca • linForm v_g + cb • linForm u_g) := by
      funext x; simp [constFun]; ring
    rw [hexp, altMat_add, altMat_linForm_mul_linForm,
        altMat_eq_zero_of_affine (Submodule.add_mem _ (Submodule.add_mem _ (constFun_mem_affineSubspace _)
          (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))),
        add_zero]
  have hrk_g : HasAltRankLe 2 (altMat g) := halt_g ▸ hasAltRankLe_wedgeMat u_g v_g
  have hcovM6_false : ∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 →
      altMat f = natToAltMat c.d (xorList c.basisS m 0) → HasAltRankLe 4 (altMat f) →
      (c.m6.foldl (fun acc q => acc ||| pf6TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0).testBit m = false := by
    intro f m hm halt hrk4
    by_contra htrue
    have ht := Bool.eq_true_of_not_eq_false htrue
    rw [foldl_or_testBit] at ht
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at ht
    rcases ht with ⟨q, hq_mem, hq_bit⟩
    have hq_val := List.all_eq_true.mp hm6Valid q hq_mem
    have hpf := pf6TT_testBit hbLen hq_val hm
    rw [hq_bit, ← halt] at hpf; simp only [↓reduceIte] at hpf
    have h6 := six_le_finrank_colSpace_of_pfaff6_ne_zero (altMat_isAltMat f) (by rw [← hpf]; decide)
    unfold HasAltRankLe at hrk4; omega
  have hbuild_W : ∀ (lam : Nat), 0 < lam → lam < 2 ^ c.r1 →
      (c.rk2Basis.map (·.1)).all (fun b => !parityNat c.r1 (lam &&& b) false) = true →
      (∀ (f : F2Fun c.d) (a' b' : F2Fun c.d) (m : ℕ),
        m < 2 ^ c.r1 → f ∈ genAmbientSubspace c →
        a' ∈ affineSubspace c.d → b' ∈ affineSubspace c.d →
        f = a' * b' + g → altMat f = natToAltMat c.d (xorList c.basisS m 0) →
        parityNat c.r1 (lam &&& m) false = false) →
      ∃ W : Submodule (ZMod 2) (F2Fun c.d),
        rk2Closure (genAmbientSubspace c) ⊔ Submodule.span (ZMod 2) {g} ≤ W ∧
        IsMulClosedIn (genAmbientSubspace c ⊔ Submodule.span (ZMod 2) {g}) W ∧
        ¬ genAmbientSubspace c ≤ W := by
    intro lam hlp hlt hperp hkill
    obtain ⟨hleA, hqs_le, hmem_iff, hnot_le_fn⟩ := t2KerLam_props c hbLen hbAlt hinj hRk2Lt hlp hlt hperp
    refine ⟨t2KerLam c lam ⊔ Submodule.span (ZMod 2) {g},
      sup_le (le_trans (hRk2Eq ▸ hqs_le) le_sup_left) le_sup_right, ?_, hnot_le_fn g hgA⟩
    intro x hx y hy hxyA
    have hW_P2 : t2KerLam c lam ⊔ Submodule.span (ZMod 2) {g} ≤ polySubspace c.d 2 :=
      sup_le (le_trans hleA hA_le_P2) (Submodule.span_le.mpr (by rintro _ rfl; exact hgP2))
    have hAg_P2 : genAmbientSubspace c ⊔ Submodule.span (ZMod 2) {g} ≤ polySubspace c.d 2 :=
      sup_le hA_le_P2 (Submodule.span_le.mpr (by rintro _ rfl; exact hgP2))
    rcases quad_prod_rigidity x y (hW_P2 hx) (hW_P2 hy) (hAg_P2 hxyA) with ⟨a', b', ha', hb', hprod⟩ | ⟨α, β, cc, hlin⟩
    · rw [Submodule.mem_sup] at hxyA
      rcases hxyA with ⟨f, hfA, s, hs, hsum⟩
      rw [Submodule.mem_span_singleton] at hs
      rcases hs with ⟨γ, rfl⟩
      rcases z2_eq_zero_or_one γ with rfl | rfl
      · simp only [zero_smul, add_zero] at hsum
        have hf_rk2 : f ∈ rk2Closure (genAmbientSubspace c) :=
          Submodule.mem_sup_right (Submodule.subset_span ⟨hfA, a', b', ha', hb', hsum.trans hprod⟩)
        rw [← hsum]; exact Submodule.mem_sup_left (hqs_le (hRk2Eq ▸ hf_rk2))
      · simp only [one_smul] at hsum
        have hf_eq : f = a' * b' + g := by
          rw [← hprod, ← hsum, add_assoc, f2fun_add_self, add_zero]
        obtain ⟨m, hm, aff, haff, hrep⟩ := (gen_mem_ambient_iff c hbLen f).mp hfA
        have halt := gen_altMat_of_rep c hbAlt haff hrep
        have hpar := hkill f a' b' m hm hfA ha' hb' hf_eq halt
        have hf_ker : f ∈ t2KerLam c lam := (hmem_iff hm hfA halt).mpr hpar
        rw [← hsum]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hf_ker)
          (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton g)))
    · rw [hlin]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ α hx) (Submodule.smul_mem _ β hy))
        (Submodule.smul_mem _ cc (Submodule.mem_sup_left (hqs_le (Submodule.mem_sup_left (one_mem_affineSubspace c.d)))))
  cases hc1 : c.case1 with
  | univ lam =>
      rw [hc1] at hokCase1
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.shiftLeft_eq, Nat.one_mul] at hokCase1
      rcases hokCase1 with ⟨⟨⟨hlp, hlt⟩, hperp⟩, hcov⟩
      refine hbuild_W lam hlp hlt hperp fun f a' b' m hm _ ha' hb' hf_eq halt => ?_
      have hrk4 : HasAltRankLe 4 (altMat f) := by
        rw [hf_eq, altMat_add]; exact hasAltRankLe_add (hasAltRankLe_aff_mul_aff ha' hb') hrk_g
      have h6f := hcovM6_false hm halt hrk4
      have hbit := congrArg (fun n => n.testBit m) hcov
      rw [Nat.testBit_or, h6f, Bool.false_or, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
          decide_eq_true hm, xorList_bitTTs_testBit hm] at hbit
      cases hp : parityNat c.r1 (lam &&& m) false
      · rfl
      · rw [hp] at hbit; simp at hbit
  | ch1 lam0 rk4Out ch1Planes =>
      rw [hc1] at hokCase1
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.shiftLeft_eq, Nat.one_mul] at hokCase1
      rcases hokCase1 with ⟨⟨⟨⟨⟨hl0p, hl0lt⟩, hl0perp⟩, hcov⟩, hokRk4⟩, hokPlanes⟩
      let uN := vecToNat u_g; let vN := vecToNat v_g
      have huN_lt : uN < 2 ^ c.d := vecToNat_lt u_g
      have hvN_lt : vN < 2 ^ c.d := vecToNat_lt v_g
      let Sg := wedgePacked c.d uN vN
      have halt_g_Sg : altMat g = natToAltMat c.d Sg := by
        rw [halt_g, natToAltMat_wedgePacked hd huN_lt hvN_lt, natToVec_vecToNat, natToVec_vecToNat]
      let rk4Packed := rk4Out.map fun e => (e.1, xorList c.basisS e.1 0)
      let lookupSm (m : Nat) : Nat :=
        match rk4Packed.find? (fun p => p.1 == m) with | some p => p.2 | none => 0
      have hlookup : ∀ (m : Nat) (b4 cm : List Nat), (m, b4, cm) ∈ rk4Out → lookupSm m = xorList c.basisS m 0 := by
        intro m b4 cm hmem
        have hex : ∃ p ∈ rk4Packed, (p.1 == m) = true :=
          ⟨(m, xorList c.basisS m 0), List.mem_map.mpr ⟨(m, b4, cm), hmem, rfl⟩, by simp⟩
        unfold lookupSm
        match hfn : rk4Packed.find? (fun p => p.1 == m) with
        | none =>
            rcases hex with ⟨p, hp, hpb⟩
            exact absurd (List.find?_eq_none.mp hfn p hp) (by simp [hpb])
        | some p =>
            have hpm := List.mem_of_find?_eq_some hfn
            have hp1_b := List.find?_some hfn
            have hp1 : p.1 = m := beq_iff_eq.mp hp1_b
            rcases List.mem_map.mp hpm with ⟨e, _, he_eq⟩
            simp only [hfn]; rw [← he_eq] at hp1 ⊢
            exact congrArg (fun x => xorList c.basisS x 0) hp1
      by_cases hmatch : ∃ e ∈ ch1Planes, wedgePacked c.d e.1 e.2.1 = Sg
      · rcases hmatch with ⟨⟨u0, v0, lamp, kl⟩, he_mem, hSg_eq⟩
        have hokP := List.all_eq_true.mp hokPlanes _ he_mem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hokP
        rcases hokP with ⟨⟨⟨⟨⟨_, _⟩, hlpp⟩, hlplt⟩, hlpperp⟩, hklAll⟩
        refine hbuild_W lamp hlpp hlplt hlpperp fun f a' b' m hm _ ha' hb' hf_eq halt => ?_
        by_contra hpar_t
        have hpar : parityNat c.r1 (lamp &&& m) false = true := Bool.eq_true_of_not_eq_false hpar_t
        have hrk4 : HasAltRankLe 4 (altMat f) := by
          rw [hf_eq, altMat_add]; exact hasAltRankLe_add (hasAltRankLe_aff_mul_aff ha' hb') hrk_g
        have h6f := hcovM6_false hm halt hrk4
        have hqsf : (spanTT (c.rk2Basis.map (·.1))).testBit m = false := by
          by_contra hqt
          have hq := Bool.eq_true_of_not_eq_false hqt
          rw [spanTT_testBit] at hq
          rcases hq with ⟨idx, _, rfl⟩
          have hz : (if parityNat c.r1 (lamp &&& xorList (c.rk2Basis.map (·.1)) idx 0) false then (1 : ZMod 2) else 0) = 0 := by
            rw [parityNat_and_eq_dotProduct, natToVec_xorList, dotProduct_sum]
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [dotProduct_smul, ← parityNat_and_eq_dotProduct]
            have hok := List.all_eq_true.mp hlpperp _ (List.getElem_mem j.isLt)
            simp only [Bool.not_eq_true'] at hok; rw [hok]; simp
          rw [hpar] at hz; exact absurd hz (by decide)
        have hbit := congrArg (fun n => n.testBit m) hcov
        rw [Nat.testBit_or, Nat.testBit_or, h6f, hqsf, Bool.false_or, Bool.false_or,
            Nat.testBit_two_pow_sub_one, decide_eq_true hm, foldl_or_testBit] at hbit
        simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hbit
        rcases hbit with ⟨⟨m1, b4, cm⟩, hm1_mem, htb⟩
        have hm1_eq : m1 = m := by simp only [Nat.testBit_two_pow, decide_eq_true_eq] at htb; exact htb
        subst m1
        have hkl := List.all_eq_true.mp hklAll (m, b4, cm) hm1_mem
        simp only [hpar, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hkl
        rcases hkl with ⟨⟨m', q⟩, _, ⟨_, hqval⟩, hpf4⟩
        have hSm := hlookup m b4 cm hm1_mem
        have hmat_eq : natToAltMat c.d (lookupSm m ^^^ wedgePacked c.d u0 v0) = altMat (a' * b') := by
          rw [hSm, hSg_eq, natToAltMat_xor, ← halt, ← halt_g_Sg, hf_eq, altMat_add, add_assoc]
          ext i j; simp [MulMCFiniteLadder.z2_add_self]
        have hpf_z2 := pf4Packed_z2 (S := lookupSm m ^^^ wedgePacked c.d u0 v0) hqval
        rw [hpf4, hmat_eq] at hpf_z2; simp only [↓reduceIte] at hpf_z2
        have h4 := four_le_finrank_colSpace_of_pfaff4_ne_zero (altMat_isAltMat (a' * b'))
          (by rw [← hpf_z2]; decide)
        have h2 := hasAltRankLe_aff_mul_aff ha' hb'
        unfold HasAltRankLe at h2; omega
      · refine hbuild_W lam0 hl0p hl0lt hl0perp fun f a' b' m hm _ ha' hb' hf_eq halt => ?_
        by_contra hpar_t
        have hpar : parityNat c.r1 (lam0 &&& m) false = true := Bool.eq_true_of_not_eq_false hpar_t
        have hrk4 : HasAltRankLe 4 (altMat f) := by
          rw [hf_eq, altMat_add]; exact hasAltRankLe_add (hasAltRankLe_aff_mul_aff ha' hb') hrk_g
        have h6f := hcovM6_false hm halt hrk4
        have hqsf : (spanTT (c.rk2Basis.map (·.1))).testBit m = false := by
          by_contra hqt
          have hq := Bool.eq_true_of_not_eq_false hqt
          rw [spanTT_testBit] at hq
          rcases hq with ⟨idx, _, rfl⟩
          have hz : (if parityNat c.r1 (lam0 &&& xorList (c.rk2Basis.map (·.1)) idx 0) false then (1 : ZMod 2) else 0) = 0 := by
            rw [parityNat_and_eq_dotProduct, natToVec_xorList, dotProduct_sum]
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [dotProduct_smul, ← parityNat_and_eq_dotProduct]
            have hok := List.all_eq_true.mp hl0perp _ (List.getElem_mem j.isLt)
            simp only [Bool.not_eq_true'] at hok; rw [hok]; simp
          rw [hpar] at hz; exact absurd hz (by decide)
        have hbit := congrArg (fun n => n.testBit m) hcov
        rw [Nat.testBit_or, Nat.testBit_or, h6f, hqsf, Bool.false_or, Bool.false_or,
            Nat.testBit_two_pow_sub_one, decide_eq_true hm, foldl_or_testBit] at hbit
        simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hbit
        rcases hbit with ⟨⟨m1, b4, cm⟩, hm1_mem, htb⟩
        have hm1_eq : m1 = m := by simp only [Nat.testBit_two_pow, decide_eq_true_eq] at htb; exact htb
        subst m1
        have h4 : 4 ≤ Module.finrank (ZMod 2) (colSpace (altMat f)) := by
          have hb4 := congrArg (fun n => n.testBit m) hm4Cov
          have hm_ltN : m < 1 <<< c.r1 := by simpa [Nat.shiftLeft_eq] using hm
          rw [Nat.testBit_or, hqsf, Bool.or_false, Nat.shiftLeft_eq, Nat.one_mul,
              Nat.testBit_two_pow_sub_one, decide_eq_true hm_ltN, foldl_or_testBit] at hb4
          simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hb4
          rcases hb4 with ⟨q, hq_mem, hq_bit⟩
          have hpf := pf4TT_testBit hbLen (List.all_eq_true.mp hm4Valid q hq_mem) hm
          rw [hq_bit, ← halt] at hpf; simp only [↓reduceIte] at hpf
          exact four_le_finrank_colSpace_of_pfaff4_ne_zero (altMat_isAltMat f) (by rw [← hpf]; decide)
        obtain ⟨ca', wa', rfl⟩ := affineSubspace_eq_const_add_linForm ha'
        obtain ⟨cb', wb', rfl⟩ := affineSubspace_eq_const_add_linForm hb'
        have halt_ab : altMat ((constFun ca' + linForm wa') * (constFun cb' + linForm wb')) = wedgeMat wa' wb' := by
          have hexp : (constFun ca' + linForm wa') * (constFun cb' + linForm wb') =
              linForm wa' * linForm wb' + (constFun (ca' * cb') + ca' • linForm wb' + cb' • linForm wa') := by
            funext x; simp [constFun]; ring
          rw [hexp, altMat_add, altMat_linForm_mul_linForm,
              altMat_eq_zero_of_affine (Submodule.add_mem _ (Submodule.add_mem _ (constFun_mem_affineSubspace _)
                (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))),
              add_zero]
        have halt_f_sum : altMat f = wedgeMat u_g v_g + wedgeMat wa' wb' := by
          rw [hf_eq, altMat_add, halt_ab, halt_g, add_comm]
        obtain ⟨hu_ne0, hu_col, hv_col⟩ := mem_colSpace_of_eq_sum_two_wedges halt_f_sum h4
        have hv_ne0 : v_g ≠ 0 := fun hv0 => hgA (by
          rw [show u * v = (constFun ca + linForm u_g) * (constFun cb + linForm v_g) from hg_eq, hv0, linForm_zero, add_zero]
          exact Submodule.mem_sup_left (by
            have : (constFun ca + linForm u_g) * constFun cb = constFun (ca * cb) + cb • linForm u_g := by
              funext x; simp [constFun]; ring
            rw [this]; exact Submodule.add_mem _ (constFun_mem_affineSubspace _) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))))
        have huv_ne : u_g ≠ v_g := fun huv => hgA (by
          have h0 : altMat g = 0 := by rw [halt_g, huv, wedgeMat_self]
          obtain ⟨a_aff, ha_aff, hrep⟩ := eq_quadFunOfAlt_add_affine hgP2
          rw [hrep, h0, quadFunOfAlt_zero, zero_add]; exact Submodule.mem_sup_left ha_aff)
        have hok4 := List.all_eq_true.mp hokRk4 (m, b4, cm) hm1_mem
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok4
        rcases hok4 with ⟨⟨⟨⟨⟨_, _⟩, hb4_lt⟩, hcm_len⟩, hcols⟩, hsp_bst⟩
        have hb4_lt' : ∀ b ∈ b4, b < 2 ^ c.d := fun b hb => by
          have := List.all_eq_true.mp hb4_lt b hb; simpa [Nat.shiftLeft_eq] using this
        have hcol_le : colSpace (altMat f) ≤
            Submodule.span (ZMod 2) (Set.range fun j : Fin b4.length => natToVec c.d (b4[j.val]'j.isLt)) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨j, rfl⟩
          have hpair_cm : (j.val, cm[j.val]'(by omega)) ∈ (List.range c.d).zip cm :=
            List.mem_iff_getElem.mpr ⟨j.val, by simp [hcm_len, j.isLt], by simp⟩
          have hcol_eq : ((lookupSm m >>> (j.val <<< 4)) &&& ((1 <<< c.d) - 1)) = xorList b4 (cm[j.val]'(by omega)) 0 := by
            have := beq_iff_eq.mp (List.all_eq_true.mp hcols _ hpair_cm)
            simpa [lookupSm, rk4Packed, Nat.shiftLeft_eq] using this
          have hcol_vec : (fun i : Fin c.d => altMat f i j) =
              natToVec c.d (xorList b4 (cm[j.val]'(by omega)) 0) := by
            funext i
            rw [← hcol_eq, (altMat_isAltMat f).2 i j, halt, ← hlookup m b4 cm hm1_mem]
            simp only [natToAltMat, Matrix.of_apply, natToVec, matBit, Nat.testBit_and,
              Nat.testBit_shiftRight, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
              i.isLt, decide_true, Bool.and_true]
          dsimp only; rw [SetLike.mem_coe, hcol_vec, natToVec_xorList]
          exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
        have huN_pos : 0 < uN := by
          by_contra h0; apply hu_ne0
          rw [← natToVec_vecToNat u_g, show vecToNat u_g = 0 by omega, natToVec_zero]
        have hvN_pos : 0 < vN := by
          by_contra h0; apply hv_ne0
          rw [← natToVec_vecToNat v_g, show vecToNat v_g = 0 by omega, natToVec_zero]
        have huvN_ne : uN ≠ vN := fun h => huv_ne (by
          rw [← natToVec_vecToNat u_g, ← natToVec_vecToNat v_g]; exact congrArg (natToVec c.d) h)
        obtain ⟨x, y, hx_in, hy_in, hxpos, hxy, hyxor⟩ := triple_min_two huN_pos hvN_pos huvN_ne
        have hmem_sp : ∀ w, (w = uN ∨ w = vN ∨ w = uN ^^^ vN) → 0 < w → w ∈ (spanList b4 [0]).tail! := by
          intro w hw hwpos
          apply mem_tail_of_mem_spanList_ne_zero _ (by omega)
          rcases hw with rfl | rfl | rfl
          · exact mem_spanList_of_mem_span hb4_lt' (hcol_le hu_col)
          · exact mem_spanList_of_mem_span hb4_lt' (hcol_le hv_col)
          · have hvec : vecToNat (u_g + v_g) = uN ^^^ vN := by
              apply natToVec_inj (vecToNat_lt _) (Nat.xor_lt_two_pow huN_lt hvN_lt)
              rw [natToVec_vecToNat, natToVec_xor, natToVec_vecToNat, natToVec_vecToNat]
            rw [← hvec]
            exact mem_spanList_of_mem_span hb4_lt' (Submodule.add_mem _ (hcol_le hu_col) (hcol_le hv_col))
        have hx_sp := hmem_sp x hx_in hxpos
        have hy_sp := hmem_sp y hy_in (by omega)
        have hbst := List.all_eq_true.mp (List.all_eq_true.mp hsp_bst x hx_sp) y hy_sp
        simp only [hxy, hyxor, decide_true] at hbst
        have hmem_map := NatBST.mem_ofList hbst
        have hxy_lt : x < 2 ^ c.d ∧ y < 2 ^ c.d := by
          constructor
          · rcases hx_in with rfl | rfl | rfl <;> [exact huN_lt; exact hvN_lt; exact Nat.xor_lt_two_pow huN_lt hvN_lt]
          · rcases hy_in with rfl | rfl | rfl <;> [exact huN_lt; exact hvN_lt; exact Nat.xor_lt_two_pow huN_lt hvN_lt]
        have hwm_eq : wedgeMat (natToVec c.d x) (natToVec c.d y) = wedgeMat (natToVec c.d uN) (natToVec c.d vN) := by
          have hxy_ne : x ≠ y := by omega
          rcases hx_in with rfl | rfl | rfl <;> rcases hy_in with rfl | rfl | rfl
          · exact absurd rfl hxy_ne
          · rfl
          · rw [natToVec_xor, wedgeMat_add_right, wedgeMat_self, zero_add]
          · exact wedgeMat_symm _ _
          · exact absurd rfl hxy_ne
          · rw [natToVec_xor, wedgeMat_add_right, wedgeMat_self, add_zero, wedgeMat_symm]
          · rw [natToVec_xor, wedgeMat_add_left, wedgeMat_self, zero_add, wedgeMat_symm]
          · rw [natToVec_xor, wedgeMat_add_left, wedgeMat_self, add_zero]
          · exact absurd rfl hxy_ne
        have hwp_eq : wedgePacked c.d x y = Sg := by
          have hmat_eq : natToAltMat c.d (wedgePacked c.d x y) = natToAltMat c.d Sg := by
            rw [natToAltMat_wedgePacked hd hxy_lt.1 hxy_lt.2, hwm_eq,
                ← natToAltMat_wedgePacked hd huN_lt hvN_lt]
          apply Nat.eq_of_testBit_eq; intro k
          by_cases hk : (k >>> 4) < c.d ∧ (k &&& 15) < c.d
          · have hidx : ((k >>> 4) <<< 4) + (k &&& 15) = k := by
              rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
                  show (15 : ℕ) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
              have := Nat.div_add_mod k 16; omega
            have hcell := congrFun (congrFun hmat_eq ⟨k >>> 4, hk.1⟩) ⟨k &&& 15, hk.2⟩
            simp only [natToAltMat, Matrix.of_apply, matBit, hidx] at hcell
            cases h1 : (wedgePacked c.d x y).testBit k <;> cases h2 : Sg.testBit k
            · rfl
            · rw [h1, h2] at hcell; exact absurd hcell (by decide)
            · rw [h1, h2] at hcell; exact absurd hcell (by decide)
            · rfl
          · have hout : c.d ≤ k / 16 ∨ c.d ≤ k % 16 := by
              rw [Nat.shiftRight_eq_div_pow, show (15 : ℕ) = 2 ^ 4 - 1 from rfl,
                  Nat.and_two_pow_sub_one_eq_mod] at hk
              omega
            rw [wedgePacked_testBit_out hd hxy_lt.1 hxy_lt.2 hout,
                wedgePacked_testBit_out hd huN_lt hvN_lt hout]
        rw [List.mem_map] at hmem_map
        rcases hmem_map with ⟨e, he_mem, he_wp⟩
        exact hmatch ⟨e, he_mem, he_wp.trans hwp_eq⟩

/-! #### 3.3.3 Normalization, Re-basing, & Type-F Helpers -/

private theorem linForm_mul_linForm_mem_polySubspace_two {d : ℕ} (a b : Fin d → ZMod 2) :
    linForm a * linForm b ∈ polySubspace d 2 :=
  polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one a) (linForm_mem_polySubspace_one b) (by omega)

/-- Re-base a product of two quadratics spanning the same 2-plane `{qa, qb, qa ^^^ qb}`
(up to an additive remainder in `span{x₀, y₀, 1}`). -/
private theorem gen_rebasis_pair {d : ℕ} {basisS : List Nat}
    {qx qy qa qb : ℕ}
    (_hqx0 : qx ≠ 0) (_hqy0 : qy ≠ 0) (hqxy : qx ≠ qy)
    (_hqa0 : qa ≠ 0) (_hqb0 : qb ≠ 0) (_hqab : qa ≠ qb)
    (hsame : samePlane3 qa qb qx qy = true)
    (lx ly : Fin d → ZMod 2) :
    let x₀ := quadFunOfAlt (natToAltMat d (xorList basisS qx 0)) + linForm lx
    let y₀ := quadFunOfAlt (natToAltMat d (xorList basisS qy 0)) + linForm ly
    ∃ (la lb : Fin d → ZMod 2) (c1 c2 c3 : ZMod 2),
      x₀ * y₀ =
        (quadFunOfAlt (natToAltMat d (xorList basisS qa 0)) + linForm la) *
        (quadFunOfAlt (natToAltMat d (xorList basisS qb 0)) + linForm lb) +
        (c1 • x₀ + c2 • y₀ + constFun c3) := by
  intro x₀ y₀
  have hxy_sum : x₀ + y₀ =
      quadFunOfAlt (natToAltMat d (xorList basisS (qx ^^^ qy) 0)) + linForm (lx + ly) := by
    dsimp only [x₀, y₀]
    rw [xorList_xor, natToAltMat_xor, quadFunOfAlt_add]
    have hlin : linForm (lx + ly) = linForm lx + linForm ly := by
      funext t; simp [linForm, add_mul, Finset.sum_add_distrib]
    rw [hlin]; funext t; simp only [Pi.add_apply]; ring
  have hshearL : ∀ a b : F2Fun d, a * b = (a + b) * b + b := fun a b => by
    rw [add_mul, f2fun_mul_self, add_assoc, f2fun_add_self, add_zero]
  have hshearR : ∀ a b : F2Fun d, a * b = a * (a + b) + a := fun a b => by
    rw [mul_add, f2fun_mul_self, add_comm a (a * b), add_assoc, f2fun_add_self, add_zero]
  have hc0 : constFun (d := d) (0 : ZMod 2) = 0 := rfl
  unfold samePlane3 at hsame
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsame
  rcases hsame with ⟨hx_in, hy_in⟩
  rcases hx_in with (hx_a | hx_b) | hx_ab <;> rcases hy_in with (hy_a | hy_b) | hy_ab
  · exact absurd (hx_a.trans hy_a.symm) hqxy
  · refine ⟨lx, ly, 0, 0, 0, ?_⟩
    simp only [zero_smul, add_zero, hc0]; dsimp only [x₀, y₀]; rw [hx_a, hy_b]
  · have hq : qx ^^^ qy = qb := by rw [hx_a, hy_ab, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    refine ⟨lx, lx + ly, 1, 0, 0, ?_⟩
    rw [hshearR x₀ y₀, hxy_sum, hq]; simp only [one_smul, zero_smul, add_zero, hc0]
    dsimp only [x₀]; rw [hx_a]
  · refine ⟨ly, lx, 0, 0, 0, ?_⟩
    simp only [zero_smul, add_zero, hc0]; dsimp only [x₀, y₀]; rw [hx_b, hy_a, mul_comm]
  · exact absurd (hx_b.trans hy_b.symm) hqxy
  · have hq : qx ^^^ qy = qa := by rw [hx_b, hy_ab, Nat.xor_comm qa qb, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    refine ⟨lx + ly, lx, 1, 0, 0, ?_⟩
    rw [hshearR x₀ y₀, hxy_sum, hq, mul_comm x₀]; simp only [one_smul, zero_smul, add_zero, hc0]
    dsimp only [x₀]; rw [hx_b]
  · have hq : qx ^^^ qy = qb := by rw [hx_ab, hy_a, Nat.xor_comm qa qb, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    refine ⟨ly, lx + ly, 0, 1, 0, ?_⟩
    rw [hshearL x₀ y₀, hxy_sum, hq, mul_comm _ y₀]; simp only [one_smul, zero_smul, zero_add, add_zero, hc0]
    dsimp only [y₀]; rw [hy_a]
  · have hq : qx ^^^ qy = qa := by rw [hx_ab, hy_b, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    refine ⟨lx + ly, ly, 0, 1, 0, ?_⟩
    rw [hshearL x₀ y₀, hxy_sum, hq]; simp only [one_smul, zero_smul, zero_add, add_zero, hc0]
    dsimp only [y₀]; rw [hy_b]
  · exact absurd (hx_ab.trans hy_ab.symm) hqxy

private theorem deg3_exists_of_not_polySubspace2 {d : ℕ} {S : Matrix (Fin d) (Fin d) (ZMod 2)}
    {l1 : Fin d → ZMod 2} (hnot : quadFunOfAlt S * linForm l1 ∉ polySubspace d 2) :
    ∃ a b c : Fin d, a.val < b.val ∧ b.val < c.val ∧
      anfCoeffAt ({a, b, c} : Finset (Fin d)) (quadFunOfAlt S * linForm l1) ≠ 0 := by
  have hP3 : quadFunOfAlt S * linForm l1 ∈ polySubspace d 3 :=
    polySubspace_mul_mem (quadFunOfAlt_mem_polySubspace S) (linForm_mem_polySubspace_one l1)
  have hex : ∃ T : Finset (Fin d), 2 < T.card ∧ anfCoeffAt T (quadFunOfAlt S * linForm l1) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hnot (mem_polySubspace_of_anfCoeffAt_eq_zero hall)
  rcases hex with ⟨T, hT2, hTne⟩
  have hT3 : T.card = 3 := by
    by_contra hne3
    have hgt3 : 3 < T.card := by omega
    exact hTne (anfCoeffAt_eq_zero_of_mem_polySubspace hgt3 hP3)
  rw [Finset.card_eq_three] at hT3
  rcases hT3 with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with h1 | h1 <;>
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxz) with h2 | h2 <;>
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hyz) with h3 | h3
  · exact ⟨x, y, z, h1, h3, hTne⟩
  · exact ⟨x, z, y, h2, h3, by
      have hset : ({x, z, y} : Finset (Fin d)) = {x, y, z} := by ext t; simp; tauto
      rw [hset]; exact hTne⟩
  · omega
  · exact ⟨z, x, y, h2, h1, by
      have hset : ({z, x, y} : Finset (Fin d)) = {x, y, z} := by ext t; simp; tauto
      rw [hset]; exact hTne⟩
  · exact ⟨y, x, z, h1, h2, by
      have hset : ({y, x, z} : Finset (Fin d)) = {x, y, z} := by ext t; simp; tauto
      rw [hset]; exact hTne⟩
  · omega
  · exact ⟨y, z, x, h3, h2, by
      have hset : ({y, z, x} : Finset (Fin d)) = {x, y, z} := by ext t; simp; tauto
      rw [hset]; exact hTne⟩
  · exact ⟨z, y, x, h3, h1, by
      have hset : ({z, y, x} : Finset (Fin d)) = {x, y, z} := by ext t; simp; tauto
      rw [hset]; exact hTne⟩


private theorem gen_typeF_deg4_kill (c : GenProfileCert)
    (hbLen : c.basisS.length = c.r1)
    {qtDual : List Nat} {S_qy : Nat} {wits : List (List Nat)}
    (hchk : checkDeg4TFWits c.d c.basisS qtDual S_qy wits = true)
    {h z : F2Fun c.d} {m : ℕ}
    {ah az : F2Fun c.d} (hah : ah ∈ affineSubspace c.d) (haz : az ∈ affineSubspace c.d)
    (hh_rep : h = quadFunOfAlt (natToAltMat c.d (xorList c.basisS m 0)) + ah)
    (hz_rep : z = quadFunOfAlt (natToAltMat c.d S_qy) + az)
    (hprod0 : h * z = 0) :
    ∀ H ∈ qtDual, parityNat c.r1 (H &&& m) false = false := by
  unfold checkDeg4TFWits at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨hlen, hall⟩
  have hah1 : ah ∈ polySubspace c.d 1 := polySubspace_one_eq_affineSubspace c.d ▸ hah
  have haz1 : az ∈ polySubspace c.d 1 := polySubspace_one_eq_affineSubspace c.d ▸ haz
  intro H hH
  obtain ⟨idx, hidx, hH_eq⟩ := List.getElem_of_mem hH
  have hpair : (H, wits[idx]'(by omega)) ∈ qtDual.zip wits :=
    List.mem_iff_getElem.mpr ⟨idx, by simp [hlen, hidx], by simp [hH_eq]⟩
  have hok := List.all_eq_true.mp hall _ hpair
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨hord, hfold_eq⟩
  have hq_ann : ∀ q ∈ wits[idx]'(by omega),
      dotProduct (natToVec c.r1 (deg4RowBitmask S_qy (q &&& 15) ((q >>> 4) &&& 15)
        ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) c.basisS 1 0)) (natToVec c.r1 m) = 0 := by
    intro q hq
    have ho := List.all_eq_true.mp hord q hq
    simp only [quadOrdered, Bool.and_eq_true, decide_eq_true_eq] at ho
    rcases ho with ⟨⟨⟨hab, hbc⟩, hce⟩, hed⟩
    set a : Fin c.d := ⟨q &&& 15, by omega⟩
    set b : Fin c.d := ⟨(q >>> 4) &&& 15, by omega⟩
    set cc : Fin c.d := ⟨(q >>> 8) &&& 15, by omega⟩
    set e : Fin c.d := ⟨(q >>> 12) &&& 15, by omega⟩
    have hcard : ({a, b, cc, e} : Finset (Fin c.d)).card = 4 := by
      have habF : a < b := hab
      have hbcF : b < cc := hbc
      have hceF : cc < e := hce
      have h1 : a ≠ b := Fin.ne_of_lt habF
      have h2 : a ≠ cc := Fin.ne_of_lt (lt_trans habF hbcF)
      have h3 : a ≠ e := Fin.ne_of_lt (lt_trans (lt_trans habF hbcF) hceF)
      have h4 : b ≠ cc := Fin.ne_of_lt hbcF
      have h5 : b ≠ e := Fin.ne_of_lt (lt_trans hbcF hceF)
      have h6 : cc ≠ e := Fin.ne_of_lt hceF
      simp [h1, h2, h3, h4, h5, h6]
    rw [← hbLen, deg4RowBitmask_dotProduct, deg4Packed_z2 (a := a) (b := b) (c := cc) (e := e) hab hbc hce]
    have hzero4 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d)) (h * z) = 0 := by rw [hprod0, map_zero]
    rw [hh_rep, hz_rep, add_mul, mul_add, mul_add, map_add, map_add, map_add] at hzero4
    have h1 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d))
        (quadFunOfAlt (natToAltMat c.d (xorList c.basisS m 0)) * az) = 0 :=
      anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
        (polySubspace_mul_mem_of_le (quadFunOfAlt_mem_polySubspace _) haz1 (by omega : 2 + 1 ≤ 3))
    have h2 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d))
        (ah * quadFunOfAlt (natToAltMat c.d S_qy)) = 0 :=
      anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
        (polySubspace_mul_mem_of_le hah1 (quadFunOfAlt_mem_polySubspace _) (by omega : 1 + 2 ≤ 3))
    have h3 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d)) (ah * az) = 0 :=
      anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
        (polySubspace_mul_mem_of_le hah1 haz1 (by omega : 1 + 1 ≤ 3))
    rw [h1, h2, h3, add_zero, add_zero, add_zero] at hzero4
    exact hzero4
  have hfold_ann : ∀ (qs : List Nat) (acc : Nat),
      (∀ q ∈ qs, dotProduct (natToVec c.r1 (deg4RowBitmask S_qy (q &&& 15) ((q >>> 4) &&& 15)
        ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) c.basisS 1 0)) (natToVec c.r1 m) = 0) →
      dotProduct (natToVec c.r1 acc) (natToVec c.r1 m) = 0 →
      dotProduct (natToVec c.r1 (qs.foldl (fun a q => a ^^^ deg4RowBitmask S_qy (q &&& 15) ((q >>> 4) &&& 15)
        ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) c.basisS 1 0) acc)) (natToVec c.r1 m) = 0 := by
    intro qs
    induction qs with
    | nil => intro acc _ ha; exact ha
    | cons q rs ih =>
        intro acc hall_q ha
        simp only [List.foldl_cons]
        apply ih _ (fun r hr => hall_q r (List.mem_cons_of_mem _ hr))
        rw [natToVec_xor, add_dotProduct, ha, hall_q q (List.mem_cons_self ..), add_zero]
  have hH_dot : dotProduct (natToVec c.r1 H) (natToVec c.r1 m) = 0 := by
    rw [← hfold_eq]
    exact hfold_ann _ 0 hq_ann (by rw [natToVec_zero, zero_dotProduct])
  have hz : (if parityNat c.r1 (H &&& m) false then (1 : ZMod 2) else 0) = 0 := by
    rw [parityNat_and_eq_dotProduct]; exact hH_dot
  cases hp : parityNat c.r1 (H &&& m) false
  · rfl
  · rw [hp] at hz; exact absurd hz (by decide)

/-- Rank-2 hyperplane Type-F reduction: if `(x₀ + g') * y₀ = f + γ • g'`, `h := f + γ • x₀` has `pf4 ≠ 0`,
and `z := y₀ + (γ + 1) • 1` has `altMat z = wedgeMat α β`, then `g'` restricts to `Poly_2(d - 1)` on BOTH
`H_α` (`hypEmbed d α cα`) and `H_β` (`hypEmbed d β cβ`)! -/
private theorem gen_typeF_rk2_hyp {d : ℕ}
    {x₀ y₀ f g' : F2Fun d} (hx₀ : x₀ ∈ polySubspace d 2) (hy₀ : y₀ ∈ polySubspace d 2)
    (hf : f ∈ polySubspace d 2) (γ : ZMod 2)
    (heq : (x₀ + g') * y₀ = f + γ • g')
    (hprod0 : (f + γ • x₀) * (y₀ + (γ + 1) • (1 : F2Fun d)) = 0)
    (hpf4 : ∃ a b c e : Fin d, pfaff4 (altMat (f + γ • x₀)) a b c e ≠ 0)
    {α β : ℕ} (hα_pos : 0 < α) (hα_lt : α < 2 ^ d) (hβ_pos : 0 < β) (hβ_lt : β < 2 ^ d)
    (hzAlt : altMat (y₀ + (γ + 1) • (1 : F2Fun d)) = wedgeMat (natToVec d α) (natToVec d β)) :
    (∃ cα : Bool, pullbackLin (hypEmbed d α cα) g' ∈ polySubspace (d - 1) 2) ∧
    (∃ cβ : Bool, pullbackLin (hypEmbed d β cβ) g' ∈ polySubspace (d - 1) 2) := by
  have hhP2 : f + γ • x₀ ∈ polySubspace d 2 := Submodule.add_mem _ hf (Submodule.smul_mem _ _ hx₀)
  have hzP2 : y₀ + (γ + 1) • (1 : F2Fun d) ∈ polySubspace d 2 :=
    Submodule.add_mem _ hy₀ (Submodule.smul_mem _ _ (polySubspace_mono (by omega : 1 ≤ 2)
      (polySubspace_one_eq_affineSubspace d ▸ one_mem_affineSubspace d)))
  obtain ⟨cα, cβ, hz_fac⟩ := rank2_annihilator_factors_of_rk_ge_4 hhP2 hzP2 hprod0 hzAlt hpf4
  have hside : ∀ (h : ℕ) (hpos : 0 < h) (hlt : h < 2 ^ d) (ch : ZMod 2),
      (∀ y : Fin (d - 1) → Bool, (y₀ + (γ + 1) • (1 : F2Fun d)) (hypEmbed d h (z2ToBool ch) y) = 0) →
      pullbackLin (hypEmbed d h (z2ToBool ch)) g' ∈ polySubspace (d - 1) 2 := by
    intro h hpos hlt ch hzy0
    have hpull_eq : pullbackLin (hypEmbed d h (z2ToBool ch)) g' =
        pullbackLin (hypEmbed d h (z2ToBool ch)) (if γ = 0 then f + x₀ else f) := by
      funext y
      have h1 := congrFun heq (hypEmbed d h (z2ToBool ch) y)
      have h2 := hzy0 y
      simp only [pullbackLin_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply] at h1 h2 ⊢
      rcases z2_eq_zero_or_one γ with rfl | rfl
      · simp only [zero_add, one_mul, ↓reduceIte, Pi.add_apply] at h1 h2 ⊢
        have hy1 : y₀ (hypEmbed d h (z2ToBool ch) y) = 1 := by
          rcases z2_eq_zero_or_one (y₀ (hypEmbed d h (z2ToBool ch) y)) with h0 | h1'
          · rw [h0] at h2; exact absurd h2 (by decide)
          · exact h1'
        rw [hy1, mul_one, zero_mul, add_zero] at h1
        have hx2 := MulMCFiniteLadder.z2_add_self (x₀ (hypEmbed d h (z2ToBool ch) y))
        calc g' (hypEmbed d h (z2ToBool ch) y)
            = (x₀ (hypEmbed d h (z2ToBool ch) y) + g' (hypEmbed d h (z2ToBool ch) y)) +
              x₀ (hypEmbed d h (z2ToBool ch) y) := by
                rw [add_comm (x₀ _), add_assoc, hx2, add_zero]
          _ = f (hypEmbed d h (z2ToBool ch) y) + x₀ (hypEmbed d h (z2ToBool ch) y) := by rw [h1]
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have hne : (1 : ZMod 2) ≠ 0 := by decide
        simp only [h11, zero_mul, add_zero, one_mul, hne, ↓reduceIte] at h1 h2 ⊢
        rw [h2, mul_zero] at h1
        have hf2 := MulMCFiniteLadder.z2_add_self (f (hypEmbed d h (z2ToBool ch) y))
        calc g' (hypEmbed d h (z2ToBool ch) y)
            = (f (hypEmbed d h (z2ToBool ch) y) + g' (hypEmbed d h (z2ToBool ch) y)) +
              f (hypEmbed d h (z2ToBool ch) y) := by
                rw [add_comm (f _), add_assoc, hf2, add_zero]
          _ = 0 + f (hypEmbed d h (z2ToBool ch) y) := by rw [← h1]
          _ = f (hypEmbed d h (z2ToBool ch) y) := zero_add _
    rw [hpull_eq]
    apply pullbackLin_mem_polySubspace (hypEmbed_isAffineMap hpos hlt _)
    split_ifs
    · exact Submodule.add_mem _ hf hx₀
    · exact hf
  refine ⟨⟨z2ToBool cα, hside α hα_pos hα_lt cα fun y => ?_⟩,
          ⟨z2ToBool cβ, hside β hβ_pos hβ_lt cβ fun y => ?_⟩⟩
  · rw [hz_fac]
    simp only [Pi.mul_apply, Pi.add_apply, constFun, hypEmbed_linForm hα_pos hα_lt, boolToZ2_z2ToBool,
      MulMCFiniteLadder.z2_add_self, zero_mul]
  · rw [hz_fac]
    simp only [Pi.mul_apply, Pi.add_apply, constFun, hypEmbed_linForm hβ_pos hβ_lt, boolToZ2_z2ToBool,
      MulMCFiniteLadder.z2_add_self, mul_zero]

private theorem isAltMat_wedgeMat {d : ℕ} (a b : Fin d → ZMod 2) : IsAltMat (wedgeMat a b) :=
  ⟨fun i => by simp [wedgeMat, MulMCFiniteLadder.z2_add_self],
   fun i j => by simp only [wedgeMat, Matrix.of_apply]; ring⟩

private theorem isAltMat_add {d : ℕ} {A B : Matrix (Fin d) (Fin d) (ZMod 2)}
    (hA : IsAltMat A) (hB : IsAltMat B) : IsAltMat (A + B) :=
  ⟨fun i => by simp [hA.1 i, hB.1 i], fun i j => by simp [hA.2 i j, hB.2 i j]⟩

private theorem and_mask_lt_two_pow (x d : ℕ) : x &&& ((1 <<< d) - 1) < 2 ^ d := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt x (Nat.two_pow_pos d)

private theorem xorList_mem_spanList (bs : List Nat) {idx : ℕ} (hidx : idx < 2 ^ bs.length) :
    xorList bs idx 0 ∈ spanList bs [0] :=
  List.mem_iff_getElem.mpr ⟨idx, by rw [spanList_length]; exact hidx, spanList_getElem bs idx hidx⟩

private theorem block_extract_of_eq_natToVec {d k sol : ℕ} (hd : 0 < d)
    (vs : Fin k → Fin d → ZMod 2)
    (heq : (fun idx : Fin (k * d) =>
      vs ⟨idx.val / d, Nat.div_lt_of_lt_mul (mul_comm k d ▸ idx.isLt)⟩
         ⟨idx.val % d, Nat.mod_lt _ hd⟩) = natToVec (k * d) sol)
    (j : Fin k) :
    vs j = natToVec d ((sol >>> (j.val * d)) &&& ((1 <<< d) - 1)) := by
  funext i
  have hidx : j.val * d + i.val < k * d := by
    have h1 : j.val + 1 ≤ k := j.isLt
    have h2 : (j.val + 1) * d ≤ k * d := Nat.mul_le_mul_right d h1
    linarith [i.isLt]
  have h := congrFun heq ⟨j.val * d + i.val, hidx⟩
  have hdiv : (j.val * d + i.val) / d = j.val := by
    rw [mul_comm j.val d, Nat.mul_add_div hd, Nat.div_eq_of_lt i.isLt, add_zero]
  have hmod : (j.val * d + i.val) % d = i.val := by
    rw [mul_comm j.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  have hL : vs ⟨(j.val * d + i.val) / d, Nat.div_lt_of_lt_mul (mul_comm k d ▸ hidx)⟩
      ⟨(j.val * d + i.val) % d, Nat.mod_lt _ hd⟩ = vs j i := by
    congr 1 <;> ext <;> [exact hdiv; exact hmod]
  rw [hL] at h
  rw [h]
  simp only [natToVec, Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.testBit_two_pow_sub_one, i.isLt, decide_true, Bool.and_true]

private theorem samePlane3_symm {a b x y : ℕ}
    (_ha : a ≠ 0) (_hb : b ≠ 0) (_hab : a ≠ b) (_hx : x ≠ 0) (_hy : y ≠ 0) (hxy : x ≠ y)
    (h : samePlane3 a b x y = true) : samePlane3 x y a b = true := by
  unfold samePlane3 at h ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h ⊢
  rcases h with ⟨hx_in, hy_in⟩
  rcases hx_in with (hx_a | hx_b) | hx_ab <;> rcases hy_in with (hy_a | hy_b) | hy_ab
  · exact absurd (hx_a.trans hy_a.symm) hxy
  · simp [hx_a, hy_b]
  · have hq : x ^^^ y = b := by rw [hx_a, hy_ab, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    simp [← hx_a, ← hq]
  · simp [hx_b, hy_a]
  · exact absurd (hx_b.trans hy_b.symm) hxy
  · have hq : x ^^^ y = a := by rw [hx_b, hy_ab, Nat.xor_comm a b, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    simp [← hx_b, ← hq]
  · have hq : x ^^^ y = b := by rw [hx_ab, hy_a, Nat.xor_comm a b, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    simp [← hy_a, ← hq]
  · have hq : x ^^^ y = a := by rw [hx_ab, hy_b, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    simp [← hy_b, ← hq]
  · exact absurd (hx_ab.trans hy_ab.symm) hxy

private theorem gen_triple_card {d tri : ℕ} (htri : tripleOrdered d tri = true) :
    ({⟨tri &&& 15, by unfold tripleOrdered at htri; simp only [Bool.and_eq_true, decide_eq_true_eq] at htri; omega⟩,
      ⟨(tri >>> 4) &&& 15, by unfold tripleOrdered at htri; simp only [Bool.and_eq_true, decide_eq_true_eq] at htri; omega⟩,
      ⟨(tri >>> 8) &&& 15, by unfold tripleOrdered at htri; simp only [Bool.and_eq_true, decide_eq_true_eq] at htri; omega⟩} : Finset (Fin d)).card = 3 := by
  have ht := htri
  unfold tripleOrdered at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  rcases ht with ⟨⟨hab, hbc⟩, hcd⟩
  set a : Fin d := ⟨tri &&& 15, by omega⟩
  set b : Fin d := ⟨(tri >>> 4) &&& 15, by omega⟩
  set e : Fin d := ⟨(tri >>> 8) &&& 15, by omega⟩
  have habF : a < b := hab
  have hbcF : b < e := hbc
  have h1 : a ≠ b := Fin.ne_of_lt habF
  have h2 : a ≠ e := Fin.ne_of_lt (lt_trans habF hbcF)
  have h3 : b ≠ e := Fin.ne_of_lt hbcF
  rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
      Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]

private theorem gen_anfCoeffAt_triple_eq_zero {d tri : ℕ} (htri : tripleOrdered d tri = true)
    {f : F2Fun d} (hf : f ∈ polySubspace d 2) :
    anfCoeffAt
      ({⟨tri &&& 15, by unfold tripleOrdered at htri; simp only [Bool.and_eq_true, decide_eq_true_eq] at htri; omega⟩,
        ⟨(tri >>> 4) &&& 15, by unfold tripleOrdered at htri; simp only [Bool.and_eq_true, decide_eq_true_eq] at htri; omega⟩,
        ⟨(tri >>> 8) &&& 15, by unfold tripleOrdered at htri; simp only [Bool.and_eq_true, decide_eq_true_eq] at htri; omega⟩} : Finset (Fin d))
      f = 0 :=
  anfCoeffAt_eq_zero_of_mem_polySubspace (by rw [gen_triple_card htri]; omega) hf

private theorem gen_quad_card {d q : ℕ} (hq : quadOrdered d q = true) :
    ({⟨q &&& 15, by unfold quadOrdered at hq; simp only [Bool.and_eq_true, decide_eq_true_eq] at hq; omega⟩,
      ⟨(q >>> 4) &&& 15, by unfold quadOrdered at hq; simp only [Bool.and_eq_true, decide_eq_true_eq] at hq; omega⟩,
      ⟨(q >>> 8) &&& 15, by unfold quadOrdered at hq; simp only [Bool.and_eq_true, decide_eq_true_eq] at hq; omega⟩,
      ⟨(q >>> 12) &&& 15, by unfold quadOrdered at hq; simp only [Bool.and_eq_true, decide_eq_true_eq] at hq; omega⟩} : Finset (Fin d)).card = 4 := by
  have hq' := hq
  unfold quadOrdered at hq'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq'
  rcases hq' with ⟨⟨⟨hab, hbc⟩, hce⟩, hed⟩
  set a : Fin d := ⟨q &&& 15, by omega⟩
  set b : Fin d := ⟨(q >>> 4) &&& 15, by omega⟩
  set cc : Fin d := ⟨(q >>> 8) &&& 15, by omega⟩
  set e : Fin d := ⟨(q >>> 12) &&& 15, by omega⟩
  have habF : a < b := hab
  have hbcF : b < cc := hbc
  have hceF : cc < e := hce
  have h1 : a ≠ b := Fin.ne_of_lt habF
  have h2 : a ≠ cc := Fin.ne_of_lt (lt_trans habF hbcF)
  have h3 : a ≠ e := Fin.ne_of_lt (lt_trans (lt_trans habF hbcF) hceF)
  have h4 : b ≠ cc := Fin.ne_of_lt hbcF
  have h5 : b ≠ e := Fin.ne_of_lt (lt_trans hbcF hceF)
  have h6 : cc ≠ e := Fin.ne_of_lt hceF
  simp [h1, h2, h3, h4, h5, h6]

private theorem gen_anfCoeffAt_quad_prod_deg4 {d S1 S2 q : ℕ}
    (hq : quadOrdered d q = true) (a1 a2 : F2Fun d)
    (ha1 : a1 ∈ affineSubspace d) (ha2 : a2 ∈ affineSubspace d) :
    anfCoeffAt
      ({⟨q &&& 15, by unfold quadOrdered at hq; simp only [Bool.and_eq_true, decide_eq_true_eq] at hq; omega⟩,
        ⟨(q >>> 4) &&& 15, by unfold quadOrdered at hq; simp only [Bool.and_eq_true, decide_eq_true_eq] at hq; omega⟩,
        ⟨(q >>> 8) &&& 15, by unfold quadOrdered at hq; simp only [Bool.and_eq_true, decide_eq_true_eq] at hq; omega⟩,
        ⟨(q >>> 12) &&& 15, by unfold quadOrdered at hq; simp only [Bool.and_eq_true, decide_eq_true_eq] at hq; omega⟩} : Finset (Fin d))
      ((quadFunOfAlt (natToAltMat d S1) + a1) * (quadFunOfAlt (natToAltMat d S2) + a2)) =
    if deg4Packed S1 S2 (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) then 1 else 0 := by
  have hq' := hq
  unfold quadOrdered at hq'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq'
  rcases hq' with ⟨⟨⟨hab, hbc⟩, hce⟩, hed⟩
  have hcard := gen_quad_card hq
  set T : Finset (Fin d) :=
    {⟨q &&& 15, by omega⟩, ⟨(q >>> 4) &&& 15, by omega⟩,
     ⟨(q >>> 8) &&& 15, by omega⟩, ⟨(q >>> 12) &&& 15, by omega⟩}
  have hTgt : 3 < T.card := by omega
  have ha1' : a1 ∈ polySubspace d 1 := polySubspace_one_eq_affineSubspace d ▸ ha1
  have ha2' : a2 ∈ polySubspace d 1 := polySubspace_one_eq_affineSubspace d ▸ ha2
  change anfCoeffAt T _ = _
  rw [add_mul, mul_add, mul_add, map_add, map_add, map_add]
  have h1 : anfCoeffAt T (quadFunOfAlt (natToAltMat d S1) * a2) = 0 :=
    anfCoeffAt_eq_zero_of_mem_polySubspace hTgt
      (polySubspace_mul_mem_of_le (quadFunOfAlt_mem_polySubspace _) ha2' (by omega : 2 + 1 ≤ 3))
  have h2 : anfCoeffAt T (a1 * quadFunOfAlt (natToAltMat d S2)) = 0 :=
    anfCoeffAt_eq_zero_of_mem_polySubspace hTgt
      (polySubspace_mul_mem_of_le ha1' (quadFunOfAlt_mem_polySubspace _) (by omega : 1 + 2 ≤ 3))
  have h3 : anfCoeffAt T (a1 * a2) = 0 :=
    anfCoeffAt_eq_zero_of_mem_polySubspace hTgt
      (polySubspace_mul_mem_of_le ha1' ha2' (by omega : 1 + 1 ≤ 3))
  rw [h1, h2, h3, add_zero, add_zero, add_zero]
  exact (deg4Packed_z2 (a := ⟨q &&& 15, by omega⟩) (b := ⟨(q >>> 4) &&& 15, by omega⟩)
    (c := ⟨(q >>> 8) &&& 15, by omega⟩) (e := ⟨(q >>> 12) &&& 15, by omega⟩) hab hbc hce).symm

/-- Unified 4-case `(α, β)` + `(1, 1)` shear reduction for `IsMulClosedIn (A ⊔ span{g'}) (Q ⊔ span{g'})`. -/
private theorem gen_mulClosed_of_typeF_typeL {d : ℕ}
    {A Q : Submodule (ZMod 2) (F2Fun d)} {g' : F2Fun d}
    (hQA : Q ≤ A) (hQ_P2 : Q ≤ polySubspace d 2) (hA_P2 : A ≤ polySubspace d 2)
    (hAffQ : affineSubspace d ≤ Q) (hRk2Q : rk2Closure A ≤ Q)
    (hTypeF : ∀ x₀ ∈ Q, ∀ y₀ ∈ Q, ∀ f ∈ A, ∀ γ : ZMod 2,
      (x₀ + g') * y₀ = f + γ • g' → f ∈ Q)
    (hTypeL1 : ∀ x₀ ∈ Q, ∀ y₀ ∈ Q, ∀ f ∈ A,
      x₀ * y₀ = f + g' → f ∈ Q) :
    IsMulClosedIn (A ⊔ Submodule.span (ZMod 2) {g'}) (Q ⊔ Submodule.span (ZMod 2) {g'}) := by
  intro X hX Y hY hXY
  rcases Submodule.mem_sup.mp hX with ⟨x₀, hx₀, sx, hsx, rfl⟩
  rcases Submodule.mem_span_singleton.mp hsx with ⟨α, rfl⟩
  rcases Submodule.mem_sup.mp hY with ⟨y₀, hy₀, sy, hsy, rfl⟩
  rcases Submodule.mem_span_singleton.mp hsy with ⟨β, rfl⟩
  rcases Submodule.mem_sup.mp hXY with ⟨f, hfA, sf, hsf, heq_xy⟩
  rcases Submodule.mem_span_singleton.mp hsf with ⟨γ, rfl⟩
  have hfQ : f ∈ Q := by
    rcases z2_eq_zero_or_one α with rfl | rfl <;> rcases z2_eq_zero_or_one β with rfl | rfl
    · simp only [zero_smul, add_zero] at heq_xy
      rcases z2_eq_zero_or_one γ with rfl | rfl
      · simp only [zero_smul, add_zero] at heq_xy
        rcases quad_prod_rigidity x₀ y₀ (hQ_P2 hx₀) (hQ_P2 hy₀) (heq_xy ▸ hA_P2 hfA) with
          ⟨a, b, ha, hb, hab⟩ | ⟨c1, c2, c3, hlin⟩
        · exact hRk2Q (Submodule.mem_sup_right (Submodule.subset_span ⟨hfA, a, b, ha, hb, heq_xy.trans hab⟩))
        · rw [heq_xy, hlin]
          exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ c1 hx₀) (Submodule.smul_mem _ c2 hy₀))
            (Submodule.smul_mem _ c3 (hAffQ (one_mem_affineSubspace d)))
      · simp only [one_smul] at heq_xy
        exact hTypeL1 x₀ hx₀ y₀ hy₀ f hfA heq_xy.symm
    · simp only [zero_smul, add_zero, one_smul] at heq_xy
      exact hTypeF y₀ hy₀ x₀ hx₀ f hfA γ (mul_comm x₀ (y₀ + g') ▸ heq_xy.symm)
    · simp only [zero_smul, add_zero, one_smul] at heq_xy
      exact hTypeF x₀ hx₀ y₀ hy₀ f hfA γ heq_xy.symm
    · simp only [one_smul] at heq_xy
      have hshear : (x₀ + g') * (x₀ + y₀) = (f + x₀) + (γ + 1) • g' := by
        funext t
        have ht := congrFun heq_xy t
        simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at ht ⊢
        have hsq : (x₀ t + g' t) * (x₀ t + g' t) = x₀ t + g' t := z2_mul_self _
        have h2 : g' t + g' t = 0 := MulMCFiniteLadder.z2_add_self _
        calc (x₀ t + g' t) * (x₀ t + y₀ t)
            = (x₀ t + g' t) * (x₀ t + g' t) + (x₀ t + g' t) * (y₀ t + g' t) := by
                have : x₀ t + y₀ t = (x₀ t + g' t) + (y₀ t + g' t) := by
                  calc x₀ t + y₀ t = x₀ t + y₀ t + (g' t + g' t) := by rw [h2, add_zero]
                    _ = _ := by ring
                rw [this, mul_add]
          _ = (x₀ t + g' t) + (f t + γ * g' t) := by rw [hsq, ← ht]
          _ = (f t + x₀ t) + (γ + 1) * g' t := by ring
      have hfxQ := hTypeF x₀ hx₀ (x₀ + y₀) (Submodule.add_mem _ hx₀ hy₀) (f + x₀)
        (Submodule.add_mem _ hfA (hQA hx₀)) (γ + 1) hshear
      have hf_eq : f = (f + x₀) + x₀ := by rw [add_assoc, f2fun_add_self, add_zero]
      exact hf_eq ▸ Submodule.add_mem _ hfxQ hx₀
  rw [← heq_xy]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hfQ)
    (Submodule.mem_sup_right (Submodule.smul_mem _ γ (Submodule.mem_span_singleton_self _)))

/-- Common Type-F preparation: handles `z ∈ affineSubspace` universally and reduces the remaining case
to a nonzero `qy = xorList qt (k + 1) 0` with `h * z = 0` and `h = f + γ • x₀`, `z = y₀ + (γ + 1) • 1`. -/
private theorem gen_typeF_prep (c : GenProfileCert) (qprime : List Nat)
    (hbLen : c.basisS.length = c.r1)
    (hRk2Eq : rk2Closure (genAmbientSubspace c) = genQstarSpace c)
    {g' x₀ y₀ f : F2Fun c.d} {γ : ZMod 2}
    (hg'_notP2 : g' ∉ polySubspace c.d 2)
    (hx₀ : x₀ ∈ genQtrapSpace c qprime) (hy₀ : y₀ ∈ genQtrapSpace c qprime)
    (hfA : f ∈ genAmbientSubspace c)
    (heq : (x₀ + g') * y₀ = f + γ • g') :
    f ∈ genQtrapSpace c qprime ∨
    ∃ (k : ℕ), k < (1 <<< (c.rk2Basis.map (·.1) ++ qprime).length) - 1 ∧
      let h := f + γ • x₀
      let z := y₀ + (γ + 1) • (1 : F2Fun c.d)
      ∃ (m_h : ℕ), m_h < 2 ^ c.r1 ∧
      ∃ (a_h a_z : F2Fun c.d), a_h ∈ affineSubspace c.d ∧ a_z ∈ affineSubspace c.d ∧
        h ∈ genAmbientSubspace c ∧ (h ∈ genQtrapSpace c qprime → f ∈ genQtrapSpace c qprime) ∧
        h = quadFunOfAlt (natToAltMat c.d (xorList c.basisS m_h 0)) + a_h ∧
        z = quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1) ++ qprime) (k + 1) 0) 0)) + a_z ∧
        h * z = 0 := by
  let qt := c.rk2Basis.map (·.1) ++ qprime
  let h : F2Fun c.d := f + γ • x₀
  let z : F2Fun c.d := y₀ + (γ + 1) • (1 : F2Fun c.d)
  have hA_le_P2 : genAmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  have hhA : h ∈ genAmbientSubspace c :=
    Submodule.add_mem _ hfA (Submodule.smul_mem _ γ (gen_qtrap_le_ambient c qprime hx₀))
  have hh_to_f : h ∈ genQtrapSpace c qprime → f ∈ genQtrapSpace c qprime := fun hhT => by
    have hf_eq : f = h + γ • x₀ := by dsimp only [h]; rw [add_assoc, f2fun_add_self, add_zero]
    exact hf_eq ▸ Submodule.add_mem _ hhT (Submodule.smul_mem _ γ hx₀)
  have hprod0 : h * z = 0 := by
    funext t
    have ht := congrFun heq t
    simp only [h, z, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, Pi.zero_apply] at ht ⊢
    rcases z2_eq_zero_or_one γ with rfl | rfl <;> rcases z2_eq_zero_or_one (y₀ t) with hy0 | hy1
    · rw [hy0, mul_zero, zero_mul, add_zero] at ht
      rw [← ht, hy0]; simp
    · rw [hy1]; simp [show (1 : ZMod 2) + 1 = 0 by decide]
    · rw [hy0]; simp [show (1 : ZMod 2) + 1 = 0 by decide]
    · rw [hy1, mul_one, one_mul] at ht
      have hfx0 : f t + x₀ t = 0 := by
        have hg2 := MulMCFiniteLadder.z2_add_self (g' t)
        have hx2 := MulMCFiniteLadder.z2_add_self (x₀ t)
        calc f t + x₀ t = (f t + g' t) + (x₀ t + g' t) := by
              calc f t + x₀ t = f t + x₀ t + (g' t + g' t) := by rw [hg2, add_zero]
                _ = _ := by ring
          _ = (x₀ t + g' t) + (x₀ t + g' t) := by rw [← ht]
          _ = 0 := MulMCFiniteLadder.z2_add_self _
      rw [one_mul, hfx0, zero_mul]
  have hzT : z ∈ genQtrapSpace c qprime :=
    Submodule.add_mem _ hy₀ (Submodule.smul_mem _ _ (Submodule.mem_sup_left (one_mem_affineSubspace c.d)))
  rw [genQtrapSpace, gen_mem_quadSpan_iff] at hzT
  rcases hzT with ⟨iz, hiz, a_z, ha_z, hz_rep⟩
  have hiz_lt : iz < 2 ^ qt.length := by simpa [genQtP, qt] using hiz
  have hqt_map : xorList (genQtP c qprime) iz 0 = xorList c.basisS (xorList qt iz 0) 0 := by
    rw [genQtP, xorList_xorList_map]
    have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
    rw [hx0, Nat.zero_xor]
  rw [hqt_map] at hz_rep
  by_cases hiz0 : iz = 0
  · left
    have hz_aff : z ∈ affineSubspace c.d := by
      have hx0 : xorList qt 0 0 = 0 := by cases qt <;> rfl
      have hxb0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
      rw [hz_rep, hiz0, hx0, hxb0, natToAltMat_zero, quadFunOfAlt_zero, zero_add]
      exact ha_z
    by_cases hz0 : z = 0
    · exfalso; apply hg'_notP2
      have hy_eq : y₀ = (γ + 1) • (1 : F2Fun c.d) := by
        calc y₀ = z + (γ + 1) • (1 : F2Fun c.d) := by dsimp only [z]; rw [add_assoc, f2fun_add_self, add_zero]
          _ = (γ + 1) • (1 : F2Fun c.d) := by rw [hz0, zero_add]
      rcases z2_eq_zero_or_one γ with rfl | rfl
      · simp only [zero_add, one_smul] at hy_eq
        rw [hy_eq, mul_one, zero_smul, add_zero] at heq
        have hg_eq : g' = f + x₀ := by
          calc g' = (x₀ + g') + x₀ := by rw [add_comm x₀ g', add_assoc, f2fun_add_self, add_zero]
            _ = f + x₀ := by rw [heq]
        exact hg_eq ▸ hA_le_P2 (Submodule.add_mem _ hfA (gen_qtrap_le_ambient c qprime hx₀))
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [h11, zero_smul] at hy_eq
        rw [hy_eq, mul_zero, one_smul] at heq
        have hg_eq : g' = f := by
          calc g' = (f + g') + f := by rw [add_comm f g', add_assoc, f2fun_add_self, add_zero]
            _ = 0 + f := by rw [← heq]
            _ = f := zero_add f
        exact hg_eq ▸ hA_le_P2 hfA
    · by_cases hz1 : z = 1
      · apply hh_to_f
        have hh0 : h = 0 := by rw [← mul_one h, ← hz1, hprod0]
        rw [hh0]; exact Submodule.zero_mem _
      · apply hh_to_f
        obtain ⟨q_aff, hq_aff, hh_fac⟩ := eq_mul_of_mul_eq_zero_quad (hA_le_P2 hhA) hz_aff hz0 hz1 hprod0
        have hh_rk2 : h ∈ rk2Closure (genAmbientSubspace c) :=
          Submodule.mem_sup_right (Submodule.subset_span
            ⟨hhA, z + 1, q_aff, Submodule.add_mem _ hz_aff (one_mem_affineSubspace c.d), hq_aff, hh_fac⟩)
        exact gen_qstar_le_qtrap c qprime (hRk2Eq ▸ hh_rk2)
  · right
    obtain ⟨m_h, hm_h, a_h, ha_h, hh_rep⟩ := (gen_mem_ambient_iff c hbLen h).mp hhA
    refine ⟨iz - 1, ?_, m_h, hm_h, a_h, a_z, ha_h, ha_z, hhA, hh_to_f, hh_rep, ?_, hprod0⟩
    · dsimp only [qt] at hiz_lt
      simp only [Nat.shiftLeft_eq, Nat.one_mul]; omega
    · rw [show iz - 1 + 1 = iz by omega]; exact hz_rep

/-- Common Type-L canonicalization (`x₀ * y₀ = f + g'`): strips constants and reduces to either
L1 (Cubic LHS with `1 ≤ qBIdx < 2^qt.length`) or L2 (canonical Plane LHS `0 < q3 < q4 < q3 ^^^ q4`). -/
private theorem gen_typeL_canon (c : GenProfileCert) (qprime : List Nat)
    {g' x₀ y₀ f : F2Fun c.d}
    (hg'_notP2 : g' ∉ polySubspace c.d 2)
    (hx₀ : x₀ ∈ genQtrapSpace c qprime) (hy₀ : y₀ ∈ genQtrapSpace c qprime)
    (hfA : f ∈ genAmbientSubspace c)
    (heq : x₀ * y₀ = f + g') :
    let qt := c.rk2Basis.map (·.1) ++ qprime
    (∃ qBIdx : ℕ, 1 ≤ qBIdx ∧ qBIdx < 2 ^ qt.length ∧
      ∃ (lB ly : Fin c.d → ZMod 2) (f₂ : F2Fun c.d),
        f₂ ∈ genAmbientSubspace c ∧ (f₂ ∈ genQtrapSpace c qprime → f ∈ genQtrapSpace c qprime) ∧
        linForm lB * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList qt qBIdx 0) 0)) + linForm ly) = f₂ + g') ∨
    (∃ q3 q4 : ℕ, q3 ∈ (spanList qt [0]).tail! ∧ q4 ∈ (spanList qt [0]).tail! ∧
      0 < q3 ∧ q3 < q4 ∧ q4 < q3 ^^^ q4 ∧
      ∃ (l3 l4 : Fin c.d → ZMod 2) (f₂ : F2Fun c.d),
        f₂ ∈ genAmbientSubspace c ∧ (f₂ ∈ genQtrapSpace c qprime → f ∈ genQtrapSpace c qprime) ∧
        (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q3 0)) + linForm l3) *
        (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q4 0)) + linForm l4) = f₂ + g') := by
  intro qt
  have hA_le_P2 : genAmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  have hqt_map : ∀ idx, xorList (genQtP c qprime) idx 0 = xorList c.basisS (xorList qt idx 0) 0 := by
    intro idx
    rw [genQtP, xorList_xorList_map]
    have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
    rw [hx0, Nat.zero_xor]
  rw [genQtrapSpace, gen_mem_quadSpan_iff] at hx₀ hy₀
  rcases hx₀ with ⟨ix, hix, ax, hax, hx_rep⟩
  rcases hy₀ with ⟨iy, hiy, ay, hay, hy_rep⟩
  have hix_lt : ix < 2 ^ qt.length := by simpa [genQtP, qt] using hix
  have hiy_lt : iy < 2 ^ qt.length := by simpa [genQtP, qt] using hiy
  rw [hqt_map] at hx_rep hy_rep
  obtain ⟨cx, lx, rfl⟩ := affineSubspace_eq_const_add_linForm hax
  obtain ⟨cy, ly, rfl⟩ := affineSubspace_eq_const_add_linForm hay
  let qx := xorList qt ix 0
  let qy := xorList qt iy 0
  let x₁ : F2Fun c.d := quadFunOfAlt (natToAltMat c.d (xorList c.basisS qx 0)) + linForm lx
  let y₁ : F2Fun c.d := quadFunOfAlt (natToAltMat c.d (xorList c.basisS qy 0)) + linForm ly
  have hx₁T : x₁ ∈ genQtrapSpace c qprime := by
    rw [genQtrapSpace, gen_mem_quadSpan_iff]
    exact ⟨ix, hix, linForm lx, linForm_mem_affineSubspace lx, by rw [hqt_map]⟩
  have hy₁T : y₁ ∈ genQtrapSpace c qprime := by
    rw [genQtrapSpace, gen_mem_quadSpan_iff]
    exact ⟨iy, hiy, linForm ly, linForm_mem_affineSubspace ly, by rw [hqt_map]⟩
  let rem1 : F2Fun c.d := cy • x₁ + cx • y₁ + constFun (cx * cy)
  have hrem1T : rem1 ∈ genQtrapSpace c qprime :=
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hx₁T) (Submodule.smul_mem _ _ hy₁T))
      (Submodule.mem_sup_left (constFun_mem_affineSubspace _))
  let f₁ : F2Fun c.d := f + rem1
  have hf₁A : f₁ ∈ genAmbientSubspace c := Submodule.add_mem _ hfA (gen_qtrap_le_ambient c qprime hrem1T)
  have hf₁_to_f : f₁ ∈ genQtrapSpace c qprime → f ∈ genQtrapSpace c qprime := fun hf₁T => by
    have : f = f₁ + rem1 := by dsimp only [f₁]; rw [add_assoc, f2fun_add_self, add_zero]
    exact this ▸ Submodule.add_mem _ hf₁T hrem1T
  have heq1 : x₁ * y₁ = f₁ + g' := by
    funext t
    have ht := congrFun heq t
    have hx_t : x₀ t = x₁ t + cx := by
      have := congrFun hx_rep t; simp only [x₁, qx, Pi.add_apply, constFun] at this ⊢; rw [this]; ring
    have hy_t : y₀ t = y₁ t + cy := by
      have := congrFun hy_rep t; simp only [y₁, qy, Pi.add_apply, constFun] at this ⊢; rw [this]; ring
    simp only [f₁, rem1, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, constFun] at ht ⊢
    rw [hx_t, hy_t] at ht
    have h2 := MulMCFiniteLadder.z2_add_self (cy * x₁ t + cx * y₁ t + cx * cy)
    calc x₁ t * y₁ t = (x₁ t + cx) * (y₁ t + cy) + (cy * x₁ t + cx * y₁ t + cx * cy) := by
          calc x₁ t * y₁ t = x₁ t * y₁ t + ((cy * x₁ t + cx * y₁ t + cx * cy) + (cy * x₁ t + cx * y₁ t + cx * cy)) := by
                rw [h2, add_zero]
            _ = _ := by ring
      _ = (f t + g' t) + (cy * x₁ t + cx * y₁ t + cx * cy) := by rw [ht]
      _ = _ := by ring
  have hxb0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
  have hqt0 : xorList qt 0 0 = 0 := by cases qt <;> rfl
  by_cases hqx0 : qx = 0
  · have hx₁_lin : x₁ = linForm lx := by
      dsimp only [x₁]; rw [hqx0, hxb0, natToAltMat_zero, quadFunOfAlt_zero, zero_add]
    by_cases hqy0 : qy = 0
    · exfalso; apply hg'_notP2
      have hy₁_lin : y₁ = linForm ly := by
        dsimp only [y₁]; rw [hqy0, hxb0, natToAltMat_zero, quadFunOfAlt_zero, zero_add]
      have hg_eq : g' = linForm lx * linForm ly + f₁ := by
        rw [← hx₁_lin, ← hy₁_lin, heq1, add_comm f₁ g', add_assoc, f2fun_add_self, add_zero]
      exact hg_eq ▸ Submodule.add_mem _
        (linForm_mul_linForm_mem_polySubspace_two lx ly)
        (hA_le_P2 hf₁A)
    · left
      have hiy_pos : 1 ≤ iy := by
        by_contra h0
        have : iy = 0 := by omega
        exact hqy0 (by dsimp only [qy]; rw [this, hqt0])
      exact ⟨iy, hiy_pos, hiy_lt, lx, ly, f₁, hf₁A, hf₁_to_f, by rw [← hx₁_lin]; exact heq1⟩
  · by_cases hqy0 : qy = 0
    · left
      have hy₁_lin : y₁ = linForm ly := by
        dsimp only [y₁]; rw [hqy0, hxb0, natToAltMat_zero, quadFunOfAlt_zero, zero_add]
      have hix_pos : 1 ≤ ix := by
        by_contra h0
        have : ix = 0 := by omega
        exact hqx0 (by dsimp only [qx]; rw [this, hqt0])
      exact ⟨ix, hix_pos, hix_lt, ly, lx, f₁, hf₁A, hf₁_to_f, by rw [← hy₁_lin, mul_comm y₁ x₁]; exact heq1⟩
    · by_cases hqxy : qx = qy
      · left
        have hiy_pos : 1 ≤ iy := by
          by_contra h0
          have : iy = 0 := by omega
          exact hqy0 (by dsimp only [qy]; rw [this, hqt0])
        refine ⟨iy, hiy_pos, hiy_lt, lx + ly, ly, f₁ + y₁,
          Submodule.add_mem _ hf₁A (gen_qtrap_le_ambient c qprime hy₁T),
          fun hf₂T => hf₁_to_f (by
            have : f₁ = (f₁ + y₁) + y₁ := by rw [add_assoc, f2fun_add_self, add_zero]
            exact this ▸ Submodule.add_mem _ hf₂T hy₁T), ?_⟩
        have hdiff : x₁ + y₁ = linForm (lx + ly) := by
          dsimp only [x₁, y₁]; rw [hqxy]
          have hlin : linForm (lx + ly) = linForm lx + linForm ly := by
            funext t; simp [linForm, add_mul, Finset.sum_add_distrib]
          rw [hlin]; funext t; simp only [Pi.add_apply]
          have h2 := MulMCFiniteLadder.z2_add_self (quadFunOfAlt (natToAltMat c.d (xorList c.basisS qy 0)) t)
          calc _ = (quadFunOfAlt (natToAltMat c.d (xorList c.basisS qy 0)) t +
                    quadFunOfAlt (natToAltMat c.d (xorList c.basisS qy 0)) t) + (linForm lx t + linForm ly t) := by ring
            _ = _ := by rw [h2, zero_add]
        rw [← hdiff, add_mul, f2fun_mul_self, heq1]
        funext t; simp only [Pi.add_apply]; ring
      · right
        obtain ⟨q3, q4, hq3_in, hq4_in, hq3_pos, hq34, hq4x⟩ :=
          triple_min_two (by omega : 0 < qx) (by omega : 0 < qy) hqxy
        have hmem_sp : ∀ q, (q = qx ∨ q = qy ∨ q = qx ^^^ qy) → 0 < q → q ∈ (spanList qt [0]).tail! := by
          intro q hq hqpos
          apply mem_tail_of_mem_spanList_ne_zero _ (by omega)
          rcases hq with rfl | rfl | rfl
          · exact xorList_mem_spanList qt hix_lt
          · exact xorList_mem_spanList qt hiy_lt
          · rw [show qx ^^^ qy = xorList qt (ix ^^^ iy) 0 by dsimp only [qx, qy]; rw [xorList_xor]]
            exact xorList_mem_spanList qt (Nat.xor_lt_two_pow hix_lt hiy_lt)
        have hq3_sp := hmem_sp q3 hq3_in hq3_pos
        have hq4_sp := hmem_sp q4 hq4_in (by omega)
        have hsame : samePlane3 q3 q4 qx qy = true := by
          have hne34 : q3 ≠ q4 := by omega
          rcases hq3_in with rfl | rfl | rfl <;> rcases hq4_in with rfl | rfl | rfl
          · exact absurd rfl hne34
          · simp [samePlane3]
          · simp [samePlane3, show qx ^^^ (qx ^^^ qy) = qy by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]]
          · simp [samePlane3]
          · exact absurd rfl hne34
          · simp [samePlane3, show qy ^^^ (qx ^^^ qy) = qx by rw [Nat.xor_comm qx qy, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]]
          · simp [samePlane3, show (qx ^^^ qy) ^^^ qx = qy by rw [Nat.xor_comm qx qy, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]]
          · simp [samePlane3, show (qx ^^^ qy) ^^^ qy = qx by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]]
          · exact absurd rfl hne34
        obtain ⟨l3, l4, c1, c2, c3, hreb⟩ :=
          gen_rebasis_pair (basisS := c.basisS) hqx0 hqy0 hqxy (by omega) (by omega) (by omega) hsame lx ly
        let rem2 : F2Fun c.d := c1 • x₁ + c2 • y₁ + constFun c3
        have hrem2T : rem2 ∈ genQtrapSpace c qprime :=
          Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hx₁T) (Submodule.smul_mem _ _ hy₁T))
            (Submodule.mem_sup_left (constFun_mem_affineSubspace _))
        refine ⟨q3, q4, hq3_sp, hq4_sp, hq3_pos, hq34, hq4x, l3, l4, f₁ + rem2,
          Submodule.add_mem _ hf₁A (gen_qtrap_le_ambient c qprime hrem2T),
          fun hf₂T => hf₁_to_f (by
            have : f₁ = (f₁ + rem2) + rem2 := by rw [add_assoc, f2fun_add_self, add_zero]
            exact this ▸ Submodule.add_mem _ hf₂T hrem2T), ?_⟩
        have hreb' : x₁ * y₁ =
            (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q3 0)) + linForm l3) *
            (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q4 0)) + linForm l4) + rem2 := hreb
        funext t
        have h1 := congrFun heq1 t
        have h2 := congrFun hreb' t
        simp only [Pi.add_apply, Pi.mul_apply] at h1 h2 ⊢
        have hr := MulMCFiniteLadder.z2_add_self (rem2 t)
        calc (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q3 0)) t + linForm l3 t) *
             (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q4 0)) t + linForm l4 t)
            = ((quadFunOfAlt (natToAltMat c.d (xorList c.basisS q3 0)) t + linForm l3 t) *
               (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q4 0)) t + linForm l4 t) + rem2 t) + rem2 t := by
                rw [add_assoc, hr, add_zero]
          _ = x₁ t * y₁ t + rem2 t := by rw [← h2]
          _ = (f₁ t + g' t) + rem2 t := by rw [h1]
          _ = (f₁ t + rem2 t) + g' t := by ring


private theorem gen_cubic_t2_typeL_L1 (c : GenProfileCert) (idx : Nat) (cp : GenCubicT2)
    (hd_pos : 0 < c.d) (hd8 : c.d ≤ 8) (hd16 : c.d ≤ 16) (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hBank : c.matBank.allValid c.d c.r1 c.basisS = true)
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hRk2Eq : rk2Closure (genAmbientSubspace c) = genQstarSpace c)
    (hQpLt : ∀ m ∈ cp.qprime, m < 2 ^ c.r1)
    (hDualEq : cp.qtDual.foldl (fun acc H => acc &&& (((1 <<< (1 <<< c.r1)) - 1) ^^^ xorList ((List.range c.r1).map (bitTT c.r1)) H 0))
        ((1 <<< (1 <<< c.r1)) - 1) = spanTT (c.rk2Basis.map (·.1) ++ cp.qprime))
    (hokSame : (let eTT := mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))
      let limR1 := 1 <<< c.r1; let allOnes := (1 <<< limR1) - 1
      let q2 := xorList (c.rk2Basis.map (·.1)) idx 0; let S_q2 := xorList c.basisS q2 0
      let qtrapTT := spanTT (c.rk2Basis.map (·.1) ++ cp.qprime)
      checkD3HomRref c.d [S_q2] cp.k2Tris cp.k2Ker cp.k2Pivs cp.k2Dual cp.k2Frees cp.k2Fcombs cp.k2Wits &&
      (spanList cp.k2Ker [0]).tail!.all (fun mVec => cp.sameWits.any (fun e => e.mVec == mVec)) &&
      cp.sameWits.all fun e =>
        let S_d2 := d2QuadMulLin c.d S_q2 e.mVec
        let eTT_sh := shiftEdgeTT c.d allOnes eTT S_d2
        let cov6 := e.pf6Hexes.foldl (fun acc hx => acc ||| pf6TT eTT_sh hx) 0
        let covExc := e.pf4kerExcs.foldl (fun acc x => acc ||| (1 <<< x.1)) 0
        e.pf6Hexes.all (hexValid c.d) &&
        ((cov6 ||| qtrapTT ||| covExc) == allOnes) &&
        e.pf4kerExcs.all (fun (mf, q, v) =>
          mf < limR1 && checkRank4MWit c.d (xorList c.basisS mf 0 ^^^ S_d2) e.mVec (.pf4ker q v))) = true)
    (hokB1 : (let qt := c.rk2Basis.map (·.1) ++ cp.qprime
      let maskD := (1 <<< c.d) - 1
      let q2 := xorList (c.rk2Basis.map (·.1)) idx 0; let S_q2 := xorList c.basisS q2 0
      (List.range ((1 <<< qt.length) - 1)).all (fun k =>
        let qBIdx := k + 1
        xorList qt qBIdx 0 == q2 || cp.b1Other.any (fun e => e.qBIdx == qBIdx)) &&
      cp.b1Other.all fun e =>
        let qB := xorList qt e.qBIdx 0; let S_qB := xorList c.basisS qB 0
        checkD3HomRref c.d [S_q2, S_qB] e.tris e.ker e.pivs e.dual e.frees e.fcombs e.wits &&
        (spanList e.ker [0]).all (fun sol =>
          checkDeg3QLZero c.d S_q2 (sol &&& maskD) || e.solWits.any (fun p => p.1 == sol)) &&
        e.solWits.all fun (sol, wit) =>
          let l1 := sol &&& maskD; let lB := (sol >>> c.d) &&& maskD
          let r0 := d2QuadMulLinSWAR c.d S_q2 l1 ^^^ d2QuadMulLinSWAR c.d S_qB lB
          checkBankResWit c.d c.matBank cp.qtDual r0 [l1, lB] wit) = true)
    {l1 l2 lB ly : Fin c.d → ZMod 2} {qBIdx : ℕ}
    (hqB1 : 1 ≤ qBIdx) (hqBlt : qBIdx < 2 ^ (c.rk2Basis.map (·.1) ++ cp.qprime).length)
    (hdeg3 : ∃ a b e : Fin c.d, a.val < b.val ∧ b.val < e.val ∧
      anfCoeffAt ({a, b, e} : Finset (Fin c.d))
        (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) idx 0) 0)) * linForm l1) ≠ 0)
    {f : F2Fun c.d} (hfA : f ∈ genAmbientSubspace c)
    (heq : linForm lB * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1) ++ cp.qprime) qBIdx 0) 0)) + linForm ly) =
      f + linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) idx 0) 0)) + linForm l2)) :
    f ∈ genQtrapSpace c cp.qprime := by
  let qt := c.rk2Basis.map (·.1) ++ cp.qprime
  let q2 := xorList (c.rk2Basis.map (·.1)) idx 0
  let S_q2 := xorList c.basisS q2 0
  let qB := xorList qt qBIdx 0
  let S_qB := xorList c.basisS qB 0
  have hA_le_P2 : genAmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  obtain ⟨mf, hmf, af, haf, hf_rep⟩ := (gen_mem_ambient_iff c hbLen f).mp hfA
  have hf_alt := gen_altMat_of_rep c hbAlt haf hf_rep
  have hqtIff := gen_qtrap_iff c cp.qprime cp.qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hmf hfA hf_alt
  have hf_eq : f = quadFunOfAlt (natToAltMat c.d S_q2) * linForm l1 +
      quadFunOfAlt (natToAltMat c.d S_qB) * linForm lB +
      linForm l1 * linForm l2 + linForm lB * linForm ly := by
    funext t
    have ht := congrFun heq t
    simp only [Pi.add_apply, Pi.mul_apply] at ht ⊢
    have h2 := MulMCFiniteLadder.z2_add_self (linForm l1 t * (quadFunOfAlt (natToAltMat c.d S_q2) t + linForm l2 t))
    calc f t = (f t + linForm l1 t * (quadFunOfAlt (natToAltMat c.d S_q2) t + linForm l2 t)) +
               linForm l1 t * (quadFunOfAlt (natToAltMat c.d S_q2) t + linForm l2 t) := by
            rw [add_assoc, h2, add_zero]
      _ = linForm lB t * (quadFunOfAlt (natToAltMat c.d S_qB) t + linForm ly t) +
          linForm l1 t * (quadFunOfAlt (natToAltMat c.d S_q2) t + linForm l2 t) := by rw [← ht]
      _ = _ := by ring
  have hsum_P2 : quadFunOfAlt (natToAltMat c.d S_q2) * linForm l1 +
      quadFunOfAlt (natToAltMat c.d S_qB) * linForm lB ∈ polySubspace c.d 2 := by
    have h1 : quadFunOfAlt (natToAltMat c.d S_q2) * linForm l1 +
        quadFunOfAlt (natToAltMat c.d S_qB) * linForm lB =
        f + linForm l1 * linForm l2 + linForm lB * linForm ly := by
      rw [hf_eq]; funext t; simp only [Pi.add_apply, Pi.mul_apply]
      have h2 := MulMCFiniteLadder.z2_add_self (linForm l1 t * linForm l2 t + linForm lB t * linForm ly t)
      calc _ = _ + ((linForm l1 t * linForm l2 t + linForm lB t * linForm ly t) +
                    (linForm l1 t * linForm l2 t + linForm lB t * linForm ly t)) := by rw [h2, add_zero]
        _ = _ := by ring
    rw [h1]
    exact Submodule.add_mem _ (Submodule.add_mem _ (hA_le_P2 hfA)
      (linForm_mul_linForm_mem_polySubspace_two l1 l2))
      (linForm_mul_linForm_mem_polySubspace_two lB ly)
  by_cases hsame : qB = q2
  · simp only [Bool.and_eq_true] at hokSame
    rcases hokSame with ⟨⟨hHomK2, hTailSame⟩, hSameAll⟩
    let m : Fin c.d → ZMod 2 := l1 + lB
    have hQm_P2 : quadFunOfAlt (natToAltMat c.d S_q2) * linForm m ∈ polySubspace c.d 2 := by
      have hm_eq : quadFunOfAlt (natToAltMat c.d S_q2) * linForm m =
          quadFunOfAlt (natToAltMat c.d S_q2) * linForm l1 + quadFunOfAlt (natToAltMat c.d S_qB) * linForm lB := by
        have hlin : linForm m = linForm l1 + linForm lB := by
          funext t; simp [m, linForm, add_mul, Finset.sum_add_distrib]
        rw [hlin, mul_add]; dsimp only [S_qB, S_q2]; rw [hsame]
      exact hm_eq ▸ hsum_P2
    let vs1 : Fin ([S_q2].length) → Fin c.d → ZMod 2 := fun _ => m
    let v1 : Fin ([S_q2].length * c.d) → ZMod 2 := fun idx =>
      vs1 ⟨idx.val / c.d, Nat.div_lt_of_lt_mul (mul_comm _ c.d ▸ idx.isLt)⟩
          ⟨idx.val % c.d, Nat.mod_lt _ hd_pos⟩
    have hAnn1 : ∀ tri, tripleOrdered c.d tri = true → tri < 4096 →
        dotProduct (natToVec ([S_q2].length * c.d) (packD3Row c.d [S_q2] tri)) v1 = 0 := by
      intro tri htri _
      have hdp := packD3Row_dotProduct (Ss := [S_q2]) htri vs1
      change dotProduct (natToVec ([S_q2].length * c.d) (packD3Row c.d [S_q2] tri)) v1 = _ at hdp
      rw [hdp]
      change ∑ j : Fin 1, dotProduct (natToVec c.d (d3RowPacked [S_q2][j.val] tri)) (vs1 j) = 0
      simp only [Fin.sum_univ_one, Fin.val_zero, List.getElem_cons_zero, vs1, d3RowPacked_dotProduct htri]
      have hcard := gen_triple_card htri
      exact anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) hQm_P2
    obtain ⟨idx, hidx, hv1_eq⟩ := checkD3HomRref_sound hHomK2 hAnn1
    let mVec := xorList cp.k2Ker idx 0
    have hm_vec : m = natToVec c.d (mVec &&& ((1 <<< c.d) - 1)) := by
      simpa [vs1] using block_extract_of_eq_natToVec hd_pos vs1 hv1_eq ⟨0, by simp⟩
    have hmVec_lt : mVec < 2 ^ c.d := by
      unfold checkD3HomRref at hHomK2
      simp only [Bool.and_eq_true, List.length_singleton, one_mul, Nat.shiftLeft_eq] at hHomK2
      exact xorList_lt_two_pow cp.k2Ker idx 0
        (fun b hb => by simpa [Nat.shiftLeft_eq] using List.all_eq_true.mp hHomK2.1.2 b hb)
        (Nat.two_pow_pos c.d)
    have hmVec_mask : mVec &&& ((1 <<< c.d) - 1) = mVec := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hmVec_lt]
    rw [hmVec_mask] at hm_vec
    by_cases hm0 : mVec = 0
    · have hlBeq : lB = l1 := by
        have hm_z : m = 0 := by rw [hm_vec, hm0, natToVec_zero]
        funext t
        have ht := congrFun hm_z t
        simp only [m, Pi.add_apply, Pi.zero_apply] at ht
        have h2 := MulMCFiniteLadder.z2_add_self (l1 t)
        calc lB t = l1 t + (l1 t + lB t) := by rw [← add_assoc, h2, zero_add]
          _ = l1 t := by rw [ht, add_zero]
      have hf_prod : f = linForm l1 * linForm (l2 + ly) := by
        rw [hf_eq, hlBeq]; dsimp only [S_qB, S_q2]; rw [hsame]
        have hlin : linForm (l2 + ly) = linForm l2 + linForm ly := by
          funext t; simp [linForm, add_mul, Finset.sum_add_distrib]
        rw [hlin]; funext t; simp only [Pi.add_apply, Pi.mul_apply]
        have h2 := MulMCFiniteLadder.z2_add_self (quadFunOfAlt (natToAltMat c.d S_q2) t * linForm l1 t)
        calc _ = (quadFunOfAlt (natToAltMat c.d S_q2) t * linForm l1 t +
                  quadFunOfAlt (natToAltMat c.d S_q2) t * linForm l1 t) +
                  linForm l1 t * (linForm l2 t + linForm ly t) := by ring
          _ = _ := by rw [h2, zero_add]
      have hf_rk2 : f ∈ rk2Closure (genAmbientSubspace c) :=
        Submodule.mem_sup_right (Submodule.subset_span
          ⟨hfA, linForm l1, linForm (l2 + ly), linForm_mem_affineSubspace _, linForm_mem_affineSubspace _, hf_prod⟩)
      exact gen_qstar_le_qtrap c cp.qprime (hRk2Eq ▸ hf_rk2)
    · have hm_sp : mVec ∈ (spanList cp.k2Ker [0]).tail! :=
        mem_tail_of_mem_spanList_ne_zero (xorList_mem_spanList cp.k2Ker hidx) hm0
      have hex_e := List.all_eq_true.mp hTailSame mVec hm_sp
      simp only [List.any_eq_true, beq_iff_eq] at hex_e
      rcases hex_e with ⟨e, he_mem, he_m⟩
      have he_ok := List.all_eq_true.mp hSameAll e he_mem
      simp only [Bool.and_eq_true, beq_iff_eq] at he_ok
      rcases he_ok with ⟨⟨hHexVal, hCovAll⟩, hExcAll⟩
      rw [← he_m] at hm_vec
      let S_d2 := d2QuadMulLin c.d S_q2 e.mVec
      have hf_alt_diff : natToAltMat c.d (xorList c.basisS mf 0 ^^^ S_d2) =
          wedgeMat (natToVec c.d e.mVec) ly + wedgeMat l1 (l2 + ly) := by
        have hdecomp : f = quadFunOfAlt (natToAltMat c.d S_q2) * linForm (natToVec c.d e.mVec) +
            linForm (natToVec c.d e.mVec) * linForm ly + linForm l1 * linForm (l2 + ly) := by
          rw [hf_eq]; dsimp only [S_qB, S_q2]; rw [hsame]
          have hlB_eq : lB = l1 + natToVec c.d e.mVec := by
            funext t
            have ht := congrFun hm_vec t
            simp only [m, Pi.add_apply] at ht ⊢
            rw [← ht]; have h2 := MulMCFiniteLadder.z2_add_self (l1 t)
            calc lB t = (l1 t + l1 t) + lB t := by rw [h2, zero_add]
              _ = l1 t + (l1 t + lB t) := add_assoc _ _ _
          have hlinB : linForm lB = linForm l1 + linForm (natToVec c.d e.mVec) := by
            rw [hlB_eq]; funext t; simp [linForm, add_mul, Finset.sum_add_distrib]
          have hlin2 : linForm (l2 + ly) = linForm l2 + linForm ly := by
            funext t; simp [linForm, add_mul, Finset.sum_add_distrib]
          rw [hlinB, hlin2]; funext t; simp only [Pi.add_apply, Pi.mul_apply]
          have h2 := MulMCFiniteLadder.z2_add_self (quadFunOfAlt (natToAltMat c.d S_q2) t * linForm l1 t)
          calc _ = (quadFunOfAlt (natToAltMat c.d S_q2) t * linForm l1 t +
                    quadFunOfAlt (natToAltMat c.d S_q2) t * linForm l1 t) +
                   (quadFunOfAlt (natToAltMat c.d S_q2) t * linForm (natToVec c.d e.mVec) t +
                    linForm (natToVec c.d e.mVec) t * linForm ly t +
                    linForm l1 t * (linForm l2 t + linForm ly t)) := by ring
            _ = _ := by rw [h2, zero_add]
        have halt_f : altMat f = natToAltMat c.d S_d2 +
            wedgeMat (natToVec c.d e.mVec) ly + wedgeMat l1 (l2 + ly) := by
          rw [hdecomp, altMat_add, altMat_add,
              altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q2),
              altMat_linForm_mul_linForm, altMat_linForm_mul_linForm]
        rw [natToAltMat_xor, ← hf_alt, halt_f]
        ext i j; simp only [Matrix.add_apply]
        have h2 := MulMCFiniteLadder.z2_add_self (natToAltMat c.d S_d2 i j)
        calc natToAltMat c.d S_d2 i j + wedgeMat (natToVec c.d e.mVec) ly i j +
              wedgeMat l1 (l2 + ly) i j + natToAltMat c.d S_d2 i j
            = (natToAltMat c.d S_d2 i j + natToAltMat c.d S_d2 i j) +
              (wedgeMat (natToVec c.d e.mVec) ly i j + wedgeMat l1 (l2 + ly) i j) := by ring
          _ = _ := by rw [h2, zero_add]
      have hSdiff_alt : IsAltMat (natToAltMat c.d (xorList c.basisS mf 0 ^^^ S_d2)) :=
        hf_alt_diff ▸ isAltMat_add (isAltMat_wedgeMat _ _) (isAltMat_wedgeMat _ _)
      have hbit := congrArg (fun n => n.testBit mf) hCovAll
      have hmfN : mf < 1 <<< c.r1 := by simpa [Nat.shiftLeft_eq] using hmf
      rw [Nat.testBit_or, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
          Nat.testBit_two_pow_sub_one, decide_eq_true hmfN, Bool.or_eq_true, Bool.or_eq_true] at hbit
      rcases hbit with (hcov6 | hqt_bit) | hcovExc
      · exfalso
        rw [foldl_or_testBit] at hcov6
        simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hcov6
        rcases hcov6 with ⟨hx, hx_mem, hx_bit⟩
        have hpf := pf6TT_shift_testBit hbLen S_d2 (List.all_eq_true.mp hHexVal hx hx_mem) hmf
        simp only [Nat.shiftLeft_eq, Nat.one_mul] at hx_bit hpf
        rw [hx_bit] at hpf; simp only [↓reduceIte] at hpf
        have h6 := six_le_finrank_colSpace_of_pfaff6_ne_zero hSdiff_alt (by rw [← hpf]; decide)
        have hrk4 : HasAltRankLe 4 (natToAltMat c.d (xorList c.basisS mf 0 ^^^ S_d2)) :=
          hf_alt_diff ▸ hasAltRankLe_add (hasAltRankLe_wedgeMat _ _) (hasAltRankLe_wedgeMat _ _)
        unfold HasAltRankLe at hrk4; omega
      · exact hqtIff.1.mpr hqt_bit
      · exfalso
        rw [foldl_or_testBit] at hcovExc
        simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hcovExc
        rcases hcovExc with ⟨⟨mf', q, v⟩, hmem_ex, htb⟩
        have hmf_eq : mf' = mf := by
          simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at htb
          exact htb
        subst mf'
        have hex_ok := List.all_eq_true.mp hExcAll (mf, q, v) hmem_ex
        simp only [Bool.and_eq_true] at hex_ok
        exact no_rank4_with_m_of_pf_or_ker hSdiff_alt hex_ok.2 ly l1 (l2 + ly) hf_alt_diff
  · simp only [Bool.and_eq_true] at hokB1
    rcases hokB1 with ⟨hB1Cov, hB1All⟩
    have hk_in : qBIdx - 1 ∈ List.range ((1 <<< qt.length) - 1) := by
      dsimp only [qt] at hqBlt ⊢
      rw [List.mem_range, Nat.shiftLeft_eq, Nat.one_mul]; omega
    have hcov_k := List.all_eq_true.mp hB1Cov (qBIdx - 1) hk_in
    simp only [show qBIdx - 1 + 1 = qBIdx by omega, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hcov_k
    rcases hcov_k with hqeq | ⟨e, he_mem, he_idx⟩
    · exact absurd hqeq hsame
    · have he_ok := List.all_eq_true.mp hB1All e he_mem
      simp only [Bool.and_eq_true] at he_ok
      rcases he_ok with ⟨⟨hHom2, hSolCov⟩, hSolAll⟩
      rw [he_idx] at hHom2 hSolAll
      let vs2 : Fin ([S_q2, S_qB].length) → Fin c.d → ZMod 2 := fun j => if j.val = 0 then l1 else lB
      let v2 : Fin ([S_q2, S_qB].length * c.d) → ZMod 2 := fun idx =>
        vs2 ⟨idx.val / c.d, Nat.div_lt_of_lt_mul (mul_comm _ c.d ▸ idx.isLt)⟩
            ⟨idx.val % c.d, Nat.mod_lt _ hd_pos⟩
      have hAnn2 : ∀ tri, tripleOrdered c.d tri = true → tri < 4096 →
          dotProduct (natToVec ([S_q2, S_qB].length * c.d) (packD3Row c.d [S_q2, S_qB] tri)) v2 = 0 := by
        intro tri htri _
        have hdp := packD3Row_dotProduct (Ss := [S_q2, S_qB]) htri vs2
        change dotProduct (natToVec ([S_q2, S_qB].length * c.d) (packD3Row c.d [S_q2, S_qB] tri)) v2 = _ at hdp
        rw [hdp]
        change ∑ j : Fin 2, dotProduct (natToVec c.d (d3RowPacked [S_q2, S_qB][j.val] tri)) (vs2 j) = 0
        simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
          List.getElem_cons_zero, List.getElem_cons_succ, vs2, ↓reduceIte, Nat.one_ne_zero,
          d3RowPacked_dotProduct htri, ← map_add]
        have hcard := gen_triple_card htri
        exact anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) hsum_P2
      obtain ⟨idx, hidx, hv2_eq⟩ := checkD3HomRref_sound hHom2 hAnn2
      let sol := xorList e.ker idx 0
      have hl1_eq : l1 = natToVec c.d (sol &&& ((1 <<< c.d) - 1)) := by
        simpa [vs2] using block_extract_of_eq_natToVec hd_pos vs2 hv2_eq ⟨0, by simp⟩
      have hlB_eq : lB = natToVec c.d ((sol >>> c.d) &&& ((1 <<< c.d) - 1)) := by
        simpa [vs2] using block_extract_of_eq_natToVec hd_pos vs2 hv2_eq ⟨1, by simp⟩
      let l1N := sol &&& ((1 <<< c.d) - 1)
      let lBN := (sol >>> c.d) &&& ((1 <<< c.d) - 1)
      have hsol_hit := List.all_eq_true.mp hSolCov sol (xorList_mem_spanList e.ker hidx)
      simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hsol_hit
      rcases hsol_hit with hzero3 | ⟨⟨sol', wit⟩, hw_mem, hsol_eq⟩
      · exfalso
        rcases hdeg3 with ⟨a, b, ee, hab, hbe, hne⟩
        rw [hl1_eq] at hne
        exact hne (checkDeg3QLZero_sound hd16 hzero3 a b ee hab hbe)
      · dsimp only at hsol_eq; rw [hsol_eq] at hw_mem
        have hw_ok := List.all_eq_true.mp hSolAll (sol, wit) hw_mem
        let r0 := d2QuadMulLinSWAR c.d S_q2 l1N ^^^ d2QuadMulLinSWAR c.d S_qB lBN
        have halt_eq : natToAltMat c.d (xorList c.basisS mf 0) =
            natToAltMat c.d r0 + ∑ i : Fin ([l1N, lBN].length),
              wedgeMat (natToVec c.d [l1N, lBN][i.val]) (fun k => if i.val = 0 then l2 k else ly k) := by
          have ha1 : altMat (quadFunOfAlt (natToAltMat c.d S_q2) * linForm l1) = natToAltMat c.d (d2QuadMulLinSWAR c.d S_q2 l1N) := by
            rw [natToAltMat_d2QuadMulLinSWAR hd8, hl1_eq, altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q2)]
          have ha2 : altMat (quadFunOfAlt (natToAltMat c.d S_qB) * linForm lB) = natToAltMat c.d (d2QuadMulLinSWAR c.d S_qB lBN) := by
            rw [natToAltMat_d2QuadMulLinSWAR hd8, hlB_eq, altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt qB)]
          have ha3 : altMat (linForm l1 * linForm l2) = wedgeMat (natToVec c.d l1N) l2 := by
            rw [hl1_eq, altMat_linForm_mul_linForm]
          have ha4 : altMat (linForm lB * linForm ly) = wedgeMat (natToVec c.d lBN) ly := by
            rw [hlB_eq, altMat_linForm_mul_linForm]
          rw [← hf_alt, hf_eq, altMat_add, altMat_add, altMat_add, ha1, ha2, ha3, ha4]
          change _ = natToAltMat c.d r0 + ∑ i : Fin 2,
            wedgeMat (natToVec c.d [l1N, lBN][i.val]) (fun k => if i.val = 0 then l2 k else ly k)
          simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
            List.getElem_cons_zero, List.getElem_cons_succ, ↓reduceIte, Nat.one_ne_zero]
          dsimp only [r0]; rw [natToAltMat_xor]
          ext i j; simp only [Matrix.add_apply]; ring
        obtain ⟨_, hw_raw⟩ := checkBankResWit_to_checkResidueWit hd8 hbLen hBank hw_ok
        exact hqtIff.2.1.mpr (no_wedge_hit_of_dualWit hbLen hw_raw
          (fun i k => if i.val = 0 then l2 k else ly k) halt_eq)

private theorem gen_cubic_t2_typeL_L2 (c : GenProfileCert) (idx : Nat) (cp : GenCubicT2)
    (hd_pos : 0 < c.d) (hd8 : c.d ≤ 8) (hd16 : c.d ≤ 16) (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hBank : c.matBank.allValid c.d c.r1 c.basisS = true)
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hQpLt : ∀ m ∈ cp.qprime, m < 2 ^ c.r1)
    (hDualEq : cp.qtDual.foldl (fun acc H => acc &&& (((1 <<< (1 <<< c.r1)) - 1) ^^^ xorList ((List.range c.r1).map (bitTT c.r1)) H 0))
        ((1 <<< (1 <<< c.r1)) - 1) = spanTT (c.rk2Basis.map (·.1) ++ cp.qprime))
    (hokB2Planes : (let qt := c.rk2Basis.map (·.1) ++ cp.qprime
      let q2 := xorList (c.rk2Basis.map (·.1)) idx 0
      let sp := (spanList qt [0]).tail!
      cp.quadsNz.all (quadOrdered c.d) &&
      sp.all fun q3 =>
        let S3 := xorList c.basisS q3 0
        sp.all fun q4 =>
          !(q3 < q4 && q4 < (q3 ^^^ q4)) ||
          let S4 := xorList c.basisS q4 0
          cp.quadsNz.any (fun q => deg4Packed S3 S4
            (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15)) ||
          (if q2 == q3 || q2 == q4 || q2 == (q3 ^^^ q4) then
            cp.b2a.any (fun e => e.qOth == q3 || e.qOth == q4 || e.qOth == (q3 ^^^ q4))
          else
            cp.b2b.any (fun e => e.q3 == q3 && e.q4 == q4))) = true)
    (hokB2a : (let eTT := mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))
      let limR1 := 1 <<< c.r1; let maskD := (1 <<< c.d) - 1; let allOnes := (1 <<< limR1) - 1
      let q2 := xorList (c.rk2Basis.map (·.1)) idx 0; let S_q2 := xorList c.basisS q2 0
      let qtrapTT := spanTT (c.rk2Basis.map (·.1) ++ cp.qprime)
      cp.b2a.all fun e =>
        let S_o := xorList c.basisS e.qOth 0
        e.qOth != 0 && e.qOth != q2 && e.qOth < limR1 && qtrapTT.testBit e.qOth &&
        e.part < (1 <<< (2 * c.d)) &&
        checkD3PartSol c.d [S_q2, S_o] (d3QuadMulQuad S_q2 S_o) e.part &&
        checkD3HomRref c.d [S_q2, S_o] e.tris e.ker e.pivs e.dual e.frees e.fcombs e.wits &&
        (spanList e.ker [0]).all (fun off => e.solWits.any (fun p => p.1 == (e.part ^^^ off))) &&
        e.solWits.all fun (sol, pf4Qs, rk2Excs) =>
          let mVec := sol &&& maskD; let l3 := (sol >>> c.d) &&& maskD
          let r0 := (S_q2 &&& S_o) ^^^ d2QuadMulLin c.d S_q2 mVec ^^^ d2QuadMulLin c.d S_o l3 ^^^
            wedgePacked c.d l3 mVec
          let eTT_sh := shiftEdgeTT c.d allOnes eTT r0
          let cov4 := pf4Qs.foldl (fun acc q => acc ||| pf4TT eTT_sh q) 0
          let covExc := rk2Excs.foldl (fun acc x => acc ||| (1 <<< x.1)) 0
          pf4Qs.all (quadValid c.d) &&
          ((cov4 ||| qtrapTT ||| covExc) == allOnes) &&
          rk2Excs.all (fun (mf, a, b) =>
            mf < limR1 && checkRk2Deg3Wit c.d (xorList c.basisS mf 0 ^^^ r0) S_q2 (.rk2ker a b))) = true)
    (hokB2b : (let limR1 := 1 <<< c.r1; let maskD := (1 <<< c.d) - 1
      let q2 := xorList (c.rk2Basis.map (·.1)) idx 0; let S_q2 := xorList c.basisS q2 0
      let qtrapTT := spanTT (c.rk2Basis.map (·.1) ++ cp.qprime)
      cp.b2b.all fun e =>
        let S3 := xorList c.basisS e.q3 0; let S4 := xorList c.basisS e.q4 0
        e.q3 < limR1 && e.q4 < limR1 && qtrapTT.testBit e.q3 && qtrapTT.testBit e.q4 &&
        e.part < (1 <<< (3 * c.d)) &&
        checkD3PartSol c.d [S_q2, S4, S3] (d3QuadMulQuad S3 S4) e.part &&
        checkD3HomRref c.d [S_q2, S4, S3] e.tris e.ker e.pivs e.dual e.frees e.fcombs e.wits &&
        (spanList e.ker [0]).all (fun off =>
          let sol := e.part ^^^ off
          checkDeg3QLZero c.d S_q2 (sol &&& maskD) || e.solWits.any (fun p => p.1 == sol)) &&
        e.solWits.all fun (sol, wit) =>
          let l1 := sol &&& maskD; let l3 := (sol >>> c.d) &&& maskD; let l4 := (sol >>> (2 * c.d)) &&& maskD
          let r0 := (S3 &&& S4) ^^^ d2QuadMulLinSWAR c.d S_q2 l1 ^^^ d2QuadMulLinSWAR c.d S4 l3 ^^^
            d2QuadMulLinSWAR c.d S3 l4 ^^^ wedgePackedSWAR c.d l3 l4
          checkBankResWit c.d c.matBank cp.qtDual r0 [l1] wit) = true)
    {l1 l2 l3 l4 : Fin c.d → ZMod 2} {q3 q4 : ℕ}
    (hq3_sp : q3 ∈ (spanList (c.rk2Basis.map (·.1) ++ cp.qprime) [0]).tail!)
    (hq4_sp : q4 ∈ (spanList (c.rk2Basis.map (·.1) ++ cp.qprime) [0]).tail!)
    (hq3_pos : 0 < q3) (hq34 : q3 < q4) (hq4x : q4 < q3 ^^^ q4)
    (hdeg3 : ∃ a b e : Fin c.d, a.val < b.val ∧ b.val < e.val ∧
      anfCoeffAt ({a, b, e} : Finset (Fin c.d))
        (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) idx 0) 0)) * linForm l1) ≠ 0)
    {f : F2Fun c.d} (hfA : f ∈ genAmbientSubspace c)
    (heq : (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q3 0)) + linForm l3) *
           (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q4 0)) + linForm l4) =
      f + linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) idx 0) 0)) + linForm l2)) :
    f ∈ genQtrapSpace c cp.qprime := by
  let qt := c.rk2Basis.map (·.1) ++ cp.qprime
  let q2 := xorList (c.rk2Basis.map (·.1)) idx 0
  let S_q2 := xorList c.basisS q2 0
  let S3 := xorList c.basisS q3 0
  let S4 := xorList c.basisS q4 0
  have hA_le_P2 : genAmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  have hrhs_P3 : f + linForm l1 * (quadFunOfAlt (natToAltMat c.d S_q2) + linForm l2) ∈ polySubspace c.d 3 :=
    Submodule.add_mem _ (polySubspace_mono (by omega : 2 ≤ 3) (hA_le_P2 hfA))
      (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one l1)
        (Submodule.add_mem _ (quadFunOfAlt_mem_polySubspace _)
          (polySubspace_mono (by omega : 1 ≤ 2) (linForm_mem_polySubspace_one l2))) (by omega))
  simp only [Bool.and_eq_true] at hokB2Planes
  rcases hokB2Planes with ⟨hQOrd, hPlanesAll⟩
  have hpl := List.all_eq_true.mp (List.all_eq_true.mp hPlanesAll q3 hq3_sp) q4 hq4_sp
  simp only [hq34, hq4x, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hpl
  rcases hpl with hdeg4_nz | hbranch
  · exfalso
    simp only [List.any_eq_true] at hdeg4_nz
    rcases hdeg4_nz with ⟨q, hq_mem, hdeg4_t⟩
    have hqo := List.all_eq_true.mp hQOrd q hq_mem
    have hcard := gen_quad_card hqo
    have h4 := gen_anfCoeffAt_quad_prod_deg4 (S1 := S3) (S2 := S4) hqo
      (linForm l3) (linForm l4) (linForm_mem_affineSubspace l3) (linForm_mem_affineSubspace l4)
    rw [heq, anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) hrhs_P3, hdeg4_t] at h4
    exact absurd h4 (by decide)
  · split_ifs at hbranch with hin_q2
    · simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hbranch
      rcases hbranch with ⟨e, he_mem, hqOth_in⟩
      have he_ok := List.all_eq_true.mp hokB2a e he_mem
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at he_ok
      rcases he_ok with ⟨⟨⟨⟨⟨⟨⟨⟨hO0, hOq2⟩, _⟩, _⟩, _⟩, hPart⟩, hHom2⟩, hSolCov⟩, hSolAll⟩
      have hq2_in : q2 = q3 ∨ q2 = q4 ∨ q2 = q3 ^^^ q4 := by
        simp only [beq_iff_eq] at hin_q2
        rcases hin_q2 with (h | h) | h <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
      have hq2_ne0 : q2 ≠ 0 := by
        rcases hq2_in with h | h | h <;> omega
      have hsame_p : samePlane3 q2 e.qOth q3 q4 = true := by
        have hqOth_in' : e.qOth = q3 ∨ e.qOth = q4 ∨ e.qOth = q3 ^^^ q4 := by
          rcases hqOth_in with (h | h) | h <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
        have h1 : samePlane3 q3 q4 q2 e.qOth = true := by
          unfold samePlane3; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
          exact ⟨by rcases hq2_in with h | h | h <;> simp [h],
                 by rcases hqOth_in' with h | h | h <;> simp [h]⟩
        exact samePlane3_symm (by omega) (by omega) (by omega) hq2_ne0 hO0 (Ne.symm hOq2) h1
      obtain ⟨l2', l3', c1, c2, c3, hreb⟩ :=
        gen_rebasis_pair (basisS := c.basisS) (by omega) (by omega) (by omega) hq2_ne0 hO0 (Ne.symm hOq2) hsame_p l3 l4
      have hmem_T_of_sp : ∀ q, q ∈ (spanList qt [0]).tail! →
          ∀ l : Fin c.d → ZMod 2, quadFunOfAlt (natToAltMat c.d (xorList c.basisS q 0)) + linForm l ∈ genQtrapSpace c cp.qprime := by
        intro q hq l
        have hq_mem : q ∈ spanList qt [0] := by
          have hne : spanList qt [0] ≠ [] := by
            intro h0; have hlen := spanList_length qt; rw [h0] at hlen
            have := Nat.two_pow_pos qt.length; simp at hlen; omega
          cases hsp : spanList qt [0] with
          | nil => exact absurd hsp hne
          | cons hd tl => rw [hsp] at hq; exact List.mem_cons_of_mem hd hq
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hq_mem
        have hidx_lt : idx < 2 ^ qt.length := by rw [spanList_length] at hidx; exact hidx
        rw [spanList_getElem qt idx hidx_lt]
        rw [genQtrapSpace, gen_mem_quadSpan_iff]
        refine ⟨idx, by simpa [genQtP, qt] using hidx_lt, linForm l, linForm_mem_affineSubspace l, ?_⟩
        rw [genQtP, xorList_xorList_map]
        have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
        rw [hx0, Nat.zero_xor]
      let x34 : F2Fun c.d := quadFunOfAlt (natToAltMat c.d S3) + linForm l3
      let y34 : F2Fun c.d := quadFunOfAlt (natToAltMat c.d S4) + linForm l4
      let rem : F2Fun c.d := c1 • x34 + c2 • y34 + constFun c3
      have hremT : rem ∈ genQtrapSpace c cp.qprime :=
        Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (hmem_T_of_sp q3 hq3_sp l3))
          (Submodule.smul_mem _ _ (hmem_T_of_sp q4 hq4_sp l4)))
          (Submodule.mem_sup_left (constFun_mem_affineSubspace _))
      let f' : F2Fun c.d := f + rem
      have hf'A : f' ∈ genAmbientSubspace c := Submodule.add_mem _ hfA (gen_qtrap_le_ambient c cp.qprime hremT)
      have hf'_to_f : f' ∈ genQtrapSpace c cp.qprime → f ∈ genQtrapSpace c cp.qprime := fun hf'T => by
        have : f = f' + rem := by dsimp only [f']; rw [add_assoc, f2fun_add_self, add_zero]
        exact this ▸ Submodule.add_mem _ hf'T hremT
      apply hf'_to_f
      let S_o := xorList c.basisS e.qOth 0
      have heq' : (quadFunOfAlt (natToAltMat c.d S_q2) + linForm l2') *
          (quadFunOfAlt (natToAltMat c.d S_o) + linForm l3') =
          f' + linForm l1 * (quadFunOfAlt (natToAltMat c.d S_q2) + linForm l2) := by
        have hreb' : x34 * y34 = (quadFunOfAlt (natToAltMat c.d S_q2) + linForm l2') *
            (quadFunOfAlt (natToAltMat c.d S_o) + linForm l3') + rem := hreb
        funext t
        have h1 := congrFun heq t
        have h2 := congrFun hreb' t
        simp only [f', Pi.add_apply, Pi.mul_apply] at h1 h2 ⊢
        have hr := MulMCFiniteLadder.z2_add_self (rem t)
        calc (quadFunOfAlt (natToAltMat c.d S_q2) t + linForm l2' t) *
             (quadFunOfAlt (natToAltMat c.d S_o) t + linForm l3' t)
            = ((quadFunOfAlt (natToAltMat c.d S_q2) t + linForm l2' t) *
               (quadFunOfAlt (natToAltMat c.d S_o) t + linForm l3' t) + rem t) + rem t := by
                rw [add_assoc, hr, add_zero]
          _ = x34 t * y34 t + rem t := by rw [← h2]
          _ = _ := by simp only [x34, y34, S3, S4, Pi.add_apply]; rw [h1]; ring
      let mVec : Fin c.d → ZMod 2 := l3' + l1
      have hdeg3_P2 : quadFunOfAlt (natToAltMat c.d S_q2) * quadFunOfAlt (natToAltMat c.d S_o) +
          quadFunOfAlt (natToAltMat c.d S_q2) * linForm mVec +
          quadFunOfAlt (natToAltMat c.d S_o) * linForm l2' ∈ polySubspace c.d 2 := by
        have h1 : quadFunOfAlt (natToAltMat c.d S_q2) * quadFunOfAlt (natToAltMat c.d S_o) +
            quadFunOfAlt (natToAltMat c.d S_q2) * linForm mVec +
            quadFunOfAlt (natToAltMat c.d S_o) * linForm l2' =
            f' + linForm l1 * linForm l2 + linForm l2' * linForm l3' := by
          have hlinM : linForm mVec = linForm l3' + linForm l1 := by
            funext t; simp [mVec, linForm, add_mul, Finset.sum_add_distrib]
          rw [hlinM]; funext t
          have ht := congrFun heq' t
          simp only [Pi.add_apply, Pi.mul_apply] at ht ⊢
          have h2a := MulMCFiniteLadder.z2_add_self (linForm l1 t * quadFunOfAlt (natToAltMat c.d S_q2) t)
          have h2b := MulMCFiniteLadder.z2_add_self (linForm l2' t * linForm l3' t)
          calc quadFunOfAlt (natToAltMat c.d S_q2) t * quadFunOfAlt (natToAltMat c.d S_o) t +
                quadFunOfAlt (natToAltMat c.d S_q2) t * (linForm l3' t + linForm l1 t) +
                quadFunOfAlt (natToAltMat c.d S_o) t * linForm l2' t
              = (quadFunOfAlt (natToAltMat c.d S_q2) t + linForm l2' t) *
                (quadFunOfAlt (natToAltMat c.d S_o) t + linForm l3' t) +
                linForm l1 t * quadFunOfAlt (natToAltMat c.d S_q2) t + linForm l2' t * linForm l3' t := by
                  calc _ = _ + (linForm l2' t * linForm l3' t + linForm l2' t * linForm l3' t) := by rw [h2b, add_zero]
                    _ = _ := by ring
            _ = (f' t + linForm l1 t * (quadFunOfAlt (natToAltMat c.d S_q2) t + linForm l2 t)) +
                linForm l1 t * quadFunOfAlt (natToAltMat c.d S_q2) t + linForm l2' t * linForm l3' t := by rw [ht]
            _ = (linForm l1 t * quadFunOfAlt (natToAltMat c.d S_q2) t +
                 linForm l1 t * quadFunOfAlt (natToAltMat c.d S_q2) t) +
                (f' t + linForm l1 t * linForm l2 t + linForm l2' t * linForm l3' t) := by ring
            _ = _ := by rw [h2a, zero_add]
        rw [h1]
        exact Submodule.add_mem _ (Submodule.add_mem _ (hA_le_P2 hf'A)
          (linForm_mul_linForm_mem_polySubspace_two l1 l2))
          (linForm_mul_linForm_mem_polySubspace_two l2' l3')
      let vs2 : Fin ([S_q2, S_o].length) → Fin c.d → ZMod 2 := fun j => if j.val = 0 then mVec else l2'
      let v2 : Fin ([S_q2, S_o].length * c.d) → ZMod 2 := fun idx =>
        vs2 ⟨idx.val / c.d, Nat.div_lt_of_lt_mul (mul_comm _ c.d ▸ idx.isLt)⟩
            ⟨idx.val % c.d, Nat.mod_lt _ hd_pos⟩
      have hEq2 : ∀ tri, tripleOrdered c.d tri = true → tri < 4096 →
          dotProduct (natToVec ([S_q2, S_o].length * c.d) (packD3Row c.d [S_q2, S_o] tri)) v2 =
            if d3QuadMulQuad S_q2 S_o tri then 1 else 0 := by
        intro tri htri _
        have hdp := packD3Row_dotProduct (Ss := [S_q2, S_o]) htri vs2
        change dotProduct (natToVec ([S_q2, S_o].length * c.d) (packD3Row c.d [S_q2, S_o] tri)) v2 = _ at hdp
        rw [hdp]
        change ∑ j : Fin 2, dotProduct (natToVec c.d (d3RowPacked [S_q2, S_o][j.val] tri)) (vs2 j) = _
        simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
          List.getElem_cons_zero, List.getElem_cons_succ, vs2, ↓reduceIte, Nat.one_ne_zero,
          d3RowPacked_dotProduct htri, d3QuadMulQuad_z2 htri]
        have hz3 := gen_anfCoeffAt_triple_eq_zero htri hdeg3_P2
        rw [map_add, map_add] at hz3
        have hsolve : ∀ x y z : ZMod 2, x + y + z = 0 → y + z = x := by decide
        exact hsolve _ _ _ hz3
      obtain ⟨offIdx, hoffIdx, hv2_eq⟩ := checkD3AffRref_sound hPart hHom2 hEq2
      let off := xorList e.ker offIdx 0
      let sol := e.part ^^^ off
      have hmVec_eq : mVec = natToVec c.d (sol &&& ((1 <<< c.d) - 1)) := by
        simpa [vs2] using block_extract_of_eq_natToVec hd_pos vs2 hv2_eq ⟨0, by simp⟩
      have hl2'_eq : l2' = natToVec c.d ((sol >>> c.d) &&& ((1 <<< c.d) - 1)) := by
        simpa [vs2] using block_extract_of_eq_natToVec hd_pos vs2 hv2_eq ⟨1, by simp⟩
      let mVecN := sol &&& ((1 <<< c.d) - 1)
      let l3N := (sol >>> c.d) &&& ((1 <<< c.d) - 1)
      have hsol_hit := List.all_eq_true.mp hSolCov off (xorList_mem_spanList e.ker hoffIdx)
      simp only [List.any_eq_true, beq_iff_eq] at hsol_hit
      rcases hsol_hit with ⟨⟨sol', pf4Qs, rk2Excs⟩, hsw_mem, hsol_eq⟩
      dsimp only at hsol_eq; rw [hsol_eq] at hsw_mem
      have hsw_ok := List.all_eq_true.mp hSolAll (sol, pf4Qs, rk2Excs) hsw_mem
      simp only [Bool.and_eq_true, beq_iff_eq] at hsw_ok
      rcases hsw_ok with ⟨⟨hPf4Val, hCovAll⟩, hExcAll⟩
      obtain ⟨mf', hmf', af', haf', hf'_rep⟩ := (gen_mem_ambient_iff c hbLen f').mp hf'A
      have hf'_alt := gen_altMat_of_rep c hbAlt haf' hf'_rep
      have hqtIff' := gen_qtrap_iff c cp.qprime cp.qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hmf' hf'A hf'_alt
      let r0 := (S_q2 &&& S_o) ^^^ d2QuadMulLin c.d S_q2 mVecN ^^^ d2QuadMulLin c.d S_o l3N ^^^
        wedgePacked c.d l3N mVecN
      have hdiff_eq : natToAltMat c.d (xorList c.basisS mf' 0 ^^^ r0) = wedgeMat l1 (l2' + l2) := by
        have hf'_decomp : f' = quadFunOfAlt (natToAltMat c.d S_q2) * quadFunOfAlt (natToAltMat c.d S_o) +
            quadFunOfAlt (natToAltMat c.d S_q2) * linForm mVec +
            quadFunOfAlt (natToAltMat c.d S_o) * linForm l2' +
            linForm l2' * linForm mVec + linForm l1 * linForm (l2' + l2) := by
          have hl3'_eq : l3' = mVec + l1 := by
            funext t; dsimp only [mVec]; simp only [Pi.add_apply]
            rw [add_assoc, MulMCFiniteLadder.z2_add_self, add_zero]
          have hlin3' : linForm l3' = linForm mVec + linForm l1 := by
            rw [hl3'_eq]; funext t; simp [linForm, add_mul, Finset.sum_add_distrib]
          have hlin22 : linForm (l2' + l2) = linForm l2' + linForm l2 := by
            funext t; simp [linForm, add_mul, Finset.sum_add_distrib]
          funext t
          have ht := congrFun heq' t
          have h3t := congrFun hlin3' t
          have h2t := congrFun hlin22 t
          simp only [Pi.add_apply, Pi.mul_apply] at ht h3t h2t ⊢
          rw [h3t] at ht; rw [h2t]
          have h2a := MulMCFiniteLadder.z2_add_self (linForm l1 t * (quadFunOfAlt (natToAltMat c.d S_q2) t + linForm l2 t))
          have h2z : (2 : ZMod 2) = 0 := by decide
          calc f' t = (f' t + linForm l1 t * (quadFunOfAlt (natToAltMat c.d S_q2) t + linForm l2 t)) +
                      linForm l1 t * (quadFunOfAlt (natToAltMat c.d S_q2) t + linForm l2 t) := by
                  rw [add_assoc, h2a, add_zero]
            _ = _ := by rw [← ht]; ring_nf; simp [h2z]
        have halt_f' : altMat f' = natToAltMat c.d r0 + wedgeMat l1 (l2' + l2) := by
          have ha1 : altMat (quadFunOfAlt (natToAltMat c.d S_q2) * quadFunOfAlt (natToAltMat c.d S_o)) = natToAltMat c.d (S_q2 &&& S_o) :=
            altMat_quadFunOfAlt_mul_quadFunOfAlt (isAltMat_xorList hbAlt q2) (isAltMat_xorList hbAlt e.qOth)
          have ha2 : altMat (quadFunOfAlt (natToAltMat c.d S_q2) * linForm mVec) = natToAltMat c.d (d2QuadMulLin c.d S_q2 mVecN) := by
            rw [hmVec_eq, altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q2)]
          have ha3 : altMat (quadFunOfAlt (natToAltMat c.d S_o) * linForm l2') = natToAltMat c.d (d2QuadMulLin c.d S_o l3N) := by
            rw [hl2'_eq, altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt e.qOth)]
          have ha4 : altMat (linForm l2' * linForm mVec) = natToAltMat c.d (wedgePacked c.d l3N mVecN) := by
            rw [hl2'_eq, hmVec_eq, altMat_linForm_mul_linForm, ← natToAltMat_wedgePacked hd16 (and_mask_lt_two_pow _ c.d) (and_mask_lt_two_pow _ c.d)]
          have ha5 : altMat (linForm l1 * linForm (l2' + l2)) = wedgeMat l1 (l2' + l2) := altMat_linForm_mul_linForm _ _
          rw [hf'_decomp, altMat_add, altMat_add, altMat_add, altMat_add, ha1, ha2, ha3, ha4, ha5]
          dsimp only [r0]
          rw [natToAltMat_xor, natToAltMat_xor, natToAltMat_xor]
        rw [natToAltMat_xor, ← hf'_alt, halt_f']
        ext i j; simp only [Matrix.add_apply]
        have h2 := MulMCFiniteLadder.z2_add_self (natToAltMat c.d r0 i j)
        calc natToAltMat c.d r0 i j + wedgeMat l1 (l2' + l2) i j + natToAltMat c.d r0 i j
            = (natToAltMat c.d r0 i j + natToAltMat c.d r0 i j) + wedgeMat l1 (l2' + l2) i j := by ring
          _ = _ := by rw [h2, zero_add]
      have hSdiff_alt : IsAltMat (natToAltMat c.d (xorList c.basisS mf' 0 ^^^ r0)) :=
        hdiff_eq ▸ isAltMat_wedgeMat _ _
      have hbit := congrArg (fun n => n.testBit mf') hCovAll
      have hmfN : mf' < 1 <<< c.r1 := by simpa [Nat.shiftLeft_eq] using hmf'
      rw [Nat.testBit_or, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
          Nat.testBit_two_pow_sub_one, decide_eq_true hmfN, Bool.or_eq_true, Bool.or_eq_true] at hbit
      rcases hbit with (hcov4 | hqt_bit) | hcovExc
      · exfalso
        rw [foldl_or_testBit] at hcov4
        simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hcov4
        rcases hcov4 with ⟨q, hq_mem, hq_bit⟩
        have hpf := pf4TT_shift_testBit hbLen r0 (List.all_eq_true.mp hPf4Val q hq_mem) hmf'
        have hq_bit' : (pf4TT (shiftEdgeTT c.d ((1 <<< (1 <<< c.r1)) - 1)
            (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) r0) q).testBit mf' = true := by
          simpa [r0, mVecN, l3N, Nat.shiftLeft_eq] using hq_bit
        rw [hq_bit'] at hpf; simp only [↓reduceIte] at hpf
        have h4 := four_le_finrank_colSpace_of_pfaff4_ne_zero hSdiff_alt (by rw [← hpf]; decide)
        have hrk2 : HasAltRankLe 2 (natToAltMat c.d (xorList c.basisS mf' 0 ^^^ r0)) :=
          hdiff_eq ▸ hasAltRankLe_wedgeMat _ _
        unfold HasAltRankLe at hrk2; omega
      · exact hqtIff'.1.mpr hqt_bit
      · exfalso
        rw [foldl_or_testBit] at hcovExc
        simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hcovExc
        rcases hcovExc with ⟨⟨mf'', a, b⟩, hmem_ex, htb⟩
        have hmf_eq : mf'' = mf' := by
          simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at htb
          exact htb
        subst mf''
        have hex_ok := List.all_eq_true.mp hExcAll (mf', a, b) hmem_ex
        simp only [Bool.and_eq_true] at hex_ok
        exact no_rk2_with_deg3_nz_of_pf4_or_rk2ker hd16 hSdiff_alt hex_ok.2 hdeg3 hdiff_eq
    · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hbranch
      rcases hbranch with ⟨e, he_mem, he3, he4⟩
      have he_ok := List.all_eq_true.mp hokB2b e he_mem
      simp only [Bool.and_eq_true] at he_ok
      rcases he_ok with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hPart⟩, hHom3⟩, hSolCov⟩, hSolAll⟩
      rw [he3, he4] at hPart hHom3 hSolAll
      have hdeg3_P2 : quadFunOfAlt (natToAltMat c.d S3) * quadFunOfAlt (natToAltMat c.d S4) +
          quadFunOfAlt (natToAltMat c.d S_q2) * linForm l1 +
          quadFunOfAlt (natToAltMat c.d S4) * linForm l3 +
          quadFunOfAlt (natToAltMat c.d S3) * linForm l4 ∈ polySubspace c.d 2 := by
        have h1 : quadFunOfAlt (natToAltMat c.d S3) * quadFunOfAlt (natToAltMat c.d S4) +
            quadFunOfAlt (natToAltMat c.d S_q2) * linForm l1 +
            quadFunOfAlt (natToAltMat c.d S4) * linForm l3 +
            quadFunOfAlt (natToAltMat c.d S3) * linForm l4 =
            f + linForm l1 * linForm l2 + linForm l3 * linForm l4 := by
          funext t
          have ht := congrFun heq t
          simp only [Pi.add_apply, Pi.mul_apply] at ht ⊢
          have h2a := MulMCFiniteLadder.z2_add_self (linForm l1 t * quadFunOfAlt (natToAltMat c.d S_q2) t)
          have h2b := MulMCFiniteLadder.z2_add_self (linForm l3 t * linForm l4 t)
          calc quadFunOfAlt (natToAltMat c.d S3) t * quadFunOfAlt (natToAltMat c.d S4) t +
                quadFunOfAlt (natToAltMat c.d S_q2) t * linForm l1 t +
                quadFunOfAlt (natToAltMat c.d S4) t * linForm l3 t +
                quadFunOfAlt (natToAltMat c.d S3) t * linForm l4 t
              = (quadFunOfAlt (natToAltMat c.d S3) t + linForm l3 t) *
                (quadFunOfAlt (natToAltMat c.d S4) t + linForm l4 t) +
                linForm l1 t * quadFunOfAlt (natToAltMat c.d S_q2) t + linForm l3 t * linForm l4 t := by
                  calc _ = _ + (linForm l3 t * linForm l4 t + linForm l3 t * linForm l4 t) := by rw [h2b, add_zero]
                    _ = _ := by ring
            _ = (f t + linForm l1 t * (quadFunOfAlt (natToAltMat c.d S_q2) t + linForm l2 t)) +
                linForm l1 t * quadFunOfAlt (natToAltMat c.d S_q2) t + linForm l3 t * linForm l4 t := by rw [ht]
            _ = (linForm l1 t * quadFunOfAlt (natToAltMat c.d S_q2) t +
                 linForm l1 t * quadFunOfAlt (natToAltMat c.d S_q2) t) +
                (f t + linForm l1 t * linForm l2 t + linForm l3 t * linForm l4 t) := by ring
            _ = _ := by rw [h2a, zero_add]
        rw [h1]
        exact Submodule.add_mem _ (Submodule.add_mem _ (hA_le_P2 hfA)
          (linForm_mul_linForm_mem_polySubspace_two l1 l2))
          (linForm_mul_linForm_mem_polySubspace_two l3 l4)
      let vs3 : Fin ([S_q2, S4, S3].length) → Fin c.d → ZMod 2 :=
        fun j => if j.val = 0 then l1 else if j.val = 1 then l3 else l4
      let v3 : Fin ([S_q2, S4, S3].length * c.d) → ZMod 2 := fun idx =>
        vs3 ⟨idx.val / c.d, Nat.div_lt_of_lt_mul (mul_comm _ c.d ▸ idx.isLt)⟩
            ⟨idx.val % c.d, Nat.mod_lt _ hd_pos⟩
      have hEq3 : ∀ tri, tripleOrdered c.d tri = true → tri < 4096 →
          dotProduct (natToVec ([S_q2, S4, S3].length * c.d) (packD3Row c.d [S_q2, S4, S3] tri)) v3 =
            if d3QuadMulQuad S3 S4 tri then 1 else 0 := by
        intro tri htri _
        have hdp := packD3Row_dotProduct (Ss := [S_q2, S4, S3]) htri vs3
        change dotProduct (natToVec ([S_q2, S4, S3].length * c.d) (packD3Row c.d [S_q2, S4, S3] tri)) v3 = _ at hdp
        rw [hdp]
        change ∑ j : Fin 3, dotProduct (natToVec c.d (d3RowPacked [S_q2, S4, S3][j.val] tri)) (vs3 j) = _
        simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
          List.getElem_cons_zero, List.getElem_cons_succ, vs3, ↓reduceIte, Nat.one_ne_zero,
          show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          d3RowPacked_dotProduct htri, d3QuadMulQuad_z2 htri]
        have hz3 := gen_anfCoeffAt_triple_eq_zero htri hdeg3_P2
        rw [map_add, map_add, map_add] at hz3
        have hsolve : ∀ a b cc ee : ZMod 2, a + b + cc + ee = 0 → b + cc + ee = a := by decide
        exact hsolve _ _ _ _ hz3
      obtain ⟨offIdx, hoffIdx, hv3_eq⟩ := checkD3AffRref_sound hPart hHom3 hEq3
      let off := xorList e.ker offIdx 0
      let sol := e.part ^^^ off
      have hl1_eq : l1 = natToVec c.d (sol &&& ((1 <<< c.d) - 1)) := by
        simpa [vs3] using block_extract_of_eq_natToVec hd_pos vs3 hv3_eq ⟨0, by simp⟩
      have hl3_eq : l3 = natToVec c.d ((sol >>> c.d) &&& ((1 <<< c.d) - 1)) := by
        simpa [vs3] using block_extract_of_eq_natToVec hd_pos vs3 hv3_eq ⟨1, by simp⟩
      have hl4_eq : l4 = natToVec c.d ((sol >>> (2 * c.d)) &&& ((1 <<< c.d) - 1)) := by
        simpa [vs3] using block_extract_of_eq_natToVec hd_pos vs3 hv3_eq ⟨2, by simp⟩
      let l1N := sol &&& ((1 <<< c.d) - 1)
      let l3N := (sol >>> c.d) &&& ((1 <<< c.d) - 1)
      let l4N := (sol >>> (2 * c.d)) &&& ((1 <<< c.d) - 1)
      have hsol_hit := List.all_eq_true.mp hSolCov off (xorList_mem_spanList e.ker hoffIdx)
      simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hsol_hit
      rcases hsol_hit with hzero3 | ⟨⟨sol', wit⟩, hw_mem, hsol_eq⟩
      · exfalso
        rcases hdeg3 with ⟨a, b, ee, hab, hbe, hne⟩
        rw [hl1_eq] at hne
        exact hne (checkDeg3QLZero_sound hd16 hzero3 a b ee hab hbe)
      · dsimp only at hsol_eq; rw [hsol_eq] at hw_mem
        have hw_ok := List.all_eq_true.mp hSolAll (sol, wit) hw_mem
        obtain ⟨mf, hmf, af, haf, hf_rep⟩ := (gen_mem_ambient_iff c hbLen f).mp hfA
        have hf_alt := gen_altMat_of_rep c hbAlt haf hf_rep
        have hqtIff := gen_qtrap_iff c cp.qprime cp.qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hmf hfA hf_alt
        let r0 := (S3 &&& S4) ^^^ d2QuadMulLinSWAR c.d S_q2 l1N ^^^ d2QuadMulLinSWAR c.d S4 l3N ^^^
          d2QuadMulLinSWAR c.d S3 l4N ^^^ wedgePackedSWAR c.d l3N l4N
        have hf_decomp : f = quadFunOfAlt (natToAltMat c.d S3) * quadFunOfAlt (natToAltMat c.d S4) +
            quadFunOfAlt (natToAltMat c.d S_q2) * linForm l1 +
            quadFunOfAlt (natToAltMat c.d S4) * linForm l3 +
            quadFunOfAlt (natToAltMat c.d S3) * linForm l4 +
            linForm l3 * linForm l4 + linForm l1 * linForm l2 := by
          funext t
          have ht := congrFun heq t
          simp only [Pi.add_apply, Pi.mul_apply] at ht ⊢
          have h2a := MulMCFiniteLadder.z2_add_self (linForm l1 t * (quadFunOfAlt (natToAltMat c.d S_q2) t + linForm l2 t))
          calc f t = (f t + linForm l1 t * (quadFunOfAlt (natToAltMat c.d S_q2) t + linForm l2 t)) +
                     linForm l1 t * (quadFunOfAlt (natToAltMat c.d S_q2) t + linForm l2 t) := by
                 rw [add_assoc, h2a, add_zero]
            _ = _ := by rw [← ht]; ring
        have halt_eq : natToAltMat c.d (xorList c.basisS mf 0) =
            natToAltMat c.d r0 + ∑ i : Fin ([l1N].length), wedgeMat (natToVec c.d [l1N][i.val]) ((fun _ => l2) i) := by
          have ha0 : altMat (quadFunOfAlt (natToAltMat c.d S3) * quadFunOfAlt (natToAltMat c.d S4)) = natToAltMat c.d (S3 &&& S4) :=
            altMat_quadFunOfAlt_mul_quadFunOfAlt (isAltMat_xorList hbAlt q3) (isAltMat_xorList hbAlt q4)
          have ha1 : altMat (quadFunOfAlt (natToAltMat c.d S_q2) * linForm l1) = natToAltMat c.d (d2QuadMulLinSWAR c.d S_q2 l1N) := by
            rw [natToAltMat_d2QuadMulLinSWAR hd8, hl1_eq, altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q2)]
          have ha2 : altMat (quadFunOfAlt (natToAltMat c.d S4) * linForm l3) = natToAltMat c.d (d2QuadMulLinSWAR c.d S4 l3N) := by
            rw [natToAltMat_d2QuadMulLinSWAR hd8, hl3_eq, altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q4)]
          have ha3 : altMat (quadFunOfAlt (natToAltMat c.d S3) * linForm l4) = natToAltMat c.d (d2QuadMulLinSWAR c.d S3 l4N) := by
            rw [natToAltMat_d2QuadMulLinSWAR hd8, hl4_eq, altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q3)]
          have ha4 : altMat (linForm l3 * linForm l4) = natToAltMat c.d (wedgePackedSWAR c.d l3N l4N) := by
            rw [hl3_eq, hl4_eq, altMat_linForm_mul_linForm, ← natToAltMat_wedgePackedSWAR hd8]
          have ha5 : altMat (linForm l1 * linForm l2) = wedgeMat (natToVec c.d l1N) l2 := by
            rw [hl1_eq, altMat_linForm_mul_linForm]
          rw [← hf_alt, hf_decomp, altMat_add, altMat_add, altMat_add, altMat_add, altMat_add,
              ha0, ha1, ha2, ha3, ha4, ha5]
          change _ = natToAltMat c.d r0 + ∑ i : Fin 1, wedgeMat (natToVec c.d [l1N][i.val]) ((fun _ => l2) i)
          simp only [Fin.sum_univ_one, Fin.val_zero, List.getElem_cons_zero]
          dsimp only [r0]
          rw [natToAltMat_xor, natToAltMat_xor, natToAltMat_xor, natToAltMat_xor]
        obtain ⟨_, hw_raw⟩ := checkBankResWit_to_checkResidueWit hd8 hbLen hBank hw_ok
        exact hqtIff.2.1.mpr (no_wedge_hit_of_dualWit hbLen hw_raw (fun _ => l2) halt_eq)



/-! ### 3.4 New Soundness Primitives: `checkDeg4Zero`, `checkD3Incons`, `canonicalPlanePairsK`, `TT6`, & Generalized Normalization -/

private theorem checkDeg4Zero_sound {d S1 S2 : ℕ} (h : checkDeg4Zero d S1 S2 = true)
    (a b c e : Fin d) (hab : a.val < b.val) (hbc : b.val < c.val) (hce : c.val < e.val) :
    deg4Packed S1 S2 a.val b.val c.val e.val = false := by
  unfold checkDeg4Zero at h
  have h1 := List.all_eq_true.mp h a.val (List.mem_range.mpr a.isLt)
  have h2 := List.all_eq_true.mp h1 b.val (List.mem_range.mpr b.isLt)
  simp only [hab, decide_true, Bool.not_true, Bool.false_or] at h2
  have h3 := List.all_eq_true.mp h2 c.val (List.mem_range.mpr c.isLt)
  simp only [hbc, decide_true, Bool.not_true, Bool.false_or] at h3
  have h4 := List.all_eq_true.mp h3 e.val (List.mem_range.mpr e.isLt)
  simp only [hce, decide_true, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h4
  exact h4

private theorem quad_prod_mem_polySubspace_three_of_deg4Zero {d S1 S2 : ℕ}
    (h : checkDeg4Zero d S1 S2 = true) (l1 l2 : Fin d → ZMod 2) :
    (quadFunOfAlt (natToAltMat d S1) + linForm l1) *
    (quadFunOfAlt (natToAltMat d S2) + linForm l2) ∈ polySubspace d 3 := by
  have hprod : (quadFunOfAlt (natToAltMat d S1) + linForm l1) *
      (quadFunOfAlt (natToAltMat d S2) + linForm l2) =
      quadFunOfAlt (natToAltMat d S1) * quadFunOfAlt (natToAltMat d S2) +
      (quadFunOfAlt (natToAltMat d S1) * linForm l2 + quadFunOfAlt (natToAltMat d S2) * linForm l1 +
       linForm l1 * linForm l2) := by
    funext x; simp only [Pi.mul_apply, Pi.add_apply]; ring
  rw [hprod]
  have hrest : quadFunOfAlt (natToAltMat d S1) * linForm l2 +
      quadFunOfAlt (natToAltMat d S2) * linForm l1 + linForm l1 * linForm l2 ∈ polySubspace d 3 :=
    Submodule.add_mem _ (Submodule.add_mem _
      (polySubspace_mul_mem_of_le (quadFunOfAlt_mem_polySubspace _) (linForm_mem_polySubspace_one _) (by omega))
      (polySubspace_mul_mem_of_le (quadFunOfAlt_mem_polySubspace _) (linForm_mem_polySubspace_one _) (by omega)))
      (polySubspace_mono (by omega : 2 ≤ 3) (linForm_mul_linForm_mem_polySubspace_two _ _))
  refine Submodule.add_mem _ ?_ hrest
  have h4 : quadFunOfAlt (natToAltMat d S1) * quadFunOfAlt (natToAltMat d S2) ∈ polySubspace d 4 :=
    polySubspace_mul_mem_of_le (quadFunOfAlt_mem_polySubspace _) (quadFunOfAlt_mem_polySubspace _) (by omega)
  rw [mem_polySubspace_iff_f2Degree_le, f2Degree_le_iff]
  intro T hTne
  have hTle4 : T.card ≤ 4 := f2Degree_le_iff.mp ((mem_polySubspace_iff_f2Degree_le _).mp h4) T hTne
  by_contra hgt3
  have hcard4 : T.card = 4 := by omega
  let L := T.sort (· ≤ ·)
  have hLlen : L.length = 4 := by rw [Finset.length_sort, hcard4]
  have hLsorted : L.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort T (· ≤ ·)
    have hnd := Finset.sort_nodup T (· ≤ ·)
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    refine lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij) ?_
    intro heq
    have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
    simp at this; omega
  let a : Fin d := L[0]'(by omega)
  let b : Fin d := L[1]'(by omega)
  let c : Fin d := L[2]'(by omega)
  let e : Fin d := L[3]'(by omega)
  have hab : a.val < b.val := List.pairwise_iff_getElem.mp hLsorted 0 1 (by omega) (by omega) (by omega)
  have hbc : b.val < c.val := List.pairwise_iff_getElem.mp hLsorted 1 2 (by omega) (by omega) (by omega)
  have hce : c.val < e.val := List.pairwise_iff_getElem.mp hLsorted 2 3 (by omega) (by omega) (by omega)
  have hTeq : T = {a, b, c, e} := by
    ext x
    rw [← Finset.mem_sort (· ≤ ·)]
    change x ∈ L ↔ x ∈ ({a, b, c, e} : Finset (Fin d))
    have hL4 : L = [a, b, c, e] := by
      cases hL : L with
      | nil => simp [hL] at hLlen
      | cons x0 l1 =>
        cases l1 with
        | nil => simp [hL] at hLlen
        | cons x1 l2 =>
          cases l2 with
          | nil => simp [hL] at hLlen
          | cons x2 l3 =>
            cases l3 with
            | nil => simp [hL] at hLlen
            | cons x3 l4 =>
              cases l4 with
              | nil => simp [a, b, c, e, hL]
              | cons _ _ => simp [hL] at hLlen
    rw [hL4]; simp
  have hzero : anfCoeffAt T (quadFunOfAlt (natToAltMat d S1) * quadFunOfAlt (natToAltMat d S2)) = 0 := by
    rw [hTeq, ← deg4Packed_z2 hab hbc hce, checkDeg4Zero_sound h a b c e hab hbc hce]; rfl
  rw [← boolFunToZ2_f2ToBool (quadFunOfAlt (natToAltMat d S1) * quadFunOfAlt (natToAltMat d S2)),
      anfCoeffAt_boolFunToZ2] at hzero
  exact hTne hzero

private theorem checkD3Incons_sound {d : ℕ} {Ss : List Nat} {rhsFn : Nat → Bool} {tris : List Nat}
    (h : checkD3Incons d Ss rhsFn tris = true)
    {x : Fin (Ss.length * d) → ZMod 2}
    (hx : ∀ tri, tripleOrdered d tri = true →
      dotProduct (natToVec (Ss.length * d) (packD3Row d Ss tri)) x = if rhsFn tri then 1 else 0) :
    False := by
  unfold checkD3Incons at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hOrd, hRowZero⟩, hRhsTrue⟩
  have hfold : ∀ (l : List Nat) (accR : Nat) (accB : Bool),
      (∀ tri ∈ l, tripleOrdered d tri = true) →
      dotProduct (natToVec (Ss.length * d) (l.foldl (fun a tri => a ^^^ packD3Row d Ss tri) accR)) x =
        dotProduct (natToVec (Ss.length * d) accR) x +
          ((if l.foldl (fun a tri => xor a (rhsFn tri)) accB then (1 : ZMod 2) else 0) +
           (if accB then 1 else 0)) := by
    intro l; induction l with
    | nil =>
        intro accR accB _
        simp only [List.foldl_nil]
        exact (add_zero _).symm.trans (congrArg _ (MulMCFiniteLadder.z2_add_self _).symm)
    | cons t ts ih =>
        intro accR accB hts
        rw [List.foldl_cons, List.foldl_cons, ih _ _ (fun u hu => hts u (List.mem_cons_of_mem t hu))]
        have ht : tripleOrdered d t = true := hts t (List.mem_cons_self ..)
        rw [natToVec_xor, add_dotProduct, hx t ht]
        have hxor_z2 : ∀ p q : Bool, (if xor p q = true then (1 : ZMod 2) else 0) =
            (if p = true then 1 else 0) + (if q = true then 1 else 0) := by decide
        rw [hxor_z2 accB (rhsFn t)]
        have h2r := MulMCFiniteLadder.z2_add_self (if rhsFn t = true then (1 : ZMod 2) else 0)
        calc (dotProduct (natToVec (Ss.length * d) accR) x + (if rhsFn t = true then 1 else 0)) +
              ((if ts.foldl (fun a tri => xor a (rhsFn tri)) (xor accB (rhsFn t)) = true then 1 else 0) +
               ((if accB = true then 1 else 0) + (if rhsFn t = true then 1 else 0)))
            = dotProduct (natToVec (Ss.length * d) accR) x +
              ((if ts.foldl (fun a tri => xor a (rhsFn tri)) (xor accB (rhsFn t)) = true then 1 else 0) +
               (if accB = true then 1 else 0)) +
              ((if rhsFn t = true then 1 else 0) + (if rhsFn t = true then 1 else 0)) := by ring
          _ = _ := by rw [h2r, add_zero]
  have hres := hfold tris 0 false (fun t ht => List.all_eq_true.mp hOrd t ht)
  rw [hRowZero, hRhsTrue, natToVec_zero, zero_dotProduct] at hres
  simp at hres

private theorem mem_canonicalPlanePairsK_of_lt {k i1 i2 : ℕ}
    (h1 : 0 < i1) (h12 : i1 < i2) (h2x : i2 < i1 ^^^ i2) (hx : i1 ^^^ i2 < 2 ^ k) :
    (i1, i2) ∈ canonicalPlanePairsK k := by
  unfold canonicalPlanePairsK
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range, Nat.shiftLeft_eq, Nat.one_mul]
  refine ⟨i1, by omega, i2, by omega, ?_⟩
  simp [h1, h12, h2x, hx]

private theorem canonicalPlanePairsK_bounds {k : ℕ} {p : Nat × Nat}
    (hp : p ∈ canonicalPlanePairsK k) :
    0 < p.1 ∧ p.1 < p.2 ∧ p.2 < (p.1 ^^^ p.2) ∧ (p.1 ^^^ p.2) < 2 ^ k ∧ p.1 < 2 ^ k ∧ p.2 < 2 ^ k := by
  unfold canonicalPlanePairsK at hp
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range, Nat.shiftLeft_eq, Nat.one_mul] at hp
  rcases hp with ⟨a, ha, b, hb, hcond⟩
  simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, rfl⟩
  exact ⟨h1, h2, h3, h4, ha, hb⟩

private theorem gen_normalize_uv (c : GenProfileCert)
    {u v : F2Fun c.d} (hu : u ∈ genQstarSpace c) (hv : v ∈ genQstarSpace c)
    (huvNotP2 : u * v ∉ polySubspace c.d 2) :
    let k := c.rk2Basis.length
    (∃ idx : ℕ, 1 ≤ idx ∧ idx < 2 ^ k ∧ ∃ l1 l2 : Fin c.d → ZMod 2,
      let q2 := xorList (c.rk2Basis.map (·.1)) idx 0
      let g' := linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) + linForm l2)
      u * v + g' ∈ genQstarSpace c ∧ g' ∉ polySubspace c.d 2 ∧
      ∃ a b e : Fin c.d, a.val < b.val ∧ b.val < e.val ∧
        anfCoeffAt ({a, b, e} : Finset (Fin c.d))
          (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) * linForm l1) ≠ 0) ∨
    (∃ p ∈ canonicalPlanePairsK k, ∃ l1 l2 : Fin c.d → ZMod 2,
      let q1 := xorList (c.rk2Basis.map (·.1)) p.1 0
      let q2 := xorList (c.rk2Basis.map (·.1)) p.2 0
      let g' := (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q1 0)) + linForm l1) *
                (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) + linForm l2)
      u * v + g' ∈ genQstarSpace c ∧ g' ∉ polySubspace c.d 2) := by
  intro k
  have hQstarP2 : genQstarSpace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  rw [genQstarSpace, gen_mem_quadSpan_iff] at hu hv
  rcases hu with ⟨iu, hiu, au, hau, hu_eq⟩
  rcases hv with ⟨iv, hiv, av, hav, hv_eq⟩
  have hiu_lt : iu < 2 ^ k := by simpa [genQstarP, k] using hiu
  have hiv_lt : iv < 2 ^ k := by simpa [genQstarP, k] using hiv
  obtain ⟨cu, lu, rfl⟩ := affineSubspace_eq_const_add_linForm hau
  obtain ⟨cv, lv, rfl⟩ := affineSubspace_eq_const_add_linForm hav
  have hq_map : ∀ idx, xorList (genQstarP c) idx 0 = xorList c.basisS (xorList (c.rk2Basis.map (·.1)) idx 0) 0 := by
    intro idx
    rw [genQstarP, xorList_xorList_map]
    have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
    rw [hx0, Nat.zero_xor]
  rw [hq_map] at hu_eq hv_eq
  let qu := xorList (c.rk2Basis.map (·.1)) iu 0
  let qv := xorList (c.rk2Basis.map (·.1)) iv 0
  let u' : F2Fun c.d := quadFunOfAlt (natToAltMat c.d (xorList c.basisS qu 0)) + linForm lu
  let v' : F2Fun c.d := quadFunOfAlt (natToAltMat c.d (xorList c.basisS qv 0)) + linForm lv
  have hu'_mem : u' ∈ genQstarSpace c := by
    rw [genQstarSpace, gen_mem_quadSpan_iff]
    exact ⟨iu, hiu, linForm lu, linForm_mem_affineSubspace lu, by rw [hq_map]⟩
  have hv'_mem : v' ∈ genQstarSpace c := by
    rw [genQstarSpace, gen_mem_quadSpan_iff]
    exact ⟨iv, hiv, linForm lv, linForm_mem_affineSubspace lv, by rw [hq_map]⟩
  have hstrip : u * v + u' * v' ∈ genQstarSpace c := by
    have heq : u * v + u' * v' = cv • u' + cu • v' + constFun (cu * cv) := by
      have hu1 : u = u' + constFun cu := by rw [hu_eq]; funext x; simp only [u', qu, Pi.add_apply]; ring
      have hv1 : v = v' + constFun cv := by rw [hv_eq]; funext x; simp only [v', qv, Pi.add_apply]; ring
      rw [hu1, hv1]
      funext x; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, constFun]
      have h2 := MulMCFiniteLadder.z2_add_self (u' x * v' x)
      calc (u' x + cu) * (v' x + cv) + u' x * v' x
          = (u' x * v' x + u' x * v' x) + (cv * u' x + cu * v' x + cu * cv) := by ring
        _ = _ := by rw [h2, zero_add]
    rw [heq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hu'_mem) (Submodule.smul_mem _ _ hv'_mem))
      (Submodule.mem_sup_left (constFun_mem_affineSubspace _))
  have hnotP2' : u' * v' ∉ polySubspace c.d 2 := fun hp2 => huvNotP2 (by
    have : u * v = (u * v + u' * v') + u' * v' := by rw [add_assoc, f2fun_add_self, add_zero]
    rw [this]; exact Submodule.add_mem _ (hQstarP2 hstrip) hp2)
  have hmk_cubic : ∀ (idx : ℕ), 1 ≤ idx → idx < 2 ^ k → ∀ (l1 l2 : Fin c.d → ZMod 2),
      u' * v' + linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) idx 0) 0)) + linForm l2) ∈ genQstarSpace c →
      (∃ idx' : ℕ, 1 ≤ idx' ∧ idx' < 2 ^ k ∧ ∃ l1' l2' : Fin c.d → ZMod 2,
        let q2 := xorList (c.rk2Basis.map (·.1)) idx' 0
        let g' := linForm l1' * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) + linForm l2')
        u * v + g' ∈ genQstarSpace c ∧ g' ∉ polySubspace c.d 2 ∧
        ∃ a b e : Fin c.d, a.val < b.val ∧ b.val < e.val ∧
          anfCoeffAt ({a, b, e} : Finset (Fin c.d))
            (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) * linForm l1') ≠ 0) := by
    intro idx h1 hlt l1 l2 hdiff
    let q2 := xorList (c.rk2Basis.map (·.1)) idx 0
    let g' := linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) + linForm l2)
    have hsum : u * v + g' ∈ genQstarSpace c := by
      have : u * v + g' = (u * v + u' * v') + (u' * v' + g') := by
        funext x; simp only [Pi.add_apply]
        have h2 := MulMCFiniteLadder.z2_add_self ((u' * v') x)
        calc u x * v x + g' x = u x * v x + ((u' * v') x + (u' * v') x) + g' x := by rw [h2, add_zero]
          _ = _ := by simp only [Pi.mul_apply]; ring
      rw [this]; exact Submodule.add_mem _ hstrip hdiff
    have hg'_notP2 : g' ∉ polySubspace c.d 2 := fun hp2 => huvNotP2 (by
      have : u * v = (u * v + g') + g' := by rw [add_assoc, f2fun_add_self, add_zero]
      rw [this]; exact Submodule.add_mem _ (hQstarP2 hsum) hp2)
    have hq_notP2 : quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) * linForm l1 ∉ polySubspace c.d 2 := by
      intro hp2; apply hg'_notP2
      have : g' = quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) * linForm l1 + linForm l1 * linForm l2 := by
        funext x; simp only [g', Pi.add_apply, Pi.mul_apply]; ring
      rw [this]
      exact Submodule.add_mem _ hp2 (linForm_mul_linForm_mem_polySubspace_two l1 l2)
    exact ⟨idx, h1, hlt, l1, l2, hsum, hg'_notP2, deg3_exists_of_not_polySubspace2 hq_notP2⟩
  by_cases hiu0 : iu = 0
  · left
    have hiv_pos : 1 ≤ iv := by
      by_contra h0
      have hiv0 : iv = 0 := by omega
      apply hnotP2'
      have hx0 : xorList (c.rk2Basis.map (·.1)) 0 0 = 0 := by cases c.rk2Basis <;> rfl
      have hxb0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
      have hu'lin : u' = linForm lu := by
        dsimp only [u', qu]; rw [hiu0, hx0, hxb0, natToAltMat_zero, quadFunOfAlt_zero, zero_add]
      have hv'lin : v' = linForm lv := by
        dsimp only [v', qv]; rw [hiv0, hx0, hxb0, natToAltMat_zero, quadFunOfAlt_zero, zero_add]
      rw [hu'lin, hv'lin]; exact linForm_mul_linForm_mem_polySubspace_two lu lv
    refine hmk_cubic iv hiv_pos hiv_lt lu lv ?_
    have hx0 : xorList (c.rk2Basis.map (·.1)) 0 0 = 0 := by cases c.rk2Basis <;> rfl
    have hxb0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
    have hu'lin : u' = linForm lu := by
      dsimp only [u', qu]; rw [hiu0, hx0, hxb0, natToAltMat_zero, quadFunOfAlt_zero, zero_add]
    rw [hu'lin]; dsimp only [v', qv]; rw [f2fun_add_self]; exact Submodule.zero_mem _
  · by_cases hiv0 : iv = 0
    · left
      refine hmk_cubic iu (by omega) hiu_lt lv lu ?_
      have hx0 : xorList (c.rk2Basis.map (·.1)) 0 0 = 0 := by cases c.rk2Basis <;> rfl
      have hxb0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
      have hv'lin : v' = linForm lv := by
        dsimp only [v', qv]; rw [hiv0, hx0, hxb0, natToAltMat_zero, quadFunOfAlt_zero, zero_add]
      rw [hv'lin, mul_comm u']; dsimp only [u', qu]; rw [f2fun_add_self]; exact Submodule.zero_mem _
    · by_cases hiuv : iu = iv
      · left
        refine hmk_cubic iv (by omega) hiv_lt (lu + lv) lv ?_
        have heq : u' * v' + linForm (lu + lv) * v' = v' := by
          have hdiff_lin : u' + v' = linForm (lu + lv) := by
            dsimp only [u', v', qu, qv]; rw [hiuv]
            have hlin : linForm (lu + lv) = linForm lu + linForm lv := by
              funext x; simp [linForm, add_mul, Finset.sum_add_distrib]
            rw [hlin]; funext x; simp only [Pi.add_apply]
            have h2 := MulMCFiniteLadder.z2_add_self (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) iv 0) 0)) x)
            calc _ = (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) iv 0) 0)) x +
                      quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) iv 0) 0)) x) +
                      (linForm lu x + linForm lv x) := by ring
              _ = _ := by rw [h2, zero_add]
          funext t
          have hd := congrFun hdiff_lin t
          simp only [Pi.add_apply, Pi.mul_apply] at hd ⊢
          rw [← hd]
          have hsq : v' t * v' t = v' t := z2_mul_self _
          have h2 := MulMCFiniteLadder.z2_add_self (u' t * v' t)
          calc u' t * v' t + (u' t + v' t) * v' t
              = (u' t * v' t + u' t * v' t) + v' t * v' t := by ring
            _ = v' t := by rw [h2, zero_add, hsq]
        change u' * v' + linForm (lu + lv) * v' ∈ genQstarSpace c
        rw [heq]; exact hv'_mem
      · right
        obtain ⟨i1, i2, hi1_in, hi2_in, hi1_pos, hi12, hi2x⟩ :=
          triple_min_two (by omega : 0 < iu) (by omega : 0 < iv) hiuv
        have hi1_lt : i1 < 2 ^ k := by
          rcases hi1_in with rfl | rfl | rfl <;> [exact hiu_lt; exact hiv_lt; exact Nat.xor_lt_two_pow hiu_lt hiv_lt]
        have hi2_lt : i2 < 2 ^ k := by
          rcases hi2_in with rfl | rfl | rfl <;> [exact hiu_lt; exact hiv_lt; exact Nat.xor_lt_two_pow hiu_lt hiv_lt]
        have hi12x_lt : i1 ^^^ i2 < 2 ^ k := Nat.xor_lt_two_pow hi1_lt hi2_lt
        have hp_mem : (i1, i2) ∈ canonicalPlanePairsK k :=
          mem_canonicalPlanePairsK_of_lt hi1_pos hi12 hi2x hi12x_lt
        have hsame_idx : samePlane3 i1 i2 iu iv = true := by
          have hne12 : i1 ≠ i2 := by omega
          rcases hi1_in with h1 | h1 | h1 <;> rcases hi2_in with h2 | h2 | h2
          · exact absurd (h1.trans h2.symm) hne12
          · simp [samePlane3, h1, h2]
          · simp [samePlane3, h1, h2, show iu ^^^ (iu ^^^ iv) = iv by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]]
          · simp [samePlane3, h1, h2]
          · exact absurd (h1.trans h2.symm) hne12
          · simp [samePlane3, h1, h2, show iv ^^^ (iu ^^^ iv) = iu by rw [Nat.xor_comm iu iv, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]]
          · simp [samePlane3, h1, h2, show (iu ^^^ iv) ^^^ iu = iv by rw [Nat.xor_comm iu iv, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]]
          · simp [samePlane3, h1, h2, show (iu ^^^ iv) ^^^ iv = iu by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]]
          · exact absurd (h1.trans h2.symm) hne12
        obtain ⟨la, lb, c1, c2, c3, hreb⟩ :=
          gen_rebasis_pair (basisS := genQstarP c) hiu0 hiv0 hiuv (by omega) (by omega) (by omega) hsame_idx lu lv
        simp only [hq_map] at hreb
        let q1 := xorList (c.rk2Basis.map (·.1)) i1 0
        let q2 := xorList (c.rk2Basis.map (·.1)) i2 0
        let g' := (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q1 0)) + linForm la) *
                  (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) + linForm lb)
        have hdiff' : u' * v' + g' ∈ genQstarSpace c := by
          have heq : u' * v' + g' = c1 • u' + c2 • v' + constFun c3 := by
            rw [show u' * v' = g' + (c1 • u' + c2 • v' + constFun c3) from hreb]
            rw [add_comm g' _, add_assoc, f2fun_add_self, add_zero]
          rw [heq]
          exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hu'_mem) (Submodule.smul_mem _ _ hv'_mem))
            (Submodule.mem_sup_left (constFun_mem_affineSubspace _))
        have hsum : u * v + g' ∈ genQstarSpace c := by
          have : u * v + g' = (u * v + u' * v') + (u' * v' + g') := by
            funext x; simp only [Pi.add_apply]
            have h2 := MulMCFiniteLadder.z2_add_self ((u' * v') x)
            calc u x * v x + g' x = u x * v x + ((u' * v') x + (u' * v') x) + g' x := by rw [h2, add_zero]
              _ = _ := by simp only [Pi.mul_apply]; ring
          rw [this]; exact Submodule.add_mem _ hstrip hdiff'
        have hg'_notP2 : g' ∉ polySubspace c.d 2 := fun hp2 => huvNotP2 (by
          have : u * v = (u * v + g') + g' := by rw [add_assoc, f2fun_add_self, add_zero]
          rw [this]; exact Submodule.add_mem _ (hQstarP2 hsum) hp2)
        exact ⟨(i1, i2), hp_mem, la, lb, hsum, hg'_notP2⟩

/-! ### 3.5 Exact 64-Bit Truth-Table (`d = 6`) Soundness (`checkTT6TF_sound`) -/

private def vec6OfNat (x : ℕ) : Fin 6 → Bool := fun k => x.testBit k.val

private def innerTT6Z2 (M : ℕ) (f : F2Fun 6) : ZMod 2 :=
  ∑ x : Fin 64, (if M.testBit x.val then (1 : ZMod 2) else 0) * f (vec6OfNat x.val)

private theorem innerTT6Z2_add (M : ℕ) (f g : F2Fun 6) :
    innerTT6Z2 M (f + g) = innerTT6Z2 M f + innerTT6Z2 M g := by
  simp [innerTT6Z2, mul_add, Finset.sum_add_distrib]

private theorem innerTT6Z2_smul (M : ℕ) (c : ZMod 2) (f : F2Fun 6) :
    innerTT6Z2 M (c • f) = c * innerTT6Z2 M f := by
  simp only [innerTT6Z2, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

private theorem innerTT6Z2_sum {ι : Type*} (s : Finset ι) (M : ℕ) (f : ι → F2Fun 6) :
    innerTT6Z2 M (∑ i ∈ s, f i) = ∑ i ∈ s, innerTT6Z2 M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [innerTT6Z2]
  | insert a s ha ih => rw [Finset.sum_insert ha, innerTT6Z2_add, ih, Finset.sum_insert ha]

private theorem popOddGo_spec (x : ℕ) :
    ∀ (n : ℕ) (acc : Bool),
      (if popOddGo n x acc then (1 : ZMod 2) else 0) =
        (if acc then 1 else 0) + ∑ i : Fin n, if x.testBit i.val then (1 : ZMod 2) else 0
  | 0, acc => by change (if acc then (1 : ZMod 2) else 0) = (if acc then 1 else 0) + ∑ i : Fin 0, _; simp
  | n + 1, acc => by
      rw [show popOddGo (n + 1) x acc = popOddGo n x (xor acc (x.testBit n)) from rfl,
          popOddGo_spec x n (xor acc (x.testBit n)), Fin.sum_univ_castSucc]
      have hxor_z2 : ∀ p q : Bool, (if xor p q = true then (1 : ZMod 2) else 0) =
          (if p = true then 1 else 0) + (if q = true then 1 else 0) := by decide
      rw [hxor_z2]; simp only [Fin.val_castSucc, Fin.val_last]; ring

private theorem innerTT6Z2_eq_popOdd64 (M T : ℕ) (f : F2Fun 6)
    (hf : ∀ x : Fin 64, f (vec6OfNat x.val) = if T.testBit x.val then 1 else 0) :
    innerTT6Z2 M f = if popOdd64 (M &&& T) then 1 else 0 := by
  unfold popOdd64 innerTT6Z2
  rw [popOddGo_spec (M &&& T) 64 false]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hf x, Nat.testBit_and]
  cases M.testBit x.val <;> cases T.testBit x.val <;> decide

private theorem bitMask6Go_testBit (k x : ℕ) :
    ∀ (m acc : ℕ),
      (bitMask6Go k m acc).testBit x = (acc.testBit x || (decide (x < m) && x.testBit k))
  | 0, acc => by simp [bitMask6Go]
  | m + 1, acc => by
      simp only [bitMask6Go]
      rw [bitMask6Go_testBit k x m]
      by_cases hxm : x = m
      · subst hxm
        cases hk : x.testBit k
        · simp
        · simp [Nat.testBit_or, Nat.shiftLeft_eq]
      · have hiff : (x < m) ↔ (x < m + 1) := by omega
        cases hk : m.testBit k
        · simp [hiff]
        · simp [hiff, Nat.testBit_or, Nat.shiftLeft_eq, show m ≠ x from Ne.symm hxm]

private theorem affTT6_testBit_zero {x : ℕ} (hx : x < 64) :
    (affTT6 0).testBit x = true := by
  unfold affTT6; rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hx

private theorem affTT6_testBit_coord {k x : ℕ} (hx : x < 64) :
    (affTT6 (k + 1)).testBit x = x.testBit k := by
  unfold affTT6; rw [bitMask6Go_testBit]; simp [hx]

private theorem linTT6_spec (l : ℕ) (c : Bool) (x : Fin 64) :
    (linForm (natToVec 6 l) + constFun (boolToZ2 c) : F2Fun 6) (vec6OfNat x.val) =
      if (linTT6 l c).testBit x.val then 1 else 0 := by
  have hgo : ∀ (m acc : ℕ), m ≤ 6 →
      (if (linTT6Go l m acc).testBit x.val then (1 : ZMod 2) else 0) =
        (if acc.testBit x.val then 1 else 0) +
          ∑ i : Fin 6, if i.val < m then natToVec 6 l i * boolToZ2 (vec6OfNat x.val i) else 0 := by
    intro m; induction m with
    | zero => intro acc _; change (if acc.testBit x.val then (1 : ZMod 2) else 0) = _; simp
    | succ m ih =>
        intro acc hm
        rw [show linTT6Go l (m + 1) acc = linTT6Go l m (if l.testBit m then acc ^^^ affTT6 (m + 1) else acc) from rfl,
            ih _ (by omega)]
        have hsplit : (∑ i : Fin 6, if i.val < m + 1 then natToVec 6 l i * boolToZ2 (vec6OfNat x.val i) else 0) =
            natToVec 6 l ⟨m, by omega⟩ * boolToZ2 (vec6OfNat x.val ⟨m, by omega⟩) +
            (∑ i : Fin 6, if i.val < m then natToVec 6 l i * boolToZ2 (vec6OfNat x.val i) else 0) := by
          have hsing : natToVec 6 l ⟨m, by omega⟩ * boolToZ2 (vec6OfNat x.val ⟨m, by omega⟩) =
              ∑ i : Fin 6, if i.val = m then natToVec 6 l i * boolToZ2 (vec6OfNat x.val i) else 0 := by
            rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin 6)]
            · simp
            · intro i _ hi; have : i.val ≠ m := fun h => hi (Fin.ext h); simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsing, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> first | rfl | omega | simp
        rw [hsplit]
        cases hlm : l.testBit m
        · simp [natToVec, hlm]
        · simp only [natToVec, hlm, ↓reduceIte, one_mul, Nat.testBit_xor, affTT6_testBit_coord x.isLt, vec6OfNat]
          have hxor_z2 : ∀ p q : Bool, (if xor p q = true then (1 : ZMod 2) else 0) =
              (if p = true then 1 else 0) + (if q = true then 1 else 0) := by decide
          rw [hxor_z2]
          cases x.val.testBit m
          · simp [boolToZ2]
          · simp [boolToZ2]; ring
  unfold linTT6
  rw [hgo 6 _ le_rfl]
  simp only [Pi.add_apply, linForm, constFun, Fin.isLt, ↓reduceIte]
  cases c
  · simp [boolToZ2]
  · simp [boolToZ2, affTT6_testBit_zero x.isLt]; ring

private theorem quadTT6_spec (S : ℕ) (x : Fin 64) :
    quadFunOfAlt (natToAltMat 6 S) (vec6OfNat x.val) =
      if (quadTT6 S).testBit x.val then 1 else 0 := by
  have hxor_z2 : ∀ p q : Bool, (if xor p q = true then (1 : ZMod 2) else 0) =
      (if p = true then 1 else 0) + (if q = true then 1 else 0) := by decide
  have hgoJ : ∀ (i : Fin 6) (m acc : ℕ), m ≤ 6 →
      (if (quadTT6GoJ S i.val m acc).testBit x.val then (1 : ZMod 2) else 0) =
        (if acc.testBit x.val then 1 else 0) +
          ∑ j : Fin 6, if j.val < m ∧ i.val < j.val then
            natToAltMat 6 S i j * (boolToZ2 (vec6OfNat x.val i) * boolToZ2 (vec6OfNat x.val j))
          else 0 := by
    intro i m; induction m with
    | zero => intro acc _; change (if acc.testBit x.val then (1 : ZMod 2) else 0) = _; simp
    | succ m ih =>
        intro acc hm
        rw [show quadTT6GoJ S i.val (m + 1) acc =
              quadTT6GoJ S i.val m (if i.val < m && matBit S i.val m then acc ^^^ (affTT6 (i.val + 1) &&& affTT6 (m + 1)) else acc) from rfl,
            ih _ (by omega)]
        have hsplit : (∑ j : Fin 6, if j.val < m + 1 ∧ i.val < j.val then
              natToAltMat 6 S i j * (boolToZ2 (vec6OfNat x.val i) * boolToZ2 (vec6OfNat x.val j)) else 0) =
            (if i.val < m then natToAltMat 6 S i ⟨m, by omega⟩ *
              (boolToZ2 (vec6OfNat x.val i) * boolToZ2 (vec6OfNat x.val ⟨m, by omega⟩)) else 0) +
            (∑ j : Fin 6, if j.val < m ∧ i.val < j.val then
              natToAltMat 6 S i j * (boolToZ2 (vec6OfNat x.val i) * boolToZ2 (vec6OfNat x.val j)) else 0) := by
          have hsing : (if i.val < m then natToAltMat 6 S i ⟨m, by omega⟩ *
                (boolToZ2 (vec6OfNat x.val i) * boolToZ2 (vec6OfNat x.val ⟨m, by omega⟩)) else 0) =
              ∑ j : Fin 6, if j.val = m ∧ i.val < j.val then
                natToAltMat 6 S i j * (boolToZ2 (vec6OfNat x.val i) * boolToZ2 (vec6OfNat x.val j)) else 0 := by
            rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin 6)]
            · simp
            · intro j _ hj; have : j.val ≠ m := fun h => hj (Fin.ext h); simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsing, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> first | rfl | omega | simp
        rw [hsplit]
        by_cases him : i.val < m
        · cases hmb : matBit S i.val m
          · simp [him, hmb, natToAltMat]
          · simp only [him, decide_true, Bool.and_true, ↓reduceIte, Nat.testBit_xor, Nat.testBit_and,
              affTT6_testBit_coord x.isLt, hxor_z2, natToAltMat, Matrix.of_apply, hmb, one_mul, vec6OfNat]
            have hbit : ∀ a b : Bool, (if (a && b) = true then (1 : ZMod 2) else 0) = boolToZ2 a * boolToZ2 b := by decide
            rw [hbit, add_assoc]
        · simp [him]
  have hgoI : ∀ (m acc : ℕ), m ≤ 6 →
      (if (quadTT6GoI S m acc).testBit x.val then (1 : ZMod 2) else 0) =
        (if acc.testBit x.val then 1 else 0) +
          ∑ i : Fin 6, if i.val < m then
            ∑ j : Fin 6, if i.val < j.val then
              natToAltMat 6 S i j * (boolToZ2 (vec6OfNat x.val i) * boolToZ2 (vec6OfNat x.val j))
            else 0
          else 0 := by
    intro m; induction m with
    | zero => intro acc _; change (if acc.testBit x.val then (1 : ZMod 2) else 0) = _; simp
    | succ m ih =>
        intro acc hm
        rw [show quadTT6GoI S (m + 1) acc = quadTT6GoI S m (quadTT6GoJ S m 6 acc) from rfl,
            ih _ (by omega), hgoJ ⟨m, by omega⟩ 6 acc le_rfl]
        have hsplit : (∑ i : Fin 6, if i.val < m + 1 then
              ∑ j : Fin 6, if i.val < j.val then
                natToAltMat 6 S i j * (boolToZ2 (vec6OfNat x.val i) * boolToZ2 (vec6OfNat x.val j)) else 0
            else 0) =
            (∑ j : Fin 6, if j.val < 6 ∧ m < j.val then
              natToAltMat 6 S ⟨m, by omega⟩ j * (boolToZ2 (vec6OfNat x.val ⟨m, by omega⟩) * boolToZ2 (vec6OfNat x.val j)) else 0) +
            (∑ i : Fin 6, if i.val < m then
              ∑ j : Fin 6, if i.val < j.val then
                natToAltMat 6 S i j * (boolToZ2 (vec6OfNat x.val i) * boolToZ2 (vec6OfNat x.val j)) else 0
            else 0) := by
          have hsing : (∑ j : Fin 6, if j.val < 6 ∧ m < j.val then
                natToAltMat 6 S ⟨m, by omega⟩ j * (boolToZ2 (vec6OfNat x.val ⟨m, by omega⟩) * boolToZ2 (vec6OfNat x.val j)) else 0) =
              ∑ i : Fin 6, if i.val = m then
                ∑ j : Fin 6, if i.val < j.val then
                  natToAltMat 6 S i j * (boolToZ2 (vec6OfNat x.val i) * boolToZ2 (vec6OfNat x.val j)) else 0
              else 0 := by
            symm
            rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin 6)]
            · simp only [↓reduceIte]; refine Finset.sum_congr rfl fun (j : Fin 6) _ => by simp [j.isLt]
            · intro i _ hi; have : i.val ≠ m := fun h => hi (Fin.ext h); simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsing, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> first | rfl | omega | simp
        rw [hsplit]; ring
  unfold quadTT6
  rw [hgoI 6 0 le_rfl]
  simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, zero_add, Fin.isLt, quadFunOfAlt, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · simp [Pi.smul_apply, smul_eq_mul, monomialEvalZ2_pair (Fin.ne_of_lt hij)]
  · simp

private theorem innerTT6Z2_affine_mul_eq_zero {M Z : ℕ} {z : F2Fun 6}
    (hz : ∀ x : Fin 64, z (vec6OfNat x.val) = if Z.testBit x.val then 1 else 0)
    (haff : ((List.range 7).map affTT6).all (fun a => !popOdd64 (M &&& (a &&& Z))) = true)
    {a : F2Fun 6} (ha : a ∈ affineSubspace 6) :
    innerTT6Z2 M (a * z) = 0 := by
  obtain ⟨c0, l, rfl⟩ := affineSubspace_eq_const_add_linForm ha
  have h1 : (constFun c0 + linForm l) * z =
      c0 • z + ∑ k : Fin 6, l k • ((fun y : Fin 6 → Bool => boolToZ2 (y k)) * z) := by
    funext y
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, constFun, linForm, Finset.sum_apply]
    rw [add_mul, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1, innerTT6Z2_add, innerTT6Z2_smul, innerTT6Z2_sum]
  have hz0 : innerTT6Z2 M z = 0 := by
    have h0 := List.all_eq_true.mp haff (affTT6 0) (List.mem_map.mpr ⟨0, by decide, rfl⟩)
    simp only [Bool.not_eq_true'] at h0
    rw [innerTT6Z2_eq_popOdd64 M (affTT6 0 &&& Z) z (fun x => by
      rw [hz x, Nat.testBit_and, affTT6_testBit_zero x.isLt, Bool.true_and]), h0]; rfl
  have hk0 : ∀ k : Fin 6, innerTT6Z2 M ((fun y : Fin 6 → Bool => boolToZ2 (y k)) * z) = 0 := by
    intro k
    have hk := List.all_eq_true.mp haff (affTT6 (k.val + 1)) (List.mem_map.mpr ⟨k.val + 1, by
      rw [List.mem_range]; omega, rfl⟩)
    simp only [Bool.not_eq_true'] at hk
    rw [innerTT6Z2_eq_popOdd64 M (affTT6 (k.val + 1) &&& Z) _ (fun x => by
      simp only [Pi.mul_apply, vec6OfNat, hz x, Nat.testBit_and, affTT6_testBit_coord x.isLt]
      generalize x.val.testBit k.val = b1; generalize Z.testBit x.val = b2
      cases b1 <;> cases b2 <;> decide), hk]; rfl
  simp [hz0, hk0, innerTT6Z2_smul]

private theorem innerTT6Z2_affine_eq_zero {M : ℕ}
    (haff : ((List.range 7).map affTT6).all (fun a => !popOdd64 (M &&& a)) = true)
    {a : F2Fun 6} (ha : a ∈ affineSubspace 6) :
    innerTT6Z2 M a = 0 := by
  have h1 : a = a * (1 : F2Fun 6) := (mul_one a).symm
  rw [h1]
  refine innerTT6Z2_affine_mul_eq_zero (Z := (1 <<< 64) - 1) (fun x => ?_) ?_ ha
  · rw [Pi.one_apply, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true x.isLt]; rfl
  · rw [List.all_eq_true]
    intro v hv
    have hv' := List.all_eq_true.mp haff v hv
    have hv_lt : v < 2 ^ 64 := by
      rcases List.mem_map.mp hv with ⟨k, hk, rfl⟩
      rw [List.mem_range] at hk
      interval_cases k <;> decide
    have hand : v &&& ((1 <<< 64) - 1) = v := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hv_lt]
    rwa [hand]

private theorem gen_typeF_tt6_kill (c : GenProfileCert) (qprime qtDual : List Nat)
    (hD6 : c.d = 6) (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hQpLt : ∀ m ∈ qprime, m < 2 ^ c.r1)
    (hDualEq : qtDual.foldl (fun acc H => acc &&& (((1 <<< (1 <<< c.r1)) - 1) ^^^ xorList ((List.range c.r1).map (bitTT c.r1)) H 0))
        ((1 <<< (1 <<< c.r1)) - 1) = spanTT (c.rk2Basis.map (·.1) ++ qprime))
    {q2 l1N l2N : ℕ} (hl1_lt : l1N < 2 ^ c.d) (hl2_lt : l2N < 2 ^ c.d)
    {k α β : ℕ} {cases : List TT6CaseWit}
    (hα_lt : α < 64) (hβ_lt : β < 64)
    (hSw : xorList c.basisS (xorList (c.rk2Basis.map (·.1) ++ qprime) (k + 1) 0) 0 = wedgePacked 6 α β)
    (hcLen : cases.length = 4)
    (hcAll : ([(false, false), (false, true), (true, false), (true, true)].zip cases).all (fun ((ca, cb), cw) =>
      let gTT := linTT6 l1N false &&& (quadTT6 (xorList c.basisS q2 0) ^^^ linTT6 l2N false)
      let qtQuads := (c.rk2Basis.map (·.1) ++ qprime).map fun m => xorList c.basisS m 0
      let zTT := ((1 <<< 64) - 1) ^^^ (linTT6 α ca &&& linTT6 β cb)
      checkTT6Case c.basisS qtQuads qtDual gTT zTT cw) = true)
    {x₀ y₀ f : F2Fun c.d} {γ : ZMod 2}
    (hx₀ : x₀ ∈ genQtrapSpace c qprime) (hy₀ : y₀ ∈ genQtrapSpace c qprime)
    (hfA : f ∈ genAmbientSubspace c)
    (hpf4 : ∃ a b cc e : Fin c.d, pfaff4 (altMat (f + γ • x₀)) a b cc e ≠ 0)
    (hz_rep : ∃ a_z ∈ affineSubspace c.d, y₀ + (γ + 1) • (1 : F2Fun c.d) =
      quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1) ++ qprime) (k + 1) 0) 0)) + a_z)
    (hprod0 : (f + γ • x₀) * (y₀ + (γ + 1) • (1 : F2Fun c.d)) = 0)
    (heq : (x₀ + linForm (natToVec c.d l1N) * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) + linForm (natToVec c.d l2N))) * y₀ =
      f + γ • (linForm (natToVec c.d l1N) * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) + linForm (natToVec c.d l2N)))) :
    f ∈ genQtrapSpace c qprime := by
  cases c with
  | mk d r1 basisS rk2Basis m4 m6 case1 matBank cubicProfs planeProfs =>
  dsimp only at hD6
  subst hD6
  let c : GenProfileCert := ⟨6, r1, basisS, rk2Basis, m4, m6, case1, matBank, cubicProfs, planeProfs⟩
  let qt := rk2Basis.map (·.1) ++ qprime
  let S_q2 := xorList basisS q2 0
  let g' : F2Fun 6 := linForm (natToVec 6 l1N) * (quadFunOfAlt (natToAltMat 6 S_q2) + linForm (natToVec 6 l2N))
  let h : F2Fun 6 := f + γ • x₀
  let z1 : F2Fun 6 := y₀ + (γ + 1) • (1 : F2Fun 6)
  let z : F2Fun 6 := y₀ + γ • (1 : F2Fun 6)
  have hA_le_P2 : genAmbientSubspace c ≤ polySubspace 6 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  have hhA : h ∈ genAmbientSubspace c :=
    Submodule.add_mem _ hfA (Submodule.smul_mem _ γ (gen_qtrap_le_ambient c qprime hx₀))
  have hh_to_f : h ∈ genQtrapSpace c qprime → f ∈ genQtrapSpace c qprime := fun hhT => by
    have : f = h + γ • x₀ := by dsimp only [h]; rw [add_assoc, f2fun_add_self, add_zero]
    exact this ▸ Submodule.add_mem _ hhT (Submodule.smul_mem _ γ hx₀)
  have hz1_P2 : z1 ∈ polySubspace 6 2 :=
    Submodule.add_mem _ (hA_le_P2 (gen_qtrap_le_ambient c qprime hy₀))
      (Submodule.smul_mem _ _ (polySubspace_mono (by omega : 1 ≤ 2)
        (polySubspace_one_eq_affineSubspace 6 ▸ one_mem_affineSubspace 6)))
  obtain ⟨a_z, ha_z, hz1_eq⟩ := hz_rep
  have hz1Alt : altMat z1 = wedgeMat (natToVec 6 α) (natToVec 6 β) := by
    dsimp only [z1]
    rw [hz1_eq, altMat_add, altMat_eq_zero_of_affine ha_z, add_zero, hSw,
        natToAltMat_wedgePacked (show 6 ≤ 16 by omega) hα_lt hβ_lt, altMat_quadFunOfAlt (isAltMat_wedgeMat _ _)]
  obtain ⟨cα, cβ, hz1_fac⟩ := rank2_annihilator_factors_of_rk_ge_4 (hA_le_P2 hhA) hz1_P2 hprod0 hz1Alt hpf4
  let ca : Bool := z2ToBool cα
  let cb : Bool := z2ToBool cβ
  have hz_eq_fac : z = (1 : F2Fun 6) + (linForm (natToVec 6 α) + constFun (boolToZ2 ca)) *
      (linForm (natToVec 6 β) + constFun (boolToZ2 cb)) := by
    have h1 : z = (1 : F2Fun 6) + z1 := by
      funext t; simp only [z, z1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
      have h2 := MulMCFiniteLadder.z2_add_self (1 : ZMod 2)
      rcases z2_eq_zero_or_one γ with rfl | rfl
      · simp only [zero_mul, add_zero, zero_add, one_mul]
        rw [add_left_comm, h2, add_zero]
      · simp only [one_mul, h2, zero_mul, add_zero]; ring
    rw [h1, hz1_fac, boolToZ2_z2ToBool, boolToZ2_z2ToBool]
  have hmul_eq : (x₀ + g') * z = h := by
    funext t
    have ht := congrFun heq t
    simp only [z, h, g', S_q2, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply] at ht ⊢
    rw [mul_add, ht]
    have hg2 := MulMCFiniteLadder.z2_add_self (γ * (linForm (natToVec 6 l1N) t *
      (quadFunOfAlt (natToAltMat 6 (xorList basisS q2 0)) t + linForm (natToVec 6 l2N) t)))
    calc f t + γ * (linForm (natToVec 6 l1N) t * (quadFunOfAlt (natToAltMat 6 (xorList basisS q2 0)) t + linForm (natToVec 6 l2N) t)) +
          (x₀ t + linForm (natToVec 6 l1N) t * (quadFunOfAlt (natToAltMat 6 (xorList basisS q2 0)) t + linForm (natToVec 6 l2N) t)) * (γ * 1)
        = (f t + γ * x₀ t) +
          (γ * (linForm (natToVec 6 l1N) t * (quadFunOfAlt (natToAltMat 6 (xorList basisS q2 0)) t + linForm (natToVec 6 l2N) t)) +
           γ * (linForm (natToVec 6 l1N) t * (quadFunOfAlt (natToAltMat 6 (xorList basisS q2 0)) t + linForm (natToVec 6 l2N) t))) := by ring
      _ = f t + γ * x₀ t := by rw [hg2, add_zero]
  let idxC : ℕ := (if ca then 2 else 0) + (if cb then 1 else 0)
  have hidxC : idxC < 4 := by
    dsimp only [idxC]; generalize ca = ca'; generalize cb = cb'; cases ca' <;> cases cb' <;> decide
  let cw := cases[idxC]'(by omega)
  have hpair_mem : ((ca, cb), cw) ∈ [(false, false), (false, true), (true, false), (true, true)].zip cases := by
    refine List.mem_iff_getElem.mpr ⟨idxC, by simp [hcLen]; omega, ?_⟩
    have haux : ∀ (a b : Bool),
        ([(false, false), (false, true), (true, false), (true, true)].zip cases)[(if a then 2 else 0) + (if b then 1 else 0)]'(by
          rw [List.length_zip, hcLen]; cases a <;> cases b <;> decide) =
        ((a, b), cases[(if a then 2 else 0) + (if b then 1 else 0)]'(by rw [hcLen]; cases a <;> cases b <;> decide)) := by
      intro a b; cases a <;> cases b <;> simp
    exact haux ca cb
  have hcw := List.all_eq_true.mp hcAll ((ca, cb), cw) hpair_mem
  let gTT := linTT6 l1N false &&& (quadTT6 S_q2 ^^^ linTT6 l2N false)
  let zTT := ((1 <<< 64) - 1) ^^^ (linTT6 α ca &&& linTT6 β cb)
  have hz_tt : ∀ x : Fin 64, z (vec6OfNat x.val) = if zTT.testBit x.val then 1 else 0 := by
    intro x
    rw [hz_eq_fac]
    have hα := linTT6_spec α ca x
    have hβ := linTT6_spec β cb x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.one_apply, zTT, Nat.testBit_xor, Nat.testBit_and,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, x.isLt, decide_true]
    rw [show linForm (natToVec 6 α) (vec6OfNat x.val) + constFun (boolToZ2 ca) (vec6OfNat x.val) =
          (linForm (natToVec 6 α) + constFun (boolToZ2 ca) : F2Fun 6) (vec6OfNat x.val) from rfl, hα,
        show linForm (natToVec 6 β) (vec6OfNat x.val) + constFun (boolToZ2 cb) (vec6OfNat x.val) =
          (linForm (natToVec 6 β) + constFun (boolToZ2 cb) : F2Fun 6) (vec6OfNat x.val) from rfl, hβ]
    generalize (linTT6 α ca).testBit x.val = b1
    generalize (linTT6 β cb).testBit x.val = b2
    cases b1 <;> cases b2 <;> decide
  have hg_tt : ∀ x : Fin 64, g' (vec6OfNat x.val) = if gTT.testBit x.val then 1 else 0 := by
    intro x
    have hl1 := linTT6_spec l1N false x
    have hl2 := linTT6_spec l2N false x
    change linForm (natToVec 6 l1N) (vec6OfNat x.val) + (0 : ZMod 2) = _ at hl1
    change linForm (natToVec 6 l2N) (vec6OfNat x.val) + (0 : ZMod 2) = _ at hl2
    rw [add_zero] at hl1 hl2
    simp only [g', Pi.mul_apply, Pi.add_apply, hl1, hl2, quadTT6_spec, gTT, Nat.testBit_and, Nat.testBit_xor]
    generalize (linTT6 l1N false).testBit x.val = b1
    generalize (quadTT6 S_q2).testBit x.val = b2
    generalize (linTT6 l2N false).testBit x.val = b3
    cases b1 <;> cases b2 <;> cases b3 <;> decide
  have hgz_tt : ∀ x : Fin 64, (g' * z) (vec6OfNat x.val) = if (gTT &&& zTT).testBit x.val then 1 else 0 := by
    intro x
    simp only [Pi.mul_apply, hg_tt x, hz_tt x, Nat.testBit_and]
    generalize gTT.testBit x.val = b1; generalize zTT.testBit x.val = b2
    cases b1 <;> cases b2 <;> decide
  have horth_x0 : ∀ M,
      ((List.range 7).map affTT6).all (fun a => !popOdd64 (M &&& (a &&& zTT))) = true →
      ((qt.map fun m => xorList basisS m 0).map quadTT6).all (fun q => !popOdd64 (M &&& (q &&& zTT))) = true →
      innerTT6Z2 M (x₀ * z) = 0 := by
    intro M haffZ hqtZ
    rcases Submodule.mem_sup.mp hx₀ with ⟨ax, hax, qx, hqx, rfl⟩
    rw [add_mul, innerTT6Z2_add, innerTT6Z2_affine_mul_eq_zero hz_tt haffZ hax, zero_add]
    refine Submodule.span_induction (p := fun w _ => innerTT6Z2 M (w * z) = 0) ?_ ?_ ?_ ?_ hqx
    · rintro _ ⟨j, rfl⟩
      let S := (genQtP c qprime)[j.val]
      have hSmem : quadTT6 S ∈ ((qt.map fun m => xorList basisS m 0).map quadTT6) :=
        List.mem_map.mpr ⟨S, List.getElem_mem j.isLt, rfl⟩
      have h0 := List.all_eq_true.mp hqtZ (quadTT6 S) hSmem
      simp only [Bool.not_eq_true'] at h0
      rw [innerTT6Z2_eq_popOdd64 M (quadTT6 S &&& zTT) _ (fun x => by
        simp only [Pi.mul_apply, quadTT6_spec, hz_tt x, Nat.testBit_and]
        generalize (quadTT6 S).testBit x.val = b1; generalize zTT.testBit x.val = b2
        cases b1 <;> cases b2 <;> decide), h0]; rfl
    · simp [innerTT6Z2]
    · intro u v _ _ hu hv; rw [add_mul, innerTT6Z2_add, hu, hv, add_zero]
    · intro r u _ hu; rw [smul_mul_assoc, innerTT6Z2_smul, hu, mul_zero]
  unfold checkTT6Case at hcw
  dsimp only at hcw
  cases hcw_pat : cw with
  | incons M =>
      exfalso
      rw [hcw_pat] at hcw
      simp only [Bool.and_eq_true] at hcw
      rcases hcw with ⟨⟨⟨haffM, hbM⟩, horthM⟩, hgM⟩
      have hLHS : innerTT6Z2 M ((x₀ + g') * z) = 1 := by
        rw [add_mul, innerTT6Z2_add, horth_x0 M horthM.1 horthM.2, zero_add,
            innerTT6Z2_eq_popOdd64 M (gTT &&& zTT) (g' * z) hgz_tt, hgM]; rfl
      have hRHS : innerTT6Z2 M h = 0 := by
        rcases Submodule.mem_sup.mp hhA with ⟨ah, hah, qh, hqh, h_eq⟩
        rw [← h_eq, innerTT6Z2_add, innerTT6Z2_affine_eq_zero haffM hah, zero_add]
        refine Submodule.span_induction (p := fun w _ => innerTT6Z2 M w = 0) ?_ ?_ ?_ ?_ hqh
        · rintro _ ⟨j, rfl⟩
          have h0 := List.all_eq_true.mp hbM (quadTT6 basisS[j.val])
            (List.mem_map.mpr ⟨basisS[j.val], List.getElem_mem j.isLt, rfl⟩)
          simp only [Bool.not_eq_true'] at h0
          rw [innerTT6Z2_eq_popOdd64 M (quadTT6 basisS[j.val]) _ (quadTT6_spec _), h0]; rfl
        · simp [innerTT6Z2]
        · intro u v _ _ hu hv; rw [innerTT6Z2_add, hu, hv, add_zero]
        · intro r u _ hu; rw [innerTT6Z2_smul, hu, mul_zero]
      rw [hmul_eq] at hLHS
      rw [hRHS] at hLHS
      exact absurd hLHS (by decide)
  | dual Ms =>
      rw [hcw_pat] at hcw
      simp only [Bool.and_eq_true, beq_iff_eq] at hcw
      rcases hcw with ⟨hMsLen, hMsAll⟩
      apply hh_to_f
      obtain ⟨mh, hmh, ah, hah, hh_rep⟩ := (gen_mem_ambient_iff c hbLen h).mp hhA
      have hh_alt := gen_altMat_of_rep c hbAlt hah hh_rep
      have hqtIff := gen_qtrap_iff c qprime qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hmh hhA hh_alt
      rw [hqtIff.2.1]
      intro dj hdj
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hdj
      let M := Ms[j]'(by omega)
      have hpair : (qtDual[j], M) ∈ qtDual.zip Ms :=
        List.mem_iff_getElem.mpr ⟨j, by simp [hMsLen, hj], by simp [M]⟩
      have hM_ok := List.all_eq_true.mp hMsAll (qtDual[j], M) hpair
      simp only [Bool.and_eq_true] at hM_ok
      rcases hM_ok with ⟨⟨⟨haffM, hbM⟩, horthM⟩, hgM⟩
      simp only [Bool.not_eq_true'] at hgM
      have hLHS : innerTT6Z2 M h = 0 := by
        rw [← hmul_eq, add_mul, innerTT6Z2_add, horth_x0 M horthM.1 horthM.2, zero_add,
            innerTT6Z2_eq_popOdd64 M (gTT &&& zTT) (g' * z) hgz_tt, hgM]; rfl
      have hRHS : innerTT6Z2 M h = dotProduct (natToVec r1 qtDual[j]) (natToVec r1 mh) := by
        rw [hh_rep, innerTT6Z2_add, innerTT6Z2_affine_eq_zero haffM hah, add_zero,
            natToAltMat_xorList]
        have hqsum : quadFunOfAlt (∑ r : Fin basisS.length, (if mh.testBit r.val then (1 : ZMod 2) else 0) • natToAltMat 6 basisS[r.val]) =
            ∑ r : Fin basisS.length, (if mh.testBit r.val then (1 : ZMod 2) else 0) • quadFunOfAlt (natToAltMat 6 basisS[r.val]) := by
          have hadd_f : ∀ A B : Matrix (Fin 6) (Fin 6) (ZMod 2), quadFunOfAlt (A + B) = quadFunOfAlt A + quadFunOfAlt B := quadFunOfAlt_add
          have hsmul_f : ∀ (s : ZMod 2) (A : Matrix (Fin 6) (Fin 6) (ZMod 2)), quadFunOfAlt (s • A) = s • quadFunOfAlt A := by
            intro s A; rcases z2_eq_zero_or_one s with rfl | rfl
            · simp [quadFunOfAlt_zero]
            · simp
          have hsum_f : ∀ (s : Finset (Fin basisS.length)) (g : Fin basisS.length → Matrix (Fin 6) (Fin 6) (ZMod 2)),
              quadFunOfAlt (∑ r ∈ s, g r) = ∑ r ∈ s, quadFunOfAlt (g r) := by
            intro s g; induction s using Finset.induction_on with
            | empty => simp [quadFunOfAlt_zero]
            | insert a s ha ih => rw [Finset.sum_insert ha, hadd_f, ih, Finset.sum_insert ha]
          rw [hsum_f]
          refine Finset.sum_congr rfl fun r _ => hsmul_f _ _
        rw [hqsum, innerTT6Z2_sum]
        unfold dotProduct
        refine Finset.sum_equiv (finCongr hbLen) (fun _ => by simp) fun r _ => ?_
        rw [innerTT6Z2_smul, innerTT6Z2_eq_popOdd64 M (quadTT6 basisS[r.val]) _ (quadTT6_spec _)]
        have hr_mem : (r.val, quadTT6 basisS[r.val]) ∈ (List.range basisS.length).zip (basisS.map quadTT6) :=
          List.mem_iff_getElem.mpr ⟨r.val, by simp [r.isLt], by simp⟩
        have hr_eq := beq_iff_eq.mp (List.all_eq_true.mp hbM (r.val, quadTT6 basisS[r.val]) hr_mem)
        rw [hr_eq]
        simp only [natToVec, finCongr_apply, Fin.val_cast]; ring
      rw [hRHS, ← parityNat_and_eq_dotProduct] at hLHS
      cases hp : parityNat r1 (qtDual[j] &&& mh) false
      · rfl
      · rw [hp] at hLHS; exact absurd hLHS (by decide)

/-! ### 3.6 Generalized Cubic Profile Soundness (Tier 2, Tier 3 `.fixedL1`, Tier 4 `.splitL2 (.anf | .tt6)`) -/

private theorem gen_cubic_t2_typeF (c : GenProfileCert) (idx : Nat) (cp : GenCubicT2)
    (hd16 : c.d ≤ 16) (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hRk2Eq : rk2Closure (genAmbientSubspace c) = genQstarSpace c)
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
      spanTT (c.rk2Basis.map (·.1)) = (1 <<< (1 <<< c.r1)) - 1)
    (hQpLt : ∀ m ∈ cp.qprime, m < 2 ^ c.r1)
    (hDualEq : cp.qtDual.foldl (fun acc H => acc &&& (((1 <<< (1 <<< c.r1)) - 1) ^^^ xorList ((List.range c.r1).map (bitTT c.r1)) H 0))
        ((1 <<< (1 <<< c.r1)) - 1) = spanTT (c.rk2Basis.map (·.1) ++ cp.qprime))
    (hokTF : (let limD := 1 <<< c.d
      let rk2Masks := c.rk2Basis.map (·.1)
      let q2 := xorList rk2Masks idx 0
      let S_q2 := xorList c.basisS q2 0
      let qt := rk2Masks ++ cp.qprime
      cp.tfWits.length == (1 <<< qt.length) - 1 &&
      ((List.range cp.tfWits.length).zip cp.tfWits).all fun (k, tw) =>
        let qy := xorList qt (k + 1) 0
        let S_qy := xorList c.basisS qy 0
        match tw with
        | .deg4 wits => checkDeg4TFWits c.d c.basisS cp.qtDual S_qy wits
        | .hk α β sel ker pivs dual frees fcombs wits =>
            α < limD && β < limD &&
            S_qy == wedgePacked c.d α β &&
            sel.all (fun (side, tri) => (side == 0 || side == 1) && tripleOrdered (c.d - 1) tri) &&
            let S_a := hypRestrictAlt c.d S_q2 α
            let S_b := hypRestrictAlt c.d S_q2 β
            let rows := sel.map fun (side, tri) =>
              if side == 0 then hypD3RowOverL c.d α (d3RowPacked S_a tri)
              else hypD3RowOverL c.d β (d3RowPacked S_b tri)
            wits.length == dual.length &&
            (dual.zip wits).all (fun (E, w) => xorList rows w 0 == E) &&
            ker.all (fun v => v < limD && checkDeg3QLZero c.d S_q2 v) &&
            checkRrefDual c.d ker pivs dual frees fcombs) = true)
    {l1 l2 : Fin c.d → ZMod 2}
    (hg'_notP2 : linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) idx 0) 0)) + linForm l2) ∉ polySubspace c.d 2)
    (hdeg3 : ∃ a b e : Fin c.d, a.val < b.val ∧ b.val < e.val ∧
      anfCoeffAt ({a, b, e} : Finset (Fin c.d))
        (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) idx 0) 0)) * linForm l1) ≠ 0)
    {x₀ y₀ f : F2Fun c.d} {γ : ZMod 2}
    (hx₀ : x₀ ∈ genQtrapSpace c cp.qprime) (hy₀ : y₀ ∈ genQtrapSpace c cp.qprime)
    (hfA : f ∈ genAmbientSubspace c)
    (heq : (x₀ + linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) idx 0) 0)) + linForm l2)) * y₀ =
      f + γ • (linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) idx 0) 0)) + linForm l2))) :
    f ∈ genQtrapSpace c cp.qprime := by
  let qt := c.rk2Basis.map (·.1) ++ cp.qprime
  let q2 := xorList (c.rk2Basis.map (·.1)) idx 0
  let S_q2 := xorList c.basisS q2 0
  let g' : F2Fun c.d := linForm l1 * (quadFunOfAlt (natToAltMat c.d S_q2) + linForm l2)
  rcases gen_typeF_prep c cp.qprime hbLen hRk2Eq hg'_notP2 hx₀ hy₀ hfA heq with
    hfT | ⟨k, hk_lt, m_h, hm_h, a_h, a_z, ha_h, ha_z, hhA, hh_to_f, hh_rep, hz_rep, hprod0⟩
  · exact hfT
  · simp only [Bool.and_eq_true, beq_iff_eq] at hokTF
    rcases hokTF with ⟨hTFLen, hTFAll⟩
    have hk_tw : k < cp.tfWits.length := by omega
    let tw := cp.tfWits[k]'hk_tw
    have hpair : (k, tw) ∈ (List.range cp.tfWits.length).zip cp.tfWits :=
      List.mem_iff_getElem.mpr ⟨k, by simp [hk_tw], by simp [tw]⟩
    have htw_ok := List.all_eq_true.mp hTFAll (k, tw) hpair
    cases htw : tw with
    | deg4 wits =>
        rw [htw] at htw_ok
        have hh_alt := gen_altMat_of_rep c hbAlt ha_h hh_rep
        have hqtIff := gen_qtrap_iff c cp.qprime cp.qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hm_h hhA hh_alt
        exact hh_to_f (hqtIff.2.1.mpr (gen_typeF_deg4_kill c hbLen htw_ok ha_h ha_z hh_rep hz_rep hprod0))
    | hk α β sel ker pivs dual frees fcombs wits =>
        rw [htw] at htw_ok
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htw_ok
        rcases htw_ok with ⟨⟨⟨⟨hα_lt0, hβ_lt0⟩, hSw⟩, hSelOrd⟩, ⟨⟨⟨hWitsLen, hDualComb⟩, hKerZero⟩, hRref⟩⟩
        have hα_lt : α < 2 ^ c.d := by simpa [Nat.shiftLeft_eq] using hα_lt0
        have hβ_lt : β < 2 ^ c.d := by simpa [Nat.shiftLeft_eq] using hβ_lt0
        by_cases hm_qstar : (spanTT (c.rk2Basis.map (·.1))).testBit m_h = true
        · apply hh_to_f
          obtain ⟨j, hj_lt, hjm⟩ := (spanTT_testBit _ _).mp hm_qstar
          have hh_qs : f + γ • x₀ ∈ genQstarSpace c := by
            rw [genQstarSpace, gen_mem_quadSpan_iff]
            refine ⟨j, by simpa [genQstarP] using hj_lt, a_h, ha_h, ?_⟩
            rw [hh_rep, hjm, genQstarP, xorList_xorList_map]
            have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
            rw [hx0, Nat.zero_xor]
          exact gen_qstar_le_qtrap c cp.qprime hh_qs
        · have hmh_f : (spanTT (c.rk2Basis.map (·.1))).testBit m_h = false := Bool.eq_false_iff.mpr hm_qstar
          have hall_tb : ((1 <<< (1 <<< c.r1)) - 1).testBit m_h = true := by
            rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
            exact decide_eq_true (by simpa [Nat.shiftLeft_eq] using hm_h)
          have hcov_tb := congrArg (fun x => x.testBit m_h) hm4Cov
          rw [Nat.testBit_or, hmh_f, Bool.or_false, hall_tb] at hcov_tb
          have hexists_q : ∃ q ∈ c.m4, (pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q).testBit m_h = true := by
            have hfold : ∀ (l : List Nat) (acc : Nat),
                (l.foldl (fun a q => a ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) acc).testBit m_h = true →
                acc.testBit m_h = true ∨ ∃ q ∈ l, (pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q).testBit m_h = true := by
              intro l; induction l with
              | nil => intro acc h; exact Or.inl h
              | cons q qs ih =>
                  intro acc h; rw [List.foldl_cons] at h
                  rcases ih _ h with h1 | ⟨q', hq', ht⟩
                  · rw [Nat.testBit_or, Bool.or_eq_true] at h1
                    rcases h1 with ha | hb
                    · exact Or.inl ha
                    · exact Or.inr ⟨q, List.mem_cons_self .., hb⟩
                  · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq', ht⟩
            rcases hfold c.m4 0 hcov_tb with h0 | hq
            · simp at h0
            · exact hq
          rcases hexists_q with ⟨q, hqm, hqtb⟩
          have hqv := List.all_eq_true.mp hm4Valid q hqm
          have hpf := pf4TT_testBit hbLen hqv hm_h
          rw [hqtb] at hpf; simp only [↓reduceIte] at hpf
          have hpf4 : ∃ a b cc e : Fin c.d, pfaff4 (altMat (f + γ • x₀)) a b cc e ≠ 0 := by
            rw [← gen_altMat_of_rep c hbAlt ha_h hh_rep] at hpf
            exact ⟨_, _, _, _, hpf ▸ (by decide : (1 : ZMod 2) ≠ 0)⟩
          have hA_le_P2 : genAmbientSubspace c ≤ polySubspace c.d 2 := by
            apply sup_le
            · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
            · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
          have hzAlt : altMat (y₀ + (γ + 1) • (1 : F2Fun c.d)) = wedgeMat (natToVec c.d α) (natToVec c.d β) := by
            rw [hz_rep, altMat_add, altMat_eq_zero_of_affine ha_z, add_zero, hSw,
                natToAltMat_wedgePacked hd16 hα_lt hβ_lt, altMat_quadFunOfAlt (isAltMat_wedgeMat _ _)]
          -- If `α = 0` or `β = 0`, then `z` is affine and `h * z = 0` contradicts `hpf4` (`rk ≥ 4`)!
          have hαβ_pos : 0 < α ∧ 0 < β := by
            have hz_nz : altMat (y₀ + (γ + 1) • (1 : F2Fun c.d)) ≠ 0 := by
              intro h0
              have hz_aff : y₀ + (γ + 1) • (1 : F2Fun c.d) ∈ affineSubspace c.d := by
                have hzP2 := Submodule.add_mem _ (hA_le_P2 (gen_qtrap_le_ambient c cp.qprime hy₀))
                  (Submodule.smul_mem _ (γ + 1) (polySubspace_mono (by omega : 1 ≤ 2)
                    (polySubspace_one_eq_affineSubspace c.d ▸ one_mem_affineSubspace c.d)))
                obtain ⟨az', haz', heqz⟩ := eq_quadFunOfAlt_add_affine hzP2
                rw [h0, quadFunOfAlt_zero, zero_add] at heqz; exact heqz ▸ haz'
              have hnot_rk2 : ¬ HasAltRankLe 2 (altMat (f + γ • x₀)) := by
                intro hrk2; rcases hpf4 with ⟨a, b, cc, e, hne⟩
                have h4 := four_le_finrank_colSpace_of_pfaff4_ne_zero (altMat_isAltMat _) hne
                unfold HasAltRankLe at hrk2; omega
              by_cases hz0 : y₀ + (γ + 1) • (1 : F2Fun c.d) = 0
              · apply hg'_notP2
                have hy_eq : y₀ = (γ + 1) • (1 : F2Fun c.d) := by
                  calc y₀ = (y₀ + (γ + 1) • (1 : F2Fun c.d)) + (γ + 1) • (1 : F2Fun c.d) := by
                        rw [add_assoc, f2fun_add_self, add_zero]
                    _ = _ := by rw [hz0, zero_add]
                rcases z2_eq_zero_or_one γ with rfl | rfl
                · simp only [zero_add, one_smul] at hy_eq
                  rw [hy_eq, mul_one, zero_smul, add_zero] at heq
                  have hg_eq : g' = f + x₀ := by
                    calc g' = (x₀ + g') + x₀ := by rw [add_comm x₀ g', add_assoc, f2fun_add_self, add_zero]
                      _ = f + x₀ := by rw [heq]
                  change g' ∈ polySubspace c.d 2; rw [hg_eq]
                  exact hA_le_P2 (Submodule.add_mem _ hfA (gen_qtrap_le_ambient c cp.qprime hx₀))
                · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
                  rw [h11, zero_smul] at hy_eq; rw [hy_eq, mul_zero, one_smul] at heq
                  have hg_eq : g' = f := by
                    calc g' = (f + g') + f := by rw [add_comm f g', add_assoc, f2fun_add_self, add_zero]
                      _ = 0 + f := by rw [← heq]
                      _ = f := zero_add f
                  change g' ∈ polySubspace c.d 2; rw [hg_eq]
                  exact hA_le_P2 hfA
              · by_cases hz1 : y₀ + (γ + 1) • (1 : F2Fun c.d) = 1
                · have hh0 : f + γ • x₀ = 0 := by rw [← mul_one (f + γ • x₀), ← hz1, hprod0]
                  rcases hpf4 with ⟨a, b, cc, e, hne⟩
                  rw [hh0, altMat_eq_zero_of_affine (Submodule.zero_mem _)] at hne
                  simp [pfaff4] at hne
                · obtain ⟨q_aff, hq_aff, hh_fac⟩ := eq_mul_of_mul_eq_zero_quad (hA_le_P2 hhA) hz_aff hz0 hz1 hprod0
                  exact hnot_rk2 (hh_fac ▸ hasAltRankLe_aff_mul_aff (Submodule.add_mem _ hz_aff (one_mem_affineSubspace _)) hq_aff)
            refine ⟨?_, ?_⟩
            · by_contra h0; have hα0 : α = 0 := by omega
              apply hz_nz; rw [hzAlt, hα0, natToVec_zero]; ext i j; simp [wedgeMat]
            · by_contra h0; have hβ0 : β = 0 := by omega
              apply hz_nz; rw [hzAlt, hβ0, natToVec_zero]; ext i j; simp [wedgeMat]
          obtain ⟨⟨cα, hcα_p2⟩, ⟨cβ, hcβ_p2⟩⟩ :=
            gen_typeF_rk2_hyp (hA_le_P2 (gen_qtrap_le_ambient c cp.qprime hx₀))
              (hA_le_P2 (gen_qtrap_le_ambient c cp.qprime hy₀)) (hA_le_P2 hfA)
              γ heq hprod0 hpf4 hαβ_pos.1 hα_lt hαβ_pos.2 hβ_lt hzAlt
          have hpull_ql_p2 : ∀ (hH : ℕ) (hH_pos : 0 < hH) (hH_lt : hH < 2 ^ c.d) (γH : Bool),
              pullbackLin (hypEmbed c.d hH γH) g' ∈ polySubspace (c.d - 1) 2 →
              pullbackLin (hypEmbed c.d hH γH) (quadFunOfAlt (natToAltMat c.d S_q2)) *
                pullbackLin (hypEmbed c.d hH γH) (linForm l1) ∈ polySubspace (c.d - 1) 2 := by
            intro hH hH_pos hH_lt γH hgH
            have hlin12 : pullbackLin (hypEmbed c.d hH γH) (linForm l1 * linForm l2) ∈ polySubspace (c.d - 1) 2 :=
              pullbackLin_mem_polySubspace (hypEmbed_isAffineMap hH_pos hH_lt γH) (linForm_mul_linForm_mem_polySubspace_two l1 l2)
            have heqH : pullbackLin (hypEmbed c.d hH γH) (quadFunOfAlt (natToAltMat c.d S_q2)) *
                  pullbackLin (hypEmbed c.d hH γH) (linForm l1) =
                pullbackLin (hypEmbed c.d hH γH) g' + pullbackLin (hypEmbed c.d hH γH) (linForm l1 * linForm l2) := by
              funext t; simp only [pullbackLin_apply, g', Pi.add_apply, Pi.mul_apply]
              let x := hypEmbed c.d hH γH t
              have h2 := MulMCFiniteLadder.z2_add_self (linForm l1 x * linForm l2 x)
              calc quadFunOfAlt (natToAltMat c.d S_q2) x * linForm l1 x
                  = quadFunOfAlt (natToAltMat c.d S_q2) x * linForm l1 x + (linForm l1 x * linForm l2 x + linForm l1 x * linForm l2 x) := by
                      rw [h2, add_zero]
                _ = _ := by ring
            rw [heqH]; exact Submodule.add_mem _ hgH hlin12
          have hqla_p2 := hpull_ql_p2 α hαβ_pos.1 hα_lt cα hcα_p2
          have hqlb_p2 := hpull_ql_p2 β hαβ_pos.2 hβ_lt cβ hcβ_p2
          let S_a := hypRestrictAlt c.d S_q2 α
          let S_b := hypRestrictAlt c.d S_q2 β
          let rows := sel.map fun (side, tri) =>
            if side == 0 then hypD3RowOverL c.d α (d3RowPacked S_a tri)
            else hypD3RowOverL c.d β (d3RowPacked S_b tri)
          have hrows_zero : ∀ r ∈ rows, dotProduct (natToVec c.d r) l1 = 0 := by
            intro r hr
            rcases List.mem_map.mp hr with ⟨⟨side, tri⟩, hmem, rfl⟩
            have hord := List.all_eq_true.mp hSelOrd (side, tri) hmem
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hord
            rcases hord with ⟨hside, htri⟩
            rcases hside with rfl | rfl
            · simp only [beq_self_eq_true, ↓reduceIte]
              rw [hypD3RowOverL_dotProduct (by omega) hαβ_pos.1 hα_lt cα htri l1]
              exact gen_anfCoeffAt_triple_eq_zero htri hqla_p2
            · simp only [show ((1 : ℕ) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
              rw [hypD3RowOverL_dotProduct (by omega) hαβ_pos.2 hβ_lt cβ htri l1]
              exact gen_anfCoeffAt_triple_eq_zero htri hqlb_p2
          have hdual_zero : ∀ E ∈ dual, dotProduct (natToVec c.d E) l1 = 0 := by
            intro E hE
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hE
            let w := wits[i]'(by omega)
            have hpw : (dual[i], w) ∈ dual.zip wits :=
              List.mem_iff_getElem.mpr ⟨i, by simp [hWitsLen, hi], by simp [w]⟩
            have hEw : xorList rows w 0 = dual[i] := by
              simpa only [rows, beq_iff_eq] using List.all_eq_true.mp hDualComb (dual[i], w) hpw
            rw [← hEw]
            have hfold : ∀ (l : List Nat) (m acc : ℕ),
                (∀ x ∈ l, dotProduct (natToVec c.d x) l1 = 0) →
                dotProduct (natToVec c.d acc) l1 = 0 →
                dotProduct (natToVec c.d (xorList l m acc)) l1 = 0 := by
              intro l; induction l with
              | nil => intro m acc _ hacc; exact hacc
              | cons r rs ih =>
                  intro m acc hr hacc
                  simp only [xorList]
                  split_ifs
                  · exact hacc
                  · exact ih (m >>> 1) _ (fun x hx => hr x (List.mem_cons_of_mem _ hx))
                      (by rw [natToVec_xor, add_dotProduct, hacc, hr r (List.mem_cons_self ..), add_zero])
                  · exact ih (m >>> 1) _ (fun x hx => hr x (List.mem_cons_of_mem _ hx)) hacc
            exact hfold rows w 0 hrows_zero (by rw [natToVec_zero, zero_dotProduct])
          have hl1_mem := checkRrefDual_sound hRref hdual_zero
          exfalso
          rcases hdeg3 with ⟨a, b, e, hab, hbe, hne⟩
          apply hne
          refine Submodule.span_induction
            (p := fun v _ => anfCoeffAt ({a, b, e} : Finset (Fin c.d)) (quadFunOfAlt (natToAltMat c.d S_q2) * linForm v) = 0)
            ?_ ?_ ?_ ?_ hl1_mem
          · rintro _ ⟨i, rfl⟩
            have hvk := List.all_eq_true.mp hKerZero ker[i.val] (List.getElem_mem i.isLt)
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hvk
            exact checkDeg3QLZero_sound hd16 hvk.2 a b e hab hbe
          · simp [linForm_zero, mul_zero, map_zero]
          · intro u v _ _ hu hv
            have hlin : linForm (u + v) = linForm u + linForm v := by
              funext t; simp [linForm, add_mul, Finset.sum_add_distrib]
            rw [hlin, mul_add, map_add, hu, hv, add_zero]
          · intro r u _ hu
            have hlin : linForm (r • u) = r • linForm u := by
              funext t; simp [linForm, mul_assoc, ← Finset.mul_sum]
            rw [hlin]
            rcases z2_eq_zero_or_one r with rfl | rfl
            · simp [zero_smul, mul_zero, map_zero]
            · simpa using hu

private theorem gen_cubic_t2_sealed (c : GenProfileCert) (idx : Nat) (cp : GenCubicT2)
    (hd_pos : 0 < c.d) (hd8 : c.d ≤ 8) (hd16 : c.d ≤ 16) (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hBank : c.matBank.allValid c.d c.r1 c.basisS = true)
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hRk2Eq : rk2Closure (genAmbientSubspace c) = genQstarSpace c)
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
      spanTT (c.rk2Basis.map (·.1)) = (1 <<< (1 <<< c.r1)) - 1)
    (hchkCP : checkGenCubicT2 c (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1)))
      ((List.range c.r1).map (bitTT c.r1)) ((1 <<< (1 <<< c.r1)) - 1) idx cp = true)
    {l1 l2 : Fin c.d → ZMod 2}
    (hg'_notP2 : linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) idx 0) 0)) + linForm l2) ∉ polySubspace c.d 2)
    (hdeg3 : ∃ a b e : Fin c.d, a.val < b.val ∧ b.val < e.val ∧
      anfCoeffAt ({a, b, e} : Finset (Fin c.d))
        (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) idx 0) 0)) * linForm l1) ≠ 0) :
    let g' := linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) idx 0) 0)) + linForm l2)
    IsMulClosedIn (genAmbientSubspace c ⊔ Submodule.span (ZMod 2) {g'})
      (genQtrapSpace c cp.qprime ⊔ Submodule.span (ZMod 2) {g'}) ∧
    spanTT (c.rk2Basis.map (·.1) ++ cp.qprime) < (1 <<< (1 <<< c.r1)) - 1 ∧
    (∀ m ∈ cp.qprime, m < 2 ^ c.r1) ∧
    (cp.qtDual.foldl (fun acc H => acc &&& (((1 <<< (1 <<< c.r1)) - 1) ^^^ xorList ((List.range c.r1).map (bitTT c.r1)) H 0))
        ((1 <<< (1 <<< c.r1)) - 1) = spanTT (c.rk2Basis.map (·.1) ++ cp.qprime)) := by
  intro g'
  unfold checkGenCubicT2 at hchkCP
  dsimp only at hchkCP
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchkCP
  rcases hchkCP with ⟨⟨⟨⟨⟨⟨hokQt, hokTF⟩, hokSame⟩, hokB1⟩, hokB2P⟩, hokB2a⟩, hokB2b⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hokQt
  rcases hokQt with ⟨⟨⟨hQpLt_b, _⟩, hQtStrict⟩, hDualEq⟩
  have hQpLt : ∀ m ∈ cp.qprime, m < 2 ^ c.r1 := fun m hm => by
    have := List.all_eq_true.mp hQpLt_b m hm; simpa [Nat.shiftLeft_eq] using this
  have hA_le_P2 : genAmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  refine ⟨?_, hQtStrict, hQpLt, hDualEq⟩
  refine gen_mulClosed_of_typeF_typeL (gen_qtrap_le_ambient c cp.qprime)
    (le_trans (gen_qtrap_le_ambient c cp.qprime) hA_le_P2) hA_le_P2 le_sup_left
    (hRk2Eq ▸ gen_qstar_le_qtrap c cp.qprime) ?_ ?_
  · intro x₀ hx₀ y₀ hy₀ f hfA γ heq
    exact gen_cubic_t2_typeF c idx cp hd16 hbLen hbAlt hinj hRk2Lt hRk2Eq hm4Valid hm4Cov
      hQpLt hDualEq hokTF hg'_notP2 hdeg3 hx₀ hy₀ hfA heq
  · intro x₀ hx₀ y₀ hy₀ f hfA heq
    rcases gen_typeL_canon c cp.qprime hg'_notP2 hx₀ hy₀ hfA heq with
      ⟨qBIdx, hqB_pos, hqB_lt, lB, ly, f₂, hf₂A, hf₂_to_f, heq2⟩ |
      ⟨q3, q4, hq3_sp, hq4_sp, hq3_pos, hq34, hq4x, l3, l4, f₂, hf₂A, hf₂_to_f, heq2⟩
    · exact hf₂_to_f (gen_cubic_t2_typeL_L1 c idx cp hd_pos hd8 hd16 hbLen hbAlt hBank hinj hRk2Lt hRk2Eq
        hQpLt hDualEq hokSame hokB1 hqB_pos hqB_lt hdeg3 hf₂A heq2)
    · exact hf₂_to_f (gen_cubic_t2_typeL_L2 c idx cp hd_pos hd8 hd16 hbLen hbAlt hBank hinj hRk2Lt
        hQpLt hDualEq hokB2P hokB2a hokB2b hq3_sp hq4_sp hq3_pos hq34 hq4x hdeg3 hf₂A heq2)

/-! #### 3.6.2 Tier-3 `.fixedL1` & Tier-4 `.splitL2 (.anf | .tt6)` Soundness -/

private theorem checkFixedL1TF_sound (c : GenProfileCert) (qprime qtDual : List Nat)
    (hd16 : c.d ≤ 16) (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hRk2Eq : rk2Closure (genAmbientSubspace c) = genQstarSpace c)
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
      spanTT (c.rk2Basis.map (·.1)) = (1 <<< (1 <<< c.r1)) - 1)
    (hQpLt : ∀ m ∈ qprime, m < 2 ^ c.r1)
    (hDualEq : qtDual.foldl (fun acc H => acc &&& (((1 <<< (1 <<< c.r1)) - 1) ^^^ xorList ((List.range c.r1).map (bitTT c.r1)) H 0))
        ((1 <<< (1 <<< c.r1)) - 1) = spanTT (c.rk2Basis.map (·.1) ++ qprime))
    {q2 l1N : ℕ} {tfWits : List FixedL1TFWit}
    (hokTF : checkFixedL1TF c.d c.basisS (c.rk2Basis.map (·.1) ++ qprime) qtDual (xorList c.basisS q2 0) l1N tfWits = true)
    {l2 : Fin c.d → ZMod 2}
    (hg'_notP2 : linForm (natToVec c.d l1N) * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) + linForm l2) ∉ polySubspace c.d 2)
    {x₀ y₀ f : F2Fun c.d} {γ : ZMod 2}
    (hx₀ : x₀ ∈ genQtrapSpace c qprime) (hy₀ : y₀ ∈ genQtrapSpace c qprime)
    (hfA : f ∈ genAmbientSubspace c)
    (heq : (x₀ + linForm (natToVec c.d l1N) * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) + linForm l2)) * y₀ =
      f + γ • (linForm (natToVec c.d l1N) * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) + linForm l2))) :
    f ∈ genQtrapSpace c qprime := by
  let qt := c.rk2Basis.map (·.1) ++ qprime
  let S_q2 := xorList c.basisS q2 0
  let g' : F2Fun c.d := linForm (natToVec c.d l1N) * (quadFunOfAlt (natToAltMat c.d S_q2) + linForm l2)
  rcases gen_typeF_prep c qprime hbLen hRk2Eq hg'_notP2 hx₀ hy₀ hfA heq with
    hfT | ⟨k, hk_lt, m_h, hm_h, a_h, a_z, ha_h, ha_z, hhA, hh_to_f, hh_rep, hz_rep, hprod0⟩
  · exact hfT
  · unfold checkFixedL1TF at hokTF
    simp only [Bool.and_eq_true, beq_iff_eq] at hokTF
    rcases hokTF with ⟨hTFLen, hTFAll⟩
    have hk_tw : k < tfWits.length := by omega
    let tw := tfWits[k]'hk_tw
    have hpair : (k, tw) ∈ (List.range tfWits.length).zip tfWits :=
      List.mem_iff_getElem.mpr ⟨k, by simp [hk_tw], by simp [tw]⟩
    have htw_ok := List.all_eq_true.mp hTFAll (k, tw) hpair
    cases htw : tw with
    | deg4 wits =>
        rw [htw] at htw_ok
        have hh_alt := gen_altMat_of_rep c hbAlt ha_h hh_rep
        have hqtIff := gen_qtrap_iff c qprime qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hm_h hhA hh_alt
        exact hh_to_f (hqtIff.2.1.mpr (gen_typeF_deg4_kill c hbLen htw_ok ha_h ha_z hh_rep hz_rep hprod0))
    | hkL1 α β side tri =>
        rw [htw] at htw_ok
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at htw_ok
        rcases htw_ok with ⟨⟨⟨⟨⟨hα_lt0, hβ_lt0⟩, hSw⟩, hside⟩, htri⟩, hpar⟩
        have hα_lt : α < 2 ^ c.d := by simpa [Nat.shiftLeft_eq] using hα_lt0
        have hβ_lt : β < 2 ^ c.d := by simpa [Nat.shiftLeft_eq] using hβ_lt0
        by_cases hm_qstar : (spanTT (c.rk2Basis.map (·.1))).testBit m_h = true
        · apply hh_to_f
          obtain ⟨j, hj_lt, hjm⟩ := (spanTT_testBit _ _).mp hm_qstar
          have hh_qs : f + γ • x₀ ∈ genQstarSpace c := by
            rw [genQstarSpace, gen_mem_quadSpan_iff]
            refine ⟨j, by simpa [genQstarP] using hj_lt, a_h, ha_h, ?_⟩
            rw [hh_rep, hjm, genQstarP, xorList_xorList_map]
            have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
            rw [hx0, Nat.zero_xor]
          exact gen_qstar_le_qtrap c qprime hh_qs
        · have hmh_f : (spanTT (c.rk2Basis.map (·.1))).testBit m_h = false := Bool.eq_false_iff.mpr hm_qstar
          have hall_tb : ((1 <<< (1 <<< c.r1)) - 1).testBit m_h = true := by
            rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
            exact decide_eq_true (by simpa [Nat.shiftLeft_eq] using hm_h)
          have hcov_tb := congrArg (fun x => x.testBit m_h) hm4Cov
          rw [Nat.testBit_or, hmh_f, Bool.or_false, hall_tb] at hcov_tb
          have hexists_q : ∃ q ∈ c.m4, (pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q).testBit m_h = true := by
            have hfold : ∀ (l : List Nat) (acc : Nat),
                (l.foldl (fun a q => a ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) acc).testBit m_h = true →
                acc.testBit m_h = true ∨ ∃ q ∈ l, (pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q).testBit m_h = true := by
              intro l; induction l with
              | nil => intro acc h; exact Or.inl h
              | cons q qs ih =>
                  intro acc h; rw [List.foldl_cons] at h
                  rcases ih _ h with h1 | ⟨q', hq', ht⟩
                  · rw [Nat.testBit_or, Bool.or_eq_true] at h1
                    rcases h1 with ha | hb
                    · exact Or.inl ha
                    · exact Or.inr ⟨q, List.mem_cons_self .., hb⟩
                  · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq', ht⟩
            rcases hfold c.m4 0 hcov_tb with h0 | hq
            · simp at h0
            · exact hq
          rcases hexists_q with ⟨q, hqm, hqtb⟩
          have hqv := List.all_eq_true.mp hm4Valid q hqm
          have hpf := pf4TT_testBit hbLen hqv hm_h
          rw [hqtb] at hpf; simp only [↓reduceIte] at hpf
          have hpf4 : ∃ a b cc e : Fin c.d, pfaff4 (altMat (f + γ • x₀)) a b cc e ≠ 0 := by
            rw [← gen_altMat_of_rep c hbAlt ha_h hh_rep] at hpf
            exact ⟨_, _, _, _, hpf ▸ (by decide : (1 : ZMod 2) ≠ 0)⟩
          have hA_le_P2 : genAmbientSubspace c ≤ polySubspace c.d 2 := by
            apply sup_le
            · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
            · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
          have hzAlt : altMat (y₀ + (γ + 1) • (1 : F2Fun c.d)) = wedgeMat (natToVec c.d α) (natToVec c.d β) := by
            rw [hz_rep, altMat_add, altMat_eq_zero_of_affine ha_z, add_zero, hSw,
                natToAltMat_wedgePacked hd16 hα_lt hβ_lt, altMat_quadFunOfAlt (isAltMat_wedgeMat _ _)]
          have hαβ_pos : 0 < α ∧ 0 < β := by
            have hz_nz : altMat (y₀ + (γ + 1) • (1 : F2Fun c.d)) ≠ 0 := by
              intro h0
              have hz_aff : y₀ + (γ + 1) • (1 : F2Fun c.d) ∈ affineSubspace c.d := by
                have hzP2 := Submodule.add_mem _ (hA_le_P2 (gen_qtrap_le_ambient c qprime hy₀))
                  (Submodule.smul_mem _ (γ + 1) (polySubspace_mono (by omega : 1 ≤ 2)
                    (polySubspace_one_eq_affineSubspace c.d ▸ one_mem_affineSubspace c.d)))
                obtain ⟨az', haz', heqz⟩ := eq_quadFunOfAlt_add_affine hzP2
                rw [h0, quadFunOfAlt_zero, zero_add] at heqz; exact heqz ▸ haz'
              have hnot_rk2 : ¬ HasAltRankLe 2 (altMat (f + γ • x₀)) := by
                intro hrk2; rcases hpf4 with ⟨a, b, cc, e, hne⟩
                have h4 := four_le_finrank_colSpace_of_pfaff4_ne_zero (altMat_isAltMat _) hne
                unfold HasAltRankLe at hrk2; omega
              by_cases hz0 : y₀ + (γ + 1) • (1 : F2Fun c.d) = 0
              · apply hg'_notP2
                have hy_eq : y₀ = (γ + 1) • (1 : F2Fun c.d) := by
                  calc y₀ = (y₀ + (γ + 1) • (1 : F2Fun c.d)) + (γ + 1) • (1 : F2Fun c.d) := by
                        rw [add_assoc, f2fun_add_self, add_zero]
                    _ = _ := by rw [hz0, zero_add]
                rcases z2_eq_zero_or_one γ with rfl | rfl
                · simp only [zero_add, one_smul] at hy_eq; rw [hy_eq, mul_one, zero_smul, add_zero] at heq
                  have hg_eq : g' = f + x₀ := by
                    calc g' = (x₀ + g') + x₀ := by rw [add_comm x₀ g', add_assoc, f2fun_add_self, add_zero]
                      _ = f + x₀ := by rw [heq]
                  change g' ∈ polySubspace c.d 2; rw [hg_eq]
                  exact hA_le_P2 (Submodule.add_mem _ hfA (gen_qtrap_le_ambient c qprime hx₀))
                · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
                  rw [h11, zero_smul] at hy_eq; rw [hy_eq, mul_zero, one_smul] at heq
                  have hg_eq : g' = f := by
                    calc g' = (f + g') + f := by rw [add_comm f g', add_assoc, f2fun_add_self, add_zero]
                      _ = 0 + f := by rw [← heq]
                      _ = f := zero_add f
                  change g' ∈ polySubspace c.d 2; rw [hg_eq]
                  exact hA_le_P2 hfA
              · by_cases hz1 : y₀ + (γ + 1) • (1 : F2Fun c.d) = 1
                · have hh0 : f + γ • x₀ = 0 := by rw [← mul_one (f + γ • x₀), ← hz1, hprod0]
                  rcases hpf4 with ⟨a, b, cc, e, hne⟩
                  rw [hh0, altMat_eq_zero_of_affine (Submodule.zero_mem _)] at hne
                  simp [pfaff4] at hne
                · obtain ⟨q_aff, hq_aff, hh_fac⟩ := eq_mul_of_mul_eq_zero_quad (hA_le_P2 hhA) hz_aff hz0 hz1 hprod0
                  exact hnot_rk2 (hh_fac ▸ hasAltRankLe_aff_mul_aff (Submodule.add_mem _ hz_aff (one_mem_affineSubspace _)) hq_aff)
            refine ⟨?_, ?_⟩
            · by_contra h0; have hα0 : α = 0 := by omega
              apply hz_nz; rw [hzAlt, hα0, natToVec_zero]; ext i j; simp [wedgeMat]
            · by_contra h0; have hβ0 : β = 0 := by omega
              apply hz_nz; rw [hzAlt, hβ0, natToVec_zero]; ext i j; simp [wedgeMat]
          obtain ⟨⟨cα, hcα_p2⟩, ⟨cβ, hcβ_p2⟩⟩ :=
            gen_typeF_rk2_hyp (hA_le_P2 (gen_qtrap_le_ambient c qprime hx₀))
              (hA_le_P2 (gen_qtrap_le_ambient c qprime hy₀)) (hA_le_P2 hfA)
              γ heq hprod0 hpf4 hαβ_pos.1 hα_lt hαβ_pos.2 hβ_lt hzAlt
          exfalso
          have hkill_side : ∀ (hH : ℕ) (hH_pos : 0 < hH) (hH_lt : hH < 2 ^ c.d) (γH : Bool),
              pullbackLin (hypEmbed c.d hH γH) g' ∈ polySubspace (c.d - 1) 2 →
              parityNat c.d (hypD3RowOverL c.d hH (d3RowPacked (hypRestrictAlt c.d S_q2 hH) tri) &&& l1N) false = true →
              False := by
            intro hH hH_pos hH_lt γH hgH hp
            have hlin12 : pullbackLin (hypEmbed c.d hH γH) (linForm (natToVec c.d l1N) * linForm l2) ∈ polySubspace (c.d - 1) 2 :=
              pullbackLin_mem_polySubspace (hypEmbed_isAffineMap hH_pos hH_lt γH) (linForm_mul_linForm_mem_polySubspace_two _ l2)
            have hql_p2 : pullbackLin (hypEmbed c.d hH γH) (quadFunOfAlt (natToAltMat c.d S_q2)) *
                  pullbackLin (hypEmbed c.d hH γH) (linForm (natToVec c.d l1N)) ∈ polySubspace (c.d - 1) 2 := by
              have heqH : pullbackLin (hypEmbed c.d hH γH) (quadFunOfAlt (natToAltMat c.d S_q2)) *
                    pullbackLin (hypEmbed c.d hH γH) (linForm (natToVec c.d l1N)) =
                  pullbackLin (hypEmbed c.d hH γH) g' + pullbackLin (hypEmbed c.d hH γH) (linForm (natToVec c.d l1N) * linForm l2) := by
                funext t; simp only [pullbackLin_apply, g', Pi.add_apply, Pi.mul_apply]
                let x := hypEmbed c.d hH γH t
                have h2 := MulMCFiniteLadder.z2_add_self (linForm (natToVec c.d l1N) x * linForm l2 x)
                calc quadFunOfAlt (natToAltMat c.d S_q2) x * linForm (natToVec c.d l1N) x
                    = quadFunOfAlt (natToAltMat c.d S_q2) x * linForm (natToVec c.d l1N) x +
                      (linForm (natToVec c.d l1N) x * linForm l2 x + linForm (natToVec c.d l1N) x * linForm l2 x) := by
                        rw [h2, add_zero]
                  _ = _ := by ring
              rw [heqH]; exact Submodule.add_mem _ hgH hlin12
            have hdp0 : dotProduct (natToVec c.d (hypD3RowOverL c.d hH (d3RowPacked (hypRestrictAlt c.d S_q2 hH) tri))) (natToVec c.d l1N) = 0 := by
              rw [hypD3RowOverL_dotProduct (by omega) hH_pos hH_lt γH htri]
              exact gen_anfCoeffAt_triple_eq_zero htri hql_p2
            rw [← parityNat_and_eq_dotProduct, hp] at hdp0
            exact absurd hdp0 (by decide)
          rcases hside with rfl | rfl
          · simp only [↓reduceIte] at hpar
            exact hkill_side α hαβ_pos.1 hα_lt cα hcα_p2 hpar
          · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hpar
            exact hkill_side β hαβ_pos.2 hβ_lt cβ hcβ_p2 hpar

private theorem checkFixedL1TypeL_sound (c : GenProfileCert) (qprime qtDual : List Nat)
    (hd_pos : 0 < c.d) (hd8 : c.d ≤ 8) (hd16 : c.d ≤ 16) (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hBank : c.matBank.allValid c.d c.r1 c.basisS = true)
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hRk2Eq : rk2Closure (genAmbientSubspace c) = genQstarSpace c)
    (hQpLt : ∀ m ∈ qprime, m < 2 ^ c.r1)
    (hDualEq : qtDual.foldl (fun acc H => acc &&& (((1 <<< (1 <<< c.r1)) - 1) ^^^ xorList ((List.range c.r1).map (bitTT c.r1)) H 0))
        ((1 <<< (1 <<< c.r1)) - 1) = spanTT (c.rk2Basis.map (·.1) ++ qprime))
    {q2 l1N : ℕ} (_hl1_lt : l1N < 2 ^ c.d)
    {l2 : Fin c.d → ZMod 2} {d2_g : ℕ} {extraW : List Nat}
    {b1Wits : List FixedL1B1} {quadsNz : List Nat} {b2Wits : List FixedL1B2}
    (hd2_eq : altMat (linForm (natToVec c.d l1N) * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) + linForm l2)) =
      natToAltMat c.d d2_g + ∑ i : Fin extraW.length, wedgeMat (natToVec c.d extraW[i.val]) (fun j => l2 j))
    (hokTL : checkFixedL1TypeL c.d c.r1 c.basisS c.matBank (c.rk2Basis.map (·.1) ++ qprime) qtDual
      q2 (xorList c.basisS q2 0) l1N d2_g extraW b1Wits quadsNz b2Wits = true)
    (hg'_notP2 : linForm (natToVec c.d l1N) * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) + linForm l2) ∉ polySubspace c.d 2)
    {x₀ y₀ f : F2Fun c.d}
    (hx₀ : x₀ ∈ genQtrapSpace c qprime) (hy₀ : y₀ ∈ genQtrapSpace c qprime)
    (hfA : f ∈ genAmbientSubspace c)
    (heq : x₀ * y₀ = f + linForm (natToVec c.d l1N) * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) + linForm l2)) :
    f ∈ genQtrapSpace c qprime := by
  let qt := c.rk2Basis.map (·.1) ++ qprime
  let S_q2 := xorList c.basisS q2 0
  let g' : F2Fun c.d := linForm (natToVec c.d l1N) * (quadFunOfAlt (natToAltMat c.d S_q2) + linForm l2)
  have hA_le_P2 : genAmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  unfold checkFixedL1TypeL at hokTL
  dsimp only at hokTL
  rw [Bool.and_eq_true, Bool.and_eq_true] at hokTL
  rcases hokTL with ⟨⟨hokB1, hokB2P⟩, hokB2⟩
  rcases gen_typeL_canon c qprime hg'_notP2 hx₀ hy₀ hfA heq with
    ⟨qBIdx, hqB_pos, hqB_lt, lB, ly, f₂, hf₂A, hf₂_to_f, heq2⟩ |
    ⟨q3, q4, hq3_sp, hq4_sp, hq3_pos, hq34, hq4x, l3, l4, f₂, hf₂A, hf₂_to_f, heq2⟩
  · -- Branch 1: `linForm lB * (qB + linForm ly) = f₂ + g'`
    apply hf₂_to_f
    simp only [Bool.and_eq_true] at hokB1
    rcases hokB1 with ⟨hB1Cov, hB1All⟩
    let qB := xorList qt qBIdx 0
    let S_qB := xorList c.basisS qB 0
    have hcov := List.all_eq_true.mp hB1Cov (qBIdx - 1) (List.mem_range.mpr (by
      simp only [Nat.shiftLeft_eq, Nat.one_mul]; omega))
    simp only [List.any_eq_true] at hcov
    rcases hcov with ⟨e, he_mem, he_idx⟩
    have he_ok := List.all_eq_true.mp hB1All e he_mem
    have hdeg3_eq : ∀ tri, tripleOrdered c.d tri = true →
        dotProduct (natToVec ([S_qB].length * c.d) (packD3Row c.d [S_qB] tri))
          (fun idx : Fin ([S_qB].length * c.d) => lB ⟨idx.val % c.d, Nat.mod_lt _ hd_pos⟩) =
          if parityNat c.d (d3RowPacked S_q2 tri &&& l1N) false then 1 else 0 := by
      intro tri htri
      have hdp := packD3Row_dotProduct (Ss := [S_qB]) htri (fun _ => lB)
      have hvec : (fun idx : Fin ([S_qB].length * c.d) =>
          (fun _ : Fin ([S_qB].length) => lB) ⟨idx.val / c.d, Nat.div_lt_of_lt_mul (mul_comm _ c.d ▸ idx.isLt)⟩
            ⟨idx.val % c.d, Nat.mod_lt _ hd_pos⟩) =
          (fun idx : Fin ([S_qB].length * c.d) => lB ⟨idx.val % c.d, Nat.mod_lt _ hd_pos⟩) := rfl
      rw [hvec] at hdp
      rw [hdp]
      change (∑ j : Fin 1, dotProduct (natToVec c.d (d3RowPacked ([S_qB][j.val]) tri)) ((fun _ => lB) j)) = _
      rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, List.getElem_cons_zero, d3RowPacked_dotProduct htri, parityNat_and_eq_dotProduct]
      have hdiff_p2 : quadFunOfAlt (natToAltMat c.d S_qB) * linForm lB +
          quadFunOfAlt (natToAltMat c.d S_q2) * linForm (natToVec c.d l1N) ∈ polySubspace c.d 2 := by
        have h1 : quadFunOfAlt (natToAltMat c.d S_qB) * linForm lB +
            quadFunOfAlt (natToAltMat c.d S_q2) * linForm (natToVec c.d l1N) =
            f₂ + linForm lB * linForm ly + linForm (natToVec c.d l1N) * linForm l2 := by
          funext t
          have ht := congrFun heq2 t
          simp only [S_qB, qB, S_q2, Pi.add_apply, Pi.mul_apply] at ht ⊢
          have h2a := MulMCFiniteLadder.z2_add_self (linForm lB t * linForm ly t)
          have h2b := MulMCFiniteLadder.z2_add_self (linForm (natToVec c.d l1N) t * linForm l2 t)
          have h2c := MulMCFiniteLadder.z2_add_self (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) t * linForm (natToVec c.d l1N) t)
          calc quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList qt qBIdx 0) 0)) t * linForm lB t +
                quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) t * linForm (natToVec c.d l1N) t
              = (linForm lB t * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList qt qBIdx 0) 0)) t + linForm ly t) +
                 linForm lB t * linForm ly t) +
                quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) t * linForm (natToVec c.d l1N) t := by
                  calc _ = _ + (linForm lB t * linForm ly t + linForm lB t * linForm ly t) := by rw [h2a, add_zero]
                    _ = _ := by ring
            _ = (f₂ t + linForm (natToVec c.d l1N) t * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) t + linForm l2 t)) +
                linForm lB t * linForm ly t +
                quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) t * linForm (natToVec c.d l1N) t := by rw [ht]
            _ = (f₂ t + linForm lB t * linForm ly t + linForm (natToVec c.d l1N) t * linForm l2 t) +
                (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) t * linForm (natToVec c.d l1N) t +
                 quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) t * linForm (natToVec c.d l1N) t) := by ring
            _ = _ := by rw [h2c, add_zero]
        rw [h1]
        exact Submodule.add_mem _ (Submodule.add_mem _ (hA_le_P2 hf₂A)
          (linForm_mul_linForm_mem_polySubspace_two _ _)) (linForm_mul_linForm_mem_polySubspace_two _ _)
      have hz := gen_anfCoeffAt_triple_eq_zero htri hdiff_p2
      rw [map_add] at hz
      have hsolve : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
      exact hsolve _ _ hz
    cases he_pat : e with
    | incons i tris =>
        rw [he_pat] at he_idx he_ok
        have hi : i = qBIdx := by have := beq_iff_eq.mp he_idx; omega
        subst i
        exact absurd (checkD3Incons_sound he_ok hdeg3_eq) id
    | sols i part tris ker pivs dual frees fcombs wits solWits =>
        rw [he_pat] at he_idx he_ok
        have hi : i = qBIdx := by have := beq_iff_eq.mp he_idx; omega
        subst i
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he_ok
        rcases he_ok with ⟨⟨⟨⟨hPartLt, hPart⟩, hHom⟩, hSolCov⟩, hSolAll⟩
        obtain ⟨offIdx, hoffIdx, hv_eq⟩ := checkD3AffRref_sound hPart hHom (fun tri htri _ => hdeg3_eq tri htri)
        let off := xorList ker offIdx 0
        let lBN := part ^^^ off
        have hlB_eq : lB = natToVec c.d (lBN &&& ((1 <<< c.d) - 1)) := by
          simpa using block_extract_of_eq_natToVec hd_pos (fun _ : Fin 1 => lB) hv_eq ⟨0, by simp⟩
        have hlBN_lt : lBN < 2 ^ c.d := by
          have hpart_lt : part < 2 ^ c.d := by simpa [Nat.shiftLeft_eq] using hPartLt
          have hkr : ∀ x ∈ ker, x < 2 ^ (1 * c.d) := by
            unfold checkD3HomRref at hHom
            simp only [Bool.and_eq_true] at hHom
            intro x hx
            have := List.all_eq_true.mp hHom.1.2 x hx
            simpa [Nat.shiftLeft_eq] using this
          have hoff_lt : off < 2 ^ c.d :=
            xorList_lt_two_pow ker offIdx 0 (fun x hx => by simpa using hkr x hx) (Nat.two_pow_pos c.d)
          exact Nat.xor_lt_two_pow hpart_lt hoff_lt
        have hlB_eq' : lB = natToVec c.d lBN := by
          rw [hlB_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlBN_lt]
        have hhit := List.all_eq_true.mp hSolCov off (xorList_mem_spanList ker hoffIdx)
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hhit
        rcases hhit with ⟨hqB_eq, hlB_eq1⟩ | ⟨⟨sol', wit⟩, hw_mem, hsol_eq⟩
        · -- `qB = q2 ∧ lB = l1`: `f₂ = linForm l1 * linForm (ly + l2)` has rank ≤ 2, so `f₂ ∈ Q* ≤ Q_trap`!
          have hf₂_eq : f₂ = linForm (natToVec c.d l1N) * linForm (ly + l2) := by
            have hlin : linForm (ly + l2) = linForm ly + linForm l2 := by
              funext t; simp [linForm, add_mul, Finset.sum_add_distrib]
            funext t
            have ht := congrFun heq2 t
            simp only [Pi.add_apply, Pi.mul_apply, hlin] at ht ⊢
            have hlBN_eq1 : lBN = l1N := hlB_eq1
            rw [hlB_eq', hlBN_eq1] at ht
            have hqeq : xorList qt qBIdx 0 = q2 := hqB_eq
            rw [hqeq] at ht
            have h2a := MulMCFiniteLadder.z2_add_self (linForm (natToVec c.d l1N) t *
              (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) t + linForm l2 t))
            calc f₂ t = (f₂ t + linForm (natToVec c.d l1N) t *
                  (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) t + linForm l2 t)) +
                  linForm (natToVec c.d l1N) t *
                  (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) t + linForm l2 t) := by
                    rw [add_assoc, h2a, add_zero]
              _ = linForm (natToVec c.d l1N) t * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) t + linForm ly t) +
                  linForm (natToVec c.d l1N) t * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) t + linForm l2 t) := by
                    rw [← ht]
              _ = (linForm (natToVec c.d l1N) t * quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) t +
                   linForm (natToVec c.d l1N) t * quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) t) +
                  linForm (natToVec c.d l1N) t * (linForm ly t + linForm l2 t) := by ring
              _ = _ := by rw [MulMCFiniteLadder.z2_add_self, zero_add]
          have hf₂_rk2 : f₂ ∈ rk2Closure (genAmbientSubspace c) :=
            Submodule.mem_sup_right (Submodule.subset_span
              ⟨hf₂A, linForm (natToVec c.d l1N), linForm (ly + l2),
                linForm_mem_affineSubspace _, linForm_mem_affineSubspace _, hf₂_eq⟩)
          exact gen_qstar_le_qtrap c qprime (hRk2Eq ▸ hf₂_rk2)
        · dsimp only at hsol_eq; rw [hsol_eq] at hw_mem
          have hw_ok := List.all_eq_true.mp hSolAll (lBN, wit) hw_mem
          obtain ⟨mf₂, hmf₂, af₂, haf₂, hf₂_rep⟩ := (gen_mem_ambient_iff c hbLen f₂).mp hf₂A
          have hf₂_alt := gen_altMat_of_rep c hbAlt haf₂ hf₂_rep
          have hqtIff := gen_qtrap_iff c qprime qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hmf₂ hf₂A hf₂_alt
          let wVecs : Fin (extraW ++ [lBN]).length → Fin c.d → ZMod 2 :=
            fun j => if j.val < extraW.length then l2 else ly
          have halt_eq : natToAltMat c.d (xorList c.basisS mf₂ 0) =
              natToAltMat c.d (d2_g ^^^ d2QuadMulLinSWAR c.d S_qB lBN) +
              ∑ i : Fin (extraW ++ [lBN]).length,
                wedgeMat (natToVec c.d (extraW ++ [lBN])[i.val]) (wVecs i) := by
            have hf₂_eq : f₂ = linForm lB * (quadFunOfAlt (natToAltMat c.d S_qB) + linForm ly) + g' := by
              rw [heq2, add_assoc, f2fun_add_self, add_zero]
            have haB : altMat (linForm lB * (quadFunOfAlt (natToAltMat c.d S_qB) + linForm ly)) =
                natToAltMat c.d (d2QuadMulLinSWAR c.d S_qB lBN) + wedgeMat (natToVec c.d lBN) ly := by
              rw [natToAltMat_d2QuadMulLinSWAR hd8, mul_add, altMat_add, mul_comm (linForm lB), hlB_eq',
                  altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt qB),
                  altMat_linForm_mul_linForm]
            have hsum_app : (∑ i : Fin (extraW ++ [lBN]).length,
                  wedgeMat (natToVec c.d (extraW ++ [lBN])[i.val]) (wVecs i)) =
                (∑ i : Fin extraW.length, wedgeMat (natToVec c.d extraW[i.val]) l2) +
                wedgeMat (natToVec c.d lBN) ly := by
              have hlen : (extraW ++ [lBN]).length = extraW.length + 1 := by simp
              have h1 : (∑ i : Fin (extraW ++ [lBN]).length,
                    wedgeMat (natToVec c.d (extraW ++ [lBN])[i.val]) (wVecs i)) =
                  ∑ j : Fin (extraW.length + 1),
                    wedgeMat (natToVec c.d ((extraW ++ [lBN])[j.val]'(by omega))) (if j.val < extraW.length then l2 else ly) :=
                Finset.sum_equiv (finCongr hlen) (fun _ => by simp) fun i _ => rfl
              rw [h1, Fin.sum_univ_castSucc]
              congr 1
              · refine Finset.sum_congr rfl fun i _ => ?_
                have hi : i.val < extraW.length := i.isLt
                simp [hi, List.getElem_append_left hi]
              · simp [List.getElem_append_right (le_refl extraW.length)]
            rw [← hf₂_alt, hf₂_eq, altMat_add, haB, hd2_eq, natToAltMat_xor, hsum_app]; abel
          obtain ⟨_, hw_raw⟩ := checkBankResWit_to_checkResidueWit hd8 hbLen hBank hw_ok
          exact hqtIff.2.1.mpr (no_wedge_hit_of_dualWit hbLen hw_raw wVecs halt_eq)
  · -- Branch 2: `(q3 + l3) * (q4 + l4) = f₂ + g'`
    apply hf₂_to_f
    let S3 := xorList c.basisS q3 0
    let S4 := xorList c.basisS q4 0
    simp only [Bool.and_eq_true] at hokB2P
    rcases hokB2P with ⟨hQOrd, hB2Planes⟩
    have hpl := List.all_eq_true.mp (List.all_eq_true.mp hB2Planes q3 hq3_sp) q4 hq4_sp
    simp only [hq34, hq4x, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true] at hpl
    rcases hpl with ⟨q, hq_mem, hq_d4⟩ | ⟨e, he_mem, he_match⟩
    · exfalso
      have hqo := List.all_eq_true.mp hQOrd q hq_mem
      have hcard := gen_quad_card hqo
      have hg'_p3 : g' ∈ polySubspace c.d 3 :=
        polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _)
          (Submodule.add_mem _ (quadFunOfAlt_mem_polySubspace _)
            (polySubspace_mono (by omega : 1 ≤ 2) (linForm_mem_polySubspace_one _))) (by omega)
      have hL := gen_anfCoeffAt_quad_prod_deg4 (S1 := S3) (S2 := S4) hqo
        (linForm l3) (linForm l4) (linForm_mem_affineSubspace l3) (linForm_mem_affineSubspace l4)
      rw [heq2, map_add, anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) (hA_le_P2 hf₂A),
          anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) hg'_p3, add_zero] at hL
      change (0 : ZMod 2) = if deg4Packed S3 S4 _ _ _ _ then 1 else 0 at hL
      rw [hq_d4] at hL; exact absurd hL (by decide)
    · have he_ok := List.all_eq_true.mp hokB2 e he_mem
      let vs2 : Fin ([S4, S3].length) → Fin c.d → ZMod 2 := fun j => if j.val = 0 then l3 else l4
      let v2 : Fin ([S4, S3].length * c.d) → ZMod 2 := fun idx =>
        vs2 ⟨idx.val / c.d, Nat.div_lt_of_lt_mul (mul_comm _ c.d ▸ idx.isLt)⟩
            ⟨idx.val % c.d, Nat.mod_lt _ hd_pos⟩
      have hEq2 : ∀ tri, tripleOrdered c.d tri = true →
          dotProduct (natToVec ([S4, S3].length * c.d) (packD3Row c.d [S4, S3] tri)) v2 =
            if xor (parityNat c.d (d3RowPacked S_q2 tri &&& l1N) false) (d3QuadMulQuad S3 S4 tri) then 1 else 0 := by
        intro tri htri
        have hdp := packD3Row_dotProduct (Ss := [S4, S3]) htri vs2
        change dotProduct (natToVec ([S4, S3].length * c.d) (packD3Row c.d [S4, S3] tri)) v2 = _ at hdp
        rw [hdp]
        have hxor_z2 : ∀ p q : Bool, (if xor p q = true then (1 : ZMod 2) else 0) =
            (if p = true then 1 else 0) + (if q = true then 1 else 0) := by decide
        change (∑ j : Fin 2, dotProduct (natToVec c.d (d3RowPacked ([S4, S3][j.val]) tri)) (vs2 j)) = _
        rw [Fin.sum_univ_two]
        simp only [Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ, vs2, ↓reduceIte,
          Nat.one_ne_zero, d3RowPacked_dotProduct htri, hxor_z2, parityNat_and_eq_dotProduct, d3QuadMulQuad_z2 htri]
        have hdiff_p2 : quadFunOfAlt (natToAltMat c.d S3) * quadFunOfAlt (natToAltMat c.d S4) +
            quadFunOfAlt (natToAltMat c.d S4) * linForm l3 +
            quadFunOfAlt (natToAltMat c.d S3) * linForm l4 +
            quadFunOfAlt (natToAltMat c.d S_q2) * linForm (natToVec c.d l1N) ∈ polySubspace c.d 2 := by
          have h1 : quadFunOfAlt (natToAltMat c.d S3) * quadFunOfAlt (natToAltMat c.d S4) +
              quadFunOfAlt (natToAltMat c.d S4) * linForm l3 +
              quadFunOfAlt (natToAltMat c.d S3) * linForm l4 +
              quadFunOfAlt (natToAltMat c.d S_q2) * linForm (natToVec c.d l1N) =
              f₂ + linForm l3 * linForm l4 + linForm (natToVec c.d l1N) * linForm l2 := by
            funext t; have ht := congrFun heq2 t
            simp only [S3, S4, S_q2, Pi.add_apply, Pi.mul_apply] at ht ⊢
            have h2a := MulMCFiniteLadder.z2_add_self (linForm l3 t * linForm l4 t)
            have h2b := MulMCFiniteLadder.z2_add_self (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) t * linForm (natToVec c.d l1N) t)
            calc quadFunOfAlt (natToAltMat c.d (xorList c.basisS q3 0)) t * quadFunOfAlt (natToAltMat c.d (xorList c.basisS q4 0)) t +
                  quadFunOfAlt (natToAltMat c.d (xorList c.basisS q4 0)) t * linForm l3 t +
                  quadFunOfAlt (natToAltMat c.d (xorList c.basisS q3 0)) t * linForm l4 t +
                  quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) t * linForm (natToVec c.d l1N) t
                = ((quadFunOfAlt (natToAltMat c.d (xorList c.basisS q3 0)) t + linForm l3 t) *
                   (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q4 0)) t + linForm l4 t) +
                   linForm l3 t * linForm l4 t) +
                  quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) t * linForm (natToVec c.d l1N) t := by
                    calc _ = _ + (linForm l3 t * linForm l4 t + linForm l3 t * linForm l4 t) := by rw [h2a, add_zero]
                      _ = _ := by ring
              _ = (f₂ t + linForm (natToVec c.d l1N) t * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) t + linForm l2 t)) +
                  linForm l3 t * linForm l4 t +
                  quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) t * linForm (natToVec c.d l1N) t := by rw [ht]
              _ = (f₂ t + linForm l3 t * linForm l4 t + linForm (natToVec c.d l1N) t * linForm l2 t) +
                  (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) t * linForm (natToVec c.d l1N) t +
                   quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) t * linForm (natToVec c.d l1N) t) := by ring
              _ = _ := by rw [h2b, add_zero]
          rw [h1]
          exact Submodule.add_mem _ (Submodule.add_mem _ (hA_le_P2 hf₂A)
            (linForm_mul_linForm_mem_polySubspace_two _ _)) (linForm_mul_linForm_mem_polySubspace_two _ _)
        have hz := gen_anfCoeffAt_triple_eq_zero htri hdiff_p2
        rw [map_add, map_add, map_add] at hz
        have hsolve : ∀ a b cc ee : ZMod 2, a + b + cc + ee = 0 → b + cc = ee + a := by decide
        exact hsolve _ _ _ _ hz
      cases he_pat : e with
      | incons a b tris =>
          rw [he_pat] at he_match he_ok
          simp only [Bool.and_eq_true, beq_iff_eq] at he_match he_ok
          have ha : a = q3 := he_match.1; have hb : b = q4 := he_match.2
          subst a; subst b
          exact absurd (checkD3Incons_sound he_ok.2 hEq2) id
      | sols a b part tris ker pivs dual frees fcombs wits solWits =>
          rw [he_pat] at he_match he_ok
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he_match he_ok
          have ha : a = q3 := he_match.1; have hb : b = q4 := he_match.2
          subst a; subst b
          rcases he_ok with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hPart⟩, hHom⟩, hSolCov⟩, hSolAll⟩
          obtain ⟨offIdx, hoffIdx, hv2_eq⟩ := checkD3AffRref_sound hPart hHom (fun tri htri _ => hEq2 tri htri)
          let off := xorList ker offIdx 0
          let sol := part ^^^ off
          have hl3_eq : l3 = natToVec c.d (sol &&& ((1 <<< c.d) - 1)) := by
            simpa [vs2] using block_extract_of_eq_natToVec hd_pos vs2 hv2_eq ⟨0, by simp⟩
          have hl4_eq : l4 = natToVec c.d ((sol >>> c.d) &&& ((1 <<< c.d) - 1)) := by
            simpa [vs2] using block_extract_of_eq_natToVec hd_pos vs2 hv2_eq ⟨1, by simp⟩
          let l3N := sol &&& ((1 <<< c.d) - 1)
          let l4N := (sol >>> c.d) &&& ((1 <<< c.d) - 1)
          have hsol_hit := List.all_eq_true.mp hSolCov off (xorList_mem_spanList ker hoffIdx)
          simp only [List.any_eq_true, beq_iff_eq] at hsol_hit
          rcases hsol_hit with ⟨⟨sol', wit⟩, hw_mem, hsol_eq⟩
          dsimp only at hsol_eq; rw [hsol_eq] at hw_mem
          have hw_ok := List.all_eq_true.mp hSolAll (sol, wit) hw_mem
          obtain ⟨mf₂, hmf₂, af₂, haf₂, hf₂_rep⟩ := (gen_mem_ambient_iff c hbLen f₂).mp hf₂A
          have hf₂_alt := gen_altMat_of_rep c hbAlt haf₂ hf₂_rep
          have hqtIff := gen_qtrap_iff c qprime qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hmf₂ hf₂A hf₂_alt
          let r0 := d2_g ^^^ (S3 &&& S4) ^^^ d2QuadMulLinSWAR c.d S4 l3N ^^^ d2QuadMulLinSWAR c.d S3 l4N ^^^
            wedgePackedSWAR c.d l3N l4N
          have halt_eq : natToAltMat c.d (xorList c.basisS mf₂ 0) =
              natToAltMat c.d r0 + ∑ i : Fin extraW.length, wedgeMat (natToVec c.d extraW[i.val]) (fun j => l2 j) := by
            have hf₂_eq : f₂ = (quadFunOfAlt (natToAltMat c.d S3) + linForm l3) *
                (quadFunOfAlt (natToAltMat c.d S4) + linForm l4) + g' := by
              rw [heq2, add_assoc, f2fun_add_self, add_zero]
            have ha34 : altMat ((quadFunOfAlt (natToAltMat c.d S3) + linForm l3) *
                (quadFunOfAlt (natToAltMat c.d S4) + linForm l4)) =
                natToAltMat c.d ((S3 &&& S4) ^^^ d2QuadMulLinSWAR c.d S4 l3N ^^^ d2QuadMulLinSWAR c.d S3 l4N ^^^
                  wedgePackedSWAR c.d l3N l4N) := by
              have hexp : (quadFunOfAlt (natToAltMat c.d S3) + linForm l3) *
                    (quadFunOfAlt (natToAltMat c.d S4) + linForm l4) =
                  quadFunOfAlt (natToAltMat c.d S3) * quadFunOfAlt (natToAltMat c.d S4) +
                  quadFunOfAlt (natToAltMat c.d S4) * linForm l3 +
                  quadFunOfAlt (natToAltMat c.d S3) * linForm l4 +
                  linForm l3 * linForm l4 := by funext t; simp only [Pi.add_apply, Pi.mul_apply]; ring
              rw [hexp, altMat_add, altMat_add, altMat_add,
                  altMat_quadFunOfAlt_mul_quadFunOfAlt (isAltMat_xorList hbAlt q3) (isAltMat_xorList hbAlt q4),
                  hl3_eq, hl4_eq,
                  altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q4),
                  altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q3),
                  altMat_linForm_mul_linForm,
                  ← natToAltMat_d2QuadMulLinSWAR hd8, ← natToAltMat_d2QuadMulLinSWAR hd8,
                  ← natToAltMat_wedgePackedSWAR hd8,
                  natToAltMat_xor, natToAltMat_xor, natToAltMat_xor]
            rw [← hf₂_alt, hf₂_eq, altMat_add, ha34, hd2_eq]
            dsimp only [r0]
            simp only [natToAltMat_xor]; abel
          obtain ⟨_, hw_raw⟩ := checkBankResWit_to_checkResidueWit hd8 hbLen hBank hw_ok
          exact hqtIff.2.1.mpr (no_wedge_hit_of_dualWit hbLen hw_raw (fun _ => l2) halt_eq)

private theorem gen_cubic_t3_sealed (c : GenProfileCert) (idx : Nat) (l1Entries : List GenL1Entry)
    (hd_pos : 0 < c.d) (hd8 : c.d ≤ 8) (hd16 : c.d ≤ 16) (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hBank : c.matBank.allValid c.d c.r1 c.basisS = true)
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hRk2Eq : rk2Closure (genAmbientSubspace c) = genQstarSpace c)
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
      spanTT (c.rk2Basis.map (·.1)) = (1 <<< (1 <<< c.r1)) - 1)
    (hchkT3 : checkGenCubicT3 c ((List.range c.r1).map (bitTT c.r1)) ((1 <<< (1 <<< c.r1)) - 1) idx l1Entries = true)
    {l1 l2 : Fin c.d → ZMod 2}
    (hg'_notP2 : linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) idx 0) 0)) + linForm l2) ∉ polySubspace c.d 2)
    (hdeg3 : ∃ a b e : Fin c.d, a.val < b.val ∧ b.val < e.val ∧
      anfCoeffAt ({a, b, e} : Finset (Fin c.d))
        (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) idx 0) 0)) * linForm l1) ≠ 0) :
    ∃ (qprime qtDual : List Nat),
      let g' := linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) idx 0) 0)) + linForm l2)
      IsMulClosedIn (genAmbientSubspace c ⊔ Submodule.span (ZMod 2) {g'})
        (genQtrapSpace c qprime ⊔ Submodule.span (ZMod 2) {g'}) ∧
      spanTT (c.rk2Basis.map (·.1) ++ qprime) < (1 <<< (1 <<< c.r1)) - 1 ∧
      (∀ m ∈ qprime, m < 2 ^ c.r1) ∧
      (qtDual.foldl (fun acc H => acc &&& (((1 <<< (1 <<< c.r1)) - 1) ^^^ xorList ((List.range c.r1).map (bitTT c.r1)) H 0))
          ((1 <<< (1 <<< c.r1)) - 1) = spanTT (c.rk2Basis.map (·.1) ++ qprime)) := by
  let q2 := xorList (c.rk2Basis.map (·.1)) idx 0
  let S_q2 := xorList c.basisS q2 0
  let l1N := vecToNat l1
  have hl1_lt : l1N < 2 ^ c.d := vecToNat_lt l1
  have hl1_eq : natToVec c.d l1N = l1 := natToVec_vecToNat l1
  have hA_le_P2 : genAmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  unfold checkGenCubicT3 at hchkT3
  dsimp only at hchkT3
  simp only [Bool.and_eq_true] at hchkT3
  rcases hchkT3 with ⟨hCovL1, hEntriesAll⟩
  have hnot_zero : checkDeg3QLZero c.d S_q2 l1N = false := by
    by_contra h
    have ht : checkDeg3QLZero c.d S_q2 l1N = true := Bool.eq_true_of_not_eq_false h
    rcases hdeg3 with ⟨a, b, e, hab, hbe, hne⟩
    have hz := checkDeg3QLZero_sound hd16 ht a b e hab hbe
    rw [hl1_eq] at hz; exact hne hz
  have hhit := List.all_eq_true.mp hCovL1 l1N (List.mem_range.mpr (by simpa [Nat.shiftLeft_eq] using hl1_lt))
  rw [hnot_zero, Bool.false_or] at hhit
  simp only [List.any_eq_true, beq_iff_eq] at hhit
  rcases hhit with ⟨e, he_mem, he_l1⟩
  have he_ok := List.all_eq_true.mp hEntriesAll e he_mem
  unfold checkGenL1Entry at he_ok
  dsimp only at he_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he_ok
  rcases he_ok with ⟨_, hspec_ok⟩
  rw [he_l1] at hspec_ok
  cases hsp : e.spec with
  | fixedL1 qprime qtDual tfWits b1Wits quadsNz b2Wits =>
      rw [hsp] at hspec_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hspec_ok
      rcases hspec_ok with ⟨⟨⟨⟨⟨hQpLt_b, _⟩, hQtStrict⟩, hDualEq⟩, hokTF⟩, hokTL⟩
      have hQpLt : ∀ m ∈ qprime, m < 2 ^ c.r1 := fun m hm => by
        have := List.all_eq_true.mp hQpLt_b m hm; simpa [Nat.shiftLeft_eq] using this
      refine ⟨qprime, qtDual, ?_, hQtStrict, hQpLt, hDualEq⟩
      refine gen_mulClosed_of_typeF_typeL (gen_qtrap_le_ambient c qprime)
        (le_trans (gen_qtrap_le_ambient c qprime) hA_le_P2) hA_le_P2 le_sup_left
        (hRk2Eq ▸ gen_qstar_le_qtrap c qprime) ?_ ?_
      · intro x₀ hx₀ y₀ hy₀ f hfA γ heq
        rw [← hl1_eq] at heq hg'_notP2
        exact checkFixedL1TF_sound c qprime qtDual hd16 hbLen hbAlt hinj hRk2Lt hRk2Eq
          hm4Valid hm4Cov hQpLt hDualEq hokTF hg'_notP2 hx₀ hy₀ hfA heq
      · intro x₀ hx₀ y₀ hy₀ f hfA heq
        rw [← hl1_eq] at heq hg'_notP2
        have hd2 : altMat (linForm (natToVec c.d l1N) * (quadFunOfAlt (natToAltMat c.d S_q2) + linForm l2)) =
            natToAltMat c.d (d2QuadMulLin c.d S_q2 l1N) +
            ∑ i : Fin ([l1N].length), wedgeMat (natToVec c.d [l1N][i.val]) l2 := by
          rw [mul_add, altMat_add, mul_comm (linForm _),
              altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q2),
              altMat_linForm_mul_linForm]
          change _ = _ + ∑ i : Fin 1, wedgeMat (natToVec c.d [l1N][i.val]) l2
          rw [Fin.sum_univ_one]; rfl
        exact checkFixedL1TypeL_sound c qprime qtDual hd_pos hd8 hd16 hbLen hbAlt hBank hinj hRk2Lt hRk2Eq
          hQpLt hDualEq hl1_lt hd2 hokTL hg'_notP2 hx₀ hy₀ hfA heq
  | splitL2 l2Entries =>
      rw [hsp] at hspec_ok
      simp only [Bool.and_eq_true] at hspec_ok
      rcases hspec_ok with ⟨hCovL2, hL2All⟩
      let l2Raw := vecToNat l2
      have hl2Raw_lt : l2Raw < 2 ^ c.d := vecToNat_lt l2
      let l2N := if l2Raw ≤ (l2Raw ^^^ l1N) then l2Raw else l2Raw ^^^ l1N
      have hl2N_lt : l2N < 2 ^ c.d := by
        dsimp only [l2N]; split_ifs
        · exact hl2Raw_lt
        · exact Nat.xor_lt_two_pow hl2Raw_lt hl1_lt
      have hl2N_canon : l2N ≤ (l2N ^^^ l1N) := by
        dsimp only [l2N]; split_ifs with hle
        · exact hle
        · rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]; omega
      have hhit2 := List.all_eq_true.mp hCovL2 l2N (List.mem_range.mpr (by simpa [Nat.shiftLeft_eq] using hl2N_lt))
      simp only [hl2N_canon, decide_true, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hhit2
      rcases hhit2 with ⟨e2, he2_mem, he2_l2⟩
      have he2_ok := List.all_eq_true.mp hL2All e2 he2_mem
      unfold checkGenL2Entry at he2_ok
      dsimp only at he2_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he2_ok
      rcases he2_ok with ⟨_, ⟨⟨⟨⟨⟨hQpLt_b, _⟩, hQtStrict⟩, hDualEq⟩, hokTF2⟩, hokTL2⟩⟩
      rw [he2_l2] at hokTF2 hokTL2
      have hQpLt : ∀ m ∈ e2.qprime, m < 2 ^ c.r1 := fun m hm => by
        have := List.all_eq_true.mp hQpLt_b m hm; simpa [Nat.shiftLeft_eq] using this
      let g' : F2Fun c.d := linForm l1 * (quadFunOfAlt (natToAltMat c.d S_q2) + linForm l2)
      let g2 : F2Fun c.d := linForm (natToVec c.d l1N) * (quadFunOfAlt (natToAltMat c.d S_q2) + linForm (natToVec c.d l2N))
      -- `g' + g2 ∈ affineSubspace c.d ≤ genQtrapSpace c e2.qprime`!
      have hg_diff_aff : g' + g2 ∈ affineSubspace c.d := by
        have hsq : ∀ t, linForm l1 t * linForm l1 t = linForm l1 t := fun t => z2_mul_self _
        dsimp only [g', g2, l2N]
        rw [hl1_eq]
        split_ifs
        · rw [natToVec_vecToNat, f2fun_add_self]; exact Submodule.zero_mem _
        · have hlx : linForm (natToVec c.d (l2Raw ^^^ l1N)) = linForm l2 + linForm l1 := by
            rw [natToVec_xor, natToVec_vecToNat, hl1_eq]; funext t; simp [linForm, add_mul, Finset.sum_add_distrib]
          have hsum : linForm l1 * (quadFunOfAlt (natToAltMat c.d S_q2) + linForm l2) +
              linForm l1 * (quadFunOfAlt (natToAltMat c.d S_q2) + linForm (natToVec c.d (l2Raw ^^^ l1N))) = linForm l1 := by
            rw [hlx]; funext t; simp only [Pi.add_apply, Pi.mul_apply]
            have h2a := MulMCFiniteLadder.z2_add_self (linForm l1 t * (quadFunOfAlt (natToAltMat c.d S_q2) t + linForm l2 t))
            calc linForm l1 t * (quadFunOfAlt (natToAltMat c.d S_q2) t + linForm l2 t) +
                  linForm l1 t * (quadFunOfAlt (natToAltMat c.d S_q2) t + (linForm l2 t + linForm l1 t))
                = (linForm l1 t * (quadFunOfAlt (natToAltMat c.d S_q2) t + linForm l2 t) +
                   linForm l1 t * (quadFunOfAlt (natToAltMat c.d S_q2) t + linForm l2 t)) +
                  linForm l1 t * linForm l1 t := by ring
              _ = linForm l1 t := by rw [h2a, zero_add, hsq]
          rw [hsum]; exact linForm_mem_affineSubspace l1
      have hg_diff_T : g' + g2 ∈ genQtrapSpace c e2.qprime := Submodule.mem_sup_left hg_diff_aff
      have hg_diff_A : g' + g2 ∈ genAmbientSubspace c := Submodule.mem_sup_left hg_diff_aff
      have hg2_notP2 : g2 ∉ polySubspace c.d 2 := fun hp2 => hg'_notP2 (by
        have heqg : g' = (g' + g2) + g2 := by rw [add_assoc, f2fun_add_self, add_zero]
        change g' ∈ polySubspace c.d 2; rw [heqg]
        exact Submodule.add_mem _ (polySubspace_mono (by omega : 1 ≤ 2)
          (polySubspace_one_eq_affineSubspace c.d ▸ hg_diff_aff)) hp2)
      have hsup_eq : ∀ {S : Submodule (ZMod 2) (F2Fun c.d)}, g' + g2 ∈ S →
          S ⊔ Submodule.span (ZMod 2) {g'} = S ⊔ Submodule.span (ZMod 2) {g2} := by
        intro S hmem; apply le_antisymm
        · apply sup_le le_sup_left; rw [Submodule.span_singleton_le_iff_mem]
          have : g' = (g' + g2) + g2 := by rw [add_assoc, f2fun_add_self, add_zero]
          exact this ▸ Submodule.add_mem _ (Submodule.mem_sup_left hmem) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self g2))
        · apply sup_le le_sup_left; rw [Submodule.span_singleton_le_iff_mem]
          have : g2 = (g' + g2) + g' := by rw [add_comm g' g2, add_assoc, f2fun_add_self, add_zero]
          exact this ▸ Submodule.add_mem _ (Submodule.mem_sup_left hmem) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self g'))
      refine ⟨e2.qprime, e2.qtDual, ?_, hQtStrict, hQpLt, hDualEq⟩
      rw [hsup_eq hg_diff_A, hsup_eq hg_diff_T]
      refine gen_mulClosed_of_typeF_typeL (gen_qtrap_le_ambient c e2.qprime)
        (le_trans (gen_qtrap_le_ambient c e2.qprime) hA_le_P2) hA_le_P2 le_sup_left
        (hRk2Eq ▸ gen_qstar_le_qtrap c e2.qprime) ?_ ?_
      · intro x₀ hx₀ y₀ hy₀ f hfA γ heq
        cases htf2 : e2.tfSpec with
        | anf tfWits =>
            rw [htf2] at hokTF2
            exact checkFixedL1TF_sound c e2.qprime e2.qtDual hd16 hbLen hbAlt hinj hRk2Lt hRk2Eq
              hm4Valid hm4Cov hQpLt hDualEq hokTF2 hg2_notP2 hx₀ hy₀ hfA heq
        | tt6 zWits =>
            rw [htf2] at hokTF2
            unfold checkTT6TF at hokTF2
            simp only [Bool.and_eq_true, beq_iff_eq] at hokTF2
            rcases hokTF2 with ⟨⟨hD6, hZLen⟩, hZAll⟩
            rcases gen_typeF_prep c e2.qprime hbLen hRk2Eq hg2_notP2 hx₀ hy₀ hfA heq with
              hfT | ⟨k, hk_lt, m_h, hm_h, a_h, a_z, ha_h, ha_z, hhA, hh_to_f, hh_rep, hz_rep, hprod0⟩
            · exact hfT
            · have hk_z : k < zWits.length := by omega
              let zw := zWits[k]'hk_z
              have hpair : (k, zw) ∈ (List.range zWits.length).zip zWits :=
                List.mem_iff_getElem.mpr ⟨k, by simp [hk_z], by simp [zw]⟩
              have hzw_ok := List.all_eq_true.mp hZAll (k, zw) hpair
              cases hzw : zw with
              | deg4 wits =>
                  rw [hzw] at hzw_ok
                  have hh_alt := gen_altMat_of_rep c hbAlt ha_h hh_rep
                  have hqtIff := gen_qtrap_iff c e2.qprime e2.qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hm_h hhA hh_alt
                  exact hh_to_f (hqtIff.2.1.mpr (gen_typeF_deg4_kill c hbLen (hD6.symm ▸ hzw_ok) ha_h ha_z hh_rep hz_rep hprod0))
              | rk2TT6 α β cases =>
                  rw [hzw] at hzw_ok
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hzw_ok
                  rcases hzw_ok with ⟨⟨⟨⟨hα_lt, hβ_lt⟩, hSw⟩, hcLen⟩, hcAll⟩
                  by_cases hm_qstar : (spanTT (c.rk2Basis.map (·.1))).testBit m_h = true
                  · apply hh_to_f
                    obtain ⟨j, hj_lt, hjm⟩ := (spanTT_testBit _ _).mp hm_qstar
                    have hh_qs : f + γ • x₀ ∈ genQstarSpace c := by
                      rw [genQstarSpace, gen_mem_quadSpan_iff]
                      refine ⟨j, by simpa [genQstarP] using hj_lt, a_h, ha_h, ?_⟩
                      rw [hh_rep, hjm, genQstarP, xorList_xorList_map]
                      have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
                      rw [hx0, Nat.zero_xor]
                    exact gen_qstar_le_qtrap c e2.qprime hh_qs
                  · have hmh_f : (spanTT (c.rk2Basis.map (·.1))).testBit m_h = false := Bool.eq_false_iff.mpr hm_qstar
                    have hall_tb : ((1 <<< (1 <<< c.r1)) - 1).testBit m_h = true := by
                      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
                      exact decide_eq_true (by simpa [Nat.shiftLeft_eq] using hm_h)
                    have hcov_tb := congrArg (fun x => x.testBit m_h) hm4Cov
                    rw [Nat.testBit_or, hmh_f, Bool.or_false, hall_tb] at hcov_tb
                    have hexists_q : ∃ q ∈ c.m4, (pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q).testBit m_h = true := by
                      have hfold : ∀ (l : List Nat) (acc : Nat),
                          (l.foldl (fun a q => a ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) acc).testBit m_h = true →
                          acc.testBit m_h = true ∨ ∃ q ∈ l, (pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q).testBit m_h = true := by
                        intro l; induction l with
                        | nil => intro acc h; exact Or.inl h
                        | cons q qs ih =>
                            intro acc h; rw [List.foldl_cons] at h
                            rcases ih _ h with h1 | ⟨q', hq', ht⟩
                            · rw [Nat.testBit_or, Bool.or_eq_true] at h1
                              rcases h1 with ha | hb
                              · exact Or.inl ha
                              · exact Or.inr ⟨q, List.mem_cons_self .., hb⟩
                            · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq', ht⟩
                      rcases hfold c.m4 0 hcov_tb with h0 | hq
                      · simp at h0
                      · exact hq
                    rcases hexists_q with ⟨q, hqm, hqtb⟩
                    have hqv := List.all_eq_true.mp hm4Valid q hqm
                    have hpf := pf4TT_testBit hbLen hqv hm_h
                    rw [hqtb] at hpf; simp only [↓reduceIte] at hpf
                    have hpf4 : ∃ a b cc e : Fin c.d, pfaff4 (altMat (f + γ • x₀)) a b cc e ≠ 0 := by
                      rw [← gen_altMat_of_rep c hbAlt ha_h hh_rep] at hpf
                      exact ⟨_, _, _, _, hpf ▸ (by decide : (1 : ZMod 2) ≠ 0)⟩
                    exact gen_typeF_tt6_kill c e2.qprime e2.qtDual hD6 hbLen hbAlt hinj hRk2Lt hQpLt hDualEq
                      hl1_lt hl2N_lt hα_lt hβ_lt hSw hcLen hcAll hx₀ hy₀ hfA hpf4 ⟨a_z, ha_z, hz_rep⟩ hprod0 heq
      · intro x₀ hx₀ y₀ hy₀ f hfA heq
        have hd2 : altMat g2 = natToAltMat c.d (d2QuadMulLin c.d S_q2 l1N ^^^ wedgePacked c.d l1N l2N) +
            ∑ i : Fin ([].length), wedgeMat (natToVec c.d [][i.val]) (natToVec c.d l2N) := by
          dsimp only [g2]
          rw [mul_add, altMat_add, mul_comm (linForm _),
              altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q2),
              altMat_linForm_mul_linForm,
              ← natToAltMat_wedgePacked hd16 hl1_lt hl2N_lt,
              natToAltMat_xor]
          change _ = _ + ∑ i : Fin 0, _
          rw [Fin.sum_univ_zero, add_zero]
        exact checkFixedL1TypeL_sound c e2.qprime e2.qtDual hd_pos hd8 hd16 hbLen hbAlt hBank hinj hRk2Lt hRk2Eq
          hQpLt hDualEq hl1_lt hd2 hokTL2 hg2_notP2 hx₀ hy₀ hfA heq

/-! ### 3.7 Generalized 2-Plane Profile Soundness (`hkPlane`, v3 `hkPlaneDeg3`, `deg_4 = 0` `b4InSetA` + `b4OutSetA`, `b4Same`, `b4Inter1`, `b4Disjoint`) -/

private theorem gen_plane_typeF (c : GenProfileCert) (pp : GenPlaneProf)
    (hd_pos : 0 < c.d) (hd16 : c.d ≤ 16) (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hRk2Eq : rk2Closure (genAmbientSubspace c) = genQstarSpace c)
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
      spanTT (c.rk2Basis.map (·.1)) = (1 <<< (1 <<< c.r1)) - 1)
    (hQpLt : ∀ m ∈ pp.qprime, m < 2 ^ c.r1)
    (hDualEq : pp.qtDual.foldl (fun acc H => acc &&& (((1 <<< (1 <<< c.r1)) - 1) ^^^ xorList ((List.range c.r1).map (bitTT c.r1)) H 0))
        ((1 <<< (1 <<< c.r1)) - 1) = spanTT (c.rk2Basis.map (·.1) ++ pp.qprime))
    (hokTF : (let limD := 1 <<< c.d
      let rk2Masks := c.rk2Basis.map (·.1)
      let q1 := xorList rk2Masks pp.i1 0; let q2 := xorList rk2Masks pp.i2 0
      let S1 := xorList c.basisS q1 0; let S2 := xorList c.basisS q2 0
      let qt := rk2Masks ++ pp.qprime
      pp.tfWits.length == (1 <<< qt.length) - 1 &&
      ((List.range pp.tfWits.length).zip pp.tfWits).all fun (k, tw) =>
        let qy := xorList qt (k + 1) 0
        let S_qy := xorList c.basisS qy 0
        match tw with
        | .deg4 wits => checkDeg4TFWits c.d c.basisS pp.qtDual S_qy wits
        | .hkPlane α β side quad =>
            α < limD && β < limD &&
            S_qy == wedgePacked c.d α β &&
            (side == 0 || side == 1) &&
            quadOrdered (c.d - 1) quad &&
            let hS := if side == 0 then α else β
            deg4Packed (hypRestrictAlt c.d S1 hS) (hypRestrictAlt c.d S2 hS)
              (quad &&& 15) ((quad >>> 4) &&& 15) ((quad >>> 8) &&& 15) ((quad >>> 12) &&& 15)
        | .hkPlaneDeg3 α β part0 sel ker pivs dual frees fcombs wits =>
            checkDeg4Zero c.d S1 S2 &&
            α < limD && β < limD &&
            S_qy == wedgePacked c.d α β &&
            part0 < (1 <<< (2 * c.d)) &&
            checkD3PartSol c.d [S2, S1] (d3QuadMulQuad S1 S2) part0 &&
            sel.all (fun (side, tri) => (side == 0 || side == 1) && tripleOrdered (c.d - 1) tri) &&
            let S1_a := hypRestrictAlt c.d S1 α
            let S2_a := hypRestrictAlt c.d S2 α
            let S1_b := hypRestrictAlt c.d S1 β
            let S2_b := hypRestrictAlt c.d S2 β
            let rows := sel.map fun (side, tri) =>
              if side == 0 then
                hypD3RowOverL c.d α (d3RowPacked S2_a tri) ||| (hypD3RowOverL c.d α (d3RowPacked S1_a tri) <<< c.d)
              else
                hypD3RowOverL c.d β (d3RowPacked S2_b tri) ||| (hypD3RowOverL c.d β (d3RowPacked S1_b tri) <<< c.d)
            wits.length == dual.length &&
            (dual.zip wits).all (fun (E, w) => xorList rows w 0 == E) &&
            ker.all (fun v => v < (1 <<< (2 * c.d)) && checkD3PartSol c.d [S2, S1] (fun _ => false) v) &&
            checkRrefDual (2 * c.d) ker pivs dual frees fcombs) = true)
    {l1 l2 : Fin c.d → ZMod 2}
    (hg'_notP2 :
      (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i1 0) 0)) + linForm l1) *
      (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i2 0) 0)) + linForm l2) ∉ polySubspace c.d 2)
    {x₀ y₀ f : F2Fun c.d} {γ : ZMod 2}
    (hx₀ : x₀ ∈ genQtrapSpace c pp.qprime) (hy₀ : y₀ ∈ genQtrapSpace c pp.qprime)
    (hfA : f ∈ genAmbientSubspace c)
    (heq : (x₀ +
      (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i1 0) 0)) + linForm l1) *
      (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i2 0) 0)) + linForm l2)) * y₀ =
      f + γ • (
        (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i1 0) 0)) + linForm l1) *
        (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i2 0) 0)) + linForm l2))) :
    f ∈ genQtrapSpace c pp.qprime := by
  let qt := c.rk2Basis.map (·.1) ++ pp.qprime
  let q1 := xorList (c.rk2Basis.map (·.1)) pp.i1 0
  let q2 := xorList (c.rk2Basis.map (·.1)) pp.i2 0
  let S1 := xorList c.basisS q1 0
  let S2 := xorList c.basisS q2 0
  let g' : F2Fun c.d := (quadFunOfAlt (natToAltMat c.d S1) + linForm l1) *
                        (quadFunOfAlt (natToAltMat c.d S2) + linForm l2)
  have hA_le_P2 : genAmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  rcases gen_typeF_prep c pp.qprime hbLen hRk2Eq hg'_notP2 hx₀ hy₀ hfA heq with
    hfT | ⟨k, hk_lt, m_h, hm_h, a_h, a_z, ha_h, ha_z, hhA, hh_to_f, hh_rep, hz_rep, hprod0⟩
  · exact hfT
  · simp only [Bool.and_eq_true, beq_iff_eq] at hokTF
    rcases hokTF with ⟨hTFLen, hTFAll⟩
    have hk_tw : k < pp.tfWits.length := by omega
    let tw := pp.tfWits[k]'hk_tw
    have hpair : (k, tw) ∈ (List.range pp.tfWits.length).zip pp.tfWits :=
      List.mem_iff_getElem.mpr ⟨k, by simp [hk_tw], by simp [tw]⟩
    have htw_ok := List.all_eq_true.mp hTFAll (k, tw) hpair
    have hrk2_hyps : ∀ (α β : ℕ), α < 2 ^ c.d → β < 2 ^ c.d →
        xorList c.basisS (xorList qt (k + 1) 0) 0 = wedgePacked c.d α β →
        f ∈ genQtrapSpace c pp.qprime ∨
        (0 < α ∧ 0 < β ∧
         (∃ cα : Bool, pullbackLin (hypEmbed c.d α cα) g' ∈ polySubspace (c.d - 1) 2) ∧
         (∃ cβ : Bool, pullbackLin (hypEmbed c.d β cβ) g' ∈ polySubspace (c.d - 1) 2)) := by
      intro α β hα_lt hβ_lt hSw
      by_cases hm_qstar : (spanTT (c.rk2Basis.map (·.1))).testBit m_h = true
      · left; apply hh_to_f
        obtain ⟨j, hj_lt, hjm⟩ := (spanTT_testBit _ _).mp hm_qstar
        have hh_qs : f + γ • x₀ ∈ genQstarSpace c := by
          rw [genQstarSpace, gen_mem_quadSpan_iff]
          refine ⟨j, by simpa [genQstarP] using hj_lt, a_h, ha_h, ?_⟩
          rw [hh_rep, hjm, genQstarP, xorList_xorList_map]
          have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
          rw [hx0, Nat.zero_xor]
        exact gen_qstar_le_qtrap c pp.qprime hh_qs
      · right
        have hmh_f : (spanTT (c.rk2Basis.map (·.1))).testBit m_h = false := Bool.eq_false_iff.mpr hm_qstar
        have hall_tb : ((1 <<< (1 <<< c.r1)) - 1).testBit m_h = true := by
          rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
          exact decide_eq_true (by simpa [Nat.shiftLeft_eq] using hm_h)
        have hcov_tb := congrArg (fun x => x.testBit m_h) hm4Cov
        rw [Nat.testBit_or, hmh_f, Bool.or_false, hall_tb] at hcov_tb
        have hexists_q : ∃ q ∈ c.m4, (pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q).testBit m_h = true := by
          have hfold : ∀ (l : List Nat) (acc : Nat),
              (l.foldl (fun a q => a ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) acc).testBit m_h = true →
              acc.testBit m_h = true ∨ ∃ q ∈ l, (pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q).testBit m_h = true := by
            intro l; induction l with
            | nil => intro acc h; exact Or.inl h
            | cons q qs ih =>
                intro acc h; rw [List.foldl_cons] at h
                rcases ih _ h with h1 | ⟨q', hq', ht⟩
                · rw [Nat.testBit_or, Bool.or_eq_true] at h1
                  rcases h1 with ha | hb
                  · exact Or.inl ha
                  · exact Or.inr ⟨q, List.mem_cons_self .., hb⟩
                · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq', ht⟩
          rcases hfold c.m4 0 hcov_tb with h0 | hq
          · simp at h0
          · exact hq
        rcases hexists_q with ⟨q, hqm, hqtb⟩
        have hqv := List.all_eq_true.mp hm4Valid q hqm
        have hpf := pf4TT_testBit hbLen hqv hm_h
        rw [hqtb] at hpf; simp only [↓reduceIte] at hpf
        have hpf4 : ∃ a b cc e : Fin c.d, pfaff4 (altMat (f + γ • x₀)) a b cc e ≠ 0 := by
          rw [← gen_altMat_of_rep c hbAlt ha_h hh_rep] at hpf
          exact ⟨_, _, _, _, hpf ▸ (by decide : (1 : ZMod 2) ≠ 0)⟩
        have hzAlt : altMat (y₀ + (γ + 1) • (1 : F2Fun c.d)) = wedgeMat (natToVec c.d α) (natToVec c.d β) := by
          rw [hz_rep, altMat_add, altMat_eq_zero_of_affine ha_z, add_zero, hSw,
              natToAltMat_wedgePacked hd16 hα_lt hβ_lt, altMat_quadFunOfAlt (isAltMat_wedgeMat _ _)]
        have hαβ_pos : 0 < α ∧ 0 < β := by
          have hz_nz : altMat (y₀ + (γ + 1) • (1 : F2Fun c.d)) ≠ 0 := by
            intro h0
            have hz_aff : y₀ + (γ + 1) • (1 : F2Fun c.d) ∈ affineSubspace c.d := by
              have hzP2 := Submodule.add_mem _ (hA_le_P2 (gen_qtrap_le_ambient c pp.qprime hy₀))
                (Submodule.smul_mem _ (γ + 1) (polySubspace_mono (by omega : 1 ≤ 2)
                  (polySubspace_one_eq_affineSubspace c.d ▸ one_mem_affineSubspace c.d)))
              obtain ⟨az', haz', heqz⟩ := eq_quadFunOfAlt_add_affine hzP2
              rw [h0, quadFunOfAlt_zero, zero_add] at heqz; exact heqz ▸ haz'
            have hnot_rk2 : ¬ HasAltRankLe 2 (altMat (f + γ • x₀)) := by
              intro hrk2; rcases hpf4 with ⟨a, b, cc, e, hne⟩
              have h4 := four_le_finrank_colSpace_of_pfaff4_ne_zero (altMat_isAltMat _) hne
              unfold HasAltRankLe at hrk2; omega
            by_cases hz0 : y₀ + (γ + 1) • (1 : F2Fun c.d) = 0
            · apply hg'_notP2
              have hy_eq : y₀ = (γ + 1) • (1 : F2Fun c.d) := by
                calc y₀ = (y₀ + (γ + 1) • (1 : F2Fun c.d)) + (γ + 1) • (1 : F2Fun c.d) := by
                      rw [add_assoc, f2fun_add_self, add_zero]
                  _ = _ := by rw [hz0, zero_add]
              rcases z2_eq_zero_or_one γ with rfl | rfl
              · simp only [zero_add, one_smul] at hy_eq; rw [hy_eq, mul_one, zero_smul, add_zero] at heq
                have hg_eq : g' = f + x₀ := by
                  calc g' = (x₀ + g') + x₀ := by rw [add_comm x₀ g', add_assoc, f2fun_add_self, add_zero]
                    _ = f + x₀ := by rw [heq]
                change g' ∈ polySubspace c.d 2; rw [hg_eq]
                exact hA_le_P2 (Submodule.add_mem _ hfA (gen_qtrap_le_ambient c pp.qprime hx₀))
              · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
                rw [h11, zero_smul] at hy_eq; rw [hy_eq, mul_zero, one_smul] at heq
                have hg_eq : g' = f := by
                  calc g' = (f + g') + f := by rw [add_comm f g', add_assoc, f2fun_add_self, add_zero]
                    _ = 0 + f := by rw [← heq]
                    _ = f := zero_add f
                change g' ∈ polySubspace c.d 2; rw [hg_eq]
                exact hA_le_P2 hfA
            · by_cases hz1 : y₀ + (γ + 1) • (1 : F2Fun c.d) = 1
              · have hh0 : f + γ • x₀ = 0 := by rw [← mul_one (f + γ • x₀), ← hz1, hprod0]
                rcases hpf4 with ⟨a, b, cc, e, hne⟩
                rw [hh0, altMat_eq_zero_of_affine (Submodule.zero_mem _)] at hne
                simp [pfaff4] at hne
              · obtain ⟨q_aff, hq_aff, hh_fac⟩ := eq_mul_of_mul_eq_zero_quad (hA_le_P2 hhA) hz_aff hz0 hz1 hprod0
                exact hnot_rk2 (hh_fac ▸ hasAltRankLe_aff_mul_aff (Submodule.add_mem _ hz_aff (one_mem_affineSubspace _)) hq_aff)
          refine ⟨?_, ?_⟩
          · by_contra h0; have hα0 : α = 0 := by omega
            apply hz_nz; rw [hzAlt, hα0, natToVec_zero]; ext i j; simp [wedgeMat]
          · by_contra h0; have hβ0 : β = 0 := by omega
            apply hz_nz; rw [hzAlt, hβ0, natToVec_zero]; ext i j; simp [wedgeMat]
        obtain ⟨hcα, hcβ⟩ :=
          gen_typeF_rk2_hyp (hA_le_P2 (gen_qtrap_le_ambient c pp.qprime hx₀))
            (hA_le_P2 (gen_qtrap_le_ambient c pp.qprime hy₀)) (hA_le_P2 hfA)
            γ heq hprod0 hpf4 hαβ_pos.1 hα_lt hαβ_pos.2 hβ_lt hzAlt
        exact ⟨hαβ_pos.1, hαβ_pos.2, hcα, hcβ⟩
    cases htw : tw with
    | deg4 wits =>
        rw [htw] at htw_ok
        have hh_alt := gen_altMat_of_rep c hbAlt ha_h hh_rep
        have hqtIff := gen_qtrap_iff c pp.qprime pp.qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hm_h hhA hh_alt
        exact hh_to_f (hqtIff.2.1.mpr (gen_typeF_deg4_kill c hbLen htw_ok ha_h ha_z hh_rep hz_rep hprod0))
    | hkPlane α β side quad =>
        rw [htw] at htw_ok
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at htw_ok
        rcases htw_ok with ⟨⟨⟨⟨⟨hα_lt0, hβ_lt0⟩, hSw⟩, hside⟩, hqOrd⟩, hd4_true⟩
        have hα_lt : α < 2 ^ c.d := by simpa [Nat.shiftLeft_eq] using hα_lt0
        have hβ_lt : β < 2 ^ c.d := by simpa [Nat.shiftLeft_eq] using hβ_lt0
        rcases hrk2_hyps α β hα_lt hβ_lt hSw with hfT | ⟨hα_pos, hβ_pos, ⟨cα, hcα_p2⟩, ⟨cβ, hcβ_p2⟩⟩
        · exact hfT
        · exfalso
          have hkill_side : ∀ (hH : ℕ) (hH_pos : 0 < hH) (hH_lt : hH < 2 ^ c.d) (γH : Bool),
              pullbackLin (hypEmbed c.d hH γH) g' ∈ polySubspace (c.d - 1) 2 →
              deg4Packed (hypRestrictAlt c.d S1 hH) (hypRestrictAlt c.d S2 hH)
                (quad &&& 15) ((quad >>> 4) &&& 15) ((quad >>> 8) &&& 15) ((quad >>> 12) &&& 15) = true →
              False := by
            intro hH hH_pos hH_lt γH hgH hd4H
            have h1P2 : pullbackLin (hypEmbed c.d hH γH) (quadFunOfAlt (natToAltMat c.d S1) + linForm l1) ∈ polySubspace (c.d - 1) 2 :=
              pullbackLin_mem_polySubspace (hypEmbed_isAffineMap hH_pos hH_lt γH)
                (Submodule.add_mem _ (quadFunOfAlt_mem_polySubspace _) (polySubspace_mono (by omega : 1 ≤ 2) (linForm_mem_polySubspace_one _)))
            have h2P2 : pullbackLin (hypEmbed c.d hH γH) (quadFunOfAlt (natToAltMat c.d S2) + linForm l2) ∈ polySubspace (c.d - 1) 2 :=
              pullbackLin_mem_polySubspace (hypEmbed_isAffineMap hH_pos hH_lt γH)
                (Submodule.add_mem _ (quadFunOfAlt_mem_polySubspace _) (polySubspace_mono (by omega : 1 ≤ 2) (linForm_mem_polySubspace_one _)))
            obtain ⟨a1, ha1, h1eq⟩ := eq_quadFunOfAlt_add_affine h1P2
            obtain ⟨a2, ha2, h2eq⟩ := eq_quadFunOfAlt_add_affine h2P2
            have ha1_eq : altMat (pullbackLin (hypEmbed c.d hH γH) (quadFunOfAlt (natToAltMat c.d S1) + linForm l1)) =
                natToAltMat (c.d - 1) (hypRestrictAlt c.d S1 hH) := by
              rw [map_add, altMat_add, altMat_pullbackLin_hypEmbed_quad (by omega) hH_pos hH_lt γH,
                  altMat_eq_zero_of_affine (pullbackLin_mem_affineSubspace (hypEmbed_isAffineMap hH_pos hH_lt γH) (linForm_mem_affineSubspace _)),
                  add_zero]
            have ha2_eq : altMat (pullbackLin (hypEmbed c.d hH γH) (quadFunOfAlt (natToAltMat c.d S2) + linForm l2)) =
                natToAltMat (c.d - 1) (hypRestrictAlt c.d S2 hH) := by
              rw [map_add, altMat_add, altMat_pullbackLin_hypEmbed_quad (by omega) hH_pos hH_lt γH,
                  altMat_eq_zero_of_affine (pullbackLin_mem_affineSubspace (hypEmbed_isAffineMap hH_pos hH_lt γH) (linForm_mem_affineSubspace _)),
                  add_zero]
            rw [ha1_eq] at h1eq; rw [ha2_eq] at h2eq
            have h4 := gen_anfCoeffAt_quad_prod_deg4 (S1 := hypRestrictAlt c.d S1 hH) (S2 := hypRestrictAlt c.d S2 hH)
              hqOrd a1 a2 ha1 ha2
            rw [← h1eq, ← h2eq, ← pullbackLin_mul] at h4
            change anfCoeffAt _ (pullbackLin (hypEmbed c.d hH γH) g') = _ at h4
            have hcard := gen_quad_card hqOrd
            rw [anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) hgH, hd4H] at h4
            exact absurd h4 (by decide)
          rcases hside with rfl | rfl
          · simp only [↓reduceIte] at hd4_true
            exact hkill_side α hα_pos hα_lt cα hcα_p2 hd4_true
          · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hd4_true
            exact hkill_side β hβ_pos hβ_lt cβ hcβ_p2 hd4_true
    | hkPlaneDeg3 α β part0 sel ker pivs dual frees fcombs wits =>
        rw [htw] at htw_ok
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htw_ok
        rcases htw_ok with ⟨⟨⟨⟨⟨⟨⟨hd4Zero, hα_lt0⟩, hβ_lt0⟩, hSw⟩, _⟩, hPart0⟩, hSelOrd⟩, ⟨⟨⟨hWitsLen, hDualComb⟩, hKerZero⟩, hRref⟩⟩
        have hα_lt : α < 2 ^ c.d := by simpa [Nat.shiftLeft_eq] using hα_lt0
        have hβ_lt : β < 2 ^ c.d := by simpa [Nat.shiftLeft_eq] using hβ_lt0
        rcases hrk2_hyps α β hα_lt hβ_lt hSw with hfT | ⟨hα_pos, hβ_pos, ⟨cα, hcα_p2⟩, ⟨cβ, hcβ_p2⟩⟩
        · exact hfT
        · exfalso
          -- Construct `g₀ = (q1 + l1₀) * (q2 + l2₀) ∈ polySubspace c.d 2` from `part0` and `hd4Zero`!
          let l1₀ : Fin c.d → ZMod 2 := natToVec c.d (part0 &&& ((1 <<< c.d) - 1))
          let l2₀ : Fin c.d → ZMod 2 := natToVec c.d ((part0 >>> c.d) &&& ((1 <<< c.d) - 1))
          let g₀ : F2Fun c.d := (quadFunOfAlt (natToAltMat c.d S1) + linForm l1₀) *
                                (quadFunOfAlt (natToAltMat c.d S2) + linForm l2₀)
          have hg₀_p3 : g₀ ∈ polySubspace c.d 3 :=
            quad_prod_mem_polySubspace_three_of_deg4Zero hd4Zero l1₀ l2₀
          have hg₀_p2 : g₀ ∈ polySubspace c.d 2 := by
            rw [mem_polySubspace_iff_f2Degree_le, f2Degree_le_iff]
            intro T hTne
            have hTle3 := f2Degree_le_iff.mp ((mem_polySubspace_iff_f2Degree_le _).mp hg₀_p3) T hTne
            by_contra hgt2
            have hcard3 : T.card = 3 := by omega
            let L := T.sort (· ≤ ·)
            have hLlen : L.length = 3 := by rw [Finset.length_sort, hcard3]
            have hLsorted : L.Pairwise (· < ·) := by
              have hle := Finset.pairwise_sort T (· ≤ ·)
              have hnd := Finset.sort_nodup T (· ≤ ·)
              rw [List.pairwise_iff_getElem]
              intro i j hi hj hij
              refine lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij) fun heq => ?_
              have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
              simp at this; omega
            let a : Fin c.d := L[0]'(by omega)
            let b : Fin c.d := L[1]'(by omega)
            let e : Fin c.d := L[2]'(by omega)
            have hab : a.val < b.val := List.pairwise_iff_getElem.mp hLsorted 0 1 (by omega) (by omega) (by omega)
            have hbe : b.val < e.val := List.pairwise_iff_getElem.mp hLsorted 1 2 (by omega) (by omega) (by omega)
            have hTeq : T = {a, b, e} := by
              ext x; rw [← Finset.mem_sort (· ≤ ·)]
              change x ∈ L ↔ x ∈ ({a, b, e} : Finset (Fin c.d))
              have hL3 : L = [a, b, e] := by
                cases hL : L with
                | nil => simp [hL] at hLlen
                | cons x0 t1 =>
                  cases t1 with
                  | nil => simp [hL] at hLlen
                  | cons x1 t2 =>
                    cases t2 with
                    | nil => simp [hL] at hLlen
                    | cons x2 t3 =>
                      cases t3 with
                      | nil => simp [a, b, e, hL]
                      | cons _ _ => simp [hL] at hLlen
              rw [hL3]; simp
            let tri : ℕ := a.val + (b.val <<< 4) + (e.val <<< 8)
            have htri_ord : tripleOrdered c.d tri = true := by
              have ha16 : a.val < 16 := by omega
              have hb16 : b.val < 16 := by omega
              have he16 : e.val < 16 := by omega
              have ha' : tri &&& 15 = a.val := by
                have hshift : (b.val <<< 4) + (e.val <<< 8) = (b.val + (e.val <<< 4)) * 2 ^ 4 := by
                  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]; ring
                dsimp only [tri]; rw [add_assoc, hshift, show (15 : ℕ) = 2 ^ 4 - 1 from rfl,
                  Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (show a.val < 2 ^ 4 by omega)]
              have hb' : (tri >>> 4) &&& 15 = b.val := by
                have hdiv : tri >>> 4 = b.val + (e.val <<< 4) := by
                  rw [Nat.shiftRight_eq_div_pow]; dsimp only [tri]
                  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
                  have : a.val + b.val * 2 ^ 4 + e.val * 2 ^ 8 = a.val + (b.val + e.val * 2 ^ 4) * 2 ^ 4 := by ring
                  rw [this, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (show a.val < 2 ^ 4 by omega), zero_add]
                rw [hdiv, show (15 : ℕ) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
                    Nat.shiftLeft_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (show b.val < 2 ^ 4 by omega)]
              have he' : (tri >>> 8) &&& 15 = e.val := by
                have hdiv : tri >>> 8 = e.val := by
                  rw [Nat.shiftRight_eq_div_pow]; dsimp only [tri]
                  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
                  have hlt8 : a.val + b.val * 2 ^ 4 < 2 ^ 8 := by omega
                  rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hlt8, zero_add]
                rw [hdiv, show (15 : ℕ) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show e.val < 2 ^ 4 by omega)]
              unfold tripleOrdered
              simp only [ha', hb', he', hab, hbe, e.isLt, decide_true, Bool.and_self]
            have htri_lt : tri < 4096 := by
              dsimp only [tri]; rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
            have hps := checkD3PartSol_sound hPart0 htri_ord htri_lt
            let vs0 : Fin ([S2, S1].length) → Fin c.d → ZMod 2 := fun j => if j.val = 0 then l1₀ else l2₀
            have hv0_eq : natToVec ([S2, S1].length * c.d) part0 = fun idx =>
                vs0 ⟨idx.val / c.d, Nat.div_lt_of_lt_mul (mul_comm _ c.d ▸ idx.isLt)⟩
                    ⟨idx.val % c.d, Nat.mod_lt _ hd_pos⟩ := by
              funext idx
              by_cases hlt : idx.val < c.d
              · have hq0 : idx.val / c.d = 0 := Nat.div_eq_of_lt hlt
                have hr0 : idx.val % c.d = idx.val := Nat.mod_eq_of_lt hlt
                simp only [vs0, hq0, ↓reduceIte, l1₀, natToVec, Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul,
                  Nat.testBit_two_pow_sub_one, hr0, hlt, decide_true, Bool.and_true]
              · have h2 : idx.val < 2 * c.d := idx.isLt
                have hq1 : idx.val / c.d = 1 := by
                  have hsplit : idx.val = c.d * 1 + (idx.val - c.d) := by omega
                  rw [hsplit, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega), add_zero]
                have hr1 : idx.val % c.d = idx.val - c.d := by
                  have hdm := Nat.div_add_mod idx.val c.d
                  rw [hq1, mul_one] at hdm; omega
                simp only [vs0, hq1, Nat.one_ne_zero, ↓reduceIte, l2₀, natToVec, Nat.testBit_and,
                  Nat.testBit_shiftRight, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, hr1,
                  show idx.val - c.d < c.d by omega, decide_true, Bool.and_true,
                  show c.d + (idx.val - c.d) = idx.val by omega]
            rw [hv0_eq, packD3Row_dotProduct htri_ord vs0] at hps
            change (∑ j : Fin 2, dotProduct (natToVec c.d (d3RowPacked ([S2, S1][j.val]) tri)) (vs0 j)) = _ at hps
            rw [Fin.sum_univ_two] at hps
            simp only [Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ, vs0,
              ↓reduceIte, Nat.one_ne_zero, d3RowPacked_dotProduct htri_ord, d3QuadMulQuad_z2 htri_ord] at hps
            have hT_tri : ({⟨tri &&& 15, by unfold tripleOrdered at htri_ord; simp only [Bool.and_eq_true, decide_eq_true_eq] at htri_ord; omega⟩,
                ⟨(tri >>> 4) &&& 15, by unfold tripleOrdered at htri_ord; simp only [Bool.and_eq_true, decide_eq_true_eq] at htri_ord; omega⟩,
                ⟨(tri >>> 8) &&& 15, by unfold tripleOrdered at htri_ord; simp only [Bool.and_eq_true, decide_eq_true_eq] at htri_ord; omega⟩} : Finset (Fin c.d)) = T := by
              have ha16 : a.val < 16 := by omega
              have hb16 : b.val < 16 := by omega
              have he16 : e.val < 16 := by omega
              have ha' : tri &&& 15 = a.val := by
                have hshift : (b.val <<< 4) + (e.val <<< 8) = (b.val + (e.val <<< 4)) * 2 ^ 4 := by
                  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]; ring
                dsimp only [tri]; rw [add_assoc, hshift, show (15 : ℕ) = 2 ^ 4 - 1 from rfl,
                  Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (show a.val < 2 ^ 4 by omega)]
              have hb' : (tri >>> 4) &&& 15 = b.val := by
                have hdiv : tri >>> 4 = b.val + (e.val <<< 4) := by
                  rw [Nat.shiftRight_eq_div_pow]; dsimp only [tri]
                  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
                  have : a.val + b.val * 2 ^ 4 + e.val * 2 ^ 8 = a.val + (b.val + e.val * 2 ^ 4) * 2 ^ 4 := by ring
                  rw [this, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (show a.val < 2 ^ 4 by omega), zero_add]
                rw [hdiv, show (15 : ℕ) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
                    Nat.shiftLeft_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (show b.val < 2 ^ 4 by omega)]
              have he' : (tri >>> 8) &&& 15 = e.val := by
                have hdiv : tri >>> 8 = e.val := by
                  rw [Nat.shiftRight_eq_div_pow]; dsimp only [tri]
                  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
                  have hlt8 : a.val + b.val * 2 ^ 4 < 2 ^ 8 := by omega
                  rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hlt8, zero_add]
                rw [hdiv, show (15 : ℕ) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show e.val < 2 ^ 4 by omega)]
              have h1 : ({⟨tri &&& 15, by unfold tripleOrdered at htri_ord; simp only [Bool.and_eq_true, decide_eq_true_eq] at htri_ord; omega⟩,
                  ⟨(tri >>> 4) &&& 15, by unfold tripleOrdered at htri_ord; simp only [Bool.and_eq_true, decide_eq_true_eq] at htri_ord; omega⟩,
                  ⟨(tri >>> 8) &&& 15, by unfold tripleOrdered at htri_ord; simp only [Bool.and_eq_true, decide_eq_true_eq] at htri_ord; omega⟩} : Finset (Fin c.d)) = {a, b, e} := by
                have hf1 : (⟨tri &&& 15, by unfold tripleOrdered at htri_ord; simp only [Bool.and_eq_true, decide_eq_true_eq] at htri_ord; omega⟩ : Fin c.d) = a := Fin.ext ha'
                have hf2 : (⟨(tri >>> 4) &&& 15, by unfold tripleOrdered at htri_ord; simp only [Bool.and_eq_true, decide_eq_true_eq] at htri_ord; omega⟩ : Fin c.d) = b := Fin.ext hb'
                have hf3 : (⟨(tri >>> 8) &&& 15, by unfold tripleOrdered at htri_ord; simp only [Bool.and_eq_true, decide_eq_true_eq] at htri_ord; omega⟩ : Fin c.d) = e := Fin.ext he'
                rw [hf1, hf2, hf3]
              exact h1.trans hTeq.symm
            rw [hT_tri] at hps
            have hg₀_exp : g₀ = quadFunOfAlt (natToAltMat c.d S1) * quadFunOfAlt (natToAltMat c.d S2) +
                quadFunOfAlt (natToAltMat c.d S2) * linForm l1₀ +
                quadFunOfAlt (natToAltMat c.d S1) * linForm l2₀ +
                linForm l1₀ * linForm l2₀ := by
              funext t; simp only [g₀, Pi.add_apply, Pi.mul_apply]; ring
            have hzero : anfCoeffAt T g₀ = 0 := by
              rw [hg₀_exp, map_add, map_add, map_add,
                  anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) (linForm_mul_linForm_mem_polySubspace_two l1₀ l2₀),
                  add_zero, add_assoc, hps, MulMCFiniteLadder.z2_add_self]
            rw [← boolFunToZ2_f2ToBool g₀, anfCoeffAt_boolFunToZ2] at hzero
            exact hTne hzero
          -- Now `δ = (l1 + l1₀, l2 + l2₀)` satisfies the homogeneous `(H_α, H_β)` deg-3 system!
          let δ1 : Fin c.d → ZMod 2 := l1 + l1₀
          let δ2 : Fin c.d → ZMod 2 := l2 + l2₀
          have hdiff_p2_H : ∀ (hH : ℕ) (hH_pos : 0 < hH) (hH_lt : hH < 2 ^ c.d) (γH : Bool),
              pullbackLin (hypEmbed c.d hH γH) g' ∈ polySubspace (c.d - 1) 2 →
              pullbackLin (hypEmbed c.d hH γH) (quadFunOfAlt (natToAltMat c.d S2)) * pullbackLin (hypEmbed c.d hH γH) (linForm δ1) +
              pullbackLin (hypEmbed c.d hH γH) (quadFunOfAlt (natToAltMat c.d S1)) * pullbackLin (hypEmbed c.d hH γH) (linForm δ2) ∈ polySubspace (c.d - 1) 2 := by
            intro hH hH_pos hH_lt γH hgH
            have hg₀H : pullbackLin (hypEmbed c.d hH γH) g₀ ∈ polySubspace (c.d - 1) 2 :=
              pullbackLin_mem_polySubspace (hypEmbed_isAffineMap hH_pos hH_lt γH) hg₀_p2
            have hllH : pullbackLin (hypEmbed c.d hH γH) (linForm l1 * linForm l2 + linForm l1₀ * linForm l2₀) ∈ polySubspace (c.d - 1) 2 :=
              pullbackLin_mem_polySubspace (hypEmbed_isAffineMap hH_pos hH_lt γH)
                (Submodule.add_mem _ (linForm_mul_linForm_mem_polySubspace_two _ _) (linForm_mul_linForm_mem_polySubspace_two _ _))
            have heqH : pullbackLin (hypEmbed c.d hH γH) (quadFunOfAlt (natToAltMat c.d S2)) * pullbackLin (hypEmbed c.d hH γH) (linForm δ1) +
                  pullbackLin (hypEmbed c.d hH γH) (quadFunOfAlt (natToAltMat c.d S1)) * pullbackLin (hypEmbed c.d hH γH) (linForm δ2) =
                pullbackLin (hypEmbed c.d hH γH) g' + pullbackLin (hypEmbed c.d hH γH) g₀ +
                pullbackLin (hypEmbed c.d hH γH) (linForm l1 * linForm l2 + linForm l1₀ * linForm l2₀) := by
              rw [← pullbackLin_mul, ← pullbackLin_mul, ← map_add, ← map_add, ← map_add]
              congr 1
              have hlin1 : linForm δ1 = linForm l1 + linForm l1₀ := by funext t; simp [δ1, linForm, add_mul, Finset.sum_add_distrib]
              have hlin2 : linForm δ2 = linForm l2 + linForm l2₀ := by funext t; simp [δ2, linForm, add_mul, Finset.sum_add_distrib]
              rw [hlin1, hlin2]
              funext t; simp only [g', g₀, Pi.add_apply, Pi.mul_apply]
              have h2a := MulMCFiniteLadder.z2_add_self (quadFunOfAlt (natToAltMat c.d S1) t * quadFunOfAlt (natToAltMat c.d S2) t)
              have h2b := MulMCFiniteLadder.z2_add_self (linForm l1 t * linForm l2 t)
              have h2c := MulMCFiniteLadder.z2_add_self (linForm l1₀ t * linForm l2₀ t)
              calc _ = _ + (quadFunOfAlt (natToAltMat c.d S1) t * quadFunOfAlt (natToAltMat c.d S2) t +
                            quadFunOfAlt (natToAltMat c.d S1) t * quadFunOfAlt (natToAltMat c.d S2) t) +
                           (linForm l1 t * linForm l2 t + linForm l1 t * linForm l2 t) +
                           (linForm l1₀ t * linForm l2₀ t + linForm l1₀ t * linForm l2₀ t) := by
                             rw [h2a, h2b, h2c, add_zero, add_zero, add_zero]
                _ = _ := by ring
            rw [heqH]
            exact Submodule.add_mem _ (Submodule.add_mem _ hgH hg₀H) hllH
          have hda := hdiff_p2_H α hα_pos hα_lt cα hcα_p2
          have hdb := hdiff_p2_H β hβ_pos hβ_lt cβ hcβ_p2
          let δVec : Fin (2 * c.d) → ZMod 2 := fun i =>
            if h : i.val < c.d then δ1 ⟨i.val, h⟩ else δ2 ⟨i.val - c.d, by omega⟩
          let S1_a := hypRestrictAlt c.d S1 α
          let S2_a := hypRestrictAlt c.d S2 α
          let S1_b := hypRestrictAlt c.d S1 β
          let S2_b := hypRestrictAlt c.d S2 β
          let rows := sel.map fun (side, tri) =>
            if side == 0 then
              hypD3RowOverL c.d α (d3RowPacked S2_a tri) ||| (hypD3RowOverL c.d α (d3RowPacked S1_a tri) <<< c.d)
            else
              hypD3RowOverL c.d β (d3RowPacked S2_b tri) ||| (hypD3RowOverL c.d β (d3RowPacked S1_b tri) <<< c.d)
          have hdp_pair : ∀ (r1 r2 : ℕ), r1 < 2 ^ c.d →
              dotProduct (natToVec (2 * c.d) (r1 ||| (r2 <<< c.d))) δVec =
                dotProduct (natToVec c.d r1) δ1 + dotProduct (natToVec c.d r2) δ2 := by
            intro r1 r2 hr1
            unfold dotProduct
            have hsplit : (∑ i : Fin (2 * c.d), natToVec (2 * c.d) (r1 ||| (r2 <<< c.d)) i * δVec i) =
                (∑ i : Fin c.d, natToVec (2 * c.d) (r1 ||| (r2 <<< c.d)) ⟨i.val, by omega⟩ * δVec ⟨i.val, by omega⟩) +
                (∑ i : Fin c.d, natToVec (2 * c.d) (r1 ||| (r2 <<< c.d)) ⟨c.d + i.val, by omega⟩ * δVec ⟨c.d + i.val, by omega⟩) := by
              have h2d : 2 * c.d = c.d + c.d := by omega
              have h1 : (∑ i : Fin (2 * c.d), natToVec (2 * c.d) (r1 ||| (r2 <<< c.d)) i * δVec i) =
                  ∑ j : Fin (c.d + c.d), natToVec (2 * c.d) (r1 ||| (r2 <<< c.d)) ⟨j.val, by omega⟩ * δVec ⟨j.val, by omega⟩ :=
                Finset.sum_equiv (finCongr h2d) (fun _ => by simp) fun i _ => rfl
              rw [h1, Fin.sum_univ_add]
              rfl
            rw [hsplit]
            congr 1
            · refine Finset.sum_congr rfl fun i _ => ?_
              have hlt : i.val < c.d := i.isLt
              simp only [natToVec, δVec, hlt, ↓reduceDIte, Nat.testBit_or, Nat.testBit_shiftLeft,
                show ¬ c.d ≤ i.val by omega, decide_false, Bool.false_and, Bool.or_false]
            · refine Finset.sum_congr rfl fun i _ => ?_
              have hge : ¬ c.d + i.val < c.d := by omega
              have hr1f : r1.testBit (c.d + i.val) = false :=
                Nat.testBit_lt_two_pow (lt_of_lt_of_le hr1 (Nat.pow_le_pow_right (by omega) (by omega)))
              simp only [natToVec, δVec, hge, ↓reduceDIte, show c.d + i.val - c.d = i.val by omega,
                Nat.testBit_or, hr1f, Bool.false_or, Nat.testBit_shiftLeft, show c.d ≤ c.d + i.val by omega,
                decide_true, Bool.true_and]
          have hhypRow_lt : ∀ hH rH, hypD3RowOverL c.d hH rH < 2 ^ c.d := by
            intro hH rH
            have hgo : ∀ (m acc : ℕ), m ≤ c.d → acc < 2 ^ c.d → hypD3RowOverLGo c.d hH rH m acc < 2 ^ c.d := by
              intro m; induction m with
              | zero => intro acc _ hacc; exact hacc
              | succ m ih =>
                  intro acc hm hacc; simp only [hypD3RowOverLGo]
                  apply ih _ (by omega)
                  split_ifs
                  · exact Nat.or_lt_two_pow hacc (by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega))
                  · exact hacc
            exact hgo c.d 0 le_rfl (Nat.two_pow_pos c.d)
          have hrows_zero : ∀ r ∈ rows, dotProduct (natToVec (2 * c.d) r) δVec = 0 := by
            intro r hr
            rcases List.mem_map.mp hr with ⟨⟨side, tri⟩, hmem, rfl⟩
            have hord := List.all_eq_true.mp hSelOrd (side, tri) hmem
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hord
            rcases hord with ⟨hside, htri⟩
            rcases hside with rfl | rfl
            · simp only [beq_self_eq_true, ↓reduceIte]
              rw [hdp_pair _ _ (hhypRow_lt _ _),
                  hypD3RowOverL_dotProduct (by omega) hα_pos hα_lt cα htri δ1,
                  hypD3RowOverL_dotProduct (by omega) hα_pos hα_lt cα htri δ2, ← map_add]
              exact gen_anfCoeffAt_triple_eq_zero htri hda
            · simp only [show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
              rw [hdp_pair _ _ (hhypRow_lt _ _),
                  hypD3RowOverL_dotProduct (by omega) hβ_pos hβ_lt cβ htri δ1,
                  hypD3RowOverL_dotProduct (by omega) hβ_pos hβ_lt cβ htri δ2, ← map_add]
              exact gen_anfCoeffAt_triple_eq_zero htri hdb
          have hdual_zero : ∀ E ∈ dual, dotProduct (natToVec (2 * c.d) E) δVec = 0 := by
            intro E hE
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hE
            let w := wits[i]'(by omega)
            have hpw : (dual[i], w) ∈ dual.zip wits :=
              List.mem_iff_getElem.mpr ⟨i, by simp [hWitsLen, hi], by simp [w]⟩
            have hEw : xorList rows w 0 = dual[i] := by
              simpa only [rows, beq_iff_eq] using List.all_eq_true.mp hDualComb (dual[i], w) hpw
            rw [← hEw]
            have hfold : ∀ (l : List Nat) (m acc : ℕ),
                (∀ x ∈ l, dotProduct (natToVec (2 * c.d) x) δVec = 0) →
                dotProduct (natToVec (2 * c.d) acc) δVec = 0 →
                dotProduct (natToVec (2 * c.d) (xorList l m acc)) δVec = 0 := by
              intro l; induction l with
              | nil => intro m acc _ hacc; exact hacc
              | cons r rs ih =>
                  intro m acc hr hacc; simp only [xorList]
                  split_ifs
                  · exact hacc
                  · exact ih (m >>> 1) _ (fun x hx => hr x (List.mem_cons_of_mem _ hx))
                      (by rw [natToVec_xor, add_dotProduct, hacc, hr r (List.mem_cons_self ..), add_zero])
                  · exact ih (m >>> 1) _ (fun x hx => hr x (List.mem_cons_of_mem _ hx)) hacc
            exact hfold rows w 0 hrows_zero (by rw [natToVec_zero, zero_dotProduct])
          have hδ_mem := checkRrefDual_sound hRref hdual_zero
          -- Every `v ∈ span(ker)` has `deg_3(S2 · v1 + S1 · v2) = 0` on ALL of `𝔽₂^d`, hence `g' + g₀ ∈ Poly_2`!
          have hdiff_deg3_zero : ∀ tri, tripleOrdered c.d tri = true → tri < 4096 →
              dotProduct (natToVec (2 * c.d) (packD3Row c.d [S2, S1] tri)) δVec = 0 := by
            intro tri htri htri_lt
            refine Submodule.span_induction
              (p := fun v _ => dotProduct (natToVec (2 * c.d) (packD3Row c.d [S2, S1] tri)) v = 0)
              ?_ ?_ ?_ ?_ hδ_mem
            · rintro _ ⟨i, rfl⟩
              have hvk := List.all_eq_true.mp hKerZero ker[i.val] (List.getElem_mem i.isLt)
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hvk
              have hps := checkD3PartSol_sound hvk.2 htri htri_lt
              simpa using hps
            · simp [dotProduct_zero]
            · intro u v _ _ hu hv; rw [dotProduct_add, hu, hv, add_zero]
            · intro r u _ hu; rw [dotProduct_smul, smul_eq_mul, hu, mul_zero]
          have hg'_p3 : g' ∈ polySubspace c.d 3 :=
            quad_prod_mem_polySubspace_three_of_deg4Zero hd4Zero l1 l2
          apply hg'_notP2
          rw [mem_polySubspace_iff_f2Degree_le, f2Degree_le_iff]
          intro T hTne
          have hTle3 := f2Degree_le_iff.mp ((mem_polySubspace_iff_f2Degree_le _).mp hg'_p3) T hTne
          by_contra hgt2
          have hcard3 : T.card = 3 := by omega
          let L := T.sort (· ≤ ·)
          have hLlen : L.length = 3 := by rw [Finset.length_sort, hcard3]
          have hLsorted : L.Pairwise (· < ·) := by
            have hle := Finset.pairwise_sort T (· ≤ ·)
            have hnd := Finset.sort_nodup T (· ≤ ·)
            rw [List.pairwise_iff_getElem]
            intro i j hi hj hij
            refine lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij) fun heq => ?_
            have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
            simp at this; omega
          let a : Fin c.d := L[0]'(by omega)
          let b : Fin c.d := L[1]'(by omega)
          let e : Fin c.d := L[2]'(by omega)
          have hab : a.val < b.val := List.pairwise_iff_getElem.mp hLsorted 0 1 (by omega) (by omega) (by omega)
          have hbe : b.val < e.val := List.pairwise_iff_getElem.mp hLsorted 1 2 (by omega) (by omega) (by omega)
          have hTeq : T = {a, b, e} := by
            ext x; rw [← Finset.mem_sort (· ≤ ·)]
            change x ∈ L ↔ x ∈ ({a, b, e} : Finset (Fin c.d))
            have hL3 : L = [a, b, e] := by
              cases hL : L with
              | nil => simp [hL] at hLlen
              | cons x0 t1 =>
                cases t1 with
                | nil => simp [hL] at hLlen
                | cons x1 t2 =>
                  cases t2 with
                  | nil => simp [hL] at hLlen
                  | cons x2 t3 =>
                    cases t3 with
                    | nil => simp [a, b, e, hL]
                    | cons _ _ => simp [hL] at hLlen
            rw [hL3]; simp
          let tri : ℕ := a.val + (b.val <<< 4) + (e.val <<< 8)
          have ha16 : a.val < 16 := by omega
          have hb16 : b.val < 16 := by omega
          have he16 : e.val < 16 := by omega
          have ha' : tri &&& 15 = a.val := by
            have hshift : (b.val <<< 4) + (e.val <<< 8) = (b.val + (e.val <<< 4)) * 2 ^ 4 := by
              rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]; ring
            dsimp only [tri]; rw [add_assoc, hshift, show (15 : ℕ) = 2 ^ 4 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (show a.val < 2 ^ 4 by omega)]
          have hb' : (tri >>> 4) &&& 15 = b.val := by
            have hdiv : tri >>> 4 = b.val + (e.val <<< 4) := by
              rw [Nat.shiftRight_eq_div_pow]; dsimp only [tri]
              rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
              have : a.val + b.val * 2 ^ 4 + e.val * 2 ^ 8 = a.val + (b.val + e.val * 2 ^ 4) * 2 ^ 4 := by ring
              rw [this, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (show a.val < 2 ^ 4 by omega), zero_add]
            rw [hdiv, show (15 : ℕ) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
                Nat.shiftLeft_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (show b.val < 2 ^ 4 by omega)]
          have he' : (tri >>> 8) &&& 15 = e.val := by
            have hdiv : tri >>> 8 = e.val := by
              rw [Nat.shiftRight_eq_div_pow]; dsimp only [tri]
              rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
              have hlt8 : a.val + b.val * 2 ^ 4 < 2 ^ 8 := by omega
              rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hlt8, zero_add]
            rw [hdiv, show (15 : ℕ) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show e.val < 2 ^ 4 by omega)]
          have htri_ord : tripleOrdered c.d tri = true := by
            unfold tripleOrdered; simp only [ha', hb', he', hab, hbe, e.isLt, decide_true, Bool.and_self]
          have htri_lt : tri < 4096 := by dsimp only [tri]; rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
          have hdp0 := hdiff_deg3_zero tri htri_ord htri_lt
          let vsD : Fin ([S2, S1].length) → Fin c.d → ZMod 2 := fun j => if j.val = 0 then δ1 else δ2
          have hδ_eq : δVec = fun idx =>
              vsD ⟨idx.val / c.d, Nat.div_lt_of_lt_mul (mul_comm _ c.d ▸ idx.isLt)⟩
                  ⟨idx.val % c.d, Nat.mod_lt _ hd_pos⟩ := by
            funext idx
            by_cases hlt : idx.val < c.d
            · have hq0 : idx.val / c.d = 0 := Nat.div_eq_of_lt hlt
              have hr0 : idx.val % c.d = idx.val := Nat.mod_eq_of_lt hlt
              simp [δVec, vsD, hlt, hq0, hr0]
            · have h2 : idx.val < 2 * c.d := idx.isLt
              have hq1 : idx.val / c.d = 1 := by
                have hsplit : idx.val = c.d * 1 + (idx.val - c.d) := by omega
                rw [hsplit, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega), add_zero]
              have hr1 : idx.val % c.d = idx.val - c.d := by
                have hdm := Nat.div_add_mod idx.val c.d
                rw [hq1, mul_one] at hdm; omega
              simp [δVec, vsD, hlt, hq1, hr1]
          rw [hδ_eq] at hdp0
          have hdp_eq := packD3Row_dotProduct (Ss := [S2, S1]) htri_ord vsD
          have hdp0' : (∑ j : Fin 2, dotProduct (natToVec c.d (d3RowPacked ([S2, S1][j.val]) tri)) (vsD j)) = 0 :=
            hdp_eq.symm.trans hdp0
          rw [Fin.sum_univ_two] at hdp0'
          simp only [Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ, vsD,
            ↓reduceIte, Nat.one_ne_zero, d3RowPacked_dotProduct htri_ord] at hdp0'
          have hT_tri : ({⟨tri &&& 15, by omega⟩, ⟨(tri >>> 4) &&& 15, by omega⟩, ⟨(tri >>> 8) &&& 15, by omega⟩} : Finset (Fin c.d)) = T := by
            have h1 : ({⟨tri &&& 15, by omega⟩, ⟨(tri >>> 4) &&& 15, by omega⟩, ⟨(tri >>> 8) &&& 15, by omega⟩} : Finset (Fin c.d)) = {a, b, e} := by
              have hf1 : (⟨tri &&& 15, by omega⟩ : Fin c.d) = a := Fin.ext ha'
              have hf2 : (⟨(tri >>> 4) &&& 15, by omega⟩ : Fin c.d) = b := Fin.ext hb'
              have hf3 : (⟨(tri >>> 8) &&& 15, by omega⟩ : Fin c.d) = e := Fin.ext he'
              rw [hf1, hf2, hf3]
            exact h1.trans hTeq.symm
          rw [hT_tri] at hdp0'
          have hgg0 : g' + g₀ = quadFunOfAlt (natToAltMat c.d S2) * linForm δ1 +
              quadFunOfAlt (natToAltMat c.d S1) * linForm δ2 +
              (linForm l1 * linForm l2 + linForm l1₀ * linForm l2₀) := by
            have hlin1 : linForm δ1 = linForm l1 + linForm l1₀ := by funext t; simp [δ1, linForm, add_mul, Finset.sum_add_distrib]
            have hlin2 : linForm δ2 = linForm l2 + linForm l2₀ := by funext t; simp [δ2, linForm, add_mul, Finset.sum_add_distrib]
            rw [hlin1, hlin2]; funext t; simp only [g', g₀, Pi.add_apply, Pi.mul_apply]
            have hid : ∀ s1 s2 x1 x2 y1 y2 : ZMod 2,
                (s1 + x1) * (s2 + x2) + (s1 + y1) * (s2 + y2) =
                s2 * (x1 + y1) + s1 * (x2 + y2) + (x1 * x2 + y1 * y2) := by decide
            exact hid _ _ _ _ _ _
          have hzero : anfCoeffAt T g' = 0 := by
            have h1 : anfCoeffAt T (g' + g₀) = 0 := by
              rw [hgg0, map_add, map_add, hdp0', zero_add,
                  anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
                    (Submodule.add_mem _ (linForm_mul_linForm_mem_polySubspace_two _ _) (linForm_mul_linForm_mem_polySubspace_two _ _))]
            rw [map_add, anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) hg₀_p2, add_zero] at h1
            exact h1
          rw [← boolFunToZ2_f2ToBool g', anfCoeffAt_boolFunToZ2] at hzero
          exact hTne hzero

set_option maxHeartbeats 800000 in
private theorem gen_plane_typeL (c : GenProfileCert) (pp : GenPlaneProf)
    (hd_pos : 0 < c.d) (hd8 : c.d ≤ 8) (hd16 : c.d ≤ 16) (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hBank : c.matBank.allValid c.d c.r1 c.basisS = true)
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hRk2Indep : (spanList (c.rk2Basis.map (·.1)) [0]).tail!.all (· != 0) = true)
    (hQpLt : ∀ m ∈ pp.qprime, m < 2 ^ c.r1)
    (hDualEq : pp.qtDual.foldl (fun acc H => acc &&& (((1 <<< (1 <<< c.r1)) - 1) ^^^ xorList ((List.range c.r1).map (bitTT c.r1)) H 0))
        ((1 <<< (1 <<< c.r1)) - 1) = spanTT (c.rk2Basis.map (·.1) ++ pp.qprime))
    (hchkPP : checkGenPlaneProf c (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1)))
      ((List.range c.r1).map (bitTT c.r1)) ((1 <<< (1 <<< c.r1)) - 1) pp = true)
    (hi1_pos : 0 < pp.i1) (hi12 : pp.i1 < pp.i2) (hi2x : pp.i2 < pp.i1 ^^^ pp.i2)
    (hi12x_lt : pp.i1 ^^^ pp.i2 < 2 ^ c.rk2Basis.length)
    (hi1_lt : pp.i1 < 2 ^ c.rk2Basis.length) (hi2_lt : pp.i2 < 2 ^ c.rk2Basis.length)
    {l1 l2 : Fin c.d → ZMod 2}
    (hg'_notP2 :
      (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i1 0) 0)) + linForm l1) *
      (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i2 0) 0)) + linForm l2) ∉ polySubspace c.d 2)
    {x₀ y₀ f : F2Fun c.d}
    (hx₀ : x₀ ∈ genQtrapSpace c pp.qprime) (hy₀ : y₀ ∈ genQtrapSpace c pp.qprime)
    (hfA : f ∈ genAmbientSubspace c)
    (heq : x₀ * y₀ = f +
      (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i1 0) 0)) + linForm l1) *
      (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i2 0) 0)) + linForm l2)) :
    f ∈ genQtrapSpace c pp.qprime := by
  let eTT := mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))
  let allOnes := (1 <<< (1 <<< c.r1)) - 1
  let rk2Masks := c.rk2Basis.map (·.1)
  let qt := rk2Masks ++ pp.qprime
  let q1 := xorList rk2Masks pp.i1 0
  let q2 := xorList rk2Masks pp.i2 0
  let S1 := xorList c.basisS q1 0
  let S2 := xorList c.basisS q2 0
  let g' : F2Fun c.d := (quadFunOfAlt (natToAltMat c.d S1) + linForm l1) *
                        (quadFunOfAlt (natToAltMat c.d S2) + linForm l2)
  have hA_le_P2 : genAmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  unfold checkGenPlaneProf at hchkPP
  dsimp only at hchkPP
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchkPP
  rcases hchkPP with ⟨⟨⟨⟨⟨_, _⟩, hokD4⟩, hokSame⟩, hokInter1⟩, hokDisj⟩
  -- Nonzero & distinctness of `q1, q2` from `hRk2Indep`!
  have hrk2_nz : ∀ i : ℕ, 0 < i → i < 2 ^ rk2Masks.length → xorList rk2Masks i 0 ≠ 0 := by
    intro i hi_pos hi_lt
    have hlen : (spanList rk2Masks [0]).length = 2 ^ rk2Masks.length := spanList_length rk2Masks
    have hmem_tail : xorList rk2Masks i 0 ∈ (spanList rk2Masks [0]).tail! := by
      have hget : (spanList rk2Masks [0])[i]'(by omega) = xorList rk2Masks i 0 := spanList_getElem rk2Masks i hi_lt
      cases i with
      | zero => omega
      | succ k =>
          cases hsp : spanList rk2Masks [0] with
          | nil => simp [hsp] at hlen; have := Nat.two_pow_pos rk2Masks.length; omega
          | cons hd tl =>
              simp only [List.tail!_cons]
              have hget' : tl[k]'(by simp [hsp] at hlen; omega) = xorList rk2Masks (k + 1) 0 := by
                simpa [hsp] using hget
              rw [← hget']; exact List.getElem_mem _
    exact bne_iff_ne.mp (List.all_eq_true.mp hRk2Indep _ hmem_tail)
  have hq1_ne0 : q1 ≠ 0 := hrk2_nz pp.i1 hi1_pos (by simpa [rk2Masks] using hi1_lt)
  have hq2_ne0 : q2 ≠ 0 := hrk2_nz pp.i2 (by omega) (by simpa [rk2Masks] using hi2_lt)
  have hq12_ne : q1 ≠ q2 := by
    intro heq12
    have hxor0 : xorList rk2Masks (pp.i1 ^^^ pp.i2) 0 = 0 := by
      rw [xorList_xor]; dsimp only [q1, q2] at heq12; rw [heq12, Nat.xor_self]
    exact hrk2_nz (pp.i1 ^^^ pp.i2) (by omega) (by simpa [rk2Masks] using hi12x_lt) hxor0
  have hmem_T_of_sp : ∀ q, q ∈ (spanList qt [0]).tail! →
      ∀ l : Fin c.d → ZMod 2, quadFunOfAlt (natToAltMat c.d (xorList c.basisS q 0)) + linForm l ∈ genQtrapSpace c pp.qprime := by
    intro q hq l
    have hq_mem : q ∈ spanList qt [0] := by
      have hne : spanList qt [0] ≠ [] := by
        intro h0; have hlen := spanList_length qt; rw [h0] at hlen
        have := Nat.two_pow_pos qt.length; simp at hlen; omega
      cases hsp : spanList qt [0] with
      | nil => exact absurd hsp hne
      | cons hd tl => rw [hsp] at hq; exact List.mem_cons_of_mem hd hq
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hq_mem
    have hidx_lt : idx < 2 ^ qt.length := by rw [spanList_length] at hidx; exact hidx
    rw [spanList_getElem qt idx hidx_lt, genQtrapSpace, gen_mem_quadSpan_iff]
    refine ⟨idx, by rw [genQtP, List.length_map]; exact hidx_lt, linForm l, linForm_mem_affineSubspace l, ?_⟩
    rw [genQtP, xorList_xorList_map]
    have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
    rw [hx0, Nat.zero_xor]
  -- Shared Branch-4a (`b4Same`), Branch-4b (`b4Inter1`), and Branch-4c (`b4Disjoint`) helper for L2!
  have hkill_L2 : ∀ (q3 q4 : ℕ), q3 ∈ (spanList qt [0]).tail! → q4 ∈ (spanList qt [0]).tail! →
      0 < q3 → q3 < q4 → q4 < q3 ^^^ q4 →
      ∀ (l3 l4 : Fin c.d → ZMod 2) (f₂ : F2Fun c.d),
        f₂ ∈ genAmbientSubspace c →
        (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q3 0)) + linForm l3) *
        (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q4 0)) + linForm l4) = f₂ + g' →
        (samePlane3 q1 q2 q3 q4 = true ∨
         pp.b4Inter1.any (fun e => samePlane3 e.qa e.qd q3 q4) = true ∨
         pp.b4Disjoint.any (fun e => match e with | .incons a b _ => samePlane3 a b q3 q4 | .sols a b _ _ _ _ _ _ _ _ _ => samePlane3 a b q3 q4) = true) →
        f₂ ∈ genQtrapSpace c pp.qprime := by
    intro q3 q4 hq3_sp hq4_sp hq3_pos hq34 hq4x l3 l4 f₂ hf₂A heq2 hcases
    let S3 := xorList c.basisS q3 0
    let S4 := xorList c.basisS q4 0
    rcases hcases with hsame_pl | hinter1 | hdisj
    · -- Branch 4a (`b4Same`): same 2-plane `{q1, q2, q1 ^^^ q2}`!
      obtain ⟨l1', l2', c1, c2, c3, hreb⟩ :=
        gen_rebasis_pair (basisS := c.basisS) (by omega) (by omega) (by omega) hq1_ne0 hq2_ne0 hq12_ne hsame_pl l3 l4
      let x34 : F2Fun c.d := quadFunOfAlt (natToAltMat c.d S3) + linForm l3
      let y34 : F2Fun c.d := quadFunOfAlt (natToAltMat c.d S4) + linForm l4
      let rem : F2Fun c.d := c1 • x34 + c2 • y34 + constFun c3
      have hremT : rem ∈ genQtrapSpace c pp.qprime :=
        Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (hmem_T_of_sp q3 hq3_sp l3))
          (Submodule.smul_mem _ _ (hmem_T_of_sp q4 hq4_sp l4)))
          (Submodule.mem_sup_left (constFun_mem_affineSubspace _))
      let f' : F2Fun c.d := f₂ + rem
      have hf'A : f' ∈ genAmbientSubspace c := Submodule.add_mem _ hf₂A (gen_qtrap_le_ambient c pp.qprime hremT)
      have hf'_to_f2 : f' ∈ genQtrapSpace c pp.qprime → f₂ ∈ genQtrapSpace c pp.qprime := fun hf'T => by
        have : f₂ = f' + rem := by dsimp only [f']; rw [add_assoc, f2fun_add_self, add_zero]
        exact this ▸ Submodule.add_mem _ hf'T hremT
      apply hf'_to_f2
      have heq' : (quadFunOfAlt (natToAltMat c.d S1) + linForm l1') *
          (quadFunOfAlt (natToAltMat c.d S2) + linForm l2') = f' + g' := by
        have hreb' : x34 * y34 = (quadFunOfAlt (natToAltMat c.d S1) + linForm l1') *
            (quadFunOfAlt (natToAltMat c.d S2) + linForm l2') + rem := hreb
        funext t
        have h1 := congrFun heq2 t; have h2 := congrFun hreb' t
        simp only [f', g', Pi.add_apply, Pi.mul_apply] at h1 h2 ⊢
        have hr := MulMCFiniteLadder.z2_add_self (rem t)
        calc _ = (_ + rem t) + rem t := by rw [add_assoc, hr, add_zero]
          _ = x34 t * y34 t + rem t := by rw [← h2]
          _ = _ := by simp only [x34, y34, S3, S4, Pi.add_apply]; rw [h1]; ring
      let m1 : Fin c.d → ZMod 2 := l1 + l1'
      let m2 : Fin c.d → ZMod 2 := l2 + l2'
      have hlinM1 : linForm m1 = linForm l1 + linForm l1' := by funext t; simp [m1, linForm, add_mul, Finset.sum_add_distrib]
      have hlinM2 : linForm m2 = linForm l2 + linForm l2' := by funext t; simp [m2, linForm, add_mul, Finset.sum_add_distrib]
      have hlinL2' : linForm (l2 + m2) = linForm l2' := by
        funext t; simp only [m2, linForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        rw [← add_assoc, MulMCFiniteLadder.z2_add_self, zero_add]
      have hf'_decomp : f' = quadFunOfAlt (natToAltMat c.d S2) * linForm m1 +
          quadFunOfAlt (natToAltMat c.d S1) * linForm m2 +
          linForm m1 * linForm (l2 + m2) + linForm m2 * linForm l1 := by
        funext t
        have ht := congrFun heq' t; have hm1t := congrFun hlinM1 t; have hm2t := congrFun hlinM2 t; have hl2't := congrFun hlinL2' t
        simp only [g', Pi.add_apply, Pi.mul_apply] at ht hm1t hm2t hl2't ⊢
        have h2z : ∀ x : ZMod 2, x + x = 0 := MulMCFiniteLadder.z2_add_self
        have hgt : f' t = (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1' t) *
            (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2' t) +
            (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
            (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t) := by
          calc f' t = (f' t + (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
                (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t)) +
                (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
                (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t) := by rw [add_assoc, h2z, add_zero]
            _ = _ := by rw [← ht]
        rw [hgt, hm1t, hm2t, hl2't]
        have hid : ∀ a b c1 c2 d1 d2 : ZMod 2,
            (a + d1) * (b + d2) + (a + c1) * (b + c2) =
            b * (c1 + d1) + a * (c2 + d2) + (c1 + d1) * d2 + (c2 + d2) * c1 := by decide
        exact hid _ _ _ _ _ _
      by_cases hm0 : m1 = 0 ∧ m2 = 0
      · rcases hm0 with ⟨hm1_0, hm2_0⟩
        have hf0 : f' = 0 := by rw [hf'_decomp, hm1_0, hm2_0, linForm_zero]; simp
        rw [hf0]; exact Submodule.zero_mem _
      · simp only [Bool.and_eq_true] at hokSame
        rcases hokSame with ⟨⟨hHomS, hSolCov⟩, hSolAll⟩
        have hdeg3_P2 : quadFunOfAlt (natToAltMat c.d S2) * linForm m1 +
            quadFunOfAlt (natToAltMat c.d S1) * linForm m2 ∈ polySubspace c.d 2 := by
          have h1 : quadFunOfAlt (natToAltMat c.d S2) * linForm m1 +
              quadFunOfAlt (natToAltMat c.d S1) * linForm m2 =
              f' + linForm m1 * linForm (l2 + m2) + linForm m2 * linForm l1 := by
            rw [hf'_decomp]; funext t; simp only [Pi.add_apply, Pi.mul_apply]
            have h2 := MulMCFiniteLadder.z2_add_self (linForm m1 t * linForm (l2 + m2) t + linForm m2 t * linForm l1 t)
            calc _ = _ + ((linForm m1 t * linForm (l2 + m2) t + linForm m2 t * linForm l1 t) +
                          (linForm m1 t * linForm (l2 + m2) t + linForm m2 t * linForm l1 t)) := by rw [h2, add_zero]
              _ = _ := by ring
          rw [h1]
          exact Submodule.add_mem _ (Submodule.add_mem _ (hA_le_P2 hf'A)
            (linForm_mul_linForm_mem_polySubspace_two _ _)) (linForm_mul_linForm_mem_polySubspace_two _ _)
        let vs2 : Fin ([S2, S1].length) → Fin c.d → ZMod 2 := fun j => if j.val = 0 then m1 else m2
        let v2 : Fin ([S2, S1].length * c.d) → ZMod 2 := fun idx =>
          vs2 ⟨idx.val / c.d, Nat.div_lt_of_lt_mul (mul_comm _ c.d ▸ idx.isLt)⟩
              ⟨idx.val % c.d, Nat.mod_lt _ hd_pos⟩
        have hv2_zero : ∀ tri, tripleOrdered c.d tri = true →
            dotProduct (natToVec ([S2, S1].length * c.d) (packD3Row c.d [S2, S1] tri)) v2 = 0 := by
          intro tri htri
          have hdp := packD3Row_dotProduct (Ss := [S2, S1]) htri vs2
          change dotProduct (natToVec ([S2, S1].length * c.d) (packD3Row c.d [S2, S1] tri)) v2 = _ at hdp
          rw [hdp]
          change (∑ j : Fin 2, dotProduct (natToVec c.d (d3RowPacked ([S2, S1][j.val]) tri)) (vs2 j)) = 0
          rw [Fin.sum_univ_two]
          simp only [Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ, vs2, ↓reduceIte,
            Nat.one_ne_zero, d3RowPacked_dotProduct htri, ← map_add]
          exact gen_anfCoeffAt_triple_eq_zero htri hdeg3_P2
        obtain ⟨kIdx, hkIdx, hv2_eq⟩ := checkD3HomRref_sound hHomS (fun tri htri _ => hv2_zero tri htri)
        let sol := xorList pp.b4Same.ker kIdx 0
        have hsol_mem : sol ∈ spanList pp.b4Same.ker [0] := xorList_mem_spanList pp.b4Same.ker hkIdx
        have hm1_eq : m1 = natToVec c.d (sol &&& ((1 <<< c.d) - 1)) := by
          simpa [vs2] using block_extract_of_eq_natToVec hd_pos vs2 hv2_eq ⟨0, by simp⟩
        have hm2_eq : m2 = natToVec c.d ((sol >>> c.d) &&& ((1 <<< c.d) - 1)) := by
          simpa [vs2] using block_extract_of_eq_natToVec hd_pos vs2 hv2_eq ⟨1, by simp⟩
        have hsol_nz : sol ≠ 0 := by
          intro h0; rw [h0] at hm1_eq hm2_eq; apply hm0
          have hz1 : m1 = 0 := by rw [hm1_eq]; simp [natToVec_zero]
          have hz2 : m2 = 0 := by rw [hm2_eq]; simp [natToVec_zero]
          exact ⟨hz1, hz2⟩
        have hsol_hit := List.all_eq_true.mp hSolCov sol (mem_tail_of_mem_spanList_ne_zero hsol_mem hsol_nz)
        simp only [List.any_eq_true, beq_iff_eq] at hsol_hit
        rcases hsol_hit with ⟨⟨sol', wit⟩, hw_mem, hsol_eq⟩
        dsimp only at hsol_eq; rw [hsol_eq] at hw_mem
        have hw_ok := List.all_eq_true.mp hSolAll (sol, wit) hw_mem
        obtain ⟨mf', hmf', af', haf', hf'_rep⟩ := (gen_mem_ambient_iff c hbLen f').mp hf'A
        have hf'_alt := gen_altMat_of_rep c hbAlt haf' hf'_rep
        have hqtIff' := gen_qtrap_iff c pp.qprime pp.qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hmf' hf'A hf'_alt
        let m1N := sol &&& ((1 <<< c.d) - 1)
        let m2N := (sol >>> c.d) &&& ((1 <<< c.d) - 1)
        let r0 := d2QuadMulLinSWAR c.d S2 m1N ^^^ d2QuadMulLinSWAR c.d S1 m2N
        let wVecs : Fin ([m1N, m2N].length) → Fin c.d → ZMod 2 := fun j => if j.val = 0 then l2 + m2 else l1
        have halt_eq : natToAltMat c.d (xorList c.basisS mf' 0) =
            natToAltMat c.d r0 + ∑ i : Fin ([m1N, m2N].length), wedgeMat (natToVec c.d [m1N, m2N][i.val]) (wVecs i) := by
          have ha1 : altMat (quadFunOfAlt (natToAltMat c.d S2) * linForm m1) = natToAltMat c.d (d2QuadMulLinSWAR c.d S2 m1N) := by
            rw [natToAltMat_d2QuadMulLinSWAR hd8, hm1_eq, altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q2)]
          have ha2 : altMat (quadFunOfAlt (natToAltMat c.d S1) * linForm m2) = natToAltMat c.d (d2QuadMulLinSWAR c.d S1 m2N) := by
            rw [natToAltMat_d2QuadMulLinSWAR hd8, hm2_eq, altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q1)]
          have ha3 : altMat (linForm m1 * linForm (l2 + m2)) = wedgeMat (natToVec c.d m1N) (l2 + m2) := by
            rw [hm1_eq, altMat_linForm_mul_linForm]
          have ha4 : altMat (linForm m2 * linForm l1) = wedgeMat (natToVec c.d m2N) l1 := by
            rw [hm2_eq, altMat_linForm_mul_linForm]
          rw [← hf'_alt, hf'_decomp, altMat_add, altMat_add, altMat_add, ha1, ha2, ha3, ha4]
          change _ = natToAltMat c.d r0 + ∑ i : Fin 2, wedgeMat (natToVec c.d [m1N, m2N][i.val]) (wVecs i)
          rw [Fin.sum_univ_two]
          simp only [Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ, wVecs,
            ↓reduceIte, Nat.one_ne_zero, r0, natToAltMat_xor]; abel
        obtain ⟨_, hw_raw⟩ := checkBankResWit_to_checkResidueWit hd8 hbLen hBank hw_ok
        exact hqtIff'.2.1.mpr (no_wedge_hit_of_dualWit hbLen hw_raw wVecs halt_eq)
    · -- Branch 4b (`b4Inter1`): 2-plane intersecting `{q1, q2, q1 ^^^ q2}` in `{e.qa}`!
      simp only [List.any_eq_true] at hinter1
      rcases hinter1 with ⟨e, he_mem, hsame_ad⟩
      have he_ok := List.all_eq_true.mp hokInter1 e he_mem
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at he_ok
      rcases he_ok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hqa_ne0, hqb_ne0⟩, hqd_ne0⟩, hqab_ne⟩, hqad_ne⟩, hsame_ab⟩, hqa_lt⟩, hqb_lt⟩, hqd_lt⟩, hqa_tb⟩, hqd_tb⟩, _⟩, hPart⟩, hHom3⟩, hSolCov⟩, hSolAll⟩
      let Sa := xorList c.basisS e.qa 0; let Sb := xorList c.basisS e.qb 0; let Sd := xorList c.basisS e.qd 0
      have hsame_ab' : samePlane3 e.qa e.qb q1 q2 = true :=
        samePlane3_symm hq1_ne0 hq2_ne0 hq12_ne hqa_ne0 hqb_ne0 hqab_ne hsame_ab
      obtain ⟨la, lb, c1a, c2a, c3a, hrebA⟩ :=
        gen_rebasis_pair (basisS := c.basisS) hq1_ne0 hq2_ne0 hq12_ne hqa_ne0 hqb_ne0 hqab_ne hsame_ab' l1 l2
      obtain ⟨l3', ld', c1b, c2b, c3b, hrebB⟩ :=
        gen_rebasis_pair (basisS := c.basisS) (by omega) (by omega) (by omega) hqa_ne0 hqd_ne0 hqad_ne hsame_ad l3 l4
      let x12 : F2Fun c.d := quadFunOfAlt (natToAltMat c.d S1) + linForm l1
      let y12 : F2Fun c.d := quadFunOfAlt (natToAltMat c.d S2) + linForm l2
      let x34 : F2Fun c.d := quadFunOfAlt (natToAltMat c.d S3) + linForm l3
      let y34 : F2Fun c.d := quadFunOfAlt (natToAltMat c.d S4) + linForm l4
      have hmem_Qstar_idx : ∀ (i : ℕ), i < 2 ^ c.rk2Basis.length → ∀ l : Fin c.d → ZMod 2,
          quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList rk2Masks i 0) 0)) + linForm l ∈ genQtrapSpace c pp.qprime := by
        intro i hi l
        apply gen_qstar_le_qtrap c pp.qprime
        rw [genQstarSpace, gen_mem_quadSpan_iff]
        refine ⟨i, by simpa [genQstarP] using hi, linForm l, linForm_mem_affineSubspace l, ?_⟩
        rw [genQstarP, xorList_xorList_map]
        have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
        rw [hx0, Nat.zero_xor]
      let remA : F2Fun c.d := c1a • x12 + c2a • y12 + constFun c3a
      let remB : F2Fun c.d := c1b • x34 + c2b • y34 + constFun c3b
      have hremAT : remA ∈ genQtrapSpace c pp.qprime :=
        Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (hmem_Qstar_idx pp.i1 hi1_lt l1))
          (Submodule.smul_mem _ _ (hmem_Qstar_idx pp.i2 hi2_lt l2)))
          (Submodule.mem_sup_left (constFun_mem_affineSubspace _))
      have hremBT : remB ∈ genQtrapSpace c pp.qprime :=
        Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (hmem_T_of_sp q3 hq3_sp l3))
          (Submodule.smul_mem _ _ (hmem_T_of_sp q4 hq4_sp l4)))
          (Submodule.mem_sup_left (constFun_mem_affineSubspace _))
      let f' : F2Fun c.d := f₂ + remA + remB
      have hf'A : f' ∈ genAmbientSubspace c :=
        Submodule.add_mem _ (Submodule.add_mem _ hf₂A (gen_qtrap_le_ambient c pp.qprime hremAT))
          (gen_qtrap_le_ambient c pp.qprime hremBT)
      have hf'_to_f2 : f' ∈ genQtrapSpace c pp.qprime → f₂ ∈ genQtrapSpace c pp.qprime := fun hf'T => by
        have : f₂ = f' + remA + remB := by
          dsimp only [f']; funext t; simp only [Pi.add_apply]
          have h2a := MulMCFiniteLadder.z2_add_self (remA t); have h2b := MulMCFiniteLadder.z2_add_self (remB t)
          calc f₂ t = f₂ t + (remA t + remA t) + (remB t + remB t) := by rw [h2a, h2b, add_zero, add_zero]
            _ = _ := by ring
        exact this ▸ Submodule.add_mem _ (Submodule.add_mem _ hf'T hremAT) hremBT
      apply hf'_to_f2
      have heq' : (quadFunOfAlt (natToAltMat c.d Sa) + linForm l3') *
          (quadFunOfAlt (natToAltMat c.d Sd) + linForm ld') =
          f' + (quadFunOfAlt (natToAltMat c.d Sa) + linForm la) *
               (quadFunOfAlt (natToAltMat c.d Sb) + linForm lb) := by
        have hA' : x12 * y12 = (quadFunOfAlt (natToAltMat c.d Sa) + linForm la) *
            (quadFunOfAlt (natToAltMat c.d Sb) + linForm lb) + remA := hrebA
        have hB' : x34 * y34 = (quadFunOfAlt (natToAltMat c.d Sa) + linForm l3') *
            (quadFunOfAlt (natToAltMat c.d Sd) + linForm ld') + remB := hrebB
        funext t
        have h1 := congrFun heq2 t; have h2 := congrFun hA' t; have h3 := congrFun hB' t
        simp only [f', Pi.add_apply, Pi.mul_apply] at h1 h2 h3 ⊢
        have hrA := MulMCFiniteLadder.z2_add_self (remA t); have hrB := MulMCFiniteLadder.z2_add_self (remB t)
        calc _ = (_ + remB t) + remB t := by rw [add_assoc, hrB, add_zero]
          _ = x34 t * y34 t + remB t := by rw [← h3]
          _ = (f₂ t + x12 t * y12 t) + remB t := by simp only [x34, y34, S3, S4, Pi.add_apply]; rw [h1]; rfl
          _ = (f₂ t + ((quadFunOfAlt (natToAltMat c.d Sa) t + linForm la t) *
                (quadFunOfAlt (natToAltMat c.d Sb) t + linForm lb t) + remA t)) + remB t := by rw [h2]
          _ = _ := by ring
      let m2 : Fin c.d → ZMod 2 := lb + ld'
      have hlin_lb : linForm lb = linForm ld' + linForm m2 := by
        funext t; simp only [m2, linForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        have h2 := MulMCFiniteLadder.z2_add_self (∑ i : Fin c.d, ld' i * boolToZ2 (t i))
        calc _ = _ + ((∑ i : Fin c.d, ld' i * boolToZ2 (t i)) + (∑ i : Fin c.d, ld' i * boolToZ2 (t i))) := by rw [h2, add_zero]
          _ = _ := by ring
      have hlin_sum : linForm (la + l3') = linForm la + linForm l3' := by
        funext t; simp [linForm, add_mul, Finset.sum_add_distrib]
      have hf'_decomp : f' =
          quadFunOfAlt (natToAltMat c.d Sa) * quadFunOfAlt (natToAltMat c.d Sb) +
          quadFunOfAlt (natToAltMat c.d Sa) * quadFunOfAlt (natToAltMat c.d Sd) +
          quadFunOfAlt (natToAltMat c.d Sa) * linForm m2 +
          quadFunOfAlt (natToAltMat c.d Sb) * linForm la +
          quadFunOfAlt (natToAltMat c.d Sd) * linForm l3' +
          linForm la * linForm m2 + linForm (la + l3') * linForm ld' := by
        funext t
        have ht := congrFun heq' t; have hlt := congrFun hlin_lb t; have hst := congrFun hlin_sum t
        simp only [Pi.add_apply, Pi.mul_apply] at ht hlt hst ⊢
        rw [hst]
        have h2z : ∀ x : ZMod 2, x + x = 0 := MulMCFiniteLadder.z2_add_self
        calc f' t = (f' t + (quadFunOfAlt (natToAltMat c.d Sa) t + linForm la t) *
              (quadFunOfAlt (natToAltMat c.d Sb) t + linForm lb t)) +
              (quadFunOfAlt (natToAltMat c.d Sa) t + linForm la t) *
              (quadFunOfAlt (natToAltMat c.d Sb) t + linForm lb t) := by rw [add_assoc, h2z, add_zero]
          _ = (quadFunOfAlt (natToAltMat c.d Sa) t + linForm l3' t) *
                (quadFunOfAlt (natToAltMat c.d Sd) t + linForm ld' t) +
              (quadFunOfAlt (natToAltMat c.d Sa) t + linForm la t) *
                (quadFunOfAlt (natToAltMat c.d Sb) t + (linForm ld' t + linForm m2 t)) := by rw [← ht, hlt]
          _ = _ := by
              have hid : ∀ a b d x y z w : ZMod 2,
                  (a + y) * (d + z) + (a + x) * (b + (z + w)) =
                  a * b + a * d + a * w + b * x + d * y + x * w + (x + y) * z := by decide
              exact hid _ _ _ _ _ _ _
      have hdeg3_P2 : quadFunOfAlt (natToAltMat c.d Sa) * quadFunOfAlt (natToAltMat c.d Sb) +
          quadFunOfAlt (natToAltMat c.d Sa) * quadFunOfAlt (natToAltMat c.d Sd) +
          quadFunOfAlt (natToAltMat c.d Sa) * linForm m2 +
          quadFunOfAlt (natToAltMat c.d Sb) * linForm la +
          quadFunOfAlt (natToAltMat c.d Sd) * linForm l3' ∈ polySubspace c.d 2 := by
        have h1 : quadFunOfAlt (natToAltMat c.d Sa) * quadFunOfAlt (natToAltMat c.d Sb) +
            quadFunOfAlt (natToAltMat c.d Sa) * quadFunOfAlt (natToAltMat c.d Sd) +
            quadFunOfAlt (natToAltMat c.d Sa) * linForm m2 +
            quadFunOfAlt (natToAltMat c.d Sb) * linForm la +
            quadFunOfAlt (natToAltMat c.d Sd) * linForm l3' =
            f' + linForm la * linForm m2 + linForm (la + l3') * linForm ld' := by
          rw [hf'_decomp]; funext t; simp only [Pi.add_apply, Pi.mul_apply]
          have h2 := MulMCFiniteLadder.z2_add_self (linForm la t * linForm m2 t + linForm (la + l3') t * linForm ld' t)
          calc _ = _ + ((linForm la t * linForm m2 t + linForm (la + l3') t * linForm ld' t) +
                        (linForm la t * linForm m2 t + linForm (la + l3') t * linForm ld' t)) := by rw [h2, add_zero]
            _ = _ := by ring
        rw [h1]
        exact Submodule.add_mem _ (Submodule.add_mem _ (hA_le_P2 hf'A)
          (linForm_mul_linForm_mem_polySubspace_two _ _)) (linForm_mul_linForm_mem_polySubspace_two _ _)
      let vs3 : Fin ([Sa, Sb, Sd].length) → Fin c.d → ZMod 2 := fun j => if j.val = 0 then m2 else if j.val = 1 then la else l3'
      let v3 : Fin ([Sa, Sb, Sd].length * c.d) → ZMod 2 := fun idx =>
        vs3 ⟨idx.val / c.d, Nat.div_lt_of_lt_mul (mul_comm _ c.d ▸ idx.isLt)⟩ ⟨idx.val % c.d, Nat.mod_lt _ hd_pos⟩
      have hEq3 : ∀ tri, tripleOrdered c.d tri = true → tri < 4096 →
          dotProduct (natToVec ([Sa, Sb, Sd].length * c.d) (packD3Row c.d [Sa, Sb, Sd] tri)) v3 =
            if xor (d3QuadMulQuad Sa Sb tri) (d3QuadMulQuad Sa Sd tri) then 1 else 0 := by
        intro tri htri _
        have hdp := packD3Row_dotProduct (Ss := [Sa, Sb, Sd]) htri vs3
        change dotProduct (natToVec ([Sa, Sb, Sd].length * c.d) (packD3Row c.d [Sa, Sb, Sd] tri)) v3 = _ at hdp
        rw [hdp]
        have hxor_z2 : ∀ p q : Bool, (if xor p q = true then (1 : ZMod 2) else 0) =
            (if p = true then 1 else 0) + (if q = true then 1 else 0) := by decide
        change (∑ j : Fin 3, dotProduct (natToVec c.d (d3RowPacked ([Sa, Sb, Sd][j.val]) tri)) (vs3 j)) = _
        rw [Fin.sum_univ_three]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, List.getElem_cons_zero, List.getElem_cons_succ,
          vs3, ↓reduceIte, Nat.one_ne_zero, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          d3RowPacked_dotProduct htri, hxor_z2, d3QuadMulQuad_z2 htri]
        have hz3 := gen_anfCoeffAt_triple_eq_zero htri hdeg3_P2
        rw [map_add, map_add, map_add, map_add] at hz3
        have hsolve : ∀ a b cc ee ff : ZMod 2, a + b + cc + ee + ff = 0 → cc + ee + ff = a + b := by decide
        exact hsolve _ _ _ _ _ hz3
      obtain ⟨offIdx, hoffIdx, hv3_eq⟩ := checkD3AffRref_sound hPart hHom3 hEq3
      let off := xorList e.ker offIdx 0
      let sol := e.part ^^^ off
      have hm2_eq : m2 = natToVec c.d (sol &&& ((1 <<< c.d) - 1)) := by
        simpa [vs3] using block_extract_of_eq_natToVec hd_pos vs3 hv3_eq ⟨0, by simp⟩
      have hla_eq : la = natToVec c.d ((sol >>> c.d) &&& ((1 <<< c.d) - 1)) := by
        simpa [vs3] using block_extract_of_eq_natToVec hd_pos vs3 hv3_eq ⟨1, by simp⟩
      have hl3'_eq : l3' = natToVec c.d ((sol >>> (2 * c.d)) &&& ((1 <<< c.d) - 1)) := by
        simpa [vs3] using block_extract_of_eq_natToVec hd_pos vs3 hv3_eq ⟨2, by simp⟩
      let m2N := sol &&& ((1 <<< c.d) - 1)
      let laN := (sol >>> c.d) &&& ((1 <<< c.d) - 1)
      let l3'N := (sol >>> (2 * c.d)) &&& ((1 <<< c.d) - 1)
      have hsol_hit := List.all_eq_true.mp hSolCov off (xorList_mem_spanList e.ker hoffIdx)
      simp only [List.any_eq_true, beq_iff_eq] at hsol_hit
      rcases hsol_hit with ⟨⟨sol', wit⟩, hw_mem, hsol_eq⟩
      dsimp only at hsol_eq; rw [hsol_eq] at hw_mem
      have hw_ok := List.all_eq_true.mp hSolAll (sol, wit) hw_mem
      obtain ⟨mf', hmf', af', haf', hf'_rep⟩ := (gen_mem_ambient_iff c hbLen f').mp hf'A
      have hf'_alt := gen_altMat_of_rep c hbAlt haf' hf'_rep
      have hqtIff' := gen_qtrap_iff c pp.qprime pp.qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hmf' hf'A hf'_alt
      let r0 := (Sa &&& Sb) ^^^ (Sa &&& Sd) ^^^ d2QuadMulLinSWAR c.d Sa m2N ^^^
        d2QuadMulLinSWAR c.d Sb laN ^^^ d2QuadMulLinSWAR c.d Sd l3'N ^^^ wedgePackedSWAR c.d laN m2N
      have halt_eq : natToAltMat c.d (xorList c.basisS mf' 0) =
          natToAltMat c.d r0 + ∑ i : Fin ([laN ^^^ l3'N].length),
            wedgeMat (natToVec c.d [laN ^^^ l3'N][i.val]) ((fun _ => ld') i) := by
        have ha0 := altMat_quadFunOfAlt_mul_quadFunOfAlt (isAltMat_xorList hbAlt e.qa) (isAltMat_xorList hbAlt e.qb)
        have ha1 := altMat_quadFunOfAlt_mul_quadFunOfAlt (isAltMat_xorList hbAlt e.qa) (isAltMat_xorList hbAlt e.qd)
        have ha2 : altMat (quadFunOfAlt (natToAltMat c.d Sa) * linForm m2) = natToAltMat c.d (d2QuadMulLinSWAR c.d Sa m2N) := by
          rw [natToAltMat_d2QuadMulLinSWAR hd8, hm2_eq, altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt e.qa)]
        have ha3 : altMat (quadFunOfAlt (natToAltMat c.d Sb) * linForm la) = natToAltMat c.d (d2QuadMulLinSWAR c.d Sb laN) := by
          rw [natToAltMat_d2QuadMulLinSWAR hd8, hla_eq, altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt e.qb)]
        have ha4 : altMat (quadFunOfAlt (natToAltMat c.d Sd) * linForm l3') = natToAltMat c.d (d2QuadMulLinSWAR c.d Sd l3'N) := by
          rw [natToAltMat_d2QuadMulLinSWAR hd8, hl3'_eq, altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt e.qd)]
        have ha5 : altMat (linForm la * linForm m2) = natToAltMat c.d (wedgePackedSWAR c.d laN m2N) := by
          rw [hla_eq, hm2_eq, altMat_linForm_mul_linForm, ← natToAltMat_wedgePackedSWAR hd8]
        have ha6 : altMat (linForm (la + l3') * linForm ld') = wedgeMat (natToVec c.d (laN ^^^ l3'N)) ld' := by
          rw [hla_eq, hl3'_eq, ← natToVec_xor, altMat_linForm_mul_linForm]
        rw [← hf'_alt, hf'_decomp, altMat_add, altMat_add, altMat_add, altMat_add, altMat_add, altMat_add,
            ha0, ha1, ha2, ha3, ha4, ha5, ha6]
        change _ = natToAltMat c.d r0 + ∑ i : Fin 1, wedgeMat (natToVec c.d [laN ^^^ l3'N][i.val]) ((fun _ => ld') i)
        simp only [Fin.sum_univ_one, Fin.val_zero, List.getElem_cons_zero, r0, natToAltMat_xor]; abel
      obtain ⟨_, hw_raw⟩ := checkBankResWit_to_checkResidueWit hd8 hbLen hBank hw_ok
      exact hqtIff'.2.1.mpr (no_wedge_hit_of_dualWit hbLen hw_raw (fun _ => ld') halt_eq)
    · -- Branch 4c (`b4Disjoint`): disjoint equal-`deg_4` plane `(q3, q4)`!
      simp only [List.any_eq_true] at hdisj
      rcases hdisj with ⟨e, he_mem, hsame_e⟩
      have he_ok := List.all_eq_true.mp hokDisj e he_mem
      have hrebasis_solve : ∀ (qa qb : ℕ), samePlane3 qa qb q3 q4 = true →
          qa < 2 ^ c.r1 → qb < 2 ^ c.r1 →
          (∀ (l3' l4' : Fin c.d → ZMod 2) (f' : F2Fun c.d),
            f' ∈ genAmbientSubspace c →
            (quadFunOfAlt (natToAltMat c.d (xorList c.basisS qa 0)) + linForm l3') *
            (quadFunOfAlt (natToAltMat c.d (xorList c.basisS qb 0)) + linForm l4') = f' + g' →
            f' ∈ genQtrapSpace c pp.qprime) →
          f₂ ∈ genQtrapSpace c pp.qprime := by
        intro qa qb hsame_ab _ _ hsolve_ab
        have hqa_ne0 : qa ≠ 0 := by
          intro h0; subst h0; unfold samePlane3 at hsame_ab
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.zero_xor] at hsame_ab
          rcases hsame_ab with ⟨h3, h4⟩
          rcases h3 with (h3 | h3) | h3 <;> rcases h4 with (h4 | h4) | h4 <;> omega
        have hqb_ne0 : qb ≠ 0 := by
          intro h0; subst h0; unfold samePlane3 at hsame_ab
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.xor_zero] at hsame_ab
          rcases hsame_ab with ⟨h3, h4⟩
          rcases h3 with (h3 | h3) | h3 <;> rcases h4 with (h4 | h4) | h4 <;> omega
        have hqab_ne : qa ≠ qb := by
          intro hab; subst hab; unfold samePlane3 at hsame_ab
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.xor_self] at hsame_ab
          rcases hsame_ab with ⟨h3, h4⟩
          rcases h3 with (h3 | h3) | h3 <;> rcases h4 with (h4 | h4) | h4 <;> omega
        obtain ⟨l3', l4', c1b, c2b, c3b, hrebB⟩ :=
          gen_rebasis_pair (basisS := c.basisS) (by omega) (by omega) (by omega) hqa_ne0 hqb_ne0 hqab_ne hsame_ab l3 l4
        let x34 : F2Fun c.d := quadFunOfAlt (natToAltMat c.d S3) + linForm l3
        let y34 : F2Fun c.d := quadFunOfAlt (natToAltMat c.d S4) + linForm l4
        let rem : F2Fun c.d := c1b • x34 + c2b • y34 + constFun c3b
        have hremT : rem ∈ genQtrapSpace c pp.qprime :=
          Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (hmem_T_of_sp q3 hq3_sp l3))
            (Submodule.smul_mem _ _ (hmem_T_of_sp q4 hq4_sp l4)))
            (Submodule.mem_sup_left (constFun_mem_affineSubspace _))
        let f' : F2Fun c.d := f₂ + rem
        have hf'A : f' ∈ genAmbientSubspace c := Submodule.add_mem _ hf₂A (gen_qtrap_le_ambient c pp.qprime hremT)
        have heq' : (quadFunOfAlt (natToAltMat c.d (xorList c.basisS qa 0)) + linForm l3') *
            (quadFunOfAlt (natToAltMat c.d (xorList c.basisS qb 0)) + linForm l4') = f' + g' := by
          have hB' : x34 * y34 = (quadFunOfAlt (natToAltMat c.d (xorList c.basisS qa 0)) + linForm l3') *
              (quadFunOfAlt (natToAltMat c.d (xorList c.basisS qb 0)) + linForm l4') + rem := hrebB
          funext t; have h1 := congrFun heq2 t; have h2 := congrFun hB' t
          simp only [f', Pi.add_apply, Pi.mul_apply] at h1 h2 ⊢
          have hr := MulMCFiniteLadder.z2_add_self (rem t)
          calc _ = (_ + rem t) + rem t := by rw [add_assoc, hr, add_zero]
            _ = x34 t * y34 t + rem t := by rw [← h2]
            _ = (f₂ t + g' t) + rem t := by simp only [x34, y34, S3, S4, Pi.add_apply]; rw [h1]
            _ = _ := by ring
        have hf'T := hsolve_ab l3' l4' f' hf'A heq'
        have : f₂ = f' + rem := by dsimp only [f']; rw [add_assoc, f2fun_add_self, add_zero]
        exact this ▸ Submodule.add_mem _ hf'T hremT
      cases he_pat : e with
      | incons qa qb tris =>
          rw [he_pat] at hsame_e he_ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at he_ok
          rcases he_ok with ⟨⟨⟨⟨hqa_lt, hqb_lt⟩, _⟩, _⟩, hInc⟩
          refine hrebasis_solve qa qb hsame_e (by simpa [Nat.shiftLeft_eq] using hqa_lt)
            (by simpa [Nat.shiftLeft_eq] using hqb_lt) fun l3' l4' f' hf'A heq' => ?_
          exfalso
          let Sa := xorList c.basisS qa 0; let Sb := xorList c.basisS qb 0
          let vs4 : Fin ([S2, S1, Sb, Sa].length) → Fin c.d → ZMod 2 :=
            fun j => if j.val = 0 then l1 else if j.val = 1 then l2 else if j.val = 2 then l3' else l4'
          let v4 : Fin ([S2, S1, Sb, Sa].length * c.d) → ZMod 2 := fun idx =>
            vs4 ⟨idx.val / c.d, Nat.div_lt_of_lt_mul (mul_comm _ c.d ▸ idx.isLt)⟩ ⟨idx.val % c.d, Nat.mod_lt _ hd_pos⟩
          refine checkD3Incons_sound hInc (x := v4) fun tri htri => ?_
          have hdp := packD3Row_dotProduct (Ss := [S2, S1, Sb, Sa]) htri vs4
          change dotProduct (natToVec ([S2, S1, Sb, Sa].length * c.d) (packD3Row c.d [S2, S1, Sb, Sa] tri)) v4 = _ at hdp
          rw [hdp]
          have hxor_z2 : ∀ p q : Bool, (if xor p q = true then (1 : ZMod 2) else 0) =
              (if p = true then 1 else 0) + (if q = true then 1 else 0) := by decide
          change (∑ j : Fin 4, dotProduct (natToVec c.d (d3RowPacked ([S2, S1, Sb, Sa][j.val]) tri)) (vs4 j)) = _
          rw [Fin.sum_univ_four]
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
            List.getElem_cons_zero, List.getElem_cons_succ, vs4, ↓reduceIte,
            Nat.one_ne_zero, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
            d3RowPacked_dotProduct htri, hxor_z2, d3QuadMulQuad_z2 htri]
          have hdiff_p2 : quadFunOfAlt (natToAltMat c.d S1) * quadFunOfAlt (natToAltMat c.d S2) +
              quadFunOfAlt (natToAltMat c.d Sa) * quadFunOfAlt (natToAltMat c.d Sb) +
              quadFunOfAlt (natToAltMat c.d S2) * linForm l1 +
              quadFunOfAlt (natToAltMat c.d S1) * linForm l2 +
              quadFunOfAlt (natToAltMat c.d Sb) * linForm l3' +
              quadFunOfAlt (natToAltMat c.d Sa) * linForm l4' ∈ polySubspace c.d 2 := by
            have h1 : quadFunOfAlt (natToAltMat c.d S1) * quadFunOfAlt (natToAltMat c.d S2) +
                quadFunOfAlt (natToAltMat c.d Sa) * quadFunOfAlt (natToAltMat c.d Sb) +
                quadFunOfAlt (natToAltMat c.d S2) * linForm l1 +
                quadFunOfAlt (natToAltMat c.d S1) * linForm l2 +
                quadFunOfAlt (natToAltMat c.d Sb) * linForm l3' +
                quadFunOfAlt (natToAltMat c.d Sa) * linForm l4' =
                f' + linForm l1 * linForm l2 + linForm l3' * linForm l4' := by
              funext t; have ht := congrFun heq' t
              simp only [g', Sa, Sb, Pi.add_apply, Pi.mul_apply] at ht ⊢
              have h2z : ∀ x : ZMod 2, x + x = 0 := MulMCFiniteLadder.z2_add_self
              have hft : f' t = (quadFunOfAlt (natToAltMat c.d (xorList c.basisS qa 0)) t + linForm l3' t) *
                  (quadFunOfAlt (natToAltMat c.d (xorList c.basisS qb 0)) t + linForm l4' t) +
                  (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
                  (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t) := by
                calc f' t = (f' t + (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
                      (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t)) +
                      (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
                      (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t) := by rw [add_assoc, h2z, add_zero]
                  _ = _ := by rw [← ht]
              rw [hft]
              have hid4 : ∀ a b x y : ZMod 2, a * b + b * x + a * y = (a + x) * (b + y) + x * y := by decide
              calc _ = (quadFunOfAlt (natToAltMat c.d S1) t * quadFunOfAlt (natToAltMat c.d S2) t +
                          quadFunOfAlt (natToAltMat c.d S2) t * linForm l1 t +
                          quadFunOfAlt (natToAltMat c.d S1) t * linForm l2 t) +
                        (quadFunOfAlt (natToAltMat c.d (xorList c.basisS qa 0)) t * quadFunOfAlt (natToAltMat c.d (xorList c.basisS qb 0)) t +
                          quadFunOfAlt (natToAltMat c.d (xorList c.basisS qb 0)) t * linForm l3' t +
                          quadFunOfAlt (natToAltMat c.d (xorList c.basisS qa 0)) t * linForm l4' t) := by ring
                _ = _ := by rw [hid4, hid4]; ring
            rw [h1]
            exact Submodule.add_mem _ (Submodule.add_mem _ (hA_le_P2 hf'A)
              (linForm_mul_linForm_mem_polySubspace_two _ _)) (linForm_mul_linForm_mem_polySubspace_two _ _)
          have hz := gen_anfCoeffAt_triple_eq_zero htri hdiff_p2
          rw [map_add, map_add, map_add, map_add, map_add] at hz
          have hsolve : ∀ a b c1 c2 c3 c4 : ZMod 2, a + b + c1 + c2 + c3 + c4 = 0 → c1 + c2 + c3 + c4 = a + b := by decide
          exact hsolve _ _ _ _ _ _ hz
      | sols qa qb part tris ker pivs dual frees fcombs wits solWits =>
          rw [he_pat] at hsame_e he_ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at he_ok
          rcases he_ok with ⟨⟨⟨⟨⟨⟨⟨⟨hqa_lt, hqb_lt⟩, _⟩, _⟩, _⟩, hPart⟩, hHom4⟩, hSolCov⟩, hSolAll⟩
          refine hrebasis_solve qa qb hsame_e (by simpa [Nat.shiftLeft_eq] using hqa_lt)
            (by simpa [Nat.shiftLeft_eq] using hqb_lt) fun l3' l4' f' hf'A heq' => ?_
          let Sa := xorList c.basisS qa 0; let Sb := xorList c.basisS qb 0
          let vs4 : Fin ([S2, S1, Sb, Sa].length) → Fin c.d → ZMod 2 :=
            fun j => if j.val = 0 then l1 else if j.val = 1 then l2 else if j.val = 2 then l3' else l4'
          let v4 : Fin ([S2, S1, Sb, Sa].length * c.d) → ZMod 2 := fun idx =>
            vs4 ⟨idx.val / c.d, Nat.div_lt_of_lt_mul (mul_comm _ c.d ▸ idx.isLt)⟩ ⟨idx.val % c.d, Nat.mod_lt _ hd_pos⟩
          have hEq4 : ∀ tri, tripleOrdered c.d tri = true → tri < 4096 →
              dotProduct (natToVec ([S2, S1, Sb, Sa].length * c.d) (packD3Row c.d [S2, S1, Sb, Sa] tri)) v4 =
                if xor (d3QuadMulQuad S1 S2 tri) (d3QuadMulQuad Sa Sb tri) then 1 else 0 := by
            intro tri htri _
            have hdp := packD3Row_dotProduct (Ss := [S2, S1, Sb, Sa]) htri vs4
            change dotProduct (natToVec ([S2, S1, Sb, Sa].length * c.d) (packD3Row c.d [S2, S1, Sb, Sa] tri)) v4 = _ at hdp
            rw [hdp]
            have hxor_z2 : ∀ p q : Bool, (if xor p q = true then (1 : ZMod 2) else 0) =
                (if p = true then 1 else 0) + (if q = true then 1 else 0) := by decide
            change (∑ j : Fin 4, dotProduct (natToVec c.d (d3RowPacked ([S2, S1, Sb, Sa][j.val]) tri)) (vs4 j)) = _
            rw [Fin.sum_univ_four]
            simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
              List.getElem_cons_zero, List.getElem_cons_succ, vs4, ↓reduceIte,
              Nat.one_ne_zero, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
              show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
              d3RowPacked_dotProduct htri, hxor_z2, d3QuadMulQuad_z2 htri]
            have hdiff_p2 : quadFunOfAlt (natToAltMat c.d S1) * quadFunOfAlt (natToAltMat c.d S2) +
                quadFunOfAlt (natToAltMat c.d Sa) * quadFunOfAlt (natToAltMat c.d Sb) +
                quadFunOfAlt (natToAltMat c.d S2) * linForm l1 +
                quadFunOfAlt (natToAltMat c.d S1) * linForm l2 +
                quadFunOfAlt (natToAltMat c.d Sb) * linForm l3' +
                quadFunOfAlt (natToAltMat c.d Sa) * linForm l4' ∈ polySubspace c.d 2 := by
              have h1 : quadFunOfAlt (natToAltMat c.d S1) * quadFunOfAlt (natToAltMat c.d S2) +
                  quadFunOfAlt (natToAltMat c.d Sa) * quadFunOfAlt (natToAltMat c.d Sb) +
                  quadFunOfAlt (natToAltMat c.d S2) * linForm l1 +
                  quadFunOfAlt (natToAltMat c.d S1) * linForm l2 +
                  quadFunOfAlt (natToAltMat c.d Sb) * linForm l3' +
                  quadFunOfAlt (natToAltMat c.d Sa) * linForm l4' =
                  f' + linForm l1 * linForm l2 + linForm l3' * linForm l4' := by
                funext t; have ht := congrFun heq' t
                simp only [g', Sa, Sb, Pi.add_apply, Pi.mul_apply] at ht ⊢
                have h2z : ∀ x : ZMod 2, x + x = 0 := MulMCFiniteLadder.z2_add_self
                have hft : f' t = (quadFunOfAlt (natToAltMat c.d (xorList c.basisS qa 0)) t + linForm l3' t) *
                    (quadFunOfAlt (natToAltMat c.d (xorList c.basisS qb 0)) t + linForm l4' t) +
                    (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
                    (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t) := by
                  calc f' t = (f' t + (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
                        (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t)) +
                        (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
                        (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t) := by rw [add_assoc, h2z, add_zero]
                    _ = _ := by rw [← ht]
                rw [hft]
                have hid4 : ∀ a b x y : ZMod 2, a * b + b * x + a * y = (a + x) * (b + y) + x * y := by decide
                calc _ = (quadFunOfAlt (natToAltMat c.d S1) t * quadFunOfAlt (natToAltMat c.d S2) t +
                            quadFunOfAlt (natToAltMat c.d S2) t * linForm l1 t +
                            quadFunOfAlt (natToAltMat c.d S1) t * linForm l2 t) +
                          (quadFunOfAlt (natToAltMat c.d (xorList c.basisS qa 0)) t * quadFunOfAlt (natToAltMat c.d (xorList c.basisS qb 0)) t +
                            quadFunOfAlt (natToAltMat c.d (xorList c.basisS qb 0)) t * linForm l3' t +
                            quadFunOfAlt (natToAltMat c.d (xorList c.basisS qa 0)) t * linForm l4' t) := by ring
                  _ = _ := by rw [hid4, hid4]; ring
              rw [h1]
              exact Submodule.add_mem _ (Submodule.add_mem _ (hA_le_P2 hf'A)
                (linForm_mul_linForm_mem_polySubspace_two _ _)) (linForm_mul_linForm_mem_polySubspace_two _ _)
            have hz := gen_anfCoeffAt_triple_eq_zero htri hdiff_p2
            rw [map_add, map_add, map_add, map_add, map_add] at hz
            have hsolve : ∀ a b c1 c2 c3 c4 : ZMod 2, a + b + c1 + c2 + c3 + c4 = 0 → c1 + c2 + c3 + c4 = a + b := by decide
            exact hsolve _ _ _ _ _ _ hz
          obtain ⟨offIdx, hoffIdx, hv4_eq⟩ := checkD3AffRref_sound hPart hHom4 hEq4
          let off := xorList ker offIdx 0
          let sol := part ^^^ off
          have hl1_eq : l1 = natToVec c.d (sol &&& ((1 <<< c.d) - 1)) := by
            simpa [vs4] using block_extract_of_eq_natToVec hd_pos vs4 hv4_eq ⟨0, by simp⟩
          have hl2_eq : l2 = natToVec c.d ((sol >>> c.d) &&& ((1 <<< c.d) - 1)) := by
            simpa [vs4] using block_extract_of_eq_natToVec hd_pos vs4 hv4_eq ⟨1, by simp⟩
          have hl3'_eq : l3' = natToVec c.d ((sol >>> (2 * c.d)) &&& ((1 <<< c.d) - 1)) := by
            simpa [vs4] using block_extract_of_eq_natToVec hd_pos vs4 hv4_eq ⟨2, by simp⟩
          have hl4'_eq : l4' = natToVec c.d ((sol >>> (3 * c.d)) &&& ((1 <<< c.d) - 1)) := by
            simpa [vs4] using block_extract_of_eq_natToVec hd_pos vs4 hv4_eq ⟨3, by simp⟩
          let l1N := sol &&& ((1 <<< c.d) - 1)
          let l2N := (sol >>> c.d) &&& ((1 <<< c.d) - 1)
          let l3N := (sol >>> (2 * c.d)) &&& ((1 <<< c.d) - 1)
          let l4N := (sol >>> (3 * c.d)) &&& ((1 <<< c.d) - 1)
          have hsol_hit := List.all_eq_true.mp hSolCov off (xorList_mem_spanList ker hoffIdx)
          simp only [List.any_eq_true, beq_iff_eq] at hsol_hit
          rcases hsol_hit with ⟨⟨sol', wit⟩, hw_mem, hsol_eq⟩
          dsimp only at hsol_eq; rw [hsol_eq] at hw_mem
          have hw_ok := List.all_eq_true.mp hSolAll (sol, wit) hw_mem
          obtain ⟨mf', hmf', af', haf', hf'_rep⟩ := (gen_mem_ambient_iff c hbLen f').mp hf'A
          have hf'_alt := gen_altMat_of_rep c hbAlt haf' hf'_rep
          have hqtIff' := gen_qtrap_iff c pp.qprime pp.qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hmf' hf'A hf'_alt
          let r0 := (S1 &&& S2) ^^^ (Sa &&& Sb) ^^^ d2QuadMulLinSWAR c.d S2 l1N ^^^ d2QuadMulLinSWAR c.d S1 l2N ^^^
            d2QuadMulLinSWAR c.d Sb l3N ^^^ d2QuadMulLinSWAR c.d Sa l4N ^^^ wedgePackedSWAR c.d l1N l2N ^^^ wedgePackedSWAR c.d l3N l4N
          have halt_eq : natToAltMat c.d (xorList c.basisS mf' 0) =
              natToAltMat c.d r0 + ∑ i : Fin ([].length), wedgeMat (natToVec c.d [][i.val]) (fun _ => 0) := by
            have hf'_eq : f' = (quadFunOfAlt (natToAltMat c.d S1) + linForm l1) * (quadFunOfAlt (natToAltMat c.d S2) + linForm l2) +
                (quadFunOfAlt (natToAltMat c.d Sa) + linForm l3') * (quadFunOfAlt (natToAltMat c.d Sb) + linForm l4') := by
              rw [heq', add_comm (g') _, add_assoc, f2fun_add_self, add_zero]
            have hexp : ∀ (A B : Nat) (x y : Fin c.d → ZMod 2),
                (quadFunOfAlt (natToAltMat c.d A) + linForm x) * (quadFunOfAlt (natToAltMat c.d B) + linForm y) =
                quadFunOfAlt (natToAltMat c.d A) * quadFunOfAlt (natToAltMat c.d B) +
                quadFunOfAlt (natToAltMat c.d B) * linForm x +
                quadFunOfAlt (natToAltMat c.d A) * linForm y +
                linForm x * linForm y := fun A B x y => by funext t; simp only [Pi.add_apply, Pi.mul_apply]; ring
            rw [← hf'_alt, hf'_eq, altMat_add, hexp, hexp, altMat_add, altMat_add, altMat_add,
                altMat_add, altMat_add, altMat_add,
                altMat_quadFunOfAlt_mul_quadFunOfAlt (isAltMat_xorList hbAlt q1) (isAltMat_xorList hbAlt q2),
                altMat_quadFunOfAlt_mul_quadFunOfAlt (isAltMat_xorList hbAlt qa) (isAltMat_xorList hbAlt qb),
                hl1_eq, hl2_eq, hl3'_eq, hl4'_eq,
                altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q2),
                altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q1),
                altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt qb),
                altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt qa),
                altMat_linForm_mul_linForm, altMat_linForm_mul_linForm,
                ← natToAltMat_d2QuadMulLinSWAR hd8, ← natToAltMat_d2QuadMulLinSWAR hd8,
                ← natToAltMat_d2QuadMulLinSWAR hd8, ← natToAltMat_d2QuadMulLinSWAR hd8,
                ← natToAltMat_wedgePackedSWAR hd8, ← natToAltMat_wedgePackedSWAR hd8]
            simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, add_zero, r0, natToAltMat_xor]; abel
          obtain ⟨_, hw_raw⟩ := checkBankResWit_to_checkResidueWit hd8 hbLen hBank hw_ok
          exact hqtIff'.2.1.mpr (no_wedge_hit_of_dualWit hbLen hw_raw (fun _ => 0) halt_eq)
  -- Now split on `pp.d4Spec` (`.nz` vs `.zero`)!
  cases hd4s : pp.d4Spec with
  | nz quadsSep =>
      rw [hd4s] at hokD4
      simp only [Bool.and_eq_true] at hokD4
      rcases hokD4 with ⟨⟨hQOrd, hDeg4Any⟩, hSepAll⟩
      simp only [List.any_eq_true] at hDeg4Any
      rcases hDeg4Any with ⟨q0, hq0_mem, hq0_deg4⟩
      have hq0_ord := List.all_eq_true.mp hQOrd q0 hq0_mem
      have hq0_card := gen_quad_card hq0_ord
      rcases gen_typeL_canon c pp.qprime hg'_notP2 hx₀ hy₀ hfA heq with
        ⟨qBIdx, _, _, lB, ly, f₂, hf₂A, _, heq2⟩ |
        ⟨q3, q4, hq3_sp, hq4_sp, hq3_pos, hq34, hq4x, l3, l4, f₂, hf₂A, hf₂_to_f, heq2⟩
      · exfalso
        have hg'_P3 : g' ∈ polySubspace c.d 3 := by
          have hg_eq : g' = linForm lB * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList qt qBIdx 0) 0)) + linForm ly) + f₂ := by
            rw [heq2, add_comm f₂ g', add_assoc, f2fun_add_self, add_zero]
          rw [hg_eq]
          exact Submodule.add_mem _
            (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one lB)
              (Submodule.add_mem _ (quadFunOfAlt_mem_polySubspace _)
                (polySubspace_mono (by omega : 1 ≤ 2) (linForm_mem_polySubspace_one ly))) (by omega))
            (polySubspace_mono (by omega : 2 ≤ 3) (hA_le_P2 hf₂A))
        have h4 := gen_anfCoeffAt_quad_prod_deg4 (S1 := S1) (S2 := S2) hq0_ord
          (linForm l1) (linForm l2) (linForm_mem_affineSubspace l1) (linForm_mem_affineSubspace l2)
        change anfCoeffAt _ g' = _ at h4
        rw [anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) hg'_P3, hq0_deg4] at h4
        exact absurd h4 (by decide)
      · apply hf₂_to_f
        let S3 := xorList c.basisS q3 0; let S4 := xorList c.basisS q4 0
        have hsep := List.all_eq_true.mp (List.all_eq_true.mp hSepAll q3 hq3_sp) q4 hq4_sp
        simp only [hq34, hq4x, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hsep
        have hnot_sep : ¬ (quadsSep.any (fun q =>
            deg4Packed S3 S4 (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) !=
            deg4Packed S1 S2 (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15)) = true) := by
          simp only [List.any_eq_true, bne_iff_ne]
          rintro ⟨q, hq_mem, hne_d4⟩
          have hqo := List.all_eq_true.mp hQOrd q hq_mem
          have hcard := gen_quad_card hqo
          have hL := gen_anfCoeffAt_quad_prod_deg4 (S1 := S3) (S2 := S4) hqo
            (linForm l3) (linForm l4) (linForm_mem_affineSubspace l3) (linForm_mem_affineSubspace l4)
          have hR := gen_anfCoeffAt_quad_prod_deg4 (S1 := S1) (S2 := S2) hqo
            (linForm l1) (linForm l2) (linForm_mem_affineSubspace l1) (linForm_mem_affineSubspace l2)
          rw [heq2, map_add, anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) (hA_le_P2 hf₂A), zero_add] at hL
          have heq_if := hL.symm.trans hR
          apply hne_d4
          cases h1 : deg4Packed S3 S4 (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) <;>
          cases h2 : deg4Packed S1 S2 (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15)
          · rfl
          · rw [h1, h2] at heq_if; exact absurd heq_if (by decide)
          · rw [h1, h2] at heq_if; exact absurd heq_if (by decide)
          · rfl
        rcases hsep with ((hsep_hit | hsame_pl) | hinter1) | hdisj
        · exact absurd hsep_hit hnot_sep
        · exact hkill_L2 q3 q4 hq3_sp hq4_sp hq3_pos hq34 hq4x l3 l4 f₂ hf₂A heq2 (Or.inl hsame_pl)
        · exact hkill_L2 q3 q4 hq3_sp hq4_sp hq3_pos hq34 hq4x l3 l4 f₂ hf₂A heq2 (Or.inr (Or.inl hinter1))
        · exact hkill_L2 q3 q4 hq3_sp hq4_sp hq3_pos hq34 hq4x l3 l4 f₂ hf₂A heq2 (Or.inr (Or.inr hdisj))
  | zero quadsNz b4In b4Out =>
      rw [hd4s] at hokD4
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hokD4
      rcases hokD4 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd4Zero, hQOrd⟩, hSepAll⟩, _⟩, hInPart⟩, hInHom⟩, hInCov⟩, hInAll⟩, hOutCov⟩, hOutAll⟩
      rcases gen_typeL_canon c pp.qprime hg'_notP2 hx₀ hy₀ hfA heq with
        ⟨q4Idx, hq4_pos, hq4_lt, l3, l4, f₂, hf₂A, hf₂_to_f, heq2⟩ |
        ⟨q3, q4, hq3_sp, hq4_sp, hq3_pos, hq34, hq4x, l3, l4, f₂, hf₂A, hf₂_to_f, heq2⟩
      · -- Branch 1 (`deg_4 = 0`): `linForm l3 * (q4 + linForm l4) = f₂ + g'`!
        apply hf₂_to_f
        let q4 := xorList qt q4Idx 0
        let S4 := xorList c.basisS q4 0
        -- Check whether `q4 ∈ {q1, q2, q1 ^^^ q2}` (`b4In`) or `q4 ∉ {q1, q2, q1 ^^^ q2}` (`b4Out`)!
        have hcov := List.all_eq_true.mp hOutCov (q4Idx - 1) (List.mem_range.mpr (by
          simp only [Nat.shiftLeft_eq, Nat.one_mul]; omega))
        simp only [show q4Idx - 1 + 1 = q4Idx by omega, Bool.or_eq_true, beq_iff_eq] at hcov
        rcases hcov with ((hq4_1 | hq4_2) | hq4_12) | hOutHit
        · -- Subcase `q4 = q1`: `(q1 + l1)(q2 + l2 + l3) + l3*(l1 + l4) = f₂`!
          let m1 := l1; let m2 := l2 + l3; let w4 := l1 + l4
          have hlinM2 : linForm m2 = linForm l2 + linForm l3 := by funext t; simp [m2, linForm, add_mul, Finset.sum_add_distrib]
          have hlinW4 : linForm w4 = linForm l1 + linForm l4 := by funext t; simp [w4, linForm, add_mul, Finset.sum_add_distrib]
          have hf₂_eq : f₂ = (quadFunOfAlt (natToAltMat c.d S1) + linForm m1) *
              (quadFunOfAlt (natToAltMat c.d S2) + linForm m2) + linForm l3 * linForm w4 := by
            funext t; have ht := congrFun heq2 t; have hm2t := congrFun hlinM2 t; have hw4t := congrFun hlinW4 t
            simp only [Pi.add_apply, Pi.mul_apply] at ht hm2t hw4t ⊢
            have hq4e : xorList qt q4Idx 0 = q1 := hq4_1
            rw [hq4e] at ht; rw [hm2t, hw4t]
            have h2z : ∀ x : ZMod 2, x + x = 0 := MulMCFiniteLadder.z2_add_self
            have hft : f₂ t = linForm l3 t * (quadFunOfAlt (natToAltMat c.d S1) t + linForm l4 t) +
                (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
                (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t) := by
              calc f₂ t = (f₂ t + (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
                    (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t)) +
                    (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
                    (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t) := by rw [add_assoc, h2z, add_zero]
                _ = _ := by rw [← ht]
            rw [hft]
            have hid : ∀ s1 s2 x1 x2 x3 x4 : ZMod 2,
                x3 * (s1 + x4) + (s1 + x1) * (s2 + x2) =
                (s1 + x1) * (s2 + (x2 + x3)) + x3 * (x1 + x4) := by decide
            exact hid _ _ _ _ _ _
          have hdeg3_P2 : (quadFunOfAlt (natToAltMat c.d S1) + linForm m1) *
              (quadFunOfAlt (natToAltMat c.d S2) + linForm m2) ∈ polySubspace c.d 2 := by
            have h1 : (quadFunOfAlt (natToAltMat c.d S1) + linForm m1) *
                (quadFunOfAlt (natToAltMat c.d S2) + linForm m2) = f₂ + linForm l3 * linForm w4 := by
              rw [hf₂_eq, add_assoc, f2fun_add_self, add_zero]
            rw [h1]; exact Submodule.add_mem _ (hA_le_P2 hf₂A) (linForm_mul_linForm_mem_polySubspace_two _ _)
          let vs2 : Fin ([S2, S1].length) → Fin c.d → ZMod 2 := fun j => if j.val = 0 then m1 else m2
          let v2 : Fin ([S2, S1].length * c.d) → ZMod 2 := fun idx =>
            vs2 ⟨idx.val / c.d, Nat.div_lt_of_lt_mul (mul_comm _ c.d ▸ idx.isLt)⟩ ⟨idx.val % c.d, Nat.mod_lt _ hd_pos⟩
          have hEq2 : ∀ tri, tripleOrdered c.d tri = true → tri < 4096 →
              dotProduct (natToVec ([S2, S1].length * c.d) (packD3Row c.d [S2, S1] tri)) v2 =
                if d3QuadMulQuad S1 S2 tri then 1 else 0 := by
            intro tri htri _
            have hdp := packD3Row_dotProduct (Ss := [S2, S1]) htri vs2
            change dotProduct (natToVec ([S2, S1].length * c.d) (packD3Row c.d [S2, S1] tri)) v2 = _ at hdp
            rw [hdp]
            change (∑ j : Fin 2, dotProduct (natToVec c.d (d3RowPacked ([S2, S1][j.val]) tri)) (vs2 j)) = _
            rw [Fin.sum_univ_two]
            simp only [Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ, vs2, ↓reduceIte,
              Nat.one_ne_zero, d3RowPacked_dotProduct htri, d3QuadMulQuad_z2 htri]
            have hexp : (quadFunOfAlt (natToAltMat c.d S1) + linForm m1) *
                  (quadFunOfAlt (natToAltMat c.d S2) + linForm m2) =
                quadFunOfAlt (natToAltMat c.d S1) * quadFunOfAlt (natToAltMat c.d S2) +
                quadFunOfAlt (natToAltMat c.d S2) * linForm m1 +
                quadFunOfAlt (natToAltMat c.d S1) * linForm m2 +
                linForm m1 * linForm m2 := by funext t; simp only [Pi.add_apply, Pi.mul_apply]; ring
            have hz := gen_anfCoeffAt_triple_eq_zero htri hdeg3_P2
            rw [hexp, map_add, map_add, map_add,
                gen_anfCoeffAt_triple_eq_zero htri (linForm_mul_linForm_mem_polySubspace_two m1 m2), add_zero] at hz
            have hsolve : ∀ a b cc : ZMod 2, a + b + cc = 0 → b + cc = a := by decide
            exact hsolve _ _ _ hz
          obtain ⟨offIdx, hoffIdx, hv2_eq⟩ := checkD3AffRref_sound hInPart hInHom hEq2
          let off := xorList b4In.ker offIdx 0
          let sol := b4In.part ^^^ off
          have hm1_eq : m1 = natToVec c.d (sol &&& ((1 <<< c.d) - 1)) := by
            simpa [vs2] using block_extract_of_eq_natToVec hd_pos vs2 hv2_eq ⟨0, by simp⟩
          have hm2_eq : m2 = natToVec c.d ((sol >>> c.d) &&& ((1 <<< c.d) - 1)) := by
            simpa [vs2] using block_extract_of_eq_natToVec hd_pos vs2 hv2_eq ⟨1, by simp⟩
          let m1N := sol &&& ((1 <<< c.d) - 1); let m2N := (sol >>> c.d) &&& ((1 <<< c.d) - 1)
          have hhit := List.all_eq_true.mp hInCov off (xorList_mem_spanList b4In.ker hoffIdx)
          simp only [List.any_eq_true, beq_iff_eq] at hhit
          rcases hhit with ⟨⟨sol', pf4Qs⟩, hw_mem, hsol_eq⟩
          dsimp only at hsol_eq; rw [hsol_eq] at hw_mem
          have hw_ok := List.all_eq_true.mp hInAll (sol, pf4Qs) hw_mem
          simp only [Bool.and_eq_true, beq_iff_eq] at hw_ok
          rcases hw_ok with ⟨hPfValid, hPfCov⟩
          obtain ⟨mf₂, hmf₂, af₂, haf₂, hf₂_rep⟩ := (gen_mem_ambient_iff c hbLen f₂).mp hf₂A
          have hf₂_alt := gen_altMat_of_rep c hbAlt haf₂ hf₂_rep
          have hqtIff := gen_qtrap_iff c pp.qprime pp.qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hmf₂ hf₂A hf₂_alt
          by_contra hnotT
          have htb_f : (spanTT qt).testBit mf₂ = false := Bool.eq_false_iff.mpr fun ht => hnotT (hqtIff.1.mpr ht)
          have hall_tb : allOnes.testBit mf₂ = true := by
            dsimp only [allOnes]; rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
            exact decide_eq_true (by simpa [Nat.shiftLeft_eq] using hmf₂)
          let r0 := (S1 &&& S2) ^^^ d2QuadMulLin c.d S2 m1N ^^^ d2QuadMulLin c.d S1 m2N ^^^ wedgePacked c.d m1N m2N
          let eTT_sh := shiftEdgeTT c.d allOnes eTT r0
          have hcov_tb := congrArg (fun x => x.testBit mf₂) hPfCov
          rw [Nat.testBit_or, htb_f, Bool.or_false, hall_tb] at hcov_tb
          have hexists_q : ∃ q ∈ pf4Qs, (pf4TT eTT_sh q).testBit mf₂ = true := by
            have hfold : ∀ (l : List Nat) (acc : Nat),
                (l.foldl (fun a q => a ||| pf4TT eTT_sh q) acc).testBit mf₂ = true →
                acc.testBit mf₂ = true ∨ ∃ q ∈ l, (pf4TT eTT_sh q).testBit mf₂ = true := by
              intro l; induction l with
              | nil => intro acc h; exact Or.inl h
              | cons q qs ih =>
                  intro acc h; rw [List.foldl_cons] at h
                  rcases ih _ h with h1 | ⟨q', hq', ht⟩
                  · rw [Nat.testBit_or, Bool.or_eq_true] at h1
                    rcases h1 with ha | hb
                    · exact Or.inl ha
                    · exact Or.inr ⟨q, List.mem_cons_self .., hb⟩
                  · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq', ht⟩
            rcases hfold pf4Qs 0 hcov_tb with h0 | hq
            · simp at h0
            · exact hq
          rcases hexists_q with ⟨q, hqm, hqtb⟩
          have hqv := List.all_eq_true.mp hPfValid q hqm
          have hpf := pf4TT_shift_testBit hbLen r0 hqv hmf₂
          rw [hqtb] at hpf; simp only [↓reduceIte] at hpf
          have hdiff_alt : natToAltMat c.d (xorList c.basisS mf₂ 0 ^^^ r0) = wedgeMat l3 w4 := by
            have ha0 : altMat ((quadFunOfAlt (natToAltMat c.d S1) + linForm m1) *
                (quadFunOfAlt (natToAltMat c.d S2) + linForm m2)) = natToAltMat c.d r0 := by
              have hexp : (quadFunOfAlt (natToAltMat c.d S1) + linForm m1) *
                    (quadFunOfAlt (natToAltMat c.d S2) + linForm m2) =
                  quadFunOfAlt (natToAltMat c.d S1) * quadFunOfAlt (natToAltMat c.d S2) +
                  quadFunOfAlt (natToAltMat c.d S2) * linForm m1 +
                  quadFunOfAlt (natToAltMat c.d S1) * linForm m2 +
                  linForm m1 * linForm m2 := by funext t; simp only [Pi.add_apply, Pi.mul_apply]; ring
              rw [hexp, altMat_add, altMat_add, altMat_add,
                  altMat_quadFunOfAlt_mul_quadFunOfAlt (isAltMat_xorList hbAlt q1) (isAltMat_xorList hbAlt q2),
                  hm1_eq, hm2_eq,
                  altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q2),
                  altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q1),
                  altMat_linForm_mul_linForm,
                  ← natToAltMat_wedgePacked hd16 (and_mask_lt_two_pow _ c.d) (and_mask_lt_two_pow _ c.d)]
              simp only [r0, natToAltMat_xor]; abel
            rw [natToAltMat_xor, ← hf₂_alt, hf₂_eq, altMat_add, ha0, altMat_linForm_mul_linForm]
            have hzero : natToAltMat c.d r0 + natToAltMat c.d r0 = 0 := by
              ext i j; simp [MulMCFiniteLadder.z2_add_self]
            calc (natToAltMat c.d r0 + wedgeMat l3 w4) + natToAltMat c.d r0
                = (natToAltMat c.d r0 + natToAltMat c.d r0) + wedgeMat l3 w4 := by abel
              _ = wedgeMat l3 w4 := by rw [hzero, zero_add]
          have h4 := four_le_finrank_colSpace_of_pfaff4_ne_zero
            (hdiff_alt ▸ isAltMat_wedgeMat l3 w4) (by rw [← hpf]; decide)
          have hrk2 : HasAltRankLe 2 (natToAltMat c.d (xorList c.basisS mf₂ 0 ^^^ r0)) :=
            hdiff_alt ▸ hasAltRankLe_wedgeMat l3 w4
          unfold HasAltRankLe at hrk2; omega
        · -- Subcase `q4 = q2`: `(q1 + l1 + l3)(q2 + l2) + l3*(l2 + l4) = f₂`!
          let m1 := l1 + l3; let m2 := l2; let w4 := l2 + l4
          have hlinM1 : linForm m1 = linForm l1 + linForm l3 := by funext t; simp [m1, linForm, add_mul, Finset.sum_add_distrib]
          have hlinW4 : linForm w4 = linForm l2 + linForm l4 := by funext t; simp [w4, linForm, add_mul, Finset.sum_add_distrib]
          have hf₂_eq : f₂ = (quadFunOfAlt (natToAltMat c.d S1) + linForm m1) *
              (quadFunOfAlt (natToAltMat c.d S2) + linForm m2) + linForm l3 * linForm w4 := by
            funext t; have ht := congrFun heq2 t; have hm1t := congrFun hlinM1 t; have hw4t := congrFun hlinW4 t
            simp only [Pi.add_apply, Pi.mul_apply] at ht hm1t hw4t ⊢
            have hq4e : xorList qt q4Idx 0 = q2 := hq4_2
            rw [hq4e] at ht; rw [hm1t, hw4t]
            have h2z : ∀ x : ZMod 2, x + x = 0 := MulMCFiniteLadder.z2_add_self
            have hft : f₂ t = linForm l3 t * (quadFunOfAlt (natToAltMat c.d S2) t + linForm l4 t) +
                (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
                (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t) := by
              calc f₂ t = (f₂ t + (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
                    (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t)) +
                    (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
                    (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t) := by rw [add_assoc, h2z, add_zero]
                _ = _ := by rw [← ht]
            rw [hft]
            have hid : ∀ s1 s2 x1 x2 x3 x4 : ZMod 2,
                x3 * (s2 + x4) + (s1 + x1) * (s2 + x2) =
                (s1 + (x1 + x3)) * (s2 + x2) + x3 * (x2 + x4) := by decide
            exact hid _ _ _ _ _ _
          have hdeg3_P2 : (quadFunOfAlt (natToAltMat c.d S1) + linForm m1) *
              (quadFunOfAlt (natToAltMat c.d S2) + linForm m2) ∈ polySubspace c.d 2 := by
            have h1 : (quadFunOfAlt (natToAltMat c.d S1) + linForm m1) *
                (quadFunOfAlt (natToAltMat c.d S2) + linForm m2) = f₂ + linForm l3 * linForm w4 := by
              rw [hf₂_eq, add_assoc, f2fun_add_self, add_zero]
            rw [h1]; exact Submodule.add_mem _ (hA_le_P2 hf₂A) (linForm_mul_linForm_mem_polySubspace_two _ _)
          let vs2 : Fin ([S2, S1].length) → Fin c.d → ZMod 2 := fun j => if j.val = 0 then m1 else m2
          let v2 : Fin ([S2, S1].length * c.d) → ZMod 2 := fun idx =>
            vs2 ⟨idx.val / c.d, Nat.div_lt_of_lt_mul (mul_comm _ c.d ▸ idx.isLt)⟩ ⟨idx.val % c.d, Nat.mod_lt _ hd_pos⟩
          have hEq2 : ∀ tri, tripleOrdered c.d tri = true → tri < 4096 →
              dotProduct (natToVec ([S2, S1].length * c.d) (packD3Row c.d [S2, S1] tri)) v2 =
                if d3QuadMulQuad S1 S2 tri then 1 else 0 := by
            intro tri htri _
            have hdp := packD3Row_dotProduct (Ss := [S2, S1]) htri vs2
            change dotProduct (natToVec ([S2, S1].length * c.d) (packD3Row c.d [S2, S1] tri)) v2 = _ at hdp
            rw [hdp]
            change (∑ j : Fin 2, dotProduct (natToVec c.d (d3RowPacked ([S2, S1][j.val]) tri)) (vs2 j)) = _
            rw [Fin.sum_univ_two]
            simp only [Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ, vs2, ↓reduceIte,
              Nat.one_ne_zero, d3RowPacked_dotProduct htri, d3QuadMulQuad_z2 htri]
            have hexp : (quadFunOfAlt (natToAltMat c.d S1) + linForm m1) *
                  (quadFunOfAlt (natToAltMat c.d S2) + linForm m2) =
                quadFunOfAlt (natToAltMat c.d S1) * quadFunOfAlt (natToAltMat c.d S2) +
                quadFunOfAlt (natToAltMat c.d S2) * linForm m1 +
                quadFunOfAlt (natToAltMat c.d S1) * linForm m2 +
                linForm m1 * linForm m2 := by funext t; simp only [Pi.add_apply, Pi.mul_apply]; ring
            have hz := gen_anfCoeffAt_triple_eq_zero htri hdeg3_P2
            rw [hexp, map_add, map_add, map_add,
                gen_anfCoeffAt_triple_eq_zero htri (linForm_mul_linForm_mem_polySubspace_two m1 m2), add_zero] at hz
            have hsolve : ∀ a b cc : ZMod 2, a + b + cc = 0 → b + cc = a := by decide
            exact hsolve _ _ _ hz
          obtain ⟨offIdx, hoffIdx, hv2_eq⟩ := checkD3AffRref_sound hInPart hInHom hEq2
          let off := xorList b4In.ker offIdx 0
          let sol := b4In.part ^^^ off
          have hm1_eq : m1 = natToVec c.d (sol &&& ((1 <<< c.d) - 1)) := by
            simpa [vs2] using block_extract_of_eq_natToVec hd_pos vs2 hv2_eq ⟨0, by simp⟩
          have hm2_eq : m2 = natToVec c.d ((sol >>> c.d) &&& ((1 <<< c.d) - 1)) := by
            simpa [vs2] using block_extract_of_eq_natToVec hd_pos vs2 hv2_eq ⟨1, by simp⟩
          let m1N := sol &&& ((1 <<< c.d) - 1); let m2N := (sol >>> c.d) &&& ((1 <<< c.d) - 1)
          have hhit := List.all_eq_true.mp hInCov off (xorList_mem_spanList b4In.ker hoffIdx)
          simp only [List.any_eq_true, beq_iff_eq] at hhit
          rcases hhit with ⟨⟨sol', pf4Qs⟩, hw_mem, hsol_eq⟩
          dsimp only at hsol_eq; rw [hsol_eq] at hw_mem
          have hw_ok := List.all_eq_true.mp hInAll (sol, pf4Qs) hw_mem
          simp only [Bool.and_eq_true, beq_iff_eq] at hw_ok
          rcases hw_ok with ⟨hPfValid, hPfCov⟩
          obtain ⟨mf₂, hmf₂, af₂, haf₂, hf₂_rep⟩ := (gen_mem_ambient_iff c hbLen f₂).mp hf₂A
          have hf₂_alt := gen_altMat_of_rep c hbAlt haf₂ hf₂_rep
          have hqtIff := gen_qtrap_iff c pp.qprime pp.qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hmf₂ hf₂A hf₂_alt
          by_contra hnotT
          have htb_f : (spanTT qt).testBit mf₂ = false := Bool.eq_false_iff.mpr fun ht => hnotT (hqtIff.1.mpr ht)
          have hall_tb : allOnes.testBit mf₂ = true := by
            dsimp only [allOnes]; rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
            exact decide_eq_true (by simpa [Nat.shiftLeft_eq] using hmf₂)
          let r0 := (S1 &&& S2) ^^^ d2QuadMulLin c.d S2 m1N ^^^ d2QuadMulLin c.d S1 m2N ^^^ wedgePacked c.d m1N m2N
          let eTT_sh := shiftEdgeTT c.d allOnes eTT r0
          have hcov_tb := congrArg (fun x => x.testBit mf₂) hPfCov
          rw [Nat.testBit_or, htb_f, Bool.or_false, hall_tb] at hcov_tb
          have hexists_q : ∃ q ∈ pf4Qs, (pf4TT eTT_sh q).testBit mf₂ = true := by
            have hfold : ∀ (l : List Nat) (acc : Nat),
                (l.foldl (fun a q => a ||| pf4TT eTT_sh q) acc).testBit mf₂ = true →
                acc.testBit mf₂ = true ∨ ∃ q ∈ l, (pf4TT eTT_sh q).testBit mf₂ = true := by
              intro l; induction l with
              | nil => intro acc h; exact Or.inl h
              | cons q qs ih =>
                  intro acc h; rw [List.foldl_cons] at h
                  rcases ih _ h with h1 | ⟨q', hq', ht⟩
                  · rw [Nat.testBit_or, Bool.or_eq_true] at h1
                    rcases h1 with ha | hb
                    · exact Or.inl ha
                    · exact Or.inr ⟨q, List.mem_cons_self .., hb⟩
                  · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq', ht⟩
            rcases hfold pf4Qs 0 hcov_tb with h0 | hq
            · simp at h0
            · exact hq
          rcases hexists_q with ⟨q, hqm, hqtb⟩
          have hqv := List.all_eq_true.mp hPfValid q hqm
          have hpf := pf4TT_shift_testBit hbLen r0 hqv hmf₂
          rw [hqtb] at hpf; simp only [↓reduceIte] at hpf
          have hdiff_alt : natToAltMat c.d (xorList c.basisS mf₂ 0 ^^^ r0) = wedgeMat l3 w4 := by
            have ha0 : altMat ((quadFunOfAlt (natToAltMat c.d S1) + linForm m1) *
                (quadFunOfAlt (natToAltMat c.d S2) + linForm m2)) = natToAltMat c.d r0 := by
              have hexp : (quadFunOfAlt (natToAltMat c.d S1) + linForm m1) *
                    (quadFunOfAlt (natToAltMat c.d S2) + linForm m2) =
                  quadFunOfAlt (natToAltMat c.d S1) * quadFunOfAlt (natToAltMat c.d S2) +
                  quadFunOfAlt (natToAltMat c.d S2) * linForm m1 +
                  quadFunOfAlt (natToAltMat c.d S1) * linForm m2 +
                  linForm m1 * linForm m2 := by funext t; simp only [Pi.add_apply, Pi.mul_apply]; ring
              rw [hexp, altMat_add, altMat_add, altMat_add,
                  altMat_quadFunOfAlt_mul_quadFunOfAlt (isAltMat_xorList hbAlt q1) (isAltMat_xorList hbAlt q2),
                  hm1_eq, hm2_eq,
                  altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q2),
                  altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q1),
                  altMat_linForm_mul_linForm,
                  ← natToAltMat_wedgePacked hd16 (and_mask_lt_two_pow _ c.d) (and_mask_lt_two_pow _ c.d)]
              simp only [r0, natToAltMat_xor]; abel
            rw [natToAltMat_xor, ← hf₂_alt, hf₂_eq, altMat_add, ha0, altMat_linForm_mul_linForm]
            have hzero : natToAltMat c.d r0 + natToAltMat c.d r0 = 0 := by ext i j; simp [MulMCFiniteLadder.z2_add_self]
            calc (natToAltMat c.d r0 + wedgeMat l3 w4) + natToAltMat c.d r0
                = (natToAltMat c.d r0 + natToAltMat c.d r0) + wedgeMat l3 w4 := by abel
              _ = wedgeMat l3 w4 := by rw [hzero, zero_add]
          have h4 := four_le_finrank_colSpace_of_pfaff4_ne_zero
            (hdiff_alt ▸ isAltMat_wedgeMat l3 w4) (by rw [← hpf]; decide)
          have hrk2 : HasAltRankLe 2 (natToAltMat c.d (xorList c.basisS mf₂ 0 ^^^ r0)) :=
            hdiff_alt ▸ hasAltRankLe_wedgeMat l3 w4
          unfold HasAltRankLe at hrk2; omega
        · -- Subcase `q4 = q1 ^^^ q2`: `(q1 + l1 + l3)(q2 + l2 + l3) + l3*(l1 + l2 + l3 + l4) = f₂`!
          let m1 := l1 + l3; let m2 := l2 + l3; let w4 := l1 + l2 + l3 + l4
          have hlinM1 : linForm m1 = linForm l1 + linForm l3 := by funext t; simp [m1, linForm, add_mul, Finset.sum_add_distrib]
          have hlinM2 : linForm m2 = linForm l2 + linForm l3 := by funext t; simp [m2, linForm, add_mul, Finset.sum_add_distrib]
          have hlinW4 : linForm w4 = linForm l1 + linForm l2 + linForm l3 + linForm l4 := by
            funext t; simp [w4, linForm, add_mul, Finset.sum_add_distrib]
          have hq12_fun : quadFunOfAlt (natToAltMat c.d (xorList c.basisS (q1 ^^^ q2) 0)) =
              quadFunOfAlt (natToAltMat c.d S1) + quadFunOfAlt (natToAltMat c.d S2) := by
            rw [xorList_xor, natToAltMat_xor, quadFunOfAlt_add]
          have hf₂_eq : f₂ = (quadFunOfAlt (natToAltMat c.d S1) + linForm m1) *
              (quadFunOfAlt (natToAltMat c.d S2) + linForm m2) + linForm l3 * linForm w4 := by
            funext t; have ht := congrFun heq2 t; have hm1t := congrFun hlinM1 t; have hm2t := congrFun hlinM2 t
            have hw4t := congrFun hlinW4 t; have hq12t := congrFun hq12_fun t
            simp only [Pi.add_apply, Pi.mul_apply] at ht hm1t hm2t hw4t hq12t ⊢
            have hq4e : xorList qt q4Idx 0 = q1 ^^^ q2 := hq4_12
            rw [hq4e] at ht; rw [hq12t] at ht; rw [hm1t, hm2t, hw4t]
            have h2z : ∀ x : ZMod 2, x + x = 0 := MulMCFiniteLadder.z2_add_self
            have hft : f₂ t = linForm l3 t * (quadFunOfAlt (natToAltMat c.d S1) t + quadFunOfAlt (natToAltMat c.d S2) t + linForm l4 t) +
                (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
                (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t) := by
              calc f₂ t = (f₂ t + (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
                    (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t)) +
                    (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
                    (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t) := by rw [add_assoc, h2z, add_zero]
                _ = _ := by rw [← ht]
            rw [hft]
            have hid : ∀ s1 s2 x1 x2 x3 x4 : ZMod 2,
                x3 * (s1 + s2 + x4) + (s1 + x1) * (s2 + x2) =
                (s1 + (x1 + x3)) * (s2 + (x2 + x3)) + x3 * (x1 + x2 + x3 + x4) := by decide
            exact hid _ _ _ _ _ _
          have hdeg3_P2 : (quadFunOfAlt (natToAltMat c.d S1) + linForm m1) *
              (quadFunOfAlt (natToAltMat c.d S2) + linForm m2) ∈ polySubspace c.d 2 := by
            have h1 : (quadFunOfAlt (natToAltMat c.d S1) + linForm m1) *
                (quadFunOfAlt (natToAltMat c.d S2) + linForm m2) = f₂ + linForm l3 * linForm w4 := by
              rw [hf₂_eq, add_assoc, f2fun_add_self, add_zero]
            rw [h1]; exact Submodule.add_mem _ (hA_le_P2 hf₂A) (linForm_mul_linForm_mem_polySubspace_two _ _)
          let vs2 : Fin ([S2, S1].length) → Fin c.d → ZMod 2 := fun j => if j.val = 0 then m1 else m2
          let v2 : Fin ([S2, S1].length * c.d) → ZMod 2 := fun idx =>
            vs2 ⟨idx.val / c.d, Nat.div_lt_of_lt_mul (mul_comm _ c.d ▸ idx.isLt)⟩ ⟨idx.val % c.d, Nat.mod_lt _ hd_pos⟩
          have hEq2 : ∀ tri, tripleOrdered c.d tri = true → tri < 4096 →
              dotProduct (natToVec ([S2, S1].length * c.d) (packD3Row c.d [S2, S1] tri)) v2 =
                if d3QuadMulQuad S1 S2 tri then 1 else 0 := by
            intro tri htri _
            have hdp := packD3Row_dotProduct (Ss := [S2, S1]) htri vs2
            change dotProduct (natToVec ([S2, S1].length * c.d) (packD3Row c.d [S2, S1] tri)) v2 = _ at hdp
            rw [hdp]
            change (∑ j : Fin 2, dotProduct (natToVec c.d (d3RowPacked ([S2, S1][j.val]) tri)) (vs2 j)) = _
            rw [Fin.sum_univ_two]
            simp only [Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ, vs2, ↓reduceIte,
              Nat.one_ne_zero, d3RowPacked_dotProduct htri, d3QuadMulQuad_z2 htri]
            have hexp : (quadFunOfAlt (natToAltMat c.d S1) + linForm m1) *
                  (quadFunOfAlt (natToAltMat c.d S2) + linForm m2) =
                quadFunOfAlt (natToAltMat c.d S1) * quadFunOfAlt (natToAltMat c.d S2) +
                quadFunOfAlt (natToAltMat c.d S2) * linForm m1 +
                quadFunOfAlt (natToAltMat c.d S1) * linForm m2 +
                linForm m1 * linForm m2 := by funext t; simp only [Pi.add_apply, Pi.mul_apply]; ring
            have hz := gen_anfCoeffAt_triple_eq_zero htri hdeg3_P2
            rw [hexp, map_add, map_add, map_add,
                gen_anfCoeffAt_triple_eq_zero htri (linForm_mul_linForm_mem_polySubspace_two m1 m2), add_zero] at hz
            have hsolve : ∀ a b cc : ZMod 2, a + b + cc = 0 → b + cc = a := by decide
            exact hsolve _ _ _ hz
          obtain ⟨offIdx, hoffIdx, hv2_eq⟩ := checkD3AffRref_sound hInPart hInHom hEq2
          let off := xorList b4In.ker offIdx 0
          let sol := b4In.part ^^^ off
          have hm1_eq : m1 = natToVec c.d (sol &&& ((1 <<< c.d) - 1)) := by
            simpa [vs2] using block_extract_of_eq_natToVec hd_pos vs2 hv2_eq ⟨0, by simp⟩
          have hm2_eq : m2 = natToVec c.d ((sol >>> c.d) &&& ((1 <<< c.d) - 1)) := by
            simpa [vs2] using block_extract_of_eq_natToVec hd_pos vs2 hv2_eq ⟨1, by simp⟩
          let m1N := sol &&& ((1 <<< c.d) - 1); let m2N := (sol >>> c.d) &&& ((1 <<< c.d) - 1)
          have hhit := List.all_eq_true.mp hInCov off (xorList_mem_spanList b4In.ker hoffIdx)
          simp only [List.any_eq_true, beq_iff_eq] at hhit
          rcases hhit with ⟨⟨sol', pf4Qs⟩, hw_mem, hsol_eq⟩
          dsimp only at hsol_eq; rw [hsol_eq] at hw_mem
          have hw_ok := List.all_eq_true.mp hInAll (sol, pf4Qs) hw_mem
          simp only [Bool.and_eq_true, beq_iff_eq] at hw_ok
          rcases hw_ok with ⟨hPfValid, hPfCov⟩
          obtain ⟨mf₂, hmf₂, af₂, haf₂, hf₂_rep⟩ := (gen_mem_ambient_iff c hbLen f₂).mp hf₂A
          have hf₂_alt := gen_altMat_of_rep c hbAlt haf₂ hf₂_rep
          have hqtIff := gen_qtrap_iff c pp.qprime pp.qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hmf₂ hf₂A hf₂_alt
          by_contra hnotT
          have htb_f : (spanTT qt).testBit mf₂ = false := Bool.eq_false_iff.mpr fun ht => hnotT (hqtIff.1.mpr ht)
          have hall_tb : allOnes.testBit mf₂ = true := by
            dsimp only [allOnes]; rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
            exact decide_eq_true (by simpa [Nat.shiftLeft_eq] using hmf₂)
          let r0 := (S1 &&& S2) ^^^ d2QuadMulLin c.d S2 m1N ^^^ d2QuadMulLin c.d S1 m2N ^^^ wedgePacked c.d m1N m2N
          let eTT_sh := shiftEdgeTT c.d allOnes eTT r0
          have hcov_tb := congrArg (fun x => x.testBit mf₂) hPfCov
          rw [Nat.testBit_or, htb_f, Bool.or_false, hall_tb] at hcov_tb
          have hexists_q : ∃ q ∈ pf4Qs, (pf4TT eTT_sh q).testBit mf₂ = true := by
            have hfold : ∀ (l : List Nat) (acc : Nat),
                (l.foldl (fun a q => a ||| pf4TT eTT_sh q) acc).testBit mf₂ = true →
                acc.testBit mf₂ = true ∨ ∃ q ∈ l, (pf4TT eTT_sh q).testBit mf₂ = true := by
              intro l; induction l with
              | nil => intro acc h; exact Or.inl h
              | cons q qs ih =>
                  intro acc h; rw [List.foldl_cons] at h
                  rcases ih _ h with h1 | ⟨q', hq', ht⟩
                  · rw [Nat.testBit_or, Bool.or_eq_true] at h1
                    rcases h1 with ha | hb
                    · exact Or.inl ha
                    · exact Or.inr ⟨q, List.mem_cons_self .., hb⟩
                  · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq', ht⟩
            rcases hfold pf4Qs 0 hcov_tb with h0 | hq
            · simp at h0
            · exact hq
          rcases hexists_q with ⟨q, hqm, hqtb⟩
          have hqv := List.all_eq_true.mp hPfValid q hqm
          have hpf := pf4TT_shift_testBit hbLen r0 hqv hmf₂
          rw [hqtb] at hpf; simp only [↓reduceIte] at hpf
          have hdiff_alt : natToAltMat c.d (xorList c.basisS mf₂ 0 ^^^ r0) = wedgeMat l3 w4 := by
            have ha0 : altMat ((quadFunOfAlt (natToAltMat c.d S1) + linForm m1) *
                (quadFunOfAlt (natToAltMat c.d S2) + linForm m2)) = natToAltMat c.d r0 := by
              have hexp : (quadFunOfAlt (natToAltMat c.d S1) + linForm m1) *
                    (quadFunOfAlt (natToAltMat c.d S2) + linForm m2) =
                  quadFunOfAlt (natToAltMat c.d S1) * quadFunOfAlt (natToAltMat c.d S2) +
                  quadFunOfAlt (natToAltMat c.d S2) * linForm m1 +
                  quadFunOfAlt (natToAltMat c.d S1) * linForm m2 +
                  linForm m1 * linForm m2 := by funext t; simp only [Pi.add_apply, Pi.mul_apply]; ring
              rw [hexp, altMat_add, altMat_add, altMat_add,
                  altMat_quadFunOfAlt_mul_quadFunOfAlt (isAltMat_xorList hbAlt q1) (isAltMat_xorList hbAlt q2),
                  hm1_eq, hm2_eq,
                  altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q2),
                  altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q1),
                  altMat_linForm_mul_linForm,
                  ← natToAltMat_wedgePacked hd16 (and_mask_lt_two_pow _ c.d) (and_mask_lt_two_pow _ c.d)]
              simp only [r0, natToAltMat_xor]; abel
            rw [natToAltMat_xor, ← hf₂_alt, hf₂_eq, altMat_add, ha0, altMat_linForm_mul_linForm]
            have hzero : natToAltMat c.d r0 + natToAltMat c.d r0 = 0 := by ext i j; simp [MulMCFiniteLadder.z2_add_self]
            calc (natToAltMat c.d r0 + wedgeMat l3 w4) + natToAltMat c.d r0
                = (natToAltMat c.d r0 + natToAltMat c.d r0) + wedgeMat l3 w4 := by abel
              _ = wedgeMat l3 w4 := by rw [hzero, zero_add]
          have h4 := four_le_finrank_colSpace_of_pfaff4_ne_zero
            (hdiff_alt ▸ isAltMat_wedgeMat l3 w4) (by rw [← hpf]; decide)
          have hrk2 : HasAltRankLe 2 (natToAltMat c.d (xorList c.basisS mf₂ 0 ^^^ r0)) :=
            hdiff_alt ▸ hasAltRankLe_wedgeMat l3 w4
          unfold HasAltRankLe at hrk2; omega
        · -- Subcase `q4 ∉ {q1, q2, q1 ^^^ q2}` (`b4Out`): `3d`-variable system `[S2, S1, S4]`!
          simp only [List.any_eq_true] at hOutHit
          rcases hOutHit with ⟨e, he_mem, he_idx⟩
          have he_ok := List.all_eq_true.mp hOutAll e he_mem
          let vs3 : Fin ([S2, S1, S4].length) → Fin c.d → ZMod 2 := fun j => if j.val = 0 then l1 else if j.val = 1 then l2 else l3
          let v3 : Fin ([S2, S1, S4].length * c.d) → ZMod 2 := fun idx =>
            vs3 ⟨idx.val / c.d, Nat.div_lt_of_lt_mul (mul_comm _ c.d ▸ idx.isLt)⟩ ⟨idx.val % c.d, Nat.mod_lt _ hd_pos⟩
          have hEq3 : ∀ tri, tripleOrdered c.d tri = true →
              dotProduct (natToVec ([S2, S1, S4].length * c.d) (packD3Row c.d [S2, S1, S4] tri)) v3 =
                if d3QuadMulQuad S1 S2 tri then 1 else 0 := by
            intro tri htri
            have hdp := packD3Row_dotProduct (Ss := [S2, S1, S4]) htri vs3
            change dotProduct (natToVec ([S2, S1, S4].length * c.d) (packD3Row c.d [S2, S1, S4] tri)) v3 = _ at hdp
            rw [hdp]
            change (∑ j : Fin 3, dotProduct (natToVec c.d (d3RowPacked ([S2, S1, S4][j.val]) tri)) (vs3 j)) = _
            rw [Fin.sum_univ_three]
            simp only [Fin.val_zero, Fin.val_one, Fin.val_two, List.getElem_cons_zero, List.getElem_cons_succ,
              vs3, ↓reduceIte, Nat.one_ne_zero, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
              d3RowPacked_dotProduct htri, d3QuadMulQuad_z2 htri]
            have hdiff_p2 : quadFunOfAlt (natToAltMat c.d S1) * quadFunOfAlt (natToAltMat c.d S2) +
                quadFunOfAlt (natToAltMat c.d S2) * linForm l1 +
                quadFunOfAlt (natToAltMat c.d S1) * linForm l2 +
                quadFunOfAlt (natToAltMat c.d S4) * linForm l3 ∈ polySubspace c.d 2 := by
              have h1 : quadFunOfAlt (natToAltMat c.d S1) * quadFunOfAlt (natToAltMat c.d S2) +
                  quadFunOfAlt (natToAltMat c.d S2) * linForm l1 +
                  quadFunOfAlt (natToAltMat c.d S1) * linForm l2 +
                  quadFunOfAlt (natToAltMat c.d S4) * linForm l3 =
                  f₂ + linForm l1 * linForm l2 + linForm l3 * linForm l4 := by
                funext t; have ht := congrFun heq2 t
                simp only [S4, q4, Pi.add_apply, Pi.mul_apply] at ht ⊢
                have h2z : ∀ x : ZMod 2, x + x = 0 := MulMCFiniteLadder.z2_add_self
                have hft : f₂ t = linForm l3 t * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList qt q4Idx 0) 0)) t + linForm l4 t) +
                    (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
                    (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t) := by
                  calc f₂ t = (f₂ t + (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
                        (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t)) +
                        (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
                        (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t) := by rw [add_assoc, h2z, add_zero]
                    _ = _ := by rw [← ht]
                rw [hft]
                have hid : ∀ s1 s2 s4 x1 x2 x3 x4 : ZMod 2,
                    s1 * s2 + s2 * x1 + s1 * x2 + s4 * x3 =
                    (x3 * (s4 + x4) + (s1 + x1) * (s2 + x2)) + x1 * x2 + x3 * x4 := by decide
                exact hid _ _ _ _ _ _ _
              rw [h1]
              exact Submodule.add_mem _ (Submodule.add_mem _ (hA_le_P2 hf₂A)
                (linForm_mul_linForm_mem_polySubspace_two _ _)) (linForm_mul_linForm_mem_polySubspace_two _ _)
            have hz := gen_anfCoeffAt_triple_eq_zero htri hdiff_p2
            rw [map_add, map_add, map_add] at hz
            have hsolve : ∀ a b cc ee : ZMod 2, a + b + cc + ee = 0 → b + cc + ee = a := by decide
            exact hsolve _ _ _ _ hz
          cases he_pat : e with
          | incons i tris =>
              rw [he_pat] at he_idx he_ok
              have hi : i = q4Idx := beq_iff_eq.mp he_idx; subst hi
              exact absurd (checkD3Incons_sound he_ok hEq3) id
          | sols i part tris ker pivs dual frees fcombs wits solWits =>
              rw [he_pat] at he_idx he_ok
              have hi : i = q4Idx := beq_iff_eq.mp he_idx; subst hi
              simp only [Bool.and_eq_true, decide_eq_true_eq] at he_ok
              rcases he_ok with ⟨⟨⟨⟨_, hPart⟩, hHom3⟩, hSolCov⟩, hSolAll⟩
              obtain ⟨offIdx, hoffIdx, hv3_eq⟩ := checkD3AffRref_sound hPart hHom3 (fun tri htri _ => hEq3 tri htri)
              let off := xorList ker offIdx 0
              let sol := part ^^^ off
              have hl1_eq : l1 = natToVec c.d (sol &&& ((1 <<< c.d) - 1)) := by
                simpa [vs3] using block_extract_of_eq_natToVec hd_pos vs3 hv3_eq ⟨0, by simp⟩
              have hl2_eq : l2 = natToVec c.d ((sol >>> c.d) &&& ((1 <<< c.d) - 1)) := by
                simpa [vs3] using block_extract_of_eq_natToVec hd_pos vs3 hv3_eq ⟨1, by simp⟩
              have hl3_eq : l3 = natToVec c.d ((sol >>> (2 * c.d)) &&& ((1 <<< c.d) - 1)) := by
                simpa [vs3] using block_extract_of_eq_natToVec hd_pos vs3 hv3_eq ⟨2, by simp⟩
              let l1N := sol &&& ((1 <<< c.d) - 1)
              let l2N := (sol >>> c.d) &&& ((1 <<< c.d) - 1)
              let l3N := (sol >>> (2 * c.d)) &&& ((1 <<< c.d) - 1)
              have hhit := List.all_eq_true.mp hSolCov off (xorList_mem_spanList ker hoffIdx)
              simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hhit
              rcases hhit with hl3_zero | ⟨⟨sol', wit⟩, hw_mem, hsol_eq⟩
              · -- `deg_3(S4 * l3) = 0` ⇒ `linForm l3 * (q4 + l4) ∈ Poly_2`, contradicting `g' ∉ Poly_2`!
                exfalso; apply hg'_notP2
                have hql3_p2 : quadFunOfAlt (natToAltMat c.d S4) * linForm l3 ∈ polySubspace c.d 2 := by
                  have hql3_p3 : quadFunOfAlt (natToAltMat c.d S4) * linForm l3 ∈ polySubspace c.d 3 :=
                    polySubspace_mul_mem_of_le (quadFunOfAlt_mem_polySubspace _) (linForm_mem_polySubspace_one _) (by omega)
                  rw [mem_polySubspace_iff_f2Degree_le, f2Degree_le_iff]
                  intro T hTne
                  have hTle3 := f2Degree_le_iff.mp ((mem_polySubspace_iff_f2Degree_le _).mp hql3_p3) T hTne
                  by_contra hgt2
                  have hcard3 : T.card = 3 := by omega
                  let L := T.sort (· ≤ ·)
                  have hLlen : L.length = 3 := by rw [Finset.length_sort, hcard3]
                  have hLsorted : L.Pairwise (· < ·) := by
                    have hle := Finset.pairwise_sort T (· ≤ ·)
                    have hnd := Finset.sort_nodup T (· ≤ ·)
                    rw [List.pairwise_iff_getElem]
                    intro i j hi hj hij
                    refine lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij) fun heq => ?_
                    have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
                    simp at this; omega
                  let a : Fin c.d := L[0]'(by omega); let b : Fin c.d := L[1]'(by omega); let e' : Fin c.d := L[2]'(by omega)
                  have hab : a.val < b.val := List.pairwise_iff_getElem.mp hLsorted 0 1 (by omega) (by omega) (by omega)
                  have hbe : b.val < e'.val := List.pairwise_iff_getElem.mp hLsorted 1 2 (by omega) (by omega) (by omega)
                  have hTeq : T = {a, b, e'} := by
                    ext x; rw [← Finset.mem_sort (· ≤ ·)]
                    change x ∈ L ↔ x ∈ ({a, b, e'} : Finset (Fin c.d))
                    have hL3 : L = [a, b, e'] := by
                      cases hL : L with
                      | nil => simp [hL] at hLlen
                      | cons x0 t1 =>
                        cases t1 with
                        | nil => simp [hL] at hLlen
                        | cons x1 t2 =>
                          cases t2 with
                          | nil => simp [hL] at hLlen
                          | cons x2 t3 =>
                            cases t3 with
                            | nil => simp [a, b, e', hL]
                            | cons _ _ => simp [hL] at hLlen
                    rw [hL3]; simp
                  have hzero : anfCoeffAt T (quadFunOfAlt (natToAltMat c.d S4) * linForm l3) = 0 := by
                    rw [hTeq, hl3_eq]; exact checkDeg3QLZero_sound hd16 hl3_zero a b e' hab hbe
                  rw [← boolFunToZ2_f2ToBool (quadFunOfAlt (natToAltMat c.d S4) * linForm l3), anfCoeffAt_boolFunToZ2] at hzero
                  exact hTne hzero
                have hg_eq : g' = (quadFunOfAlt (natToAltMat c.d S4) * linForm l3 + linForm l3 * linForm l4) + f₂ := by
                  have h1 : g' = linForm l3 * (quadFunOfAlt (natToAltMat c.d S4) + linForm l4) + f₂ := by
                    rw [heq2, add_comm f₂ g', add_assoc, f2fun_add_self, add_zero]
                  rw [h1]; funext t; simp only [Pi.add_apply, Pi.mul_apply]; ring
                change g' ∈ polySubspace c.d 2; rw [hg_eq]
                exact Submodule.add_mem _ (Submodule.add_mem _ hql3_p2 (linForm_mul_linForm_mem_polySubspace_two _ _)) (hA_le_P2 hf₂A)
              · dsimp only at hsol_eq; rw [hsol_eq] at hw_mem
                have hw_ok := List.all_eq_true.mp hSolAll (sol, wit) hw_mem
                obtain ⟨mf₂, hmf₂, af₂, haf₂, hf₂_rep⟩ := (gen_mem_ambient_iff c hbLen f₂).mp hf₂A
                have hf₂_alt := gen_altMat_of_rep c hbAlt haf₂ hf₂_rep
                have hqtIff := gen_qtrap_iff c pp.qprime pp.qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hmf₂ hf₂A hf₂_alt
                let r0 := (S1 &&& S2) ^^^ d2QuadMulLinSWAR c.d S2 l1N ^^^ d2QuadMulLinSWAR c.d S1 l2N ^^^
                  d2QuadMulLinSWAR c.d S4 l3N ^^^ wedgePackedSWAR c.d l1N l2N
                have halt_eq : natToAltMat c.d (xorList c.basisS mf₂ 0) =
                    natToAltMat c.d r0 + ∑ i : Fin ([l3N].length), wedgeMat (natToVec c.d [l3N][i.val]) ((fun _ => l4) i) := by
                  have hf₂_eq : f₂ = g' + linForm l3 * (quadFunOfAlt (natToAltMat c.d S4) + linForm l4) := by
                    rw [heq2, add_comm g' _, add_assoc, f2fun_add_self, add_zero]
                  have hexp : g' = quadFunOfAlt (natToAltMat c.d S1) * quadFunOfAlt (natToAltMat c.d S2) +
                      quadFunOfAlt (natToAltMat c.d S2) * linForm l1 +
                      quadFunOfAlt (natToAltMat c.d S1) * linForm l2 +
                      linForm l1 * linForm l2 := by funext t; simp only [g', Pi.add_apply, Pi.mul_apply]; ring
                  rw [← hf₂_alt, hf₂_eq, altMat_add, hexp, altMat_add, altMat_add, altMat_add,
                      mul_add, altMat_add, mul_comm (linForm l3),
                      altMat_quadFunOfAlt_mul_quadFunOfAlt (isAltMat_xorList hbAlt q1) (isAltMat_xorList hbAlt q2),
                      hl1_eq, hl2_eq, hl3_eq,
                      altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q2),
                      altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q1),
                      altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q4),
                      altMat_linForm_mul_linForm, altMat_linForm_mul_linForm,
                      ← natToAltMat_d2QuadMulLinSWAR hd8, ← natToAltMat_d2QuadMulLinSWAR hd8,
                      ← natToAltMat_d2QuadMulLinSWAR hd8, ← natToAltMat_wedgePackedSWAR hd8]
                  change _ = natToAltMat c.d r0 + ∑ i : Fin 1, wedgeMat (natToVec c.d [l3N][i.val]) ((fun _ => l4) i)
                  simp only [Fin.sum_univ_one, Fin.val_zero, List.getElem_cons_zero, r0, natToAltMat_xor]; abel
                obtain ⟨_, hw_raw⟩ := checkBankResWit_to_checkResidueWit hd8 hbLen hBank hw_ok
                exact hqtIff.2.1.mpr (no_wedge_hit_of_dualWit hbLen hw_raw (fun _ => l4) halt_eq)
      · -- Branch 2 (`deg_4 = 0`): `(q3 + l3)(q4 + l4) = f₂ + g'`!
        apply hf₂_to_f
        let S3 := xorList c.basisS q3 0; let S4 := xorList c.basisS q4 0
        have hsep := List.all_eq_true.mp (List.all_eq_true.mp hSepAll q3 hq3_sp) q4 hq4_sp
        simp only [hq34, hq4x, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hsep
        have hnot_nz : ¬ (quadsNz.any (fun q =>
            deg4Packed S3 S4 (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15)) = true) := by
          simp only [List.any_eq_true]
          rintro ⟨q, hq_mem, hq_d4⟩
          have hqo := List.all_eq_true.mp hQOrd q hq_mem
          have hcard := gen_quad_card hqo
          have hg'_p3 : g' ∈ polySubspace c.d 3 := quad_prod_mem_polySubspace_three_of_deg4Zero hd4Zero l1 l2
          have hL := gen_anfCoeffAt_quad_prod_deg4 (S1 := S3) (S2 := S4) hqo
            (linForm l3) (linForm l4) (linForm_mem_affineSubspace l3) (linForm_mem_affineSubspace l4)
          rw [heq2, map_add, anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) (hA_le_P2 hf₂A),
              anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) hg'_p3, add_zero] at hL
          change (0 : ZMod 2) = if deg4Packed S3 S4 _ _ _ _ then 1 else 0 at hL
          rw [hq_d4] at hL; exact absurd hL (by decide)
        rcases hsep with ((hsep_hit | hsame_pl) | hinter1) | hdisj
        · exact absurd hsep_hit hnot_nz
        · exact hkill_L2 q3 q4 hq3_sp hq4_sp hq3_pos hq34 hq4x l3 l4 f₂ hf₂A heq2 (Or.inl hsame_pl)
        · exact hkill_L2 q3 q4 hq3_sp hq4_sp hq3_pos hq34 hq4x l3 l4 f₂ hf₂A heq2 (Or.inr (Or.inl hinter1))
        · exact hkill_L2 q3 q4 hq3_sp hq4_sp hq3_pos hq34 hq4x l3 l4 f₂ hf₂A heq2 (Or.inr (Or.inr hdisj))

private theorem gen_plane_sealed (c : GenProfileCert) (pp : GenPlaneProf)
    (hd_pos : 0 < c.d) (hd8 : c.d ≤ 8) (hd16 : c.d ≤ 16) (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hBank : c.matBank.allValid c.d c.r1 c.basisS = true)
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hRk2Indep : (spanList (c.rk2Basis.map (·.1)) [0]).tail!.all (· != 0) = true)
    (hRk2Eq : rk2Closure (genAmbientSubspace c) = genQstarSpace c)
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
      spanTT (c.rk2Basis.map (·.1)) = (1 <<< (1 <<< c.r1)) - 1)
    (hchkPP : checkGenPlaneProf c (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1)))
      ((List.range c.r1).map (bitTT c.r1)) ((1 <<< (1 <<< c.r1)) - 1) pp = true)
    (hi1_pos : 0 < pp.i1) (hi12 : pp.i1 < pp.i2) (hi2x : pp.i2 < pp.i1 ^^^ pp.i2)
    (hi12x_lt : pp.i1 ^^^ pp.i2 < 2 ^ c.rk2Basis.length)
    (hi1_lt : pp.i1 < 2 ^ c.rk2Basis.length) (hi2_lt : pp.i2 < 2 ^ c.rk2Basis.length)
    {l1 l2 : Fin c.d → ZMod 2}
    (hg'_notP2 :
      (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i1 0) 0)) + linForm l1) *
      (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i2 0) 0)) + linForm l2) ∉ polySubspace c.d 2) :
    let g' := (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i1 0) 0)) + linForm l1) *
              (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i2 0) 0)) + linForm l2)
    IsMulClosedIn (genAmbientSubspace c ⊔ Submodule.span (ZMod 2) {g'})
      (genQtrapSpace c pp.qprime ⊔ Submodule.span (ZMod 2) {g'}) ∧
    spanTT (c.rk2Basis.map (·.1) ++ pp.qprime) < (1 <<< (1 <<< c.r1)) - 1 ∧
    (∀ m ∈ pp.qprime, m < 2 ^ c.r1) ∧
    (pp.qtDual.foldl (fun acc H => acc &&& (((1 <<< (1 <<< c.r1)) - 1) ^^^ xorList ((List.range c.r1).map (bitTT c.r1)) H 0))
        ((1 <<< (1 <<< c.r1)) - 1) = spanTT (c.rk2Basis.map (·.1) ++ pp.qprime)) := by
  intro g'
  have hchkPP' := hchkPP
  unfold checkGenPlaneProf at hchkPP'
  dsimp only at hchkPP'
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchkPP'
  rcases hchkPP' with ⟨⟨⟨⟨⟨hokQt, hokTF⟩, _⟩, _⟩, _⟩, _⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hokQt
  rcases hokQt with ⟨⟨⟨hQpLt_b, _⟩, hQtStrict⟩, hDualEq⟩
  have hQpLt : ∀ m ∈ pp.qprime, m < 2 ^ c.r1 := fun m hm => by
    have := List.all_eq_true.mp hQpLt_b m hm; simpa [Nat.shiftLeft_eq] using this
  have hA_le_P2 : genAmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  refine ⟨?_, hQtStrict, hQpLt, hDualEq⟩
  refine gen_mulClosed_of_typeF_typeL (gen_qtrap_le_ambient c pp.qprime)
    (le_trans (gen_qtrap_le_ambient c pp.qprime) hA_le_P2) hA_le_P2 le_sup_left
    (hRk2Eq ▸ gen_qstar_le_qtrap c pp.qprime) ?_ ?_
  · intro x₀ hx₀ y₀ hy₀ f hfA γ heq
    exact gen_plane_typeF c pp hd_pos hd16 hbLen hbAlt hinj hRk2Lt hRk2Eq hm4Valid hm4Cov
      hQpLt hDualEq hokTF hg'_notP2 hx₀ hy₀ hfA heq
  · intro x₀ hx₀ y₀ hy₀ f hfA heq
    exact gen_plane_typeL c pp hd_pos hd8 hd16 hbLen hbAlt hBank hinj hRk2Lt hRk2Indep hQpLt hDualEq
      hchkPP hi1_pos hi12 hi2x hi12x_lt hi1_lt hi2_lt hg'_notP2 hx₀ hy₀ hfA heq

/-! ### 3.8 Main Exports: `oneSlackSealed_of_genProfileCert`, `_mul_hypEmbed_`, & `_lag_hypEmbed_` -/

private theorem gen_sup_span_eq_of_add_mem {d : ℕ} {S : Submodule (ZMod 2) (F2Fun d)} {g g' : F2Fun d}
    (hadd : g + g' ∈ S) :
    S ⊔ Submodule.span (ZMod 2) {g} = S ⊔ Submodule.span (ZMod 2) {g'} := by
  apply le_antisymm
  · apply sup_le le_sup_left; rw [Submodule.span_singleton_le_iff_mem]
    have hg : g = (g + g') + g' := by rw [add_assoc, f2fun_add_self, add_zero]
    exact hg ▸ Submodule.add_mem _ (Submodule.mem_sup_left hadd) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self g'))
  · apply sup_le le_sup_left; rw [Submodule.span_singleton_le_iff_mem]
    have hg' : g' = (g + g') + g := by rw [add_comm g g', add_assoc, f2fun_add_self, add_zero]
    exact hg' ▸ Submodule.add_mem _ (Submodule.mem_sup_left hadd) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self g))

private theorem gen_bool_guard_not_false {b c : Bool} (h : (if (!b) = true then false else c) = true) :
    b = true ∧ c = true := by
  cases b
  · simp at h
  · exact ⟨rfl, by simpa using h⟩

private theorem gen_not_le_qtrap_sup (c : GenProfileCert) (qprime qtDual : List Nat)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hQpLt : ∀ m ∈ qprime, m < 2 ^ c.r1)
    (hQtStrict : spanTT (c.rk2Basis.map (·.1) ++ qprime) < (1 <<< (1 <<< c.r1)) - 1)
    (hDualEq : qtDual.foldl (fun acc H => acc &&& (((1 <<< (1 <<< c.r1)) - 1) ^^^ xorList ((List.range c.r1).map (bitTT c.r1)) H 0))
        ((1 <<< (1 <<< c.r1)) - 1) = spanTT (c.rk2Basis.map (·.1) ++ qprime))
    {g : F2Fun c.d} (hgA : g ∉ genAmbientSubspace c) :
    ¬ genAmbientSubspace c ≤ genQtrapSpace c qprime ⊔ Submodule.span (ZMod 2) {g} := by
  obtain ⟨m_out, hm_out0, hqt_f⟩ := exists_testBit_false_of_lt_allOnes hQtStrict
  have hm_out : m_out < 2 ^ c.r1 := by simpa [Nat.shiftLeft_eq] using hm_out0
  let f_out : F2Fun c.d := quadFunOfAlt (natToAltMat c.d (xorList c.basisS m_out 0))
  have hf_out_A : f_out ∈ genAmbientSubspace c :=
    (gen_mem_ambient_iff c hbLen f_out).mpr ⟨m_out, hm_out, 0, Submodule.zero_mem _, by rw [add_zero]⟩
  have hf_out_notT : f_out ∉ genQtrapSpace c qprime := fun hT => by
    have halt : altMat f_out = natToAltMat c.d (xorList c.basisS m_out 0) :=
      altMat_quadFunOfAlt (isAltMat_xorList hbAlt m_out)
    have htb := (gen_qtrap_iff c qprime qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hm_out hf_out_A halt).1.mp hT
    rw [hqt_f] at htb; contradiction
  intro hle
  rcases Submodule.mem_sup.mp (hle hf_out_A) with ⟨t, ht, s, hs, heq_out⟩
  rcases Submodule.mem_span_singleton.mp hs with ⟨γ, rfl⟩
  rcases z2_eq_zero_or_one γ with rfl | rfl
  · simp only [zero_smul, add_zero] at heq_out; exact hf_out_notT (heq_out ▸ ht)
  · simp only [one_smul] at heq_out
    have hg_eq : g = f_out + t := by
      rw [← heq_out, add_comm t g, add_assoc, f2fun_add_self, add_zero]
    exact hgA (hg_eq ▸ Submodule.add_mem _ hf_out_A (gen_qtrap_le_ambient c qprime ht))

theorem oneSlackSealed_of_genProfileCert (c : GenProfileCert)
    (hchk : checkGenProfileCert c = true) :
    OneSlackSealed (genAmbientSubspace c) := by
  unfold checkGenProfileCert at hchk
  obtain ⟨hHdr, hchk⟩ := gen_bool_guard_not_false hchk
  obtain ⟨hCubic, hPlane⟩ := gen_bool_guard_not_false hchk
  unfold checkGenProfileHeader at hHdr
  obtain ⟨hdims, hHdr⟩ := gen_bool_guard_not_false hHdr
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdims
  rcases hdims with ⟨⟨⟨⟨⟨⟨hd_pos, hd8⟩, hr1_pos⟩, _⟩, hbLen⟩, hRk2Pos⟩, hRk2Le5⟩
  have hd16 : c.d ≤ 16 := by omega
  obtain ⟨hbAlt_b, hHdr⟩ := gen_bool_guard_not_false hHdr
  have hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S) := fun S hS =>
    isAltMat_of_isPackedAltMat (List.all_eq_true.mp hbAlt_b S hS)
  obtain ⟨hBank, hHdr⟩ := gen_bool_guard_not_false hHdr
  dsimp only at hHdr
  have hnz : ((mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))).foldl
      (fun acc row => row.foldl (fun a x => a ||| x) acc) 0 == ((1 <<< (1 <<< c.r1)) - 1) ^^^ 1) = true := by
    by_contra h
    have hne : ((mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))).foldl
        (fun acc row => row.foldl (fun a x => a ||| x) acc) 0 != ((1 <<< (1 <<< c.r1)) - 1) ^^^ 1) = true := by
      simp [bne, Bool.eq_false_iff.mpr h]
    simp [hne] at hHdr
  have hnz_eq := beq_iff_eq.mp hnz
  have hnot_bne : ((mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))).foldl
      (fun acc row => row.foldl (fun a x => a ||| x) acc) 0 != ((1 <<< (1 <<< c.r1)) - 1) ^^^ 1) = false := by
    simp [bne, hnz_eq]
  simp only [hnot_bne, Bool.false_eq_true, ↓reduceIte] at hHdr
  have hinj := gen_inj c hbLen hnz_eq
  obtain ⟨hRk2M4, hHdr⟩ := gen_bool_guard_not_false hHdr
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hRk2M4
  rcases hRk2M4 with ⟨⟨⟨⟨hokRk2, hRk2Indep⟩, hQstarStrict⟩, hm4Valid⟩, hm4Cov⟩
  obtain ⟨hm6Valid, hokCase1⟩ := gen_bool_guard_not_false hHdr
  have hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1 := fun m hm => by
    rcases List.mem_map.mp hm with ⟨⟨cj, aj, bj⟩, hmem, rfl⟩
    have h := List.all_eq_true.mp hokRk2 (cj, aj, bj) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul] at h
    exact h.1.1.1.1.1
  have hRk2Eq : rk2Closure (genAmbientSubspace c) = genQstarSpace c :=
    gen_rk2Closure_eq_qstar c hd16 hbLen hbAlt hokRk2 hm4Valid hm4Cov
  have hAff : affineSubspace c.d ≤ genAmbientSubspace c := le_sup_left
  have hP2 : genAmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  simp only [Bool.and_eq_true, beq_iff_eq] at hCubic hPlane
  rcases hCubic with ⟨hCLen, hCAll⟩
  rcases hPlane with ⟨hPLen, hPAll⟩
  have hPropRk2 : ¬ genAmbientSubspace c ≤ rk2Closure (genAmbientSubspace c) := by
    obtain ⟨m_out, hm_out0, hqs_f⟩ := exists_testBit_false_of_lt_allOnes hQstarStrict
    have hm_out : m_out < 2 ^ c.r1 := by simpa [Nat.shiftLeft_eq] using hm_out0
    let f_out : F2Fun c.d := quadFunOfAlt (natToAltMat c.d (xorList c.basisS m_out 0))
    have hf_out_A : f_out ∈ genAmbientSubspace c :=
      (gen_mem_ambient_iff c hbLen f_out).mpr ⟨m_out, hm_out, 0, Submodule.zero_mem _, by rw [add_zero]⟩
    intro hle
    have hf_qs : f_out ∈ genQstarSpace c := hRk2Eq ▸ hle hf_out_A
    rw [genQstarSpace, gen_mem_quadSpan_iff] at hf_qs
    rcases hf_qs with ⟨idx, hidx, a, ha, hrep⟩
    have hidx' : idx < 2 ^ (c.rk2Basis.map (·.1)).length := by simpa [genQstarP] using hidx
    have halt : altMat f_out = natToAltMat c.d (xorList c.basisS m_out 0) :=
      altMat_quadFunOfAlt (isAltMat_xorList hbAlt m_out)
    have hrep_m : natToAltMat c.d (xorList c.basisS m_out 0) =
        natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) idx 0) 0) := by
      rw [← halt, hrep, altMat_add, altMat_eq_zero_of_affine ha, add_zero,
          altMat_quadFunOfAlt (isAltMat_xorList (fun S hS => by
            simp only [genQstarP, List.mem_map] at hS; rcases hS with ⟨x, _, rfl⟩; exact isAltMat_xorList hbAlt x) idx),
          genQstarP, xorList_xorList_map]
      have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
      rw [hx0, Nat.zero_xor]
    have hm_eq := gen_coord_unique c hinj hm_out
      (xorList_lt_two_pow _ idx 0 hRk2Lt (Nat.two_pow_pos _)) hrep_m
    have htb : (spanTT (c.rk2Basis.map (·.1))).testBit m_out = true :=
      (spanTT_testBit _ _).mpr ⟨idx, hidx', hm_eq⟩
    rw [hqs_f] at htb; contradiction
  refine ⟨hAff, hP2, hPropRk2, ?_⟩
  intro u hu v hv huv_notA
  by_cases huv_P2 : u * v ∈ polySubspace c.d 2
  · exact gen_case1_sealed c hd16 hbLen hbAlt hinj hRk2Lt hRk2Eq hm4Valid hm4Cov hm6Valid
      hokCase1 hu hv huv_notA huv_P2
  · rcases gen_normalize_uv c (hRk2Eq ▸ hu) (hRk2Eq ▸ hv) huv_P2 with
      ⟨idx, h1, hlt, l1, l2, hsum, hg'_notP2, hdeg3⟩ |
      ⟨p, hp_mem, l1, l2, hsum, hg'_notP2⟩
    · -- Cubic profile `idx ∈ 1..(2^k - 1)`
      have hidx_lt : idx - 1 < c.cubicProfs.length := by
        rw [hCLen, Nat.shiftLeft_eq, Nat.one_mul]; omega
      let cp := c.cubicProfs[idx - 1]'hidx_lt
      have hpair : (idx - 1, cp) ∈ (List.range ((1 <<< c.rk2Basis.length) - 1)).zip c.cubicProfs :=
        List.mem_iff_getElem.mpr ⟨idx - 1, by simp [hCLen, Nat.shiftLeft_eq]; omega, by simp [cp]⟩
      have hcp_ok := List.all_eq_true.mp hCAll _ hpair
      simp only [Bool.and_eq_true, beq_iff_eq] at hcp_ok
      have hcp_idx : cp.idx = idx := by omega
      rw [← hcp_idx] at hsum hg'_notP2 hdeg3
      have hspec_ok := hcp_ok.2
      cases hsp : cp.spec with
      | tier2 t2 =>
          rw [hsp] at hspec_ok
          obtain ⟨hclosed, hQtStrict, hQpLt, hDualEq⟩ := gen_cubic_t2_sealed c cp.idx t2 hd_pos hd8 hd16 hbLen hbAlt hBank hinj
            hRk2Lt hRk2Eq hm4Valid hm4Cov hspec_ok hg'_notP2 hdeg3
          have hsum_T : u * v + linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) cp.idx 0) 0)) + linForm l2) ∈ genQtrapSpace c t2.qprime :=
            gen_qstar_le_qtrap c t2.qprime hsum
          have hsum_A := gen_qtrap_le_ambient c t2.qprime hsum_T
          refine ⟨genQtrapSpace c t2.qprime ⊔ Submodule.span (ZMod 2) {u * v},
            sup_le (le_trans (hRk2Eq ▸ gen_qstar_le_qtrap c t2.qprime) le_sup_left) le_sup_right, ?_,
            gen_not_le_qtrap_sup c t2.qprime t2.qtDual hbLen hbAlt hinj hRk2Lt hQpLt hQtStrict hDualEq huv_notA⟩
          rw [gen_sup_span_eq_of_add_mem hsum_A, gen_sup_span_eq_of_add_mem hsum_T]
          exact hclosed
      | tier3 l1s =>
          rw [hsp] at hspec_ok
          obtain ⟨qprime, qtDual, hclosed, hQtStrict, hQpLt, hDualEq⟩ :=
            gen_cubic_t3_sealed c cp.idx l1s hd_pos hd8 hd16 hbLen hbAlt hBank hinj
              hRk2Lt hRk2Eq hm4Valid hm4Cov hspec_ok hg'_notP2 hdeg3
          have hsum_T : u * v + linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) cp.idx 0) 0)) + linForm l2) ∈ genQtrapSpace c qprime :=
            gen_qstar_le_qtrap c qprime hsum
          have hsum_A := gen_qtrap_le_ambient c qprime hsum_T
          refine ⟨genQtrapSpace c qprime ⊔ Submodule.span (ZMod 2) {u * v},
            sup_le (le_trans (hRk2Eq ▸ gen_qstar_le_qtrap c qprime) le_sup_left) le_sup_right, ?_,
            gen_not_le_qtrap_sup c qprime qtDual hbLen hbAlt hinj hRk2Lt hQpLt hQtStrict hDualEq huv_notA⟩
          rw [gen_sup_span_eq_of_add_mem hsum_A, gen_sup_span_eq_of_add_mem hsum_T]
          exact hclosed
    · -- Plane profile `p ∈ canonicalPlanePairsK c.rk2Basis.length`
      obtain ⟨k, hk, hp_eq⟩ := List.getElem_of_mem hp_mem
      have hk_len : k < c.planeProfs.length := by omega
      let pp := c.planeProfs[k]'hk_len
      have hpair : (p, pp) ∈ (canonicalPlanePairsK c.rk2Basis.length).zip c.planeProfs :=
        List.mem_iff_getElem.mpr ⟨k, by simp [hPLen, hk], by simp [pp, hp_eq]⟩
      have hpp_ok := List.all_eq_true.mp hPAll _ hpair
      simp only [Bool.and_eq_true, beq_iff_eq] at hpp_ok
      rcases hpp_ok with ⟨⟨hi1_eq, hi2_eq⟩, hchkPP⟩
      have hpb := canonicalPlanePairsK_bounds hp_mem
      rw [← hi1_eq, ← hi2_eq] at hsum hg'_notP2 hpb
      obtain ⟨hclosed, hQtStrict, hQpLt, hDualEq⟩ := gen_plane_sealed c pp hd_pos hd8 hd16 hbLen hbAlt hBank hinj
        hRk2Lt hRk2Indep hRk2Eq hm4Valid hm4Cov hchkPP hpb.1 hpb.2.1 hpb.2.2.1 hpb.2.2.2.1 hpb.2.2.2.2.1 hpb.2.2.2.2.2 hg'_notP2
      have hsum_T : u * v +
          (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i1 0) 0)) + linForm l1) *
          (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i2 0) 0)) + linForm l2) ∈ genQtrapSpace c pp.qprime :=
        gen_qstar_le_qtrap c pp.qprime hsum
      have hsum_A := gen_qtrap_le_ambient c pp.qprime hsum_T
      refine ⟨genQtrapSpace c pp.qprime ⊔ Submodule.span (ZMod 2) {u * v},
        sup_le (le_trans (hRk2Eq ▸ gen_qstar_le_qtrap c pp.qprime) le_sup_left) le_sup_right, ?_,
        gen_not_le_qtrap_sup c pp.qprime pp.qtDual hbLen hbAlt hinj hRk2Lt hQpLt hQtStrict hDualEq huv_notA⟩
      rw [gen_sup_span_eq_of_add_mem hsum_A, gen_sup_span_eq_of_add_mem hsum_T]
      exact hclosed

theorem oneSlackSealed_mul_hypEmbed_of_genProfileCert {na nb h0 : ℕ} (hd : na + nb - 1 ≤ 16)
    (hpos : 0 < h0) (hlt : h0 < 2 ^ (na + nb))
    (c : GenProfileCert) (basisCoords outCoords : List Nat)
    (hchk : checkGenProfileCert c = true)
    (hmatch : checkRestrictedMulMatchGen na nb (some h0) c basisCoords outCoords = true) :
    ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y))) := by
  intro γ
  have hseal := oneSlackSealed_of_genProfileCert c hchk
  unfold checkRestrictedMulMatchGen at hmatch
  dsimp only at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨⟨hD, hbc_len⟩, hbc_ok⟩, hoc_len⟩, hoc_ok⟩
  cases c with
  | mk cd cr1 cbasisS crk2 cm4 cm6 ccase1 cmatBank ccubic cplane =>
  dsimp only at hD hseal hbc_len hbc_ok hoc_len hoc_ok
  subst hD
  have heq : genAmbientSubspace ⟨na + nb - 1, cr1, cbasisS, crk2, cm4, cm6, ccase1, cmatBank, ccubic, cplane⟩ =
      ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y)) :=
    ambientSubspace_eq_of_altMat_match_45 cbasisS
      (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y))
      (fun r => polyMulF2Asym_mem_polySubspace_two_45 (hypEmbed_isAffineMap hpos hlt γ) r)
      (rawRestrictedMulAlts na nb (some h0)) (by simp [rawRestrictedMulAlts])
      (fun r => altMat_polyMulF2Asym_hypEmbed hd hpos hlt γ r) basisCoords outCoords
      hbc_len hbc_ok hoc_len hoc_ok
  exact heq ▸ hseal

theorem oneSlackSealed_lag_hypEmbed_of_genProfileCert (lid : Fin 3) {h3 : ℕ}
    (hpos : 0 < h3) (hlt : h3 < 2 ^ 7)
    (c : GenProfileCert) (basisCoords outCoords : List Nat)
    (hchk : checkGenProfileCert c = true)
    (hmatch : checkRestrictedLagMatchGen lid (some h3) c basisCoords outCoords = true) :
    ∀ c1 c2 γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym 4 5 (embedMul45Lag lid c1 c2 (hypEmbed 7 h3 γ y)))) := by
  intro c1 c2 γ
  have hseal := oneSlackSealed_of_genProfileCert c hchk
  unfold checkRestrictedLagMatchGen at hmatch
  dsimp only at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨⟨hD, hbc_len⟩, hbc_ok⟩, hoc_len⟩, hoc_ok⟩
  cases c with
  | mk cd cr1 cbasisS crk2 cm4 cm6 ccase1 cmatBank ccubic cplane =>
  dsimp only at hD hseal hbc_len hbc_ok hoc_len hoc_ok
  subst hD
  have heq : genAmbientSubspace ⟨6, cr1, cbasisS, crk2, cm4, cm6, ccase1, cmatBank, ccubic, cplane⟩ =
      ambientSubspace (fun y => polyMulF2Asym 4 5 (embedMul45Lag lid c1 c2 (hypEmbed 7 h3 γ y))) :=
    ambientSubspace_eq_of_altMat_match_45 cbasisS
      (fun y => polyMulF2Asym 4 5 (embedMul45Lag lid c1 c2 (hypEmbed 7 h3 γ y)))
      (fun r => polyMulF2Asym_mem_polySubspace_two_45
        (isAffineMap_comp (hypEmbed_isAffineMap hpos hlt γ) (embedMul45Lag_isAffineMap lid c1 c2)) r)
      (rawRestrictedLagAlts lid (some h3)) (by simp [rawRestrictedLagAlts])
      (fun r => altMat_polyMulF2Asym_lag_hypEmbed lid c1 c2 γ hpos hlt r) basisCoords outCoords
      hbc_len hbc_ok hoc_len hoc_ok
  exact heq ▸ hseal

end MulMCFiniteLadder.Mul45.Core
