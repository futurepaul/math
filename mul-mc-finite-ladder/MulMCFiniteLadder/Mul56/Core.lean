module

public import MulMCFiniteLadder.Mul6.Core

/-!
# Wave 38-Mac — Mission 2 Core: `Mul_{5,6}` `S_3` & Q-Orb Embeddings, Explicit `16`-AND Circuit, & Tier-2 Profile Engine (`0x4`)

This core module builds directly on `MulMCFiniteLadder.Mul6.Core` (zero edits to existing files)
and supplies the complete, pure-kernel Lean 4 machinery for the unconditional bounds
**`13 ≤ MC(Mul_{5,6} : 𝔽₂¹¹ → 𝔽₂¹⁰) ≤ 16`** and its full-`B₂` nonlinear-gate transfer
**`13 ≤ C_{B_2}^{nl}(Mul_{5,6})`**:

1. **Section 1 — `Mul_{5,6}` Rank-2 Basis `{q₀, q₁, q_∞}`, `S_3` Action (`P`, `R`), Q-Orb 1&2 (`Mul_5`) & Q-Orb 3 (`Mul_{4,5}`) Embeddings, and Explicit `16`-AND Circuit (`polyMulF2Asym_5_6_mc_le_16`).**
2. **Section 2 — Tier-2 Profile Primitives:**
   - Upper-triangular alternating dual inner product (`altInner`) & dual-matrix residue lemma (`no_wedge_hit_of_dualWit`).
   - Rank-4 `m`-kernel lemma (`no_rank4_with_m_of_pf_or_ker`) & rank-2 deg-3 lemma (`no_rk2_with_deg3_nz_of_pf4_or_rk2ker`).
   - **Rank-2 Annihilator Factorization Lemma** (`rank2_annihilator_factors_of_rk_ge_4`): `f * y = 0 ∧ rk(y) = 2 ∧ pf4(f) ≠ 0 → ∃ cα cβ, y = (α + cα)(β + cβ)`.
   - Hyperplane restriction of packed alternating matrices (`hypRestrictAlt`) & cubic / 2-plane rank-2 hyperplane kill lemmas.
3. **Section 3 — `Tier2ProfileCert` Checker & Master Soundness (`oneSlackSealed_of_tier2ProfileCert`).**
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace MulMCFiniteLadder.Mul56.Core

open scoped BigOperators Matrix
open MulMCFiniteLadder
open MulMCFiniteLadder.Foundation
open MulMCFiniteLadder.Mul6.Core

/-! ## Section 1: `Mul_{5,6}` Rank-2 Basis, `S_3` Action, Q-Orb Embeddings, & Explicit `16`-AND Circuit -/

/-- The three rank-2 quadratic forms of `Mul_{5,6}`: `q₀ = a₀ b₀`, `q_∞ = a₄ b₅`, `q₁ = (∑ a_i)(∑ b_j)`. -/
def mul56Q0 : F2Fun 11 := linForm (natToVec 11 1) * linForm (natToVec 11 32)
def mul56QInf : F2Fun 11 := linForm (natToVec 11 16) * linForm (natToVec 11 1024)
def mul56Q1 : F2Fun 11 := linForm (natToVec 11 31) * linForm (natToVec 11 2016)

private theorem linForm_natToVec_two_pow_56 {d k : ℕ} (hk : k < d) (x : Fin d → Bool) :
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

theorem mul56Q0_apply (x : Fin 11 → Bool) :
    mul56Q0 x = boolToZ2 (x ⟨0, by omega⟩) * boolToZ2 (x ⟨5, by omega⟩) := by
  show linForm (natToVec 11 (1 <<< 0)) x * linForm (natToVec 11 (1 <<< 5)) x = _
  rw [linForm_natToVec_two_pow_56 (by omega), linForm_natToVec_two_pow_56 (by omega)]

theorem mul56QInf_apply (x : Fin 11 → Bool) :
    mul56QInf x = boolToZ2 (x ⟨4, by omega⟩) * boolToZ2 (x ⟨10, by omega⟩) := by
  show linForm (natToVec 11 (1 <<< 4)) x * linForm (natToVec 11 (1 <<< 10)) x = _
  rw [linForm_natToVec_two_pow_56 (by omega), linForm_natToVec_two_pow_56 (by omega)]

theorem pullbackLin_mulSymP_mul56Q0 : pullbackLin (mulSymP 5 6) mul56Q0 = mul56Q1 := by
  unfold mul56Q0 mul56Q1
  rw [pullbackLin_mul]
  have h1 : pullbackLin (mulSymP 5 6) (linForm (natToVec 11 1)) = linForm (natToVec 11 31) := by
    funext x; exact (mulSymGen_linForm 5 6 .P 1 x).trans (by
      have : symActGen 5 6 .P 1 = 31 := by decide
      rw [this])
  have h2 : pullbackLin (mulSymP 5 6) (linForm (natToVec 11 32)) = linForm (natToVec 11 2016) := by
    funext x; exact (mulSymGen_linForm 5 6 .P 32 x).trans (by
      have : symActGen 5 6 .P 32 = 2016 := by decide
      rw [this])
  rw [h1, h2]

theorem pullbackLin_mulSymP_mul56Q1 : pullbackLin (mulSymP 5 6) mul56Q1 = mul56Q0 := by
  rw [← pullbackLin_mulSymP_mul56Q0]
  funext x
  change mul56Q0 (mulSymGen 5 6 .P (mulSymGen 5 6 .P x)) = mul56Q0 x
  rw [mulSymGen_invol checkPascalValid_5_6 .P x]

theorem pullbackLin_mulSymP_mul56QInf : pullbackLin (mulSymP 5 6) mul56QInf = mul56QInf := by
  unfold mul56QInf
  rw [pullbackLin_mul]
  have h1 : pullbackLin (mulSymP 5 6) (linForm (natToVec 11 16)) = linForm (natToVec 11 16) := by
    funext x; exact (mulSymGen_linForm 5 6 .P 16 x).trans (by
      have : symActGen 5 6 .P 16 = 16 := by decide
      rw [this])
  have h2 : pullbackLin (mulSymP 5 6) (linForm (natToVec 11 1024)) = linForm (natToVec 11 1024) := by
    funext x; exact (mulSymGen_linForm 5 6 .P 1024 x).trans (by
      have : symActGen 5 6 .P 1024 = 1024 := by decide
      rw [this])
  rw [h1, h2]

theorem pullbackLin_mulSymR_mul56Q0 : pullbackLin (mulSymR 5 6) mul56Q0 = mul56QInf := by
  unfold mul56Q0 mul56QInf
  rw [pullbackLin_mul]
  have h1 : pullbackLin (mulSymR 5 6) (linForm (natToVec 11 1)) = linForm (natToVec 11 16) := by
    funext x; exact (mulSymGen_linForm 5 6 .R 1 x).trans (by
      have : symActGen 5 6 .R 1 = 16 := by decide
      rw [this])
  have h2 : pullbackLin (mulSymR 5 6) (linForm (natToVec 11 32)) = linForm (natToVec 11 1024) := by
    funext x; exact (mulSymGen_linForm 5 6 .R 32 x).trans (by
      have : symActGen 5 6 .R 32 = 1024 := by decide
      rw [this])
  rw [h1, h2]

theorem pullbackLin_mulSymR_mul56QInf : pullbackLin (mulSymR 5 6) mul56QInf = mul56Q0 := by
  rw [← pullbackLin_mulSymR_mul56Q0]
  funext x
  change mul56Q0 (mulSymGen 5 6 .R (mulSymGen 5 6 .R x)) = mul56Q0 x
  rw [mulSymGen_invol checkPascalValid_5_6 .R x]

theorem pullbackLin_mulSymR_mul56Q1 : pullbackLin (mulSymR 5 6) mul56Q1 = mul56Q1 := by
  unfold mul56Q1
  rw [pullbackLin_mul]
  have h1 : pullbackLin (mulSymR 5 6) (linForm (natToVec 11 31)) = linForm (natToVec 11 31) := by
    funext x; exact (mulSymGen_linForm 5 6 .R 31 x).trans (by
      have : symActGen 5 6 .R 31 = 31 := by decide
      rw [this])
  have h2 : pullbackLin (mulSymR 5 6) (linForm (natToVec 11 2016)) = linForm (natToVec 11 2016) := by
    funext x; exact (mulSymGen_linForm 5 6 .R 2016 x).trans (by
      have : symActGen 5 6 .R 2016 = 2016 := by decide
      rw [this])
  rw [h1, h2]

/-- `b₀ = c₀` affine embedding `(Fin 10 → Bool) → (Fin 11 → Bool)` reducing `Mul_{5,6}` to `Mul_5`. -/
def embedMul56B0 (c0 : Bool) (y : Fin 10 → Bool) (v : Fin 11) : Bool :=
  if hv : v.val < 5 then y ⟨v.val, by omega⟩
  else if hv5 : v.val = 5 then c0
  else y ⟨v.val - 1, by omega⟩

/-- `a₀ = c₀, b₅ = c₅` affine embedding `(Fin 9 → Bool) → (Fin 11 → Bool)` reducing `Mul_{5,6}` to `Mul_{4,5}`. -/
def embedMul56K1 (c0 c5 : Bool) (y : Fin 9 → Bool) (v : Fin 11) : Bool :=
  if hv0 : v.val = 0 then c0
  else if hv10 : v.val = 10 then c5
  else y ⟨v.val - 1, by omega⟩

/-- `b₀ = c₀, a₄ = c₄` affine embedding `(Fin 9 → Bool) → (Fin 11 → Bool)` reducing `Mul_{5,6}` to `Mul_{4,5}`. -/
def embedMul56K2 (c0 c4 : Bool) (y : Fin 9 → Bool) (v : Fin 11) : Bool :=
  if hv : v.val < 4 then y ⟨v.val, by omega⟩
  else if hv4 : v.val = 4 then c4
  else if hv5 : v.val = 5 then c0
  else y ⟨v.val - 2, by omega⟩

def projMul56B0 (l : ℕ) (c0 : Bool) : ℕ :=
  ((l &&& 31) ^^^ (if c0 then 1 else 0)) ||| (((l >>> 6) &&& 31) <<< 5)

def projMul56K1 (l : ℕ) (c0 c5 : Bool) : ℕ :=
  ((l >>> 1) &&& 511) ^^^ (if c0 then 1 <<< 4 else 0) ^^^ (if c5 then 1 <<< 3 else 0)

def projMul56K2 (l : ℕ) (c0 c4 : Bool) : ℕ :=
  ((l &&& 15) ^^^ (if c0 then 1 else 0)) ||| ((((l >>> 6) &&& 31) ^^^ (if c4 then 16 else 0)) <<< 4)

theorem embedMul56B0_isAffineMap (c0 : Bool) : IsAffineMap (embedMul56B0 c0) := by
  intro v; unfold embedMul56B0
  split_ifs
  · exact coord_mem_affineSubspace _ _
  · exact constFun_mem_affineSubspace _
  · exact coord_mem_affineSubspace _ _

theorem embedMul56K1_isAffineMap (c0 c5 : Bool) : IsAffineMap (embedMul56K1 c0 c5) := by
  intro v; unfold embedMul56K1
  split_ifs
  · exact constFun_mem_affineSubspace _
  · exact constFun_mem_affineSubspace _
  · exact coord_mem_affineSubspace _ _

theorem embedMul56K2_isAffineMap (c0 c4 : Bool) : IsAffineMap (embedMul56K2 c0 c4) := by
  intro v; unfold embedMul56K2
  split_ifs
  · exact coord_mem_affineSubspace _ _
  · exact constFun_mem_affineSubspace _
  · exact constFun_mem_affineSubspace _
  · exact coord_mem_affineSubspace _ _

theorem projMul56B0_lt (l : ℕ) (c0 : Bool) : projMul56B0 l c0 < 2 ^ 10 := by
  unfold projMul56B0
  have h1 : (l &&& 31) < 2 ^ 5 := by
    rw [show (31 : ℕ) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have h2 : ((l &&& 31) ^^^ (if c0 then 1 else 0)) < 2 ^ 10 :=
    lt_of_lt_of_le (Nat.xor_lt_two_pow h1 (by cases c0 <;> decide)) (by decide)
  have h3 : ((l >>> 6) &&& 31) < 2 ^ 5 := by
    rw [show (31 : ℕ) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have h4 : (((l >>> 6) &&& 31) <<< 5) < 2 ^ 10 := by
    rw [Nat.shiftLeft_eq]; omega
  exact Nat.or_lt_two_pow h2 h4

theorem projMul56K1_lt (l : ℕ) (c0 c5 : Bool) : projMul56K1 l c0 c5 < 2 ^ 9 := by
  unfold projMul56K1
  have h1 : (l >>> 1) &&& 511 < 2 ^ 9 := by
    rw [show (511 : ℕ) = 2 ^ 9 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow h1 (by cases c0 <;> decide)) (by cases c5 <;> decide)

theorem projMul56K2_lt (l : ℕ) (c0 c4 : Bool) : projMul56K2 l c0 c4 < 2 ^ 9 := by
  unfold projMul56K2
  have h1 : (l &&& 15) < 2 ^ 4 := by
    rw [show (15 : ℕ) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have h2 : ((l &&& 15) ^^^ (if c0 then 1 else 0)) < 2 ^ 9 :=
    lt_of_lt_of_le (Nat.xor_lt_two_pow h1 (by cases c0 <;> decide)) (by decide)
  have h3 : ((l >>> 6) &&& 31) < 2 ^ 5 := by
    rw [show (31 : ℕ) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have h4 : (((l >>> 6) &&& 31) ^^^ (if c4 then 16 else 0)) < 2 ^ 5 :=
    Nat.xor_lt_two_pow h3 (by cases c4 <;> decide)
  have h5 : ((((l >>> 6) &&& 31) ^^^ (if c4 then 16 else 0)) <<< 4) < 2 ^ 9 := by
    rw [Nat.shiftLeft_eq]; omega
  exact Nat.or_lt_two_pow h2 h5

theorem ambientSubspace_embedMul56B0 (c0 : Bool) :
    ambientSubspace (fun y => polyMulF2Asym 5 6 (embedMul56B0 c0 y)) =
      ambientSubspace (polyMulF2Asym 5 5) := by
  have hout0 : boolFunToZ2 (fun y => polyMulF2Asym 5 6 (embedMul56B0 c0 y) ⟨0, by omega⟩) ∈ affineSubspace 10 := by
    have heq : boolFunToZ2 (fun y => polyMulF2Asym 5 6 (embedMul56B0 c0 y) ⟨0, by omega⟩) =
        boolToZ2 c0 • (fun y : Fin 10 → Bool => boolToZ2 (y ⟨0, by omega⟩)) := by
      funext y
      simp only [boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 5)]
      · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 6)]
        · simp [embedMul56B0, mul_comm]
        · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [hi0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]; exact Submodule.smul_mem _ _ (coord_mem_affineSubspace 10 _)
  have houtS : ∀ r : Fin 9,
      boolFunToZ2 (fun y => polyMulF2Asym 5 6 (embedMul56B0 c0 y) ⟨r.val + 1, by omega⟩) +
        boolFunToZ2 (fun y => polyMulF2Asym 5 5 y r) ∈ affineSubspace 10 := by
    intro r
    have hdiff : boolFunToZ2 (fun y => polyMulF2Asym 5 6 (embedMul56B0 c0 y) ⟨r.val + 1, by omega⟩) =
        boolFunToZ2 (fun y => polyMulF2Asym 5 5 y r) +
        ∑ i : Fin 5, if i.val = r.val + 1 then
          boolToZ2 c0 • (fun y => boolToZ2 (y (Fin.castAdd 5 i)))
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
        · have hi1 : (Fin.castAdd 6 i).val < 5 := by simp
          have hj1 : ¬ (Fin.natAdd 5 j.succ).val < 5 := by simp
          have hj2 : (Fin.natAdd 5 j.succ).val ≠ 5 := by simp
          simp only [embedMul56B0, hi1, hj1, hj2, ↓reduceDIte]
          apply congrArg (· * _); apply congrArg boolToZ2; apply congrArg y; ext; simp
        · rfl
      · simp only [Fin.val_zero, add_zero]
        split_ifs
        · have hi1 : (Fin.castAdd 6 i).val < 5 := by simp
          have hj2 : (Fin.natAdd 5 (0 : Fin 6)).val = 5 := by simp
          simp only [embedMul56B0, hi1, hj2, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
          rw [mul_comm]; rfl
        · rfl
    rw [hdiff, add_comm (boolFunToZ2 _), add_assoc, f2fun_add_self, add_zero]
    refine Submodule.sum_mem _ fun i _ => ?_
    split_ifs
    · exact Submodule.smul_mem _ _ (coord_mem_affineSubspace 10 _)
    · exact Submodule.zero_mem _
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    by_cases hr0 : r.val = 0
    · have : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [this]; exact Submodule.mem_sup_left hout0
    · let r' : Fin 9 := ⟨r.val - 1, by omega⟩
      have hr : r = ⟨r'.val + 1, by omega⟩ := Fin.ext (by dsimp [r']; omega)
      have heq : boolFunToZ2 (fun y => polyMulF2Asym 5 6 (embedMul56B0 c0 y) ⟨r'.val + 1, by omega⟩) =
          (boolFunToZ2 (fun y => polyMulF2Asym 5 6 (embedMul56B0 c0 y) ⟨r'.val + 1, by omega⟩) +
           boolFunToZ2 (fun y => polyMulF2Asym 5 5 y r')) +
          boolFunToZ2 (fun y => polyMulF2Asym 5 5 y r') := by
        rw [add_assoc, f2fun_add_self, add_zero]
      dsimp only; rw [hr, heq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (houtS r'))
        (Submodule.mem_sup_right (Submodule.subset_span ⟨r', rfl⟩))
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r', rfl⟩
    have heq : boolFunToZ2 (fun y => polyMulF2Asym 5 5 y r') =
        (boolFunToZ2 (fun y => polyMulF2Asym 5 6 (embedMul56B0 c0 y) ⟨r'.val + 1, by omega⟩) +
         boolFunToZ2 (fun y => polyMulF2Asym 5 5 y r')) +
        boolFunToZ2 (fun y => polyMulF2Asym 5 6 (embedMul56B0 c0 y) ⟨r'.val + 1, by omega⟩) := by
      rw [add_comm (boolFunToZ2 (fun y => polyMulF2Asym 5 6 _ _)), add_assoc, f2fun_add_self, add_zero]
    dsimp only; rw [heq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (houtS r'))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨r'.val + 1, by omega⟩, rfl⟩))

theorem ambientSubspace_embedMul56K1 (c0 c5 : Bool) :
    ambientSubspace (fun y => polyMulF2Asym 5 6 (embedMul56K1 c0 c5 y)) =
      ambientSubspace (polyMulF2Asym 4 5) := by
  have hout0 : boolFunToZ2 (fun y => polyMulF2Asym 5 6 (embedMul56K1 c0 c5 y) ⟨0, by omega⟩) ∈ affineSubspace 9 := by
    have heq : boolFunToZ2 (fun y => polyMulF2Asym 5 6 (embedMul56K1 c0 c5 y) ⟨0, by omega⟩) =
        boolToZ2 c0 • (fun y : Fin 9 → Bool => boolToZ2 (y ⟨4, by omega⟩)) := by
      funext y
      simp only [boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 5)]
      · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 6)]
        · simp [embedMul56K1]
        · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [hi0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]; exact Submodule.smul_mem _ _ (coord_mem_affineSubspace 9 _)
  have hout9 : boolFunToZ2 (fun y => polyMulF2Asym 5 6 (embedMul56K1 c0 c5 y) ⟨9, by omega⟩) ∈ affineSubspace 9 := by
    have heq : boolFunToZ2 (fun y => polyMulF2Asym 5 6 (embedMul56K1 c0 c5 y) ⟨9, by omega⟩) =
        boolToZ2 c5 • (fun y : Fin 9 → Bool => boolToZ2 (y ⟨3, by omega⟩)) := by
      funext y
      simp only [boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (⟨4, by omega⟩ : Fin 5)]
      · rw [Finset.sum_eq_single (⟨5, by omega⟩ : Fin 6)]
        · simp [embedMul56K1, mul_comm]
        · intro j _ hj; have : 4 + j.val ≠ 9 := fun h => hj (Fin.ext (by dsimp; omega)); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        have hi4 : i.val ≠ 4 := fun h => hi (Fin.ext h)
        have hne : i.val + j.val ≠ (⟨9, by omega⟩ : Fin 10).val := by dsimp; omega
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]; exact Submodule.smul_mem _ _ (coord_mem_affineSubspace 9 _)
  have houtMid : ∀ r : Fin 8,
      boolFunToZ2 (fun y => polyMulF2Asym 5 6 (embedMul56K1 c0 c5 y) ⟨r.val + 1, by omega⟩) +
        boolFunToZ2 (fun y => polyMulF2Asym 4 5 y r) ∈ affineSubspace 9 := by
    intro r
    have hdiff : boolFunToZ2 (fun y => polyMulF2Asym 5 6 (embedMul56K1 c0 c5 y) ⟨r.val + 1, by omega⟩) =
        boolFunToZ2 (fun y => polyMulF2Asym 4 5 y r) +
        ((∑ j : Fin 6, if j.val = r.val + 1 then
            boolToZ2 c0 • (fun y => boolToZ2 (embedMul56K1 c0 c5 y (Fin.natAdd 5 j)))
          else 0) +
         (∑ i : Fin 4, if i.val + 5 = r.val then
            boolToZ2 c5 • (fun y => boolToZ2 (y (Fin.castAdd 5 i)))
          else 0)) := by
      funext y
      simp only [boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool, Pi.add_apply, Finset.sum_apply]
      rw [Fin.sum_univ_succ]
      have h0 : (∑ j : Fin 6, if (0 : Fin 5).val + j.val = r.val + 1 then
            boolToZ2 (embedMul56K1 c0 c5 y (Fin.castAdd 6 0)) *
              boolToZ2 (embedMul56K1 c0 c5 y (Fin.natAdd 5 j))
          else 0) =
          ∑ j : Fin 6, (if j.val = r.val + 1 then
            boolToZ2 c0 • (fun y => boolToZ2 (embedMul56K1 c0 c5 y (Fin.natAdd 5 j)))
          else 0) y := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.val_zero, zero_add]
        split_ifs
        · simp [embedMul56K1]
        · rfl
      have hsucc : (∑ i : Fin 4, ∑ j : Fin 6,
          if i.succ.val + j.val = r.val + 1 then
            boolToZ2 (embedMul56K1 c0 c5 y (Fin.castAdd 6 i.succ)) *
              boolToZ2 (embedMul56K1 c0 c5 y (Fin.natAdd 5 j))
          else 0) =
          (∑ i : Fin 4, ∑ j : Fin 5,
            if i.val + j.val = r.val then
              boolToZ2 (y (Fin.castAdd 5 i)) * boolToZ2 (y (Fin.natAdd 4 j))
            else 0) +
          ∑ i : Fin 4, (if i.val + 5 = r.val then
            boolToZ2 c5 • (fun y => boolToZ2 (y (Fin.castAdd 5 i)))
          else 0) y := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hiff : (i.succ.val + (Fin.castSucc j).val = r.val + 1) ↔ (i.val + j.val = r.val) := by simp; omega
          simp only [hiff]
          split_ifs
          · have hi1 : (Fin.castAdd 6 i.succ).val ≠ 0 := by simp
            have hi2 : (Fin.castAdd 6 i.succ).val ≠ 10 := by simp; omega
            have hj1 : (Fin.natAdd 5 (Fin.castSucc j)).val ≠ 0 := by simp
            have hj2 : (Fin.natAdd 5 (Fin.castSucc j)).val ≠ 10 := by simp; omega
            simp only [embedMul56K1, hi1, hi2, hj1, hj2, ↓reduceDIte]
            congr 2; apply congrArg y; ext; simp
          · rfl
        · have hiff : (i.succ.val + (Fin.last 5).val = r.val + 1) ↔ (i.val + 5 = r.val) := by
            simp only [Fin.val_succ, Fin.val_last]; omega
          simp only [hiff]
          split_ifs
          · have hi1 : (Fin.castAdd 6 i.succ).val ≠ 0 := by simp
            have hi2 : (Fin.castAdd 6 i.succ).val ≠ 10 := by simp; omega
            have hj2 : (Fin.natAdd 5 (Fin.last 5)).val = 10 := by simp
            simp only [embedMul56K1, hi1, hi2, hj2, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
            rw [mul_comm]
            apply congrArg (boolToZ2 c5 * ·); apply congrArg boolToZ2; apply congrArg y; ext; simp
          · rfl
      rw [h0, hsucc]; ring
    rw [hdiff, add_comm (boolFunToZ2 _), add_assoc, f2fun_add_self, add_zero]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => ?_) (Submodule.sum_mem _ fun i _ => ?_)
    · split_ifs
      · exact Submodule.smul_mem _ _ (embedMul56K1_isAffineMap c0 c5 _)
      · exact Submodule.zero_mem _
    · split_ifs
      · exact Submodule.smul_mem _ _ (coord_mem_affineSubspace 9 _)
      · exact Submodule.zero_mem _
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    by_cases hr0 : r.val = 0
    · have : r = ⟨0, by omega⟩ := Fin.ext hr0; rw [this]; exact Submodule.mem_sup_left hout0
    · by_cases hr9 : r.val = 9
      · have : r = ⟨9, by omega⟩ := Fin.ext hr9; rw [this]; exact Submodule.mem_sup_left hout9
      · let r' : Fin 8 := ⟨r.val - 1, by omega⟩
        have hr : r = ⟨r'.val + 1, by omega⟩ := Fin.ext (by dsimp [r']; omega)
        have heq : boolFunToZ2 (fun y => polyMulF2Asym 5 6 (embedMul56K1 c0 c5 y) ⟨r'.val + 1, by omega⟩) =
            (boolFunToZ2 (fun y => polyMulF2Asym 5 6 (embedMul56K1 c0 c5 y) ⟨r'.val + 1, by omega⟩) +
             boolFunToZ2 (fun y => polyMulF2Asym 4 5 y r')) +
            boolFunToZ2 (fun y => polyMulF2Asym 4 5 y r') := by
          rw [add_assoc, f2fun_add_self, add_zero]
        dsimp only; rw [hr, heq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (houtMid r'))
          (Submodule.mem_sup_right (Submodule.subset_span ⟨r', rfl⟩))
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r', rfl⟩
    have heq : boolFunToZ2 (fun y => polyMulF2Asym 4 5 y r') =
        (boolFunToZ2 (fun y => polyMulF2Asym 5 6 (embedMul56K1 c0 c5 y) ⟨r'.val + 1, by omega⟩) +
         boolFunToZ2 (fun y => polyMulF2Asym 4 5 y r')) +
        boolFunToZ2 (fun y => polyMulF2Asym 5 6 (embedMul56K1 c0 c5 y) ⟨r'.val + 1, by omega⟩) := by
      rw [add_comm (boolFunToZ2 (fun y => polyMulF2Asym 5 6 _ _)), add_assoc, f2fun_add_self, add_zero]
    dsimp only; rw [heq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (houtMid r'))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨r'.val + 1, by omega⟩, rfl⟩))

theorem ambientSubspace_embedMul56K2 (c0 c4 : Bool) :
    ambientSubspace (fun y => polyMulF2Asym 5 6 (embedMul56K2 c0 c4 y)) =
      ambientSubspace (polyMulF2Asym 4 5) := by
  have heq : embedMul56K2 c0 c4 = fun y => mulSymR 5 6 (embedMul56K1 c4 c0 (mulSymR 4 5 y)) := by
    funext y v
    have hv := v.isLt
    interval_cases hv' : v.val <;> simp [embedMul56K2, embedMul56K1, mulSymR, hv']
  rw [heq]
  have h1 := sup_map_pullbackLin_ambientSubspace (isAffineMap_comp (mulSymGen_isAffineMap 4 5 .R) (embedMul56K1_isAffineMap c4 c0))
    (fun z => polyMulF2Asym 5 6 (mulSymGen 5 6 .R z))
  have h2 := map_pullbackLin_ambientSubspace_of_leftInv (mulSymGen_isAffineMap 5 6 .R)
    (mulSymGen_isAffineMap 5 6 .R) (mulSymGen_invol checkPascalValid_5_6 .R) (polyMulF2Asym 5 6)
  have h3 := sup_map_pullbackLin_ambientSubspace (isAffineMap_comp (mulSymGen_isAffineMap 4 5 .R) (embedMul56K1_isAffineMap c4 c0))
    (polyMulF2Asym 5 6)
  have h4 := sup_map_pullbackLin_ambientSubspace (mulSymGen_isAffineMap 4 5 .R)
    (fun z => polyMulF2Asym 5 6 (embedMul56K1 c4 c0 z))
  have h5 := map_pullbackLin_ambientSubspace_of_leftInv (mulSymGen_isAffineMap 4 5 .R)
    (mulSymGen_isAffineMap 4 5 .R) (mulSymGen_invol checkPascalValid_4_5 .R) (polyMulF2Asym 4 5)
  change ambientSubspace (fun y => polyMulF2Asym 5 6 (mulSymGen 5 6 .R (embedMul56K1 c4 c0 (mulSymGen 4 5 .R y)))) = _
  rw [← h1, ← h2, mulSymGen_ambientSubspace checkPascalValid_5_6 .R, h3, ← h4,
      ambientSubspace_embedMul56K1 c4 c0, mulSymGen_ambientSubspace checkPascalValid_4_5 .R]
  exact sup_eq_right.mpr le_sup_left

theorem pullbackLin_embedMul56B0_q0 (l : ℕ) (c : ZMod 2) (c0 : Bool) :
    ∃ c' : ZMod 2,
      pullbackLin (embedMul56B0 c0) (mul56Q0 + linForm (natToVec 11 l) + constFun c) =
        constFun c' + linForm (natToVec 10 (projMul56B0 l c0)) := by
  refine ⟨c + natToVec 11 l ⟨5, by omega⟩ * boolToZ2 c0, ?_⟩
  funext y
  simp only [pullbackLin_apply, Pi.add_apply, mul56Q0_apply, constFun, linForm]
  have hq : boolToZ2 (embedMul56B0 c0 y ⟨0, by omega⟩) * boolToZ2 (embedMul56B0 c0 y ⟨5, by omega⟩) =
      boolToZ2 c0 * boolToZ2 (y ⟨0, by omega⟩) := by simp [embedMul56B0, mul_comm]
  rw [hq]
  have hsplit : ∑ x : Fin 11, natToVec 11 l x * boolToZ2 (embedMul56B0 c0 y x) =
      natToVec 11 l ⟨5, by omega⟩ * boolToZ2 c0 +
      (∑ i : Fin 5, natToVec 11 l (Fin.castAdd 6 i) * boolToZ2 (y (Fin.castAdd 5 i))) +
      (∑ j : Fin 5, natToVec 11 l (Fin.natAdd 5 j.succ) * boolToZ2 (y (Fin.natAdd 5 j))) := by
    conv_lhs => rw [Fin.sum_univ_add (a := 5) (b := 6)]; arg 2; rw [Fin.sum_univ_succ]
    have h0 : natToVec 11 l (Fin.natAdd 5 (0 : Fin 6)) * boolToZ2 (embedMul56B0 c0 y (Fin.natAdd 5 (0 : Fin 6))) =
        natToVec 11 l ⟨5, by omega⟩ * boolToZ2 c0 := by simp [embedMul56B0]
    have hA : (∑ i : Fin 5, natToVec 11 l (Fin.castAdd 6 i) * boolToZ2 (embedMul56B0 c0 y (Fin.castAdd 6 i))) =
        ∑ i : Fin 5, natToVec 11 l (Fin.castAdd 6 i) * boolToZ2 (y (Fin.castAdd 5 i)) :=
      Finset.sum_congr rfl fun i _ => by
        have hi : (Fin.castAdd 6 i).val < 5 := by simp
        simp only [embedMul56B0, hi, ↓reduceDIte]; rfl
    have hB : (∑ j : Fin 5, natToVec 11 l (Fin.natAdd 5 j.succ) * boolToZ2 (embedMul56B0 c0 y (Fin.natAdd 5 j.succ))) =
        ∑ j : Fin 5, natToVec 11 l (Fin.natAdd 5 j.succ) * boolToZ2 (y (Fin.natAdd 5 j)) :=
      Finset.sum_congr rfl fun j _ => by
        have hj1 : ¬ (Fin.natAdd 5 j.succ).val < 5 := by simp
        have hj2 : (Fin.natAdd 5 j.succ).val ≠ 5 := by simp
        simp only [embedMul56B0, hj1, hj2, ↓reduceDIte]
        rfl
    rw [h0, hA, hB]; ring
  have hrhs : ∑ k : Fin 10, natToVec 10 (projMul56B0 l c0) k * boolToZ2 (y k) =
      (∑ i : Fin 5, natToVec 10 (projMul56B0 l c0) (Fin.castAdd 5 i) * boolToZ2 (y (Fin.castAdd 5 i))) +
      (∑ j : Fin 5, natToVec 10 (projMul56B0 l c0) (Fin.natAdd 5 j) * boolToZ2 (y (Fin.natAdd 5 j))) :=
    Fin.sum_univ_add (a := 5) (b := 5) (fun k : Fin 10 => natToVec 10 (projMul56B0 l c0) k * boolToZ2 (y k))
  have h31 : ∀ m, (31 : ℕ).testBit m = decide (m < 5) := fun m => by
    rw [show (31 : ℕ) = 2 ^ 5 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  have h1 : ∀ m, (1 : ℕ).testBit m = decide (m = 0) := fun m => by
    rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
  have haux : ∀ (b a : Bool),
      (if b = true then (1 : ZMod 2) else 0) + (if a = true then 1 else 0) =
      if (b ^^ a) = true then 1 else 0 := by decide
  have hA_eq : (∑ i : Fin 5, natToVec 11 l (Fin.castAdd 6 i) * boolToZ2 (y (Fin.castAdd 5 i))) +
      boolToZ2 c0 * boolToZ2 (y ⟨0, by omega⟩) =
      ∑ i : Fin 5, natToVec 10 (projMul56B0 l c0) (Fin.castAdd 5 i) * boolToZ2 (y (Fin.castAdd 5 i)) := by
    have hsp0 : boolToZ2 c0 * boolToZ2 (y ⟨0, by omega⟩) =
        ∑ i : Fin 5, (if i.val = 0 then boolToZ2 c0 else 0) * boolToZ2 (y (Fin.castAdd 5 i)) := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 5)]
      · simp
      · intro i _ hi; have : i.val ≠ 0 := fun h => hi (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsp0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul]; congr 1
    simp only [natToVec, projMul56B0, Fin.val_castAdd, Nat.testBit_or, Nat.testBit_xor,
      Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, h31]
    have hi := i.isLt
    have hlt5 : i.val < 5 := hi
    have hnotge : ¬ (5 ≤ i.val) := by omega
    simp only [hlt5, hnotge, decide_true, decide_false, Bool.and_true, Bool.false_and, Bool.or_false]
    cases c0
    · simp [boolToZ2]
    · by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte, boolToZ2, h1, decide_true]
        simpa using haux (l.testBit 0) true
      · simp [hi0, h1]
  have hB_eq : (∑ j : Fin 5, natToVec 11 l (Fin.natAdd 5 j.succ) * boolToZ2 (y (Fin.natAdd 5 j))) =
      ∑ j : Fin 5, natToVec 10 (projMul56B0 l c0) (Fin.natAdd 5 j) * boolToZ2 (y (Fin.natAdd 5 j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [natToVec, projMul56B0, Fin.val_natAdd, Fin.val_succ, Nat.testBit_or, Nat.testBit_xor,
      Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, h31]
    have hj := j.isLt
    have hnotlt : ¬ (5 + j.val < 5) := by omega
    have hge5 : 5 ≤ 5 + j.val := by omega
    have hsub : 5 + j.val - 5 = j.val := by omega
    have hadd : 6 + j.val = 5 + (j.val + 1) := by omega
    cases c0 <;> simp [hnotlt, hge5, hsub, h1, hj, hadd]
  rw [hsplit, hrhs, ← hA_eq, ← hB_eq]; ring

theorem pullbackLin_embedMul56K1_q0inf (l : ℕ) (c : ZMod 2) (c0 c5 : Bool) :
    ∃ c' : ZMod 2,
      pullbackLin (embedMul56K1 c0 c5) (mul56Q0 + mul56QInf + linForm (natToVec 11 l) + constFun c) =
        constFun c' + linForm (natToVec 9 (projMul56K1 l c0 c5)) := by
  refine ⟨c + natToVec 11 l ⟨0, by omega⟩ * boolToZ2 c0 + natToVec 11 l ⟨10, by omega⟩ * boolToZ2 c5, ?_⟩
  funext y
  simp only [pullbackLin_apply, Pi.add_apply, mul56Q0_apply, mul56QInf_apply, constFun, linForm]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hq0 : boolToZ2 (embedMul56K1 c0 c5 y ⟨0, by omega⟩) * boolToZ2 (embedMul56K1 c0 c5 y ⟨5, by omega⟩) =
      boolToZ2 c0 * boolToZ2 (y ⟨4, by omega⟩) := by simp [embedMul56K1]
  have hqi : boolToZ2 (embedMul56K1 c0 c5 y ⟨4, by omega⟩) * boolToZ2 (embedMul56K1 c0 c5 y ⟨10, by omega⟩) =
      boolToZ2 (y ⟨3, by omega⟩) * boolToZ2 c5 := by simp [embedMul56K1]
  have h0 : natToVec 11 l 0 * boolToZ2 (embedMul56K1 c0 c5 y 0) =
      natToVec 11 l ⟨0, by omega⟩ * boolToZ2 c0 := by simp [embedMul56K1]
  have h10 : natToVec 11 l (Fin.last 9).succ * boolToZ2 (embedMul56K1 c0 c5 y (Fin.last 9).succ) =
      natToVec 11 l ⟨10, by omega⟩ * boolToZ2 c5 := by simp [embedMul56K1]
  have hrest : (∑ k : Fin 9, natToVec 11 l (Fin.castSucc k).succ *
      boolToZ2 (embedMul56K1 c0 c5 y (Fin.castSucc k).succ)) +
      boolToZ2 c0 * boolToZ2 (y ⟨4, by omega⟩) + boolToZ2 (y ⟨3, by omega⟩) * boolToZ2 c5 =
      ∑ k : Fin 9, natToVec 9 (projMul56K1 l c0 c5) k * boolToZ2 (y k) := by
    have hsp4 : boolToZ2 c0 * boolToZ2 (y ⟨4, by omega⟩) =
        ∑ k : Fin 9, (if k.val = 4 then boolToZ2 c0 else 0) * boolToZ2 (y k) := by
      rw [Finset.sum_eq_single (⟨4, by omega⟩ : Fin 9)]
      · simp
      · intro k _ hk; have : k.val ≠ 4 := fun h => hk (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsp3 : boolToZ2 (y ⟨3, by omega⟩) * boolToZ2 c5 =
        ∑ k : Fin 9, (if k.val = 3 then boolToZ2 c5 else 0) * boolToZ2 (y k) := by
      rw [Finset.sum_eq_single (⟨3, by omega⟩ : Fin 9)]
      · simp [mul_comm]
      · intro k _ hk; have : k.val ≠ 3 := fun h => hk (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsp4, hsp3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk_eq : embedMul56K1 c0 c5 y (Fin.castSucc k).succ = y k := by
      unfold embedMul56K1
      have hk0 : (Fin.castSucc k).succ.val ≠ 0 := by simp
      have hk10 : (Fin.castSucc k).succ.val ≠ 10 := by simp; omega
      simp only [hk0, hk10, ↓reduceDIte]
      apply congrArg y; ext; simp
    rw [hk_eq, ← add_mul, ← add_mul]
    congr 1
    simp only [natToVec, projMul56K1, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight,
      Fin.val_succ, Fin.val_castSucc, add_comm 1 k.val]
    have h511 : (511 : ℕ).testBit k.val = true := by
      have hk := k.isLt; interval_cases k.val <;> decide
    rw [h511, Bool.and_true]
    have hbit4 : (if c0 = true then 1 <<< 4 else 0).testBit k.val = (c0 && decide (k.val = 4)) := by
      cases c0
      · simp
      · simp only [↓reduceIte, Bool.true_and]
        rw [show (1 <<< 4 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
    have hbit3 : (if c5 = true then 1 <<< 3 else 0).testBit k.val = (c5 && decide (k.val = 3)) := by
      cases c5
      · simp
      · simp only [↓reduceIte, Bool.true_and]
        rw [show (1 <<< 3 : ℕ) = 2 ^ 3 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
    rw [hbit4, hbit3]
    have haux : ∀ (b a0 a5 : Bool),
        (if b = true then (1 : ZMod 2) else 0) + (if a0 = true then 1 else 0) + (if a5 = true then 1 else 0) =
        if xor (xor b a0) a5 = true then 1 else 0 := by decide
    have h4e : (if k.val = 4 then boolToZ2 c0 else 0) = if (c0 && decide (k.val = 4)) = true then (1 : ZMod 2) else 0 := by
      cases c0 <;> by_cases h4 : k.val = 4 <;> simp [h4, boolToZ2]
    have h3e : (if k.val = 3 then boolToZ2 c5 else 0) = if (c5 && decide (k.val = 3)) = true then (1 : ZMod 2) else 0 := by
      cases c5 <;> by_cases h3 : k.val = 3 <;> simp [h3, boolToZ2]
    rw [h4e, h3e]
    exact haux (l.testBit (k.val + 1)) (c0 && decide (k.val = 4)) (c5 && decide (k.val = 3))
  rw [hq0, hqi, h0, h10]
  calc boolToZ2 c0 * boolToZ2 (y ⟨4, by omega⟩) + boolToZ2 (y ⟨3, by omega⟩) * boolToZ2 c5 +
        (natToVec 11 l ⟨0, by omega⟩ * boolToZ2 c0 +
          ((∑ x : Fin 9, natToVec 11 l (Fin.castSucc x).succ * boolToZ2 (embedMul56K1 c0 c5 y (Fin.castSucc x).succ)) +
            natToVec 11 l ⟨10, by omega⟩ * boolToZ2 c5)) + c
      = c + natToVec 11 l ⟨0, by omega⟩ * boolToZ2 c0 + natToVec 11 l ⟨10, by omega⟩ * boolToZ2 c5 +
          ((∑ x : Fin 9, natToVec 11 l (Fin.castSucc x).succ * boolToZ2 (embedMul56K1 c0 c5 y (Fin.castSucc x).succ)) +
            boolToZ2 c0 * boolToZ2 (y ⟨4, by omega⟩) + boolToZ2 (y ⟨3, by omega⟩) * boolToZ2 c5) := by ring
    _ = _ := by rw [hrest]

theorem pullbackLin_embedMul56K2_q0inf (l : ℕ) (c : ZMod 2) (c0 c4 : Bool) :
    ∃ c' : ZMod 2,
      pullbackLin (embedMul56K2 c0 c4) (mul56Q0 + mul56QInf + linForm (natToVec 11 l) + constFun c) =
        constFun c' + linForm (natToVec 9 (projMul56K2 l c0 c4)) := by
  refine ⟨c + natToVec 11 l ⟨4, by omega⟩ * boolToZ2 c4 + natToVec 11 l ⟨5, by omega⟩ * boolToZ2 c0, ?_⟩
  funext y
  simp only [pullbackLin_apply, Pi.add_apply, mul56Q0_apply, mul56QInf_apply, constFun, linForm]
  have hq0 : boolToZ2 (embedMul56K2 c0 c4 y ⟨0, by omega⟩) * boolToZ2 (embedMul56K2 c0 c4 y ⟨5, by omega⟩) =
      boolToZ2 c0 * boolToZ2 (y ⟨0, by omega⟩) := by simp [embedMul56K2, mul_comm]
  have hqi : boolToZ2 (embedMul56K2 c0 c4 y ⟨4, by omega⟩) * boolToZ2 (embedMul56K2 c0 c4 y ⟨10, by omega⟩) =
      boolToZ2 c4 * boolToZ2 (y ⟨8, by omega⟩) := by simp [embedMul56K2]
  rw [hq0, hqi]
  have hsplit : ∑ x : Fin 11, natToVec 11 l x * boolToZ2 (embedMul56K2 c0 c4 y x) =
      natToVec 11 l ⟨4, by omega⟩ * boolToZ2 c4 + natToVec 11 l ⟨5, by omega⟩ * boolToZ2 c0 +
      (∑ i : Fin 4, natToVec 11 l (Fin.castAdd 7 i) * boolToZ2 (y (Fin.castAdd 5 i))) +
      (∑ j : Fin 5, natToVec 11 l (Fin.natAdd 4 j.succ.succ) * boolToZ2 (y (Fin.natAdd 4 j))) := by
    conv_lhs => rw [Fin.sum_univ_add (a := 4) (b := 7)]; arg 2; rw [Fin.sum_univ_succ]; arg 2; rw [Fin.sum_univ_succ]
    have h4 : natToVec 11 l (Fin.natAdd 4 (0 : Fin 7)) * boolToZ2 (embedMul56K2 c0 c4 y (Fin.natAdd 4 (0 : Fin 7))) =
        natToVec 11 l ⟨4, by omega⟩ * boolToZ2 c4 := by simp [embedMul56K2]
    have h5 : natToVec 11 l (Fin.natAdd 4 (0 : Fin 6).succ) *
        boolToZ2 (embedMul56K2 c0 c4 y (Fin.natAdd 4 (0 : Fin 6).succ)) =
        natToVec 11 l ⟨5, by omega⟩ * boolToZ2 c0 := by simp [embedMul56K2]
    have hA : (∑ i : Fin 4, natToVec 11 l (Fin.castAdd 7 i) * boolToZ2 (embedMul56K2 c0 c4 y (Fin.castAdd 7 i))) =
        ∑ i : Fin 4, natToVec 11 l (Fin.castAdd 7 i) * boolToZ2 (y (Fin.castAdd 5 i)) :=
      Finset.sum_congr rfl fun i _ => by
        have hi : (Fin.castAdd 7 i).val < 4 := by simp
        simp only [embedMul56K2, hi, ↓reduceDIte]; rfl
    have hB : (∑ j : Fin 5, natToVec 11 l (Fin.natAdd 4 j.succ.succ) *
        boolToZ2 (embedMul56K2 c0 c4 y (Fin.natAdd 4 j.succ.succ))) =
        ∑ j : Fin 5, natToVec 11 l (Fin.natAdd 4 j.succ.succ) * boolToZ2 (y (Fin.natAdd 4 j)) :=
      Finset.sum_congr rfl fun j _ => by
        have hj1 : ¬ (Fin.natAdd 4 j.succ.succ).val < 4 := by simp
        have hj2 : (Fin.natAdd 4 j.succ.succ).val ≠ 4 := by simp
        have hj3 : (Fin.natAdd 4 j.succ.succ).val ≠ 5 := by simp; omega
        simp only [embedMul56K2, hj1, hj2, hj3, ↓reduceDIte]
        rfl
    rw [h4, h5, hA, hB]; ring
  have hrhs : ∑ k : Fin 9, natToVec 9 (projMul56K2 l c0 c4) k * boolToZ2 (y k) =
      (∑ i : Fin 4, natToVec 9 (projMul56K2 l c0 c4) (Fin.castAdd 5 i) * boolToZ2 (y (Fin.castAdd 5 i))) +
      (∑ j : Fin 5, natToVec 9 (projMul56K2 l c0 c4) (Fin.natAdd 4 j) * boolToZ2 (y (Fin.natAdd 4 j))) :=
    Fin.sum_univ_add (a := 4) (b := 5) (fun k : Fin 9 => natToVec 9 (projMul56K2 l c0 c4) k * boolToZ2 (y k))
  have h15 : ∀ m, (15 : ℕ).testBit m = decide (m < 4) := fun m => by
    rw [show (15 : ℕ) = 2 ^ 4 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  have h31 : ∀ m, (31 : ℕ).testBit m = decide (m < 5) := fun m => by
    rw [show (31 : ℕ) = 2 ^ 5 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  have h1 : ∀ m, (1 : ℕ).testBit m = decide (m = 0) := fun m => by
    rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
  have h16 : ∀ m, (16 : ℕ).testBit m = decide (m = 4) := fun m => by
    rw [show (16 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
  have haux : ∀ (b a : Bool),
      (if b = true then (1 : ZMod 2) else 0) + (if a = true then 1 else 0) =
      if (b ^^ a) = true then 1 else 0 := by decide
  have hA_eq : (∑ i : Fin 4, natToVec 11 l (Fin.castAdd 7 i) * boolToZ2 (y (Fin.castAdd 5 i))) +
      boolToZ2 c0 * boolToZ2 (y ⟨0, by omega⟩) =
      ∑ i : Fin 4, natToVec 9 (projMul56K2 l c0 c4) (Fin.castAdd 5 i) * boolToZ2 (y (Fin.castAdd 5 i)) := by
    have hsp0 : boolToZ2 c0 * boolToZ2 (y ⟨0, by omega⟩) =
        ∑ i : Fin 4, (if i.val = 0 then boolToZ2 c0 else 0) * boolToZ2 (y (Fin.castAdd 5 i)) := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 4)]
      · simp
      · intro i _ hi; have : i.val ≠ 0 := fun h => hi (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsp0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul]; congr 1
    simp only [natToVec, projMul56K2, Fin.val_castAdd, Nat.testBit_or, Nat.testBit_xor,
      Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, h15]
    have hi := i.isLt
    have hnotge : ¬ (4 ≤ i.val) := by omega
    simp only [hi, hnotge, decide_true, decide_false, Bool.and_true, Bool.false_and, Bool.or_false]
    cases c0
    · simp [boolToZ2]
    · by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte, boolToZ2, h1, decide_true]
        simpa using haux (l.testBit 0) true
      · simp [hi0, h1]
  have hB_eq : (∑ j : Fin 5, natToVec 11 l (Fin.natAdd 4 j.succ.succ) * boolToZ2 (y (Fin.natAdd 4 j))) +
      boolToZ2 c4 * boolToZ2 (y ⟨8, by omega⟩) =
      ∑ j : Fin 5, natToVec 9 (projMul56K2 l c0 c4) (Fin.natAdd 4 j) * boolToZ2 (y (Fin.natAdd 4 j)) := by
    have hsp4 : boolToZ2 c4 * boolToZ2 (y ⟨8, by omega⟩) =
        ∑ j : Fin 5, (if j.val = 4 then boolToZ2 c4 else 0) * boolToZ2 (y (Fin.natAdd 4 j)) := by
      rw [Finset.sum_eq_single (⟨4, by omega⟩ : Fin 5)]
      · simp
      · intro j _ hj; have : j.val ≠ 4 := fun h => hj (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsp4, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_mul]; congr 1
    simp only [natToVec, projMul56K2, Fin.val_natAdd, Fin.val_succ, Nat.testBit_or, Nat.testBit_xor,
      Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, h15, h31]
    have hj := j.isLt
    have hnotlt : ¬ (4 + j.val < 4) := by omega
    have hge4 : 4 ≤ 4 + j.val := by omega
    have hsub : 4 + j.val - 4 = j.val := by omega
    have hadd : 6 + j.val = 4 + (j.val + 1 + 1) := by omega
    have h1f : (1 : ℕ).testBit (4 + j.val) = false := by rw [h1]; exact decide_eq_false (by omega)
    simp only [hnotlt, hge4, hsub, hj, decide_true, decide_false, Bool.and_true, Bool.and_false,
      Bool.true_and, Bool.false_xor]
    have h0f : (if c0 = true then (1 : ℕ) else 0).testBit (4 + j.val) = false := by
      cases c0 <;> simp [h1f]
    rw [h0f, Bool.false_or, hadd]
    cases c4
    · simp [boolToZ2]
    · by_cases hj4 : j.val = 4
      · simp only [hj4, ↓reduceIte, boolToZ2, h16, decide_true]
        simpa using haux (l.testBit 10) true
      · simp [hj4, h16]
  rw [hsplit, hrhs, ← hA_eq, ← hB_eq]; ring

/-- Explicit `16`-AND bilinear circuit witness for `Mul_{5,6} : 𝔽₂¹¹ → 𝔽₂¹⁰`. -/
def mul56GateU (g : Fin 16) : ℕ :=
  match g.val with
  | 0 => 13 | 1 => 24 | 2 => 6 | 3 => 2 | 4 => 7 | 5 => 1 | 6 => 22 | 7 => 9
  | 8 => 27 | 9 => 31 | 10 => 16 | 11 => 18 | 12 => 3 | 13 => 5 | 14 => 24 | _ => 16

def mul56GateV (g : Fin 16) : ℕ :=
  match g.val with
  | 0 => 45 | 1 => 24 | 2 => 6 | 3 => 2 | 4 => 7 | 5 => 1 | 6 => 54 | 7 => 37
  | 8 => 27 | 9 => 63 | 10 => 16 | 11 => 18 | 12 => 3 | 13 => 12 | 14 => 56 | _ => 48

def mul56OutGates (r : Fin 10) : List (Fin 16) :=
  match r.val with
  | 0 => [⟨5, by omega⟩]
  | 1 => [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨12, by omega⟩]
  | 2 => [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨12, by omega⟩]
  | 3 => [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨12, by omega⟩, ⟨13, by omega⟩]
  | 4 => [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩, ⟨13, by omega⟩]
  | 5 => [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨9, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨15, by omega⟩]
  | 6 => [⟨0, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨10, by omega⟩, ⟨11, by omega⟩, ⟨12, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩]
  | 7 => [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨7, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨13, by omega⟩]
  | 8 => [⟨1, by omega⟩, ⟨14, by omega⟩, ⟨15, by omega⟩]
  | _ => [⟨10, by omega⟩, ⟨15, by omega⟩]

/-- **Explicit `16`-AND Upper Bound for `Mul_{5,6}` (`MC(Mul_{5,6}) ≤ 16`).** -/
theorem polyMulF2Asym_5_6_mc_le_16 :
    ∃ C : MCCircuit 11 10, C.mcSize ≤ 16 ∧ ∀ x, C.eval x = polyMulF2Asym 5 6 x :=
  polyMulF2Asym_mc_upper_of_bilinear 5 6 16 mul56GateU mul56GateV mul56OutGates
    (by decide +kernel) (by decide +kernel)

/-! ## Section 2: Tier-2 Profile Primitives (Dual-Matrix Residue, Rank-4 `m`-Kernel, Rank-2 Factorization, Hyperplane Kill) -/

/-- Packed `6×6` Pfaffian on a packed alternating matrix `S` and little-endian packed 6-tuple `hx`. -/
def pf6Packed (S hx : Nat) : Bool :=
  let i0 := hx &&& 15
  let i1 := (hx >>> 4) &&& 15
  let i2 := (hx >>> 8) &&& 15
  let i3 := (hx >>> 12) &&& 15
  let i4 := (hx >>> 16) &&& 15
  let i5 := (hx >>> 20) &&& 15
  let q0 := i2 ||| (i3 <<< 4) ||| (i4 <<< 8) ||| (i5 <<< 12)
  let q1 := i1 ||| (i3 <<< 4) ||| (i4 <<< 8) ||| (i5 <<< 12)
  let q2 := i1 ||| (i2 <<< 4) ||| (i4 <<< 8) ||| (i5 <<< 12)
  let q3 := i1 ||| (i2 <<< 4) ||| (i3 <<< 8) ||| (i5 <<< 12)
  let q4 := i1 ||| (i2 <<< 4) ||| (i3 <<< 8) ||| (i4 <<< 12)
  xor (xor (xor (xor (matBit S i0 i1 && pf4Packed S q0)
                     (matBit S i0 i2 && pf4Packed S q1))
                (matBit S i0 i3 && pf4Packed S q2))
           (matBit S i0 i4 && pf4Packed S q3))
      (matBit S i0 i5 && pf4Packed S q4)

theorem pf6Packed_z2 {d S hx : ℕ} (hh : hexValid d hx = true) :
    (if pf6Packed S hx then (1 : ZMod 2) else 0) =
      pfaff6 (natToAltMat d S)
        ⟨hx &&& 15, by unfold hexValid at hh; simp only [Bool.and_eq_true, decide_eq_true_eq] at hh; omega⟩
        ⟨(hx >>> 4) &&& 15, by unfold hexValid at hh; simp only [Bool.and_eq_true, decide_eq_true_eq] at hh; omega⟩
        ⟨(hx >>> 8) &&& 15, by unfold hexValid at hh; simp only [Bool.and_eq_true, decide_eq_true_eq] at hh; omega⟩
        ⟨(hx >>> 12) &&& 15, by unfold hexValid at hh; simp only [Bool.and_eq_true, decide_eq_true_eq] at hh; omega⟩
        ⟨(hx >>> 16) &&& 15, by unfold hexValid at hh; simp only [Bool.and_eq_true, decide_eq_true_eq] at hh; omega⟩
        ⟨(hx >>> 20) &&& 15, by unfold hexValid at hh; simp only [Bool.and_eq_true, decide_eq_true_eq] at hh; omega⟩ := by
  have h15 : ∀ a b c e : ℕ, a < 16 → b < 16 → c < 16 → e < 16 →
      ((a ||| (b <<< 4) ||| (c <<< 8) ||| (e <<< 12)) &&& 15) = a ∧
      (((a ||| (b <<< 4) ||| (c <<< 8) ||| (e <<< 12)) >>> 4) &&& 15) = b ∧
      (((a ||| (b <<< 4) ||| (c <<< 8) ||| (e <<< 12)) >>> 8) &&& 15) = c ∧
      (((a ||| (b <<< 4) ||| (c <<< 8) ||| (e <<< 12)) >>> 12) &&& 15) = e := by
    intro a b c e ha hb hc he
    have h15m : (15 : ℕ) = 2 ^ 4 - 1 := by decide
    have hlt_pow : ∀ x k, x < 16 → 4 ≤ k → x.testBit k = false := fun x k hx hk =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (by change 2 ^ 4 ≤ 2 ^ k; exact Nat.pow_le_pow_right (by omega) hk))
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Nat.eq_of_testBit_eq; intro k
      simp only [h15m, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases hk : k < 4
      · simp [hk, show ¬ (4 ≤ k) by omega, show ¬ (8 ≤ k) by omega, show ¬ (12 ≤ k) by omega]
      · simp [hk, hlt_pow a k ha (by omega)]
    · apply Nat.eq_of_testBit_eq; intro k
      simp only [h15m, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases hk : k < 4
      · simp [hk, hlt_pow a (4 + k) ha (by omega), show ¬ (8 ≤ 4 + k) by omega, show ¬ (12 ≤ 4 + k) by omega]
      · simp [hk, hlt_pow b k hb (by omega)]
    · apply Nat.eq_of_testBit_eq; intro k
      simp only [h15m, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases hk : k < 4
      · simp [hk, hlt_pow a (8 + k) ha (by omega), show 4 ≤ 8 + k by omega,
          show 8 + k - 4 = 4 + k by omega, hlt_pow b (4 + k) hb (by omega), show ¬ (12 ≤ 8 + k) by omega]
      · simp [hk, hlt_pow c k hc (by omega)]
    · apply Nat.eq_of_testBit_eq; intro k
      simp only [h15m, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases hk : k < 4
      · simp [hk, hlt_pow a (12 + k) ha (by omega), show 4 ≤ 12 + k by omega,
          show 12 + k - 4 = 8 + k by omega, hlt_pow b (8 + k) hb (by omega),
          show 8 ≤ 12 + k by omega, show 12 + k - 8 = 4 + k by omega, hlt_pow c (4 + k) hc (by omega)]
      · simp [hk, hlt_pow e k he (by omega)]
  have hlt16 : ∀ x : ℕ, (x &&& 15) < 16 := fun x => by
    rw [show (15 : ℕ) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have hqvalid : ∀ a b c e : ℕ, a < d → b < d → c < d → e < d → a < 16 → b < 16 → c < 16 → e < 16 →
      quadValid d (a ||| (b <<< 4) ||| (c <<< 8) ||| (e <<< 12)) = true := by
    intro a b c e ha hb hc he ha16 hb16 hc16 he16
    obtain ⟨e1, e2, e3, e4⟩ := h15 a b c e ha16 hb16 hc16 he16
    unfold quadValid; simp [e1, e2, e3, e4, ha, hb, hc, he]
  have hh' := hh
  unfold hexValid at hh'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh'
  rcases hh' with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  have hxor : ∀ a b : Bool, (if xor a b = true then (1 : ZMod 2) else 0) =
      (if a = true then 1 else 0) + (if b = true then 1 else 0) := by decide
  have hand : ∀ a b : Bool, (if (a && b) = true then (1 : ZMod 2) else 0) =
      (if a = true then 1 else 0) * (if b = true then 1 else 0) := by decide
  unfold pf6Packed pfaff6
  simp only [hxor, hand]
  have hp4 : ∀ a b c e (ha : a < d) (hb : b < d) (hc : c < d) (he : e < d)
      (ha16 : a < 16) (hb16 : b < 16) (hc16 : c < 16) (he16 : e < 16),
      (if pf4Packed S (a ||| (b <<< 4) ||| (c <<< 8) ||| (e <<< 12)) = true then (1 : ZMod 2) else 0) =
        pfaff4 (natToAltMat d S) ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨e, he⟩ := by
    intro a b c e ha hb hc he ha16 hb16 hc16 he16
    have hv := hqvalid a b c e ha hb hc he ha16 hb16 hc16 he16
    obtain ⟨e1, e2, e3, e4⟩ := h15 a b c e ha16 hb16 hc16 he16
    simpa only [e1, e2, e3, e4] using pf4Packed_z2 (d := d) (S := S) hv
  rw [hp4 _ _ _ _ h2 h3 h4 h5 (hlt16 _) (hlt16 _) (hlt16 _) (hlt16 _),
      hp4 _ _ _ _ h1 h3 h4 h5 (hlt16 _) (hlt16 _) (hlt16 _) (hlt16 _),
      hp4 _ _ _ _ h1 h2 h4 h5 (hlt16 _) (hlt16 _) (hlt16 _) (hlt16 _),
      hp4 _ _ _ _ h1 h2 h3 h5 (hlt16 _) (hlt16 _) (hlt16 _) (hlt16 _),
      hp4 _ _ _ _ h1 h2 h3 h4 (hlt16 _) (hlt16 _) (hlt16 _) (hlt16 _)]
  rfl

/-- Upper-triangular inner product `∑_{a < b < d} M_{a,b} · S_{a,b}` over `ZMod 2`. -/
def altInnerZ2 {d : ℕ} (M S : Matrix (Fin d) (Fin d) (ZMod 2)) : ZMod 2 :=
  ∑ a : Fin d, ∑ b : Fin d, if a.val < b.val then M a b * S a b else 0

theorem altInnerZ2_add {d : ℕ} (M S₁ S₂ : Matrix (Fin d) (Fin d) (ZMod 2)) :
    altInnerZ2 M (S₁ + S₂) = altInnerZ2 M S₁ + altInnerZ2 M S₂ := by
  unfold altInnerZ2
  simp only [Matrix.add_apply, mul_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

theorem altInnerZ2_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) (ZMod 2)) :
    altInnerZ2 M 0 = 0 := by
  unfold altInnerZ2; simp

theorem altInnerZ2_smul {d : ℕ} (M : Matrix (Fin d) (Fin d) (ZMod 2)) (c : ZMod 2)
    (S : Matrix (Fin d) (Fin d) (ZMod 2)) :
    altInnerZ2 M (c • S) = c * altInnerZ2 M S := by
  unfold altInnerZ2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp [Matrix.smul_apply, smul_eq_mul]; ring

theorem altInnerZ2_sum {d : ℕ} {ι : Type*} (s : Finset ι) (M : Matrix (Fin d) (Fin d) (ZMod 2))
    (f : ι → Matrix (Fin d) (Fin d) (ZMod 2)) :
    altInnerZ2 M (∑ i ∈ s, f i) = ∑ i ∈ s, altInnerZ2 M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [altInnerZ2_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, altInnerZ2_add, ih, Finset.sum_insert ha]

theorem altInnerZ2_wedge_eq_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) (ZMod 2))
    (w : Fin d → ZMod 2)
    (hbasis : ∀ k : Fin d, altInnerZ2 M (wedgeMat w (Pi.single k 1)) = 0)
    (x : Fin d → ZMod 2) :
    altInnerZ2 M (wedgeMat w x) = 0 := by
  have hwx : wedgeMat w x = ∑ k : Fin d, x k • wedgeMat w (Pi.single k 1) := by
    ext i j
    simp only [wedgeMat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.single_apply, mul_add]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ k : Fin d, x k * (w i * if j = k then (1 : ZMod 2) else 0)) = w i * x j := by
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro k _ hk; have : j ≠ k := fun h => hk h.symm; simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (∑ k : Fin d, x k * (w j * if i = k then (1 : ZMod 2) else 0)) = w j * x i := by
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro k _ hk; have : i ≠ k := fun h => hk h.symm; simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]
  rw [hwx, altInnerZ2_sum]
  exact Finset.sum_eq_zero fun k _ => by rw [altInnerZ2_smul, hbasis k, mul_zero]

/-- Fast row-wise packed Boolean version of `altInnerZ2`. -/
def altInnerRow (d M S : Nat) : Nat → Bool → Bool
  | 0, acc => acc
  | a + 1, acc =>
      let p := parityNat (d - 1 - a) (((M >>> (a <<< 4)) >>> (a + 1)) &&& ((S >>> (a <<< 4)) >>> (a + 1))) false
      altInnerRow d M S a (xor acc p)

def altInner (d M S : Nat) : Bool := altInnerRow d M S d false

private theorem altInnerRow_z2 {d : ℕ} (M S : Nat) :
    ∀ (m : Nat), m ≤ d → ∀ (acc : Bool),
      (if altInnerRow d M S m acc then (1 : ZMod 2) else 0) =
        (if acc then 1 else 0) +
          ∑ a : Fin d, if a.val < m then
            ∑ b : Fin d, if a.val < b.val then natToAltMat d M a b * natToAltMat d S a b else 0
          else 0
  | 0, _, acc => by change (if acc = true then (1 : ZMod 2) else 0) = _; simp
  | m + 1, hm, acc => by
      change (if altInnerRow d M S m (xor acc (parityNat (d - 1 - m)
        (((M >>> (m <<< 4)) >>> (m + 1)) &&& ((S >>> (m <<< 4)) >>> (m + 1))) false)) = true
        then (1 : ZMod 2) else 0) = _
      rw [altInnerRow_z2 M S m (by omega)]
      have hxor : ∀ a b : Bool, (if xor a b = true then (1 : ZMod 2) else 0) =
          (if a = true then 1 else 0) + (if b = true then 1 else 0) := by decide
      rw [hxor, add_assoc]
      congr 1
      rw [parityNat_and_eq_dotProduct]
      have hrow : dotProduct (natToVec (d - 1 - m) ((M >>> (m <<< 4)) >>> (m + 1)))
          (natToVec (d - 1 - m) ((S >>> (m <<< 4)) >>> (m + 1))) =
          ∑ b : Fin d, if m < b.val then natToAltMat d M ⟨m, by omega⟩ b * natToAltMat d S ⟨m, by omega⟩ b else 0 := by
        unfold dotProduct
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun (j : Fin (d - 1 - m)) _ => (⟨m + 1 + j.val, by omega⟩ : Fin d)) ?_ ?_ ?_ ?_
        · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · intro j₁ _ j₂ _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          exact ⟨⟨b.val - (m + 1), by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
        · intro j _
          simp only [natToVec, natToAltMat, Matrix.of_apply, matBit, Nat.testBit_shiftRight, add_assoc]
          rfl
      rw [hrow]
      have hterm : (∑ b : Fin d, if m < b.val then natToAltMat d M ⟨m, by omega⟩ b * natToAltMat d S ⟨m, by omega⟩ b else 0) =
          ∑ a : Fin d, if a.val = m then
            ∑ b : Fin d, if a.val < b.val then natToAltMat d M a b * natToAltMat d S a b else 0
          else 0 := by
        symm
        rw [Finset.sum_eq_single ⟨m, by omega⟩]
        · simp
        · intro a _ ha; have : a.val ≠ m := fun h => ha (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hterm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> first | rfl | omega | (simp only [add_zero, zero_add])

theorem altInner_z2 {d : ℕ} (M S : Nat) :
    (if altInner d M S then (1 : ZMod 2) else 0) = altInnerZ2 (natToAltMat d M) (natToAltMat d S) := by
  unfold altInner altInnerZ2
  rw [altInnerRow_z2 M S d le_rfl false]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun a _ => by simp [a.isLt]

def checkMatMulVecZero (d S v : Nat) : Bool :=
  (List.range d).all fun i => !parityNat d (((S >>> (i <<< 4)) &&& ((1 <<< d) - 1)) &&& v) false

private theorem mulVec_eq_zero_of_checkMatMulVecZero {d S v : ℕ}
    (h : checkMatMulVecZero d S v = true) :
    natToAltMat d S *ᵥ natToVec d v = 0 := by
  ext i
  simp only [Matrix.mulVec, Pi.zero_apply]
  have hi := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  simp only [Bool.not_eq_true'] at hi
  have hrow : (fun j : Fin d => natToAltMat d S i j) = natToVec d ((S >>> (i.val <<< 4)) &&& ((1 <<< d) - 1)) := by
    funext j
    simp only [natToAltMat, natToVec, Matrix.of_apply, matBit, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true j.isLt, Bool.and_true]
  change dotProduct (fun j => natToAltMat d S i j) (natToVec d v) = 0
  rw [hrow, ← parityNat_and_eq_dotProduct, hi]; rfl

theorem altInnerZ2_wedge_eq_zero_of_mulVec_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) (ZMod 2)}
    (hM : IsAltMat M) {w : Fin d → ZMod 2} (hMw : M *ᵥ w = 0) (x : Fin d → ZMod 2) :
    altInnerZ2 M (wedgeMat w x) = 0 := by
  unfold altInnerZ2
  have h1 : (∑ a : Fin d, ∑ b : Fin d, if a.val < b.val then M a b * wedgeMat w x a b else 0) =
      (∑ a : Fin d, ∑ b : Fin d, if a.val < b.val then M a b * w a * x b else 0) +
      (∑ a : Fin d, ∑ b : Fin d, if a.val < b.val then M a b * w b * x a else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · simp only [wedgeMat, Matrix.of_apply]; ring
    · simp
  have h2 : (∑ a : Fin d, ∑ b : Fin d, if a.val < b.val then M a b * w a * x b else 0) =
      ∑ a : Fin d, ∑ b : Fin d, if b.val < a.val then M a b * w b * x a else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [hM.2 b a]
    · rfl
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hcomb : (∑ a : Fin d, ((∑ b : Fin d, if b.val < a.val then M a b * w b * x a else 0) +
        ∑ b : Fin d, if a.val < b.val then M a b * w b * x a else 0)) =
      ∑ a : Fin d, (M *ᵥ w) a * x a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hlt : a.val < b.val
    · have hgt : ¬ b.val < a.val := by omega
      simp [hlt, hgt]
    · by_cases hgt : b.val < a.val
      · simp [hlt, hgt]
      · have heq : a = b := Fin.ext (by omega)
        subst heq; simp [hM.1 a]
  rw [hcomb]
  exact Finset.sum_eq_zero fun a _ => by rw [congrFun hMw a, Pi.zero_apply, zero_mul]

/-- Dual-matrix witness proving `r0 + ∑ w_i ∧ x_i` cannot equal any `q_f ∈ Q_0 \ Q_trap`. -/
inductive ResidueWit where
  | incons (M : Nat)
  | dual (Ms : List Nat)

def checkResidueWit (d r1 : Nat) (basisS qtrapDual : List Nat) (r0 : Nat) (wList : List Nat) : ResidueWit → Bool
  | .incons M =>
      isPackedAltMat d M &&
      basisS.all (fun B => !altInner d M B) &&
      wList.all (checkMatMulVecZero d M) &&
      altInner d M r0
  | .dual Ms =>
      Ms.length == qtrapDual.length &&
      (qtrapDual.zip Ms).all fun (dj, Mj) =>
        isPackedAltMat d Mj &&
        ((List.range r1).zip basisS).all (fun (r, B) => altInner d Mj B == dj.testBit r) &&
        wList.all (checkMatMulVecZero d Mj) &&
        !altInner d Mj r0

theorem no_wedge_hit_of_dualWit {d r1 : ℕ}
    {basisS qtrapDual : List Nat} (hbLen : basisS.length = r1)
    {r0 : Nat} {wList : List Nat}
    {wit : ResidueWit} (hchk : checkResidueWit d r1 basisS qtrapDual r0 wList wit = true)
    {mf : ℕ}
    (xs : Fin wList.length → Fin d → ZMod 2)
    (heq : natToAltMat d (xorList basisS mf 0) =
      natToAltMat d r0 + ∑ i : Fin wList.length, wedgeMat (natToVec d wList[i.val]) (xs i)) :
    ∀ dj ∈ qtrapDual, parityNat r1 (dj &&& mf) false = false := by
  have hw_kill : ∀ (M : Nat),
      isPackedAltMat d M = true →
      wList.all (checkMatMulVecZero d M) = true →
      altInnerZ2 (natToAltMat d M) (∑ i : Fin wList.length, wedgeMat (natToVec d wList[i.val]) (xs i)) = 0 := by
    intro M hMalt hwAll
    rw [altInnerZ2_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hw_ok := List.all_eq_true.mp hwAll wList[i.val] (List.getElem_mem i.isLt)
    exact altInnerZ2_wedge_eq_zero_of_mulVec_zero
      (isAltMat_of_isPackedAltMat hMalt) (mulVec_eq_zero_of_checkMatMulVecZero hw_ok) (xs i)
  cases wit with
  | incons M =>
      simp only [checkResidueWit, Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨hMalt, hB⟩, hW⟩, hR⟩
      have hLHS : altInnerZ2 (natToAltMat d M) (natToAltMat d (xorList basisS mf 0)) = 0 := by
        rw [natToAltMat_xorList, altInnerZ2_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [altInnerZ2_smul]
        have hBj := List.all_eq_true.mp hB basisS[j.val] (List.getElem_mem j.isLt)
        simp only [Bool.not_eq_true'] at hBj
        have hAI := altInner_z2 (d := d) M basisS[j.val]
        rw [hBj] at hAI
        simp only [Bool.false_eq_true, ↓reduceIte] at hAI
        rw [← hAI, mul_zero]
      have hRHS : altInnerZ2 (natToAltMat d M)
          (natToAltMat d r0 + ∑ i : Fin wList.length, wedgeMat (natToVec d wList[i.val]) (xs i)) = 1 := by
        rw [altInnerZ2_add, hw_kill M hMalt hW, add_zero]
        have hAI := altInner_z2 (d := d) M r0
        rw [hR] at hAI; simpa using hAI.symm
      rw [heq] at hLHS; rw [hRHS] at hLHS; exact absurd hLHS (by decide)
  | dual Ms =>
      simp only [checkResidueWit, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨hlen, hall⟩
      intro dj hdj
      obtain ⟨idx, hidx, hdj_eq⟩ := List.getElem_of_mem hdj
      have hpair_mem : (qtrapDual[idx], Ms[idx]'(by omega)) ∈ qtrapDual.zip Ms := by
        rw [List.mem_iff_getElem]
        exact ⟨idx, by simp [hlen, hidx], by simp⟩
      have hok := List.all_eq_true.mp hall _ hpair_mem
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      rcases hok with ⟨⟨⟨hMalt, hB⟩, hW⟩, hR⟩
      let Mj := Ms[idx]'(by omega)
      have hLHS : altInnerZ2 (natToAltMat d Mj) (natToAltMat d (xorList basisS mf 0)) =
          if parityNat r1 (dj &&& mf) false then (1 : ZMod 2) else 0 := by
        rw [natToAltMat_xorList, altInnerZ2_sum, parityNat_and_eq_dotProduct, dotProduct]
        have hsum_eq : (∑ j : Fin basisS.length,
            if mf.testBit j.val = true then altInnerZ2 (natToAltMat d Mj) (natToAltMat d basisS[j.val]) else 0) =
            ∑ j : Fin r1, natToVec r1 dj j * natToVec r1 mf j := by
          subst hbLen
          refine Finset.sum_congr rfl fun j _ => ?_
          have hpair_B : (j.val, basisS[j.val]) ∈ (List.range basisS.length).zip basisS := by
            rw [List.mem_iff_getElem]
            exact ⟨j.val, by simp [j.isLt], by simp⟩
          have hBj := List.all_eq_true.mp hB _ hpair_B
          simp only [beq_iff_eq] at hBj
          have hAI := altInner_z2 (d := d) Mj basisS[j.val]
          rw [hBj, hdj_eq] at hAI
          rw [← hAI]
          unfold natToVec
          cases dj.testBit j.val <;> cases mf.testBit j.val <;> decide
        rw [← hsum_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [altInnerZ2_smul]
        split_ifs <;> simp
      have hRHS : altInnerZ2 (natToAltMat d Mj)
          (natToAltMat d r0 + ∑ i : Fin wList.length, wedgeMat (natToVec d wList[i.val]) (xs i)) = 0 := by
        rw [altInnerZ2_add, hw_kill Mj hMalt hW, add_zero]
        have hAI := altInner_z2 (d := d) Mj r0
        rw [hR] at hAI; simpa using hAI.symm
      rw [heq, hRHS] at hLHS
      cases hp : parityNat r1 (dj &&& mf) false
      · rfl
      · rw [hp] at hLHS; exact absurd hLHS (by decide)

/-- Witness proving `Sdiff ≠ wedgeMat m a + wedgeMat b c` (for Cubic Branch 1 `qB = q2`). -/
inductive Rank4MWit where
  | pf6 (hx : Nat)
  | pf4ker (q v : Nat)

def checkRank4MWit (d Sdiff m : Nat) : Rank4MWit → Bool
  | .pf6 hx => hexValid d hx && pf6Packed Sdiff hx
  | .pf4ker q v =>
      quadValid d q && pf4Packed Sdiff q && v < (1 <<< d) &&
      checkMatMulVecZero d Sdiff v && parityNat d (m &&& v) false

private theorem wedgeMat_mulVec {d : ℕ} (a b v : Fin d → ZMod 2) :
    wedgeMat a b *ᵥ v = dotProduct b v • a + dotProduct a v • b := by
  ext i
  simp only [Matrix.mulVec, dotProduct, wedgeMat, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem no_rank4_with_m_of_pf_or_ker {d Sdiff m : ℕ}
    (hS : IsAltMat (natToAltMat d Sdiff))
    {wit : Rank4MWit} (hchk : checkRank4MWit d Sdiff m wit = true)
    (a b c : Fin d → ZMod 2) :
    natToAltMat d Sdiff ≠ wedgeMat (natToVec d m) a + wedgeMat b c := by
  intro heq
  cases wit with
  | pf6 hx =>
      simp only [checkRank4MWit, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hhv, hpfv⟩
      have hpf := pf6Packed_z2 (d := d) (S := Sdiff) hhv
      rw [hpfv] at hpf; simp only [↓reduceIte] at hpf
      have h6 := six_le_finrank_colSpace_of_pfaff6_ne_zero hS (by rw [← hpf]; decide)
      have hrk4 : HasAltRankLe 4 (natToAltMat d Sdiff) := by
        rw [heq]; exact hasAltRankLe_add (hasAltRankLe_wedgeMat _ _) (hasAltRankLe_wedgeMat _ _)
      unfold HasAltRankLe at hrk4; omega
  | pf4ker q v =>
      simp only [checkRank4MWit, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨hqv, hpf4⟩, _⟩, hker⟩, hmv⟩
      have hMv : natToAltMat d Sdiff *ᵥ natToVec d v = 0 :=
        mulVec_eq_zero_of_checkMatMulVecZero hker
      have hdot1 : dotProduct (natToVec d m) (natToVec d v) = 1 := by
        rw [← parityNat_and_eq_dotProduct, hmv]; rfl
      rw [heq, Matrix.add_mulVec, wedgeMat_mulVec, wedgeMat_mulVec, hdot1, one_smul] at hMv
      have ha_eq : a = dotProduct a (natToVec d v) • natToVec d m +
          dotProduct c (natToVec d v) • b + dotProduct b (natToVec d v) • c := by
        funext i
        have hi := congrFun hMv i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        have h2 := MulMCFiniteLadder.z2_add_self (dotProduct a (natToVec d v) * natToVec d m i +
          dotProduct c (natToVec d v) * b i + dotProduct b (natToVec d v) * c i)
        calc a i = (dotProduct a (natToVec d v) * natToVec d m i + a i +
              (dotProduct c (natToVec d v) * b i + dotProduct b (natToVec d v) * c i)) +
              (dotProduct a (natToVec d v) * natToVec d m i +
               dotProduct c (natToVec d v) * b i + dotProduct b (natToVec d v) * c i) := by
                calc a i = a i + 0 := (add_zero _).symm
                  _ = a i + ((dotProduct a (natToVec d v) * natToVec d m i +
                      dotProduct c (natToVec d v) * b i + dotProduct b (natToVec d v) * c i) +
                      (dotProduct a (natToVec d v) * natToVec d m i +
                       dotProduct c (natToVec d v) * b i + dotProduct b (natToVec d v) * c i)) := by rw [← h2]
                  _ = _ := by ring
          _ = 0 + _ := by rw [hi]
          _ = _ := by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add]
      have hsingle : natToAltMat d Sdiff =
          wedgeMat (b + dotProduct b (natToVec d v) • natToVec d m)
                   (c + dotProduct c (natToVec d v) • natToVec d m) := by
        rw [heq, ha_eq]
        ext i j
        simp only [Matrix.add_apply, wedgeMat, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h2 : (2 : ZMod 2) = 0 := by decide
        ring_nf; simp [h2]
      have hrk2 : HasAltRankLe 2 (natToAltMat d Sdiff) :=
        hsingle ▸ hasAltRankLe_wedgeMat _ _
      have hpf := pf4Packed_z2 (d := d) (S := Sdiff) hqv
      rw [hpf4] at hpf; simp only [↓reduceIte] at hpf
      have h4 := four_le_finrank_colSpace_of_pfaff4_ne_zero hS (by rw [← hpf]; decide)
      unfold HasAltRankLe at hrk2; omega

/-- Witness proving `Sdiff ≠ wedgeMat l1 w` for any `l1` with `deg_3(l1 * q2) ≠ 0` (Cubic Branch 2a). -/
inductive Rk2Deg3Wit where
  | pf4 (q : Nat)
  | rk2ker (a b : Nat)

def checkDeg3QLZero (d S2 v : Nat) : Bool :=
  allTriplesBound d fun a b c => !parityNat d (d3RowPacked S2 (a ||| (b <<< 4) ||| (c <<< 8)) &&& v) false

def checkMatNonzero (d S : Nat) : Bool :=
  (List.range d).any fun i => (List.range d).any fun j => matBit S i j

def checkRk2Deg3Wit (d Sdiff S2 : Nat) : Rk2Deg3Wit → Bool
  | .pf4 q => quadValid d q && pf4Packed Sdiff q
  | .rk2ker a b =>
      a < (1 <<< d) && b < (1 <<< d) && checkMatNonzero d Sdiff &&
      Sdiff == wedgePacked d a b &&
      checkDeg3QLZero d S2 a && checkDeg3QLZero d S2 b

private theorem allTriplesBound_sound (d : ℕ) (f : Nat → Nat → Nat → Bool)
    (h : allTriplesBound d f = true) :
    ∀ a b c : ℕ, a < b → b < c → c < d → f a b c = true := by
  have hC : ∀ a b n, allTriplesGoC a b f n = true → ∀ kc < n, f a b (b + 1 + kc) = true := by
    intro a b n
    induction n with
    | zero => intro _ kc hkc; omega
    | succ n ih =>
        intro hgo kc hkc
        simp only [allTriplesGoC, Bool.and_eq_true] at hgo
        by_cases hkn : kc = n
        · subst hkn; exact hgo.1
        · exact ih hgo.2 kc (by omega)
  have hB : ∀ a n, allTriplesGoB d a f n = true →
      ∀ kb < n, ∀ c < d, a + 1 + kb < c → f a (a + 1 + kb) c = true := by
    intro a n
    induction n with
    | zero => intro _ kb hkb; omega
    | succ n ih =>
        intro hgo kb hkb c hc hbc
        simp only [allTriplesGoB, Bool.and_eq_true] at hgo
        by_cases hkn : kb = n
        · subst hkn
          have h := hC a (a + 1 + kb) (d - (a + 1 + kb + 1)) hgo.1 (c - (a + 1 + kb + 1)) (by omega)
          rwa [show a + 1 + kb + 1 + (c - (a + 1 + kb + 1)) = c by omega] at h
        · exact ih hgo.2 kb (by omega) c hc hbc
  have hA : ∀ n, allTriplesGoA d f n = true →
      ∀ a < n, ∀ b c, a < b → b < c → c < d → f a b c = true := by
    intro n
    induction n with
    | zero => intro _ a ha; omega
    | succ n ih =>
        intro hgo a ha b c hab hbc hcd
        simp only [allTriplesGoA, Bool.and_eq_true] at hgo
        by_cases han : a = n
        · subst han
          have h := hB a (d - (a + 1)) hgo.1 (b - (a + 1)) (by omega) c hcd (by omega)
          rwa [show a + 1 + (b - (a + 1)) = b by omega] at h
        · exact ih hgo.2 a (by omega) b c hab hbc hcd
  intro a b c hab hbc hcd
  exact hA d h a (by omega) b c hab hbc hcd

private theorem exists_dual_vec_not_mem_span2 {d : ℕ} {a b u : Fin d → ZMod 2}
    (hu : u ∉ Submodule.span (ZMod 2) ({a, b} : Set (Fin d → ZMod 2))) :
    ∃ v : Fin d → ZMod 2, dotProduct a v = 0 ∧ dotProduct b v = 0 ∧ dotProduct u v = 1 := by
  let S : Submodule (ZMod 2) (Fin d → ZMod 2) := Submodule.span (ZMod 2) {a, b}
  have hne : S.mkQ u ≠ 0 := by
    intro h0; exact hu ((Submodule.Quotient.mk_eq_zero S).mp h0)
  let B := Module.Basis.ofVectorSpace (ZMod 2) ((Fin d → ZMod 2) ⧸ S)
  have hrepr_ne : B.repr (S.mkQ u) ≠ 0 := fun h0 => hne (B.repr.injective (h0.trans (map_zero _).symm))
  have hex_i : ∃ i, B.repr (S.mkQ u) i ≠ 0 := by
    by_contra hall; push Not at hall; exact hrepr_ne (Finsupp.ext hall)
  rcases hex_i with ⟨i, hi⟩
  let ψ : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (B.coord i).comp S.mkQ
  let v : Fin d → ZMod 2 := fun j => ψ (Pi.single j 1)
  have hdot : ∀ w : Fin d → ZMod 2, dotProduct w v = ψ w := by
    intro w
    have hw : w = ∑ j : Fin d, w j • Pi.single j (1 : ZMod 2) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw, map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, v]
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [hdot]; change (B.coord i) (Submodule.Quotient.mk a) = 0
    rw [(Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span (by simp)), map_zero]
  · rw [hdot]; change (B.coord i) (Submodule.Quotient.mk b) = 0
    rw [(Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span (by simp)), map_zero]
  · rw [hdot]
    rcases z2_eq_zero_or_one (ψ u) with h0 | h1
    · exact absurd h0 hi
    · exact h1

theorem checkDeg3QLZero_sound {d S2 v : ℕ} (hd : d ≤ 16)
    (hchk : checkDeg3QLZero d S2 v = true) :
    ∀ a b c : Fin d, a.val < b.val → b.val < c.val →
      anfCoeffAt ({a, b, c} : Finset (Fin d)) (quadFunOfAlt (natToAltMat d S2) * linForm (natToVec d v)) = 0 := by
  intro a b c hab hbc
  have h15 : (15 : ℕ) = 2 ^ 4 - 1 := by decide
  have ha16 : a.val < 16 := by omega
  have hb16 : b.val < 16 := by omega
  have hc16 : c.val < 16 := by omega
  have hlt_pow : ∀ x k, x < 16 → 4 ≤ k → x.testBit k = false := fun x k hx hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (by change 2 ^ 4 ≤ 2 ^ k; exact Nat.pow_le_pow_right (by omega) hk))
  have hu : ((a.val ||| (b.val <<< 4) ||| (c.val <<< 8)) &&& 15) = a.val ∧
      (((a.val ||| (b.val <<< 4) ||| (c.val <<< 8)) >>> 4) &&& 15) = b.val ∧
      (((a.val ||| (b.val <<< 4) ||| (c.val <<< 8)) >>> 8) &&& 15) = c.val := by
    refine ⟨?_, ?_, ?_⟩
    · apply Nat.eq_of_testBit_eq; intro k
      simp only [h15, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases hk : k < 4
      · simp [hk, show ¬ (4 ≤ k) by omega, show ¬ (8 ≤ k) by omega]
      · simp [hk, hlt_pow a.val k ha16 (by omega)]
    · apply Nat.eq_of_testBit_eq; intro k
      simp only [h15, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases hk : k < 4
      · simp [hk, hlt_pow a.val (4 + k) ha16 (by omega), show ¬ (8 ≤ 4 + k) by omega]
      · simp [hk, hlt_pow b.val k hb16 (by omega)]
    · apply Nat.eq_of_testBit_eq; intro k
      simp only [h15, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases hk : k < 4
      · simp [hk, hlt_pow a.val (8 + k) ha16 (by omega), show 4 ≤ 8 + k by omega,
          show 8 + k - 4 = 4 + k by omega, hlt_pow b.val (4 + k) hb16 (by omega)]
      · simp [hk, hlt_pow c.val k hc16 (by omega)]
  have htri_ok : tripleOrdered d (a.val ||| (b.val <<< 4) ||| (c.val <<< 8)) = true := by
    unfold tripleOrdered; simp [hu.1, hu.2.1, hu.2.2, hab, hbc, c.isLt]
  have hpar := allTriplesBound_sound d _ hchk a.val b.val c.val hab hbc c.isLt
  simp only [Bool.not_eq_true'] at hpar
  have hdp := d3RowPacked_dotProduct (d := d) (S := S2) htri_ok (natToVec d v)
  rw [← parityNat_and_eq_dotProduct, hpar] at hdp
  simp only [Bool.false_eq_true, ↓reduceIte, hu.1, hu.2.1, hu.2.2] at hdp
  exact hdp.symm

theorem no_rk2_with_deg3_nz_of_pf4_or_rk2ker {d Sdiff S2 : ℕ} (hd : d ≤ 16)
    (hS : IsAltMat (natToAltMat d Sdiff))
    {wit : Rk2Deg3Wit} (hchk : checkRk2Deg3Wit d Sdiff S2 wit = true)
    {l1 w : Fin d → ZMod 2}
    (hdeg3 : ∃ a b c : Fin d, a.val < b.val ∧ b.val < c.val ∧
      anfCoeffAt ({a, b, c} : Finset (Fin d)) (quadFunOfAlt (natToAltMat d S2) * linForm l1) ≠ 0) :
    natToAltMat d Sdiff ≠ wedgeMat l1 w := by
  intro heq
  cases wit with
  | pf4 q =>
      simp only [checkRk2Deg3Wit, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hqv, hpfv⟩
      have hpf := pf4Packed_z2 (d := d) (S := Sdiff) hqv
      rw [hpfv] at hpf; simp only [↓reduceIte] at hpf
      have h4 := four_le_finrank_colSpace_of_pfaff4_ne_zero hS (by rw [← hpf]; decide)
      have hrk2 : HasAltRankLe 2 (natToAltMat d Sdiff) := heq ▸ hasAltRankLe_wedgeMat l1 w
      unfold HasAltRankLe at hrk2; omega
  | rk2ker a b =>
      simp only [checkRk2Deg3Wit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        Nat.shiftLeft_eq, Nat.one_mul] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨ha, hb⟩, hnz⟩, hw_eq⟩, hza⟩, hzb⟩
      have hmat : wedgeMat l1 w = wedgeMat (natToVec d a) (natToVec d b) := by
        rw [← heq, hw_eq, natToAltMat_wedgePacked hd ha hb]
      have hl1_mem : l1 ∈ Submodule.span (ZMod 2) ({natToVec d a, natToVec d b} : Set (Fin d → ZMod 2)) := by
        by_contra hnot
        obtain ⟨v, hva, hvb, hvu⟩ := exists_dual_vec_not_mem_span2 hnot
        have hmv : wedgeMat l1 w *ᵥ v = 0 := by
          rw [hmat, wedgeMat_mulVec, hva, hvb, zero_smul, zero_smul, add_zero]
        rw [wedgeMat_mulVec, hvu, one_smul] at hmv
        have hw_col : w = dotProduct w v • l1 := by
          funext i; have hi := congrFun hmv i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
          have := MulMCFiniteLadder.z2_add_self (dotProduct w v * l1 i)
          calc w i = (dotProduct w v * l1 i + w i) + dotProduct w v * l1 i := by
                rw [add_comm (dotProduct w v * l1 i), add_assoc, this, add_zero]
            _ = _ := by simp only [hi, zero_add, Pi.smul_apply, smul_eq_mul]
        have hzero : natToAltMat d Sdiff = 0 := by
          rw [heq, hw_col]
          ext i j; simp only [wedgeMat, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.zero_apply]
          have := MulMCFiniteLadder.z2_add_self (dotProduct w v * (l1 i * l1 j))
          calc l1 i * (dotProduct w v * l1 j) + l1 j * (dotProduct w v * l1 i)
              = dotProduct w v * (l1 i * l1 j) + dotProduct w v * (l1 i * l1 j) := by ring
            _ = 0 := this
        unfold checkMatNonzero at hnz
        simp only [List.any_eq_true, List.mem_range] at hnz
        rcases hnz with ⟨i, hi, j, hj, hmb⟩
        have hij := congrFun (congrFun hzero ⟨i, hi⟩) ⟨j, hj⟩
        simp only [natToAltMat, Matrix.of_apply, Matrix.zero_apply, hmb, ↓reduceIte] at hij
        exact absurd hij (by decide)
      rw [Submodule.mem_span_pair] at hl1_mem
      rcases hl1_mem with ⟨r1, r2, rfl⟩
      rcases hdeg3 with ⟨x, y, z, hxy, hyz, hne⟩
      apply hne
      have hlin : linForm (r1 • natToVec d a + r2 • natToVec d b) =
          r1 • linForm (natToVec d a) + r2 • linForm (natToVec d b) := by
        funext t; simp [linForm, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hlin, mul_add, map_add]
      have hsm : ∀ (r : ZMod 2) (f g : F2Fun d),
          anfCoeffAt ({x, y, z} : Finset (Fin d)) (f * (r • g)) =
            r * anfCoeffAt ({x, y, z} : Finset (Fin d)) (f * g) := by
        intro r f g
        rcases z2_eq_zero_or_one r with rfl | rfl
        · simp [map_zero]
        · simp
      rw [hsm, hsm, checkDeg3QLZero_sound hd hza x y z hxy hyz,
          checkDeg3QLZero_sound hd hzb x y z hxy hyz, mul_zero, mul_zero, add_zero]

/-- **Rank-2 Annihilator Factorization Lemma:**
If `f, y ∈ Poly_2(d)`, `f * y = 0`, `altMat y = wedgeMat α β`, and `altMat f` has a nonzero
`4×4` Pfaffian (so `rk(altMat f) ≥ 4`), then `y` MUST factor as `(α + cα) * (β + cβ)`. -/
theorem rank2_annihilator_factors_of_rk_ge_4 {d : ℕ}
    {f y : F2Fun d} (hf : f ∈ polySubspace d 2) (hy : y ∈ polySubspace d 2)
    (hzero : f * y = 0)
    {α β : Fin d → ZMod 2} (hyAlt : altMat y = wedgeMat α β)
    (hpf4 : ∃ a b c e : Fin d, pfaff4 (altMat f) a b c e ≠ 0) :
    ∃ cα cβ : ZMod 2, y = (linForm α + constFun cα) * (linForm β + constFun cβ) := by
  have hnot_rk2 : ¬ HasAltRankLe 2 (altMat f) := by
    intro hrk2
    rcases hpf4 with ⟨a, b, c, e, hne⟩
    have h4 := four_le_finrank_colSpace_of_pfaff4_ne_zero (altMat_isAltMat f) hne
    unfold HasAltRankLe at hrk2; omega
  obtain ⟨ay, hay, hy_rep⟩ := eq_quadFunOfAlt_add_affine hy
  rw [hyAlt] at hy_rep
  have hy_lin_prod : quadFunOfAlt (wedgeMat α β) = linForm α * linForm β + linForm (hadamardVec α β) := by
    rw [linForm_mul_linForm_eq, add_assoc, f2fun_add_self, add_zero]
  obtain ⟨c, l, hl_eq⟩ := affineSubspace_eq_const_add_linForm
    (Submodule.add_mem _ (linForm_mem_affineSubspace (hadamardVec α β)) hay)
  have hy_form : y = linForm α * linForm β + linForm l + constFun c := by
    rw [hy_rep, hy_lin_prod, add_assoc, hl_eq]; ring
  have hl_mem : l ∈ Submodule.span (ZMod 2) ({α, β} : Set (Fin d → ZMod 2)) := by
    by_contra hl_not
    obtain ⟨v, hvα, hvβ, hvl⟩ := exists_dual_vec_not_mem_span2 hl_not
    let shift : (Fin d → Bool) → (Fin d → Bool) := fun x i => xor (x i) (z2ToBool (v i))
    have hshift_lin : ∀ (w : Fin d → ZMod 2) (x : Fin d → Bool),
        linForm w (shift x) = linForm w x + dotProduct w v := by
      intro w x
      simp only [linForm, dotProduct, shift, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hxb : ∀ (b : Bool) (c : ZMod 2), boolToZ2 (xor b (z2ToBool c)) = boolToZ2 b + c := by
        intro b c; cases b <;> rcases z2_eq_zero_or_one c with rfl | rfl <;> decide
      rw [hxb, mul_add]
    have hy_shift : ∀ x : Fin d → Bool, y (shift x) = y x + 1 := by
      intro x
      simp only [hy_form, Pi.add_apply, Pi.mul_apply, constFun, hshift_lin, hvα, hvβ, hvl, add_zero]
      ring
    let Δf : F2Fun d := fun x => f x + f (shift x)
    have hf_eq_prod : f = (y + constFun 1) * Δf := by
      funext x
      simp only [Pi.mul_apply, Pi.add_apply, constFun, Δf]
      have h0x := congrFun hzero x
      have h0s := congrFun hzero (shift x)
      simp only [Pi.mul_apply, Pi.zero_apply] at h0x h0s
      rcases z2_eq_zero_or_one (y x) with hy0 | hy1
      · have hys : y (shift x) = 1 := by rw [hy_shift x, hy0]; decide
        rw [hys, mul_one] at h0s
        rw [hy0, h0s]; ring
      · rw [hy1, mul_one] at h0x
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [hy1, h0x, h11, zero_mul]
    have hΔf_aff : Δf ∈ affineSubspace d := by
      obtain ⟨af, haf, hf_rep⟩ := eq_quadFunOfAlt_add_affine hf
      obtain ⟨cf, lf, hlf⟩ := affineSubspace_eq_const_add_linForm haf
      have hΔ_quad : ∀ (S : Matrix (Fin d) (Fin d) (ZMod 2)), IsAltMat S →
          (fun x => quadFunOfAlt S x + quadFunOfAlt S (shift x)) =
            linForm (S *ᵥ v) + constFun (quadFunOfAlt S (fun i => z2ToBool (v i))) := by
        intro S hS
        funext x
        have hqeval : ∀ (z : Fin d → Bool),
            quadFunOfAlt S z = ∑ i : Fin d, ∑ j : Fin d, if i.val < j.val then S i j * (boolToZ2 (z i) * boolToZ2 (z j)) else 0 := by
          intro z
          simp only [quadFunOfAlt, Finset.sum_apply]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hij
          · simp [Pi.smul_apply, smul_eq_mul, monomialEvalZ2_pair (Fin.ne_of_lt hij)]
          · simp
        simp only [Pi.add_apply, constFun, linForm, Matrix.mulVec, dotProduct, hqeval]
        have hxb : ∀ (b : Bool) (c : ZMod 2), boolToZ2 (xor b (z2ToBool c)) = boolToZ2 b + c := by
          intro b c; cases b <;> rcases z2_eq_zero_or_one c with rfl | rfl <;> decide
        simp only [shift, hxb, boolToZ2_z2ToBool]
        have hstep : (∑ i : Fin d, ∑ j : Fin d, if i.val < j.val then S i j * (boolToZ2 (x i) * boolToZ2 (x j)) else 0) +
            (∑ i : Fin d, ∑ j : Fin d, if i.val < j.val then S i j * ((boolToZ2 (x i) + v i) * (boolToZ2 (x j) + v j)) else 0) =
            (∑ i : Fin d, ∑ j : Fin d, if i.val < j.val then S i j * (boolToZ2 (x i) * v j + v i * boolToZ2 (x j)) else 0) +
            (∑ i : Fin d, ∑ j : Fin d, if i.val < j.val then S i j * (v i * v j) else 0) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs
          · have h2 := MulMCFiniteLadder.z2_add_self (S i j * (boolToZ2 (x i) * boolToZ2 (x j)))
            calc S i j * (boolToZ2 (x i) * boolToZ2 (x j)) + S i j * ((boolToZ2 (x i) + v i) * (boolToZ2 (x j) + v j))
                = (S i j * (boolToZ2 (x i) * boolToZ2 (x j)) + S i j * (boolToZ2 (x i) * boolToZ2 (x j))) +
                  (S i j * (boolToZ2 (x i) * v j + v i * boolToZ2 (x j)) + S i j * (v i * v j)) := by ring
              _ = _ := by rw [h2, zero_add]
          · simp
        rw [hstep]
        congr 1
        have hsym : (∑ i : Fin d, ∑ j : Fin d, if i.val < j.val then S i j * (boolToZ2 (x i) * v j + v i * boolToZ2 (x j)) else 0) =
            ∑ i : Fin d, ∑ j : Fin d, S i j * v j * boolToZ2 (x i) := by
          have h1 : (∑ i : Fin d, ∑ j : Fin d, if i.val < j.val then S i j * (boolToZ2 (x i) * v j + v i * boolToZ2 (x j)) else 0) =
              (∑ i : Fin d, ∑ j : Fin d, if i.val < j.val then S i j * v j * boolToZ2 (x i) else 0) +
              (∑ i : Fin d, ∑ j : Fin d, if i.val < j.val then S i j * v i * boolToZ2 (x j) else 0) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
          rw [h1]
          have h2 : (∑ i : Fin d, ∑ j : Fin d, if i.val < j.val then S i j * v i * boolToZ2 (x j) else 0) =
              ∑ i : Fin d, ∑ j : Fin d, if j.val < i.val then S i j * v j * boolToZ2 (x i) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            split_ifs
            · rw [hS.2 j i]
            · rfl
          rw [h2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hlt : i.val < j.val
          · have hgt : ¬ j.val < i.val := by omega
            simp [hlt, hgt]
          · by_cases hgt : j.val < i.val
            · simp [hlt, hgt]
            · have heq_ij : i = j := Fin.ext (by omega)
              subst heq_ij; simp [hS.1 i]
        rw [hsym]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
      have hΔ_eq : Δf = linForm (altMat f *ᵥ v) +
          constFun (quadFunOfAlt (altMat f) (fun i => z2ToBool (v i)) + dotProduct lf v) := by
        have hq := hΔ_quad (altMat f) (altMat_isAltMat f)
        funext x
        have hqx := congrFun hq x
        change f x + f (shift x) = _
        have hfx : f x = quadFunOfAlt (altMat f) x + (cf + linForm lf x) := by
          have := congrFun hf_rep x; rw [hlf] at this; exact this
        have hfs : f (shift x) = quadFunOfAlt (altMat f) (shift x) + (cf + (linForm lf x + dotProduct lf v)) := by
          have := congrFun hf_rep (shift x); rw [hlf] at this
          simpa only [Pi.add_apply, constFun, hshift_lin] using this
        rw [hfx, hfs]
        have hcf := MulMCFiniteLadder.z2_add_self cf
        have hlf2 := MulMCFiniteLadder.z2_add_self (linForm lf x)
        calc quadFunOfAlt (altMat f) x + (cf + linForm lf x) +
              (quadFunOfAlt (altMat f) (shift x) + (cf + (linForm lf x + dotProduct lf v)))
            = (quadFunOfAlt (altMat f) x + quadFunOfAlt (altMat f) (shift x)) +
              (cf + cf) + (linForm lf x + linForm lf x) + dotProduct lf v := by ring
          _ = (quadFunOfAlt (altMat f) x + quadFunOfAlt (altMat f) (shift x)) + dotProduct lf v := by
                rw [hcf, hlf2, add_zero, add_zero]
          _ = _ := by rw [hqx]; simp only [Pi.add_apply, constFun]; ring
      rw [hΔ_eq]
      exact Submodule.add_mem _ (linForm_mem_affineSubspace _) (constFun_mem_affineSubspace _)
    obtain ⟨cw, w, hΔf_eq⟩ := affineSubspace_eq_const_add_linForm hΔf_aff
    have hw_mem : w ∈ Submodule.span (ZMod 2) ({α, β} : Set (Fin d → ZMod 2)) := by
      by_contra hw_not
      -- If `w ∉ span{α, β}`, we either have `α, β` dependent (contradicting `hnot_rk2`) or `α, β, w` independent!
      by_cases hab_dep : wedgeMat α β = 0
      · -- `y` is affine, so `f = (y + 1) * Δf` is product of two affine functions -> rank ≤ 2!
        have hy_aff : y + constFun 1 ∈ affineSubspace d := by
          rw [hy_rep, hab_dep, quadFunOfAlt_zero, zero_add]
          exact Submodule.add_mem _ hay (constFun_mem_affineSubspace 1)
        exact hnot_rk2 (hf_eq_prod ▸ hasAltRankLe_aff_mul_aff hy_aff hΔf_aff)
      · -- `α, β` are independent (`wedgeMat α β ≠ 0`), and `w ∉ span{α, β}` -> `∃ a b c` with `deg3 ≠ 0`!
        have hdeg3_ord : ∀ a b c : Fin d, a.val < b.val → b.val < c.val →
            wedgeMat α β b c * w a + wedgeMat α β a c * w b + wedgeMat α β a b * w c = 0 := by
          intro a b c hab hbc
          have hab' : a ≠ b := Fin.ne_of_lt hab
          have hac' : a ≠ c := Fin.ne_of_lt (lt_trans hab hbc)
          have hbc' : b ≠ c := Fin.ne_of_lt hbc
          have hcard3 : 2 < ({a, b, c} : Finset (Fin d)).card := by
            rw [Finset.card_insert_of_notMem (by simp [hab', hac']),
                Finset.card_insert_of_notMem (by simp [hbc']), Finset.card_singleton]; omega
          have hf3 : anfCoeffAt ({a, b, c} : Finset (Fin d)) f = 0 :=
            anfCoeffAt_eq_zero_of_mem_polySubspace hcard3 hf
          have hf_split : f = quadFunOfAlt (wedgeMat α β) * linForm w +
              (quadFunOfAlt (wedgeMat α β) * constFun cw + (ay + constFun 1) * Δf) := by
            rw [hf_eq_prod, hy_rep, hΔf_eq]; ring
          have hremP2 : quadFunOfAlt (wedgeMat α β) * constFun cw + (ay + constFun 1) * Δf ∈ polySubspace d 2 := by
            refine Submodule.add_mem _ ?_ ?_
            · have hq : quadFunOfAlt (wedgeMat α β) * constFun cw = cw • quadFunOfAlt (wedgeMat α β) := by
                funext x; simp [constFun, mul_comm]
              rw [hq]; exact Submodule.smul_mem _ _ (quadFunOfAlt_mem_polySubspace _)
            · have h1 : ay + constFun 1 ∈ polySubspace d 1 := by
                rw [polySubspace_one_eq_affineSubspace]; exact Submodule.add_mem _ hay (constFun_mem_affineSubspace _)
              have h2 : Δf ∈ polySubspace d 1 := by
                rw [polySubspace_one_eq_affineSubspace]; exact hΔf_aff
              exact polySubspace_mul_mem h1 h2
          have hrem3 : anfCoeffAt ({a, b, c} : Finset (Fin d))
              (quadFunOfAlt (wedgeMat α β) * constFun cw + (ay + constFun 1) * Δf) = 0 :=
            anfCoeffAt_eq_zero_of_mem_polySubspace hcard3 hremP2
          rw [hf_split, map_add, hrem3, add_zero,
              anfCoeffAt_quad_mul_lin_deg3 (wedgeMat α β) w hab hbc] at hf3
          linear_combination hf3
        have hdeg3_zero : ∀ a b c : Fin d, a ≠ b → a ≠ c → b ≠ c →
            wedgeMat α β b c * w a + wedgeMat α β a c * w b + wedgeMat α β a b * w c = 0 := by
          intro a b c hab hac hbc
          have hsym : ∀ u v : Fin d, wedgeMat α β u v = wedgeMat α β v u := fun u v => by
            simp only [wedgeMat, Matrix.of_apply]; ring
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h1 | h1 <;>
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hac) with h2 | h2 <;>
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hbc) with h3 | h3
          · exact hdeg3_ord a b c h1 h3
          · have h := hdeg3_ord a c b h2 h3; rw [hsym c b] at h; linear_combination h
          · omega
          · have h := hdeg3_ord c a b h2 h1; rw [hsym c b, hsym c a] at h; linear_combination h
          · have h := hdeg3_ord b a c h1 h2; rw [hsym b a] at h; linear_combination h
          · omega
          · have h := hdeg3_ord b c a h3 h2; rw [hsym b a, hsym c a] at h; linear_combination h
          · have h := hdeg3_ord c b a h3 h1; rw [hsym c a, hsym c b, hsym b a] at h; linear_combination h
        -- Pick `a, b` with `wedgeMat α β a b = 1` (since `wedgeMat α β ≠ 0`)!
        have hex_ab : ∃ a b : Fin d, wedgeMat α β a b = 1 := by
          by_contra hnone; push Not at hnone
          apply hab_dep; ext i j
          rcases z2_eq_zero_or_one (wedgeMat α β i j) with h0 | h1
          · exact h0
          · exact absurd h1 (hnone i j)
        rcases hex_ab with ⟨a, b, hab1⟩
        have hab_ne : a ≠ b := by
          intro h; subst h; simp [wedgeMat, MulMCFiniteLadder.z2_add_self] at hab1
        -- For every `c`, `w c = wedgeMat α β b c * w a + wedgeMat α β a c * w b`!
        -- Notice `c ↦ wedgeMat α β b c` is `α b • β + β b • α ∈ span{α, β}`!
        have hw_comb : ∀ c : Fin d, w c = wedgeMat α β b c * w a + wedgeMat α β a c * w b := by
          intro c
          by_cases hca : c = a
          · subst hca
            have hba : wedgeMat α β b c = 1 := by
              rw [← hab1]; simp only [wedgeMat, Matrix.of_apply]; ring
            have haa : wedgeMat α β c c = 0 := by simp [wedgeMat, MulMCFiniteLadder.z2_add_self]
            rw [hba, haa]; ring
          · by_cases hcb : c = b
            · subst hcb
              have hbb : wedgeMat α β c c = 0 := by simp [wedgeMat, MulMCFiniteLadder.z2_add_self]
              rw [hbb, hab1]; ring
            · have h3 := hdeg3_zero a b c hab_ne (Ne.symm hca) (Ne.symm hcb)
              rw [hab1, one_mul] at h3
              have h2 := MulMCFiniteLadder.z2_add_self (wedgeMat α β b c * w a + wedgeMat α β a c * w b)
              calc w c = (wedgeMat α β b c * w a + wedgeMat α β a c * w b + w c) +
                    (wedgeMat α β b c * w a + wedgeMat α β a c * w b) := by
                      rw [add_comm _ (w c), add_assoc, h2, add_zero]
                _ = _ := by rw [h3, zero_add]
        apply hw_not
        rw [Submodule.mem_span_pair]
        refine ⟨β b * w a + β a * w b, α b * w a + α a * w b, ?_⟩
        funext c
        rw [hw_comb c]
        simp only [wedgeMat, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    -- Now `w ∈ span{α, β}`: show `HasAltRankLe 2 (altMat f)`!
    rw [Submodule.mem_span_pair] at hw_mem
    rcases hw_mem with ⟨r1, r2, rfl⟩
    have hf_alt : altMat f = (r1 + r2 + cw) • wedgeMat α β + wedgeMat l (r1 • α + r2 • β) := by
      have hf_exp : f = (linForm α * linForm β + linForm l + constFun (c + 1)) *
          (constFun cw + linForm (r1 • α + r2 • β)) := by
        rw [hf_eq_prod, hy_form, hΔf_eq]; funext x; simp only [Pi.mul_apply, Pi.add_apply, constFun]; ring
      have hlin_comb : linForm (r1 • α + r2 • β) = r1 • linForm α + r2 • linForm β := by
        funext x; simp [linForm, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hf_simp : f = (r1 + r2 + cw) • (linForm α * linForm β) +
          linForm l * linForm (r1 • α + r2 • β) +
          (cw • linForm l + (c + 1) • linForm (r1 • α + r2 • β) + constFun ((c + 1) * cw)) := by
        rw [hf_exp]
        funext x
        have hlc := congrFun hlin_comb x
        simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, constFun] at hlc ⊢
        have ha2 : linForm α x * linForm α x = linForm α x := z2_mul_self _
        have hb2 : linForm β x * linForm β x = linForm β x := z2_mul_self _
        calc (linForm α x * linForm β x + linForm l x + (c + 1)) * (cw + linForm (r1 • α + r2 • β) x)
            = linForm α x * linForm β x * (r1 * linForm α x + r2 * linForm β x) +
              cw * (linForm α x * linForm β x) +
              linForm l x * linForm (r1 • α + r2 • β) x +
              (cw * linForm l x + (c + 1) * linForm (r1 • α + r2 • β) x + (c + 1) * cw) := by
                conv_lhs => rw [mul_add, add_mul, add_mul, hlc]
                rw [← hlc]; ring
          _ = (r1 + r2 + cw) * (linForm α x * linForm β x) +
              linForm l x * linForm (r1 • α + r2 • β) x +
              (cw * linForm l x + (c + 1) * linForm (r1 • α + r2 • β) x + (c + 1) * cw) := by
                have h1 : linForm α x * linForm β x * (r1 * linForm α x + r2 * linForm β x) =
                    (r1 + r2) * (linForm α x * linForm β x) := by
                  calc _ = r1 * ((linForm α x * linForm α x) * linForm β x) +
                           r2 * (linForm α x * (linForm β x * linForm β x)) := by ring
                    _ = r1 * (linForm α x * linForm β x) + r2 * (linForm α x * linForm β x) := by rw [ha2, hb2]
                    _ = _ := by ring
                rw [h1]; ring
      rw [hf_simp, altMat_add, altMat_add, altMat_smul, altMat_linForm_mul_linForm,
          altMat_linForm_mul_linForm,
          altMat_eq_zero_of_affine (Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))
            (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
            (constFun_mem_affineSubspace _)), add_zero]
    apply hnot_rk2
    rw [hf_alt]
    rcases z2_eq_zero_or_one r1 with rfl | rfl <;> rcases z2_eq_zero_or_one r2 with rfl | rfl
    · have h0 : (0 : ZMod 2) • α + (0 : ZMod 2) • β = 0 := by simp
      rw [h0]
      have hw0 : wedgeMat l (0 : Fin d → ZMod 2) = 0 := by ext i j; simp [wedgeMat]
      rw [hw0, add_zero]
      have hsm : ((0 + 0 + cw : ZMod 2) • wedgeMat α β) = wedgeMat ((0 + 0 + cw) • α) β := by
        ext i j; simp [wedgeMat]; ring
      rw [hsm]; exact hasAltRankLe_wedgeMat _ _
    · have heq1 : ((0 + 1 + cw : ZMod 2) • wedgeMat α β + wedgeMat l ((0 : ZMod 2) • α + (1 : ZMod 2) • β)) =
          wedgeMat ((0 + 1 + cw) • α + l) β := by
        ext i j; simp [wedgeMat]; ring
      rw [heq1]; exact hasAltRankLe_wedgeMat _ _
    · have heq1 : ((1 + 0 + cw : ZMod 2) • wedgeMat α β + wedgeMat l ((1 : ZMod 2) • α + (0 : ZMod 2) • β)) =
          wedgeMat α ((1 + 0 + cw) • β + l) := by
        ext i j; simp [wedgeMat]; ring
      rw [heq1]; exact hasAltRankLe_wedgeMat _ _
    · have heq1 : ((1 + 1 + cw : ZMod 2) • wedgeMat α β + wedgeMat l ((1 : ZMod 2) • α + (1 : ZMod 2) • β)) =
          wedgeMat (α + β) ((1 + 1 + cw) • β + l) := by
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, wedgeMat, Matrix.of_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
        have h2z : (2 : ZMod 2) = 0 := by decide
        have h4z : (4 : ZMod 2) = 0 := by decide
        ring_nf; simp [h2z, h4z]
      rw [heq1]; exact hasAltRankLe_wedgeMat _ _
  -- Now `l ∈ span{α, β}`!
  rw [Submodule.mem_span_pair] at hl_mem
  rcases hl_mem with ⟨r1, r2, rfl⟩
  have hy_fac : y = (linForm α + constFun r2) * (linForm β + constFun r1) + constFun (c + r1 * r2) := by
    rw [hy_form]
    funext x
    have hlc : linForm (r1 • α + r2 • β) x = r1 * linForm α x + r2 * linForm β x := by
      simp [linForm, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Pi.add_apply, Pi.mul_apply, constFun, hlc]
    have h2z : (2 : ZMod 2) = 0 := by decide
    ring_nf; simp [h2z]
  rcases z2_eq_zero_or_one (c + r1 * r2) with hc0 | hc1
  · rw [hc0] at hy_fac
    have h0 : constFun (d := d) (0 : ZMod 2) = 0 := rfl
    rw [h0, add_zero] at hy_fac
    exact ⟨r2, r1, hy_fac⟩
  · -- Contradiction: `y = 1` on `{linForm α = r2}`, so `f * (linForm α + constFun (r2 + 1)) = 0` -> `rk(f) ≤ 2`!
    have hmul0 : f * (linForm α + constFun (r2 + 1)) = 0 := by
      funext x
      have h0x := congrFun hzero x
      simp only [Pi.mul_apply, Pi.add_apply, constFun, Pi.zero_apply] at h0x ⊢
      rcases z2_eq_zero_or_one (linForm α x + r2) with hα0 | hα1
      · have hy1 : y x = 1 := by
          rw [hy_fac, hc1]
          simp only [Pi.add_apply, Pi.mul_apply, constFun, hα0, zero_mul, zero_add]
        rw [hy1, mul_one] at h0x
        rw [h0x, zero_mul]
      · have hα1' : linForm α x + (r2 + 1) = 0 := by
          calc linForm α x + (r2 + 1) = (linForm α x + r2) + 1 := by ring
            _ = 1 + 1 := by rw [hα1]
            _ = 0 := by decide
        rw [hα1', mul_zero]
    have hlin_aff : linForm α + constFun (r2 + 1) ∈ affineSubspace d :=
      Submodule.add_mem _ (linForm_mem_affineSubspace α) (constFun_mem_affineSubspace _)
    have hf_ne0 : f ≠ 0 := by
      intro hf0; apply hnot_rk2
      rw [hf0, altMat_eq_zero_of_affine (Submodule.zero_mem _)]
      have hw0 : (0 : Matrix (Fin d) (Fin d) (ZMod 2)) = wedgeMat 0 0 := by ext i j; simp [wedgeMat]
      rw [hw0]; exact hasAltRankLe_wedgeMat 0 0
    by_cases hlin_ne : linForm α + constFun (r2 + 1) ≠ 0
    · exfalso; apply hnot_rk2
      have hlin_ne1 : linForm α + constFun (r2 + 1) ≠ 1 := by
        intro h1; rw [h1, mul_one] at hmul0; exact hf_ne0 hmul0
      obtain ⟨q, hq_aff, hf_q⟩ := eq_mul_of_mul_eq_zero_quad hf hlin_aff hlin_ne hlin_ne1 hmul0
      exact hf_q ▸ hasAltRankLe_aff_mul_aff
        (Submodule.add_mem _ hlin_aff (constFun_mem_affineSubspace 1)) hq_aff
    · push Not at hlin_ne
      have hα0 : α = 0 := by
        funext i
        have hi0 := congrFun hlin_ne (fun _ => false)
        have hii := congrFun hlin_ne (fun j => decide (j = i))
        simp only [Pi.add_apply, constFun, Pi.zero_apply, linForm, boolToZ2, Bool.false_eq_true,
          ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add] at hi0
        simp only [Pi.add_apply, constFun, Pi.zero_apply, linForm, hi0, add_zero] at hii
        rw [Finset.sum_eq_single i] at hii
        · simpa [boolToZ2] using hii
        · intro j _ hji; simp [hji, boolToZ2]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hαw : wedgeMat α β = 0 := by rw [hα0]; ext i j; simp [wedgeMat]
      have hy_aff : y ∈ affineSubspace d := by
        rw [hy_rep, hαw, quadFunOfAlt_zero, zero_add]; exact hay
      by_cases hy0 : y = 0
      · refine ⟨0, 0, ?_⟩
        rw [hy0, hα0, linForm_zero]; funext x; simp [constFun]
      · exfalso; apply hnot_rk2
        have hy1 : y ≠ 1 := by
          intro h1; rw [h1, mul_one] at hzero; exact hf_ne0 hzero
        obtain ⟨q, hq_aff, hf_q⟩ := eq_mul_of_mul_eq_zero_quad hf hy_aff hy0 hy1 hzero
        exact hf_q ▸ hasAltRankLe_aff_mul_aff
          (Submodule.add_mem _ hy_aff (constFun_mem_affineSubspace 1)) hq_aff

/-- Packed alternating matrix restriction to hyperplane `{h · x = γ}` (identical for both `γ`). -/
def hypRestrictAltGoJ (d h S i : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | j + 1, acc =>
      let acc' :=
        if i < j && matBit S i j then
          acc ^^^ wedgePacked (d - 1) (hypOrigLin d h i) (hypOrigLin d h j)
        else acc
      hypRestrictAltGoJ d h S i j acc'

def hypRestrictAltGoI (d h S : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc => hypRestrictAltGoI d h S i (hypRestrictAltGoJ d h S i d acc)

def hypRestrictAlt (d S h : Nat) : Nat := hypRestrictAltGoI d h S d 0

private theorem hypRestrictAltGoJ_spec {d h S i : ℕ} (hd : d - 1 ≤ 16) (hpos : 0 < h) (hlt : h < 2 ^ d)
    (hi : i < d) :
    ∀ (m : ℕ), m ≤ d → ∀ (acc : ℕ),
      natToAltMat (d - 1) (hypRestrictAltGoJ d h S i m acc) =
        natToAltMat (d - 1) acc +
          ∑ j : Fin d, if j.val < m ∧ i < j.val then
            natToAltMat d S ⟨i, hi⟩ j •
              wedgeMat (natToVec (d - 1) (hypOrigLin d h i)) (natToVec (d - 1) (hypOrigLin d h j.val))
          else 0
  | 0, _, acc => by simp [hypRestrictAltGoJ]
  | m + 1, hm, acc => by
      simp only [hypRestrictAltGoJ]
      rw [hypRestrictAltGoJ_spec hd hpos hlt hi m (by omega)]
      have hterm : (∑ j : Fin d, if j.val < m + 1 ∧ i < j.val then
            natToAltMat d S ⟨i, hi⟩ j •
              wedgeMat (natToVec (d - 1) (hypOrigLin d h i)) (natToVec (d - 1) (hypOrigLin d h j.val)) else 0) =
          (if i < m then natToAltMat d S ⟨i, hi⟩ ⟨m, by omega⟩ •
            wedgeMat (natToVec (d - 1) (hypOrigLin d h i)) (natToVec (d - 1) (hypOrigLin d h m)) else 0) +
          ∑ j : Fin d, if j.val < m ∧ i < j.val then
            natToAltMat d S ⟨i, hi⟩ j •
              wedgeMat (natToVec (d - 1) (hypOrigLin d h i)) (natToVec (d - 1) (hypOrigLin d h j.val)) else 0 := by
        have hsing : (if i < m then natToAltMat d S ⟨i, hi⟩ ⟨m, by omega⟩ •
              wedgeMat (natToVec (d - 1) (hypOrigLin d h i)) (natToVec (d - 1) (hypOrigLin d h m)) else 0) =
            ∑ j : Fin d, if j.val = m ∧ i < j.val then
              natToAltMat d S ⟨i, hi⟩ j •
                wedgeMat (natToVec (d - 1) (hypOrigLin d h i)) (natToVec (d - 1) (hypOrigLin d h j.val)) else 0 := by
          rw [Finset.sum_eq_single ⟨m, by omega⟩]
          · simp
          · intro j _ hj; have : j.val ≠ m := fun h => hj (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsing, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> first | rfl | omega | (simp only [add_zero, zero_add])
      rw [hterm]
      by_cases him : i < m
      · cases hmb : matBit S i m
        · simp [him, hmb, natToAltMat]
        · simp only [him, decide_true, Bool.and_true, ↓reduceIte]
          rw [natToAltMat_xor,
              natToAltMat_wedgePacked hd (hypOrigLin_lt hpos hlt hi) (hypOrigLin_lt hpos hlt (by omega))]
          have hSval : natToAltMat d S ⟨i, hi⟩ ⟨m, by omega⟩ = 1 := by
            simp only [natToAltMat, Matrix.of_apply, hmb, ↓reduceIte]
          rw [hSval, one_smul]
          abel
      · simp [him]

private theorem hypRestrictAltGoI_spec {d h S : ℕ} (hd : d - 1 ≤ 16) (hpos : 0 < h) (hlt : h < 2 ^ d) :
    ∀ (m : ℕ), m ≤ d → ∀ (acc : ℕ),
      natToAltMat (d - 1) (hypRestrictAltGoI d h S m acc) =
        natToAltMat (d - 1) acc +
          ∑ i : Fin d, if i.val < m then
            ∑ j : Fin d, if i.val < j.val then
              natToAltMat d S i j •
                wedgeMat (natToVec (d - 1) (hypOrigLin d h i.val)) (natToVec (d - 1) (hypOrigLin d h j.val))
            else 0
          else 0
  | 0, _, acc => by simp [hypRestrictAltGoI]
  | m + 1, hm, acc => by
      simp only [hypRestrictAltGoI]
      rw [hypRestrictAltGoI_spec hd hpos hlt m (by omega),
          hypRestrictAltGoJ_spec hd hpos hlt (by omega) d le_rfl, add_assoc]
      congr 1
      have hterm : (∑ j : Fin d, if j.val < d ∧ m < j.val then
            natToAltMat d S ⟨m, by omega⟩ j •
              wedgeMat (natToVec (d - 1) (hypOrigLin d h m)) (natToVec (d - 1) (hypOrigLin d h j.val)) else 0) =
          ∑ i : Fin d, if i.val = m then
            ∑ j : Fin d, if i.val < j.val then
              natToAltMat d S i j •
                wedgeMat (natToVec (d - 1) (hypOrigLin d h i.val)) (natToVec (d - 1) (hypOrigLin d h j.val)) else 0
          else 0 := by
        symm
        rw [Finset.sum_eq_single ⟨m, by omega⟩]
        · simp only [↓reduceIte]; refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
        · intro i _ hi; have : i.val ≠ m := fun h => hi (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hterm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases him : i.val = m
      · rw [him]; simp
      · have hiff : (i.val < m + 1) ↔ (i.val < m) := by omega
        simp [him, hiff]

theorem altMat_pullbackLin_hypEmbed_quad {d h S : ℕ} (hd : d - 1 ≤ 16)
    (hpos : 0 < h) (hlt : h < 2 ^ d) (γ : Bool) :
    altMat (pullbackLin (hypEmbed d h γ) (quadFunOfAlt (natToAltMat d S))) =
      natToAltMat (d - 1) (hypRestrictAlt d S h) := by
  have hcoord : ∀ (i : Fin d), ∃ c : ZMod 2,
      (fun y => boolToZ2 (hypEmbed d h γ y i)) = linForm (natToVec (d - 1) (hypOrigLin d h i.val)) + constFun c := by
    intro i
    refine ⟨if i.val = lsbIdx d h then boolToZ2 γ else 0, ?_⟩
    funext y
    have hc := hypEmbed_coord_z2 hpos hlt γ y i
    simp only [Pi.add_apply, constFun]
    rw [hc]; split_ifs <;> ring
  have hfun : pullbackLin (hypEmbed d h γ) (quadFunOfAlt (natToAltMat d S)) =
      ∑ i : Fin d, ∑ j : Fin d, if i.val < j.val then
        natToAltMat d S i j •
          ((fun y => boolToZ2 (hypEmbed d h γ y i)) * (fun y => boolToZ2 (hypEmbed d h γ y j)))
      else 0 := by
    funext y
    simp only [pullbackLin_apply, quadFunOfAlt, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · simp [Pi.smul_apply, smul_eq_mul, monomialEvalZ2_pair (Fin.ne_of_lt hij)]
    · simp
  rw [hfun, altMat_sum]
  have hres : natToAltMat (d - 1) (hypRestrictAlt d S h) =
      ∑ i : Fin d, ∑ j : Fin d, if i.val < j.val then
        natToAltMat d S i j •
          wedgeMat (natToVec (d - 1) (hypOrigLin d h i.val)) (natToVec (d - 1) (hypOrigLin d h j.val))
      else 0 := by
    unfold hypRestrictAlt
    rw [hypRestrictAltGoI_spec hd hpos hlt d le_rfl 0]
    have h0 : natToAltMat (d - 1) 0 = 0 := by ext a b; simp [natToAltMat, matBit]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  rw [hres]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [altMat_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [altMat_smul]
    congr 1
    obtain ⟨ci, hci⟩ := hcoord i
    obtain ⟨cj, hcj⟩ := hcoord j
    rw [hci, hcj]
    have hexp : (linForm (natToVec (d - 1) (hypOrigLin d h i.val)) + constFun ci) *
        (linForm (natToVec (d - 1) (hypOrigLin d h j.val)) + constFun cj) =
        linForm (natToVec (d - 1) (hypOrigLin d h i.val)) * linForm (natToVec (d - 1) (hypOrigLin d h j.val)) +
        (cj • linForm (natToVec (d - 1) (hypOrigLin d h i.val)) +
         ci • linForm (natToVec (d - 1) (hypOrigLin d h j.val)) + constFun (ci * cj)) := by
      funext y; simp [constFun]; ring
    rw [hexp, altMat_add, altMat_linForm_mul_linForm,
        altMat_eq_zero_of_affine (Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))
          (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
          (constFun_mem_affineSubspace _)), add_zero]
  · ext a b; simp [altMat]

/-- Pullback of a linear form `l` onto hyperplane `{h · x = γ}` (up to a constant). -/
def hypRestrictLinGo (d h : Nat) (l : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
      hypRestrictLinGo d h l k (if l.testBit k then acc ^^^ hypOrigLin d h k else acc)

def hypRestrictLin (d h l : Nat) : Nat := hypRestrictLinGo d h l d 0

/-- Row over `l ∈ 𝔽₂^d` corresponding to `⟨d3RowPacked S_H tri, hypRestrictLin d h l⟩`. -/
def hypD3RowOverLGo (d h rH : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
      hypD3RowOverLGo d h rH k (if parityNat (d - 1) (rH &&& hypOrigLin d h k) false then acc ||| (1 <<< k) else acc)

def hypD3RowOverL (d h rH : Nat) : Nat := hypD3RowOverLGo d h rH d 0

private theorem hypD3RowOverLGo_testBit (d h rH j : ℕ) :
    ∀ (m acc : ℕ),
      (hypD3RowOverLGo d h rH m acc).testBit j =
        (acc.testBit j || (decide (j < m) && parityNat (d - 1) (rH &&& hypOrigLin d h j) false))
  | 0, acc => by simp [hypD3RowOverLGo]
  | m + 1, acc => by
      simp only [hypD3RowOverLGo]
      rw [hypD3RowOverLGo_testBit d h rH j m]
      by_cases hjm : j = m
      · subst hjm
        cases hp : parityNat (d - 1) (rH &&& hypOrigLin d h j) false
        · simp
        · simp [Nat.testBit_or, Nat.shiftLeft_eq]
      · have hiff : (j < m) ↔ (j < m + 1) := by omega
        have hne : m ≠ j := fun heq => hjm heq.symm
        cases hp : parityNat (d - 1) (rH &&& hypOrigLin d h m) false
        · simp [hiff]
        · simp [hiff, Nat.testBit_or, Nat.shiftLeft_eq, hne]

theorem hypD3RowOverL_dotProduct {d h S : ℕ} (hd : d - 1 ≤ 16) (hpos : 0 < h) (hlt : h < 2 ^ d)
    (γ : Bool) {tri : ℕ} (htri : tripleOrdered (d - 1) tri = true) (l : Fin d → ZMod 2) :
    dotProduct (natToVec d (hypD3RowOverL d h (d3RowPacked (hypRestrictAlt d S h) tri))) l =
      anfCoeffAt
        ({⟨tri &&& 15, by unfold tripleOrdered at htri; simp only [Bool.and_eq_true, decide_eq_true_eq] at htri; omega⟩,
          ⟨(tri >>> 4) &&& 15, by unfold tripleOrdered at htri; simp only [Bool.and_eq_true, decide_eq_true_eq] at htri; omega⟩,
          ⟨(tri >>> 8) &&& 15, by unfold tripleOrdered at htri; simp only [Bool.and_eq_true, decide_eq_true_eq] at htri; omega⟩} : Finset (Fin (d - 1)))
        (pullbackLin (hypEmbed d h γ) (quadFunOfAlt (natToAltMat d S) * linForm l)) := by
  have hcoord : ∀ (k : Fin d), ∃ c : ZMod 2,
      (fun y => boolToZ2 (hypEmbed d h γ y k)) = linForm (natToVec (d - 1) (hypOrigLin d h k.val)) + constFun c := by
    intro k
    refine ⟨if k.val = lsbIdx d h then boolToZ2 γ else 0, ?_⟩
    funext y; simp only [Pi.add_apply, constFun]; rw [hypEmbed_coord_z2 hpos hlt γ y k]; split_ifs <;> ring
  have hlin_pull : ∃ c_l : ZMod 2,
      pullbackLin (hypEmbed d h γ) (linForm l) =
        linForm (∑ k : Fin d, l k • natToVec (d - 1) (hypOrigLin d h k.val)) + constFun c_l := by
    choose ck hck using hcoord
    refine ⟨∑ k : Fin d, l k * ck k, ?_⟩
    funext y
    simp only [pullbackLin_apply, linForm, Pi.add_apply, constFun, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : ∀ k : Fin d, l k * boolToZ2 (hypEmbed d h γ y k) =
        l k * (∑ j : Fin (d - 1), natToVec (d - 1) (hypOrigLin d h k.val) j * boolToZ2 (y j)) + l k * ck k := by
      intro k; have := congrFun (hck k) y; simp only [Pi.add_apply, constFun, linForm] at this; rw [this, mul_add]
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  obtain ⟨c_l, hlp⟩ := hlin_pull
  have hq_pull : ∃ a_q ∈ affineSubspace (d - 1),
      pullbackLin (hypEmbed d h γ) (quadFunOfAlt (natToAltMat d S)) =
        quadFunOfAlt (natToAltMat (d - 1) (hypRestrictAlt d S h)) + a_q := by
    have hP2 : pullbackLin (hypEmbed d h γ) (quadFunOfAlt (natToAltMat d S)) ∈ polySubspace (d - 1) 2 :=
      pullbackLin_mem_polySubspace (hypEmbed_isAffineMap hpos hlt γ) (quadFunOfAlt_mem_polySubspace _)
    obtain ⟨aq, haq, heq⟩ := eq_quadFunOfAlt_add_affine hP2
    rw [altMat_pullbackLin_hypEmbed_quad hd hpos hlt γ] at heq
    exact ⟨aq, haq, heq⟩
  obtain ⟨a_q, ha_q, hqp⟩ := hq_pull
  let wH : Fin (d - 1) → ZMod 2 := ∑ k : Fin d, l k • natToVec (d - 1) (hypOrigLin d h k.val)
  have htri' := htri
  unfold tripleOrdered at htri'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htri'
  rcases htri' with ⟨⟨hab, hbc⟩, hcd⟩
  let aF : Fin (d - 1) := ⟨tri &&& 15, by omega⟩
  let bF : Fin (d - 1) := ⟨(tri >>> 4) &&& 15, by omega⟩
  let cF : Fin (d - 1) := ⟨(tri >>> 8) &&& 15, by omega⟩
  have habF : aF < bF := hab
  have hbcF : bF < cF := hbc
  have hcard3 : ({aF, bF, cF} : Finset (Fin (d - 1))).card = 3 := by
    have h1 : aF ≠ bF := Fin.ne_of_lt habF
    have h2 : aF ≠ cF := Fin.ne_of_lt (lt_trans habF hbcF)
    have h3 : bF ≠ cF := Fin.ne_of_lt hbcF
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
        Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
  have hprod_eq : pullbackLin (hypEmbed d h γ) (quadFunOfAlt (natToAltMat d S) * linForm l) =
      quadFunOfAlt (natToAltMat (d - 1) (hypRestrictAlt d S h)) * linForm wH +
      (quadFunOfAlt (natToAltMat (d - 1) (hypRestrictAlt d S h)) * constFun c_l +
        a_q * (linForm wH + constFun c_l)) := by
    rw [pullbackLin_mul, hqp, hlp]; ring
  have hremP2 : quadFunOfAlt (natToAltMat (d - 1) (hypRestrictAlt d S h)) * constFun c_l +
      a_q * (linForm wH + constFun c_l) ∈ polySubspace (d - 1) 2 := by
    refine Submodule.add_mem _ ?_ ?_
    · have : quadFunOfAlt (natToAltMat (d - 1) (hypRestrictAlt d S h)) * constFun c_l =
          c_l • quadFunOfAlt (natToAltMat (d - 1) (hypRestrictAlt d S h)) := by funext y; simp [constFun, mul_comm]
      rw [this]; exact Submodule.smul_mem _ _ (quadFunOfAlt_mem_polySubspace _)
    · exact polySubspace_mul_mem (by rw [polySubspace_one_eq_affineSubspace]; exact ha_q)
        (by rw [polySubspace_one_eq_affineSubspace]; exact Submodule.add_mem _ (linForm_mem_affineSubspace wH) (constFun_mem_affineSubspace c_l))
  have hcard_gt : 2 < ({aF, bF, cF} : Finset (Fin (d - 1))).card := by omega
  change dotProduct (natToVec d (hypD3RowOverL d h (d3RowPacked (hypRestrictAlt d S h) tri))) l =
    anfCoeffAt ({aF, bF, cF} : Finset (Fin (d - 1)))
      (pullbackLin (hypEmbed d h γ) (quadFunOfAlt (natToAltMat d S) * linForm l))
  rw [hprod_eq, map_add, anfCoeffAt_eq_zero_of_mem_polySubspace hcard_gt hremP2, add_zero,
      ← d3RowPacked_dotProduct htri wH]
  change dotProduct (natToVec d (hypD3RowOverL d h (d3RowPacked (hypRestrictAlt d S h) tri))) l =
    dotProduct (natToVec (d - 1) (d3RowPacked (hypRestrictAlt d S h) tri))
      (∑ k : Fin d, l k • natToVec (d - 1) (hypOrigLin d h k.val))
  rw [dotProduct_sum]
  simp_rw [dotProduct_smul, smul_eq_mul]
  change ∑ k : Fin d, natToVec d (hypD3RowOverL d h (d3RowPacked (hypRestrictAlt d S h) tri)) k * l k =
    ∑ k : Fin d, l k * dotProduct (natToVec (d - 1) (d3RowPacked (hypRestrictAlt d S h) tri))
      (natToVec (d - 1) (hypOrigLin d h k.val))
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (l k), ← parityNat_and_eq_dotProduct]
  congr 1
  simp only [natToVec, hypD3RowOverL, hypD3RowOverLGo_testBit, Nat.zero_testBit, Bool.false_or,
    decide_eq_true k.isLt, Bool.true_and]

/-! ## Section 3: Pure-Kernel Tier-2 Per-Profile Soundness Engine (`Tier2ProfileCert`) -/

/-! ### 3.1 Packed `deg_2`/`deg_3` Product Evaluators, Multi-Block RREF, & Shifted Edge Truth Tables -/

/-- Packed `altMat (quadFunOfAlt S * linForm w)`: bit `(i <<< 4) + j` is `S_{i,j} ∧ (w_i ⊕ w_j)`. -/
def d2QuadMulLinGoJ (S w i : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | j + 1, acc =>
      let acc' :=
        if matBit S i j && xor (w.testBit i) (w.testBit j) then
          acc ||| (1 <<< ((i <<< 4) + j))
        else acc
      d2QuadMulLinGoJ S w i j acc'

def d2QuadMulLinGoI (d S w : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc => d2QuadMulLinGoI d S w i (d2QuadMulLinGoJ S w i d acc)

def d2QuadMulLin (d S w : Nat) : Nat := d2QuadMulLinGoI d S w d 0

private theorem d2QuadMulLinGoJ_testBit (S w i a b : ℕ) (hb : b < 16) :
    ∀ (m : ℕ), m ≤ 16 → ∀ (acc : ℕ),
      (d2QuadMulLinGoJ S w i m acc).testBit ((a <<< 4) + b) =
        (acc.testBit ((a <<< 4) + b) ||
          (decide (a = i) && decide (b < m) && matBit S i b && xor (w.testBit i) (w.testBit b)))
  | 0, _, acc => by simp [d2QuadMulLinGoJ]
  | m + 1, hm, acc => by
      simp only [d2QuadMulLinGoJ]
      rw [d2QuadMulLinGoJ_testBit S w i a b hb m (by omega)]
      by_cases hab : a = i ∧ b = m
      · rcases hab with ⟨rfl, rfl⟩
        cases hcond : matBit S a b && xor (w.testBit a) (w.testBit b)
        · simp [hcond]
        · simp only [↓reduceIte, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
            Nat.testBit_two_pow, decide_true, Bool.or_true, Bool.true_and]
          simp only [Bool.and_eq_true] at hcond
          simp [hcond.1, hcond.2]
      · have hne : i * 16 + m ≠ a * 16 + b := by omega
        have hlt_iff : (decide (a = i) && decide (b < m)) = (decide (a = i) && decide (b < m + 1)) := by
          by_cases ha : a = i
          · subst ha
            have hbm : b ≠ m := fun h => hab ⟨rfl, h⟩
            simp [show (b < m) ↔ (b < m + 1) by omega]
          · simp [ha]
        cases hcond : matBit S i m && xor (w.testBit i) (w.testBit m)
        · simp [hlt_iff]
        · simp [Nat.testBit_or, Nat.shiftLeft_eq, hne, hlt_iff]

private theorem d2QuadMulLinGoI_testBit (d S w a b : ℕ) (hd : d ≤ 16) (hb : b < d) :
    ∀ (m : ℕ), m ≤ d → ∀ (acc : ℕ),
      (d2QuadMulLinGoI d S w m acc).testBit ((a <<< 4) + b) =
        (acc.testBit ((a <<< 4) + b) ||
          (decide (a < m) && matBit S a b && xor (w.testBit a) (w.testBit b)))
  | 0, _, acc => by simp [d2QuadMulLinGoI]
  | m + 1, hm, acc => by
      simp only [d2QuadMulLinGoI]
      rw [d2QuadMulLinGoI_testBit d S w a b hd hb m (by omega),
          d2QuadMulLinGoJ_testBit S w m a b (by omega) d hd]
      by_cases ham : a = m
      · subst ham
        simp [hb]
      · have hiff : (a < m) ↔ (a < m + 1) := by omega
        simp [ham, hiff]

theorem altMat_quadFunOfAlt_mul_linForm {d S w : ℕ} (hd : d ≤ 16)
    (hS : IsAltMat (natToAltMat d S)) :
    altMat (quadFunOfAlt (natToAltMat d S) * linForm (natToVec d w)) =
      natToAltMat d (d2QuadMulLin d S w) := by
  ext a b
  have hL_alt := altMat_isAltMat (quadFunOfAlt (natToAltMat d S) * linForm (natToVec d w))
  have hbit : ∀ i j : Fin d,
      matBit (d2QuadMulLin d S w) i.val j.val =
        (matBit S i.val j.val && xor (w.testBit i.val) (w.testBit j.val)) := by
    intro i j
    unfold d2QuadMulLin
    change (d2QuadMulLinGoI d S w d 0).testBit ((i.val <<< 4) + j.val) = _
    rw [d2QuadMulLinGoI_testBit d S w i.val j.val hd j.isLt d le_rfl 0]
    simp [i.isLt]
  have hz : ∀ (p q r : Bool),
      (if p = true then (1 : ZMod 2) else 0) * ((if q = true then 1 else 0) + (if r = true then 1 else 0)) =
        if (p && xor q r) = true then 1 else 0 := by decide
  by_cases hab : a.val < b.val
  · rw [altMat_quad_mul_lin hS _ hab]
    simp only [natToAltMat, Matrix.of_apply, natToVec, hbit a b]
    exact hz _ _ _
  · by_cases hba : b.val < a.val
    · rw [hL_alt.2 a b, altMat_quad_mul_lin hS _ hba]
      have hsym := hS.2 b a
      simp only [natToAltMat, Matrix.of_apply, natToVec, hbit a b] at hsym ⊢
      rw [hsym, add_comm]
      exact hz _ _ _
    · have heq : a = b := Fin.ext (by omega)
      subst heq
      rw [hL_alt.1 a]
      simp [natToAltMat, hbit a a]

theorem altMat_quadFunOfAlt_mul_quadFunOfAlt {d S₁ S₂ : ℕ}
    (hS₁ : IsAltMat (natToAltMat d S₁)) (hS₂ : IsAltMat (natToAltMat d S₂)) :
    altMat (quadFunOfAlt (natToAltMat d S₁) * quadFunOfAlt (natToAltMat d S₂)) =
      natToAltMat d (S₁ &&& S₂) := by
  ext a b
  have hL_alt := altMat_isAltMat (quadFunOfAlt (natToAltMat d S₁) * quadFunOfAlt (natToAltMat d S₂))
  have hand : ∀ (p q : Bool),
      (if p = true then (1 : ZMod 2) else 0) * (if q = true then 1 else 0) =
        if (p && q) = true then 1 else 0 := by decide
  by_cases hab : a.val < b.val
  · rw [altMat_quad_mul_quad hS₁ hS₂ hab]
    simp only [natToAltMat, Matrix.of_apply, matBit, Nat.testBit_and]
    exact hand _ _
  · by_cases hba : b.val < a.val
    · rw [hL_alt.2 a b, altMat_quad_mul_quad hS₁ hS₂ hba]
      have h1 := hS₁.2 b a
      have h2 := hS₂.2 b a
      simp only [natToAltMat, Matrix.of_apply, matBit, Nat.testBit_and] at h1 h2 ⊢
      rw [h1, h2]
      exact hand _ _
    · have heq : a = b := Fin.ext (by omega)
      subst heq
      rw [hL_alt.1 a]
      have h1 := hS₁.1 a
      simp only [natToAltMat, Matrix.of_apply, matBit, Nat.testBit_and] at h1 ⊢
      cases htb : S₁.testBit ((a.val <<< 4) + a.val)
      · simp
      · simp [htb] at h1

/-- Packed `deg_3` coefficient of `quadFunOfAlt S1 * quadFunOfAlt S2` at little-endian ordered triple `tri`. -/
def d3QuadMulQuad (S1 S2 tri : Nat) : Bool :=
  let a := tri &&& 15
  let b := (tri >>> 4) &&& 15
  let c := (tri >>> 8) &&& 15
  xor (xor (xor (matBit S1 a b && matBit S2 a c) (matBit S1 a c && matBit S2 a b))
           (xor (matBit S1 a b && matBit S2 b c) (matBit S1 b c && matBit S2 a b)))
      (xor (matBit S1 a c && matBit S2 b c) (matBit S1 b c && matBit S2 a c))

theorem d3QuadMulQuad_z2 {d S1 S2 tri : ℕ} (htri : tripleOrdered d tri = true) :
    (if d3QuadMulQuad S1 S2 tri then (1 : ZMod 2) else 0) =
      anfCoeffAt
        ({⟨tri &&& 15, by unfold tripleOrdered at htri; simp only [Bool.and_eq_true, decide_eq_true_eq] at htri; omega⟩,
          ⟨(tri >>> 4) &&& 15, by unfold tripleOrdered at htri; simp only [Bool.and_eq_true, decide_eq_true_eq] at htri; omega⟩,
          ⟨(tri >>> 8) &&& 15, by unfold tripleOrdered at htri; simp only [Bool.and_eq_true, decide_eq_true_eq] at htri; omega⟩} : Finset (Fin d))
        (quadFunOfAlt (natToAltMat d S1) * quadFunOfAlt (natToAltMat d S2)) := by
  have ht := htri
  unfold tripleOrdered at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  rcases ht with ⟨⟨hab, hbc⟩, _⟩
  rw [anfCoeffAt_quad_mul_quad_deg3 (natToAltMat d S1) (natToAltMat d S2) hab hbc]
  have hxor : ∀ p q : Bool, (if xor p q = true then (1 : ZMod 2) else 0) =
      (if p = true then 1 else 0) + (if q = true then 1 else 0) := by decide
  have hand : ∀ p q : Bool, (if (p && q) = true then (1 : ZMod 2) else 0) =
      (if p = true then 1 else 0) * (if q = true then 1 else 0) := by decide
  unfold d3QuadMulQuad
  simp only [hxor, hand, natToAltMat, Matrix.of_apply]
  ring

/-- Pack `[d3RowPacked S_0 tri, d3RowPacked S_1 tri, ...]` into `Ss.length * d` bits (block `k` at shift `k * d`). -/
def packD3RowGo (d tri : Nat) : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | S :: rest, sh, acc => packD3RowGo d tri rest (sh + d) (acc ||| (d3RowPacked S tri <<< sh))

def packD3Row (d : Nat) (Ss : List Nat) (tri : Nat) : Nat := packD3RowGo d tri Ss 0 0

private theorem d3RowPacked_lt_two_pow {d S tri : ℕ} (htri : tripleOrdered d tri = true) :
    d3RowPacked S tri < 2 ^ d := by
  unfold tripleOrdered at htri
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htri
  rcases htri with ⟨⟨hab, hbc⟩, hcd⟩
  unfold d3RowPacked
  have h1 : (if matBit S (tri &&& 15) ((tri >>> 4) &&& 15) = true then 1 <<< ((tri >>> 8) &&& 15) else 0) < 2 ^ d := by
    split_ifs
    · simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hcd
    · exact Nat.two_pow_pos d
  have h2 : (if matBit S (tri &&& 15) ((tri >>> 8) &&& 15) = true then 1 <<< ((tri >>> 4) &&& 15) else 0) < 2 ^ d := by
    split_ifs
    · simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)
    · exact Nat.two_pow_pos d
  have h3 : (if matBit S ((tri >>> 4) &&& 15) ((tri >>> 8) &&& 15) = true then 1 <<< (tri &&& 15) else 0) < 2 ^ d := by
    split_ifs
    · simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)
    · exact Nat.two_pow_pos d
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow h1 h2) h3

private theorem packD3RowGo_testBit {d tri : ℕ} (htri : tripleOrdered d tri = true) :
    ∀ (Ss : List Nat) (sh acc : ℕ), (∀ k, sh ≤ k → acc.testBit k = false) →
      ∀ (j : ℕ) (hj : j < Ss.length) (k : ℕ), k < d →
        (packD3RowGo d tri Ss sh acc).testBit (sh + j * d + k) =
          (d3RowPacked Ss[j] tri).testBit k
  | [], _, _, _, _, hj, _, _ => absurd hj (by simp)
  | S :: rest, sh, acc, hacc, j, hj, k, hk => by
      simp only [packD3RowGo]
      have hacc' : ∀ m, sh + d ≤ m → (acc ||| (d3RowPacked S tri <<< sh)).testBit m = false := by
        intro m hm
        rw [Nat.testBit_or, hacc m (by omega), Bool.false_or, Nat.testBit_shiftLeft]
        have hlt := d3RowPacked_lt_two_pow (S := S) htri
        have hpow : 2 ^ d ≤ 2 ^ (m - sh) := Nat.pow_le_pow_right (by omega) (by omega)
        simp [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt hpow)]
      cases j with
      | zero =>
          have hno : ∀ (rs : List Nat) (sh' a : ℕ) (m : ℕ), m < sh' →
              (packD3RowGo d tri rs sh' a).testBit m = a.testBit m := by
            intro rs
            induction rs with
            | nil => intro _ _ _ _; rfl
            | cons r rs' ih =>
                intro sh' a m hm
                simp only [packD3RowGo]
                rw [ih (sh' + d) _ m (by omega), Nat.testBit_or, Nat.testBit_shiftLeft]
                have : ¬ (sh' ≤ m) := by omega
                simp [this]
          rw [hno rest (sh + d) _ (sh + 0 * d + k) (by omega), Nat.testBit_or,
              hacc (sh + 0 * d + k) (by omega), Bool.false_or, Nat.testBit_shiftLeft]
          simp
      | succ j' =>
          have hidx : sh + (j' + 1) * d + k = (sh + d) + j' * d + k := by ring
          rw [hidx]
          exact packD3RowGo_testBit htri rest (sh + d) _ hacc' j' (by simp at hj; omega) k hk

theorem packD3Row_dotProduct {d : ℕ} {Ss : List Nat} {tri : ℕ} (htri : tripleOrdered d tri = true)
    (vs : Fin Ss.length → Fin d → ZMod 2) :
    let v : Fin (Ss.length * d) → ZMod 2 := fun idx =>
      vs ⟨idx.val / d, Nat.div_lt_of_lt_mul (mul_comm Ss.length d ▸ idx.isLt)⟩
         ⟨idx.val % d, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hd0 => by
           have := idx.isLt; have h0 : Ss.length * d = 0 := by simp [hd0]
           omega))⟩
    dotProduct (natToVec (Ss.length * d) (packD3Row d Ss tri)) v =
      ∑ j : Fin Ss.length, dotProduct (natToVec d (d3RowPacked Ss[j.val] tri)) (vs j) := by
  intro v
  by_cases hd0 : d = 0
  · subst hd0
    unfold tripleOrdered at htri
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htri
    omega
  have hd_pos : 0 < d := by omega
  let e : Fin Ss.length × Fin d ≃ Fin (Ss.length * d) :=
    { toFun := fun p => ⟨p.1.val * d + p.2.val, by
        have h1 : p.1.val + 1 ≤ Ss.length := p.1.isLt
        have h2 : (p.1.val + 1) * d ≤ Ss.length * d := Nat.mul_le_mul_right d h1
        have h3 : p.2.val < d := p.2.isLt
        linarith⟩
      invFun := fun idx => (⟨idx.val / d, Nat.div_lt_of_lt_mul (mul_comm Ss.length d ▸ idx.isLt)⟩,
                            ⟨idx.val % d, Nat.mod_lt _ hd_pos⟩)
      left_inv := fun ⟨j, k⟩ => by
        ext
        · dsimp only
          rw [mul_comm j.val d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt k.isLt, add_zero]
        · dsimp only
          rw [mul_comm j.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
      right_inv := fun idx => by
        ext; dsimp only
        rw [mul_comm, Nat.div_add_mod] }
  unfold dotProduct
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hv_eq : v (e (j, k)) = vs j k := by
    simp only [v, e, Equiv.coe_fn_mk]
    have h1 : (j.val * d + k.val) / d = j.val := by
      rw [mul_comm j.val d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt k.isLt, add_zero]
    have h2 : (j.val * d + k.val) % d = k.val := by
      rw [mul_comm j.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
    congr 1 <;> ext <;> [exact h1; exact h2]
  rw [hv_eq]
  congr 1
  have htb := packD3RowGo_testBit htri Ss 0 0 (fun _ _ => Nat.zero_testBit _) j.val j.isLt k.val k.isLt
  simp only [zero_add] at htb
  simp only [natToVec, e, Equiv.coe_fn_mk, packD3Row, htb]

/-- Check that `part` satisfies the multi-block `deg_3` linear system against `rhsFn` on ALL ordered triples. -/
def checkD3PartSol (d : Nat) (Ss : List Nat) (rhsFn : Nat → Bool) (part : Nat) : Bool :=
  let nbits := Ss.length * d
  allTriplesBound d fun a b c =>
    let tri := a ||| (b <<< 4) ||| (c <<< 8)
    parityNat nbits (packD3Row d Ss tri &&& part) false == rhsFn tri

/-- Check a homogeneous multi-block `deg_3` RREF dual witness (`rows = tris.map (packD3Row d Ss)`). -/
def checkD3HomRref (d : Nat) (Ss : List Nat) (tris ker pivs dual frees fcombs wits : List Nat) : Bool :=
  let nbits := Ss.length * d
  tris.all (fun t => tripleOrdered d t && t < 4096) &&
  ker.all (· < (1 <<< nbits)) &&
  let rows := tris.map (packD3Row d Ss)
  wits.length == dual.length &&
  (dual.zip wits).all (fun (E, w) => xorList rows w 0 == E) &&
  checkRrefDual nbits ker pivs dual frees fcombs

private theorem mem_span_range_natToVec_iff {nbits : ℕ} {bs : List Nat}
    (_hbs : ∀ b ∈ bs, b < 2 ^ nbits) {v : Fin nbits → ZMod 2} :
    v ∈ Submodule.span (ZMod 2) (Set.range fun j : Fin bs.length => natToVec nbits (bs[j.val]'j.isLt)) ↔
      ∃ idx < 2 ^ bs.length, v = natToVec nbits (xorList bs idx 0) := by
  constructor
  · intro hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    rcases hv with ⟨c, rfl⟩
    refine ⟨vecToNat c, vecToNat_lt c, ?_⟩
    rw [natToVec_xorList]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcj : c j = if (vecToNat c).testBit j.val then (1 : ZMod 2) else 0 := by
      have := congrFun (natToVec_vecToNat c) j
      simpa [natToVec] using this.symm
    rw [hcj]
  · rintro ⟨idx, _, rfl⟩
    rw [natToVec_xorList]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem checkD3HomRref_sound {d : ℕ} {Ss tris ker pivs dual frees fcombs wits : List Nat}
    (hchk : checkD3HomRref d Ss tris ker pivs dual frees fcombs wits = true)
    {v : Fin (Ss.length * d) → ZMod 2}
    (hAnn : ∀ tri, tripleOrdered d tri = true → tri < 4096 →
      dotProduct (natToVec (Ss.length * d) (packD3Row d Ss tri)) v = 0) :
    ∃ idx < 2 ^ ker.length, v = natToVec (Ss.length * d) (xorList ker idx 0) := by
  unfold checkD3HomRref at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨htris, hkerLt⟩, ⟨⟨hwLen, hwOk⟩, hRref⟩⟩
  have hkerLt' : ∀ b ∈ ker, b < 2 ^ (Ss.length * d) := fun b hb => by
    have := List.all_eq_true.mp hkerLt b hb
    simpa [Nat.shiftLeft_eq] using this
  have hDualAnn : ∀ E ∈ dual, dotProduct (natToVec (Ss.length * d) E) v = 0 := by
    intro E hE
    obtain ⟨idx, hidx, hE_eq⟩ := List.getElem_of_mem hE
    have hpair : (E, wits[idx]'(by omega)) ∈ dual.zip wits :=
      List.mem_iff_getElem.mpr ⟨idx, by simp [hwLen, hidx], by simp [hE_eq]⟩
    have hEq := beq_iff_eq.mp (List.all_eq_true.mp hwOk _ hpair)
    dsimp only at hEq
    rw [← hEq, natToVec_xorList, sum_dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_dotProduct]
    have htr : tris[j.val]'(by simpa using j.isLt) ∈ tris := List.getElem_mem (by simpa using j.isLt)
    have hord_lt := List.all_eq_true.mp htris _ htr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hord_lt
    have hget : (tris.map (packD3Row d Ss))[j.val]'j.isLt = packD3Row d Ss (tris[j.val]'(by simpa using j.isLt)) :=
      List.getElem_map _
    rw [hget, hAnn _ hord_lt.1 hord_lt.2, smul_zero]
  exact (mem_span_range_natToVec_iff hkerLt').mp (checkRrefDual_sound hRref hDualAnn)

theorem checkD3PartSol_sound {d : ℕ} {Ss : List Nat} {rhsFn : Nat → Bool} {part : Nat}
    (hpart : checkD3PartSol d Ss rhsFn part = true)
    {tri : ℕ} (htri : tripleOrdered d tri = true) (htriLt : tri < 4096) :
    dotProduct (natToVec (Ss.length * d) (packD3Row d Ss tri)) (natToVec (Ss.length * d) part) =
      if rhsFn tri then 1 else 0 := by
  have ht := htri
  unfold tripleOrdered at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  rcases ht with ⟨⟨hab, hbc⟩, hcd⟩
  have h15 : (15 : ℕ) = 2 ^ 4 - 1 := by decide
  have htri_eq : (tri &&& 15) ||| (((tri >>> 4) &&& 15) <<< 4) ||| (((tri >>> 8) &&& 15) <<< 8) = tri := by
    apply Nat.eq_of_testBit_eq; intro k
    simp only [h15, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one]
    by_cases hk4 : k < 4
    · simp [hk4, show ¬ (4 ≤ k) by omega, show ¬ (8 ≤ k) by omega]
    · by_cases hk8 : k < 8
      · simp [hk4, show 4 ≤ k by omega, show k - 4 < 4 by omega,
          show 4 + (k - 4) = k by omega, show ¬ (8 ≤ k) by omega]
      · by_cases hk12 : k < 12
        · simp [hk4, show 4 ≤ k by omega, show ¬ (k - 4 < 4) by omega,
            show 8 ≤ k by omega, show k - 8 < 4 by omega, show 8 + (k - 8) = k by omega]
        · have hpow : 4096 ≤ 2 ^ k := by
            change 2 ^ 12 ≤ 2 ^ k; exact Nat.pow_le_pow_right (by omega) (by omega)
          have hzf : tri.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le htriLt hpow)
          simp [hk4, hzf, show 4 ≤ k by omega, show ¬ (k - 4 < 4) by omega,
            show 8 ≤ k by omega, show ¬ (k - 8 < 4) by omega]
  have hcall := allTriplesBound_sound d _ hpart (tri &&& 15) ((tri >>> 4) &&& 15) ((tri >>> 8) &&& 15) hab hbc hcd
  simp only [beq_iff_eq, htri_eq] at hcall
  rw [← parityNat_and_eq_dotProduct, hcall]

theorem checkD3AffRref_sound {d : ℕ} {Ss tris ker pivs dual frees fcombs wits : List Nat}
    {rhsFn : Nat → Bool} {part : Nat}
    (hpart : checkD3PartSol d Ss rhsFn part = true)
    (hchk : checkD3HomRref d Ss tris ker pivs dual frees fcombs wits = true)
    {v : Fin (Ss.length * d) → ZMod 2}
    (hEq : ∀ tri, tripleOrdered d tri = true → tri < 4096 →
      dotProduct (natToVec (Ss.length * d) (packD3Row d Ss tri)) v = if rhsFn tri then 1 else 0) :
    ∃ idx < 2 ^ ker.length, v = natToVec (Ss.length * d) (part ^^^ xorList ker idx 0) := by
  have hAnn : ∀ tri, tripleOrdered d tri = true → tri < 4096 →
      dotProduct (natToVec (Ss.length * d) (packD3Row d Ss tri)) (v + natToVec (Ss.length * d) part) = 0 := by
    intro tri htri hlt
    rw [dotProduct_add, hEq tri htri hlt, checkD3PartSol_sound hpart htri hlt, MulMCFiniteLadder.z2_add_self]
  obtain ⟨idx, hidx, hv⟩ := checkD3HomRref_sound hchk hAnn
  refine ⟨idx, hidx, ?_⟩
  rw [natToVec_xor]
  funext k
  have hk := congrFun hv k
  simp only [Pi.add_apply] at hk ⊢
  have h2 := MulMCFiniteLadder.z2_add_self (natToVec (Ss.length * d) part k)
  calc v k = (v k + natToVec (Ss.length * d) part k) + natToVec (Ss.length * d) part k := by
        rw [add_assoc, h2, add_zero]
    _ = natToVec (Ss.length * d) (xorList ker idx 0) k + natToVec (Ss.length * d) part k := by rw [hk]
    _ = _ := add_comm _ _

/-- Affine-shifted edge truth table `eTT ⊕ S0` over all `m < 2^r1`. -/
def shiftEdgeTT (d allOnes : Nat) (eTT : List (List Nat)) (S0 : Nat) : List (List Nat) :=
  (List.range d).map fun i =>
    let row := eTT.getD i []
    (List.range d).map fun j =>
      let e := row.getD j 0
      if matBit S0 i j then allOnes ^^^ e else e

theorem shiftEdgeTT_testBit {d r1 : ℕ} {bP : List Nat} (hb : bP.length = r1) (S0 : Nat)
    {i j x : ℕ} (hi : i < d) (hj : j < d) (hx : x < 2 ^ r1) :
    (((shiftEdgeTT d ((1 <<< (1 <<< r1)) - 1) (mkEdgeTT d bP ((List.range r1).map (bitTT r1))) S0).getD i []).getD j 0).testBit x =
      matBit (xorList bP x 0 ^^^ S0) i j := by
  unfold shiftEdgeTT
  let rowFn : ℕ → List Nat := fun i =>
    let row := (mkEdgeTT d bP ((List.range r1).map (bitTT r1))).getD i []
    (List.range d).map fun j =>
      let e := row.getD j 0
      if matBit S0 i j then ((1 <<< (1 <<< r1)) - 1) ^^^ e else e
  change ((((List.range d).map rowFn).getD i []).getD j 0).testBit x = _
  have hrow_i : ((List.range d).map rowFn).getD i [] = rowFn i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]; simp
  rw [hrow_i]
  have hrow_len : (rowFn i).length = d := by simp [rowFn]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hrow_len]; exact hj)]
  simp only [Option.getD_some, rowFn, List.getElem_map, List.getElem_range]
  have hxN : x < 1 <<< r1 := by simpa [Nat.shiftLeft_eq] using hx
  have hall : (((1 <<< (1 <<< r1)) - 1)).testBit x = true := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hxN
  have hmk := mkEdgeTT_testBit hb hi hj hx
  cases hs : matBit S0 i j
  · simp only [Bool.false_eq_true, ↓reduceIte, hmk]
    unfold matBit at hs ⊢; rw [Nat.testBit_xor, hs, Bool.xor_false]
  · simp only [↓reduceIte, Nat.testBit_xor, hall, hmk]
    unfold matBit at hs ⊢; rw [Nat.testBit_xor, hs]; cases (xorList bP x 0).testBit ((i <<< 4) + j) <;> decide

theorem pf4TT_shift_testBit {d r1 : ℕ} {bP : List Nat} (hb : bP.length = r1) (S0 : Nat)
    {q x : ℕ} (hq : quadValid d q = true) (hx : x < 2 ^ r1) :
    (if (pf4TT (shiftEdgeTT d ((1 <<< (1 <<< r1)) - 1)
        (mkEdgeTT d bP ((List.range r1).map (bitTT r1))) S0) q).testBit x then (1 : ZMod 2) else 0) =
    pfaff4 (natToAltMat d (xorList bP x 0 ^^^ S0))
      ⟨q &&& 15, by simp only [quadValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.1.1⟩
      ⟨(q >>> 4) &&& 15, by simp only [quadValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.1.2⟩
      ⟨(q >>> 8) &&& 15, by simp only [quadValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.2⟩
      ⟨(q >>> 12) &&& 15, by simp only [quadValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.2⟩ := by
  have hq' := hq
  simp only [quadValid, Bool.and_eq_true, decide_eq_true_eq] at hq'
  rcases hq' with ⟨⟨⟨ha, hb'⟩, hc⟩, he⟩
  have hxor : ∀ p r : Bool, (if xor p r = true then (1 : ZMod 2) else 0) =
      (if p = true then 1 else 0) + (if r = true then 1 else 0) := by decide
  have hand : ∀ p r : Bool, (if (p && r) = true then (1 : ZMod 2) else 0) =
      (if p = true then 1 else 0) * (if r = true then 1 else 0) := by decide
  unfold pf4TT pfaff4
  simp only [Nat.testBit_xor, Nat.testBit_and, natToAltMat, Matrix.of_apply, hxor, hand]
  rw [shiftEdgeTT_testBit hb S0 ha hb' hx, shiftEdgeTT_testBit hb S0 hc he hx,
      shiftEdgeTT_testBit hb S0 ha hc hx, shiftEdgeTT_testBit hb S0 hb' he hx,
      shiftEdgeTT_testBit hb S0 ha he hx, shiftEdgeTT_testBit hb S0 hb' hc hx]

theorem pf6TT_shift_testBit {d r1 : ℕ} {bP : List Nat} (hb : bP.length = r1) (S0 : Nat)
    {q x : ℕ} (hq : hexValid d q = true) (hx : x < 2 ^ r1) :
    (if (pf6TT (shiftEdgeTT d ((1 <<< (1 <<< r1)) - 1)
        (mkEdgeTT d bP ((List.range r1).map (bitTT r1))) S0) q).testBit x then (1 : ZMod 2) else 0) =
    pfaff6 (natToAltMat d (xorList bP x 0 ^^^ S0))
      ⟨q &&& 15, by simp only [hexValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.1.1.1.1⟩
      ⟨(q >>> 4) &&& 15, by simp only [hexValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.1.1.1.2⟩
      ⟨(q >>> 8) &&& 15, by simp only [hexValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.1.1.2⟩
      ⟨(q >>> 12) &&& 15, by simp only [hexValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.1.2⟩
      ⟨(q >>> 16) &&& 15, by simp only [hexValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.2⟩
      ⟨(q >>> 20) &&& 15, by simp only [hexValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.2⟩ := by
  have hq' := hq
  simp only [hexValid, Bool.and_eq_true, decide_eq_true_eq] at hq'
  rcases hq' with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  have hxor : ∀ p r : Bool, (if xor p r = true then (1 : ZMod 2) else 0) =
      (if p = true then 1 else 0) + (if r = true then 1 else 0) := by decide
  have hand : ∀ p r : Bool, (if (p && r) = true then (1 : ZMod 2) else 0) =
      (if p = true then 1 else 0) * (if r = true then 1 else 0) := by decide
  unfold pf6TT pfaff6 pfaff4
  simp only [Nat.testBit_xor, Nat.testBit_and, natToAltMat, Matrix.of_apply, hxor, hand]
  rw [shiftEdgeTT_testBit hb S0 h0 h1 hx, shiftEdgeTT_testBit hb S0 h0 h2 hx,
      shiftEdgeTT_testBit hb S0 h0 h3 hx, shiftEdgeTT_testBit hb S0 h0 h4 hx,
      shiftEdgeTT_testBit hb S0 h0 h5 hx, shiftEdgeTT_testBit hb S0 h1 h2 hx,
      shiftEdgeTT_testBit hb S0 h1 h3 hx, shiftEdgeTT_testBit hb S0 h1 h4 hx,
      shiftEdgeTT_testBit hb S0 h1 h5 hx, shiftEdgeTT_testBit hb S0 h2 h3 hx,
      shiftEdgeTT_testBit hb S0 h2 h4 hx, shiftEdgeTT_testBit hb S0 h2 h5 hx,
      shiftEdgeTT_testBit hb S0 h3 h4 hx, shiftEdgeTT_testBit hb S0 h3 h5 hx,
      shiftEdgeTT_testBit hb S0 h4 h5 hx]

/-! ### 3.2 `Tier2ProfileCert` Structures & Pure-`Bool` Kernel Checker -/

/-- Type-F witness for one nonzero `qy ∈ Q_trap` in a Cubic profile. -/
inductive CubicTFWit where
  | deg4 (wits : List (List Nat))
  | hk (rk2Idx : Nat) (sel : List (Nat × Nat)) (ker pivs dual frees fcombs wits : List Nat)

/-- Type-F witness for one nonzero `qy ∈ Q_trap` in a Plane profile. -/
inductive PlaneTFWit where
  | deg4 (wits : List (List Nat))
  | hkPlane (rk2Idx side quad : Nat)

/-- Branch 1a (`qB = q2`) entry for one nonzero `mVec ∈ ker(q2)`. -/
structure SameK2Entry where
  mVec : Nat
  pf6Hexes : List Nat
  pf4kerExcs : List (Nat × Nat × Nat)

/-- Branch 1b (`qB ≠ q2`) entry for one `qB ∈ Q_trap \ {0, q2}`. -/
structure CubicB1Entry where
  qBIdx : Nat
  tris : List Nat
  ker : List Nat
  pivs : List Nat
  dual : List Nat
  frees : List Nat
  fcombs : List Nat
  wits : List Nat
  solWits : List (Nat × ResidueWit)

/-- Branch 2a (`deg4(q3,q4) = 0`, `q2 ∈ span{q3,q4}`) entry. -/
structure CubicB2aEntry where
  qOth : Nat
  part : Nat
  tris : List Nat
  ker : List Nat
  pivs : List Nat
  dual : List Nat
  frees : List Nat
  fcombs : List Nat
  wits : List Nat
  solWits : List (Nat × List Nat × List (Nat × Nat × Nat))

/-- Branch 2b (`deg4(q3,q4) = 0`, `q2 ∉ span{q3,q4}`) entry. -/
structure CubicB2bEntry where
  q3 : Nat
  q4 : Nat
  part : Nat
  tris : List Nat
  ker : List Nat
  pivs : List Nat
  dual : List Nat
  frees : List Nat
  fcombs : List Nat
  wits : List Nat
  solWits : List (Nat × ResidueWit)

/-- Complete certificate for one Cubic profile `q2 = xorList rk2Masks idx` (`idx ∈ 1..7`). -/
structure CubicProfCert where
  idx : Nat
  qprime : List Nat
  qtDual : List Nat
  tfWits : List CubicTFWit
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

/-- Branch 4a (`b4Same`: identical 2-plane `{q1, q2, q1 ^^^ q2}`) data. -/
structure PlaneB4Same where
  tris : List Nat
  ker : List Nat
  pivs : List Nat
  dual : List Nat
  frees : List Nat
  fcombs : List Nat
  wits : List Nat
  solWits : List (Nat × ResidueWit)

/-- Branch 4b (`b4Inter1`: 2-plane intersecting `{q1, q2, q1 ^^^ q2}` in `{qa}`). -/
structure PlaneB4Inter1 where
  qa : Nat
  qb : Nat
  qd : Nat
  part : Nat
  tris : List Nat
  ker : List Nat
  pivs : List Nat
  dual : List Nat
  frees : List Nat
  fcombs : List Nat
  wits : List Nat
  solWits : List (Nat × ResidueWit)

/-- Complete certificate for one canonical Plane profile `(i1, i2)` (`1 ≤ i1 < i2 < i1 ^^^ i2 ≤ 7`). -/
structure PlaneProfCert where
  i1 : Nat
  i2 : Nat
  qprime : List Nat
  qtDual : List Nat
  tfWits : List PlaneTFWit
  quadsSep : List Nat
  b4Same : PlaneB4Same
  b4Inter1 : List PlaneB4Inter1

/-- Complete Tier-2 per-profile certificate (for `dim(Q*) = 3`). -/
structure Tier2ProfileCert where
  d : Nat
  r1 : Nat
  basisS : List Nat
  rk2Basis : List (Nat × Nat × Nat)
  m4 : List Nat
  m6 : List Nat
  case1 : Case1Cert
  cubicProfs : List CubicProfCert
  planeProfs : List PlaneProfCert

def canonicalPlanePairs : List (Nat × Nat) :=
  [(1, 2), (1, 4), (1, 6), (2, 4), (2, 5), (3, 4), (3, 5)]

def samePlane3 (a b x y : Nat) : Bool :=
  (x == a || x == b || x == (a ^^^ b)) && (y == a || y == b || y == (a ^^^ b))

def checkDeg4TFWits (d : Nat) (basisS qtDual : List Nat) (S_qy : Nat) (wits : List (List Nat)) : Bool :=
  wits.length == qtDual.length &&
  (qtDual.zip wits).all fun (dj, qs) =>
    qs.all (quadOrdered d) &&
    qs.foldl (fun acc q =>
      acc ^^^ deg4RowBitmask S_qy (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) basisS 1 0) 0 == dj

def checkCubicProf (c : Tier2ProfileCert) (eTT : List (List Nat)) (bitTTs : List Nat)
    (allOnes : Nat) (cp : CubicProfCert) : Bool :=
  let limR1 := 1 <<< c.r1
  let limD := 1 <<< c.d
  let maskD := limD - 1
  let rk2Masks := c.rk2Basis.map (·.1)
  let q2 := xorList rk2Masks cp.idx 0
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
      | .hk rk2Idx sel ker pivs dual frees fcombs wits =>
          rk2Idx < c.rk2Basis.length &&
          let (mR, α, β) := c.rk2Basis.getD rk2Idx (0, 0, 0)
          qy == mR &&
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
        let r0 := d2QuadMulLin c.d S_q2 l1 ^^^ d2QuadMulLin c.d S_qB lB
        checkResidueWit c.d c.r1 c.basisS cp.qtDual r0 [l1, lB] wit
  let sp := (spanList qt [0]).tail!
  let okB2Planes :=
    cp.quadsNz.all (quadOrdered c.d) &&
    sp.all fun q3 => sp.all fun q4 =>
      !(q3 < q4 && q4 < (q3 ^^^ q4)) ||
      cp.quadsNz.any (fun q => deg4Packed (xorList c.basisS q3 0) (xorList c.basisS q4 0)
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
        let r0 := (S3 &&& S4) ^^^ d2QuadMulLin c.d S_q2 l1 ^^^ d2QuadMulLin c.d S4 l3 ^^^
          d2QuadMulLin c.d S3 l4 ^^^ wedgePacked c.d l3 l4
        checkResidueWit c.d c.r1 c.basisS cp.qtDual r0 [l1] wit
  okQt && okTF && okSame && okB1 && okB2Planes && okB2a && okB2b

def checkPlaneProf (c : Tier2ProfileCert) (bitTTs : List Nat)
    (allOnes : Nat) (pp : PlaneProfCert) : Bool :=
  let limR1 := 1 <<< c.r1
  let maskD := (1 <<< c.d) - 1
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
      | .hkPlane rk2Idx side quad =>
          rk2Idx < c.rk2Basis.length &&
          let (mR, α, β) := c.rk2Basis.getD rk2Idx (0, 0, 0)
          qy == mR &&
          (side == 0 || side == 1) &&
          quadOrdered (c.d - 1) quad &&
          let hS := if side == 0 then α else β
          deg4Packed (hypRestrictAlt c.d S1 hS) (hypRestrictAlt c.d S2 hS)
            (quad &&& 15) ((quad >>> 4) &&& 15) ((quad >>> 8) &&& 15) ((quad >>> 12) &&& 15)
  let sp := (spanList qt [0]).tail!
  let okSep :=
    pp.quadsSep.all (quadOrdered c.d) &&
    pp.quadsSep.any (fun q => deg4Packed S1 S2 (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15)) &&
    sp.all fun q3 => sp.all fun q4 =>
      !(q3 < q4 && q4 < (q3 ^^^ q4)) ||
      pp.quadsSep.any (fun q =>
        deg4Packed (xorList c.basisS q3 0) (xorList c.basisS q4 0)
          (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) !=
        deg4Packed S1 S2 (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15)) ||
      samePlane3 q1 q2 q3 q4 ||
      pp.b4Inter1.any (fun e => samePlane3 e.qa e.qd q3 q4)
  let s := pp.b4Same
  let okSame :=
    checkD3HomRref c.d [S2, S1] s.tris s.ker s.pivs s.dual s.frees s.fcombs s.wits &&
    (spanList s.ker [0]).tail!.all (fun sol => s.solWits.any (fun p => p.1 == sol)) &&
    s.solWits.all fun (sol, wit) =>
      let m1 := sol &&& maskD
      let m2 := (sol >>> c.d) &&& maskD
      let r0 := d2QuadMulLin c.d S2 m1 ^^^ d2QuadMulLin c.d S1 m2
      checkResidueWit c.d c.r1 c.basisS pp.qtDual r0 [m1, m2] wit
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
        let l1 := (sol >>> c.d) &&& maskD
        let l3 := (sol >>> (2 * c.d)) &&& maskD
        let r0 := (Sa &&& Sb) ^^^ (Sa &&& Sd) ^^^ d2QuadMulLin c.d Sa m2 ^^^
          d2QuadMulLin c.d Sb l1 ^^^ d2QuadMulLin c.d Sd l3 ^^^ wedgePacked c.d l1 m2
        checkResidueWit c.d c.r1 c.basisS pp.qtDual r0 [l1 ^^^ l3] wit
  okQt && okTF && okSep && okSame && okInter1

/-- Complete pure-`Bool` checker for a `Tier2ProfileCert`. -/
def checkTier2ProfileCert (c : Tier2ProfileCert) : Bool :=
  if !(0 < c.d && c.d ≤ 12 && 0 < c.r1 && c.r1 ≤ 12 && c.basisS.length == c.r1 && c.rk2Basis.length == 3) then false
  else if !c.basisS.all (isPackedAltMat c.d) then false
  else
    let limR1 := 1 <<< c.r1
    let limD := 1 <<< c.d
    let maskD := limD - 1
    let allOnes := (1 <<< limR1) - 1
    let bitTTs := (List.range c.r1).map (bitTT c.r1)
    let eTT := mkEdgeTT c.d c.basisS bitTTs
    let nonZeroTT := eTT.foldl (fun acc row => row.foldl (fun a x => a ||| x) acc) 0
    if nonZeroTT != allOnes ^^^ 1 then false
    else
      let rk2Masks := c.rk2Basis.map (·.1)
      let qstarTT := spanTT rk2Masks
      let okRk2 := c.rk2Basis.all fun (cj, aj, bj) =>
        cj < limR1 && 0 < aj && aj < limD && 0 < bj && bj < limD &&
        xorList c.basisS cj 0 == wedgePacked c.d aj bj
      let covM4 := c.m4.foldl (fun acc q => acc ||| pf4TT eTT q) 0
      if !(okRk2 && c.m4.all (quadValid c.d) && ((covM4 ||| qstarTT) == allOnes)) then false
      else if !c.m6.all (hexValid c.d) then false
      else
        let covM6 := c.m6.foldl (fun acc q => acc ||| pf6TT eTT q) 0
        let okCase1 := match c.case1 with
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
        if !okCase1 then false
        else if !(c.cubicProfs.length == 7 &&
            ((List.range 7).zip c.cubicProfs).all (fun (k, cp) => cp.idx == k + 1 && checkCubicProf c eTT bitTTs allOnes cp)) then false
        else if !(c.planeProfs.length == 7 &&
            (canonicalPlanePairs.zip c.planeProfs).all (fun ((i1, i2), pp) => pp.i1 == i1 && pp.i2 == i2 && checkPlaneProf c bitTTs allOnes pp)) then false
        else true

/-- Pure-`Bool` matcher checking `c.basisS` spans `rawRestrictedMulAlts na nb h`. -/
def checkRestrictedMulMatchT2 (na nb : ℕ) (h : Option ℕ) (c : Tier2ProfileCert)
    (basisCoords outCoords : List Nat) : Bool :=
  let dSub := match h with | none => na + nb | some _ => na + nb - 1
  let rawAlts := rawRestrictedMulAlts na nb h
  c.d == dSub &&
  basisCoords.length == c.basisS.length &&
  (c.basisS.zip basisCoords).all (fun (S, m) => xorList rawAlts m 0 == S) &&
  outCoords.length == rawAlts.length &&
  (rawAlts.zip outCoords).all (fun (R, m) => xorList c.basisS m 0 == R)

/-! ### 3.3 Soundness Engine for `Tier2ProfileCert` (`oneSlackSealed_of_tier2ProfileCert`) -/

def t2AmbientSubspace (c : Tier2ProfileCert) : Submodule (ZMod 2) (F2Fun c.d) :=
  affineSubspace c.d ⊔ Submodule.span (ZMod 2)
    (Set.range fun j : Fin c.basisS.length => quadFunOfAlt (natToAltMat c.d c.basisS[j.val]))

def t2QstarP (c : Tier2ProfileCert) : List Nat :=
  (c.rk2Basis.map (·.1)).map (fun m => xorList c.basisS m 0)

def t2QstarSpace (c : Tier2ProfileCert) : Submodule (ZMod 2) (F2Fun c.d) :=
  affineSubspace c.d ⊔ Submodule.span (ZMod 2)
    (Set.range fun j : Fin (t2QstarP c).length => quadFunOfAlt (natToAltMat c.d (t2QstarP c)[j.val]))

def t2QtP (c : Tier2ProfileCert) (qprime : List Nat) : List Nat :=
  ((c.rk2Basis.map (·.1)) ++ qprime).map (fun m => xorList c.basisS m 0)

def t2QtrapSpace (c : Tier2ProfileCert) (qprime : List Nat) : Submodule (ZMod 2) (F2Fun c.d) :=
  affineSubspace c.d ⊔ Submodule.span (ZMod 2)
    (Set.range fun j : Fin (t2QtP c qprime).length =>
      quadFunOfAlt (natToAltMat c.d (t2QtP c qprime)[j.val]))

private theorem t2_mem_quadSpan_iff {d : ℕ} (xs : List Nat) (f : F2Fun d) :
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

private theorem t2_mem_ambient_iff (c : Tier2ProfileCert) (hbLen : c.basisS.length = c.r1) (f : F2Fun c.d) :
    f ∈ t2AmbientSubspace c ↔
    ∃ m < 2 ^ c.r1, ∃ a ∈ affineSubspace c.d,
      f = quadFunOfAlt (natToAltMat c.d (xorList c.basisS m 0)) + a := by
  unfold t2AmbientSubspace
  rw [t2_mem_quadSpan_iff, hbLen]

private theorem t2_inj (c : Tier2ProfileCert) (hbLen : c.basisS.length = c.r1)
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

private theorem t2_coord_unique (c : Tier2ProfileCert)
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

private theorem t2_altMat_of_rep (c : Tier2ProfileCert)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    {f a : F2Fun c.d} {m : ℕ} (ha : a ∈ affineSubspace c.d)
    (hf : f = quadFunOfAlt (natToAltMat c.d (xorList c.basisS m 0)) + a) :
    altMat f = natToAltMat c.d (xorList c.basisS m 0) := by
  rw [hf, altMat_add, altMat_eq_zero_of_affine ha, add_zero,
      altMat_quadFunOfAlt (isAltMat_xorList hbAlt m)]

private theorem t2_rk2Closure_eq_qstar (c : Tier2ProfileCert) (hd : c.d ≤ 16)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hokRk2 : c.rk2Basis.all (fun (cj, aj, bj) =>
      cj < (1 <<< c.r1) && 0 < aj && aj < (1 <<< c.d) && 0 < bj && bj < (1 <<< c.d) &&
      xorList c.basisS cj 0 == wedgePacked c.d aj bj) = true)
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : (c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1))) = (1 <<< (1 <<< c.r1)) - 1) :
    rk2Closure (t2AmbientSubspace c) = t2QstarSpace c := by
  have hqlen : (t2QstarP c).length = c.rk2Basis.length := by simp [t2QstarP]
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro f ⟨hfA, a, b, ha, hb, rfl⟩
    obtain ⟨m, hm, aff, haff, hrep⟩ := (t2_mem_ambient_iff c hbLen (a * b)).mp hfA
    have halt := t2_altMat_of_rep c hbAlt haff hrep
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
      rw [SetLike.mem_coe, t2_mem_quadSpan_iff]
      refine ⟨idx, by simpa [t2QstarP] using hidx, aff, haff, ?_⟩
      rw [hrep, t2QstarP, xorList_xorList_map]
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
    have hget : (t2QstarP c)[j.val]'j.isLt = xorList c.basisS cj 0 := by
      simp [t2QstarP, hrel]
    have hprod_eq : quadFunOfAlt (natToAltMat c.d ((t2QstarP c)[j.val]'j.isLt)) =
        linForm (natToVec c.d aj) * linForm (natToVec c.d bj) +
        linForm (hadamardVec (natToVec c.d aj) (natToVec c.d bj)) := by
      rw [hget, hSj, natToAltMat_wedgePacked hd haj hbj, linForm_mul_linForm_eq, add_assoc, f2fun_add_self, add_zero]
    have hq_memA : quadFunOfAlt (natToAltMat c.d ((t2QstarP c)[j.val]'j.isLt)) ∈ t2AmbientSubspace c := by
      rw [t2_mem_ambient_iff c hbLen]
      exact ⟨cj, hcj, 0, Submodule.zero_mem _, by rw [hget, add_zero]⟩
    have hprod_memA : linForm (natToVec c.d aj) * linForm (natToVec c.d bj) ∈ t2AmbientSubspace c := by
      have : linForm (natToVec c.d aj) * linForm (natToVec c.d bj) =
          quadFunOfAlt (natToAltMat c.d ((t2QstarP c)[j.val]'j.isLt)) +
          linForm (hadamardVec (natToVec c.d aj) (natToVec c.d bj)) := by
        rw [hprod_eq, add_assoc, f2fun_add_self, add_zero]
      rw [this]
      exact Submodule.add_mem _ hq_memA (Submodule.mem_sup_left (linForm_mem_affineSubspace _))
    dsimp only; rw [SetLike.mem_coe, hprod_eq]
    exact Submodule.add_mem _
      (Submodule.mem_sup_right (Submodule.subset_span ⟨hprod_memA, _, _, linForm_mem_affineSubspace _, linForm_mem_affineSubspace _, rfl⟩))
      (Submodule.mem_sup_left (linForm_mem_affineSubspace _))

private theorem t2_qtrap_le_ambient (c : Tier2ProfileCert) (qprime : List Nat) :
    t2QtrapSpace c qprime ≤ t2AmbientSubspace c := by
  apply sup_le le_sup_left
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  have hget : (t2QtP c qprime)[j.val]'j.isLt =
      xorList c.basisS ((c.rk2Basis.map (·.1) ++ qprime)[j.val]'(by simpa [t2QtP] using j.isLt)) 0 :=
    List.getElem_map _
  dsimp only; rw [SetLike.mem_coe, hget]
  exact Submodule.mem_sup_right (quadFunOfAlt_xorList_mem_span c.basisS _)

private theorem t2_qstar_le_qtrap (c : Tier2ProfileCert) (qprime : List Nat) :
    t2QstarSpace c ≤ t2QtrapSpace c qprime := by
  apply sup_le le_sup_left
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  have hj_lt : j.val < (c.rk2Basis.map (·.1)).length := by
    simpa [t2QstarP] using j.isLt
  have hj_qt : j.val < (t2QtP c qprime).length := by
    rw [t2QtP, List.length_map, List.length_append]
    omega
  have hget : (t2QtP c qprime)[j.val]'hj_qt = (t2QstarP c)[j.val]'j.isLt := by
    have h1 : (t2QtP c qprime)[j.val]'hj_qt =
        xorList c.basisS ((c.rk2Basis.map (·.1) ++ qprime)[j.val]'(by rw [List.length_append]; omega)) 0 :=
      List.getElem_map _
    have h2 : (t2QstarP c)[j.val]'j.isLt =
        xorList c.basisS ((c.rk2Basis.map (·.1))[j.val]'hj_lt) 0 :=
      List.getElem_map _
    rw [h1, h2, List.getElem_append_left hj_lt]
  dsimp only; rw [SetLike.mem_coe, ← hget]
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨j.val, hj_qt⟩, rfl⟩)

private theorem t2_qtrap_iff (c : Tier2ProfileCert) (qprime qtDual : List Nat)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hQpLt : ∀ m ∈ qprime, m < 2 ^ c.r1)
    (hDualEq : qtDual.foldl (fun acc H => acc &&& (((1 <<< (1 <<< c.r1)) - 1) ^^^ xorList ((List.range c.r1).map (bitTT c.r1)) H 0))
        ((1 <<< (1 <<< c.r1)) - 1) = spanTT (c.rk2Basis.map (·.1) ++ qprime)) :
    ∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 →
      f ∈ t2AmbientSubspace c → altMat f = natToAltMat c.d (xorList c.basisS m 0) →
      (f ∈ t2QtrapSpace c qprime ↔ (spanTT (c.rk2Basis.map (·.1) ++ qprime)).testBit m = true) ∧
      (f ∈ t2QtrapSpace c qprime ↔ ∀ H ∈ qtDual, parityNat c.r1 (H &&& m) false = false) ∧
      (f ∈ t2QstarSpace c ↔ (spanTT (c.rk2Basis.map (·.1))).testBit m = true) := by
  intro f m hm hfA halt
  have hqt_lt : ∀ x ∈ c.rk2Basis.map (·.1) ++ qprime, x < 2 ^ c.r1 := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · exact hRk2Lt x h1
    · exact hQpLt x h2
  have hqtrap_span : f ∈ t2QtrapSpace c qprime ↔ (spanTT (c.rk2Basis.map (·.1) ++ qprime)).testBit m = true := by
    rw [t2QtrapSpace, t2_mem_quadSpan_iff, spanTT_testBit]
    constructor
    · rintro ⟨idx, hidx, a, ha, hrep⟩
      have hidx' : idx < 2 ^ (c.rk2Basis.map (·.1) ++ qprime).length := by
        simpa [t2QtP] using hidx
      have hrep_m : natToAltMat c.d (xorList c.basisS m 0) =
          natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1) ++ qprime) idx 0) 0) := by
        rw [← halt, hrep, altMat_add, altMat_eq_zero_of_affine ha, add_zero,
            altMat_quadFunOfAlt (isAltMat_xorList (fun S hS => by
              simp only [t2QtP, List.mem_map] at hS; rcases hS with ⟨x, _, rfl⟩; exact isAltMat_xorList hbAlt x) idx),
            t2QtP, xorList_xorList_map]
        have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
        rw [hx0, Nat.zero_xor]
      have hm_eq := t2_coord_unique c hinj hm
        (xorList_lt_two_pow _ idx 0 hqt_lt (Nat.two_pow_pos _)) hrep_m
      exact ⟨idx, hidx', hm_eq⟩
    · rintro ⟨idx, hidx, rfl⟩
      obtain ⟨m', hm', a, ha, hrep⟩ := (t2_mem_ambient_iff c hbLen f).mp hfA
      have halt' := t2_altMat_of_rep c hbAlt ha hrep
      have hm_eq := t2_coord_unique c hinj hm' hm (halt'.symm.trans halt)
      subst hm_eq
      refine ⟨idx, by simpa [t2QtP] using hidx, a, ha, ?_⟩
      rw [hrep, t2QtP, xorList_xorList_map]
      have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
      rw [hx0, Nat.zero_xor]
  have hqstar_span : f ∈ t2QstarSpace c ↔ (spanTT (c.rk2Basis.map (·.1))).testBit m = true := by
    rw [t2QstarSpace, t2_mem_quadSpan_iff, spanTT_testBit]
    constructor
    · rintro ⟨idx, hidx, a, ha, hrep⟩
      have hidx' : idx < 2 ^ (c.rk2Basis.map (·.1)).length := by simpa [t2QstarP] using hidx
      have hrep_m : natToAltMat c.d (xorList c.basisS m 0) =
          natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) idx 0) 0) := by
        rw [← halt, hrep, altMat_add, altMat_eq_zero_of_affine ha, add_zero,
            altMat_quadFunOfAlt (isAltMat_xorList (fun S hS => by
              simp only [t2QstarP, List.mem_map] at hS; rcases hS with ⟨x, _, rfl⟩; exact isAltMat_xorList hbAlt x) idx),
            t2QstarP, xorList_xorList_map]
        have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
        rw [hx0, Nat.zero_xor]
      have hm_eq := t2_coord_unique c hinj hm
        (xorList_lt_two_pow _ idx 0 hRk2Lt (Nat.two_pow_pos _)) hrep_m
      exact ⟨idx, hidx', hm_eq⟩
    · rintro ⟨idx, hidx, rfl⟩
      obtain ⟨m', hm', a, ha, hrep⟩ := (t2_mem_ambient_iff c hbLen f).mp hfA
      have halt' := t2_altMat_of_rep c hbAlt ha hrep
      have hm_eq := t2_coord_unique c hinj hm' hm (halt'.symm.trans halt)
      subst hm_eq
      refine ⟨idx, by simpa [t2QstarP] using hidx, a, ha, ?_⟩
      rw [hrep, t2QstarP, xorList_xorList_map]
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

/-! #### 3.3.2 Case 1 (`u * v ∈ Poly_2(d)`) for `Tier2ProfileCert` -/

private def t2KerLam (c : Tier2ProfileCert) (lam : Nat) : Submodule (ZMod 2) (F2Fun c.d) where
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

private theorem t2KerLam_props (c : Tier2ProfileCert)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    {lam : Nat} (hlam_pos : 0 < lam) (hlam_lt : lam < 2 ^ c.r1)
    (hlam_perp : (c.rk2Basis.map (·.1)).all (fun b => !parityNat c.r1 (lam &&& b) false) = true) :
    t2KerLam c lam ≤ t2AmbientSubspace c ∧
    t2QstarSpace c ≤ t2KerLam c lam ∧
    (∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 → f ∈ t2AmbientSubspace c →
      altMat f = natToAltMat c.d (xorList c.basisS m 0) →
      (f ∈ t2KerLam c lam ↔ parityNat c.r1 (lam &&& m) false = false)) ∧
    (∀ g : F2Fun c.d, g ∉ t2AmbientSubspace c →
      ¬ t2AmbientSubspace c ≤ t2KerLam c lam ⊔ Submodule.span (ZMod 2) {g}) := by
  have hleA : t2KerLam c lam ≤ t2AmbientSubspace c := by
    rintro f ⟨m, hm, a, ha, hrep, _⟩
    exact (t2_mem_ambient_iff c hbLen f).mpr ⟨m, hm, a, ha, hrep⟩
  have hqstar_le : t2QstarSpace c ≤ t2KerLam c lam := by
    intro f hf
    rw [t2QstarSpace, t2_mem_quadSpan_iff] at hf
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
    rw [t2QstarP, xorList_xorList_map]
    have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
    rw [hx0, Nat.zero_xor]
  refine ⟨hleA, hqstar_le, fun {f m} hm hfA halt => ?_, fun g hgA hle => ?_⟩
  · constructor
    · rintro ⟨m', hm', a', ha', hrep', hp'⟩
      have halt' := t2_altMat_of_rep c hbAlt ha' hrep'
      have heq := t2_coord_unique c hinj hm hm' (halt.symm.trans halt')
      rwa [heq]
    · intro hp
      obtain ⟨m', hm', a', ha', hrep'⟩ := (t2_mem_ambient_iff c hbLen _).mp hfA
      have halt' := t2_altMat_of_rep c hbAlt ha' hrep'
      have heq := t2_coord_unique c hinj hm hm' (halt.symm.trans halt')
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
    have hej_A : ej ∈ t2AmbientSubspace c :=
      (t2_mem_ambient_iff c hbLen ej).mpr ⟨1 <<< j, hej_lt, 0, Submodule.zero_mem _, by rw [add_zero]⟩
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
      have halt' := t2_altMat_of_rep c hbAlt ha' hrep'
      have hm_eq := t2_coord_unique c hinj hej_lt hm' (halt_ej.symm.trans halt')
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

private theorem t2_case1_sealed (c : Tier2ProfileCert) (hd : c.d ≤ 16)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hRk2Eq : rk2Closure (t2AmbientSubspace c) = t2QstarSpace c)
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
    {u v : F2Fun c.d} (hu : u ∈ rk2Closure (t2AmbientSubspace c))
    (hv : v ∈ rk2Closure (t2AmbientSubspace c))
    (hgA : u * v ∉ t2AmbientSubspace c) (hgP2 : u * v ∈ polySubspace c.d 2) :
    ∃ W : Submodule (ZMod 2) (F2Fun c.d),
      rk2Closure (t2AmbientSubspace c) ⊔ Submodule.span (ZMod 2) {u * v} ≤ W ∧
      IsMulClosedIn (t2AmbientSubspace c ⊔ Submodule.span (ZMod 2) {u * v}) W ∧
      ¬ t2AmbientSubspace c ≤ W := by
  let g := u * v
  have hA_le_P2 : t2AmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  have hqstar_le_A : t2QstarSpace c ≤ t2AmbientSubspace c := by
    rw [← hRk2Eq]
    apply sup_le le_sup_left
    apply Submodule.span_le.mpr; rintro f ⟨hfA, _⟩; exact hfA
  have huP2 : u ∈ polySubspace c.d 2 := hA_le_P2 (hqstar_le_A (hRk2Eq ▸ hu))
  have hvP2 : v ∈ polySubspace c.d 2 := hA_le_P2 (hqstar_le_A (hRk2Eq ▸ hv))
  have hg_ab : ∃ a_g b_g : F2Fun c.d, a_g ∈ affineSubspace c.d ∧ b_g ∈ affineSubspace c.d ∧ g = a_g * b_g := by
    rcases quad_prod_rigidity u v huP2 hvP2 hgP2 with h1 | ⟨α, β, cc, hlin⟩
    · exact h1
    · exfalso; apply hgA
      have hmem : α • u + β • v + cc • (1 : F2Fun c.d) ∈ t2AmbientSubspace c :=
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
        m < 2 ^ c.r1 → f ∈ t2AmbientSubspace c →
        a' ∈ affineSubspace c.d → b' ∈ affineSubspace c.d →
        f = a' * b' + g → altMat f = natToAltMat c.d (xorList c.basisS m 0) →
        parityNat c.r1 (lam &&& m) false = false) →
      ∃ W : Submodule (ZMod 2) (F2Fun c.d),
        rk2Closure (t2AmbientSubspace c) ⊔ Submodule.span (ZMod 2) {g} ≤ W ∧
        IsMulClosedIn (t2AmbientSubspace c ⊔ Submodule.span (ZMod 2) {g}) W ∧
        ¬ t2AmbientSubspace c ≤ W := by
    intro lam hlp hlt hperp hkill
    obtain ⟨hleA, hqs_le, hmem_iff, hnot_le_fn⟩ := t2KerLam_props c hbLen hbAlt hinj hRk2Lt hlp hlt hperp
    refine ⟨t2KerLam c lam ⊔ Submodule.span (ZMod 2) {g},
      sup_le (le_trans (hRk2Eq ▸ hqs_le) le_sup_left) le_sup_right, ?_, hnot_le_fn g hgA⟩
    intro x hx y hy hxyA
    have hW_P2 : t2KerLam c lam ⊔ Submodule.span (ZMod 2) {g} ≤ polySubspace c.d 2 :=
      sup_le (le_trans hleA hA_le_P2) (Submodule.span_le.mpr (by rintro _ rfl; exact hgP2))
    have hAg_P2 : t2AmbientSubspace c ⊔ Submodule.span (ZMod 2) {g} ≤ polySubspace c.d 2 :=
      sup_le hA_le_P2 (Submodule.span_le.mpr (by rintro _ rfl; exact hgP2))
    rcases quad_prod_rigidity x y (hW_P2 hx) (hW_P2 hy) (hAg_P2 hxyA) with ⟨a', b', ha', hb', hprod⟩ | ⟨α, β, cc, hlin⟩
    · rw [Submodule.mem_sup] at hxyA
      rcases hxyA with ⟨f, hfA, s, hs, hsum⟩
      rw [Submodule.mem_span_singleton] at hs
      rcases hs with ⟨γ, rfl⟩
      rcases z2_eq_zero_or_one γ with rfl | rfl
      · simp only [zero_smul, add_zero] at hsum
        have hf_rk2 : f ∈ rk2Closure (t2AmbientSubspace c) :=
          Submodule.mem_sup_right (Submodule.subset_span ⟨hfA, a', b', ha', hb', hsum.trans hprod⟩)
        rw [← hsum]; exact Submodule.mem_sup_left (hqs_le (hRk2Eq ▸ hf_rk2))
      · simp only [one_smul] at hsum
        have hf_eq : f = a' * b' + g := by
          rw [← hprod, ← hsum, add_assoc, f2fun_add_self, add_zero]
        obtain ⟨m, hm, aff, haff, hrep⟩ := (t2_mem_ambient_iff c hbLen f).mp hfA
        have halt := t2_altMat_of_rep c hbAlt haff hrep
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
private theorem t2_rebasis_pair {d : ℕ} {basisS : List Nat}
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

private theorem mem_canonicalPlanePairs_of_lt {i1 i2 : ℕ}
    (h1 : 0 < i1) (h2 : i1 < i2) (h3 : i2 < i1 ^^^ i2) (h4 : i1 ^^^ i2 < 8) :
    (i1, i2) ∈ canonicalPlanePairs := by
  have hi1 : i1 < 8 := by omega
  have hi2 : i2 < 8 := by omega
  have hfin : ∀ a b : Fin 8, 0 < a.val → a.val < b.val → b.val < a.val ^^^ b.val →
      (a.val, b.val) ∈ canonicalPlanePairs := by decide
  exact hfin ⟨i1, hi1⟩ ⟨i2, hi2⟩ h1 h2 h3

/-- Normalize any `u, v ∈ t2QstarSpace c` with `u * v ∉ polySubspace c.d 2` (and `rk2Basis.length = 3`)
to one of the 7 Cubic profiles (`idx ∈ 1..7`) or 7 canonical Plane profiles (`canonicalPlanePairs`). -/
private theorem t2_normalize_uv (c : Tier2ProfileCert)
    (hRk2Len : c.rk2Basis.length = 3)
    {u v : F2Fun c.d} (hu : u ∈ t2QstarSpace c) (hv : v ∈ t2QstarSpace c)
    (huvNotP2 : u * v ∉ polySubspace c.d 2) :
    (∃ idx : ℕ, 1 ≤ idx ∧ idx ≤ 7 ∧ ∃ l1 l2 : Fin c.d → ZMod 2,
      let q2 := xorList (c.rk2Basis.map (·.1)) idx 0
      let g' := linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) + linForm l2)
      u * v + g' ∈ t2QstarSpace c ∧ g' ∉ polySubspace c.d 2 ∧
      ∃ a b e : Fin c.d, a.val < b.val ∧ b.val < e.val ∧
        anfCoeffAt ({a, b, e} : Finset (Fin c.d))
          (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) * linForm l1) ≠ 0) ∨
    (∃ p ∈ canonicalPlanePairs, ∃ l1 l2 : Fin c.d → ZMod 2,
      let q1 := xorList (c.rk2Basis.map (·.1)) p.1 0
      let q2 := xorList (c.rk2Basis.map (·.1)) p.2 0
      let g' := (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q1 0)) + linForm l1) *
                (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) + linForm l2)
      u * v + g' ∈ t2QstarSpace c ∧ g' ∉ polySubspace c.d 2) := by
  have hQstarP2 : t2QstarSpace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  rw [t2QstarSpace, t2_mem_quadSpan_iff] at hu hv
  rcases hu with ⟨iu, hiu, au, hau, hu_eq⟩
  rcases hv with ⟨iv, hiv, av, hav, hv_eq⟩
  have hiu8 : iu < 8 := by simp [t2QstarP, hRk2Len] at hiu; omega
  have hiv8 : iv < 8 := by simp [t2QstarP, hRk2Len] at hiv; omega
  obtain ⟨cu, lu, rfl⟩ := affineSubspace_eq_const_add_linForm hau
  obtain ⟨cv, lv, rfl⟩ := affineSubspace_eq_const_add_linForm hav
  have hq_map : ∀ idx, xorList (t2QstarP c) idx 0 = xorList c.basisS (xorList (c.rk2Basis.map (·.1)) idx 0) 0 := by
    intro idx
    rw [t2QstarP, xorList_xorList_map]
    have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
    rw [hx0, Nat.zero_xor]
  rw [hq_map] at hu_eq hv_eq
  let qu := xorList (c.rk2Basis.map (·.1)) iu 0
  let qv := xorList (c.rk2Basis.map (·.1)) iv 0
  let u' : F2Fun c.d := quadFunOfAlt (natToAltMat c.d (xorList c.basisS qu 0)) + linForm lu
  let v' : F2Fun c.d := quadFunOfAlt (natToAltMat c.d (xorList c.basisS qv 0)) + linForm lv
  have hu'_mem : u' ∈ t2QstarSpace c := by
    rw [t2QstarSpace, t2_mem_quadSpan_iff]
    exact ⟨iu, hiu, linForm lu, linForm_mem_affineSubspace lu, by rw [hq_map]⟩
  have hv'_mem : v' ∈ t2QstarSpace c := by
    rw [t2QstarSpace, t2_mem_quadSpan_iff]
    exact ⟨iv, hiv, linForm lv, linForm_mem_affineSubspace lv, by rw [hq_map]⟩
  have hstrip : u * v + u' * v' ∈ t2QstarSpace c := by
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
  have hmk_cubic : ∀ (idx : ℕ), 1 ≤ idx → idx ≤ 7 → ∀ (l1 l2 : Fin c.d → ZMod 2),
      u' * v' + linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) idx 0) 0)) + linForm l2) ∈ t2QstarSpace c →
      (∃ idx' : ℕ, 1 ≤ idx' ∧ idx' ≤ 7 ∧ ∃ l1' l2' : Fin c.d → ZMod 2,
        let q2 := xorList (c.rk2Basis.map (·.1)) idx' 0
        let g' := linForm l1' * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) + linForm l2')
        u * v + g' ∈ t2QstarSpace c ∧ g' ∉ polySubspace c.d 2 ∧
        ∃ a b e : Fin c.d, a.val < b.val ∧ b.val < e.val ∧
          anfCoeffAt ({a, b, e} : Finset (Fin c.d))
            (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) * linForm l1') ≠ 0) := by
    intro idx h1 h7 l1 l2 hdiff
    let q2 := xorList (c.rk2Basis.map (·.1)) idx 0
    let g' := linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) + linForm l2)
    have hsum : u * v + g' ∈ t2QstarSpace c := by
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
    exact ⟨idx, h1, h7, l1, l2, hsum, hg'_notP2, deg3_exists_of_not_polySubspace2 hq_notP2⟩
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
      rw [hu'lin, hv'lin]
      exact linForm_mul_linForm_mem_polySubspace_two lu lv
    refine hmk_cubic iv hiv_pos (by omega) lu lv ?_
    have hx0 : xorList (c.rk2Basis.map (·.1)) 0 0 = 0 := by cases c.rk2Basis <;> rfl
    have hxb0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
    have hu'lin : u' = linForm lu := by
      dsimp only [u', qu]; rw [hiu0, hx0, hxb0, natToAltMat_zero, quadFunOfAlt_zero, zero_add]
    rw [hu'lin]
    dsimp only [v', qv]
    rw [f2fun_add_self]; exact Submodule.zero_mem _
  · by_cases hiv0 : iv = 0
    · left
      refine hmk_cubic iu (by omega) (by omega) lv lu ?_
      have hx0 : xorList (c.rk2Basis.map (·.1)) 0 0 = 0 := by cases c.rk2Basis <;> rfl
      have hxb0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
      have hv'lin : v' = linForm lv := by
        dsimp only [v', qv]; rw [hiv0, hx0, hxb0, natToAltMat_zero, quadFunOfAlt_zero, zero_add]
      rw [hv'lin, mul_comm u']
      dsimp only [u', qu]
      rw [f2fun_add_self]; exact Submodule.zero_mem _
    · by_cases hiuv : iu = iv
      · left
        refine hmk_cubic iv (by omega) (by omega) (lu + lv) lv ?_
        have heq : u' * v' + linForm (lu + lv) * v' = v' := by
          have hdiff_lin : u' + v' = linForm (lu + lv) := by
            dsimp only [u', v', qu, qv]; rw [hiuv]
            have hlin : linForm (lu + lv) = linForm lu + linForm lv := by
              funext x; simp [linForm, add_mul, Finset.sum_add_distrib]
            rw [hlin]
            funext x; simp only [Pi.add_apply]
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
        change u' * v' + linForm (lu + lv) * v' ∈ t2QstarSpace c
        rw [heq]; exact hv'_mem
      · right
        obtain ⟨i1, i2, hi1_in, hi2_in, hi1_pos, hi12, hi2x⟩ :=
          triple_min_two (by omega : 0 < iu) (by omega : 0 < iv) hiuv
        have hiu_p : iu < 2 ^ 3 := hiu8
        have hiv_p : iv < 2 ^ 3 := hiv8
        have hi1_lt : i1 < 8 := by
          rcases hi1_in with rfl | rfl | rfl <;> [omega; omega; exact Nat.xor_lt_two_pow hiu_p hiv_p]
        have hi2_lt : i2 < 8 := by
          rcases hi2_in with rfl | rfl | rfl <;> [omega; omega; exact Nat.xor_lt_two_pow hiu_p hiv_p]
        have hi12x_lt : i1 ^^^ i2 < 8 := Nat.xor_lt_two_pow (show i1 < 2 ^ 3 from hi1_lt) (show i2 < 2 ^ 3 from hi2_lt)
        have hp_mem : (i1, i2) ∈ canonicalPlanePairs :=
          mem_canonicalPlanePairs_of_lt hi1_pos hi12 hi2x hi12x_lt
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
        -- Re-base `(iu, iv)` to `(i1, i2)` in index space (`t2QstarP c`)!
        obtain ⟨la, lb, c1, c2, c3, hreb⟩ :=
          t2_rebasis_pair (basisS := t2QstarP c) hiu0 hiv0 hiuv (by omega) (by omega) (by omega) hsame_idx lu lv
        simp only [hq_map] at hreb
        let q1 := xorList (c.rk2Basis.map (·.1)) i1 0
        let q2 := xorList (c.rk2Basis.map (·.1)) i2 0
        let g' := (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q1 0)) + linForm la) *
                  (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q2 0)) + linForm lb)
        have hdiff' : u' * v' + g' ∈ t2QstarSpace c := by
          have heq : u' * v' + g' = c1 • u' + c2 • v' + constFun c3 := by
            rw [show u' * v' = g' + (c1 • u' + c2 • v' + constFun c3) from hreb]
            rw [add_comm g' _, add_assoc, f2fun_add_self, add_zero]
          rw [heq]
          exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hu'_mem) (Submodule.smul_mem _ _ hv'_mem))
            (Submodule.mem_sup_left (constFun_mem_affineSubspace _))
        have hsum : u * v + g' ∈ t2QstarSpace c := by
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

/-- Pure-`deg_4` Type-F kill: `checkDeg4TFWits` + `h * z = 0` forces `h ∈ Q_trap` (`∀ H ∈ qtDual, ⟨H, m⟩ = 0`). -/
private theorem t2_typeF_deg4_kill (c : Tier2ProfileCert)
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
private theorem t2_typeF_rk2_hyp {d : ℕ}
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

private theorem t2_triple_card {d tri : ℕ} (htri : tripleOrdered d tri = true) :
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

private theorem t2_anfCoeffAt_triple_eq_zero {d tri : ℕ} (htri : tripleOrdered d tri = true)
    {f : F2Fun d} (hf : f ∈ polySubspace d 2) :
    anfCoeffAt
      ({⟨tri &&& 15, by unfold tripleOrdered at htri; simp only [Bool.and_eq_true, decide_eq_true_eq] at htri; omega⟩,
        ⟨(tri >>> 4) &&& 15, by unfold tripleOrdered at htri; simp only [Bool.and_eq_true, decide_eq_true_eq] at htri; omega⟩,
        ⟨(tri >>> 8) &&& 15, by unfold tripleOrdered at htri; simp only [Bool.and_eq_true, decide_eq_true_eq] at htri; omega⟩} : Finset (Fin d))
      f = 0 :=
  anfCoeffAt_eq_zero_of_mem_polySubspace (by rw [t2_triple_card htri]; omega) hf

private theorem t2_quad_card {d q : ℕ} (hq : quadOrdered d q = true) :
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

private theorem t2_anfCoeffAt_quad_prod_deg4 {d S1 S2 q : ℕ}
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
  have hcard := t2_quad_card hq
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
private theorem t2_mulClosed_of_typeF_typeL {d : ℕ}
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
private theorem t2_typeF_prep (c : Tier2ProfileCert) (qprime : List Nat)
    (hbLen : c.basisS.length = c.r1)
    (hRk2Eq : rk2Closure (t2AmbientSubspace c) = t2QstarSpace c)
    {g' x₀ y₀ f : F2Fun c.d} {γ : ZMod 2}
    (hg'_notP2 : g' ∉ polySubspace c.d 2)
    (hx₀ : x₀ ∈ t2QtrapSpace c qprime) (hy₀ : y₀ ∈ t2QtrapSpace c qprime)
    (hfA : f ∈ t2AmbientSubspace c)
    (heq : (x₀ + g') * y₀ = f + γ • g') :
    f ∈ t2QtrapSpace c qprime ∨
    ∃ (k : ℕ), k < (1 <<< (c.rk2Basis.map (·.1) ++ qprime).length) - 1 ∧
      let h := f + γ • x₀
      let z := y₀ + (γ + 1) • (1 : F2Fun c.d)
      ∃ (m_h : ℕ), m_h < 2 ^ c.r1 ∧
      ∃ (a_h a_z : F2Fun c.d), a_h ∈ affineSubspace c.d ∧ a_z ∈ affineSubspace c.d ∧
        h ∈ t2AmbientSubspace c ∧ (h ∈ t2QtrapSpace c qprime → f ∈ t2QtrapSpace c qprime) ∧
        h = quadFunOfAlt (natToAltMat c.d (xorList c.basisS m_h 0)) + a_h ∧
        z = quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1) ++ qprime) (k + 1) 0) 0)) + a_z ∧
        h * z = 0 := by
  let qt := c.rk2Basis.map (·.1) ++ qprime
  let h : F2Fun c.d := f + γ • x₀
  let z : F2Fun c.d := y₀ + (γ + 1) • (1 : F2Fun c.d)
  have hA_le_P2 : t2AmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  have hhA : h ∈ t2AmbientSubspace c :=
    Submodule.add_mem _ hfA (Submodule.smul_mem _ γ (t2_qtrap_le_ambient c qprime hx₀))
  have hh_to_f : h ∈ t2QtrapSpace c qprime → f ∈ t2QtrapSpace c qprime := fun hhT => by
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
  have hzT : z ∈ t2QtrapSpace c qprime :=
    Submodule.add_mem _ hy₀ (Submodule.smul_mem _ _ (Submodule.mem_sup_left (one_mem_affineSubspace c.d)))
  rw [t2QtrapSpace, t2_mem_quadSpan_iff] at hzT
  rcases hzT with ⟨iz, hiz, a_z, ha_z, hz_rep⟩
  have hiz_lt : iz < 2 ^ qt.length := by simpa [t2QtP, qt] using hiz
  have hqt_map : xorList (t2QtP c qprime) iz 0 = xorList c.basisS (xorList qt iz 0) 0 := by
    rw [t2QtP, xorList_xorList_map]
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
        exact hg_eq ▸ hA_le_P2 (Submodule.add_mem _ hfA (t2_qtrap_le_ambient c qprime hx₀))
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
        have hh_rk2 : h ∈ rk2Closure (t2AmbientSubspace c) :=
          Submodule.mem_sup_right (Submodule.subset_span
            ⟨hhA, z + 1, q_aff, Submodule.add_mem _ hz_aff (one_mem_affineSubspace c.d), hq_aff, hh_fac⟩)
        exact t2_qstar_le_qtrap c qprime (hRk2Eq ▸ hh_rk2)
  · right
    obtain ⟨m_h, hm_h, a_h, ha_h, hh_rep⟩ := (t2_mem_ambient_iff c hbLen h).mp hhA
    refine ⟨iz - 1, ?_, m_h, hm_h, a_h, a_z, ha_h, ha_z, hhA, hh_to_f, hh_rep, ?_, hprod0⟩
    · dsimp only [qt] at hiz_lt
      simp only [Nat.shiftLeft_eq, Nat.one_mul]; omega
    · rw [show iz - 1 + 1 = iz by omega]; exact hz_rep

/-- Common Type-L canonicalization (`x₀ * y₀ = f + g'`): strips constants and reduces to either
L1 (Cubic LHS with `1 ≤ qBIdx < 2^qt.length`) or L2 (canonical Plane LHS `0 < q3 < q4 < q3 ^^^ q4`). -/
private theorem t2_typeL_canon (c : Tier2ProfileCert) (qprime : List Nat)
    {g' x₀ y₀ f : F2Fun c.d}
    (hg'_notP2 : g' ∉ polySubspace c.d 2)
    (hx₀ : x₀ ∈ t2QtrapSpace c qprime) (hy₀ : y₀ ∈ t2QtrapSpace c qprime)
    (hfA : f ∈ t2AmbientSubspace c)
    (heq : x₀ * y₀ = f + g') :
    let qt := c.rk2Basis.map (·.1) ++ qprime
    (∃ qBIdx : ℕ, 1 ≤ qBIdx ∧ qBIdx < 2 ^ qt.length ∧
      ∃ (lB ly : Fin c.d → ZMod 2) (f₂ : F2Fun c.d),
        f₂ ∈ t2AmbientSubspace c ∧ (f₂ ∈ t2QtrapSpace c qprime → f ∈ t2QtrapSpace c qprime) ∧
        linForm lB * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList qt qBIdx 0) 0)) + linForm ly) = f₂ + g') ∨
    (∃ q3 q4 : ℕ, q3 ∈ (spanList qt [0]).tail! ∧ q4 ∈ (spanList qt [0]).tail! ∧
      0 < q3 ∧ q3 < q4 ∧ q4 < q3 ^^^ q4 ∧
      ∃ (l3 l4 : Fin c.d → ZMod 2) (f₂ : F2Fun c.d),
        f₂ ∈ t2AmbientSubspace c ∧ (f₂ ∈ t2QtrapSpace c qprime → f ∈ t2QtrapSpace c qprime) ∧
        (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q3 0)) + linForm l3) *
        (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q4 0)) + linForm l4) = f₂ + g') := by
  intro qt
  have hA_le_P2 : t2AmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  have hqt_map : ∀ idx, xorList (t2QtP c qprime) idx 0 = xorList c.basisS (xorList qt idx 0) 0 := by
    intro idx
    rw [t2QtP, xorList_xorList_map]
    have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
    rw [hx0, Nat.zero_xor]
  rw [t2QtrapSpace, t2_mem_quadSpan_iff] at hx₀ hy₀
  rcases hx₀ with ⟨ix, hix, ax, hax, hx_rep⟩
  rcases hy₀ with ⟨iy, hiy, ay, hay, hy_rep⟩
  have hix_lt : ix < 2 ^ qt.length := by simpa [t2QtP, qt] using hix
  have hiy_lt : iy < 2 ^ qt.length := by simpa [t2QtP, qt] using hiy
  rw [hqt_map] at hx_rep hy_rep
  obtain ⟨cx, lx, rfl⟩ := affineSubspace_eq_const_add_linForm hax
  obtain ⟨cy, ly, rfl⟩ := affineSubspace_eq_const_add_linForm hay
  let qx := xorList qt ix 0
  let qy := xorList qt iy 0
  let x₁ : F2Fun c.d := quadFunOfAlt (natToAltMat c.d (xorList c.basisS qx 0)) + linForm lx
  let y₁ : F2Fun c.d := quadFunOfAlt (natToAltMat c.d (xorList c.basisS qy 0)) + linForm ly
  have hx₁T : x₁ ∈ t2QtrapSpace c qprime := by
    rw [t2QtrapSpace, t2_mem_quadSpan_iff]
    exact ⟨ix, hix, linForm lx, linForm_mem_affineSubspace lx, by rw [hqt_map]⟩
  have hy₁T : y₁ ∈ t2QtrapSpace c qprime := by
    rw [t2QtrapSpace, t2_mem_quadSpan_iff]
    exact ⟨iy, hiy, linForm ly, linForm_mem_affineSubspace ly, by rw [hqt_map]⟩
  let rem1 : F2Fun c.d := cy • x₁ + cx • y₁ + constFun (cx * cy)
  have hrem1T : rem1 ∈ t2QtrapSpace c qprime :=
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hx₁T) (Submodule.smul_mem _ _ hy₁T))
      (Submodule.mem_sup_left (constFun_mem_affineSubspace _))
  let f₁ : F2Fun c.d := f + rem1
  have hf₁A : f₁ ∈ t2AmbientSubspace c := Submodule.add_mem _ hfA (t2_qtrap_le_ambient c qprime hrem1T)
  have hf₁_to_f : f₁ ∈ t2QtrapSpace c qprime → f ∈ t2QtrapSpace c qprime := fun hf₁T => by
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
          Submodule.add_mem _ hf₁A (t2_qtrap_le_ambient c qprime hy₁T),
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
          t2_rebasis_pair (basisS := c.basisS) hqx0 hqy0 hqxy (by omega) (by omega) (by omega) hsame lx ly
        let rem2 : F2Fun c.d := c1 • x₁ + c2 • y₁ + constFun c3
        have hrem2T : rem2 ∈ t2QtrapSpace c qprime :=
          Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hx₁T) (Submodule.smul_mem _ _ hy₁T))
            (Submodule.mem_sup_left (constFun_mem_affineSubspace _))
        refine ⟨q3, q4, hq3_sp, hq4_sp, hq3_pos, hq34, hq4x, l3, l4, f₁ + rem2,
          Submodule.add_mem _ hf₁A (t2_qtrap_le_ambient c qprime hrem2T),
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

/-! #### 3.3.4 Cubic Profile Soundness (`checkCubicProf` → `IsMulClosedIn`) -/

private theorem t2_cubic_typeF (c : Tier2ProfileCert) (cp : CubicProfCert)
    (hd16 : c.d ≤ 16) (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hRk2Eq : rk2Closure (t2AmbientSubspace c) = t2QstarSpace c)
    (hokRk2 : c.rk2Basis.all (fun (cj, aj, bj) =>
      cj < (1 <<< c.r1) && 0 < aj && aj < (1 <<< c.d) && 0 < bj && bj < (1 <<< c.d) &&
      xorList c.basisS cj 0 == wedgePacked c.d aj bj) = true)
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : (c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1))) = (1 <<< (1 <<< c.r1)) - 1)
    (hQpLt : ∀ m ∈ cp.qprime, m < 2 ^ c.r1)
    (hDualEq : cp.qtDual.foldl (fun acc H => acc &&& (((1 <<< (1 <<< c.r1)) - 1) ^^^ xorList ((List.range c.r1).map (bitTT c.r1)) H 0))
        ((1 <<< (1 <<< c.r1)) - 1) = spanTT (c.rk2Basis.map (·.1) ++ cp.qprime))
    (hokTF : (let qt := c.rk2Basis.map (·.1) ++ cp.qprime
      let q2 := xorList (c.rk2Basis.map (·.1)) cp.idx 0
      let S_q2 := xorList c.basisS q2 0
      cp.tfWits.length == (1 <<< qt.length) - 1 &&
      ((List.range cp.tfWits.length).zip cp.tfWits).all fun (k, tw) =>
        let qy := xorList qt (k + 1) 0
        let S_qy := xorList c.basisS qy 0
        match tw with
        | .deg4 wits => checkDeg4TFWits c.d c.basisS cp.qtDual S_qy wits
        | .hk rk2Idx sel ker pivs dual frees fcombs wits =>
            rk2Idx < c.rk2Basis.length &&
            let (mR, α, β) := c.rk2Basis.getD rk2Idx (0, 0, 0)
            qy == mR &&
            sel.all (fun (side, tri) => (side == 0 || side == 1) && tripleOrdered (c.d - 1) tri) &&
            let S_a := hypRestrictAlt c.d S_q2 α
            let S_b := hypRestrictAlt c.d S_q2 β
            let rows := sel.map fun (side, tri) =>
              if side == 0 then hypD3RowOverL c.d α (d3RowPacked S_a tri)
              else hypD3RowOverL c.d β (d3RowPacked S_b tri)
            wits.length == dual.length &&
            (dual.zip wits).all (fun (E, w) => xorList rows w 0 == E) &&
            ker.all (fun v => v < (1 <<< c.d) && checkDeg3QLZero c.d S_q2 v) &&
            checkRrefDual c.d ker pivs dual frees fcombs) = true)
    {l1 l2 : Fin c.d → ZMod 2}
    (hg'_notP2 : linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) cp.idx 0) 0)) + linForm l2) ∉ polySubspace c.d 2)
    (hdeg3 : ∃ a b e : Fin c.d, a.val < b.val ∧ b.val < e.val ∧
      anfCoeffAt ({a, b, e} : Finset (Fin c.d))
        (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) cp.idx 0) 0)) * linForm l1) ≠ 0)
    {x₀ y₀ f : F2Fun c.d} {γ : ZMod 2}
    (hx₀ : x₀ ∈ t2QtrapSpace c cp.qprime) (hy₀ : y₀ ∈ t2QtrapSpace c cp.qprime)
    (hfA : f ∈ t2AmbientSubspace c)
    (heq : (x₀ + linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) cp.idx 0) 0)) + linForm l2)) * y₀ =
      f + γ • (linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) cp.idx 0) 0)) + linForm l2))) :
    f ∈ t2QtrapSpace c cp.qprime := by
  let q2 := xorList (c.rk2Basis.map (·.1)) cp.idx 0
  let S_q2 := xorList c.basisS q2 0
  let g' : F2Fun c.d := linForm l1 * (quadFunOfAlt (natToAltMat c.d S_q2) + linForm l2)
  rcases t2_typeF_prep c cp.qprime hbLen hRk2Eq hg'_notP2 hx₀ hy₀ hfA heq with hfT |
    ⟨k, hk_lt, m_h, hm_h, a_h, a_z, ha_h, ha_z, hhA, hh_to_f, hh_rep, hz_rep, hprod0⟩
  · exact hfT
  · apply hh_to_f
    let h := f + γ • x₀
    let z := y₀ + (γ + 1) • (1 : F2Fun c.d)
    have hA_le_P2 : t2AmbientSubspace c ≤ polySubspace c.d 2 := by
      apply sup_le
      · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
      · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
    have hh_alt := t2_altMat_of_rep c hbAlt ha_h hh_rep
    have hqtIff := t2_qtrap_iff c cp.qprime cp.qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hm_h hhA hh_alt
    simp only [Bool.and_eq_true, beq_iff_eq] at hokTF
    rcases hokTF with ⟨hlen_tf, hall_tf⟩
    have hk_tf : k < cp.tfWits.length := by omega
    have hpair : (k, cp.tfWits[k]'hk_tf) ∈ (List.range cp.tfWits.length).zip cp.tfWits :=
      List.mem_iff_getElem.mpr ⟨k, by simp [hk_tf], by simp⟩
    have htw := List.all_eq_true.mp hall_tf _ hpair
    cases htw_eq : cp.tfWits[k]'hk_tf with
    | deg4 wits =>
        rw [htw_eq] at htw
        exact hqtIff.2.1.mpr (t2_typeF_deg4_kill c hbLen htw ha_h ha_z hh_rep hz_rep hprod0)
    | hk rk2Idx sel ker pivs dual frees fcombs wits =>
        rw [htw_eq] at htw
        by_cases hh_qs : h ∈ t2QstarSpace c
        · exact t2_qstar_le_qtrap c cp.qprime hh_qs
        · exfalso
          have hqsf : (spanTT (c.rk2Basis.map (·.1))).testBit m_h = false := by
            by_contra ht
            exact hh_qs (hqtIff.2.2.mpr (Bool.eq_true_of_not_eq_false ht))
          have hpf4 : ∃ a b cc e : Fin c.d, pfaff4 (altMat h) a b cc e ≠ 0 := by
            have hbit := congrArg (fun n => n.testBit m_h) hm4Cov
            have hm_ltN : m_h < 1 <<< c.r1 := by simpa [Nat.shiftLeft_eq] using hm_h
            rw [Nat.testBit_or, hqsf, Bool.or_false, Nat.shiftLeft_eq, Nat.one_mul,
                Nat.testBit_two_pow_sub_one, decide_eq_true hm_ltN, foldl_or_testBit] at hbit
            simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hbit
            rcases hbit with ⟨q, hq_mem, hq_bit⟩
            have hpf := pf4TT_testBit hbLen (List.all_eq_true.mp hm4Valid q hq_mem) hm_h
            rw [hq_bit, ← hh_alt] at hpf; simp only [↓reduceIte] at hpf
            exact ⟨_, _, _, _, by rw [← hpf]; decide⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htw
          rcases htw with ⟨hrk_lt, ⟨⟨hqy_mR, hsel_ok⟩, ⟨⟨⟨hwLen, hwOk⟩, hkerOk⟩, hRref⟩⟩⟩
          rcases hrel : c.rk2Basis[rk2Idx]'hrk_lt with ⟨mR, α, β⟩
          have hgetD : c.rk2Basis.getD rk2Idx (0, 0, 0) = (mR, α, β) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrk_lt, Option.getD_some, hrel]
          rw [hgetD] at hqy_mR hwOk
          have hokR := List.all_eq_true.mp hokRk2 (mR, α, β) (hrel ▸ List.getElem_mem hrk_lt)
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.shiftLeft_eq, Nat.one_mul] at hokR
          rcases hokR with ⟨⟨⟨⟨⟨_, hα_pos⟩, hα_lt⟩, hβ_pos⟩, hβ_lt⟩, hSmR⟩
          have hzAlt : altMat z = wedgeMat (natToVec c.d α) (natToVec c.d β) := by
            have halt_z := t2_altMat_of_rep c hbAlt ha_z hz_rep
            rw [halt_z, hqy_mR, hSmR, natToAltMat_wedgePacked hd16 hα_lt hβ_lt]
          obtain ⟨⟨cα, hgα⟩, ⟨cβ, hgβ⟩⟩ := t2_typeF_rk2_hyp
            (hA_le_P2 (t2_qtrap_le_ambient c cp.qprime hx₀))
            (hA_le_P2 (t2_qtrap_le_ambient c cp.qprime hy₀))
            (hA_le_P2 hfA) γ heq hprod0 hpf4 hα_pos hα_lt hβ_pos hβ_lt hzAlt
          have hq_pull_P2 : ∀ (hh : ℕ) (hpos : 0 < hh) (hlt : hh < 2 ^ c.d) (ch : Bool),
              pullbackLin (hypEmbed c.d hh ch) g' ∈ polySubspace (c.d - 1) 2 →
              pullbackLin (hypEmbed c.d hh ch) (quadFunOfAlt (natToAltMat c.d S_q2) * linForm l1) ∈ polySubspace (c.d - 1) 2 := by
            intro hh hpos hlt ch hgp
            have hg_split : quadFunOfAlt (natToAltMat c.d S_q2) * linForm l1 = g' + linForm l1 * linForm l2 := by
              funext t; simp only [g', Pi.add_apply, Pi.mul_apply]
              have h2 := MulMCFiniteLadder.z2_add_self (linForm l1 t * linForm l2 t)
              calc _ = (linForm l1 t * quadFunOfAlt (natToAltMat c.d S_q2) t + linForm l1 t * linForm l2 t) +
                       linForm l1 t * linForm l2 t := by rw [add_assoc, h2, add_zero]; ring
                _ = _ := by ring
            rw [hg_split, map_add]
            exact Submodule.add_mem _ hgp
              (pullbackLin_mem_polySubspace (hypEmbed_isAffineMap hpos hlt ch)
                (linForm_mul_linForm_mem_polySubspace_two l1 l2))
          have hqα := hq_pull_P2 α hα_pos hα_lt cα hgα
          have hqβ := hq_pull_P2 β hβ_pos hβ_lt cβ hgβ
          let S_a := hypRestrictAlt c.d S_q2 α
          let S_b := hypRestrictAlt c.d S_q2 β
          let rows := sel.map fun (side, tri) =>
            if side == 0 then hypD3RowOverL c.d α (d3RowPacked S_a tri)
            else hypD3RowOverL c.d β (d3RowPacked S_b tri)
          have hrow_ann : ∀ j : Fin rows.length, dotProduct (natToVec c.d rows[j.val]) l1 = 0 := by
            intro j
            have hj_sel : j.val < sel.length := by simpa [rows] using j.isLt
            rcases hsp : sel[j.val]'hj_sel with ⟨side, tri⟩
            have hok_s := List.all_eq_true.mp hsel_ok (side, tri) (hsp ▸ List.getElem_mem hj_sel)
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok_s
            rcases hok_s with ⟨hs01, htri⟩
            have hcard3 := t2_triple_card htri
            have hget : rows[j.val] = if side == 0 then hypD3RowOverL c.d α (d3RowPacked S_a tri)
                else hypD3RowOverL c.d β (d3RowPacked S_b tri) := by
              simp [rows, hsp]
            rw [hget]
            rcases hs01 with rfl | rfl
            · simp only [beq_self_eq_true, ↓reduceIte]
              rw [hypD3RowOverL_dotProduct (by omega) hα_pos hα_lt cα htri l1]
              exact anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) hqα
            · simp only [show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
              rw [hypD3RowOverL_dotProduct (by omega) hβ_pos hβ_lt cβ htri l1]
              exact anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) hqβ
          have hDualAnn : ∀ E ∈ dual, dotProduct (natToVec c.d E) l1 = 0 := by
            intro E hE
            obtain ⟨idx, hidx, hE_eq⟩ := List.getElem_of_mem hE
            have hp_ew : (E, wits[idx]'(by omega)) ∈ dual.zip wits :=
              List.mem_iff_getElem.mpr ⟨idx, by simp [hwLen, hidx], by simp [hE_eq]⟩
            have hEq := beq_iff_eq.mp (List.all_eq_true.mp hwOk _ hp_ew)
            dsimp only at hEq
            have hrows_eq : (sel.map fun x => if x.1 = 0 then hypD3RowOverL c.d α (d3RowPacked S_a x.2)
                else hypD3RowOverL c.d β (d3RowPacked S_b x.2)) = rows := by
              refine List.map_congr_left fun x _ => ?_
              simp [beq_iff_eq]
            rw [hrows_eq] at hEq
            rw [← hEq, natToVec_xorList, sum_dotProduct]
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [smul_dotProduct, hrow_ann j, smul_zero]
          have hl1_sp := checkRrefDual_sound hRref hDualAnn
          rw [Submodule.mem_span_range_iff_exists_fun] at hl1_sp
          rcases hl1_sp with ⟨coef, rfl⟩
          rcases hdeg3 with ⟨a, b, e, hab, hbe, hne⟩
          apply hne
          have hlin_sum : linForm (∑ i : Fin ker.length, coef i • natToVec c.d ker[i.val]) =
              ∑ i : Fin ker.length, coef i • linForm (natToVec c.d ker[i.val]) := by
            funext t; simp only [linForm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [hlin_sum, Finset.mul_sum, map_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hsm : quadFunOfAlt (natToAltMat c.d S_q2) * (coef i • linForm (natToVec c.d ker[i.val])) =
              coef i • (quadFunOfAlt (natToAltMat c.d S_q2) * linForm (natToVec c.d ker[i.val])) := by
            funext t; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hsm, map_smul]
          have hki := List.all_eq_true.mp hkerOk ker[i.val] (List.getElem_mem i.isLt)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hki
          rw [checkDeg3QLZero_sound hd16 hki.2 a b e hab hbe, smul_zero]

private theorem t2_cubic_typeL_L1 (c : Tier2ProfileCert) (cp : CubicProfCert)
    (hd_pos : 0 < c.d) (hd16 : c.d ≤ 16) (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hRk2Eq : rk2Closure (t2AmbientSubspace c) = t2QstarSpace c)
    (hQpLt : ∀ m ∈ cp.qprime, m < 2 ^ c.r1)
    (hDualEq : cp.qtDual.foldl (fun acc H => acc &&& (((1 <<< (1 <<< c.r1)) - 1) ^^^ xorList ((List.range c.r1).map (bitTT c.r1)) H 0))
        ((1 <<< (1 <<< c.r1)) - 1) = spanTT (c.rk2Basis.map (·.1) ++ cp.qprime))
    (hokSame : (let eTT := mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))
      let limR1 := 1 <<< c.r1; let allOnes := (1 <<< limR1) - 1
      let q2 := xorList (c.rk2Basis.map (·.1)) cp.idx 0; let S_q2 := xorList c.basisS q2 0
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
      let q2 := xorList (c.rk2Basis.map (·.1)) cp.idx 0; let S_q2 := xorList c.basisS q2 0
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
          let r0 := d2QuadMulLin c.d S_q2 l1 ^^^ d2QuadMulLin c.d S_qB lB
          checkResidueWit c.d c.r1 c.basisS cp.qtDual r0 [l1, lB] wit) = true)
    {l1 l2 lB ly : Fin c.d → ZMod 2} {qBIdx : ℕ}
    (hqB1 : 1 ≤ qBIdx) (hqBlt : qBIdx < 2 ^ (c.rk2Basis.map (·.1) ++ cp.qprime).length)
    (hdeg3 : ∃ a b e : Fin c.d, a.val < b.val ∧ b.val < e.val ∧
      anfCoeffAt ({a, b, e} : Finset (Fin c.d))
        (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) cp.idx 0) 0)) * linForm l1) ≠ 0)
    {f : F2Fun c.d} (hfA : f ∈ t2AmbientSubspace c)
    (heq : linForm lB * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1) ++ cp.qprime) qBIdx 0) 0)) + linForm ly) =
      f + linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) cp.idx 0) 0)) + linForm l2)) :
    f ∈ t2QtrapSpace c cp.qprime := by
  let qt := c.rk2Basis.map (·.1) ++ cp.qprime
  let q2 := xorList (c.rk2Basis.map (·.1)) cp.idx 0
  let S_q2 := xorList c.basisS q2 0
  let qB := xorList qt qBIdx 0
  let S_qB := xorList c.basisS qB 0
  have hA_le_P2 : t2AmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  obtain ⟨mf, hmf, af, haf, hf_rep⟩ := (t2_mem_ambient_iff c hbLen f).mp hfA
  have hf_alt := t2_altMat_of_rep c hbAlt haf hf_rep
  have hqtIff := t2_qtrap_iff c cp.qprime cp.qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hmf hfA hf_alt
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
      have hcard := t2_triple_card htri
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
      have hf_rk2 : f ∈ rk2Closure (t2AmbientSubspace c) :=
        Submodule.mem_sup_right (Submodule.subset_span
          ⟨hfA, linForm l1, linForm (l2 + ly), linForm_mem_affineSubspace _, linForm_mem_affineSubspace _, hf_prod⟩)
      exact t2_qstar_le_qtrap c cp.qprime (hRk2Eq ▸ hf_rk2)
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
        have hcard := t2_triple_card htri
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
        let r0 := d2QuadMulLin c.d S_q2 l1N ^^^ d2QuadMulLin c.d S_qB lBN
        have halt_eq : natToAltMat c.d (xorList c.basisS mf 0) =
            natToAltMat c.d r0 + ∑ i : Fin ([l1N, lBN].length),
              wedgeMat (natToVec c.d [l1N, lBN][i.val]) (fun k => if i.val = 0 then l2 k else ly k) := by
          have ha1 : altMat (quadFunOfAlt (natToAltMat c.d S_q2) * linForm l1) = natToAltMat c.d (d2QuadMulLin c.d S_q2 l1N) := by
            rw [hl1_eq, altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q2)]
          have ha2 : altMat (quadFunOfAlt (natToAltMat c.d S_qB) * linForm lB) = natToAltMat c.d (d2QuadMulLin c.d S_qB lBN) := by
            rw [hlB_eq, altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt qB)]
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
        exact hqtIff.2.1.mpr (no_wedge_hit_of_dualWit hbLen hw_ok
          (fun i k => if i.val = 0 then l2 k else ly k) halt_eq)

private theorem t2_cubic_typeL_L2 (c : Tier2ProfileCert) (cp : CubicProfCert)
    (hd_pos : 0 < c.d) (hd16 : c.d ≤ 16) (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hQpLt : ∀ m ∈ cp.qprime, m < 2 ^ c.r1)
    (hDualEq : cp.qtDual.foldl (fun acc H => acc &&& (((1 <<< (1 <<< c.r1)) - 1) ^^^ xorList ((List.range c.r1).map (bitTT c.r1)) H 0))
        ((1 <<< (1 <<< c.r1)) - 1) = spanTT (c.rk2Basis.map (·.1) ++ cp.qprime))
    (hokB2Planes : (let qt := c.rk2Basis.map (·.1) ++ cp.qprime
      let q2 := xorList (c.rk2Basis.map (·.1)) cp.idx 0
      let sp := (spanList qt [0]).tail!
      cp.quadsNz.all (quadOrdered c.d) &&
      sp.all fun q3 => sp.all fun q4 =>
        !(q3 < q4 && q4 < (q3 ^^^ q4)) ||
        cp.quadsNz.any (fun q => deg4Packed (xorList c.basisS q3 0) (xorList c.basisS q4 0)
          (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15)) ||
        (if q2 == q3 || q2 == q4 || q2 == (q3 ^^^ q4) then
          cp.b2a.any (fun e => e.qOth == q3 || e.qOth == q4 || e.qOth == (q3 ^^^ q4))
        else
          cp.b2b.any (fun e => e.q3 == q3 && e.q4 == q4))) = true)
    (hokB2a : (let eTT := mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))
      let limR1 := 1 <<< c.r1; let maskD := (1 <<< c.d) - 1; let allOnes := (1 <<< limR1) - 1
      let q2 := xorList (c.rk2Basis.map (·.1)) cp.idx 0; let S_q2 := xorList c.basisS q2 0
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
      let q2 := xorList (c.rk2Basis.map (·.1)) cp.idx 0; let S_q2 := xorList c.basisS q2 0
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
          let r0 := (S3 &&& S4) ^^^ d2QuadMulLin c.d S_q2 l1 ^^^ d2QuadMulLin c.d S4 l3 ^^^
            d2QuadMulLin c.d S3 l4 ^^^ wedgePacked c.d l3 l4
          checkResidueWit c.d c.r1 c.basisS cp.qtDual r0 [l1] wit) = true)
    {l1 l2 l3 l4 : Fin c.d → ZMod 2} {q3 q4 : ℕ}
    (hq3_sp : q3 ∈ (spanList (c.rk2Basis.map (·.1) ++ cp.qprime) [0]).tail!)
    (hq4_sp : q4 ∈ (spanList (c.rk2Basis.map (·.1) ++ cp.qprime) [0]).tail!)
    (hq3_pos : 0 < q3) (hq34 : q3 < q4) (hq4x : q4 < q3 ^^^ q4)
    (hdeg3 : ∃ a b e : Fin c.d, a.val < b.val ∧ b.val < e.val ∧
      anfCoeffAt ({a, b, e} : Finset (Fin c.d))
        (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) cp.idx 0) 0)) * linForm l1) ≠ 0)
    {f : F2Fun c.d} (hfA : f ∈ t2AmbientSubspace c)
    (heq : (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q3 0)) + linForm l3) *
           (quadFunOfAlt (natToAltMat c.d (xorList c.basisS q4 0)) + linForm l4) =
      f + linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) cp.idx 0) 0)) + linForm l2)) :
    f ∈ t2QtrapSpace c cp.qprime := by
  let qt := c.rk2Basis.map (·.1) ++ cp.qprime
  let q2 := xorList (c.rk2Basis.map (·.1)) cp.idx 0
  let S_q2 := xorList c.basisS q2 0
  let S3 := xorList c.basisS q3 0
  let S4 := xorList c.basisS q4 0
  have hA_le_P2 : t2AmbientSubspace c ≤ polySubspace c.d 2 := by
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
    have hcard := t2_quad_card hqo
    have h4 := t2_anfCoeffAt_quad_prod_deg4 (S1 := S3) (S2 := S4) hqo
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
        t2_rebasis_pair (basisS := c.basisS) (by omega) (by omega) (by omega) hq2_ne0 hO0 (Ne.symm hOq2) hsame_p l3 l4
      have hmem_T_of_sp : ∀ q, q ∈ (spanList qt [0]).tail! →
          ∀ l : Fin c.d → ZMod 2, quadFunOfAlt (natToAltMat c.d (xorList c.basisS q 0)) + linForm l ∈ t2QtrapSpace c cp.qprime := by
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
        rw [t2QtrapSpace, t2_mem_quadSpan_iff]
        refine ⟨idx, by simpa [t2QtP, qt] using hidx_lt, linForm l, linForm_mem_affineSubspace l, ?_⟩
        rw [t2QtP, xorList_xorList_map]
        have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
        rw [hx0, Nat.zero_xor]
      let x34 : F2Fun c.d := quadFunOfAlt (natToAltMat c.d S3) + linForm l3
      let y34 : F2Fun c.d := quadFunOfAlt (natToAltMat c.d S4) + linForm l4
      let rem : F2Fun c.d := c1 • x34 + c2 • y34 + constFun c3
      have hremT : rem ∈ t2QtrapSpace c cp.qprime :=
        Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (hmem_T_of_sp q3 hq3_sp l3))
          (Submodule.smul_mem _ _ (hmem_T_of_sp q4 hq4_sp l4)))
          (Submodule.mem_sup_left (constFun_mem_affineSubspace _))
      let f' : F2Fun c.d := f + rem
      have hf'A : f' ∈ t2AmbientSubspace c := Submodule.add_mem _ hfA (t2_qtrap_le_ambient c cp.qprime hremT)
      have hf'_to_f : f' ∈ t2QtrapSpace c cp.qprime → f ∈ t2QtrapSpace c cp.qprime := fun hf'T => by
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
        have hz3 := t2_anfCoeffAt_triple_eq_zero htri hdeg3_P2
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
      obtain ⟨mf', hmf', af', haf', hf'_rep⟩ := (t2_mem_ambient_iff c hbLen f').mp hf'A
      have hf'_alt := t2_altMat_of_rep c hbAlt haf' hf'_rep
      have hqtIff' := t2_qtrap_iff c cp.qprime cp.qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hmf' hf'A hf'_alt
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
        have hz3 := t2_anfCoeffAt_triple_eq_zero htri hdeg3_P2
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
        obtain ⟨mf, hmf, af, haf, hf_rep⟩ := (t2_mem_ambient_iff c hbLen f).mp hfA
        have hf_alt := t2_altMat_of_rep c hbAlt haf hf_rep
        have hqtIff := t2_qtrap_iff c cp.qprime cp.qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hmf hfA hf_alt
        let r0 := (S3 &&& S4) ^^^ d2QuadMulLin c.d S_q2 l1N ^^^ d2QuadMulLin c.d S4 l3N ^^^
          d2QuadMulLin c.d S3 l4N ^^^ wedgePacked c.d l3N l4N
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
          have ha1 : altMat (quadFunOfAlt (natToAltMat c.d S_q2) * linForm l1) = natToAltMat c.d (d2QuadMulLin c.d S_q2 l1N) := by
            rw [hl1_eq, altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q2)]
          have ha2 : altMat (quadFunOfAlt (natToAltMat c.d S4) * linForm l3) = natToAltMat c.d (d2QuadMulLin c.d S4 l3N) := by
            rw [hl3_eq, altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q4)]
          have ha3 : altMat (quadFunOfAlt (natToAltMat c.d S3) * linForm l4) = natToAltMat c.d (d2QuadMulLin c.d S3 l4N) := by
            rw [hl4_eq, altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q3)]
          have ha4 : altMat (linForm l3 * linForm l4) = natToAltMat c.d (wedgePacked c.d l3N l4N) := by
            rw [hl3_eq, hl4_eq, altMat_linForm_mul_linForm, ← natToAltMat_wedgePacked hd16 (and_mask_lt_two_pow _ c.d) (and_mask_lt_two_pow _ c.d)]
          have ha5 : altMat (linForm l1 * linForm l2) = wedgeMat (natToVec c.d l1N) l2 := by
            rw [hl1_eq, altMat_linForm_mul_linForm]
          rw [← hf_alt, hf_decomp, altMat_add, altMat_add, altMat_add, altMat_add, altMat_add,
              ha0, ha1, ha2, ha3, ha4, ha5]
          change _ = natToAltMat c.d r0 + ∑ i : Fin 1, wedgeMat (natToVec c.d [l1N][i.val]) ((fun _ => l2) i)
          simp only [Fin.sum_univ_one, Fin.val_zero, List.getElem_cons_zero]
          dsimp only [r0]
          rw [natToAltMat_xor, natToAltMat_xor, natToAltMat_xor, natToAltMat_xor]
        exact hqtIff.2.1.mpr (no_wedge_hit_of_dualWit hbLen hw_ok (fun _ => l2) halt_eq)

private theorem t2_cubic_sealed (c : Tier2ProfileCert) (cp : CubicProfCert)
    (hd_pos : 0 < c.d) (hd16 : c.d ≤ 16) (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hRk2Eq : rk2Closure (t2AmbientSubspace c) = t2QstarSpace c)
    (hokRk2 : c.rk2Basis.all (fun (cj, aj, bj) =>
      cj < (1 <<< c.r1) && 0 < aj && aj < (1 <<< c.d) && 0 < bj && bj < (1 <<< c.d) &&
      xorList c.basisS cj 0 == wedgePacked c.d aj bj) = true)
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : (c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1))) = (1 <<< (1 <<< c.r1)) - 1)
    (hchkCP : checkCubicProf c (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1)))
        ((List.range c.r1).map (bitTT c.r1)) ((1 <<< (1 <<< c.r1)) - 1) cp = true)
    {l1 l2 : Fin c.d → ZMod 2}
    (hg'_notP2 : linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) cp.idx 0) 0)) + linForm l2) ∉ polySubspace c.d 2)
    (hdeg3 : ∃ a b e : Fin c.d, a.val < b.val ∧ b.val < e.val ∧
      anfCoeffAt ({a, b, e} : Finset (Fin c.d))
        (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) cp.idx 0) 0)) * linForm l1) ≠ 0) :
    let g' := linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) cp.idx 0) 0)) + linForm l2)
    IsMulClosedIn (t2AmbientSubspace c ⊔ Submodule.span (ZMod 2) {g'})
      (t2QtrapSpace c cp.qprime ⊔ Submodule.span (ZMod 2) {g'}) ∧
    spanTT (c.rk2Basis.map (·.1) ++ cp.qprime) < (1 <<< (1 <<< c.r1)) - 1 ∧
    (∀ m ∈ cp.qprime, m < 2 ^ c.r1) ∧
    (cp.qtDual.foldl (fun acc H => acc &&& (((1 <<< (1 <<< c.r1)) - 1) ^^^ xorList ((List.range c.r1).map (bitTT c.r1)) H 0))
        ((1 <<< (1 <<< c.r1)) - 1) = spanTT (c.rk2Basis.map (·.1) ++ cp.qprime)) := by
  intro g'
  unfold checkCubicProf at hchkCP
  dsimp only at hchkCP
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchkCP
  rcases hchkCP with ⟨⟨⟨⟨⟨⟨hokQt, hokTF⟩, hokSame⟩, hokB1⟩, hokB2Planes⟩, hokB2a⟩, hokB2b⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hokQt
  rcases hokQt with ⟨⟨⟨hQpLt_b, _⟩, hQtStrict⟩, hDualEq⟩
  have hQpLt : ∀ m ∈ cp.qprime, m < 2 ^ c.r1 := fun m hm => by
    have := List.all_eq_true.mp hQpLt_b m hm; simpa [Nat.shiftLeft_eq] using this
  have hA_le_P2 : t2AmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  refine ⟨?_, hQtStrict, hQpLt, hDualEq⟩
  refine t2_mulClosed_of_typeF_typeL (t2_qtrap_le_ambient c cp.qprime)
    (le_trans (t2_qtrap_le_ambient c cp.qprime) hA_le_P2) hA_le_P2 le_sup_left
    (hRk2Eq ▸ t2_qstar_le_qtrap c cp.qprime) ?_ ?_
  · intro x₀ hx₀ y₀ hy₀ f hfA γ heq
    exact t2_cubic_typeF c cp hd16 hbLen hbAlt hinj hRk2Lt hRk2Eq hokRk2 hm4Valid hm4Cov
      hQpLt hDualEq hokTF hg'_notP2 hdeg3 hx₀ hy₀ hfA heq
  · intro x₀ hx₀ y₀ hy₀ f hfA heq
    rcases t2_typeL_canon c cp.qprime hg'_notP2 hx₀ hy₀ hfA heq with
      ⟨qBIdx, hqB1, hqBlt, lB, ly, f₂, hf₂A, hf₂_to_f, heq2⟩ |
      ⟨q3, q4, hq3_sp, hq4_sp, hq3_pos, hq34, hq4x, l3, l4, f₂, hf₂A, hf₂_to_f, heq2⟩
    · exact hf₂_to_f (t2_cubic_typeL_L1 c cp hd_pos hd16 hbLen hbAlt hinj hRk2Lt hRk2Eq
        hQpLt hDualEq hokSame hokB1 hqB1 hqBlt hdeg3 hf₂A heq2)
    · exact hf₂_to_f (t2_cubic_typeL_L2 c cp hd_pos hd16 hbLen hbAlt hinj hRk2Lt
        hQpLt hDualEq hokB2Planes hokB2a hokB2b hq3_sp hq4_sp hq3_pos hq34 hq4x hdeg3 hf₂A heq2)

/-! #### 3.3.5 Plane Profile Soundness (`checkPlaneProf` → `IsMulClosedIn`) -/

private theorem t2_plane_typeF (c : Tier2ProfileCert) (pp : PlaneProfCert)
    (hd16 : c.d ≤ 16) (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hRk2Eq : rk2Closure (t2AmbientSubspace c) = t2QstarSpace c)
    (hokRk2 : c.rk2Basis.all (fun (cj, aj, bj) =>
      cj < (1 <<< c.r1) && 0 < aj && aj < (1 <<< c.d) && 0 < bj && bj < (1 <<< c.d) &&
      xorList c.basisS cj 0 == wedgePacked c.d aj bj) = true)
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : (c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1))) = (1 <<< (1 <<< c.r1)) - 1)
    (hQpLt : ∀ m ∈ pp.qprime, m < 2 ^ c.r1)
    (hDualEq : pp.qtDual.foldl (fun acc H => acc &&& (((1 <<< (1 <<< c.r1)) - 1) ^^^ xorList ((List.range c.r1).map (bitTT c.r1)) H 0))
        ((1 <<< (1 <<< c.r1)) - 1) = spanTT (c.rk2Basis.map (·.1) ++ pp.qprime))
    (hokTF : (let qt := c.rk2Basis.map (·.1) ++ pp.qprime
      let q1 := xorList (c.rk2Basis.map (·.1)) pp.i1 0
      let q2 := xorList (c.rk2Basis.map (·.1)) pp.i2 0
      let S1 := xorList c.basisS q1 0
      let S2 := xorList c.basisS q2 0
      pp.tfWits.length == (1 <<< qt.length) - 1 &&
      ((List.range pp.tfWits.length).zip pp.tfWits).all fun (k, tw) =>
        let qy := xorList qt (k + 1) 0
        let S_qy := xorList c.basisS qy 0
        match tw with
        | .deg4 wits => checkDeg4TFWits c.d c.basisS pp.qtDual S_qy wits
        | .hkPlane rk2Idx side quad =>
            rk2Idx < c.rk2Basis.length &&
            let (mR, α, β) := c.rk2Basis.getD rk2Idx (0, 0, 0)
            qy == mR &&
            (side == 0 || side == 1) &&
            quadOrdered (c.d - 1) quad &&
            let hS := if side == 0 then α else β
            deg4Packed (hypRestrictAlt c.d S1 hS) (hypRestrictAlt c.d S2 hS)
              (quad &&& 15) ((quad >>> 4) &&& 15) ((quad >>> 8) &&& 15) ((quad >>> 12) &&& 15)) = true)
    {l1 l2 : Fin c.d → ZMod 2}
    (hg'_notP2 :
      (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i1 0) 0)) + linForm l1) *
      (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i2 0) 0)) + linForm l2) ∉ polySubspace c.d 2)
    {x₀ y₀ f : F2Fun c.d} {γ : ZMod 2}
    (hx₀ : x₀ ∈ t2QtrapSpace c pp.qprime) (hy₀ : y₀ ∈ t2QtrapSpace c pp.qprime)
    (hfA : f ∈ t2AmbientSubspace c)
    (heq : (x₀ + (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i1 0) 0)) + linForm l1) *
                 (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i2 0) 0)) + linForm l2)) * y₀ =
      f + γ • ((quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i1 0) 0)) + linForm l1) *
               (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i2 0) 0)) + linForm l2))) :
    f ∈ t2QtrapSpace c pp.qprime := by
  let q1 := xorList (c.rk2Basis.map (·.1)) pp.i1 0
  let q2 := xorList (c.rk2Basis.map (·.1)) pp.i2 0
  let S1 := xorList c.basisS q1 0
  let S2 := xorList c.basisS q2 0
  let g' : F2Fun c.d := (quadFunOfAlt (natToAltMat c.d S1) + linForm l1) *
                        (quadFunOfAlt (natToAltMat c.d S2) + linForm l2)
  rcases t2_typeF_prep c pp.qprime hbLen hRk2Eq hg'_notP2 hx₀ hy₀ hfA heq with hfT |
    ⟨k, hk_lt, m_h, hm_h, a_h, a_z, ha_h, ha_z, hhA, hh_to_f, hh_rep, hz_rep, hprod0⟩
  · exact hfT
  · apply hh_to_f
    let h := f + γ • x₀
    let z := y₀ + (γ + 1) • (1 : F2Fun c.d)
    have hA_le_P2 : t2AmbientSubspace c ≤ polySubspace c.d 2 := by
      apply sup_le
      · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
      · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
    have hh_alt := t2_altMat_of_rep c hbAlt ha_h hh_rep
    have hqtIff := t2_qtrap_iff c pp.qprime pp.qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hm_h hhA hh_alt
    simp only [Bool.and_eq_true, beq_iff_eq] at hokTF
    rcases hokTF with ⟨hlen_tf, hall_tf⟩
    have hk_tf : k < pp.tfWits.length := by omega
    have hpair : (k, pp.tfWits[k]'hk_tf) ∈ (List.range pp.tfWits.length).zip pp.tfWits :=
      List.mem_iff_getElem.mpr ⟨k, by simp [hk_tf], by simp⟩
    have htw := List.all_eq_true.mp hall_tf _ hpair
    cases htw_eq : pp.tfWits[k]'hk_tf with
    | deg4 wits =>
        rw [htw_eq] at htw
        exact hqtIff.2.1.mpr (t2_typeF_deg4_kill c hbLen htw ha_h ha_z hh_rep hz_rep hprod0)
    | hkPlane rk2Idx side quad =>
        rw [htw_eq] at htw
        by_cases hh_qs : h ∈ t2QstarSpace c
        · exact t2_qstar_le_qtrap c pp.qprime hh_qs
        · exfalso
          have hqsf : (spanTT (c.rk2Basis.map (·.1))).testBit m_h = false := by
            by_contra ht
            exact hh_qs (hqtIff.2.2.mpr (Bool.eq_true_of_not_eq_false ht))
          have hpf4 : ∃ a b cc e : Fin c.d, pfaff4 (altMat h) a b cc e ≠ 0 := by
            have hbit := congrArg (fun n => n.testBit m_h) hm4Cov
            have hm_ltN : m_h < 1 <<< c.r1 := by simpa [Nat.shiftLeft_eq] using hm_h
            rw [Nat.testBit_or, hqsf, Bool.or_false, Nat.shiftLeft_eq, Nat.one_mul,
                Nat.testBit_two_pow_sub_one, decide_eq_true hm_ltN, foldl_or_testBit] at hbit
            simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hbit
            rcases hbit with ⟨q, hq_mem, hq_bit⟩
            have hpf := pf4TT_testBit hbLen (List.all_eq_true.mp hm4Valid q hq_mem) hm_h
            rw [hq_bit, ← hh_alt] at hpf; simp only [↓reduceIte] at hpf
            exact ⟨_, _, _, _, by rw [← hpf]; decide⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at htw
          rcases htw with ⟨hrk_lt, ⟨⟨⟨hqy_mR, hs01⟩, hqord⟩, hdeg4⟩⟩
          rcases hrel : c.rk2Basis[rk2Idx]'hrk_lt with ⟨mR, α, β⟩
          have hgetD : c.rk2Basis.getD rk2Idx (0, 0, 0) = (mR, α, β) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrk_lt, Option.getD_some, hrel]
          rw [hgetD] at hqy_mR hdeg4
          have hokR := List.all_eq_true.mp hokRk2 (mR, α, β) (hrel ▸ List.getElem_mem hrk_lt)
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.shiftLeft_eq, Nat.one_mul] at hokR
          rcases hokR with ⟨⟨⟨⟨⟨_, hα_pos⟩, hα_lt⟩, hβ_pos⟩, hβ_lt⟩, hSmR⟩
          have hzAlt : altMat z = wedgeMat (natToVec c.d α) (natToVec c.d β) := by
            have halt_z := t2_altMat_of_rep c hbAlt ha_z hz_rep
            rw [halt_z, hqy_mR, hSmR, natToAltMat_wedgePacked hd16 hα_lt hβ_lt]
          obtain ⟨⟨cα, hgα⟩, ⟨cβ, hgβ⟩⟩ := t2_typeF_rk2_hyp
            (hA_le_P2 (t2_qtrap_le_ambient c pp.qprime hx₀))
            (hA_le_P2 (t2_qtrap_le_ambient c pp.qprime hy₀))
            (hA_le_P2 hfA) γ heq hprod0 hpf4 hα_pos hα_lt hβ_pos hβ_lt hzAlt
          let hS := if side == 0 then α else β
          have hhS_spec : 0 < hS ∧ hS < 2 ^ c.d ∧ ∃ ch : Bool, pullbackLin (hypEmbed c.d hS ch) g' ∈ polySubspace (c.d - 1) 2 := by
            rcases hs01 with rfl | rfl
            · exact ⟨hα_pos, hα_lt, cα, hgα⟩
            · exact ⟨hβ_pos, hβ_lt, cβ, hgβ⟩
          rcases hhS_spec with ⟨hhS_pos, hhS_lt, ch, hgp⟩
          have hpull_fac : ∀ (S : Nat) (l : Fin c.d → ZMod 2),
              ∃ a ∈ affineSubspace (c.d - 1),
                pullbackLin (hypEmbed c.d hS ch) (quadFunOfAlt (natToAltMat c.d S) + linForm l) =
                  quadFunOfAlt (natToAltMat (c.d - 1) (hypRestrictAlt c.d S hS)) + a := by
            intro S l
            have hqP2 := pullbackLin_mem_polySubspace (hypEmbed_isAffineMap hhS_pos hhS_lt ch)
              (quadFunOfAlt_mem_polySubspace (natToAltMat c.d S))
            obtain ⟨aq, haq, hqeq⟩ := eq_quadFunOfAlt_add_affine hqP2
            rw [altMat_pullbackLin_hypEmbed_quad (by omega) hhS_pos hhS_lt ch] at hqeq
            have hlP1 : pullbackLin (hypEmbed c.d hS ch) (linForm l) ∈ affineSubspace (c.d - 1) := by
              rw [← polySubspace_one_eq_affineSubspace]
              exact pullbackLin_mem_polySubspace (hypEmbed_isAffineMap hhS_pos hhS_lt ch) (linForm_mem_polySubspace_one l)
            refine ⟨aq + pullbackLin (hypEmbed c.d hS ch) (linForm l), Submodule.add_mem _ haq hlP1, ?_⟩
            rw [map_add, hqeq, add_assoc]
          obtain ⟨a1, ha1, hp1⟩ := hpull_fac S1 l1
          obtain ⟨a2, ha2, hp2⟩ := hpull_fac S2 l2
          have hcard := t2_quad_card hqord
          have h4 := t2_anfCoeffAt_quad_prod_deg4 (S1 := hypRestrictAlt c.d S1 hS) (S2 := hypRestrictAlt c.d S2 hS)
            hqord a1 a2 ha1 ha2
          rw [← hp1, ← hp2, ← pullbackLin_mul] at h4
          change anfCoeffAt _ (pullbackLin (hypEmbed c.d hS ch) g') = _ at h4
          rw [anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) hgp] at h4
          have hdeg4' : deg4Packed (hypRestrictAlt c.d S1 hS) (hypRestrictAlt c.d S2 hS)
              (quad &&& 15) ((quad >>> 4) &&& 15) ((quad >>> 8) &&& 15) ((quad >>> 12) &&& 15) = true := by
            simpa [S1, S2, q1, q2, hS] using hdeg4
          rw [hdeg4'] at h4
          exact absurd h4 (by decide)

set_option maxHeartbeats 800000 in
private theorem t2_plane_typeL (c : Tier2ProfileCert) (pp : PlaneProfCert)
    (hd_pos : 0 < c.d) (hd16 : c.d ≤ 16) (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hQpLt : ∀ m ∈ pp.qprime, m < 2 ^ c.r1)
    (hDualEq : pp.qtDual.foldl (fun acc H => acc &&& (((1 <<< (1 <<< c.r1)) - 1) ^^^ xorList ((List.range c.r1).map (bitTT c.r1)) H 0))
        ((1 <<< (1 <<< c.r1)) - 1) = spanTT (c.rk2Basis.map (·.1) ++ pp.qprime))
    (hokSep : (let qt := c.rk2Basis.map (·.1) ++ pp.qprime
      let q1 := xorList (c.rk2Basis.map (·.1)) pp.i1 0
      let q2 := xorList (c.rk2Basis.map (·.1)) pp.i2 0
      let S1 := xorList c.basisS q1 0; let S2 := xorList c.basisS q2 0
      let sp := (spanList qt [0]).tail!
      pp.quadsSep.all (quadOrdered c.d) &&
      pp.quadsSep.any (fun q => deg4Packed S1 S2 (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15)) &&
      sp.all fun q3 => sp.all fun q4 =>
        !(q3 < q4 && q4 < (q3 ^^^ q4)) ||
        pp.quadsSep.any (fun q =>
          deg4Packed (xorList c.basisS q3 0) (xorList c.basisS q4 0)
            (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) !=
          deg4Packed S1 S2 (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15)) ||
        samePlane3 q1 q2 q3 q4 ||
        pp.b4Inter1.any (fun e => samePlane3 e.qa e.qd q3 q4)) = true)
    (hokSame : (let maskD := (1 <<< c.d) - 1
      let q1 := xorList (c.rk2Basis.map (·.1)) pp.i1 0; let q2 := xorList (c.rk2Basis.map (·.1)) pp.i2 0
      let S1 := xorList c.basisS q1 0; let S2 := xorList c.basisS q2 0
      let s := pp.b4Same
      checkD3HomRref c.d [S2, S1] s.tris s.ker s.pivs s.dual s.frees s.fcombs s.wits &&
      (spanList s.ker [0]).tail!.all (fun sol => s.solWits.any (fun p => p.1 == sol)) &&
      s.solWits.all fun (sol, wit) =>
        let m1 := sol &&& maskD; let m2 := (sol >>> c.d) &&& maskD
        let r0 := d2QuadMulLin c.d S2 m1 ^^^ d2QuadMulLin c.d S1 m2
        checkResidueWit c.d c.r1 c.basisS pp.qtDual r0 [m1, m2] wit) = true)
    (hokInter1 : (let limR1 := 1 <<< c.r1; let maskD := (1 <<< c.d) - 1
      let q1 := xorList (c.rk2Basis.map (·.1)) pp.i1 0; let q2 := xorList (c.rk2Basis.map (·.1)) pp.i2 0
      let qtrapTT := spanTT (c.rk2Basis.map (·.1) ++ pp.qprime)
      pp.b4Inter1.all fun e =>
        let Sa := xorList c.basisS e.qa 0; let Sb := xorList c.basisS e.qb 0; let Sd := xorList c.basisS e.qd 0
        e.qa != 0 && e.qb != 0 && e.qd != 0 && e.qa != e.qb && e.qa != e.qd &&
        samePlane3 q1 q2 e.qa e.qb &&
        e.qa < limR1 && e.qb < limR1 && e.qd < limR1 &&
        qtrapTT.testBit e.qa && qtrapTT.testBit e.qd &&
        e.part < (1 <<< (3 * c.d)) &&
        checkD3PartSol c.d [Sa, Sb, Sd] (fun tri => xor (d3QuadMulQuad Sa Sb tri) (d3QuadMulQuad Sa Sd tri)) e.part &&
        checkD3HomRref c.d [Sa, Sb, Sd] e.tris e.ker e.pivs e.dual e.frees e.fcombs e.wits &&
        (spanList e.ker [0]).all (fun off => e.solWits.any (fun p => p.1 == (e.part ^^^ off))) &&
        e.solWits.all fun (sol, wit) =>
          let m2 := sol &&& maskD; let l1 := (sol >>> c.d) &&& maskD; let l3 := (sol >>> (2 * c.d)) &&& maskD
          let r0 := (Sa &&& Sb) ^^^ (Sa &&& Sd) ^^^ d2QuadMulLin c.d Sa m2 ^^^
            d2QuadMulLin c.d Sb l1 ^^^ d2QuadMulLin c.d Sd l3 ^^^ wedgePacked c.d l1 m2
          checkResidueWit c.d c.r1 c.basisS pp.qtDual r0 [l1 ^^^ l3] wit) = true)
    (hi1_lt : pp.i1 < 2 ^ c.rk2Basis.length) (hi2_lt : pp.i2 < 2 ^ c.rk2Basis.length)
    {l1 l2 : Fin c.d → ZMod 2}
    (hg'_notP2 :
      (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i1 0) 0)) + linForm l1) *
      (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i2 0) 0)) + linForm l2) ∉ polySubspace c.d 2)
    {x₀ y₀ f : F2Fun c.d}
    (hx₀ : x₀ ∈ t2QtrapSpace c pp.qprime) (hy₀ : y₀ ∈ t2QtrapSpace c pp.qprime)
    (hfA : f ∈ t2AmbientSubspace c)
    (heq : x₀ * y₀ = f +
      (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i1 0) 0)) + linForm l1) *
      (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i2 0) 0)) + linForm l2)) :
    f ∈ t2QtrapSpace c pp.qprime := by
  let qt := c.rk2Basis.map (·.1) ++ pp.qprime
  let q1 := xorList (c.rk2Basis.map (·.1)) pp.i1 0
  let q2 := xorList (c.rk2Basis.map (·.1)) pp.i2 0
  let S1 := xorList c.basisS q1 0
  let S2 := xorList c.basisS q2 0
  let g' : F2Fun c.d := (quadFunOfAlt (natToAltMat c.d S1) + linForm l1) *
                        (quadFunOfAlt (natToAltMat c.d S2) + linForm l2)
  have hA_le_P2 : t2AmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  simp only [Bool.and_eq_true] at hokSep
  rcases hokSep with ⟨⟨hQOrd, hDeg4Any⟩, hSepAll⟩
  simp only [List.any_eq_true] at hDeg4Any
  rcases hDeg4Any with ⟨q0, hq0_mem, hq0_deg4⟩
  have hq0_ord := List.all_eq_true.mp hQOrd q0 hq0_mem
  have hq0_card := t2_quad_card hq0_ord
  have hq12_props : q1 ≠ 0 ∧ q2 ≠ 0 ∧ q1 ≠ q2 := by
    have h4 := t2_anfCoeffAt_quad_prod_deg4 (S1 := S1) (S2 := S2) hq0_ord
      0 0 (Submodule.zero_mem _) (Submodule.zero_mem _)
    have h4' : anfCoeffAt
        ({⟨q0 &&& 15, by unfold quadOrdered at hq0_ord; simp only [Bool.and_eq_true, decide_eq_true_eq] at hq0_ord; omega⟩,
          ⟨(q0 >>> 4) &&& 15, by unfold quadOrdered at hq0_ord; simp only [Bool.and_eq_true, decide_eq_true_eq] at hq0_ord; omega⟩,
          ⟨(q0 >>> 8) &&& 15, by unfold quadOrdered at hq0_ord; simp only [Bool.and_eq_true, decide_eq_true_eq] at hq0_ord; omega⟩,
          ⟨(q0 >>> 12) &&& 15, by unfold quadOrdered at hq0_ord; simp only [Bool.and_eq_true, decide_eq_true_eq] at hq0_ord; omega⟩} : Finset (Fin c.d))
        (quadFunOfAlt (natToAltMat c.d S1) * quadFunOfAlt (natToAltMat c.d S2)) = 1 := by
      simp only [add_zero] at h4
      rw [h4]
      dsimp only [S1, S2, q1, q2]; rw [hq0_deg4]; rfl
    have hxb0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
    refine ⟨fun h0 => ?_, fun h0 => ?_, fun h12 => ?_⟩
    · have hS0 : S1 = 0 := by dsimp only [S1]; rw [h0, hxb0]
      rw [hS0, natToAltMat_zero, quadFunOfAlt_zero, zero_mul, map_zero] at h4'
      exact absurd h4' (by decide)
    · have hS0 : S2 = 0 := by dsimp only [S2]; rw [h0, hxb0]
      rw [hS0, natToAltMat_zero, quadFunOfAlt_zero, mul_zero, map_zero] at h4'
      exact absurd h4' (by decide)
    · have hS12 : S1 = S2 := by dsimp only [S1, S2]; rw [h12]
      rw [hS12, f2fun_mul_self, anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) (quadFunOfAlt_mem_polySubspace _)] at h4'
      exact absurd h4' (by decide)
  rcases hq12_props with ⟨hq1_ne0, hq2_ne0, hq12_ne⟩
  rcases t2_typeL_canon c pp.qprime hg'_notP2 hx₀ hy₀ hfA heq with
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
    have h4 := t2_anfCoeffAt_quad_prod_deg4 (S1 := S1) (S2 := S2) hq0_ord
      (linForm l1) (linForm l2) (linForm_mem_affineSubspace l1) (linForm_mem_affineSubspace l2)
    change anfCoeffAt _ g' = _ at h4
    rw [anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) hg'_P3, hq0_deg4] at h4
    exact absurd h4 (by decide)
  · apply hf₂_to_f
    let S3 := xorList c.basisS q3 0
    let S4 := xorList c.basisS q4 0
    have hmem_T_of_sp : ∀ q, q ∈ (spanList qt [0]).tail! →
        ∀ l : Fin c.d → ZMod 2, quadFunOfAlt (natToAltMat c.d (xorList c.basisS q 0)) + linForm l ∈ t2QtrapSpace c pp.qprime := by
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
      rw [spanList_getElem qt idx hidx_lt, t2QtrapSpace, t2_mem_quadSpan_iff]
      refine ⟨idx, by simpa [t2QtP, qt] using hidx_lt, linForm l, linForm_mem_affineSubspace l, ?_⟩
      rw [t2QtP, xorList_xorList_map]
      have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
      rw [hx0, Nat.zero_xor]
    have hsep := List.all_eq_true.mp (List.all_eq_true.mp hSepAll q3 hq3_sp) q4 hq4_sp
    simp only [hq34, hq4x, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hsep
    have hnot_sep : ¬ (pp.quadsSep.any (fun q =>
        deg4Packed S3 S4 (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) !=
        deg4Packed S1 S2 (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15)) = true) := by
      simp only [List.any_eq_true, bne_iff_ne]
      rintro ⟨q, hq_mem, hne_d4⟩
      have hqo := List.all_eq_true.mp hQOrd q hq_mem
      have hcard := t2_quad_card hqo
      have hL := t2_anfCoeffAt_quad_prod_deg4 (S1 := S3) (S2 := S4) hqo
        (linForm l3) (linForm l4) (linForm_mem_affineSubspace l3) (linForm_mem_affineSubspace l4)
      have hR := t2_anfCoeffAt_quad_prod_deg4 (S1 := S1) (S2 := S2) hqo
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
    rcases hsep with (hsep_hit | hsame_pl) | hinter1
    · exact absurd hsep_hit hnot_sep
    · -- Branch 4a (`b4Same`): same 2-plane `{q1, q2, q1 ^^^ q2}`!
      obtain ⟨l1', l2', c1, c2, c3, hreb⟩ :=
        t2_rebasis_pair (basisS := c.basisS) (by omega) (by omega) (by omega) hq1_ne0 hq2_ne0 hq12_ne hsame_pl l3 l4
      let x34 : F2Fun c.d := quadFunOfAlt (natToAltMat c.d S3) + linForm l3
      let y34 : F2Fun c.d := quadFunOfAlt (natToAltMat c.d S4) + linForm l4
      let rem : F2Fun c.d := c1 • x34 + c2 • y34 + constFun c3
      have hremT : rem ∈ t2QtrapSpace c pp.qprime :=
        Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (hmem_T_of_sp q3 hq3_sp l3))
          (Submodule.smul_mem _ _ (hmem_T_of_sp q4 hq4_sp l4)))
          (Submodule.mem_sup_left (constFun_mem_affineSubspace _))
      let f' : F2Fun c.d := f₂ + rem
      have hf'A : f' ∈ t2AmbientSubspace c := Submodule.add_mem _ hf₂A (t2_qtrap_le_ambient c pp.qprime hremT)
      have hf'_to_f2 : f' ∈ t2QtrapSpace c pp.qprime → f₂ ∈ t2QtrapSpace c pp.qprime := fun hf'T => by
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
      have hlinM1 : linForm m1 = linForm l1 + linForm l1' := by
        funext t; simp [m1, linForm, add_mul, Finset.sum_add_distrib]
      have hlinM2 : linForm m2 = linForm l2 + linForm l2' := by
        funext t; simp [m2, linForm, add_mul, Finset.sum_add_distrib]
      have hlinL2' : linForm (l2 + m2) = linForm l2' := by
        funext t; simp only [m2, linForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        rw [← add_assoc, MulMCFiniteLadder.z2_add_self, zero_add]
      have hf'_decomp : f' = quadFunOfAlt (natToAltMat c.d S2) * linForm m1 +
          quadFunOfAlt (natToAltMat c.d S1) * linForm m2 +
          linForm m1 * linForm (l2 + m2) + linForm m2 * linForm l1 := by
        funext t
        have ht := congrFun heq' t
        have hm1t := congrFun hlinM1 t
        have hm2t := congrFun hlinM2 t
        have hl2t := congrFun hlinL2' t
        simp only [g', Pi.add_apply, Pi.mul_apply] at ht hm1t hm2t hl2t ⊢
        rw [hm1t, hm2t, hl2t]
        have hg2 := MulMCFiniteLadder.z2_add_self ((quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
          (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t))
        have h2z : (2 : ZMod 2) = 0 := by decide
        calc f' t = (f' t + (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
                      (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t)) +
                    (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
                      (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t) := by rw [add_assoc, hg2, add_zero]
          _ = (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1' t) *
                (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2' t) +
              (quadFunOfAlt (natToAltMat c.d S1) t + linForm l1 t) *
                (quadFunOfAlt (natToAltMat c.d S2) t + linForm l2 t) := by rw [← ht]
          _ = _ := by ring_nf; simp [h2z]
      have hsum_P2 : quadFunOfAlt (natToAltMat c.d S2) * linForm m1 +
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
          (linForm_mul_linForm_mem_polySubspace_two _ _))
          (linForm_mul_linForm_mem_polySubspace_two _ _)
      simp only [Bool.and_eq_true] at hokSame
      rcases hokSame with ⟨⟨hHom2, hTailCov⟩, hSolAll⟩
      let vs2 : Fin ([S2, S1].length) → Fin c.d → ZMod 2 := fun j => if j.val = 0 then m1 else m2
      let v2 : Fin ([S2, S1].length * c.d) → ZMod 2 := fun idx =>
        vs2 ⟨idx.val / c.d, Nat.div_lt_of_lt_mul (mul_comm _ c.d ▸ idx.isLt)⟩
            ⟨idx.val % c.d, Nat.mod_lt _ hd_pos⟩
      have hAnn2 : ∀ tri, tripleOrdered c.d tri = true → tri < 4096 →
          dotProduct (natToVec ([S2, S1].length * c.d) (packD3Row c.d [S2, S1] tri)) v2 = 0 := by
        intro tri htri _
        have hdp := packD3Row_dotProduct (Ss := [S2, S1]) htri vs2
        change dotProduct (natToVec ([S2, S1].length * c.d) (packD3Row c.d [S2, S1] tri)) v2 = _ at hdp
        rw [hdp]
        change ∑ j : Fin 2, dotProduct (natToVec c.d (d3RowPacked [S2, S1][j.val] tri)) (vs2 j) = 0
        simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
          List.getElem_cons_zero, List.getElem_cons_succ, vs2, ↓reduceIte, Nat.one_ne_zero,
          d3RowPacked_dotProduct htri, ← map_add]
        have hcard := t2_triple_card htri
        exact anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) hsum_P2
      obtain ⟨idx, hidx, hv2_eq⟩ := checkD3HomRref_sound hHom2 hAnn2
      let sol := xorList pp.b4Same.ker idx 0
      have hm1_eq : m1 = natToVec c.d (sol &&& ((1 <<< c.d) - 1)) := by
        simpa [vs2] using block_extract_of_eq_natToVec hd_pos vs2 hv2_eq ⟨0, by simp⟩
      have hm2_eq : m2 = natToVec c.d ((sol >>> c.d) &&& ((1 <<< c.d) - 1)) := by
        simpa [vs2] using block_extract_of_eq_natToVec hd_pos vs2 hv2_eq ⟨1, by simp⟩
      by_cases hsol0 : sol = 0
      · have hm1_0 : m1 = 0 := by rw [hm1_eq, hsol0]; simp [natToVec_zero]
        have hm2_0 : m2 = 0 := by rw [hm2_eq, hsol0]; simp [natToVec_zero]
        have hf'_0 : f' = 0 := by
          rw [hf'_decomp, hm1_0, hm2_0, linForm_zero]; funext t; simp
        rw [hf'_0]; exact Submodule.zero_mem _
      · have hsol_sp := mem_tail_of_mem_spanList_ne_zero (xorList_mem_spanList pp.b4Same.ker hidx) hsol0
        have hhit := List.all_eq_true.mp hTailCov sol hsol_sp
        simp only [List.any_eq_true, beq_iff_eq] at hhit
        rcases hhit with ⟨⟨sol', wit⟩, hw_mem, hsol_eq⟩
        dsimp only at hsol_eq; rw [hsol_eq] at hw_mem
        have hw_ok := List.all_eq_true.mp hSolAll (sol, wit) hw_mem
        obtain ⟨mf', hmf', af', haf', hf'_rep⟩ := (t2_mem_ambient_iff c hbLen f').mp hf'A
        have hf'_alt := t2_altMat_of_rep c hbAlt haf' hf'_rep
        have hqtIff' := t2_qtrap_iff c pp.qprime pp.qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hmf' hf'A hf'_alt
        let m1N := sol &&& ((1 <<< c.d) - 1)
        let m2N := (sol >>> c.d) &&& ((1 <<< c.d) - 1)
        let r0 := d2QuadMulLin c.d S2 m1N ^^^ d2QuadMulLin c.d S1 m2N
        have halt_eq : natToAltMat c.d (xorList c.basisS mf' 0) =
            natToAltMat c.d r0 + ∑ i : Fin ([m1N, m2N].length),
              wedgeMat (natToVec c.d [m1N, m2N][i.val]) (fun k => if i.val = 0 then (l2 + m2) k else l1 k) := by
          have ha1 : altMat (quadFunOfAlt (natToAltMat c.d S2) * linForm m1) = natToAltMat c.d (d2QuadMulLin c.d S2 m1N) := by
            rw [hm1_eq, altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q2)]
          have ha2 : altMat (quadFunOfAlt (natToAltMat c.d S1) * linForm m2) = natToAltMat c.d (d2QuadMulLin c.d S1 m2N) := by
            rw [hm2_eq, altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt q1)]
          have ha3 : altMat (linForm m1 * linForm (l2 + m2)) = wedgeMat (natToVec c.d m1N) (l2 + m2) := by
            rw [hm1_eq, altMat_linForm_mul_linForm]
          have ha4 : altMat (linForm m2 * linForm l1) = wedgeMat (natToVec c.d m2N) l1 := by
            rw [hm2_eq, altMat_linForm_mul_linForm]
          rw [← hf'_alt, hf'_decomp, altMat_add, altMat_add, altMat_add, ha1, ha2, ha3, ha4]
          change _ = natToAltMat c.d r0 + ∑ i : Fin 2,
            wedgeMat (natToVec c.d [m1N, m2N][i.val]) (fun k => if i.val = 0 then (l2 + m2) k else l1 k)
          simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
            List.getElem_cons_zero, List.getElem_cons_succ, ↓reduceIte, Nat.one_ne_zero]
          dsimp only [r0]; rw [natToAltMat_xor]
          ext i j; simp only [Matrix.add_apply]; ring
        exact hqtIff'.2.1.mpr (no_wedge_hit_of_dualWit hbLen hw_ok
          (fun i k => if i.val = 0 then (l2 + m2) k else l1 k) halt_eq)
    · -- Branch 4b (`b4Inter1`): 2-planes intersecting in `{qa}`!
      simp only [List.any_eq_true] at hinter1
      rcases hinter1 with ⟨e, he_mem, hsame_ad⟩
      have he_ok := List.all_eq_true.mp hokInter1 e he_mem
      simp only [Bool.and_eq_true, bne_iff_ne] at he_ok
      rcases he_ok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hqa0, hqb0⟩, hqd0⟩, hqab⟩, hqad⟩, hsame12_ab⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hPart⟩, hHom3⟩, hSolCov⟩, hSolAll⟩
      have hsame_ab_12 := samePlane3_symm hq1_ne0 hq2_ne0 hq12_ne hqa0 hqb0 hqab hsame12_ab
      obtain ⟨la, lb, cg1, cg2, cg3, hreb_g⟩ :=
        t2_rebasis_pair (basisS := c.basisS) hq1_ne0 hq2_ne0 hq12_ne hqa0 hqb0 hqab hsame_ab_12 l1 l2
      obtain ⟨l3', ld', cL1, cL2, cL3, hreb_L⟩ :=
        t2_rebasis_pair (basisS := c.basisS) (by omega) (by omega) (by omega) hqa0 hqd0 hqad hsame_ad l3 l4
      have hmem_Qstar_idx : ∀ (i : ℕ), i < 2 ^ c.rk2Basis.length → ∀ l : Fin c.d → ZMod 2,
          quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) i 0) 0)) + linForm l ∈ t2QtrapSpace c pp.qprime := by
        intro i hi l
        apply t2_qstar_le_qtrap c pp.qprime
        rw [t2QstarSpace, t2_mem_quadSpan_iff]
        refine ⟨i, by simpa [t2QstarP] using hi, linForm l, linForm_mem_affineSubspace l, ?_⟩
        rw [t2QstarP, xorList_xorList_map]
        have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
        rw [hx0, Nat.zero_xor]
      let x12 : F2Fun c.d := quadFunOfAlt (natToAltMat c.d S1) + linForm l1
      let y12 : F2Fun c.d := quadFunOfAlt (natToAltMat c.d S2) + linForm l2
      let x34 : F2Fun c.d := quadFunOfAlt (natToAltMat c.d S3) + linForm l3
      let y34 : F2Fun c.d := quadFunOfAlt (natToAltMat c.d S4) + linForm l4
      let rem_g : F2Fun c.d := cg1 • x12 + cg2 • y12 + constFun cg3
      let rem_L : F2Fun c.d := cL1 • x34 + cL2 • y34 + constFun cL3
      have hrem_gT : rem_g ∈ t2QtrapSpace c pp.qprime :=
        Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (hmem_Qstar_idx pp.i1 hi1_lt l1))
          (Submodule.smul_mem _ _ (hmem_Qstar_idx pp.i2 hi2_lt l2)))
          (Submodule.mem_sup_left (constFun_mem_affineSubspace _))
      have hrem_LT : rem_L ∈ t2QtrapSpace c pp.qprime :=
        Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (hmem_T_of_sp q3 hq3_sp l3))
          (Submodule.smul_mem _ _ (hmem_T_of_sp q4 hq4_sp l4)))
          (Submodule.mem_sup_left (constFun_mem_affineSubspace _))
      let f' : F2Fun c.d := f₂ + rem_L + rem_g
      have hf'A : f' ∈ t2AmbientSubspace c :=
        Submodule.add_mem _ (Submodule.add_mem _ hf₂A (t2_qtrap_le_ambient c pp.qprime hrem_LT))
          (t2_qtrap_le_ambient c pp.qprime hrem_gT)
      have hf'_to_f2 : f' ∈ t2QtrapSpace c pp.qprime → f₂ ∈ t2QtrapSpace c pp.qprime := fun hf'T => by
        have : f₂ = f' + rem_L + rem_g := by
          funext t; simp only [f', Pi.add_apply]
          have h1 := MulMCFiniteLadder.z2_add_self (rem_L t)
          have h2 := MulMCFiniteLadder.z2_add_self (rem_g t)
          calc f₂ t = f₂ t + (rem_L t + rem_L t) + (rem_g t + rem_g t) := by rw [h1, h2, add_zero, add_zero]
            _ = _ := by ring
        exact this ▸ Submodule.add_mem _ (Submodule.add_mem _ hf'T hrem_LT) hrem_gT
      apply hf'_to_f2
      let Sa := xorList c.basisS e.qa 0
      let Sb := xorList c.basisS e.qb 0
      let Sd := xorList c.basisS e.qd 0
      have heq' : (quadFunOfAlt (natToAltMat c.d Sa) + linForm l3') *
          (quadFunOfAlt (natToAltMat c.d Sd) + linForm ld') =
          f' + (quadFunOfAlt (natToAltMat c.d Sa) + linForm la) *
               (quadFunOfAlt (natToAltMat c.d Sb) + linForm lb) := by
        have hrg : g' = (quadFunOfAlt (natToAltMat c.d Sa) + linForm la) *
            (quadFunOfAlt (natToAltMat c.d Sb) + linForm lb) + rem_g := hreb_g
        have hrL : x34 * y34 = (quadFunOfAlt (natToAltMat c.d Sa) + linForm l3') *
            (quadFunOfAlt (natToAltMat c.d Sd) + linForm ld') + rem_L := hreb_L
        funext t
        have h1 := congrFun heq2 t; have h2 := congrFun hrg t; have h3 := congrFun hrL t
        simp only [f', Pi.add_apply, Pi.mul_apply] at h1 h2 h3 ⊢
        have hL2 := MulMCFiniteLadder.z2_add_self (rem_L t)
        calc _ = (_ + rem_L t) + rem_L t := by rw [add_assoc, hL2, add_zero]
          _ = x34 t * y34 t + rem_L t := by rw [← h3]
          _ = (f₂ t + g' t) + rem_L t := by simp only [x34, y34, S3, S4, g', Pi.add_apply, Pi.mul_apply]; rw [h1]
          _ = _ := by rw [h2]; ring
      let m2 : Fin c.d → ZMod 2 := lb + ld'
      have hlb_eq : lb = ld' + m2 := by
        funext t; dsimp only [m2]; simp only [Pi.add_apply]
        have h2 := MulMCFiniteLadder.z2_add_self (ld' t)
        calc lb t = lb t + (ld' t + ld' t) := by rw [h2, add_zero]
          _ = _ := by ring
      have hlin_lb : linForm lb = linForm ld' + linForm m2 := by
        rw [hlb_eq]; funext t; simp [linForm, add_mul, Finset.sum_add_distrib]
      have hlin_la3 : linForm (la + l3') = linForm la + linForm l3' := by
        funext t; simp [linForm, add_mul, Finset.sum_add_distrib]
      have hf'_decomp : f' = quadFunOfAlt (natToAltMat c.d Sa) * quadFunOfAlt (natToAltMat c.d Sb) +
          quadFunOfAlt (natToAltMat c.d Sa) * quadFunOfAlt (natToAltMat c.d Sd) +
          quadFunOfAlt (natToAltMat c.d Sa) * linForm m2 +
          quadFunOfAlt (natToAltMat c.d Sb) * linForm la +
          quadFunOfAlt (natToAltMat c.d Sd) * linForm l3' +
          linForm la * linForm m2 + linForm (la + l3') * linForm ld' := by
        funext t
        have ht := congrFun heq' t
        have hlt := congrFun hlin_lb t
        have hla3t := congrFun hlin_la3 t
        simp only [Pi.add_apply, Pi.mul_apply] at ht hlt hla3t ⊢
        rw [hla3t]
        have hg2 := MulMCFiniteLadder.z2_add_self ((quadFunOfAlt (natToAltMat c.d Sa) t + linForm la t) *
          (quadFunOfAlt (natToAltMat c.d Sb) t + linForm lb t))
        have h2z : (2 : ZMod 2) = 0 := by decide
        calc f' t = (f' t + (quadFunOfAlt (natToAltMat c.d Sa) t + linForm la t) *
                      (quadFunOfAlt (natToAltMat c.d Sb) t + linForm lb t)) +
                    (quadFunOfAlt (natToAltMat c.d Sa) t + linForm la t) *
                      (quadFunOfAlt (natToAltMat c.d Sb) t + linForm lb t) := by rw [add_assoc, hg2, add_zero]
          _ = (quadFunOfAlt (natToAltMat c.d Sa) t + linForm l3' t) *
                (quadFunOfAlt (natToAltMat c.d Sd) t + linForm ld' t) +
              (quadFunOfAlt (natToAltMat c.d Sa) t + linForm la t) *
                (quadFunOfAlt (natToAltMat c.d Sb) t + (linForm ld' t + linForm m2 t)) := by rw [← ht, hlt]
          _ = _ := by ring_nf; simp [h2z]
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
          (linForm_mul_linForm_mem_polySubspace_two _ _))
          (linForm_mul_linForm_mem_polySubspace_two _ _)
      let vs3 : Fin ([Sa, Sb, Sd].length) → Fin c.d → ZMod 2 :=
        fun j => if j.val = 0 then m2 else if j.val = 1 then la else l3'
      let v3 : Fin ([Sa, Sb, Sd].length * c.d) → ZMod 2 := fun idx =>
        vs3 ⟨idx.val / c.d, Nat.div_lt_of_lt_mul (mul_comm _ c.d ▸ idx.isLt)⟩
            ⟨idx.val % c.d, Nat.mod_lt _ hd_pos⟩
      have hEq3 : ∀ tri, tripleOrdered c.d tri = true → tri < 4096 →
          dotProduct (natToVec ([Sa, Sb, Sd].length * c.d) (packD3Row c.d [Sa, Sb, Sd] tri)) v3 =
            if xor (d3QuadMulQuad Sa Sb tri) (d3QuadMulQuad Sa Sd tri) then 1 else 0 := by
        intro tri htri _
        have hdp := packD3Row_dotProduct (Ss := [Sa, Sb, Sd]) htri vs3
        change dotProduct (natToVec ([Sa, Sb, Sd].length * c.d) (packD3Row c.d [Sa, Sb, Sd] tri)) v3 = _ at hdp
        rw [hdp]
        change ∑ j : Fin 3, dotProduct (natToVec c.d (d3RowPacked [Sa, Sb, Sd][j.val] tri)) (vs3 j) = _
        have hxor_z2 : ∀ p q : Bool, (if xor p q = true then (1 : ZMod 2) else 0) =
            (if p = true then 1 else 0) + (if q = true then 1 else 0) := by decide
        simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
          List.getElem_cons_zero, List.getElem_cons_succ, vs3, ↓reduceIte, Nat.one_ne_zero,
          show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          d3RowPacked_dotProduct htri, hxor_z2, d3QuadMulQuad_z2 htri]
        have hz3 := t2_anfCoeffAt_triple_eq_zero htri hdeg3_P2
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
      obtain ⟨mf', hmf', af', haf', hf'_rep⟩ := (t2_mem_ambient_iff c hbLen f').mp hf'A
      have hf'_alt := t2_altMat_of_rep c hbAlt haf' hf'_rep
      have hqtIff' := t2_qtrap_iff c pp.qprime pp.qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hmf' hf'A hf'_alt
      let r0 := (Sa &&& Sb) ^^^ (Sa &&& Sd) ^^^ d2QuadMulLin c.d Sa m2N ^^^
        d2QuadMulLin c.d Sb laN ^^^ d2QuadMulLin c.d Sd l3'N ^^^ wedgePacked c.d laN m2N
      have halt_eq : natToAltMat c.d (xorList c.basisS mf' 0) =
          natToAltMat c.d r0 + ∑ i : Fin ([laN ^^^ l3'N].length),
            wedgeMat (natToVec c.d [laN ^^^ l3'N][i.val]) ((fun _ => ld') i) := by
        have ha0 : altMat (quadFunOfAlt (natToAltMat c.d Sa) * quadFunOfAlt (natToAltMat c.d Sb)) = natToAltMat c.d (Sa &&& Sb) :=
          altMat_quadFunOfAlt_mul_quadFunOfAlt (isAltMat_xorList hbAlt e.qa) (isAltMat_xorList hbAlt e.qb)
        have ha1 : altMat (quadFunOfAlt (natToAltMat c.d Sa) * quadFunOfAlt (natToAltMat c.d Sd)) = natToAltMat c.d (Sa &&& Sd) :=
          altMat_quadFunOfAlt_mul_quadFunOfAlt (isAltMat_xorList hbAlt e.qa) (isAltMat_xorList hbAlt e.qd)
        have ha2 : altMat (quadFunOfAlt (natToAltMat c.d Sa) * linForm m2) = natToAltMat c.d (d2QuadMulLin c.d Sa m2N) := by
          rw [hm2_eq, altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt e.qa)]
        have ha3 : altMat (quadFunOfAlt (natToAltMat c.d Sb) * linForm la) = natToAltMat c.d (d2QuadMulLin c.d Sb laN) := by
          rw [hla_eq, altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt e.qb)]
        have ha4 : altMat (quadFunOfAlt (natToAltMat c.d Sd) * linForm l3') = natToAltMat c.d (d2QuadMulLin c.d Sd l3'N) := by
          rw [hl3'_eq, altMat_quadFunOfAlt_mul_linForm hd16 (isAltMat_xorList hbAlt e.qd)]
        have ha5 : altMat (linForm la * linForm m2) = natToAltMat c.d (wedgePacked c.d laN m2N) := by
          rw [hla_eq, hm2_eq, altMat_linForm_mul_linForm, ← natToAltMat_wedgePacked hd16 (and_mask_lt_two_pow _ c.d) (and_mask_lt_two_pow _ c.d)]
        have ha6 : altMat (linForm (la + l3') * linForm ld') = wedgeMat (natToVec c.d (laN ^^^ l3'N)) ld' := by
          rw [hla_eq, hl3'_eq, ← natToVec_xor, altMat_linForm_mul_linForm]
        rw [← hf'_alt, hf'_decomp, altMat_add, altMat_add, altMat_add, altMat_add, altMat_add, altMat_add,
            ha0, ha1, ha2, ha3, ha4, ha5, ha6]
        change _ = natToAltMat c.d r0 + ∑ i : Fin 1,
          wedgeMat (natToVec c.d [laN ^^^ l3'N][i.val]) ((fun _ => ld') i)
        simp only [Fin.sum_univ_one, Fin.val_zero, List.getElem_cons_zero]
        dsimp only [r0]
        rw [natToAltMat_xor, natToAltMat_xor, natToAltMat_xor, natToAltMat_xor, natToAltMat_xor]
      exact hqtIff'.2.1.mpr (no_wedge_hit_of_dualWit hbLen hw_ok (fun _ => ld') halt_eq)

private theorem t2_plane_sealed (c : Tier2ProfileCert) (pp : PlaneProfCert)
    (hd_pos : 0 < c.d) (hd16 : c.d ≤ 16) (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hRk2Eq : rk2Closure (t2AmbientSubspace c) = t2QstarSpace c)
    (hokRk2 : c.rk2Basis.all (fun (cj, aj, bj) =>
      cj < (1 <<< c.r1) && 0 < aj && aj < (1 <<< c.d) && 0 < bj && bj < (1 <<< c.d) &&
      xorList c.basisS cj 0 == wedgePacked c.d aj bj) = true)
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : (c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1))) = (1 <<< (1 <<< c.r1)) - 1)
    (hchkPP : checkPlaneProf c ((List.range c.r1).map (bitTT c.r1)) ((1 <<< (1 <<< c.r1)) - 1) pp = true)
    (hi1_lt : pp.i1 < 2 ^ c.rk2Basis.length) (hi2_lt : pp.i2 < 2 ^ c.rk2Basis.length)
    {l1 l2 : Fin c.d → ZMod 2}
    (hg'_notP2 :
      (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i1 0) 0)) + linForm l1) *
      (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i2 0) 0)) + linForm l2) ∉ polySubspace c.d 2) :
    let g' := (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i1 0) 0)) + linForm l1) *
              (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i2 0) 0)) + linForm l2)
    IsMulClosedIn (t2AmbientSubspace c ⊔ Submodule.span (ZMod 2) {g'})
      (t2QtrapSpace c pp.qprime ⊔ Submodule.span (ZMod 2) {g'}) ∧
    spanTT (c.rk2Basis.map (·.1) ++ pp.qprime) < (1 <<< (1 <<< c.r1)) - 1 ∧
    (∀ m ∈ pp.qprime, m < 2 ^ c.r1) ∧
    (pp.qtDual.foldl (fun acc H => acc &&& (((1 <<< (1 <<< c.r1)) - 1) ^^^ xorList ((List.range c.r1).map (bitTT c.r1)) H 0))
        ((1 <<< (1 <<< c.r1)) - 1) = spanTT (c.rk2Basis.map (·.1) ++ pp.qprime)) := by
  intro g'
  unfold checkPlaneProf at hchkPP
  dsimp only at hchkPP
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchkPP
  rcases hchkPP with ⟨⟨⟨⟨hokQt, hokTF⟩, hokSep⟩, hokSame⟩, hokInter1⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hokQt
  rcases hokQt with ⟨⟨⟨hQpLt_b, _⟩, hQtStrict⟩, hDualEq⟩
  have hQpLt : ∀ m ∈ pp.qprime, m < 2 ^ c.r1 := fun m hm => by
    have := List.all_eq_true.mp hQpLt_b m hm; simpa [Nat.shiftLeft_eq] using this
  have hA_le_P2 : t2AmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  refine ⟨?_, hQtStrict, hQpLt, hDualEq⟩
  refine t2_mulClosed_of_typeF_typeL (t2_qtrap_le_ambient c pp.qprime)
    (le_trans (t2_qtrap_le_ambient c pp.qprime) hA_le_P2) hA_le_P2 le_sup_left
    (hRk2Eq ▸ t2_qstar_le_qtrap c pp.qprime) ?_ ?_
  · intro x₀ hx₀ y₀ hy₀ f hfA γ heq
    exact t2_plane_typeF c pp hd16 hbLen hbAlt hinj hRk2Lt hRk2Eq hokRk2 hm4Valid hm4Cov
      hQpLt hDualEq hokTF hg'_notP2 hx₀ hy₀ hfA heq
  · intro x₀ hx₀ y₀ hy₀ f hfA heq
    exact t2_plane_typeL c pp hd_pos hd16 hbLen hbAlt hinj hRk2Lt hQpLt hDualEq
      hokSep hokSame hokInter1 hi1_lt hi2_lt hg'_notP2 hx₀ hy₀ hfA heq

/-! #### 3.3.6 Main Exports: `oneSlackSealed_of_tier2ProfileCert` & `oneSlackSealed_mul_hypEmbed_of_tier2ProfileCert` -/

private theorem t2_sup_span_eq_of_add_mem {d : ℕ} {S : Submodule (ZMod 2) (F2Fun d)} {g g' : F2Fun d}
    (hadd : g + g' ∈ S) :
    S ⊔ Submodule.span (ZMod 2) {g} = S ⊔ Submodule.span (ZMod 2) {g'} := by
  apply le_antisymm
  · apply sup_le le_sup_left
    rw [Submodule.span_singleton_le_iff_mem]
    have hg : g = (g + g') + g' := by rw [add_assoc, f2fun_add_self, add_zero]
    exact hg ▸ Submodule.add_mem _ (Submodule.mem_sup_left hadd)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self g'))
  · apply sup_le le_sup_left
    rw [Submodule.span_singleton_le_iff_mem]
    have hg' : g' = (g + g') + g := by rw [add_comm g g', add_assoc, f2fun_add_self, add_zero]
    exact hg' ▸ Submodule.add_mem _ (Submodule.mem_sup_left hadd)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self g))

private theorem t2_bool_guard_not_false {b c : Bool} (h : (if (!b) = true then false else c) = true) :
    b = true ∧ c = true := by
  cases b
  · simp at h
  · exact ⟨rfl, by simpa using h⟩

private theorem t2_not_le_qtrap_sup (c : Tier2ProfileCert) (qprime qtDual : List Nat)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hQpLt : ∀ m ∈ qprime, m < 2 ^ c.r1)
    (hQtStrict : spanTT (c.rk2Basis.map (·.1) ++ qprime) < (1 <<< (1 <<< c.r1)) - 1)
    (hDualEq : qtDual.foldl (fun acc H => acc &&& (((1 <<< (1 <<< c.r1)) - 1) ^^^ xorList ((List.range c.r1).map (bitTT c.r1)) H 0))
        ((1 <<< (1 <<< c.r1)) - 1) = spanTT (c.rk2Basis.map (·.1) ++ qprime))
    {g : F2Fun c.d} (hgA : g ∉ t2AmbientSubspace c) :
    ¬ t2AmbientSubspace c ≤ t2QtrapSpace c qprime ⊔ Submodule.span (ZMod 2) {g} := by
  obtain ⟨m_out, hm_out0, hqt_f⟩ := exists_testBit_false_of_lt_allOnes hQtStrict
  have hm_out : m_out < 2 ^ c.r1 := by simpa [Nat.shiftLeft_eq] using hm_out0
  let f_out : F2Fun c.d := quadFunOfAlt (natToAltMat c.d (xorList c.basisS m_out 0))
  have hf_out_A : f_out ∈ t2AmbientSubspace c :=
    (t2_mem_ambient_iff c hbLen f_out).mpr ⟨m_out, hm_out, 0, Submodule.zero_mem _, by rw [add_zero]⟩
  have hf_out_notT : f_out ∉ t2QtrapSpace c qprime := fun hT => by
    have halt : altMat f_out = natToAltMat c.d (xorList c.basisS m_out 0) :=
      altMat_quadFunOfAlt (isAltMat_xorList hbAlt m_out)
    have htb := (t2_qtrap_iff c qprime qtDual hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hm_out hf_out_A halt).1.mp hT
    rw [hqt_f] at htb; contradiction
  intro hle
  rcases Submodule.mem_sup.mp (hle hf_out_A) with ⟨t, ht, s, hs, heq_out⟩
  rcases Submodule.mem_span_singleton.mp hs with ⟨γ, rfl⟩
  rcases z2_eq_zero_or_one γ with rfl | rfl
  · simp only [zero_smul, add_zero] at heq_out
    exact hf_out_notT (heq_out ▸ ht)
  · simp only [one_smul] at heq_out
    have hg_eq : g = f_out + t := by
      rw [← heq_out, add_comm t g, add_assoc, f2fun_add_self, add_zero]
    exact hgA (hg_eq ▸ Submodule.add_mem _ hf_out_A (t2_qtrap_le_ambient c qprime ht))

theorem oneSlackSealed_of_tier2ProfileCert (c : Tier2ProfileCert)
    (hchk : checkTier2ProfileCert c = true) :
    OneSlackSealed (t2AmbientSubspace c) := by
  unfold checkTier2ProfileCert at hchk
  obtain ⟨hdims, hchk⟩ := t2_bool_guard_not_false hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdims
  rcases hdims with ⟨⟨⟨⟨⟨hd_pos, hd12⟩, _⟩, _⟩, hbLen⟩, hRk2Len⟩
  have hd16 : c.d ≤ 16 := by omega
  obtain ⟨hbAlt_b, hchk⟩ := t2_bool_guard_not_false hchk
  have hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S) := fun S hS =>
    isAltMat_of_isPackedAltMat (List.all_eq_true.mp hbAlt_b S hS)
  dsimp only at hchk
  have hnz : ((mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))).foldl
      (fun acc row => row.foldl (fun a x => a ||| x) acc) 0 == ((1 <<< (1 <<< c.r1)) - 1) ^^^ 1) = true := by
    by_contra h
    have hne : ((mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))).foldl
        (fun acc row => row.foldl (fun a x => a ||| x) acc) 0 != ((1 <<< (1 <<< c.r1)) - 1) ^^^ 1) = true := by
      simp [bne, Bool.eq_false_iff.mpr h]
    simp [hne] at hchk
  have hnz_eq := beq_iff_eq.mp hnz
  have hnot_bne : ((mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))).foldl
      (fun acc row => row.foldl (fun a x => a ||| x) acc) 0 != ((1 <<< (1 <<< c.r1)) - 1) ^^^ 1) = false := by
    simp [bne, hnz_eq]
  simp only [hnot_bne, Bool.false_eq_true, ↓reduceIte] at hchk
  have hinj := t2_inj c hbLen hnz_eq
  obtain ⟨hRk2M4, hchk⟩ := t2_bool_guard_not_false hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hRk2M4
  rcases hRk2M4 with ⟨⟨hokRk2, hm4Valid⟩, hm4Cov⟩
  obtain ⟨hm6Valid, hchk⟩ := t2_bool_guard_not_false hchk
  obtain ⟨hokCase1, hchk⟩ := t2_bool_guard_not_false hchk
  obtain ⟨hCubic, hchk⟩ := t2_bool_guard_not_false hchk
  obtain ⟨hPlane, _⟩ := t2_bool_guard_not_false hchk
  have hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1 := fun m hm => by
    rcases List.mem_map.mp hm with ⟨⟨cj, aj, bj⟩, hmem, rfl⟩
    have h := List.all_eq_true.mp hokRk2 (cj, aj, bj) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul] at h
    exact h.1.1.1.1.1
  have hRk2Eq : rk2Closure (t2AmbientSubspace c) = t2QstarSpace c :=
    t2_rk2Closure_eq_qstar c hd16 hbLen hbAlt hokRk2 hm4Valid hm4Cov
  have hAff : affineSubspace c.d ≤ t2AmbientSubspace c := le_sup_left
  have hP2 : t2AmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  simp only [Bool.and_eq_true, beq_iff_eq] at hCubic hPlane
  rcases hCubic with ⟨hCLen, hCAll⟩
  rcases hPlane with ⟨hPLen, hPAll⟩
  have hPropRk2 : ¬ t2AmbientSubspace c ≤ rk2Closure (t2AmbientSubspace c) := by
    have h0_mem : (0, c.cubicProfs[0]'(by omega)) ∈ (List.range 7).zip c.cubicProfs :=
      List.mem_iff_getElem.mpr ⟨0, by simp [hCLen], by simp⟩
    have hcp0 := List.all_eq_true.mp hCAll _ h0_mem
    simp only [Bool.and_eq_true, beq_iff_eq] at hcp0
    have hchk0 := hcp0.2
    unfold checkCubicProf at hchk0
    dsimp only at hchk0
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchk0
    have hokQt := hchk0.1.1.1.1.1.1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hokQt
    rcases hokQt with ⟨⟨⟨hQpLt_b, _⟩, hQtStrict⟩, hDualEq⟩
    have hQpLt : ∀ m ∈ (c.cubicProfs[0]'(by omega)).qprime, m < 2 ^ c.r1 := fun m hm => by
      have := List.all_eq_true.mp hQpLt_b m hm; simpa [Nat.shiftLeft_eq] using this
    obtain ⟨m_out, hm_out0, hqt_f⟩ := exists_testBit_false_of_lt_allOnes hQtStrict
    have hm_out : m_out < 2 ^ c.r1 := by simpa [Nat.shiftLeft_eq] using hm_out0
    let f_out : F2Fun c.d := quadFunOfAlt (natToAltMat c.d (xorList c.basisS m_out 0))
    have hf_out_A : f_out ∈ t2AmbientSubspace c :=
      (t2_mem_ambient_iff c hbLen f_out).mpr ⟨m_out, hm_out, 0, Submodule.zero_mem _, by rw [add_zero]⟩
    intro hle
    have hf_qs : f_out ∈ t2QstarSpace c := hRk2Eq ▸ hle hf_out_A
    have hf_qt : f_out ∈ t2QtrapSpace c (c.cubicProfs[0]'(by omega)).qprime :=
      t2_qstar_le_qtrap c _ hf_qs
    have halt : altMat f_out = natToAltMat c.d (xorList c.basisS m_out 0) :=
      altMat_quadFunOfAlt (isAltMat_xorList hbAlt m_out)
    have htb := (t2_qtrap_iff c _ _ hbLen hbAlt hinj hRk2Lt hQpLt hDualEq hm_out hf_out_A halt).1.mp hf_qt
    rw [hqt_f] at htb; contradiction
  refine ⟨hAff, hP2, hPropRk2, ?_⟩
  intro u hu v hv huv_notA
  by_cases huv_P2 : u * v ∈ polySubspace c.d 2
  · exact t2_case1_sealed c hd16 hbLen hbAlt hinj hRk2Lt hRk2Eq hm4Valid hm4Cov hm6Valid
      hokCase1 hu hv huv_notA huv_P2
  · rcases t2_normalize_uv c hRk2Len (hRk2Eq ▸ hu) (hRk2Eq ▸ hv) huv_P2 with
      ⟨idx, h1, h7, l1, l2, hsum, hg'_notP2, hdeg3⟩ |
      ⟨p, hp_mem, l1, l2, hsum, hg'_notP2⟩
    · -- Cubic profile `idx ∈ 1..7`
      have hidx_lt : idx - 1 < c.cubicProfs.length := by omega
      let cp := c.cubicProfs[idx - 1]'hidx_lt
      have hpair : (idx - 1, cp) ∈ (List.range 7).zip c.cubicProfs :=
        List.mem_iff_getElem.mpr ⟨idx - 1, by simp [hCLen]; omega, by simp [cp]⟩
      have hcp_ok := List.all_eq_true.mp hCAll _ hpair
      simp only [Bool.and_eq_true, beq_iff_eq] at hcp_ok
      have hcp_idx : cp.idx = idx := by omega
      rw [← hcp_idx] at hsum hg'_notP2 hdeg3
      obtain ⟨hclosed, hQtStrict, hQpLt, hDualEq⟩ := t2_cubic_sealed c cp hd_pos hd16 hbLen hbAlt hinj
        hRk2Lt hRk2Eq hokRk2 hm4Valid hm4Cov hcp_ok.2 hg'_notP2 hdeg3
      have hsum_T : u * v + linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) cp.idx 0) 0)) + linForm l2) ∈ t2QtrapSpace c cp.qprime :=
        t2_qstar_le_qtrap c cp.qprime hsum
      have hsum_A : u * v + linForm l1 * (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) cp.idx 0) 0)) + linForm l2) ∈ t2AmbientSubspace c :=
        t2_qtrap_le_ambient c cp.qprime hsum_T
      refine ⟨t2QtrapSpace c cp.qprime ⊔ Submodule.span (ZMod 2) {u * v},
        sup_le (le_trans (hRk2Eq ▸ t2_qstar_le_qtrap c cp.qprime) le_sup_left) le_sup_right, ?_,
        t2_not_le_qtrap_sup c cp.qprime cp.qtDual hbLen hbAlt hinj hRk2Lt hQpLt hQtStrict hDualEq huv_notA⟩
      rw [t2_sup_span_eq_of_add_mem hsum_A, t2_sup_span_eq_of_add_mem hsum_T]
      exact hclosed
    · -- Plane profile `p ∈ canonicalPlanePairs`
      obtain ⟨k, hk, hp_eq⟩ := List.getElem_of_mem hp_mem
      have hk_len : k < c.planeProfs.length := by
        have hcl : canonicalPlanePairs.length = 7 := rfl
        omega
      let pp := c.planeProfs[k]'hk_len
      have hpair : (p, pp) ∈ canonicalPlanePairs.zip c.planeProfs :=
        List.mem_iff_getElem.mpr ⟨k, by simp [hPLen]; omega, by simp [pp, hp_eq]⟩
      have hpp_ok := List.all_eq_true.mp hPAll _ hpair
      simp only [Bool.and_eq_true, beq_iff_eq] at hpp_ok
      rcases hpp_ok with ⟨⟨hi1_eq, hi2_eq⟩, hchkPP⟩
      have hp_bounds : p.1 < 8 ∧ p.2 < 8 := by
        have : ∀ q ∈ canonicalPlanePairs, q.1 < 8 ∧ q.2 < 8 := by decide
        exact this p hp_mem
      have hi1_lt : pp.i1 < 2 ^ c.rk2Basis.length := by rw [hRk2Len, hi1_eq]; exact hp_bounds.1
      have hi2_lt : pp.i2 < 2 ^ c.rk2Basis.length := by rw [hRk2Len, hi2_eq]; exact hp_bounds.2
      rw [← hi1_eq, ← hi2_eq] at hsum hg'_notP2
      obtain ⟨hclosed, hQtStrict, hQpLt, hDualEq⟩ := t2_plane_sealed c pp hd_pos hd16 hbLen hbAlt hinj
        hRk2Lt hRk2Eq hokRk2 hm4Valid hm4Cov hchkPP hi1_lt hi2_lt hg'_notP2
      have hsum_T : u * v +
          (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i1 0) 0)) + linForm l1) *
          (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i2 0) 0)) + linForm l2) ∈ t2QtrapSpace c pp.qprime :=
        t2_qstar_le_qtrap c pp.qprime hsum
      have hsum_A : u * v +
          (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i1 0) 0)) + linForm l1) *
          (quadFunOfAlt (natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) pp.i2 0) 0)) + linForm l2) ∈ t2AmbientSubspace c :=
        t2_qtrap_le_ambient c pp.qprime hsum_T
      refine ⟨t2QtrapSpace c pp.qprime ⊔ Submodule.span (ZMod 2) {u * v},
        sup_le (le_trans (hRk2Eq ▸ t2_qstar_le_qtrap c pp.qprime) le_sup_left) le_sup_right, ?_,
        t2_not_le_qtrap_sup c pp.qprime pp.qtDual hbLen hbAlt hinj hRk2Lt hQpLt hQtStrict hDualEq huv_notA⟩
      rw [t2_sup_span_eq_of_add_mem hsum_A, t2_sup_span_eq_of_add_mem hsum_T]
      exact hclosed

private theorem t2AmbientSubspace_eq_of_altMat_match {d r₁ : ℕ}
    (c : Tier2ProfileCert) (hcD : c.d = d) (F : (Fin d → Bool) → Fin r₁ → Bool)
    (hF_p2 : ∀ r : Fin r₁, boolFunToZ2 (fun y => F y r) ∈ polySubspace d 2)
    (rawAlts : List Nat) (hraw_len : rawAlts.length = r₁)
    (hF_alt : ∀ r : Fin r₁, altMat (boolFunToZ2 (fun y => F y r)) =
      natToAltMat d (rawAlts[r.val]'(by omega)))
    (basisCoords outCoords : List Nat)
    (hbc_len : basisCoords.length = c.basisS.length)
    (hbc_ok : (c.basisS.zip basisCoords).all (fun (S, m) => xorList rawAlts m 0 == S) = true)
    (hoc_len : outCoords.length = rawAlts.length)
    (hoc_ok : (rawAlts.zip outCoords).all (fun (R, m) => xorList c.basisS m 0 == R) = true) :
    (hcD ▸ t2AmbientSubspace c : Submodule (ZMod 2) (F2Fun d)) = ambientSubspace F := by
  subst hcD
  dsimp only
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    let S := c.basisS[j.val]
    let m := basisCoords[j.val]'(by omega)
    have hpair : (S, m) ∈ c.basisS.zip basisCoords :=
      List.mem_iff_getElem.mpr ⟨j.val, by simp [hbc_len], by simp [S, m]⟩
    have hSeq : xorList rawAlts m 0 = S :=
      beq_iff_eq.mp (List.all_eq_true.mp hbc_ok (S, m) hpair)
    let g : F2Fun c.d := ∑ r : Fin r₁, if m.testBit r.val then boolFunToZ2 (fun y => F y r) else 0
    have hgA : g ∈ ambientSubspace F := Submodule.sum_mem _ fun r _ => by
      split_ifs
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨r, rfl⟩)
      · exact Submodule.zero_mem _
    have hgP2 : g ∈ polySubspace c.d 2 := Submodule.sum_mem _ fun r _ => by
      split_ifs
      · exact hF_p2 r
      · exact Submodule.zero_mem _
    have hgAlt : altMat g = natToAltMat c.d S := by
      rw [← hSeq, natToAltMat_xorList]
      dsimp only [g]
      rw [altMat_sum]
      refine Finset.sum_equiv (finCongr hraw_len.symm) (fun _ => by simp) fun r _ => ?_
      change altMat (if m.testBit r.val = true then boolFunToZ2 (fun y => F y r) else 0) =
        (if m.testBit r.val = true then (1 : ZMod 2) else 0) • natToAltMat c.d (rawAlts[r.val]'(by omega))
      by_cases hbit : m.testBit r.val = true
      · simp only [hbit, ↓reduceIte, one_smul]; exact hF_alt r
      · have hbf : m.testBit r.val = false := Bool.eq_false_iff.mpr hbit
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, zero_smul]
        exact altMat_eq_zero_of_affine (Submodule.zero_mem _)
    obtain ⟨aff, haff, hgeq⟩ := eq_quadFunOfAlt_add_affine hgP2
    rw [hgAlt] at hgeq
    have hqeq : quadFunOfAlt (natToAltMat c.d S) = g + aff := by
      rw [hgeq, add_assoc, f2fun_add_self, add_zero]
    change quadFunOfAlt (natToAltMat c.d S) ∈ ambientSubspace F
    rw [hqeq]
    exact Submodule.add_mem _ hgA (Submodule.mem_sup_left haff)
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    let R := rawAlts[r.val]'(by omega)
    let m := outCoords[r.val]'(by omega)
    have hpair : (R, m) ∈ rawAlts.zip outCoords :=
      List.mem_iff_getElem.mpr ⟨r.val, by simp [hoc_len, hraw_len], by simp [R, m]⟩
    have hReq : xorList c.basisS m 0 = R :=
      beq_iff_eq.mp (List.all_eq_true.mp hoc_ok (R, m) hpair)
    obtain ⟨aff, haff, hfeq⟩ := eq_quadFunOfAlt_add_affine (hF_p2 r)
    rw [hF_alt r] at hfeq
    change boolFunToZ2 (fun y => F y r) = quadFunOfAlt (natToAltMat c.d R) + aff at hfeq
    rw [← hReq] at hfeq
    change boolFunToZ2 (fun y => F y r) ∈ t2AmbientSubspace c
    rw [hfeq]
    exact Submodule.add_mem _ (Submodule.mem_sup_right (quadFunOfAlt_xorList_mem_span c.basisS m))
      (Submodule.mem_sup_left haff)

private theorem t2_oneSlackSealed_cast {d₁ d₂ : ℕ} (h : d₁ = d₂) {A : Submodule (ZMod 2) (F2Fun d₁)}
    (hS : OneSlackSealed A) : OneSlackSealed (h ▸ A) := by
  subst h; exact hS

private theorem t2_polyMulF2Asym_mem_polySubspace_two {na nb dSub : ℕ}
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

theorem oneSlackSealed_mul_hypEmbed_of_tier2ProfileCert {na nb h0 : ℕ} (hd : na + nb - 1 ≤ 16)
    (hpos : 0 < h0) (hlt : h0 < 2 ^ (na + nb))
    (c : Tier2ProfileCert) (basisCoords outCoords : List Nat)
    (hchk : checkTier2ProfileCert c = true)
    (hmatch : checkRestrictedMulMatchT2 na nb (some h0) c basisCoords outCoords = true) :
    ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y))) := by
  intro γ
  have hseal := oneSlackSealed_of_tier2ProfileCert c hchk
  unfold checkRestrictedMulMatchT2 at hmatch
  dsimp only at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨⟨hD, hbc_len⟩, hbc_ok⟩, hoc_len⟩, hoc_ok⟩
  have heq := t2AmbientSubspace_eq_of_altMat_match c hD
    (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y))
    (fun r => t2_polyMulF2Asym_mem_polySubspace_two (hypEmbed_isAffineMap hpos hlt γ) r)
    (rawRestrictedMulAlts na nb (some h0)) (by simp [rawRestrictedMulAlts])
    (fun r => altMat_polyMulF2Asym_hypEmbed hd hpos hlt γ r) basisCoords outCoords
    hbc_len hbc_ok hoc_len hoc_ok
  exact heq ▸ t2_oneSlackSealed_cast hD hseal

end MulMCFiniteLadder.Mul56.Core
