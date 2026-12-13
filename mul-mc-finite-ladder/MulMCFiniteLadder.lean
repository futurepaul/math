module

public import MulMCFiniteLadder.Spec
public import MulMCFiniteLadder.Mul45.Floor
public import MulMCFiniteLadder.Mul5.Floor
public import MulMCFiniteLadder.Mul56.Floor
public import MulMCFiniteLadder.Mul6.Floor
public import MulMCFiniteLadder.Mul7.Floor

/-!
# Root Library for `mul-mc-finite-ladder`

Re-exports all five pure-kernel, zero-SAT multiplicative complexity formalizations across the
unbroken finite ladder `Mul_{4,5}, Mul_5, Mul_{5,6}, Mul_6, Mul_7` over `𝔽₂`, and bundles all
15 headline theorems into `MulMCFiniteLadder.mul_mc_finite_ladder_master`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MulMCFiniteLadder

/-- Unified master summary theorem bundling all 15 finite-ladder multiplicative complexity bounds
(unrestricted `MCCircuit` lower bounds, full-`B₂` nonlinear-gate lower bounds, and explicit bilinear
`MCCircuit` upper bounds) for `Mul_{4,5}`, `Mul_5`, `Mul_{5,6}`, `Mul_6`, and `Mul_7`. -/
theorem mul_mc_finite_ladder_master :
    (∀ C : MCCircuit 9 8, (∀ x, C.eval x = polyMulF2Asym 4 5 x) → 11 ≤ C.mcSize) ∧
    (∀ C : B2Circuit 9 8, (∀ x, C.eval x = polyMulF2Asym 4 5 x) → 11 ≤ C.nonlinearGateCount) ∧
    (∃ C : MCCircuit 9 8, C.mcSize ≤ 12 ∧ ∀ x, C.eval x = polyMulF2Asym 4 5 x) ∧
    (∀ C : MCCircuit 10 9, (∀ x, C.eval x = polyMulF2Sym 5 x) → 12 ≤ C.mcSize) ∧
    (∀ C : B2Circuit 10 9, (∀ x, C.eval x = polyMulF2Sym 5 x) → 12 ≤ C.nonlinearGateCount) ∧
    (∃ C : MCCircuit 10 9, C.mcSize ≤ 13 ∧ ∀ x, C.eval x = polyMulF2Sym 5 x) ∧
    (∀ C : MCCircuit 11 10, (∀ x, C.eval x = polyMulF2Asym 5 6 x) → 13 ≤ C.mcSize) ∧
    (∀ C : B2Circuit 11 10, (∀ x, C.eval x = polyMulF2Asym 5 6 x) → 13 ≤ C.nonlinearGateCount) ∧
    (∃ C : MCCircuit 11 10, C.mcSize ≤ 16 ∧ ∀ x, C.eval x = polyMulF2Asym 5 6 x) ∧
    (∀ C : MCCircuit 12 11, (∀ x, C.eval x = polyMulF2Sym 6 x) → 14 ≤ C.mcSize) ∧
    (∀ C : B2Circuit 12 11, (∀ x, C.eval x = polyMulF2Sym 6 x) → 14 ≤ C.nonlinearGateCount) ∧
    (∃ C : MCCircuit 12 11, C.mcSize ≤ 17 ∧ ∀ x, C.eval x = polyMulF2Sym 6 x) ∧
    (∀ C : MCCircuit 14 13, (∀ x, C.eval x = polyMulF2Sym 7 x) → 16 ≤ C.mcSize) ∧
    (∀ C : B2Circuit 14 13, (∀ x, C.eval x = polyMulF2Sym 7 x) → 16 ≤ C.nonlinearGateCount) ∧
    (∃ C : MCCircuit 14 13, C.mcSize ≤ 22 ∧ ∀ x, C.eval x = polyMulF2Sym 7 x) :=
  ⟨Mul45.Floor.polyMulF2Asym_4_5_mc_ge_11,
   Mul45.Floor.polyMulF2Asym_4_5_b2_nonlinear_ge_11,
   Mul45.Floor.polyMulF2Asym_4_5_mc_le_12,
   Mul5.Floor.polyMulF2_5_mc_ge_12,
   Mul5.Floor.polyMulF2_5_b2_nonlinear_ge_12,
   Mul5.Floor.polyMulF2_5_mc_le_13,
   Mul56.Floor.polyMulF2Asym_5_6_mc_ge_13,
   Mul56.Floor.polyMulF2Asym_5_6_b2_nonlinear_ge_13,
   Mul56.Floor.polyMulF2Asym_5_6_mc_le_16,
   Mul6.Floor.polyMulF2_6_mc_ge_14,
   Mul6.Floor.polyMulF2_6_b2_nonlinear_ge_14,
   Mul6.Floor.polyMulF2_6_mc_le_17,
   Mul7.Floor.polyMulF2_7_mc_ge_16,
   Mul7.Floor.polyMulF2_7_b2_nonlinear_ge_16,
   Mul7.Floor.polyMulF2_7_mc_le_22⟩

end MulMCFiniteLadder
