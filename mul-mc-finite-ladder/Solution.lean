module

public import MulMCFiniteLadder

/-!
# Solution Module for `mul-mc-finite-ladder`

Exports complete, pure-kernel proofs of all 15 headline theorems stated in
`Challenge.lean` under the exact same declaration names and syntactically identical types
in namespace `MulMCFiniteLadder`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MulMCFiniteLadder

open scoped BigOperators

/-- Unconditional multiplicative complexity lower bound `MC(Mul_{4,5}) ≥ 11`. -/
theorem mul_4_5_mc_ge_11 (C : MCCircuit 9 8) (hC : ∀ x, C.eval x = polyMulF2Asym 4 5 x) :
    11 ≤ C.mcSize :=
  Mul45.Floor.polyMulF2Asym_4_5_mc_ge_11 C hC

/-- Unconditional full-`B₂` nonlinear-gate lower bound `11 ≤ C.nonlinearGateCount` for `Mul_{4,5}`. -/
theorem mul_4_5_b2_nl_ge_11 (C : B2Circuit 9 8) (hC : ∀ x, C.eval x = polyMulF2Asym 4 5 x) :
    11 ≤ C.nonlinearGateCount :=
  Mul45.Floor.polyMulF2Asym_4_5_b2_nonlinear_ge_11 C hC

/-- Explicit 12-`AND` bilinear upper bound (`11 ≤ MC(Mul_{4,5}) ≤ 12`). -/
theorem mul_4_5_mc_le_12 :
    ∃ C : MCCircuit 9 8, C.mcSize ≤ 12 ∧ ∀ x, C.eval x = polyMulF2Asym 4 5 x :=
  Mul45.Floor.polyMulF2Asym_4_5_mc_le_12

/-- Unconditional multiplicative complexity lower bound `MC(Mul₅) ≥ 12`. -/
theorem mul_5_mc_ge_12 (C : MCCircuit 10 9) (hC : ∀ x, C.eval x = polyMulF2Sym 5 x) :
    12 ≤ C.mcSize :=
  Mul5.Floor.polyMulF2_5_mc_ge_12 C hC

/-- Unconditional full-`B₂` nonlinear-gate lower bound `12 ≤ C.nonlinearGateCount` for `Mul₅`. -/
theorem mul_5_b2_nl_ge_12 (C : B2Circuit 10 9) (hC : ∀ x, C.eval x = polyMulF2Sym 5 x) :
    12 ≤ C.nonlinearGateCount :=
  Mul5.Floor.polyMulF2_5_b2_nonlinear_ge_12 C hC

/-- Explicit 13-`AND` symmetric Montgomery upper bound (`12 ≤ MC(Mul₅) ≤ 13`). -/
theorem mul_5_mc_le_13 :
    ∃ C : MCCircuit 10 9, C.mcSize ≤ 13 ∧ ∀ x, C.eval x = polyMulF2Sym 5 x :=
  Mul5.Floor.polyMulF2_5_mc_le_13

/-- Unconditional multiplicative complexity lower bound `MC(Mul_{5,6}) ≥ 13`. -/
theorem mul_5_6_mc_ge_13 (C : MCCircuit 11 10) (hC : ∀ x, C.eval x = polyMulF2Asym 5 6 x) :
    13 ≤ C.mcSize :=
  Mul56.Floor.polyMulF2Asym_5_6_mc_ge_13 C hC

/-- Unconditional full-`B₂` nonlinear-gate lower bound `13 ≤ C.nonlinearGateCount` for `Mul_{5,6}`. -/
theorem mul_5_6_b2_nl_ge_13 (C : B2Circuit 11 10) (hC : ∀ x, C.eval x = polyMulF2Asym 5 6 x) :
    13 ≤ C.nonlinearGateCount :=
  Mul56.Floor.polyMulF2Asym_5_6_b2_nonlinear_ge_13 C hC

/-- Explicit 16-`AND` bilinear upper bound (`13 ≤ MC(Mul_{5,6}) ≤ 16`). -/
theorem mul_5_6_mc_le_16 :
    ∃ C : MCCircuit 11 10, C.mcSize ≤ 16 ∧ ∀ x, C.eval x = polyMulF2Asym 5 6 x :=
  Mul56.Floor.polyMulF2Asym_5_6_mc_le_16

/-- Unconditional multiplicative complexity lower bound `MC(Mul₆) ≥ 14`. -/
theorem mul_6_mc_ge_14 (C : MCCircuit 12 11) (hC : ∀ x, C.eval x = polyMulF2Sym 6 x) :
    14 ≤ C.mcSize :=
  Mul6.Floor.polyMulF2_6_mc_ge_14 C hC

/-- Unconditional full-`B₂` nonlinear-gate lower bound `14 ≤ C.nonlinearGateCount` for `Mul₆`. -/
theorem mul_6_b2_nl_ge_14 (C : B2Circuit 12 11) (hC : ∀ x, C.eval x = polyMulF2Sym 6 x) :
    14 ≤ C.nonlinearGateCount :=
  Mul6.Floor.polyMulF2_6_b2_nonlinear_ge_14 C hC

/-- Explicit 17-`AND` bilinear upper bound (`14 ≤ MC(Mul₆) ≤ 17`). -/
theorem mul_6_mc_le_17 :
    ∃ C : MCCircuit 12 11, C.mcSize ≤ 17 ∧ ∀ x, C.eval x = polyMulF2Sym 6 x :=
  Mul6.Floor.polyMulF2_6_mc_le_17

/-- Unconditional multiplicative complexity lower bound `MC(Mul₇) ≥ 16`. -/
theorem mul_7_mc_ge_16 (C : MCCircuit 14 13) (hC : ∀ x, C.eval x = polyMulF2Sym 7 x) :
    16 ≤ C.mcSize :=
  Mul7.Floor.polyMulF2_7_mc_ge_16 C hC

/-- Unconditional full-`B₂` nonlinear-gate lower bound `16 ≤ C.nonlinearGateCount` for `Mul₇`. -/
theorem mul_7_b2_nl_ge_16 (C : B2Circuit 14 13) (hC : ∀ x, C.eval x = polyMulF2Sym 7 x) :
    16 ≤ C.nonlinearGateCount :=
  Mul7.Floor.polyMulF2_7_b2_nonlinear_ge_16 C hC

/-- Explicit 22-`AND` CRT bilinear upper bound (`16 ≤ MC(Mul₇) ≤ 22`). -/
theorem mul_7_mc_le_22 :
    ∃ C : MCCircuit 14 13, C.mcSize ≤ 22 ∧ ∀ x, C.eval x = polyMulF2Sym 7 x :=
  Mul7.Floor.polyMulF2_7_mc_le_22

end MulMCFiniteLadder
