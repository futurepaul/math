module

public import MulMCFiniteLadder.Mul6.Core
public import MulMCFiniteLadder.Mul6.Shard0
public import MulMCFiniteLadder.Mul6.Shard1
public import MulMCFiniteLadder.Mul6.Shard2
public import MulMCFiniteLadder.Mul6.Shard3
public import MulMCFiniteLadder.Mul6.Shard4
public import MulMCFiniteLadder.Mul6.Shard5
public import MulMCFiniteLadder.Mul6.Shard6
public import MulMCFiniteLadder.Mul6.Shard7
public import MulMCFiniteLadder.Mul6.Shard8
public import MulMCFiniteLadder.Mul6.Shard9
public import MulMCFiniteLadder.Mul6.Shard10
public import MulMCFiniteLadder.Mul6.Shard11
public import MulMCFiniteLadder.Mul6.Shard12
public import MulMCFiniteLadder.Mul6.Shard13
public import MulMCFiniteLadder.Mul6.Shard14
public import MulMCFiniteLadder.Mul6.Shard15
public import MulMCFiniteLadder.Mul56.Core
public import MulMCFiniteLadder.Mul56.Cert0x4
public import MulMCFiniteLadder.Mul56.Shard0
public import MulMCFiniteLadder.Mul56.Shard1
public import MulMCFiniteLadder.Mul56.Shard2
public import MulMCFiniteLadder.Mul56.Shard3
public import MulMCFiniteLadder.Mul56.Shard4
public import MulMCFiniteLadder.Mul56.Shard5
public import MulMCFiniteLadder.Mul56.Shard6
public import MulMCFiniteLadder.Mul56.Shard7

/-!
# Wave 38-Mac — Unconditional Bounds `13 ≤ MC(Mul_{5,6} : 𝔽₂¹¹ → 𝔽₂¹⁰) ≤ 16` & Full-`B₂` Transfer `13 ≤ C_{B₂}^{nl}(Mul_{5,6})`

This module assembles:
* `375` `Mul_{5,6}` hyperplane orbit representatives (`374` Tier-1 across `Mul6.Shard0..15`
  and `Mul56.Shard0..7` + `1` pure-kernel Tier-2 per-profile certificate `h = 0x4` in
  `Mul56ExactMC13Cert0x4`) covering all `2,047 / 2,047` hyperplanes of `𝔽₂¹¹`;
* `82` `Mul_5` Q-Orb 1&2 hyperplane orbit representatives + self-cert `(5, 5)` achieving
  `bad_q0 = 0 / 2,048` via `embedMul56B0`;
* `19` `Mul_{4,5}` Q-Orb 3 hyperplane orbit representatives + self-cert `(4, 5)` achieving
  `bad_q0inf = 0 / 2,048` via `embedMul56K1` and `embedMul56K2`.

Applying Theorem 33.1 (`mc_ge_of_homomorphism_drop_by_one` and
`b2_nonlinear_ge_of_homomorphism_drop_by_one`) yields the unconditional, pure-kernel lower bounds:

* `polyMulF2Asym_5_6_mc_ge_13` : `∀ C : MCCircuit 11 10, (∀ x, C.eval x = polyMulF2Asym 5 6 x) → 13 ≤ C.mcSize`
* `polyMulF2Asym_5_6_b2_nonlinear_ge_13` : `∀ C : B2Circuit 11 10, (∀ x, C.eval x = polyMulF2Asym 5 6 x) → 13 ≤ C.nonlinearGateCount`
* `polyMulF2Asym_5_6_mc_le_16` : `∃ C : MCCircuit 11 10, C.mcSize ≤ 16 ∧ ∀ x, C.eval x = polyMulF2Asym 5 6 x`
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace MulMCFiniteLadder.Mul56.Floor

open scoped BigOperators Matrix
open MulMCFiniteLadder
open MulMCFiniteLadder.Foundation
open MulMCFiniteLadder.Mul6.Core
open MulMCFiniteLadder.Mul6.Shard0
open MulMCFiniteLadder.Mul6.Shard1
open MulMCFiniteLadder.Mul6.Shard2
open MulMCFiniteLadder.Mul6.Shard3
open MulMCFiniteLadder.Mul6.Shard4
open MulMCFiniteLadder.Mul6.Shard5
open MulMCFiniteLadder.Mul6.Shard6
open MulMCFiniteLadder.Mul6.Shard7
open MulMCFiniteLadder.Mul6.Shard8
open MulMCFiniteLadder.Mul6.Shard9
open MulMCFiniteLadder.Mul6.Shard10
open MulMCFiniteLadder.Mul6.Shard11
open MulMCFiniteLadder.Mul6.Shard12
open MulMCFiniteLadder.Mul6.Shard13
open MulMCFiniteLadder.Mul6.Shard14
open MulMCFiniteLadder.Mul6.Shard15
open MulMCFiniteLadder.Mul56.Core
open MulMCFiniteLadder.Mul56.Cert0x4
open MulMCFiniteLadder.Mul56.Shard0
open MulMCFiniteLadder.Mul56.Shard1
open MulMCFiniteLadder.Mul56.Shard2
open MulMCFiniteLadder.Mul56.Shard3
open MulMCFiniteLadder.Mul56.Shard4
open MulMCFiniteLadder.Mul56.Shard5
open MulMCFiniteLadder.Mul56.Shard6
open MulMCFiniteLadder.Mul56.Shard7

/-! ## Section 1: Shard Aggregation & Orbit Coverage Verification -/

def allM56Reps_56 : List Nat :=
  4 ::
  (m56Reps_0 ++ m56Reps_1 ++ m56Reps_2 ++ m56Reps_3 ++
   m56Reps_4 ++ m56Reps_5 ++ m56Reps_6 ++ m56Reps_7 ++
   m56Reps_8 ++ m56Reps_9 ++ m56Reps_10 ++ m56Reps_11 ++
   m56Reps_12 ++ m56Reps_13 ++ m56Reps_14 ++ m56Reps_15 ++
   m56ExtraReps_0 ++ m56ExtraReps_1 ++ m56ExtraReps_2 ++ m56ExtraReps_3 ++
   m56ExtraReps_4 ++ m56ExtraReps_5 ++ m56ExtraReps_6 ++ m56ExtraReps_7)

def allM5Reps_56 : List Nat :=
  m5Reps_0 ++ m5Reps_1 ++ m5Reps_2 ++ m5Reps_3 ++
  m5Reps_4 ++ m5Reps_5 ++ m5Reps_6 ++ m5Reps_7 ++
  m5Reps_8 ++ m5Reps_9 ++ m5Reps_10 ++ m5Reps_11 ++
  m5Reps_12 ++ m5Reps_13 ++ m5Reps_14 ++ m5Reps_15 ++
  m5ExtraReps_0 ++ m5ExtraReps_1 ++ m5ExtraReps_2 ++ m5ExtraReps_3 ++
  m5ExtraReps_4 ++ m5ExtraReps_5 ++ m5ExtraReps_6 ++ m5ExtraReps_7

def allM45Reps_56 : List Nat :=
  m45Reps_0 ++ m45Reps_1 ++ m45Reps_2 ++ m45Reps_3 ++
  m45Reps_4 ++ m45Reps_5 ++ m45Reps_6 ++ m45Reps_7

private theorem allM56Reps_56_sealed : ∀ h0 ∈ allM56Reps_56, 0 < h0 ∧ h0 < 2 ^ (5 + 6) ∧
    ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym 5 6 (hypEmbed (5 + 6) h0 γ y))) := by
  intro h0 hh0
  simp only [allM56Reps_56, List.mem_cons, List.mem_append] at hh0
  rcases hh0 with rfl | (((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact ⟨by decide, by decide, cert_m56_5_6_4_t2_sealed⟩
  · exact m56Reps_0_sealed h0 h
  · exact m56Reps_1_sealed h0 h
  · exact m56Reps_2_sealed h0 h
  · exact m56Reps_3_sealed h0 h
  · exact m56Reps_4_sealed h0 h
  · exact m56Reps_5_sealed h0 h
  · exact m56Reps_6_sealed h0 h
  · exact m56Reps_7_sealed h0 h
  · exact m56Reps_8_sealed h0 h
  · exact m56Reps_9_sealed h0 h
  · exact m56Reps_10_sealed h0 h
  · exact m56Reps_11_sealed h0 h
  · exact m56Reps_12_sealed h0 h
  · exact m56Reps_13_sealed h0 h
  · exact m56Reps_14_sealed h0 h
  · exact m56Reps_15_sealed h0 h
  · exact m56ExtraReps_0_sealed h0 h
  · exact m56ExtraReps_1_sealed h0 h
  · exact m56ExtraReps_2_sealed h0 h
  · exact m56ExtraReps_3_sealed h0 h
  · exact m56ExtraReps_4_sealed h0 h
  · exact m56ExtraReps_5_sealed h0 h
  · exact m56ExtraReps_6_sealed h0 h
  · exact m56ExtraReps_7_sealed h0 h

private theorem allM5Reps_56_sealed : ∀ h0 ∈ allM5Reps_56, 0 < h0 ∧ h0 < 2 ^ (5 + 5) ∧
    ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym 5 5 (hypEmbed (5 + 5) h0 γ y))) := by
  intro h0 hh0
  simp only [allM5Reps_56, List.mem_append] at hh0
  rcases hh0 with ((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact m5Reps_0_sealed h0 h
  · exact m5Reps_1_sealed h0 h
  · exact m5Reps_2_sealed h0 h
  · exact m5Reps_3_sealed h0 h
  · exact m5Reps_4_sealed h0 h
  · exact m5Reps_5_sealed h0 h
  · exact m5Reps_6_sealed h0 h
  · exact m5Reps_7_sealed h0 h
  · exact m5Reps_8_sealed h0 h
  · exact m5Reps_9_sealed h0 h
  · exact m5Reps_10_sealed h0 h
  · exact m5Reps_11_sealed h0 h
  · exact m5Reps_12_sealed h0 h
  · exact m5Reps_13_sealed h0 h
  · exact m5Reps_14_sealed h0 h
  · exact m5Reps_15_sealed h0 h
  · exact m5ExtraReps_0_sealed h0 h
  · exact m5ExtraReps_1_sealed h0 h
  · exact m5ExtraReps_2_sealed h0 h
  · exact m5ExtraReps_3_sealed h0 h
  · exact m5ExtraReps_4_sealed h0 h
  · exact m5ExtraReps_5_sealed h0 h
  · exact m5ExtraReps_6_sealed h0 h
  · exact m5ExtraReps_7_sealed h0 h

private theorem allM45Reps_56_sealed : ∀ h0 ∈ allM45Reps_56, 0 < h0 ∧ h0 < 2 ^ (4 + 5) ∧
    ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym 4 5 (hypEmbed (4 + 5) h0 γ y))) := by
  intro h0 hh0
  simp only [allM45Reps_56, List.mem_append] at hh0
  rcases hh0 with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact m45Reps_0_sealed h0 h
  · exact m45Reps_1_sealed h0 h
  · exact m45Reps_2_sealed h0 h
  · exact m45Reps_3_sealed h0 h
  · exact m45Reps_4_sealed h0 h
  · exact m45Reps_5_sealed h0 h
  · exact m45Reps_6_sealed h0 h
  · exact m45Reps_7_sealed h0 h

private theorem mul56_all_planes_covered :
    orbitMask 5 6 allM56Reps_56 = (1 <<< 2048) - 2 := by
  decide +kernel

private theorem mul56_q12_covered :
    (let m := orbitMask 5 5 allM5Reps_56 ||| 1
     (List.range 2048).all fun l =>
       m.testBit (projMul56B0 l false) || m.testBit (projMul56B0 l true)) = true := by
  decide +kernel

private theorem mul56_q3_covered :
    (let m := orbitMask 4 5 allM45Reps_56 ||| 1
     (List.range 2048).all fun l =>
       m.testBit (projMul56K1 l false false) || m.testBit (projMul56K1 l false true) ||
       m.testBit (projMul56K1 l true false) || m.testBit (projMul56K1 l true true) ||
       m.testBit (projMul56K2 l false false) || m.testBit (projMul56K2 l false true) ||
       m.testBit (projMul56K2 l true false) || m.testBit (projMul56K2 l true true)) = true := by
  decide +kernel

private theorem testBit_two_pow_sub_two_56 {n h : ℕ} (hpos : 0 < h) (hlt : h < n) :
    (((1 <<< n) - 2 : ℕ)).testBit h = true := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  have h2 : (2 ^ n - 1 : ℕ) = ((2 ^ n - 2) ||| 1) := by
    have hn : 1 ≤ n := by omega
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have hpos1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    have hbit0 : (2 ^ n - 2).testBit 0 = false := by
      rw [Nat.testBit_zero]; exact decide_eq_false (by omega)
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero => rw [Nat.testBit_or, hbit0, Nat.testBit_two_pow_sub_one]; simp; omega
    | succ k' =>
        have h1 : (2 ^ n - 1).testBit (k' + 1) = (2 ^ n - 2).testBit (k' + 1) := by
          rw [Nat.testBit_succ, Nat.testBit_succ]
          have hdiv : (2 ^ n - 1) / 2 = (2 ^ n - 2) / 2 := by omega
          rw [hdiv]
        rw [h1, Nat.testBit_or]
        have h0 : (1 : ℕ).testBit (k' + 1) = false := by rw [Nat.testBit_succ]; simp
        rw [h0, Bool.or_false]
  have htb1 := congrArg (fun m => m.testBit h) h2
  rw [Nat.testBit_two_pow_sub_one, Nat.testBit_or] at htb1
  have h1h : (1 : ℕ).testBit h = false := by
    cases h with
    | zero => omega
    | succ h' => rw [Nat.testBit_succ]; simp
  simp [hlt, h1h] at htb1
  exact htb1

private theorem mul56_plane_sealed {h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ 11) (γ : Bool) :
    OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym 5 6 (hypEmbed 11 h γ y))) := by
  have hmem : (orbitMask 5 6 allM56Reps_56).testBit h = true := by
    rw [mul56_all_planes_covered]
    exact testBit_two_pow_sub_two_56 hpos (by omega)
  exact oneSlackSealed_mul_hypEmbed_of_orbitMask checkPascalValid_5_6 allM56Reps_56 allM56Reps_56_sealed hmem γ

/-! ## Section 2: `Mul_{5,6}` Ambient Properties & Explicit `rk2Closure` Characterization -/

private theorem mul56_ambient_eq :
    certAmbientSubspace cert_self_5_6_none = ambientSubspace (polyMulF2Asym 5 6) := by
  obtain ⟨_, heq⟩ := certAmbientSubspace_eq_mul_none (na := 5) (nb := 6) (by decide)
    cert_self_5_6_none
    [1, 2, 4, 8, 16, 32, 64, 128, 256, 512]
    [1, 2, 4, 8, 16, 32, 64, 128, 256, 512]
    cert_self_5_6_none_ok.1 cert_self_5_6_none_ok.2
  exact heq

private theorem mul56_finrank :
    Module.finrank (ZMod 2) (ambientSubspace (polyMulF2Asym 5 6)) = 11 + 1 + 10 := by
  rw [← mul56_ambient_eq]
  exact finrank_certAmbientSubspace_of_tier1Cert cert_self_5_6_none cert_self_5_6_none_ok.1

private theorem mul56_rk2Closure_decomp {u : F2Fun 11}
    (hu : u ∈ rk2Closure (ambientSubspace (polyMulF2Asym 5 6))) :
    ∃ (a0 a1 a2 c : ZMod 2) (l : ℕ), l < 2 ^ 11 ∧
      u = a0 • mul56Q0 + a1 • mul56Q1 + a2 • mul56QInf + linForm (natToVec 11 l) + constFun c := by
  have hq_eq : rk2Closure (ambientSubspace (polyMulF2Asym 5 6)) = certQstarSpace cert_self_5_6_none :=
    (congrArg rk2Closure mul56_ambient_eq.symm).trans
      (rk2Closure_eq_qstar_of_tier1Cert cert_self_5_6_none cert_self_5_6_none_ok.1)
  rw [hq_eq] at hu
  change u ∈ affineSubspace 11 ⊔ Submodule.span (ZMod 2)
    (Set.range fun j : Fin (certQstarP cert_self_5_6_none).length =>
      quadFunOfAlt (natToAltMat 11 (certQstarP cert_self_5_6_none)[j.val])) at hu
  rcases Submodule.mem_sup.mp hu with ⟨aff, haff, q, hq, rfl⟩
  have hqP : certQstarP cert_self_5_6_none =
      [wedgePacked 11 32 1, wedgePacked 11 2016 31, wedgePacked 11 1024 16] := by
    decide +kernel
  have hq_span : q ∈ Submodule.span (ZMod 2) ({mul56Q0, mul56Q1, mul56QInf} : Set (F2Fun 11)) ⊔ affineSubspace 11 := by
    have hle : Submodule.span (ZMod 2) (Set.range fun j : Fin (certQstarP cert_self_5_6_none).length =>
        quadFunOfAlt (natToAltMat 11 (certQstarP cert_self_5_6_none)[j.val])) ≤
        Submodule.span (ZMod 2) ({mul56Q0, mul56Q1, mul56QInf} : Set (F2Fun 11)) ⊔ affineSubspace 11 := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      have hquad_eq : ∀ (a b : ℕ) (ha : a < 2 ^ 11) (hb : b < 2 ^ 11),
          quadFunOfAlt (natToAltMat 11 (wedgePacked 11 a b)) +
            linForm (natToVec 11 b) * linForm (natToVec 11 a) ∈ affineSubspace 11 := by
        intro a b ha hb
        have hlm : linForm (natToVec 11 b) * linForm (natToVec 11 a) ∈ polySubspace 11 2 := by
          have h1 : linForm (natToVec 11 b) ∈ polySubspace 11 1 := by
            rw [polySubspace_one_eq_affineSubspace]; exact linForm_mem_affineSubspace _
          have h2 : linForm (natToVec 11 a) ∈ polySubspace 11 1 := by
            rw [polySubspace_one_eq_affineSubspace]; exact linForm_mem_affineSubspace _
          exact polySubspace_mul_mem h1 h2
        obtain ⟨af, haf, heq⟩ := eq_quadFunOfAlt_add_affine hlm
        rw [altMat_linForm_mul_linForm] at heq
        have hw : natToAltMat 11 (wedgePacked 11 a b) = wedgeMat (natToVec 11 b) (natToVec 11 a) := by
          rw [natToAltMat_wedgePacked (by decide) ha hb]
          ext i j; simp [wedgeMat]; ring
        rw [hw, heq, ← add_assoc, f2fun_add_self, zero_add]
        exact haf
      have hj_lt : j.val < 3 := by
        have := j.isLt; simp only [hqP, List.length_cons, List.length_nil] at this; exact this
      interval_cases hjv : j.val
      · have hval : (certQstarP cert_self_5_6_none)[j.val] = wedgePacked 11 32 1 := by
          simp [hqP, hjv]
        dsimp only; rw [hval]
        have hdiff := hquad_eq 32 1 (by decide) (by decide)
        have hq0 : quadFunOfAlt (natToAltMat 11 (wedgePacked 11 32 1)) =
            mul56Q0 + (quadFunOfAlt (natToAltMat 11 (wedgePacked 11 32 1)) + mul56Q0) := by
          rw [add_comm (quadFunOfAlt _), ← add_assoc, f2fun_add_self, zero_add]
        rw [hq0]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span (by simp)))
          (Submodule.mem_sup_right hdiff)
      · have hval : (certQstarP cert_self_5_6_none)[j.val] = wedgePacked 11 2016 31 := by
          simp [hqP, hjv]
        dsimp only; rw [hval]
        have hdiff := hquad_eq 2016 31 (by decide) (by decide)
        have hq1 : quadFunOfAlt (natToAltMat 11 (wedgePacked 11 2016 31)) =
            mul56Q1 + (quadFunOfAlt (natToAltMat 11 (wedgePacked 11 2016 31)) + mul56Q1) := by
          rw [add_comm (quadFunOfAlt _), ← add_assoc, f2fun_add_self, zero_add]
        rw [hq1]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span (by simp)))
          (Submodule.mem_sup_right hdiff)
      · have hval : (certQstarP cert_self_5_6_none)[j.val] = wedgePacked 11 1024 16 := by
          simp [hqP, hjv]
        dsimp only; rw [hval]
        have hdiff := hquad_eq 1024 16 (by decide) (by decide)
        have hqi : quadFunOfAlt (natToAltMat 11 (wedgePacked 11 1024 16)) =
            mul56QInf + (quadFunOfAlt (natToAltMat 11 (wedgePacked 11 1024 16)) + mul56QInf) := by
          rw [add_comm (quadFunOfAlt _), ← add_assoc, f2fun_add_self, zero_add]
        rw [hqi]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span (by simp)))
          (Submodule.mem_sup_right hdiff)
    exact hle hq
  rcases Submodule.mem_sup.mp hq_span with ⟨q', hq', aff2, haff2, rfl⟩
  rw [Submodule.mem_span_insert] at hq'
  rcases hq' with ⟨a0, q1, hq1, rfl⟩
  rw [Submodule.mem_span_insert] at hq1
  rcases hq1 with ⟨a1, q2, hq2, rfl⟩
  rw [Submodule.mem_span_singleton] at hq2
  rcases hq2 with ⟨a2, rfl⟩
  obtain ⟨c, w, haff_eq⟩ := affineSubspace_eq_const_add_linForm (Submodule.add_mem _ haff haff2)
  refine ⟨a0, a1, a2, c, vecToNat w, vecToNat_lt w, ?_⟩
  rw [natToVec_vecToNat]
  calc aff + (a0 • mul56Q0 + (a1 • mul56Q1 + a2 • mul56QInf) + aff2)
      = a0 • mul56Q0 + a1 • mul56Q1 + a2 • mul56QInf + (aff + aff2) := by ring
    _ = a0 • mul56Q0 + a1 • mul56Q1 + a2 • mul56QInf + (constFun c + linForm w) := by rw [haff_eq]
    _ = a0 • mul56Q0 + a1 • mul56Q1 + a2 • mul56QInf + linForm w + constFun c := by ring

/-! ## Section 3: Drop-by-1 Absorption & Sealing Helpers + 64-Case Dispatch -/

private abbrev DropTarget56 (u v : F2Fun 11) : Prop :=
  ∃ (d' : ℕ) (φ : (Fin d' → Bool) → (Fin 11 → Bool)),
    IsAffineMap φ ∧
    pullbackLin φ (u * v) ∈ rk2Closure (ambientSubspace (fun y => polyMulF2Asym 5 6 (φ y))) ∧
    OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym 5 6 (φ y)))

private theorem drop56_of_swap {u v : F2Fun 11} (h : DropTarget56 v u) : DropTarget56 u v := by
  unfold DropTarget56 at h ⊢
  simpa [mul_comm] using h

private theorem drop56_of_shear {u v : F2Fun 11}
    (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2Asym 5 6)))
    (h : DropTarget56 (u + v) v) : DropTarget56 u v := by
  obtain ⟨d', φ, hφ, hAbs, hSeal⟩ := h
  refine ⟨d', φ, hφ, ?_, hSeal⟩
  have heq : u * v = (u + v) * v + v := by
    rw [add_mul, f2fun_mul_self, add_assoc, f2fun_add_self, add_zero]
  rw [heq, map_add]
  have hv' : pullbackLin φ v ∈ rk2Closure (ambientSubspace (fun y => polyMulF2Asym 5 6 (φ y))) :=
    pullbackLin_rk2Closure_le hφ (pullbackLin_ambientSubspace_le hφ (polyMulF2Asym 5 6)) ⟨v, hv, rfl⟩
  exact Submodule.add_mem _ hAbs hv'

private theorem drop56_of_symGen (g : SymGen) {u v : F2Fun 11}
    (h : DropTarget56 (pullbackLin (mulSymGen 5 6 g) u) (pullbackLin (mulSymGen 5 6 g) v)) :
    DropTarget56 u v := by
  obtain ⟨d', φ', hφ', hAbs, hSeal⟩ := h
  let φ : (Fin d' → Bool) → (Fin 11 → Bool) := fun y => mulSymGen 5 6 g (φ' y)
  have hφ : IsAffineMap φ := isAffineMap_comp hφ' (mulSymGen_isAffineMap 5 6 g)
  have hA : ambientSubspace (fun y => polyMulF2Asym 5 6 (φ y)) =
      ambientSubspace (fun y => polyMulF2Asym 5 6 (φ' y)) := by
    have h1 := sup_map_pullbackLin_ambientSubspace hφ' (fun x => polyMulF2Asym 5 6 (mulSymGen 5 6 g x))
    have h2 := map_pullbackLin_ambientSubspace_of_leftInv (mulSymGen_isAffineMap 5 6 g)
      (mulSymGen_isAffineMap 5 6 g) (mulSymGen_invol checkPascalValid_5_6 g) (polyMulF2Asym 5 6)
    have h3 := sup_map_pullbackLin_ambientSubspace hφ' (polyMulF2Asym 5 6)
    change ambientSubspace (fun y => polyMulF2Asym 5 6 (mulSymGen 5 6 g (φ' y))) =
      ambientSubspace (fun y => polyMulF2Asym 5 6 (φ' y))
    rw [← h1, ← h2, mulSymGen_ambientSubspace checkPascalValid_5_6 g, h3]
  refine ⟨d', φ, hφ, ?_, hA.symm ▸ hSeal⟩
  rw [hA]
  exact hAbs

private theorem drop56_of_linear_factor {h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ 11) (c : ZMod 2)
    (v : F2Fun 11) :
    DropTarget56 (linForm (natToVec 11 h) + constFun c) v := by
  let γ : Bool := z2ToBool c
  refine ⟨10, hypEmbed 11 h γ, hypEmbed_isAffineMap hpos hlt γ, ?_, mul56_plane_sealed hpos hlt γ⟩
  rw [pullbackLin_mul]
  have hu0 : pullbackLin (hypEmbed 11 h γ) (linForm (natToVec 11 h) + constFun c) = 0 := by
    funext y
    simp only [pullbackLin_apply, Pi.add_apply, constFun, Pi.zero_apply]
    rw [hypEmbed_linForm hpos hlt γ y, show boolToZ2 γ = c from boolToZ2_z2ToBool c,
      MulMCFiniteLadder.z2_add_self]
  rw [hu0, zero_mul]
  exact Submodule.zero_mem _

private theorem drop56_of_embed_step {na nb : ℕ}
    (hP : checkPascalValid na nb = true)
    (reps : List Nat)
    (hReps : ∀ h0 ∈ reps, 0 < h0 ∧ h0 < 2 ^ (na + nb) ∧
      ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y))))
    (hSelf : OneSlackSealed (ambientSubspace (polyMulF2Asym na nb)))
    (embed : (Fin (na + nb) → Bool) → (Fin 11 → Bool))
    (hEmbAff : IsAffineMap embed)
    (hEmbAmb : ambientSubspace (fun y => polyMulF2Asym 5 6 (embed y)) = ambientSubspace (polyMulF2Asym na nb))
    {u v : F2Fun 11} (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2Asym 5 6)))
    {h' : ℕ} (hh'lt : h' < 2 ^ (na + nb)) (c' : ZMod 2)
    (hPull : pullbackLin embed u = constFun c' + linForm (natToVec (na + nb) h'))
    (hCov : ((orbitMask na nb reps) ||| 1).testBit h' = true) :
    DropTarget56 u v := by
  by_cases hh'0 : h' = 0
  · subst hh'0
    refine ⟨na + nb, embed, hEmbAff, ?_, hEmbAmb.symm ▸ hSelf⟩
    rw [pullbackLin_mul, hPull, natToVec_zero, linForm_zero, add_zero]
    have hconst : constFun c' * pullbackLin embed v = c' • pullbackLin embed v := by
      funext y; simp [constFun]
    rw [hconst]
    have hv' : pullbackLin embed v ∈ rk2Closure (ambientSubspace (fun y => polyMulF2Asym 5 6 (embed y))) :=
      pullbackLin_rk2Closure_le hEmbAff (pullbackLin_ambientSubspace_le hEmbAff (polyMulF2Asym 5 6)) ⟨v, hv, rfl⟩
    exact Submodule.smul_mem _ c' hv'
  · have hpos : 0 < h' := by omega
    have hmem : (orbitMask na nb reps).testBit h' = true := by
      rw [Nat.testBit_or, Bool.or_eq_true] at hCov
      rcases hCov with h1 | h2
      · exact h1
      · exfalso
        cases h' with
        | zero => omega
        | succ k => rw [Nat.testBit_succ] at h2; simp at h2
    let γ : Bool := z2ToBool c'
    let φ : (Fin (na + nb - 1) → Bool) → (Fin 11 → Bool) := fun y => embed (hypEmbed (na + nb) h' γ y)
    have hφ : IsAffineMap φ := isAffineMap_comp (hypEmbed_isAffineMap hpos hh'lt γ) hEmbAff
    have hA : ambientSubspace (fun y => polyMulF2Asym 5 6 (φ y)) =
        ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h' γ y)) := by
      rw [← sup_map_pullbackLin_ambientSubspace (hypEmbed_isAffineMap hpos hh'lt γ) (fun z => polyMulF2Asym 5 6 (embed z)),
          hEmbAmb,
          sup_map_pullbackLin_ambientSubspace (hypEmbed_isAffineMap hpos hh'lt γ) (polyMulF2Asym na nb)]
    refine ⟨na + nb - 1, φ, hφ, ?_, hA.symm ▸ oneSlackSealed_mul_hypEmbed_of_orbitMask hP reps hReps hmem γ⟩
    rw [pullbackLin_mul]
    have hu0 : pullbackLin φ u = 0 := by
      change pullbackLin (hypEmbed (na + nb) h' γ) (pullbackLin embed u) = 0
      rw [hPull]
      funext y
      simp only [pullbackLin_apply, Pi.add_apply, constFun, Pi.zero_apply]
      rw [hypEmbed_linForm hpos hh'lt γ y, show boolToZ2 γ = c' from boolToZ2_z2ToBool c',
        MulMCFiniteLadder.z2_add_self]
    rw [hu0, zero_mul]
    exact Submodule.zero_mem _

private theorem drop56_of_q0_factor {l : ℕ} (hl : l < 2 ^ 11) (c : ZMod 2)
    {v : F2Fun 11} (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2Asym 5 6))) :
    DropTarget56 (mul56Q0 + linForm (natToVec 11 l) + constFun c) v := by
  have hcov := List.all_eq_true.mp mul56_q12_covered l (List.mem_range.mpr hl)
  simp only [Bool.or_eq_true] at hcov
  rcases hcov with h | h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul56B0_q0 l c false
    exact drop56_of_embed_step checkPascalValid_5_5 allM5Reps_56 allM5Reps_56_sealed
      cert_self_5_5_none_sealed (embedMul56B0 false) (embedMul56B0_isAffineMap false)
      (ambientSubspace_embedMul56B0 false) hv (projMul56B0_lt l false) c' hc' h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul56B0_q0 l c true
    exact drop56_of_embed_step checkPascalValid_5_5 allM5Reps_56 allM5Reps_56_sealed
      cert_self_5_5_none_sealed (embedMul56B0 true) (embedMul56B0_isAffineMap true)
      (ambientSubspace_embedMul56B0 true) hv (projMul56B0_lt l true) c' hc' h

private theorem drop56_of_q0inf_factor {l : ℕ} (hl : l < 2 ^ 11) (c : ZMod 2)
    {v : F2Fun 11} (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2Asym 5 6))) :
    DropTarget56 (mul56Q0 + mul56QInf + linForm (natToVec 11 l) + constFun c) v := by
  have hcov := List.all_eq_true.mp mul56_q3_covered l (List.mem_range.mpr hl)
  simp only [Bool.or_eq_true] at hcov
  rcases hcov with ((((((h | h) | h) | h) | h) | h) | h) | h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul56K1_q0inf l c false false
    exact drop56_of_embed_step checkPascalValid_4_5 allM45Reps_56 allM45Reps_56_sealed
      cert_self_4_5_none_sealed (embedMul56K1 false false) (embedMul56K1_isAffineMap false false)
      (ambientSubspace_embedMul56K1 false false) hv (projMul56K1_lt l false false) c' hc' h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul56K1_q0inf l c false true
    exact drop56_of_embed_step checkPascalValid_4_5 allM45Reps_56 allM45Reps_56_sealed
      cert_self_4_5_none_sealed (embedMul56K1 false true) (embedMul56K1_isAffineMap false true)
      (ambientSubspace_embedMul56K1 false true) hv (projMul56K1_lt l false true) c' hc' h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul56K1_q0inf l c true false
    exact drop56_of_embed_step checkPascalValid_4_5 allM45Reps_56 allM45Reps_56_sealed
      cert_self_4_5_none_sealed (embedMul56K1 true false) (embedMul56K1_isAffineMap true false)
      (ambientSubspace_embedMul56K1 true false) hv (projMul56K1_lt l true false) c' hc' h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul56K1_q0inf l c true true
    exact drop56_of_embed_step checkPascalValid_4_5 allM45Reps_56 allM45Reps_56_sealed
      cert_self_4_5_none_sealed (embedMul56K1 true true) (embedMul56K1_isAffineMap true true)
      (ambientSubspace_embedMul56K1 true true) hv (projMul56K1_lt l true true) c' hc' h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul56K2_q0inf l c false false
    exact drop56_of_embed_step checkPascalValid_4_5 allM45Reps_56 allM45Reps_56_sealed
      cert_self_4_5_none_sealed (embedMul56K2 false false) (embedMul56K2_isAffineMap false false)
      (ambientSubspace_embedMul56K2 false false) hv (projMul56K2_lt l false false) c' hc' h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul56K2_q0inf l c false true
    exact drop56_of_embed_step checkPascalValid_4_5 allM45Reps_56 allM45Reps_56_sealed
      cert_self_4_5_none_sealed (embedMul56K2 false true) (embedMul56K2_isAffineMap false true)
      (ambientSubspace_embedMul56K2 false true) hv (projMul56K2_lt l false true) c' hc' h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul56K2_q0inf l c true false
    exact drop56_of_embed_step checkPascalValid_4_5 allM45Reps_56 allM45Reps_56_sealed
      cert_self_4_5_none_sealed (embedMul56K2 true false) (embedMul56K2_isAffineMap true false)
      (ambientSubspace_embedMul56K2 true false) hv (projMul56K2_lt l true false) c' hc' h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul56K2_q0inf l c true true
    exact drop56_of_embed_step checkPascalValid_4_5 allM45Reps_56 allM45Reps_56_sealed
      cert_self_4_5_none_sealed (embedMul56K2 true true) (embedMul56K2_isAffineMap true true)
      (ambientSubspace_embedMul56K2 true true) hv (projMul56K2_lt l true true) c' hc' h

private theorem drop56_of_weight1 {a0 a1 a2 c : ZMod 2} {l : ℕ} (hl : l < 2 ^ 11)
    (hw : (a0 = 1 ∧ a1 = 0 ∧ a2 = 0) ∨ (a0 = 0 ∧ a1 = 1 ∧ a2 = 0) ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 1))
    {v : F2Fun 11} (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2Asym 5 6))) :
    DropTarget56 (a0 • mul56Q0 + a1 • mul56Q1 + a2 • mul56QInf + linForm (natToVec 11 l) + constFun c) v := by
  have hv_sym : ∀ g : SymGen, pullbackLin (mulSymGen 5 6 g) v ∈ rk2Closure (ambientSubspace (polyMulF2Asym 5 6)) := by
    intro g
    have hle : Submodule.map (pullbackLin (mulSymGen 5 6 g)) (ambientSubspace (polyMulF2Asym 5 6)) ≤
        ambientSubspace (polyMulF2Asym 5 6) := le_of_eq (mulSymGen_ambientSubspace checkPascalValid_5_6 g)
    exact pullbackLin_rk2Closure_le (mulSymGen_isAffineMap 5 6 g) hle ⟨v, hv, rfl⟩
  rcases hw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simpa using drop56_of_q0_factor hl c hv
  · apply drop56_of_symGen .P
    have hpull : pullbackLin (mulSymGen 5 6 .P)
        ((0 : ZMod 2) • mul56Q0 + (1 : ZMod 2) • mul56Q1 + (0 : ZMod 2) • mul56QInf + linForm (natToVec 11 l) + constFun c) =
        mul56Q0 + linForm (natToVec 11 (symActGen 5 6 .P l)) + constFun c := by
      simp only [zero_smul, one_smul, zero_add, add_zero, map_add, mulSymGen, pullbackLin_mulSymP_mul56Q1]
      have hlin : pullbackLin (mulSymP 5 6) (linForm (natToVec 11 l)) =
          linForm (natToVec 11 (symActGen 5 6 .P l)) := by
        funext x; exact mulSymGen_linForm 5 6 .P l x
      rw [hlin]; rfl
    rw [hpull]
    exact drop56_of_q0_factor (symActGen_lt 5 6 .P hl) c (hv_sym .P)
  · apply drop56_of_symGen .R
    have hpull : pullbackLin (mulSymGen 5 6 .R)
        ((0 : ZMod 2) • mul56Q0 + (0 : ZMod 2) • mul56Q1 + (1 : ZMod 2) • mul56QInf + linForm (natToVec 11 l) + constFun c) =
        mul56Q0 + linForm (natToVec 11 (symActGen 5 6 .R l)) + constFun c := by
      simp only [zero_smul, one_smul, zero_add, add_zero, map_add, mulSymGen, pullbackLin_mulSymR_mul56QInf]
      have hlin : pullbackLin (mulSymR 5 6) (linForm (natToVec 11 l)) =
          linForm (natToVec 11 (symActGen 5 6 .R l)) := by
        funext x; exact mulSymGen_linForm 5 6 .R l x
      rw [hlin]; rfl
    rw [hpull]
    exact drop56_of_q0_factor (symActGen_lt 5 6 .R hl) c (hv_sym .R)

private theorem drop56_of_weight2 {a0 a1 a2 c : ZMod 2} {l : ℕ} (hl : l < 2 ^ 11)
    (hw : (a0 = 1 ∧ a1 = 0 ∧ a2 = 1) ∨ (a0 = 0 ∧ a1 = 1 ∧ a2 = 1) ∨ (a0 = 1 ∧ a1 = 1 ∧ a2 = 0))
    {v : F2Fun 11} (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2Asym 5 6))) :
    DropTarget56 (a0 • mul56Q0 + a1 • mul56Q1 + a2 • mul56QInf + linForm (natToVec 11 l) + constFun c) v := by
  have hv_sym : ∀ g : SymGen, pullbackLin (mulSymGen 5 6 g) v ∈ rk2Closure (ambientSubspace (polyMulF2Asym 5 6)) := by
    intro g
    have hle : Submodule.map (pullbackLin (mulSymGen 5 6 g)) (ambientSubspace (polyMulF2Asym 5 6)) ≤
        ambientSubspace (polyMulF2Asym 5 6) := le_of_eq (mulSymGen_ambientSubspace checkPascalValid_5_6 g)
    exact pullbackLin_rk2Closure_le (mulSymGen_isAffineMap 5 6 g) hle ⟨v, hv, rfl⟩
  rcases hw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simpa using drop56_of_q0inf_factor hl c hv
  · apply drop56_of_symGen .P
    have hpull : pullbackLin (mulSymGen 5 6 .P)
        ((0 : ZMod 2) • mul56Q0 + (1 : ZMod 2) • mul56Q1 + (1 : ZMod 2) • mul56QInf + linForm (natToVec 11 l) + constFun c) =
        mul56Q0 + mul56QInf + linForm (natToVec 11 (symActGen 5 6 .P l)) + constFun c := by
      simp only [zero_smul, one_smul, zero_add, map_add, mulSymGen, pullbackLin_mulSymP_mul56Q1, pullbackLin_mulSymP_mul56QInf]
      have hlin : pullbackLin (mulSymP 5 6) (linForm (natToVec 11 l)) =
          linForm (natToVec 11 (symActGen 5 6 .P l)) := by
        funext x; exact mulSymGen_linForm 5 6 .P l x
      rw [hlin]; rfl
    rw [hpull]
    exact drop56_of_q0inf_factor (symActGen_lt 5 6 .P hl) c (hv_sym .P)
  · apply drop56_of_symGen .R
    apply drop56_of_symGen .P
    have hpull : pullbackLin (mulSymGen 5 6 .P) (pullbackLin (mulSymGen 5 6 .R)
        ((1 : ZMod 2) • mul56Q0 + (1 : ZMod 2) • mul56Q1 + (0 : ZMod 2) • mul56QInf + linForm (natToVec 11 l) + constFun c)) =
        mul56Q0 + mul56QInf + linForm (natToVec 11 (symActGen 5 6 .P (symActGen 5 6 .R l))) + constFun c := by
      simp only [zero_smul, one_smul, add_zero, map_add, mulSymGen,
        pullbackLin_mulSymR_mul56Q0, pullbackLin_mulSymR_mul56Q1,
        pullbackLin_mulSymP_mul56QInf, pullbackLin_mulSymP_mul56Q1]
      have hlin : pullbackLin (mulSymP 5 6) (pullbackLin (mulSymR 5 6) (linForm (natToVec 11 l))) =
          linForm (natToVec 11 (symActGen 5 6 .P (symActGen 5 6 .R l))) := by
        funext x
        change linForm (natToVec (5 + 6) l) (mulSymGen 5 6 .R (mulSymGen 5 6 .P x)) = _
        rw [mulSymGen_linForm 5 6 .R l, mulSymGen_linForm 5 6 .P]
      rw [hlin, add_comm mul56QInf mul56Q0]
      rfl
    rw [hpull]
    have hvRP : pullbackLin (mulSymGen 5 6 .P) (pullbackLin (mulSymGen 5 6 .R) v) ∈
        rk2Closure (ambientSubspace (polyMulF2Asym 5 6)) := by
      have hle : Submodule.map (pullbackLin (mulSymGen 5 6 .P)) (ambientSubspace (polyMulF2Asym 5 6)) ≤
          ambientSubspace (polyMulF2Asym 5 6) := le_of_eq (mulSymGen_ambientSubspace checkPascalValid_5_6 .P)
      exact pullbackLin_rk2Closure_le (mulSymGen_isAffineMap 5 6 .P) hle ⟨_, hv_sym .R, rfl⟩
    exact drop56_of_q0inf_factor (symActGen_lt 5 6 .P (symActGen_lt 5 6 .R hl)) c hvRP

private theorem mul56_hDrop :
    ∀ u ∈ rk2Closure (ambientSubspace (polyMulF2Asym 5 6)),
    ∀ v ∈ rk2Closure (ambientSubspace (polyMulF2Asym 5 6)),
      u * v ∉ ambientSubspace (polyMulF2Asym 5 6) → DropTarget56 u v := by
  intro u hu v hv huv_notA
  have hrk2_le_A : rk2Closure (ambientSubspace (polyMulF2Asym 5 6)) ≤ ambientSubspace (polyMulF2Asym 5 6) := by
    apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨hfA, _⟩; exact hfA
  obtain ⟨a0, a1, a2, cu, lu, hlu, rfl⟩ := mul56_rk2Closure_decomp hu
  obtain ⟨b0, b1, b2, cv, lv, hlv, rfl⟩ := mul56_rk2Closure_decomp hv
  have hconst_absurd : ∀ (c : ZMod 2) (w : F2Fun 11),
      w ∈ rk2Closure (ambientSubspace (polyMulF2Asym 5 6)) →
      constFun c * w ∈ ambientSubspace (polyMulF2Asym 5 6) := by
    intro c w hw
    have heq : constFun c * w = c • w := by funext x; simp [constFun]
    rw [heq]; exact Submodule.smul_mem _ c (hrk2_le_A hw)
  have hlin_kill : ∀ (c : ZMod 2) (l : ℕ) (hl : l < 2 ^ 11) (w : F2Fun 11),
      w ∈ rk2Closure (ambientSubspace (polyMulF2Asym 5 6)) →
      (linForm (natToVec 11 l) + constFun c) * w ∉ ambientSubspace (polyMulF2Asym 5 6) →
      DropTarget56 (linForm (natToVec 11 l) + constFun c) w := by
    intro c l hl w hw hnot
    by_cases hl0 : l = 0
    · exfalso; subst hl0
      rw [natToVec_zero, linForm_zero, zero_add] at hnot
      exact hnot (hconst_absurd c w hw)
    · exact drop56_of_linear_factor (by omega) hl c w
  have hsame_kill : a0 = b0 → a1 = b1 → a2 = b2 →
      DropTarget56 (a0 • mul56Q0 + a1 • mul56Q1 + a2 • mul56QInf + linForm (natToVec 11 lu) + constFun cu)
        (b0 • mul56Q0 + b1 • mul56Q1 + b2 • mul56QInf + linForm (natToVec 11 lv) + constFun cv) := by
    intro h0 h1 h2; subst h0; subst h1; subst h2
    apply drop56_of_shear hv
    have hsum : (a0 • mul56Q0 + a1 • mul56Q1 + a2 • mul56QInf + linForm (natToVec 11 lu) + constFun cu) +
        (a0 • mul56Q0 + a1 • mul56Q1 + a2 • mul56QInf + linForm (natToVec 11 lv) + constFun cv) =
        linForm (natToVec 11 (lu ^^^ lv)) + constFun (cu + cv) := by
      have hq : ∀ f : F2Fun 11, f + f = 0 := f2fun_add_self
      have hlin : linForm (natToVec 11 lu) + linForm (natToVec 11 lv) = linForm (natToVec 11 (lu ^^^ lv)) := by
        rw [natToVec_xor]; funext x; simp [linForm, add_mul, Finset.sum_add_distrib]
      have hcon : constFun (d := 11) cu + constFun cv = constFun (cu + cv) := rfl
      calc _ = ((a0 • mul56Q0 + a1 • mul56Q1 + a2 • mul56QInf) + (a0 • mul56Q0 + a1 • mul56Q1 + a2 • mul56QInf)) +
               (linForm (natToVec 11 lu) + linForm (natToVec 11 lv)) + (constFun cu + constFun cv) := by ring
        _ = 0 + linForm (natToVec 11 (lu ^^^ lv)) + constFun (cu + cv) := by rw [hq, hlin, hcon]
        _ = _ := by rw [zero_add]
    rw [hsum]
    apply hlin_kill (cu + cv) (lu ^^^ lv) (Nat.xor_lt_two_pow hlu hlv) _ hv
    intro hmem
    apply huv_notA
    have hshear : ∀ a b : F2Fun 11, a * b = (a + b) * b + b := fun a b => by
      rw [add_mul, f2fun_mul_self, add_assoc, f2fun_add_self, add_zero]
    rw [hshear, hsum]
    exact Submodule.add_mem _ hmem (hrk2_le_A hv)
  rcases z2_eq_zero_or_one a0 with rfl | rfl <;>
  rcases z2_eq_zero_or_one a1 with rfl | rfl <;>
  rcases z2_eq_zero_or_one a2 with rfl | rfl
  · simp only [zero_smul, zero_add] at huv_notA ⊢
    exact hlin_kill cu lu hlu _ hv huv_notA
  · exact drop56_of_weight1 hlu (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hv
  · exact drop56_of_weight1 hlu (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hv
  · exact drop56_of_weight2 hlu (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hv
  · exact drop56_of_weight1 hlu (Or.inl ⟨rfl, rfl, rfl⟩) hv
  · exact drop56_of_weight2 hlu (Or.inl ⟨rfl, rfl, rfl⟩) hv
  · exact drop56_of_weight2 hlu (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hv
  · rcases z2_eq_zero_or_one b0 with rfl | rfl <;>
    rcases z2_eq_zero_or_one b1 with rfl | rfl <;>
    rcases z2_eq_zero_or_one b2 with rfl | rfl
    · apply drop56_of_swap
      simp only [zero_smul, zero_add] at huv_notA ⊢
      refine hlin_kill cv lv hlv _ hu ?_
      intro hmem
      apply huv_notA
      rw [mul_comm (_ + constFun cu)]
      exact hmem
    · exact drop56_of_swap (drop56_of_weight1 hlv (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hu)
    · exact drop56_of_swap (drop56_of_weight1 hlv (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hu)
    · exact drop56_of_swap (drop56_of_weight2 hlv (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hu)
    · exact drop56_of_swap (drop56_of_weight1 hlv (Or.inl ⟨rfl, rfl, rfl⟩) hu)
    · exact drop56_of_swap (drop56_of_weight2 hlv (Or.inl ⟨rfl, rfl, rfl⟩) hu)
    · exact drop56_of_swap (drop56_of_weight2 hlv (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hu)
    · exact hsame_kill rfl rfl rfl

/-! ## Section 4: Unconditional Lower-Bound Theorems (`13 ≤ MC(Mul_{5,6}) ≤ 16` & `13 ≤ C_{B₂}^{nl}(Mul_{5,6})`) -/

/-- **Unconditional Lower Bound (`polyMulF2Asym_5_6_mc_ge_13`):**
Every unrestricted `MCCircuit 11 10` computing `polyMulF2Asym 5 6 : 𝔽₂¹¹ → 𝔽₂¹⁰` requires at least
**`13` `AND` gates** (strictly beating the `1-slack = 12` floor). -/
theorem polyMulF2Asym_5_6_mc_ge_13 :
    ∀ C : MCCircuit 11 10, (∀ x, C.eval x = polyMulF2Asym 5 6 x) → 13 ≤ C.mcSize := by
  intro C hC
  have hSelf := cert_self_5_6_none_sealed
  exact mc_ge_of_homomorphism_drop_by_one (polyMulF2Asym 5 6) hSelf.2.1 hSelf.2.2.1 mul56_finrank mul56_hDrop C hC

/-- **Full-`B₂` Nonlinear-Gate Lower Bound (`polyMulF2Asym_5_6_b2_nonlinear_ge_13`):**
Every unrestricted `B2Circuit 11 10` over the full 16-gate binary basis `B₂` computing
`polyMulF2Asym 5 6` requires at least **`13` nonlinear gates**. -/
theorem polyMulF2Asym_5_6_b2_nonlinear_ge_13 :
    ∀ C : B2Circuit 11 10, (∀ x, C.eval x = polyMulF2Asym 5 6 x) → 13 ≤ C.nonlinearGateCount := by
  intro C hC
  have hSelf := cert_self_5_6_none_sealed
  exact b2_nonlinear_ge_of_homomorphism_drop_by_one (polyMulF2Asym 5 6) hSelf.2.1 hSelf.2.2.1 mul56_finrank mul56_hDrop C hC

/-- **Explicit 16-`AND` Upper Bound (`polyMulF2Asym_5_6_mc_le_16`):**
Re-exported alongside the unconditional `13` lower bound, bracketing `13 ≤ MC(Mul_{5,6}) ≤ 16`. -/
theorem polyMulF2Asym_5_6_mc_le_16 :
    ∃ C : MCCircuit 11 10, C.mcSize ≤ 16 ∧ ∀ x, C.eval x = polyMulF2Asym 5 6 x :=
  MulMCFiniteLadder.Mul56.Core.polyMulF2Asym_5_6_mc_le_16

end MulMCFiniteLadder.Mul56.Floor
