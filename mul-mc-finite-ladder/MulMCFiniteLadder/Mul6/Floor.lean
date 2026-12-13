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

/-!
# Wave 38-Mac — Unconditional Bounds `14 ≤ MC(Mul_6 : 𝔽₂¹² → 𝔽₂¹¹) ≤ 17` & Full-`B₂` Transfer `14 ≤ C_{B₂}^{nl}(Mul_6)`

This module assembles all 16 Tier-1 Zero-SAT certificate shards (`538` certificates:
`3` self-certificates + `381` `Mul_6` hyperplane orbit representatives covering all `4,095/4,095`
hyperplanes + `128` `Mul_{5,6}` Q-Orb 1&2 cover representatives achieving `bad_q0 = 0 / 4,096` +
`26` `Mul_5` Q-Orb 3 cover representatives achieving `bad_u = 0 / 4,096`), applies Theorem 33.1
(`mc_ge_of_homomorphism_drop_by_one` and `b2_nonlinear_ge_of_homomorphism_drop_by_one`), and exports
the unconditional, pure-kernel lower-bound theorems:

* `polyMulF2_6_mc_ge_14` : `∀ C : MCCircuit 12 11, (∀ x, C.eval x = polyMulF2 6 x) → 14 ≤ C.mcSize`
* `polyMulF2_6_b2_nonlinear_ge_14` : `∀ C : B2Circuit 12 11, (∀ x, C.eval x = polyMulF2 6 x) → 14 ≤ C.nonlinearGateCount`
* `polyMulF2_6_mc_le_17` : `∃ C : MCCircuit 12 11, C.mcSize ≤ 17 ∧ ∀ x, C.eval x = polyMulF2 6 x`
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace MulMCFiniteLadder.Mul6.Floor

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

/-! ## Section 1: Shard Aggregation & Orbit Coverage Verification -/

def allM6Reps : List Nat :=
  m6Reps_0 ++ m6Reps_1 ++ m6Reps_2 ++ m6Reps_3 ++
  m6Reps_4 ++ m6Reps_5 ++ m6Reps_6 ++ m6Reps_7 ++
  m6Reps_8 ++ m6Reps_9 ++ m6Reps_10 ++ m6Reps_11 ++
  m6Reps_12 ++ m6Reps_13 ++ m6Reps_14 ++ m6Reps_15

def allM56Reps : List Nat :=
  m56Reps_0 ++ m56Reps_1 ++ m56Reps_2 ++ m56Reps_3 ++
  m56Reps_4 ++ m56Reps_5 ++ m56Reps_6 ++ m56Reps_7 ++
  m56Reps_8 ++ m56Reps_9 ++ m56Reps_10 ++ m56Reps_11 ++
  m56Reps_12 ++ m56Reps_13 ++ m56Reps_14 ++ m56Reps_15

def allM5Reps : List Nat :=
  m5Reps_0 ++ m5Reps_1 ++ m5Reps_2 ++ m5Reps_3 ++
  m5Reps_4 ++ m5Reps_5 ++ m5Reps_6 ++ m5Reps_7 ++
  m5Reps_8 ++ m5Reps_9 ++ m5Reps_10 ++ m5Reps_11 ++
  m5Reps_12 ++ m5Reps_13 ++ m5Reps_14 ++ m5Reps_15

private theorem allM6Reps_sealed : ∀ h0 ∈ allM6Reps, 0 < h0 ∧ h0 < 2 ^ (6 + 6) ∧
    ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym 6 6 (hypEmbed (6 + 6) h0 γ y))) := by
  intro h0 hh0
  simp only [allM6Reps, List.mem_append] at hh0
  rcases hh0 with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact m6Reps_0_sealed h0 h
  · exact m6Reps_1_sealed h0 h
  · exact m6Reps_2_sealed h0 h
  · exact m6Reps_3_sealed h0 h
  · exact m6Reps_4_sealed h0 h
  · exact m6Reps_5_sealed h0 h
  · exact m6Reps_6_sealed h0 h
  · exact m6Reps_7_sealed h0 h
  · exact m6Reps_8_sealed h0 h
  · exact m6Reps_9_sealed h0 h
  · exact m6Reps_10_sealed h0 h
  · exact m6Reps_11_sealed h0 h
  · exact m6Reps_12_sealed h0 h
  · exact m6Reps_13_sealed h0 h
  · exact m6Reps_14_sealed h0 h
  · exact m6Reps_15_sealed h0 h

private theorem allM56Reps_sealed : ∀ h0 ∈ allM56Reps, 0 < h0 ∧ h0 < 2 ^ (5 + 6) ∧
    ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym 5 6 (hypEmbed (5 + 6) h0 γ y))) := by
  intro h0 hh0
  simp only [allM56Reps, List.mem_append] at hh0
  rcases hh0 with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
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

private theorem allM5Reps_sealed : ∀ h0 ∈ allM5Reps, 0 < h0 ∧ h0 < 2 ^ (5 + 5) ∧
    ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym 5 5 (hypEmbed (5 + 5) h0 γ y))) := by
  intro h0 hh0
  simp only [allM5Reps, List.mem_append] at hh0
  rcases hh0 with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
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

private theorem mul6_all_planes_covered :
    orbitMask 6 6 allM6Reps = (1 <<< 4096) - 2 := by
  decide +kernel

private theorem mul6_q12_covered :
    (let m := orbitMask 5 6 allM56Reps ||| 1
     (List.range 4096).all fun l =>
       m.testBit (projMul6A0 l false) || m.testBit (projMul6A0 l true) ||
       m.testBit (projMul6B0 l false) || m.testBit (projMul6B0 l true)) = true := by
  decide +kernel

private theorem mul6_q3_covered :
    (let m := orbitMask 5 5 allM5Reps ||| 1
     (List.range 4096).all fun l =>
       m.testBit (projMul6K1 l false false) || m.testBit (projMul6K1 l false true) ||
       m.testBit (projMul6K1 l true false) || m.testBit (projMul6K1 l true true) ||
       m.testBit (projMul6K2 l false false) || m.testBit (projMul6K2 l false true) ||
       m.testBit (projMul6K2 l true false) || m.testBit (projMul6K2 l true true)) = true := by
  decide +kernel

private theorem testBit_two_pow_sub_two {n h : ℕ} (hpos : 0 < h) (hlt : h < n) :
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

private theorem mul6_plane_sealed {h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ 12) (γ : Bool) :
    OneSlackSealed (ambientSubspace (fun y => polyMulF2 6 (hypEmbed 12 h γ y))) := by
  have hmem : (orbitMask 6 6 allM6Reps).testBit h = true := by
    rw [mul6_all_planes_covered]
    exact testBit_two_pow_sub_two hpos (by omega)
  exact oneSlackSealed_mul_hypEmbed_of_orbitMask checkPascalValid_6_6 allM6Reps allM6Reps_sealed hmem γ

/-! ## Section 2: `Mul_6` Ambient Properties & Explicit `rk2Closure` Characterization -/

private theorem mul6_ambient_eq :
    certAmbientSubspace cert_self_6_6_none = ambientSubspace (polyMulF2 6) := by
  obtain ⟨_, heq⟩ := certAmbientSubspace_eq_mul_none (na := 6) (nb := 6) (by decide)
    cert_self_6_6_none
    [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024]
    [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024]
    cert_self_6_6_none_ok.1 cert_self_6_6_none_ok.2
  exact heq

private theorem mul6_finrank :
    Module.finrank (ZMod 2) (ambientSubspace (polyMulF2 6)) = 12 + 1 + 11 := by
  rw [← mul6_ambient_eq]
  exact finrank_certAmbientSubspace_of_tier1Cert cert_self_6_6_none cert_self_6_6_none_ok.1

private theorem mul6_rk2Closure_decomp {u : F2Fun 12}
    (hu : u ∈ rk2Closure (ambientSubspace (polyMulF2 6))) :
    ∃ (a0 a1 a2 c : ZMod 2) (l : ℕ), l < 2 ^ 12 ∧
      u = a0 • mul6Q0 + a1 • mul6Q1 + a2 • mul6QInf + linForm (natToVec 12 l) + constFun c := by
  have hq_eq : rk2Closure (ambientSubspace (polyMulF2 6)) = certQstarSpace cert_self_6_6_none :=
    (congrArg rk2Closure mul6_ambient_eq.symm).trans
      (rk2Closure_eq_qstar_of_tier1Cert cert_self_6_6_none cert_self_6_6_none_ok.1)
  rw [hq_eq] at hu
  change u ∈ affineSubspace 12 ⊔ Submodule.span (ZMod 2)
    (Set.range fun j : Fin (certQstarP cert_self_6_6_none).length =>
      quadFunOfAlt (natToAltMat 12 (certQstarP cert_self_6_6_none)[j.val])) at hu
  rcases Submodule.mem_sup.mp hu with ⟨aff, haff, q, hq, rfl⟩
  have hqP : certQstarP cert_self_6_6_none =
      [wedgePacked 12 64 1, wedgePacked 12 4032 63, wedgePacked 12 2048 32] := by
    decide +kernel
  have hq_span : q ∈ Submodule.span (ZMod 2) ({mul6Q0, mul6Q1, mul6QInf} : Set (F2Fun 12)) ⊔ affineSubspace 12 := by
    have hle : Submodule.span (ZMod 2) (Set.range fun j : Fin (certQstarP cert_self_6_6_none).length =>
        quadFunOfAlt (natToAltMat 12 (certQstarP cert_self_6_6_none)[j.val])) ≤
        Submodule.span (ZMod 2) ({mul6Q0, mul6Q1, mul6QInf} : Set (F2Fun 12)) ⊔ affineSubspace 12 := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      have hquad_eq : ∀ (a b : ℕ) (ha : a < 2 ^ 12) (hb : b < 2 ^ 12),
          quadFunOfAlt (natToAltMat 12 (wedgePacked 12 a b)) +
            linForm (natToVec 12 b) * linForm (natToVec 12 a) ∈ affineSubspace 12 := by
        intro a b ha hb
        have hlm : linForm (natToVec 12 b) * linForm (natToVec 12 a) ∈ polySubspace 12 2 := by
          have h1 : linForm (natToVec 12 b) ∈ polySubspace 12 1 := by
            rw [polySubspace_one_eq_affineSubspace]; exact linForm_mem_affineSubspace _
          have h2 : linForm (natToVec 12 a) ∈ polySubspace 12 1 := by
            rw [polySubspace_one_eq_affineSubspace]; exact linForm_mem_affineSubspace _
          exact polySubspace_mul_mem h1 h2
        obtain ⟨af, haf, heq⟩ := eq_quadFunOfAlt_add_affine hlm
        rw [altMat_linForm_mul_linForm] at heq
        have hw : natToAltMat 12 (wedgePacked 12 a b) = wedgeMat (natToVec 12 b) (natToVec 12 a) := by
          rw [natToAltMat_wedgePacked (by decide) ha hb]
          ext i j; simp [wedgeMat]; ring
        rw [hw, heq, ← add_assoc, f2fun_add_self, zero_add]
        exact haf
      have hj_lt : j.val < 3 := by
        have := j.isLt; simp only [hqP, List.length_cons, List.length_nil] at this; exact this
      interval_cases hjv : j.val
      · have hval : (certQstarP cert_self_6_6_none)[j.val] = wedgePacked 12 64 1 := by
          simp [hqP, hjv]
        dsimp only; rw [hval]
        have hdiff := hquad_eq 64 1 (by decide) (by decide)
        have hq0 : quadFunOfAlt (natToAltMat 12 (wedgePacked 12 64 1)) =
            mul6Q0 + (quadFunOfAlt (natToAltMat 12 (wedgePacked 12 64 1)) + mul6Q0) := by
          rw [add_comm (quadFunOfAlt _), ← add_assoc, f2fun_add_self, zero_add]
        rw [hq0]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span (by simp)))
          (Submodule.mem_sup_right hdiff)
      · have hval : (certQstarP cert_self_6_6_none)[j.val] = wedgePacked 12 4032 63 := by
          simp [hqP, hjv]
        dsimp only; rw [hval]
        have hdiff := hquad_eq 4032 63 (by decide) (by decide)
        have hq1 : quadFunOfAlt (natToAltMat 12 (wedgePacked 12 4032 63)) =
            mul6Q1 + (quadFunOfAlt (natToAltMat 12 (wedgePacked 12 4032 63)) + mul6Q1) := by
          rw [add_comm (quadFunOfAlt _), ← add_assoc, f2fun_add_self, zero_add]
        rw [hq1]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span (by simp)))
          (Submodule.mem_sup_right hdiff)
      · have hval : (certQstarP cert_self_6_6_none)[j.val] = wedgePacked 12 2048 32 := by
          simp [hqP, hjv]
        dsimp only; rw [hval]
        have hdiff := hquad_eq 2048 32 (by decide) (by decide)
        have hqi : quadFunOfAlt (natToAltMat 12 (wedgePacked 12 2048 32)) =
            mul6QInf + (quadFunOfAlt (natToAltMat 12 (wedgePacked 12 2048 32)) + mul6QInf) := by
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
  calc aff + (a0 • mul6Q0 + (a1 • mul6Q1 + a2 • mul6QInf) + aff2)
      = a0 • mul6Q0 + a1 • mul6Q1 + a2 • mul6QInf + (aff + aff2) := by ring
    _ = a0 • mul6Q0 + a1 • mul6Q1 + a2 • mul6QInf + (constFun c + linForm w) := by rw [haff_eq]
    _ = a0 • mul6Q0 + a1 • mul6Q1 + a2 • mul6QInf + linForm w + constFun c := by ring

/-! ## Section 3: Drop-by-1 Absorption & Sealing Helpers + 64-Case Dispatch -/

private abbrev DropTarget (u v : F2Fun 12) : Prop :=
  ∃ (d' : ℕ) (φ : (Fin d' → Bool) → (Fin 12 → Bool)),
    IsAffineMap φ ∧
    pullbackLin φ (u * v) ∈ rk2Closure (ambientSubspace (fun y => polyMulF2 6 (φ y))) ∧
    OneSlackSealed (ambientSubspace (fun y => polyMulF2 6 (φ y)))

private theorem drop_of_swap {u v : F2Fun 12} (h : DropTarget v u) : DropTarget u v := by
  unfold DropTarget at h ⊢
  simpa [mul_comm] using h

private theorem drop_of_shear {u v : F2Fun 12}
    (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2 6)))
    (h : DropTarget (u + v) v) : DropTarget u v := by
  obtain ⟨d', φ, hφ, hAbs, hSeal⟩ := h
  refine ⟨d', φ, hφ, ?_, hSeal⟩
  have heq : u * v = (u + v) * v + v := by
    rw [add_mul, f2fun_mul_self, add_assoc, f2fun_add_self, add_zero]
  rw [heq, map_add]
  have hv' : pullbackLin φ v ∈ rk2Closure (ambientSubspace (fun y => polyMulF2 6 (φ y))) :=
    pullbackLin_rk2Closure_le hφ (pullbackLin_ambientSubspace_le hφ (polyMulF2 6)) ⟨v, hv, rfl⟩
  exact Submodule.add_mem _ hAbs hv'

private theorem drop_of_symGen (g : SymGen) {u v : F2Fun 12}
    (h : DropTarget (pullbackLin (mulSymGen 6 6 g) u) (pullbackLin (mulSymGen 6 6 g) v)) :
    DropTarget u v := by
  obtain ⟨d', φ', hφ', hAbs, hSeal⟩ := h
  let φ : (Fin d' → Bool) → (Fin 12 → Bool) := fun y => mulSymGen 6 6 g (φ' y)
  have hφ : IsAffineMap φ := isAffineMap_comp hφ' (mulSymGen_isAffineMap 6 6 g)
  have hA : ambientSubspace (fun y => polyMulF2 6 (φ y)) =
      ambientSubspace (fun y => polyMulF2 6 (φ' y)) := by
    have h1 := sup_map_pullbackLin_ambientSubspace hφ' (fun x => polyMulF2Asym 6 6 (mulSymGen 6 6 g x))
    have h2 := map_pullbackLin_ambientSubspace_of_leftInv (mulSymGen_isAffineMap 6 6 g)
      (mulSymGen_isAffineMap 6 6 g) (mulSymGen_invol checkPascalValid_6_6 g) (polyMulF2Asym 6 6)
    have h3 := sup_map_pullbackLin_ambientSubspace hφ' (polyMulF2Asym 6 6)
    change ambientSubspace (fun y => polyMulF2Asym 6 6 (mulSymGen 6 6 g (φ' y))) =
      ambientSubspace (fun y => polyMulF2Asym 6 6 (φ' y))
    rw [← h1, ← h2, mulSymGen_ambientSubspace checkPascalValid_6_6 g, h3]
  refine ⟨d', φ, hφ, ?_, hA.symm ▸ hSeal⟩
  rw [hA]
  exact hAbs

private theorem drop_of_linear_factor {h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ 12) (c : ZMod 2)
    (v : F2Fun 12) :
    DropTarget (linForm (natToVec 12 h) + constFun c) v := by
  let γ : Bool := z2ToBool c
  refine ⟨11, hypEmbed 12 h γ, hypEmbed_isAffineMap hpos hlt γ, ?_, mul6_plane_sealed hpos hlt γ⟩
  rw [pullbackLin_mul]
  have hu0 : pullbackLin (hypEmbed 12 h γ) (linForm (natToVec 12 h) + constFun c) = 0 := by
    funext y
    simp only [pullbackLin_apply, Pi.add_apply, constFun, Pi.zero_apply]
    rw [hypEmbed_linForm hpos hlt γ y, show boolToZ2 γ = c from boolToZ2_z2ToBool c,
      MulMCFiniteLadder.z2_add_self]
  rw [hu0, zero_mul]
  exact Submodule.zero_mem _

private theorem drop_of_embed_step {na nb : ℕ}
    (hP : checkPascalValid na nb = true)
    (reps : List Nat)
    (hReps : ∀ h0 ∈ reps, 0 < h0 ∧ h0 < 2 ^ (na + nb) ∧
      ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y))))
    (hSelf : OneSlackSealed (ambientSubspace (polyMulF2Asym na nb)))
    (embed : (Fin (na + nb) → Bool) → (Fin 12 → Bool))
    (hEmbAff : IsAffineMap embed)
    (hEmbAmb : ambientSubspace (fun y => polyMulF2 6 (embed y)) = ambientSubspace (polyMulF2Asym na nb))
    {u v : F2Fun 12} (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2 6)))
    {h' : ℕ} (hh'lt : h' < 2 ^ (na + nb)) (c' : ZMod 2)
    (hPull : pullbackLin embed u = constFun c' + linForm (natToVec (na + nb) h'))
    (hCov : ((orbitMask na nb reps) ||| 1).testBit h' = true) :
    DropTarget u v := by
  by_cases hh'0 : h' = 0
  · subst hh'0
    refine ⟨na + nb, embed, hEmbAff, ?_, hEmbAmb.symm ▸ hSelf⟩
    rw [pullbackLin_mul, hPull, natToVec_zero, linForm_zero, add_zero]
    have hconst : constFun c' * pullbackLin embed v = c' • pullbackLin embed v := by
      funext y; simp [constFun]
    rw [hconst]
    have hv' : pullbackLin embed v ∈ rk2Closure (ambientSubspace (fun y => polyMulF2 6 (embed y))) :=
      pullbackLin_rk2Closure_le hEmbAff (pullbackLin_ambientSubspace_le hEmbAff (polyMulF2 6)) ⟨v, hv, rfl⟩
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
    let φ : (Fin (na + nb - 1) → Bool) → (Fin 12 → Bool) := fun y => embed (hypEmbed (na + nb) h' γ y)
    have hφ : IsAffineMap φ := isAffineMap_comp (hypEmbed_isAffineMap hpos hh'lt γ) hEmbAff
    have hA : ambientSubspace (fun y => polyMulF2 6 (φ y)) =
        ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h' γ y)) := by
      rw [← sup_map_pullbackLin_ambientSubspace (hypEmbed_isAffineMap hpos hh'lt γ) (fun z => polyMulF2 6 (embed z)),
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

private theorem drop_of_q0_factor {l : ℕ} (hl : l < 2 ^ 12) (c : ZMod 2)
    {v : F2Fun 12} (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2 6))) :
    DropTarget (mul6Q0 + linForm (natToVec 12 l) + constFun c) v := by
  have hcov := List.all_eq_true.mp mul6_q12_covered l (List.mem_range.mpr hl)
  simp only [Bool.or_eq_true] at hcov
  rcases hcov with ((h | h) | h) | h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul6A0_q0 l c false
    exact drop_of_embed_step checkPascalValid_5_6 allM56Reps allM56Reps_sealed
      cert_self_5_6_none_sealed (embedMul6A0 false) (embedMul6A0_isAffineMap false)
      (ambientSubspace_embedMul6A0 false) hv (projMul6A0_lt l false) c' hc' h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul6A0_q0 l c true
    exact drop_of_embed_step checkPascalValid_5_6 allM56Reps allM56Reps_sealed
      cert_self_5_6_none_sealed (embedMul6A0 true) (embedMul6A0_isAffineMap true)
      (ambientSubspace_embedMul6A0 true) hv (projMul6A0_lt l true) c' hc' h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul6B0_q0 l c false
    exact drop_of_embed_step checkPascalValid_5_6 allM56Reps allM56Reps_sealed
      cert_self_5_6_none_sealed (embedMul6B0 false) (embedMul6B0_isAffineMap false)
      (ambientSubspace_embedMul6B0 false) hv (projMul6B0_lt l false) c' hc' h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul6B0_q0 l c true
    exact drop_of_embed_step checkPascalValid_5_6 allM56Reps allM56Reps_sealed
      cert_self_5_6_none_sealed (embedMul6B0 true) (embedMul6B0_isAffineMap true)
      (ambientSubspace_embedMul6B0 true) hv (projMul6B0_lt l true) c' hc' h

private theorem drop_of_q0inf_factor {l : ℕ} (hl : l < 2 ^ 12) (c : ZMod 2)
    {v : F2Fun 12} (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2 6))) :
    DropTarget (mul6Q0 + mul6QInf + linForm (natToVec 12 l) + constFun c) v := by
  have hcov := List.all_eq_true.mp mul6_q3_covered l (List.mem_range.mpr hl)
  simp only [Bool.or_eq_true] at hcov
  rcases hcov with ((((((h | h) | h) | h) | h) | h) | h) | h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul6K1_q0inf l c false false
    exact drop_of_embed_step checkPascalValid_5_5 allM5Reps allM5Reps_sealed
      cert_self_5_5_none_sealed (embedMul6K1 false false) (embedMul6K1_isAffineMap false false)
      (ambientSubspace_embedMul6K1 false false) hv (projMul6K1_lt l false false) c' hc' h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul6K1_q0inf l c false true
    exact drop_of_embed_step checkPascalValid_5_5 allM5Reps allM5Reps_sealed
      cert_self_5_5_none_sealed (embedMul6K1 false true) (embedMul6K1_isAffineMap false true)
      (ambientSubspace_embedMul6K1 false true) hv (projMul6K1_lt l false true) c' hc' h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul6K1_q0inf l c true false
    exact drop_of_embed_step checkPascalValid_5_5 allM5Reps allM5Reps_sealed
      cert_self_5_5_none_sealed (embedMul6K1 true false) (embedMul6K1_isAffineMap true false)
      (ambientSubspace_embedMul6K1 true false) hv (projMul6K1_lt l true false) c' hc' h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul6K1_q0inf l c true true
    exact drop_of_embed_step checkPascalValid_5_5 allM5Reps allM5Reps_sealed
      cert_self_5_5_none_sealed (embedMul6K1 true true) (embedMul6K1_isAffineMap true true)
      (ambientSubspace_embedMul6K1 true true) hv (projMul6K1_lt l true true) c' hc' h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul6K2_q0inf l c false false
    exact drop_of_embed_step checkPascalValid_5_5 allM5Reps allM5Reps_sealed
      cert_self_5_5_none_sealed (embedMul6K2 false false) (embedMul6K2_isAffineMap false false)
      (ambientSubspace_embedMul6K2 false false) hv (projMul6K2_lt l false false) c' hc' h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul6K2_q0inf l c false true
    exact drop_of_embed_step checkPascalValid_5_5 allM5Reps allM5Reps_sealed
      cert_self_5_5_none_sealed (embedMul6K2 false true) (embedMul6K2_isAffineMap false true)
      (ambientSubspace_embedMul6K2 false true) hv (projMul6K2_lt l false true) c' hc' h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul6K2_q0inf l c true false
    exact drop_of_embed_step checkPascalValid_5_5 allM5Reps allM5Reps_sealed
      cert_self_5_5_none_sealed (embedMul6K2 true false) (embedMul6K2_isAffineMap true false)
      (ambientSubspace_embedMul6K2 true false) hv (projMul6K2_lt l true false) c' hc' h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul6K2_q0inf l c true true
    exact drop_of_embed_step checkPascalValid_5_5 allM5Reps allM5Reps_sealed
      cert_self_5_5_none_sealed (embedMul6K2 true true) (embedMul6K2_isAffineMap true true)
      (ambientSubspace_embedMul6K2 true true) hv (projMul6K2_lt l true true) c' hc' h

private theorem drop_of_weight1 {a0 a1 a2 c : ZMod 2} {l : ℕ} (hl : l < 2 ^ 12)
    (hw : (a0 = 1 ∧ a1 = 0 ∧ a2 = 0) ∨ (a0 = 0 ∧ a1 = 1 ∧ a2 = 0) ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 1))
    {v : F2Fun 12} (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2 6))) :
    DropTarget (a0 • mul6Q0 + a1 • mul6Q1 + a2 • mul6QInf + linForm (natToVec 12 l) + constFun c) v := by
  have hv_sym : ∀ g : SymGen, pullbackLin (mulSymGen 6 6 g) v ∈ rk2Closure (ambientSubspace (polyMulF2 6)) := by
    intro g
    have hle : Submodule.map (pullbackLin (mulSymGen 6 6 g)) (ambientSubspace (polyMulF2 6)) ≤
        ambientSubspace (polyMulF2 6) := le_of_eq (mulSymGen_ambientSubspace checkPascalValid_6_6 g)
    exact pullbackLin_rk2Closure_le (mulSymGen_isAffineMap 6 6 g) hle ⟨v, hv, rfl⟩
  rcases hw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simpa using drop_of_q0_factor hl c hv
  · apply drop_of_symGen .P
    have hpull : pullbackLin (mulSymGen 6 6 .P)
        ((0 : ZMod 2) • mul6Q0 + (1 : ZMod 2) • mul6Q1 + (0 : ZMod 2) • mul6QInf + linForm (natToVec 12 l) + constFun c) =
        mul6Q0 + linForm (natToVec 12 (symActGen 6 6 .P l)) + constFun c := by
      simp only [zero_smul, one_smul, zero_add, add_zero, map_add, mulSymGen, pullbackLin_mulSymP_mul6Q1]
      have hlin : pullbackLin (mulSymP 6 6) (linForm (natToVec 12 l)) =
          linForm (natToVec 12 (symActGen 6 6 .P l)) := by
        funext x; exact mulSymGen_linForm 6 6 .P l x
      rw [hlin]; rfl
    rw [hpull]
    exact drop_of_q0_factor (symActGen_lt 6 6 .P hl) c (hv_sym .P)
  · apply drop_of_symGen .R
    have hpull : pullbackLin (mulSymGen 6 6 .R)
        ((0 : ZMod 2) • mul6Q0 + (0 : ZMod 2) • mul6Q1 + (1 : ZMod 2) • mul6QInf + linForm (natToVec 12 l) + constFun c) =
        mul6Q0 + linForm (natToVec 12 (symActGen 6 6 .R l)) + constFun c := by
      simp only [zero_smul, one_smul, zero_add, add_zero, map_add, mulSymGen, pullbackLin_mulSymR_mul6QInf]
      have hlin : pullbackLin (mulSymR 6 6) (linForm (natToVec 12 l)) =
          linForm (natToVec 12 (symActGen 6 6 .R l)) := by
        funext x; exact mulSymGen_linForm 6 6 .R l x
      rw [hlin]; rfl
    rw [hpull]
    exact drop_of_q0_factor (symActGen_lt 6 6 .R hl) c (hv_sym .R)

private theorem drop_of_weight2 {a0 a1 a2 c : ZMod 2} {l : ℕ} (hl : l < 2 ^ 12)
    (hw : (a0 = 1 ∧ a1 = 0 ∧ a2 = 1) ∨ (a0 = 0 ∧ a1 = 1 ∧ a2 = 1) ∨ (a0 = 1 ∧ a1 = 1 ∧ a2 = 0))
    {v : F2Fun 12} (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2 6))) :
    DropTarget (a0 • mul6Q0 + a1 • mul6Q1 + a2 • mul6QInf + linForm (natToVec 12 l) + constFun c) v := by
  have hv_sym : ∀ g : SymGen, pullbackLin (mulSymGen 6 6 g) v ∈ rk2Closure (ambientSubspace (polyMulF2 6)) := by
    intro g
    have hle : Submodule.map (pullbackLin (mulSymGen 6 6 g)) (ambientSubspace (polyMulF2 6)) ≤
        ambientSubspace (polyMulF2 6) := le_of_eq (mulSymGen_ambientSubspace checkPascalValid_6_6 g)
    exact pullbackLin_rk2Closure_le (mulSymGen_isAffineMap 6 6 g) hle ⟨v, hv, rfl⟩
  rcases hw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simpa using drop_of_q0inf_factor hl c hv
  · apply drop_of_symGen .P
    have hpull : pullbackLin (mulSymGen 6 6 .P)
        ((0 : ZMod 2) • mul6Q0 + (1 : ZMod 2) • mul6Q1 + (1 : ZMod 2) • mul6QInf + linForm (natToVec 12 l) + constFun c) =
        mul6Q0 + mul6QInf + linForm (natToVec 12 (symActGen 6 6 .P l)) + constFun c := by
      simp only [zero_smul, one_smul, zero_add, map_add, mulSymGen, pullbackLin_mulSymP_mul6Q1, pullbackLin_mulSymP_mul6QInf]
      have hlin : pullbackLin (mulSymP 6 6) (linForm (natToVec 12 l)) =
          linForm (natToVec 12 (symActGen 6 6 .P l)) := by
        funext x; exact mulSymGen_linForm 6 6 .P l x
      rw [hlin]; rfl
    rw [hpull]
    exact drop_of_q0inf_factor (symActGen_lt 6 6 .P hl) c (hv_sym .P)
  · apply drop_of_symGen .R
    apply drop_of_symGen .P
    have hpull : pullbackLin (mulSymGen 6 6 .P) (pullbackLin (mulSymGen 6 6 .R)
        ((1 : ZMod 2) • mul6Q0 + (1 : ZMod 2) • mul6Q1 + (0 : ZMod 2) • mul6QInf + linForm (natToVec 12 l) + constFun c)) =
        mul6Q0 + mul6QInf + linForm (natToVec 12 (symActGen 6 6 .P (symActGen 6 6 .R l))) + constFun c := by
      simp only [zero_smul, one_smul, add_zero, map_add, mulSymGen,
        pullbackLin_mulSymR_mul6Q0, pullbackLin_mulSymR_mul6Q1,
        pullbackLin_mulSymP_mul6QInf, pullbackLin_mulSymP_mul6Q1]
      have hlin : pullbackLin (mulSymP 6 6) (pullbackLin (mulSymR 6 6) (linForm (natToVec 12 l))) =
          linForm (natToVec 12 (symActGen 6 6 .P (symActGen 6 6 .R l))) := by
        funext x
        change linForm (natToVec (6 + 6) l) (mulSymGen 6 6 .R (mulSymGen 6 6 .P x)) = _
        rw [mulSymGen_linForm 6 6 .R l, mulSymGen_linForm 6 6 .P]
      rw [hlin, add_comm mul6QInf mul6Q0]
      rfl
    rw [hpull]
    have hvRP : pullbackLin (mulSymGen 6 6 .P) (pullbackLin (mulSymGen 6 6 .R) v) ∈
        rk2Closure (ambientSubspace (polyMulF2 6)) := by
      have hle : Submodule.map (pullbackLin (mulSymGen 6 6 .P)) (ambientSubspace (polyMulF2 6)) ≤
          ambientSubspace (polyMulF2 6) := le_of_eq (mulSymGen_ambientSubspace checkPascalValid_6_6 .P)
      exact pullbackLin_rk2Closure_le (mulSymGen_isAffineMap 6 6 .P) hle ⟨_, hv_sym .R, rfl⟩
    exact drop_of_q0inf_factor (symActGen_lt 6 6 .P (symActGen_lt 6 6 .R hl)) c hvRP

private theorem mul6_hDrop :
    ∀ u ∈ rk2Closure (ambientSubspace (polyMulF2 6)),
    ∀ v ∈ rk2Closure (ambientSubspace (polyMulF2 6)),
      u * v ∉ ambientSubspace (polyMulF2 6) → DropTarget u v := by
  intro u hu v hv huv_notA
  have hrk2_le_A : rk2Closure (ambientSubspace (polyMulF2 6)) ≤ ambientSubspace (polyMulF2 6) := by
    apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨hfA, _⟩; exact hfA
  obtain ⟨a0, a1, a2, cu, lu, hlu, rfl⟩ := mul6_rk2Closure_decomp hu
  obtain ⟨b0, b1, b2, cv, lv, hlv, rfl⟩ := mul6_rk2Closure_decomp hv
  have hconst_absurd : ∀ (c : ZMod 2) (w : F2Fun 12),
      w ∈ rk2Closure (ambientSubspace (polyMulF2 6)) →
      constFun c * w ∈ ambientSubspace (polyMulF2 6) := by
    intro c w hw
    have heq : constFun c * w = c • w := by funext x; simp [constFun]
    rw [heq]; exact Submodule.smul_mem _ c (hrk2_le_A hw)
  have hlin_kill : ∀ (c : ZMod 2) (l : ℕ) (hl : l < 2 ^ 12) (w : F2Fun 12),
      w ∈ rk2Closure (ambientSubspace (polyMulF2 6)) →
      (linForm (natToVec 12 l) + constFun c) * w ∉ ambientSubspace (polyMulF2 6) →
      DropTarget (linForm (natToVec 12 l) + constFun c) w := by
    intro c l hl w hw hnot
    by_cases hl0 : l = 0
    · exfalso; subst hl0
      rw [natToVec_zero, linForm_zero, zero_add] at hnot
      exact hnot (hconst_absurd c w hw)
    · exact drop_of_linear_factor (by omega) hl c w
  have hsame_kill : a0 = b0 → a1 = b1 → a2 = b2 →
      DropTarget (a0 • mul6Q0 + a1 • mul6Q1 + a2 • mul6QInf + linForm (natToVec 12 lu) + constFun cu)
        (b0 • mul6Q0 + b1 • mul6Q1 + b2 • mul6QInf + linForm (natToVec 12 lv) + constFun cv) := by
    intro h0 h1 h2; subst h0; subst h1; subst h2
    apply drop_of_shear hv
    have hsum : (a0 • mul6Q0 + a1 • mul6Q1 + a2 • mul6QInf + linForm (natToVec 12 lu) + constFun cu) +
        (a0 • mul6Q0 + a1 • mul6Q1 + a2 • mul6QInf + linForm (natToVec 12 lv) + constFun cv) =
        linForm (natToVec 12 (lu ^^^ lv)) + constFun (cu + cv) := by
      have hq : ∀ f : F2Fun 12, f + f = 0 := f2fun_add_self
      have hlin : linForm (natToVec 12 lu) + linForm (natToVec 12 lv) = linForm (natToVec 12 (lu ^^^ lv)) := by
        rw [natToVec_xor]; funext x; simp [linForm, add_mul, Finset.sum_add_distrib]
      have hcon : constFun (d := 12) cu + constFun cv = constFun (cu + cv) := rfl
      calc _ = ((a0 • mul6Q0 + a1 • mul6Q1 + a2 • mul6QInf) + (a0 • mul6Q0 + a1 • mul6Q1 + a2 • mul6QInf)) +
               (linForm (natToVec 12 lu) + linForm (natToVec 12 lv)) + (constFun cu + constFun cv) := by ring
        _ = 0 + linForm (natToVec 12 (lu ^^^ lv)) + constFun (cu + cv) := by rw [hq, hlin, hcon]
        _ = _ := by rw [zero_add]
    rw [hsum]
    apply hlin_kill (cu + cv) (lu ^^^ lv) (Nat.xor_lt_two_pow hlu hlv) _ hv
    intro hmem
    apply huv_notA
    have hshear : ∀ a b : F2Fun 12, a * b = (a + b) * b + b := fun a b => by
      rw [add_mul, f2fun_mul_self, add_assoc, f2fun_add_self, add_zero]
    rw [hshear, hsum]
    exact Submodule.add_mem _ hmem (hrk2_le_A hv)
  -- Exhaustive case split on `(a0, a1, a2, b0, b1, b2) ∈ (ZMod 2)^6`.
  rcases z2_eq_zero_or_one a0 with rfl | rfl <;>
  rcases z2_eq_zero_or_one a1 with rfl | rfl <;>
  rcases z2_eq_zero_or_one a2 with rfl | rfl
  · -- (0,0,0): u is linear
    simp only [zero_smul, zero_add] at huv_notA ⊢
    exact hlin_kill cu lu hlu _ hv huv_notA
  · -- (0,0,1): weight 1
    exact drop_of_weight1 hlu (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hv
  · -- (0,1,0): weight 1
    exact drop_of_weight1 hlu (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hv
  · -- (0,1,1): weight 2
    exact drop_of_weight2 hlu (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hv
  · -- (1,0,0): weight 1
    exact drop_of_weight1 hlu (Or.inl ⟨rfl, rfl, rfl⟩) hv
  · -- (1,0,1): weight 2
    exact drop_of_weight2 hlu (Or.inl ⟨rfl, rfl, rfl⟩) hv
  · -- (1,1,0): weight 2
    exact drop_of_weight2 hlu (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hv
  · -- (1,1,1): dispatch on `(b0, b1, b2)`!
    rcases z2_eq_zero_or_one b0 with rfl | rfl <;>
    rcases z2_eq_zero_or_one b1 with rfl | rfl <;>
    rcases z2_eq_zero_or_one b2 with rfl | rfl
    · apply drop_of_swap
      simp only [zero_smul, zero_add] at huv_notA ⊢
      refine hlin_kill cv lv hlv _ hu ?_
      intro hmem
      apply huv_notA
      rw [mul_comm (_ + constFun cu)]
      exact hmem
    · exact drop_of_swap (drop_of_weight1 hlv (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hu)
    · exact drop_of_swap (drop_of_weight1 hlv (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hu)
    · exact drop_of_swap (drop_of_weight2 hlv (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hu)
    · exact drop_of_swap (drop_of_weight1 hlv (Or.inl ⟨rfl, rfl, rfl⟩) hu)
    · exact drop_of_swap (drop_of_weight2 hlv (Or.inl ⟨rfl, rfl, rfl⟩) hu)
    · exact drop_of_swap (drop_of_weight2 hlv (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hu)
    · exact hsame_kill rfl rfl rfl

/-! ## Section 4: Unconditional Lower-Bound Theorems (`14 ≤ MC(Mul_6) ≤ 17` & `14 ≤ C_{B₂}^{nl}(Mul_6)`) -/

/-- **Unconditional Lower Bound (`polyMulF2_6_mc_ge_14`):**
Every unrestricted `MCCircuit 12 11` computing `polyMulF2 6 : 𝔽₂¹² → 𝔽₂¹¹` requires at least
**`14` `AND` gates** (strictly beating the `2n = 12` input bit-width and `1-slack = 13` floor). -/
theorem polyMulF2_6_mc_ge_14 :
    ∀ C : MCCircuit 12 11, (∀ x, C.eval x = polyMulF2 6 x) → 14 ≤ C.mcSize := by
  intro C hC
  have hSelf := cert_self_6_6_none_sealed
  exact mc_ge_of_homomorphism_drop_by_one (polyMulF2 6) hSelf.2.1 hSelf.2.2.1 mul6_finrank mul6_hDrop C hC

/-- **Full-`B₂` Nonlinear-Gate Lower Bound (`polyMulF2_6_b2_nonlinear_ge_14`):**
Every unrestricted `B2Circuit 12 11` over the full 16-gate binary basis `B₂` computing `polyMulF2 6`
requires at least **`14` nonlinear gates**. -/
theorem polyMulF2_6_b2_nonlinear_ge_14 :
    ∀ C : B2Circuit 12 11, (∀ x, C.eval x = polyMulF2 6 x) → 14 ≤ C.nonlinearGateCount := by
  intro C hC
  have hSelf := cert_self_6_6_none_sealed
  exact b2_nonlinear_ge_of_homomorphism_drop_by_one (polyMulF2 6) hSelf.2.1 hSelf.2.2.1 mul6_finrank mul6_hDrop C hC

/-- **Explicit 17-`AND` Upper Bound (`polyMulF2_6_mc_le_17`):**
Re-exported alongside the unconditional `14` lower bound, bracketing `14 ≤ MC(Mul_6) ≤ 17`. -/
theorem polyMulF2_6_mc_le_17 :
    ∃ C : MCCircuit 12 11, C.mcSize ≤ 17 ∧ ∀ x, C.eval x = polyMulF2 6 x :=
  MulMCFiniteLadder.Mul6.Core.polyMulF2_6_mc_le_17

end MulMCFiniteLadder.Mul6.Floor
