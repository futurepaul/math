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
public import MulMCFiniteLadder.Mul7.Core
public import MulMCFiniteLadder.Mul7.Shard0
public import MulMCFiniteLadder.Mul7.Shard1
public import MulMCFiniteLadder.Mul7.Shard2
public import MulMCFiniteLadder.Mul7.Shard3
public import MulMCFiniteLadder.Mul7.Shard4
public import MulMCFiniteLadder.Mul7.Shard5
public import MulMCFiniteLadder.Mul7.Shard6
public import MulMCFiniteLadder.Mul7.Shard7
public import MulMCFiniteLadder.Mul7.Shard8
public import MulMCFiniteLadder.Mul7.Shard9
public import MulMCFiniteLadder.Mul7.Shard10
public import MulMCFiniteLadder.Mul7.Shard11
public import MulMCFiniteLadder.Mul7.Shard12
public import MulMCFiniteLadder.Mul7.Shard13
public import MulMCFiniteLadder.Mul7.Shard14
public import MulMCFiniteLadder.Mul7.Shard15
public import MulMCFiniteLadder.Mul7.Shard16
public import MulMCFiniteLadder.Mul7.Shard17
public import MulMCFiniteLadder.Mul7.Shard18
public import MulMCFiniteLadder.Mul7.Shard19
public import MulMCFiniteLadder.Mul7.Shard20
public import MulMCFiniteLadder.Mul7.Shard21
public import MulMCFiniteLadder.Mul7.Shard22
public import MulMCFiniteLadder.Mul7.Shard23
public import MulMCFiniteLadder.Mul7.Shard24
public import MulMCFiniteLadder.Mul7.Shard25
public import MulMCFiniteLadder.Mul7.Shard26
public import MulMCFiniteLadder.Mul7.Shard27
public import MulMCFiniteLadder.Mul7.Shard28
public import MulMCFiniteLadder.Mul7.Shard29
public import MulMCFiniteLadder.Mul7.Shard30
public import MulMCFiniteLadder.Mul7.Shard31
public import MulMCFiniteLadder.Mul7.Shard32
public import MulMCFiniteLadder.Mul7.Shard33
public import MulMCFiniteLadder.Mul7.Shard34
public import MulMCFiniteLadder.Mul7.Shard35
public import MulMCFiniteLadder.Mul7.Shard36
public import MulMCFiniteLadder.Mul7.Shard37
public import MulMCFiniteLadder.Mul7.Shard38
public import MulMCFiniteLadder.Mul7.Shard39
public import MulMCFiniteLadder.Mul7.Shard40
public import MulMCFiniteLadder.Mul7.Shard41
public import MulMCFiniteLadder.Mul7.Shard42
public import MulMCFiniteLadder.Mul7.Shard43
public import MulMCFiniteLadder.Mul7.Shard44
public import MulMCFiniteLadder.Mul7.Shard45
public import MulMCFiniteLadder.Mul7.Shard46
public import MulMCFiniteLadder.Mul7.Shard47

/-!
# Wave 42-Mac — Unconditional Bounds `16 ≤ MC(Mul_7 : 𝔽₂¹⁴ → 𝔽₂¹³) ≤ 22` & Full-`B₂` Transfer `16 ≤ C_{B₂}^{nl}(Mul_7)`

This module assembles all 48 new pure Tier-1 universal-`λ` Zero-SAT certificate shards (`1,937` new
certificates: `2` self-certificates for `Mul_7` and `Mul_{6,7}` + `1,483` `Mul_7` hyperplane orbit
representatives covering all `16,383/16,383` hyperplanes + `452` `Mul_{6,7}` Q-Orb 1&2 cover
representatives achieving `bad_q0 = 0 / 16,384`) together with the pre-proved `Mul_6` self and
`381` hyperplane orbit certificates (`4,095/4,095` `Mul_6` hyperplanes) reused read-only from
`MulMCFiniteLadder.Mul6.Shard0..15`, applies Theorem 33.1 (`mc_ge_of_homomorphism_drop_by_one` and
`b2_nonlinear_ge_of_homomorphism_drop_by_one`), and exports the unconditional, pure-kernel
lower-bound theorems:

* `polyMulF2_7_mc_ge_16` : `∀ C : MCCircuit 14 13, (∀ x, C.eval x = polyMulF2 7 x) → 16 ≤ C.mcSize`
* `polyMulF2_7_b2_nonlinear_ge_16` : `∀ C : B2Circuit 14 13, (∀ x, C.eval x = polyMulF2 7 x) → 16 ≤ C.nonlinearGateCount`
* `polyMulF2_7_mc_le_22` : `∃ C : MCCircuit 14 13, C.mcSize ≤ 22 ∧ ∀ x, C.eval x = polyMulF2 7 x`
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace MulMCFiniteLadder.Mul7.Floor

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
open MulMCFiniteLadder.Mul7.Core
open MulMCFiniteLadder.Mul7.Shard0
open MulMCFiniteLadder.Mul7.Shard1
open MulMCFiniteLadder.Mul7.Shard2
open MulMCFiniteLadder.Mul7.Shard3
open MulMCFiniteLadder.Mul7.Shard4
open MulMCFiniteLadder.Mul7.Shard5
open MulMCFiniteLadder.Mul7.Shard6
open MulMCFiniteLadder.Mul7.Shard7
open MulMCFiniteLadder.Mul7.Shard8
open MulMCFiniteLadder.Mul7.Shard9
open MulMCFiniteLadder.Mul7.Shard10
open MulMCFiniteLadder.Mul7.Shard11
open MulMCFiniteLadder.Mul7.Shard12
open MulMCFiniteLadder.Mul7.Shard13
open MulMCFiniteLadder.Mul7.Shard14
open MulMCFiniteLadder.Mul7.Shard15
open MulMCFiniteLadder.Mul7.Shard16
open MulMCFiniteLadder.Mul7.Shard17
open MulMCFiniteLadder.Mul7.Shard18
open MulMCFiniteLadder.Mul7.Shard19
open MulMCFiniteLadder.Mul7.Shard20
open MulMCFiniteLadder.Mul7.Shard21
open MulMCFiniteLadder.Mul7.Shard22
open MulMCFiniteLadder.Mul7.Shard23
open MulMCFiniteLadder.Mul7.Shard24
open MulMCFiniteLadder.Mul7.Shard25
open MulMCFiniteLadder.Mul7.Shard26
open MulMCFiniteLadder.Mul7.Shard27
open MulMCFiniteLadder.Mul7.Shard28
open MulMCFiniteLadder.Mul7.Shard29
open MulMCFiniteLadder.Mul7.Shard30
open MulMCFiniteLadder.Mul7.Shard31
open MulMCFiniteLadder.Mul7.Shard32
open MulMCFiniteLadder.Mul7.Shard33
open MulMCFiniteLadder.Mul7.Shard34
open MulMCFiniteLadder.Mul7.Shard35
open MulMCFiniteLadder.Mul7.Shard36
open MulMCFiniteLadder.Mul7.Shard37
open MulMCFiniteLadder.Mul7.Shard38
open MulMCFiniteLadder.Mul7.Shard39
open MulMCFiniteLadder.Mul7.Shard40
open MulMCFiniteLadder.Mul7.Shard41
open MulMCFiniteLadder.Mul7.Shard42
open MulMCFiniteLadder.Mul7.Shard43
open MulMCFiniteLadder.Mul7.Shard44
open MulMCFiniteLadder.Mul7.Shard45
open MulMCFiniteLadder.Mul7.Shard46
open MulMCFiniteLadder.Mul7.Shard47

/-! ## Section 1: Shard Aggregation & Orbit Coverage Verification -/

private theorem sealed_append {na nb : ℕ} {l₁ l₂ : List Nat}
    (h₁ : ∀ h0 ∈ l₁, 0 < h0 ∧ h0 < 2 ^ (na + nb) ∧
      ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y))))
    (h₂ : ∀ h0 ∈ l₂, 0 < h0 ∧ h0 < 2 ^ (na + nb) ∧
      ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y)))) :
    ∀ h0 ∈ l₁ ++ l₂, 0 < h0 ∧ h0 < 2 ^ (na + nb) ∧
      ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y))) := by
  intro h0 hh0
  rcases List.mem_append.mp hh0 with h | h
  · exact h₁ h0 h
  · exact h₂ h0 h

def m7Group0 : List Nat := m7Reps_0 ++ m7Reps_1 ++ m7Reps_2 ++ m7Reps_3 ++ m7Reps_4 ++ m7Reps_5 ++ m7Reps_6 ++ m7Reps_7
def m7Group1 : List Nat := m7Reps_8 ++ m7Reps_9 ++ m7Reps_10 ++ m7Reps_11 ++ m7Reps_12 ++ m7Reps_13 ++ m7Reps_14 ++ m7Reps_15
def m7Group2 : List Nat := m7Reps_16 ++ m7Reps_17 ++ m7Reps_18 ++ m7Reps_19 ++ m7Reps_20 ++ m7Reps_21 ++ m7Reps_22 ++ m7Reps_23
def m7Group3 : List Nat := m7Reps_24 ++ m7Reps_25 ++ m7Reps_26 ++ m7Reps_27 ++ m7Reps_28 ++ m7Reps_29 ++ m7Reps_30 ++ m7Reps_31
def m7Group4 : List Nat := m7Reps_32 ++ m7Reps_33 ++ m7Reps_34 ++ m7Reps_35 ++ m7Reps_36 ++ m7Reps_37 ++ m7Reps_38 ++ m7Reps_39
def m7Group5 : List Nat := m7Reps_40 ++ m7Reps_41 ++ m7Reps_42 ++ m7Reps_43 ++ m7Reps_44 ++ m7Reps_45 ++ m7Reps_46 ++ m7Reps_47

def allM7Reps : List Nat :=
  m7Group0 ++ m7Group1 ++ m7Group2 ++ m7Group3 ++ m7Group4 ++ m7Group5

def m67Group0 : List Nat := m67Reps_0 ++ m67Reps_1 ++ m67Reps_2 ++ m67Reps_3 ++ m67Reps_4 ++ m67Reps_5 ++ m67Reps_6 ++ m67Reps_7
def m67Group1 : List Nat := m67Reps_8 ++ m67Reps_9 ++ m67Reps_10 ++ m67Reps_11 ++ m67Reps_12 ++ m67Reps_13 ++ m67Reps_14 ++ m67Reps_15
def m67Group2 : List Nat := m67Reps_16 ++ m67Reps_17 ++ m67Reps_18 ++ m67Reps_19 ++ m67Reps_20 ++ m67Reps_21 ++ m67Reps_22 ++ m67Reps_23
def m67Group3 : List Nat := m67Reps_24 ++ m67Reps_25 ++ m67Reps_26 ++ m67Reps_27 ++ m67Reps_28 ++ m67Reps_29 ++ m67Reps_30 ++ m67Reps_31
def m67Group4 : List Nat := m67Reps_32 ++ m67Reps_33 ++ m67Reps_34 ++ m67Reps_35 ++ m67Reps_36 ++ m67Reps_37 ++ m67Reps_38 ++ m67Reps_39
def m67Group5 : List Nat := m67Reps_40 ++ m67Reps_41 ++ m67Reps_42 ++ m67Reps_43 ++ m67Reps_44 ++ m67Reps_45 ++ m67Reps_46 ++ m67Reps_47

def allM67Reps : List Nat :=
  m67Group0 ++ m67Group1 ++ m67Group2 ++ m67Group3 ++ m67Group4 ++ m67Group5

def allM6Reps : List Nat :=
  m6Reps_0 ++ m6Reps_1 ++ m6Reps_2 ++ m6Reps_3 ++
  m6Reps_4 ++ m6Reps_5 ++ m6Reps_6 ++ m6Reps_7 ++
  m6Reps_8 ++ m6Reps_9 ++ m6Reps_10 ++ m6Reps_11 ++
  m6Reps_12 ++ m6Reps_13 ++ m6Reps_14 ++ m6Reps_15

private theorem allM7Reps_sealed : ∀ h0 ∈ allM7Reps, 0 < h0 ∧ h0 < 2 ^ (7 + 7) ∧
    ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym 7 7 (hypEmbed (7 + 7) h0 γ y))) :=
  sealed_append
    (sealed_append
      (sealed_append
        (sealed_append
          (sealed_append
            (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append m7Reps_0_sealed m7Reps_1_sealed) m7Reps_2_sealed) m7Reps_3_sealed) m7Reps_4_sealed) m7Reps_5_sealed) m7Reps_6_sealed) m7Reps_7_sealed)
            (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append m7Reps_8_sealed m7Reps_9_sealed) m7Reps_10_sealed) m7Reps_11_sealed) m7Reps_12_sealed) m7Reps_13_sealed) m7Reps_14_sealed) m7Reps_15_sealed))
          (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append m7Reps_16_sealed m7Reps_17_sealed) m7Reps_18_sealed) m7Reps_19_sealed) m7Reps_20_sealed) m7Reps_21_sealed) m7Reps_22_sealed) m7Reps_23_sealed))
        (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append m7Reps_24_sealed m7Reps_25_sealed) m7Reps_26_sealed) m7Reps_27_sealed) m7Reps_28_sealed) m7Reps_29_sealed) m7Reps_30_sealed) m7Reps_31_sealed))
      (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append m7Reps_32_sealed m7Reps_33_sealed) m7Reps_34_sealed) m7Reps_35_sealed) m7Reps_36_sealed) m7Reps_37_sealed) m7Reps_38_sealed) m7Reps_39_sealed))
    (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append m7Reps_40_sealed m7Reps_41_sealed) m7Reps_42_sealed) m7Reps_43_sealed) m7Reps_44_sealed) m7Reps_45_sealed) m7Reps_46_sealed) m7Reps_47_sealed)

private theorem allM67Reps_sealed : ∀ h0 ∈ allM67Reps, 0 < h0 ∧ h0 < 2 ^ (6 + 7) ∧
    ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym 6 7 (hypEmbed (6 + 7) h0 γ y))) :=
  sealed_append
    (sealed_append
      (sealed_append
        (sealed_append
          (sealed_append
            (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append m67Reps_0_sealed m67Reps_1_sealed) m67Reps_2_sealed) m67Reps_3_sealed) m67Reps_4_sealed) m67Reps_5_sealed) m67Reps_6_sealed) m67Reps_7_sealed)
            (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append m67Reps_8_sealed m67Reps_9_sealed) m67Reps_10_sealed) m67Reps_11_sealed) m67Reps_12_sealed) m67Reps_13_sealed) m67Reps_14_sealed) m67Reps_15_sealed))
          (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append m67Reps_16_sealed m67Reps_17_sealed) m67Reps_18_sealed) m67Reps_19_sealed) m67Reps_20_sealed) m67Reps_21_sealed) m67Reps_22_sealed) m67Reps_23_sealed))
        (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append m67Reps_24_sealed m67Reps_25_sealed) m67Reps_26_sealed) m67Reps_27_sealed) m67Reps_28_sealed) m67Reps_29_sealed) m67Reps_30_sealed) m67Reps_31_sealed))
      (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append m67Reps_32_sealed m67Reps_33_sealed) m67Reps_34_sealed) m67Reps_35_sealed) m67Reps_36_sealed) m67Reps_37_sealed) m67Reps_38_sealed) m67Reps_39_sealed))
    (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append (sealed_append m67Reps_40_sealed m67Reps_41_sealed) m67Reps_42_sealed) m67Reps_43_sealed) m67Reps_44_sealed) m67Reps_45_sealed) m67Reps_46_sealed) m67Reps_47_sealed)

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

private theorem mul7_all_planes_covered :
    orbitMask 7 7 allM7Reps = (1 <<< 16384) - 2 := by
  decide +kernel

private theorem mul7_q12_covered :
    (let m := orbitMask 6 7 allM67Reps ||| 1
     (List.range 16384).all fun l =>
       m.testBit (projMul7A0 l false) || m.testBit (projMul7A0 l true) ||
       m.testBit (projMul7B0 l false) || m.testBit (projMul7B0 l true)) = true := by
  decide +kernel

private theorem mul6_all_planes_covered :
    orbitMask 6 6 allM6Reps = (1 <<< 4096) - 2 := by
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

private theorem mul7_plane_sealed {h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ 14) (γ : Bool) :
    OneSlackSealed (ambientSubspace (fun y => polyMulF2 7 (hypEmbed 14 h γ y))) := by
  have hmem : (orbitMask 7 7 allM7Reps).testBit h = true := by
    rw [mul7_all_planes_covered]
    exact testBit_two_pow_sub_two hpos (by omega)
  exact oneSlackSealed_mul_hypEmbed_of_orbitMask checkPascalValid_7_7 allM7Reps allM7Reps_sealed hmem γ

/-! ## Section 2: `Mul_7` Ambient Properties & Explicit `rk2Closure` Characterization -/

private theorem mul7_ambient_eq :
    certAmbientSubspace cert_self_7_7_none = ambientSubspace (polyMulF2 7) := by
  obtain ⟨_, heq⟩ := certAmbientSubspace_eq_mul_none_16 (na := 7) (nb := 7) (by decide)
    cert_self_7_7_none
    [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096]
    [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096]
    cert_self_7_7_none_ok.1 cert_self_7_7_none_ok.2
  exact heq

private theorem mul7_finrank :
    Module.finrank (ZMod 2) (ambientSubspace (polyMulF2 7)) = 14 + 1 + 13 := by
  rw [← mul7_ambient_eq]
  exact finrank_certAmbientSubspace_of_tier1Cert16 cert_self_7_7_none cert_self_7_7_none_ok.1

private theorem mul7_rk2Closure_decomp {u : F2Fun 14}
    (hu : u ∈ rk2Closure (ambientSubspace (polyMulF2 7))) :
    ∃ (a0 a1 a2 c : ZMod 2) (l : ℕ), l < 2 ^ 14 ∧
      u = a0 • mul7Q0 + a1 • mul7Q1 + a2 • mul7QInf + linForm (natToVec 14 l) + constFun c := by
  have hq_eq : rk2Closure (ambientSubspace (polyMulF2 7)) = certQstarSpace cert_self_7_7_none :=
    (congrArg rk2Closure mul7_ambient_eq.symm).trans
      (rk2Closure_eq_qstar_of_tier1Cert16 cert_self_7_7_none cert_self_7_7_none_ok.1)
  rw [hq_eq] at hu
  change u ∈ affineSubspace 14 ⊔ Submodule.span (ZMod 2)
    (Set.range fun j : Fin (certQstarP cert_self_7_7_none).length =>
      quadFunOfAlt (natToAltMat 14 (certQstarP cert_self_7_7_none)[j.val])) at hu
  rcases Submodule.mem_sup.mp hu with ⟨aff, haff, q, hq, rfl⟩
  have hqP : certQstarP cert_self_7_7_none =
      [wedgePacked 14 128 1, wedgePacked 14 8192 64, wedgePacked 14 16256 127] := by
    decide +kernel
  have hq_span : q ∈ Submodule.span (ZMod 2) ({mul7Q0, mul7Q1, mul7QInf} : Set (F2Fun 14)) ⊔ affineSubspace 14 := by
    have hle : Submodule.span (ZMod 2) (Set.range fun j : Fin (certQstarP cert_self_7_7_none).length =>
        quadFunOfAlt (natToAltMat 14 (certQstarP cert_self_7_7_none)[j.val])) ≤
        Submodule.span (ZMod 2) ({mul7Q0, mul7Q1, mul7QInf} : Set (F2Fun 14)) ⊔ affineSubspace 14 := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      have hquad_eq : ∀ (a b : ℕ) (ha : a < 2 ^ 14) (hb : b < 2 ^ 14),
          quadFunOfAlt (natToAltMat 14 (wedgePacked 14 a b)) +
            linForm (natToVec 14 b) * linForm (natToVec 14 a) ∈ affineSubspace 14 := by
        intro a b ha hb
        have hlm : linForm (natToVec 14 b) * linForm (natToVec 14 a) ∈ polySubspace 14 2 := by
          have h1 : linForm (natToVec 14 b) ∈ polySubspace 14 1 := by
            rw [polySubspace_one_eq_affineSubspace]; exact linForm_mem_affineSubspace _
          have h2 : linForm (natToVec 14 a) ∈ polySubspace 14 1 := by
            rw [polySubspace_one_eq_affineSubspace]; exact linForm_mem_affineSubspace _
          exact polySubspace_mul_mem h1 h2
        obtain ⟨af, haf, heq⟩ := eq_quadFunOfAlt_add_affine hlm
        rw [altMat_linForm_mul_linForm] at heq
        have hw : natToAltMat 14 (wedgePacked 14 a b) = wedgeMat (natToVec 14 b) (natToVec 14 a) := by
          rw [natToAltMat_wedgePacked (by decide) ha hb]
          ext i j; simp [wedgeMat]; ring
        rw [hw, heq, ← add_assoc, f2fun_add_self, zero_add]
        exact haf
      have hj_lt : j.val < 3 := by
        have := j.isLt; simp only [hqP, List.length_cons, List.length_nil] at this; exact this
      interval_cases hjv : j.val
      · have hval : (certQstarP cert_self_7_7_none)[j.val] = wedgePacked 14 128 1 := by
          simp [hqP, hjv]
        dsimp only; rw [hval]
        have hdiff := hquad_eq 128 1 (by decide) (by decide)
        have hq0 : quadFunOfAlt (natToAltMat 14 (wedgePacked 14 128 1)) =
            mul7Q0 + (quadFunOfAlt (natToAltMat 14 (wedgePacked 14 128 1)) + mul7Q0) := by
          rw [add_comm (quadFunOfAlt _), ← add_assoc, f2fun_add_self, zero_add]
        rw [hq0]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span (by simp)))
          (Submodule.mem_sup_right hdiff)
      · have hval : (certQstarP cert_self_7_7_none)[j.val] = wedgePacked 14 8192 64 := by
          simp [hqP, hjv]
        dsimp only; rw [hval]
        have hdiff := hquad_eq 8192 64 (by decide) (by decide)
        have hqi : quadFunOfAlt (natToAltMat 14 (wedgePacked 14 8192 64)) =
            mul7QInf + (quadFunOfAlt (natToAltMat 14 (wedgePacked 14 8192 64)) + mul7QInf) := by
          rw [add_comm (quadFunOfAlt _), ← add_assoc, f2fun_add_self, zero_add]
        rw [hqi]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span (by simp)))
          (Submodule.mem_sup_right hdiff)
      · have hval : (certQstarP cert_self_7_7_none)[j.val] = wedgePacked 14 16256 127 := by
          simp [hqP, hjv]
        dsimp only; rw [hval]
        have hdiff := hquad_eq 16256 127 (by decide) (by decide)
        have hq1 : quadFunOfAlt (natToAltMat 14 (wedgePacked 14 16256 127)) =
            mul7Q1 + (quadFunOfAlt (natToAltMat 14 (wedgePacked 14 16256 127)) + mul7Q1) := by
          rw [add_comm (quadFunOfAlt _), ← add_assoc, f2fun_add_self, zero_add]
        rw [hq1]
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
  calc aff + (a0 • mul7Q0 + (a1 • mul7Q1 + a2 • mul7QInf) + aff2)
      = a0 • mul7Q0 + a1 • mul7Q1 + a2 • mul7QInf + (aff + aff2) := by ring
    _ = a0 • mul7Q0 + a1 • mul7Q1 + a2 • mul7QInf + (constFun c + linForm w) := by rw [haff_eq]
    _ = a0 • mul7Q0 + a1 • mul7Q1 + a2 • mul7QInf + linForm w + constFun c := by ring

/-! ## Section 3: Drop-by-1 Absorption & Sealing Helpers + 64-Case Dispatch -/

private abbrev DropTarget (u v : F2Fun 14) : Prop :=
  ∃ (d' : ℕ) (φ : (Fin d' → Bool) → (Fin 14 → Bool)),
    IsAffineMap φ ∧
    pullbackLin φ (u * v) ∈ rk2Closure (ambientSubspace (fun y => polyMulF2 7 (φ y))) ∧
    OneSlackSealed (ambientSubspace (fun y => polyMulF2 7 (φ y)))

private theorem drop_of_swap {u v : F2Fun 14} (h : DropTarget v u) : DropTarget u v := by
  unfold DropTarget at h ⊢
  simpa [mul_comm] using h

private theorem drop_of_shear {u v : F2Fun 14}
    (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2 7)))
    (h : DropTarget (u + v) v) : DropTarget u v := by
  obtain ⟨d', φ, hφ, hAbs, hSeal⟩ := h
  refine ⟨d', φ, hφ, ?_, hSeal⟩
  have heq : u * v = (u + v) * v + v := by
    rw [add_mul, f2fun_mul_self, add_assoc, f2fun_add_self, add_zero]
  rw [heq, map_add]
  have hv' : pullbackLin φ v ∈ rk2Closure (ambientSubspace (fun y => polyMulF2 7 (φ y))) :=
    pullbackLin_rk2Closure_le hφ (pullbackLin_ambientSubspace_le hφ (polyMulF2 7)) ⟨v, hv, rfl⟩
  exact Submodule.add_mem _ hAbs hv'

private theorem drop_of_symGen (g : SymGen) {u v : F2Fun 14}
    (h : DropTarget (pullbackLin (mulSymGen 7 7 g) u) (pullbackLin (mulSymGen 7 7 g) v)) :
    DropTarget u v := by
  obtain ⟨d', φ', hφ', hAbs, hSeal⟩ := h
  let φ : (Fin d' → Bool) → (Fin 14 → Bool) := fun y => mulSymGen 7 7 g (φ' y)
  have hφ : IsAffineMap φ := isAffineMap_comp hφ' (mulSymGen_isAffineMap 7 7 g)
  have hA : ambientSubspace (fun y => polyMulF2 7 (φ y)) =
      ambientSubspace (fun y => polyMulF2 7 (φ' y)) := by
    have h1 := sup_map_pullbackLin_ambientSubspace hφ' (fun x => polyMulF2Asym 7 7 (mulSymGen 7 7 g x))
    have h2 := map_pullbackLin_ambientSubspace_of_leftInv (mulSymGen_isAffineMap 7 7 g)
      (mulSymGen_isAffineMap 7 7 g) (mulSymGen_invol checkPascalValid_7_7 g) (polyMulF2Asym 7 7)
    have h3 := sup_map_pullbackLin_ambientSubspace hφ' (polyMulF2Asym 7 7)
    change ambientSubspace (fun y => polyMulF2Asym 7 7 (mulSymGen 7 7 g (φ' y))) =
      ambientSubspace (fun y => polyMulF2Asym 7 7 (φ' y))
    rw [← h1, ← h2, mulSymGen_ambientSubspace checkPascalValid_7_7 g, h3]
  refine ⟨d', φ, hφ, ?_, hA.symm ▸ hSeal⟩
  rw [hA]
  exact hAbs

private theorem drop_of_linear_factor {h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ 14) (c : ZMod 2)
    (v : F2Fun 14) :
    DropTarget (linForm (natToVec 14 h) + constFun c) v := by
  let γ : Bool := z2ToBool c
  refine ⟨13, hypEmbed 14 h γ, hypEmbed_isAffineMap hpos hlt γ, ?_, mul7_plane_sealed hpos hlt γ⟩
  rw [pullbackLin_mul]
  have hu0 : pullbackLin (hypEmbed 14 h γ) (linForm (natToVec 14 h) + constFun c) = 0 := by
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
    (embed : (Fin (na + nb) → Bool) → (Fin 14 → Bool))
    (hEmbAff : IsAffineMap embed)
    (hEmbAmb : ambientSubspace (fun y => polyMulF2 7 (embed y)) = ambientSubspace (polyMulF2Asym na nb))
    {u v : F2Fun 14} (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2 7)))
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
    have hv' : pullbackLin embed v ∈ rk2Closure (ambientSubspace (fun y => polyMulF2 7 (embed y))) :=
      pullbackLin_rk2Closure_le hEmbAff (pullbackLin_ambientSubspace_le hEmbAff (polyMulF2 7)) ⟨v, hv, rfl⟩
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
    let φ : (Fin (na + nb - 1) → Bool) → (Fin 14 → Bool) := fun y => embed (hypEmbed (na + nb) h' γ y)
    have hφ : IsAffineMap φ := isAffineMap_comp (hypEmbed_isAffineMap hpos hh'lt γ) hEmbAff
    have hA : ambientSubspace (fun y => polyMulF2 7 (φ y)) =
        ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h' γ y)) := by
      rw [← sup_map_pullbackLin_ambientSubspace (hypEmbed_isAffineMap hpos hh'lt γ) (fun z => polyMulF2 7 (embed z)),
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

private theorem drop_of_q0_factor {l : ℕ} (hl : l < 2 ^ 14) (c : ZMod 2)
    {v : F2Fun 14} (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2 7))) :
    DropTarget (mul7Q0 + linForm (natToVec 14 l) + constFun c) v := by
  have hcov := List.all_eq_true.mp mul7_q12_covered l (List.mem_range.mpr hl)
  simp only [Bool.or_eq_true] at hcov
  rcases hcov with ((h | h) | h) | h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul7A0_q0 l c false
    exact drop_of_embed_step checkPascalValid_6_7 allM67Reps allM67Reps_sealed
      cert_self_6_7_none_sealed (embedMul7A0 false) (embedMul7A0_isAffineMap false)
      (ambientSubspace_embedMul7A0 false) hv (projMul7A0_lt l false) c' hc' h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul7A0_q0 l c true
    exact drop_of_embed_step checkPascalValid_6_7 allM67Reps allM67Reps_sealed
      cert_self_6_7_none_sealed (embedMul7A0 true) (embedMul7A0_isAffineMap true)
      (ambientSubspace_embedMul7A0 true) hv (projMul7A0_lt l true) c' hc' h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul7B0_q0 l c false
    exact drop_of_embed_step checkPascalValid_6_7 allM67Reps allM67Reps_sealed
      cert_self_6_7_none_sealed (embedMul7B0 false) (embedMul7B0_isAffineMap false)
      (ambientSubspace_embedMul7B0 false) hv (projMul7B0_lt l false) c' hc' h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul7B0_q0 l c true
    exact drop_of_embed_step checkPascalValid_6_7 allM67Reps allM67Reps_sealed
      cert_self_6_7_none_sealed (embedMul7B0 true) (embedMul7B0_isAffineMap true)
      (ambientSubspace_embedMul7B0 true) hv (projMul7B0_lt l true) c' hc' h

private theorem drop_of_q0inf_factor (l : ℕ) (c : ZMod 2)
    {v : F2Fun 14} (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2 7))) :
    DropTarget (mul7Q0 + mul7QInf + linForm (natToVec 14 l) + constFun c) v := by
  obtain ⟨c', hc'⟩ := pullbackLin_embedMul7K1_q0inf l c false false
  have hlt := projMul7K1_lt l false false
  have hcov : ((orbitMask 6 6 allM6Reps) ||| 1).testBit (projMul7K1 l false false) = true := by
    rw [mul6_all_planes_covered, Nat.testBit_or, Bool.or_eq_true]
    by_cases h0 : projMul7K1 l false false = 0
    · right; rw [h0]; decide
    · left; exact testBit_two_pow_sub_two (by omega) (by omega)
  exact drop_of_embed_step checkPascalValid_6_6 allM6Reps allM6Reps_sealed
    cert_self_6_6_none_sealed (embedMul7K1 false false) (embedMul7K1_isAffineMap false false)
    (ambientSubspace_embedMul7K1 false false) hv hlt c' hc' hcov

private theorem drop_of_weight1 {a0 a1 a2 c : ZMod 2} {l : ℕ} (hl : l < 2 ^ 14)
    (hw : (a0 = 1 ∧ a1 = 0 ∧ a2 = 0) ∨ (a0 = 0 ∧ a1 = 1 ∧ a2 = 0) ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 1))
    {v : F2Fun 14} (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2 7))) :
    DropTarget (a0 • mul7Q0 + a1 • mul7Q1 + a2 • mul7QInf + linForm (natToVec 14 l) + constFun c) v := by
  have hv_sym : ∀ g : SymGen, pullbackLin (mulSymGen 7 7 g) v ∈ rk2Closure (ambientSubspace (polyMulF2 7)) := by
    intro g
    have hle : Submodule.map (pullbackLin (mulSymGen 7 7 g)) (ambientSubspace (polyMulF2 7)) ≤
        ambientSubspace (polyMulF2 7) := le_of_eq (mulSymGen_ambientSubspace checkPascalValid_7_7 g)
    exact pullbackLin_rk2Closure_le (mulSymGen_isAffineMap 7 7 g) hle ⟨v, hv, rfl⟩
  rcases hw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simpa using drop_of_q0_factor hl c hv
  · apply drop_of_symGen .P
    have hpull : pullbackLin (mulSymGen 7 7 .P)
        ((0 : ZMod 2) • mul7Q0 + (1 : ZMod 2) • mul7Q1 + (0 : ZMod 2) • mul7QInf + linForm (natToVec 14 l) + constFun c) =
        mul7Q0 + linForm (natToVec 14 (symActGen 7 7 .P l)) + constFun c := by
      simp only [zero_smul, one_smul, zero_add, add_zero, map_add, mulSymGen, pullbackLin_mulSymP_mul7Q1]
      have hlin : pullbackLin (mulSymP 7 7) (linForm (natToVec 14 l)) =
          linForm (natToVec 14 (symActGen 7 7 .P l)) := by
        funext x; exact mulSymGen_linForm 7 7 .P l x
      rw [hlin]; rfl
    rw [hpull]
    exact drop_of_q0_factor (symActGen_lt 7 7 .P hl) c (hv_sym .P)
  · apply drop_of_symGen .R
    have hpull : pullbackLin (mulSymGen 7 7 .R)
        ((0 : ZMod 2) • mul7Q0 + (0 : ZMod 2) • mul7Q1 + (1 : ZMod 2) • mul7QInf + linForm (natToVec 14 l) + constFun c) =
        mul7Q0 + linForm (natToVec 14 (symActGen 7 7 .R l)) + constFun c := by
      simp only [zero_smul, one_smul, zero_add, add_zero, map_add, mulSymGen, pullbackLin_mulSymR_mul7QInf]
      have hlin : pullbackLin (mulSymR 7 7) (linForm (natToVec 14 l)) =
          linForm (natToVec 14 (symActGen 7 7 .R l)) := by
        funext x; exact mulSymGen_linForm 7 7 .R l x
      rw [hlin]; rfl
    rw [hpull]
    exact drop_of_q0_factor (symActGen_lt 7 7 .R hl) c (hv_sym .R)

private theorem drop_of_weight2 {a0 a1 a2 c : ZMod 2} {l : ℕ}
    (hw : (a0 = 1 ∧ a1 = 0 ∧ a2 = 1) ∨ (a0 = 0 ∧ a1 = 1 ∧ a2 = 1) ∨ (a0 = 1 ∧ a1 = 1 ∧ a2 = 0))
    {v : F2Fun 14} (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2 7))) :
    DropTarget (a0 • mul7Q0 + a1 • mul7Q1 + a2 • mul7QInf + linForm (natToVec 14 l) + constFun c) v := by
  have hv_sym : ∀ g : SymGen, pullbackLin (mulSymGen 7 7 g) v ∈ rk2Closure (ambientSubspace (polyMulF2 7)) := by
    intro g
    have hle : Submodule.map (pullbackLin (mulSymGen 7 7 g)) (ambientSubspace (polyMulF2 7)) ≤
        ambientSubspace (polyMulF2 7) := le_of_eq (mulSymGen_ambientSubspace checkPascalValid_7_7 g)
    exact pullbackLin_rk2Closure_le (mulSymGen_isAffineMap 7 7 g) hle ⟨v, hv, rfl⟩
  rcases hw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simpa using drop_of_q0inf_factor l c hv
  · apply drop_of_symGen .P
    have hpull : pullbackLin (mulSymGen 7 7 .P)
        ((0 : ZMod 2) • mul7Q0 + (1 : ZMod 2) • mul7Q1 + (1 : ZMod 2) • mul7QInf + linForm (natToVec 14 l) + constFun c) =
        mul7Q0 + mul7QInf + linForm (natToVec 14 (symActGen 7 7 .P l)) + constFun c := by
      simp only [zero_smul, one_smul, zero_add, map_add, mulSymGen, pullbackLin_mulSymP_mul7Q1, pullbackLin_mulSymP_mul7QInf]
      have hlin : pullbackLin (mulSymP 7 7) (linForm (natToVec 14 l)) =
          linForm (natToVec 14 (symActGen 7 7 .P l)) := by
        funext x; exact mulSymGen_linForm 7 7 .P l x
      rw [hlin]; rfl
    rw [hpull]
    exact drop_of_q0inf_factor (symActGen 7 7 .P l) c (hv_sym .P)
  · apply drop_of_symGen .R
    apply drop_of_symGen .P
    have hpull : pullbackLin (mulSymGen 7 7 .P) (pullbackLin (mulSymGen 7 7 .R)
        ((1 : ZMod 2) • mul7Q0 + (1 : ZMod 2) • mul7Q1 + (0 : ZMod 2) • mul7QInf + linForm (natToVec 14 l) + constFun c)) =
        mul7Q0 + mul7QInf + linForm (natToVec 14 (symActGen 7 7 .P (symActGen 7 7 .R l))) + constFun c := by
      simp only [zero_smul, one_smul, add_zero, map_add, mulSymGen,
        pullbackLin_mulSymR_mul7Q0, pullbackLin_mulSymR_mul7Q1,
        pullbackLin_mulSymP_mul7QInf, pullbackLin_mulSymP_mul7Q1]
      have hlin : pullbackLin (mulSymP 7 7) (pullbackLin (mulSymR 7 7) (linForm (natToVec 14 l))) =
          linForm (natToVec 14 (symActGen 7 7 .P (symActGen 7 7 .R l))) := by
        funext x
        change linForm (natToVec (7 + 7) l) (mulSymGen 7 7 .R (mulSymGen 7 7 .P x)) = _
        rw [mulSymGen_linForm 7 7 .R l, mulSymGen_linForm 7 7 .P]
      rw [hlin, add_comm mul7QInf mul7Q0]
      rfl
    rw [hpull]
    have hvRP : pullbackLin (mulSymGen 7 7 .P) (pullbackLin (mulSymGen 7 7 .R) v) ∈
        rk2Closure (ambientSubspace (polyMulF2 7)) := by
      have hle : Submodule.map (pullbackLin (mulSymGen 7 7 .P)) (ambientSubspace (polyMulF2 7)) ≤
          ambientSubspace (polyMulF2 7) := le_of_eq (mulSymGen_ambientSubspace checkPascalValid_7_7 .P)
      exact pullbackLin_rk2Closure_le (mulSymGen_isAffineMap 7 7 .P) hle ⟨_, hv_sym .R, rfl⟩
    exact drop_of_q0inf_factor (symActGen 7 7 .P (symActGen 7 7 .R l)) c hvRP

private theorem mul7_hDrop :
    ∀ u ∈ rk2Closure (ambientSubspace (polyMulF2 7)),
    ∀ v ∈ rk2Closure (ambientSubspace (polyMulF2 7)),
      u * v ∉ ambientSubspace (polyMulF2 7) → DropTarget u v := by
  intro u hu v hv huv_notA
  have hrk2_le_A : rk2Closure (ambientSubspace (polyMulF2 7)) ≤ ambientSubspace (polyMulF2 7) := by
    apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨hfA, _⟩; exact hfA
  obtain ⟨a0, a1, a2, cu, lu, hlu, rfl⟩ := mul7_rk2Closure_decomp hu
  obtain ⟨b0, b1, b2, cv, lv, hlv, rfl⟩ := mul7_rk2Closure_decomp hv
  have hconst_absurd : ∀ (c : ZMod 2) (w : F2Fun 14),
      w ∈ rk2Closure (ambientSubspace (polyMulF2 7)) →
      constFun c * w ∈ ambientSubspace (polyMulF2 7) := by
    intro c w hw
    have heq : constFun c * w = c • w := by funext x; simp [constFun]
    rw [heq]; exact Submodule.smul_mem _ c (hrk2_le_A hw)
  have hlin_kill : ∀ (c : ZMod 2) (l : ℕ) (hl : l < 2 ^ 14) (w : F2Fun 14),
      w ∈ rk2Closure (ambientSubspace (polyMulF2 7)) →
      (linForm (natToVec 14 l) + constFun c) * w ∉ ambientSubspace (polyMulF2 7) →
      DropTarget (linForm (natToVec 14 l) + constFun c) w := by
    intro c l hl w hw hnot
    by_cases hl0 : l = 0
    · exfalso; subst hl0
      rw [natToVec_zero, linForm_zero, zero_add] at hnot
      exact hnot (hconst_absurd c w hw)
    · exact drop_of_linear_factor (by omega) hl c w
  have hsame_kill : a0 = b0 → a1 = b1 → a2 = b2 →
      DropTarget (a0 • mul7Q0 + a1 • mul7Q1 + a2 • mul7QInf + linForm (natToVec 14 lu) + constFun cu)
        (b0 • mul7Q0 + b1 • mul7Q1 + b2 • mul7QInf + linForm (natToVec 14 lv) + constFun cv) := by
    intro h0 h1 h2; subst h0; subst h1; subst h2
    apply drop_of_shear hv
    have hsum : (a0 • mul7Q0 + a1 • mul7Q1 + a2 • mul7QInf + linForm (natToVec 14 lu) + constFun cu) +
        (a0 • mul7Q0 + a1 • mul7Q1 + a2 • mul7QInf + linForm (natToVec 14 lv) + constFun cv) =
        linForm (natToVec 14 (lu ^^^ lv)) + constFun (cu + cv) := by
      have hq : ∀ f : F2Fun 14, f + f = 0 := f2fun_add_self
      have hlin : linForm (natToVec 14 lu) + linForm (natToVec 14 lv) = linForm (natToVec 14 (lu ^^^ lv)) := by
        rw [natToVec_xor]; funext x; simp [linForm, add_mul, Finset.sum_add_distrib]
      have hcon : constFun (d := 14) cu + constFun cv = constFun (cu + cv) := rfl
      calc _ = ((a0 • mul7Q0 + a1 • mul7Q1 + a2 • mul7QInf) + (a0 • mul7Q0 + a1 • mul7Q1 + a2 • mul7QInf)) +
               (linForm (natToVec 14 lu) + linForm (natToVec 14 lv)) + (constFun cu + constFun cv) := by ring
        _ = 0 + linForm (natToVec 14 (lu ^^^ lv)) + constFun (cu + cv) := by rw [hq, hlin, hcon]
        _ = _ := by rw [zero_add]
    rw [hsum]
    apply hlin_kill (cu + cv) (lu ^^^ lv) (Nat.xor_lt_two_pow hlu hlv) _ hv
    intro hmem
    apply huv_notA
    have hshear : ∀ a b : F2Fun 14, a * b = (a + b) * b + b := fun a b => by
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
    exact drop_of_weight2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hv
  · -- (1,0,0): weight 1
    exact drop_of_weight1 hlu (Or.inl ⟨rfl, rfl, rfl⟩) hv
  · -- (1,0,1): weight 2
    exact drop_of_weight2 (Or.inl ⟨rfl, rfl, rfl⟩) hv
  · -- (1,1,0): weight 2
    exact drop_of_weight2 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hv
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
    · exact drop_of_swap (drop_of_weight2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hu)
    · exact drop_of_swap (drop_of_weight1 hlv (Or.inl ⟨rfl, rfl, rfl⟩) hu)
    · exact drop_of_swap (drop_of_weight2 (Or.inl ⟨rfl, rfl, rfl⟩) hu)
    · exact drop_of_swap (drop_of_weight2 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hu)
    · exact hsame_kill rfl rfl rfl

/-! ## Section 4: Unconditional Lower-Bound Theorems (`16 ≤ MC(Mul_7) ≤ 22` & `16 ≤ C_{B₂}^{nl}(Mul_7)`) -/

/-- **Unconditional Lower Bound (`polyMulF2_7_mc_ge_16`):**
Every unrestricted `MCCircuit 14 13` computing `polyMulF2 7 : 𝔽₂¹⁴ → 𝔽₂¹³` requires at least
**`16` `AND` gates** (strictly beating the `2n = 14` input bit-width and `1-slack = 15` floor). -/
theorem polyMulF2_7_mc_ge_16 :
    ∀ C : MCCircuit 14 13, (∀ x, C.eval x = polyMulF2 7 x) → 16 ≤ C.mcSize := by
  intro C hC
  have hSelf := cert_self_7_7_none_sealed
  exact mc_ge_of_homomorphism_drop_by_one (polyMulF2 7) hSelf.2.1 hSelf.2.2.1 mul7_finrank mul7_hDrop C hC

/-- **Full-`B₂` Nonlinear-Gate Lower Bound (`polyMulF2_7_b2_nonlinear_ge_16`):**
Every unrestricted `B2Circuit 14 13` over the full 16-gate binary basis `B₂` computing `polyMulF2 7`
requires at least **`16` nonlinear gates**. -/
theorem polyMulF2_7_b2_nonlinear_ge_16 :
    ∀ C : B2Circuit 14 13, (∀ x, C.eval x = polyMulF2 7 x) → 16 ≤ C.nonlinearGateCount := by
  intro C hC
  have hSelf := cert_self_7_7_none_sealed
  exact b2_nonlinear_ge_of_homomorphism_drop_by_one (polyMulF2 7) hSelf.2.1 hSelf.2.2.1 mul7_finrank mul7_hDrop C hC

/-- **Explicit 22-`AND` Upper Bound (`polyMulF2_7_mc_le_22`):**
Re-exported alongside the unconditional `16` lower bound, bracketing `16 ≤ MC(Mul_7) ≤ 22`. -/
theorem polyMulF2_7_mc_le_22 :
    ∃ C : MCCircuit 14 13, C.mcSize ≤ 22 ∧ ∀ x, C.eval x = polyMulF2 7 x :=
  MulMCFiniteLadder.Mul7.Core.polyMulF2_7_mc_le_22

end MulMCFiniteLadder.Mul7.Floor
