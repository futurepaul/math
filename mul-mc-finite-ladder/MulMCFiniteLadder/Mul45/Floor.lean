module

public import MulMCFiniteLadder.Mul6.Core
public import MulMCFiniteLadder.Mul56.Core
public import MulMCFiniteLadder.Mul56.Shard0
public import MulMCFiniteLadder.Mul56.Shard1
public import MulMCFiniteLadder.Mul56.Shard2
public import MulMCFiniteLadder.Mul56.Shard3
public import MulMCFiniteLadder.Mul56.Shard4
public import MulMCFiniteLadder.Mul56.Shard5
public import MulMCFiniteLadder.Mul56.Shard6
public import MulMCFiniteLadder.Mul56.Shard7
public import MulMCFiniteLadder.Mul45.Core
public import MulMCFiniteLadder.Mul45.Shard0
public import MulMCFiniteLadder.Mul45.Shard1
public import MulMCFiniteLadder.Mul45.Shard2
public import MulMCFiniteLadder.Mul45.Shard3
public import MulMCFiniteLadder.Mul45.Shard4
public import MulMCFiniteLadder.Mul45.Shard5
public import MulMCFiniteLadder.Mul45.Shard6
public import MulMCFiniteLadder.Mul45.Shard7
public import MulMCFiniteLadder.Mul45.Shard8
public import MulMCFiniteLadder.Mul45.Shard9
public import MulMCFiniteLadder.Mul45.Shard10
public import MulMCFiniteLadder.Mul45.Shard11
public import MulMCFiniteLadder.Mul45.Shard12
public import MulMCFiniteLadder.Mul45.Shard13

/-!
# Wave 43-Mac — Unconditional Bounds `11 ≤ MC(Mul_{4,5} : 𝔽₂⁹ → 𝔽₂⁸) ≤ 12` & Full-`B₂` Transfer `11 ≤ C_{B₂}^{nl}(Mul_{4,5})`

Completes the pure-kernel Lean 4 multiplicative complexity finite ladder
`Mul_2, Mul_3, Mul_4, Mul_{4,5}, Mul_5, Mul_{5,6}, Mul_6, Mul_7` by assembling:

* **All `103` `Mul_{4,5}` hyperplane orbit representatives** (`19` reused read-only from
  `Mul56.Shard0..7` + `52` new Tier-1 in `Mul45.Shard0..1` + `32` new Tier-2
  per-profile in `Mul45.Shard2..6`), covering all `511 / 511` non-zero hyperplanes
  of `𝔽₂⁹`;
* **Q-Orb 1&2 (`Mul_4` & `Mul_{3,5}`):** `21` `Mul_4` hyperplane orbits (`3` T1 + `10` T2 +
  `8` T3 `l₁`-refined) + self-cert `(4, 4)` via `embedMul45B0`, together with `5` `Mul_{3,5}`
  hyperplane orbits (`2` T2 + `3` T4-ANF) + self-cert `(3, 5)` via `embedMul45A0`, achieving
  `bad_q0 = 0 / 512`;
* **Q-Orb 3 (Cross-Mixed Symplectic Lagrangians `Lag 12..14` of `Sp_4(𝔽₂)`):** `Lag 12`
  self-cert (`d = 7` Tier-1) + `24` `Lag 12` codim-3 slices (`d = 6`) + `3` `Lag 13` slices +
  `2` `Lag 14` slices (`480 / 512` single-factor covered, `32` bad), achieving
  **`0 / 262,144` 3-factor survivors** across all distinct Weight-2 pairs `(u, v)`.

Applying Theorem 33.1 (`mc_ge_of_homomorphism_drop_by_one` and
`b2_nonlinear_ge_of_homomorphism_drop_by_one`) yields the unconditional, pure-kernel lower bounds:

* `polyMulF2Asym_4_5_mc_ge_11` : `∀ C : MCCircuit 9 8, (∀ x, C.eval x = polyMulF2Asym 4 5 x) → 11 ≤ C.mcSize`
* `polyMulF2Asym_4_5_b2_nonlinear_ge_11` : `∀ C : B2Circuit 9 8, (∀ x, C.eval x = polyMulF2Asym 4 5 x) → 11 ≤ C.nonlinearGateCount`
* `polyMulF2Asym_4_5_mc_le_12` : `∃ C : MCCircuit 9 8, C.mcSize ≤ 12 ∧ ∀ x, C.eval x = polyMulF2Asym 4 5 x`
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace MulMCFiniteLadder.Mul45.Floor

open scoped BigOperators Matrix
open MulMCFiniteLadder
open MulMCFiniteLadder.Foundation
open MulMCFiniteLadder.Mul6.Core
open MulMCFiniteLadder.Mul56.Core
open MulMCFiniteLadder.Mul56.Shard0
open MulMCFiniteLadder.Mul56.Shard1
open MulMCFiniteLadder.Mul56.Shard2
open MulMCFiniteLadder.Mul56.Shard3
open MulMCFiniteLadder.Mul56.Shard4
open MulMCFiniteLadder.Mul56.Shard5
open MulMCFiniteLadder.Mul56.Shard6
open MulMCFiniteLadder.Mul56.Shard7
open MulMCFiniteLadder.Mul45.Core
open MulMCFiniteLadder.Mul45.Shard0
open MulMCFiniteLadder.Mul45.Shard1
open MulMCFiniteLadder.Mul45.Shard2
open MulMCFiniteLadder.Mul45.Shard3
open MulMCFiniteLadder.Mul45.Shard4
open MulMCFiniteLadder.Mul45.Shard5
open MulMCFiniteLadder.Mul45.Shard6
open MulMCFiniteLadder.Mul45.Shard7
open MulMCFiniteLadder.Mul45.Shard8
open MulMCFiniteLadder.Mul45.Shard9
open MulMCFiniteLadder.Mul45.Shard10
open MulMCFiniteLadder.Mul45.Shard11
open MulMCFiniteLadder.Mul45.Shard12
open MulMCFiniteLadder.Mul45.Shard13

/-! ## Section 1: Shard Aggregation & Pure-Kernel Coverage Verification -/

def allM45Reps_45 : List Nat :=
  m45Reps_0 ++ m45Reps_1 ++ m45Reps_2 ++ m45Reps_3 ++
  m45Reps_4 ++ m45Reps_5 ++ m45Reps_6 ++ m45Reps_7 ++
  m45ExtraReps_0 ++ m45ExtraReps_1 ++ m45ExtraReps_2 ++ m45ExtraReps_3 ++
  m45ExtraReps_4 ++ m45ExtraReps_5 ++ m45ExtraReps_6

def allM4Reps_45 : List Nat :=
  m4Reps_0 ++ m4Reps_7 ++ m4Reps_8

def allM35Reps_45 : List Nat :=
  m35Reps_7 ++ m35Reps_9

def allLag12Reps : List Nat :=
  lag12Reps_10 ++ lag12Reps_11 ++ lag12Reps_12 ++ lag12Reps_13

def allLag13Reps : List Nat :=
  lag13Reps_13

def allLag14Reps : List Nat :=
  lag14Reps_13

private theorem allM45Reps_45_sealed : ∀ h0 ∈ allM45Reps_45, 0 < h0 ∧ h0 < 2 ^ (4 + 5) ∧
    ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym 4 5 (hypEmbed (4 + 5) h0 γ y))) := by
  intro h0 hh0
  simp only [allM45Reps_45, List.mem_append] at hh0
  rcases hh0 with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact m45Reps_0_sealed h0 h
  · exact m45Reps_1_sealed h0 h
  · exact m45Reps_2_sealed h0 h
  · exact m45Reps_3_sealed h0 h
  · exact m45Reps_4_sealed h0 h
  · exact m45Reps_5_sealed h0 h
  · exact m45Reps_6_sealed h0 h
  · exact m45Reps_7_sealed h0 h
  · exact m45ExtraReps_0_sealed h0 h
  · exact m45ExtraReps_1_sealed h0 h
  · exact m45ExtraReps_2_sealed h0 h
  · exact m45ExtraReps_3_sealed h0 h
  · exact m45ExtraReps_4_sealed h0 h
  · exact m45ExtraReps_5_sealed h0 h
  · exact m45ExtraReps_6_sealed h0 h

private theorem allM4Reps_45_sealed : ∀ h0 ∈ allM4Reps_45, 0 < h0 ∧ h0 < 2 ^ (4 + 4) ∧
    ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym 4 4 (hypEmbed (4 + 4) h0 γ y))) := by
  intro h0 hh0
  simp only [allM4Reps_45, List.mem_append] at hh0
  rcases hh0 with (h | h) | h
  · exact m4Reps_0_sealed h0 h
  · exact m4Reps_7_sealed h0 h
  · exact m4Reps_8_sealed h0 h

private theorem allM35Reps_45_sealed : ∀ h0 ∈ allM35Reps_45, 0 < h0 ∧ h0 < 2 ^ (3 + 5) ∧
    ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym 3 5 (hypEmbed (3 + 5) h0 γ y))) := by
  intro h0 hh0
  simp only [allM35Reps_45, List.mem_append] at hh0
  rcases hh0 with h | h
  · exact m35Reps_7_sealed h0 h
  · exact m35Reps_9_sealed h0 h

private theorem allLag12Reps_sealed : ∀ h3 ∈ allLag12Reps, 0 < h3 ∧ h3 < 2 ^ 7 ∧
    ∀ c1 c2 γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym 4 5 (embedMul45Lag ⟨0, by omega⟩ c1 c2 (hypEmbed 7 h3 γ y)))) := by
  intro h3 hh3
  simp only [allLag12Reps, List.mem_append] at hh3
  rcases hh3 with ((h | h) | h) | h
  · exact lag12Reps_10_sealed h3 h
  · exact lag12Reps_11_sealed h3 h
  · exact lag12Reps_12_sealed h3 h
  · exact lag12Reps_13_sealed h3 h

private theorem allLag13Reps_sealed : ∀ h3 ∈ allLag13Reps, 0 < h3 ∧ h3 < 2 ^ 7 ∧
    ∀ c1 c2 γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym 4 5 (embedMul45Lag ⟨1, by omega⟩ c1 c2 (hypEmbed 7 h3 γ y)))) :=
  lag13Reps_13_sealed

private theorem allLag14Reps_sealed : ∀ h3 ∈ allLag14Reps, 0 < h3 ∧ h3 < 2 ^ 7 ∧
    ∀ c1 c2 γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym 4 5 (embedMul45Lag ⟨2, by omega⟩ c1 c2 (hypEmbed 7 h3 γ y)))) :=
  lag14Reps_13_sealed

private theorem mul45_all_planes_covered :
    orbitMask 4 5 allM45Reps_45 = (1 <<< 512) - 2 := by
  decide +kernel

private theorem mul45_q12_covered :
    (let m4 := orbitMask 4 4 allM4Reps_45 ||| 1
     let m35 := orbitMask 3 5 allM35Reps_45 ||| 1
     (List.range 512).all fun l =>
       m4.testBit (projMul45B0 l false) || m4.testBit (projMul45B0 l true) ||
       m35.testBit (projMul45A0 l false) || m35.testBit (projMul45A0 l true)) = true := by
  decide +kernel

def lagCheckPair (l : ℕ) (c1 c2 : Bool) : Bool :=
  let p0 := projMul45Lag ⟨0, by omega⟩ l c1 c2
  let p1 := projMul45Lag ⟨1, by omega⟩ l c1 c2
  let p2 := projMul45Lag ⟨2, by omega⟩ l c1 c2
  (p0 == 0) || allLag12Reps.any (· == p0) || allLag13Reps.any (· == p1) || allLag14Reps.any (· == p2)

def lagOkFor (l : ℕ) : Bool :=
  lagCheckPair l false false || lagCheckPair l false true ||
  lagCheckPair l true false || lagCheckPair l true true

def ok0infMask : ℕ :=
  (List.range 512).foldl (fun acc l => if lagOkFor l then acc ||| (1 <<< l) else acc) 0

private theorem ok0infMask_sound :
    (List.range 512).all (fun l => !ok0infMask.testBit l || lagOkFor l) = true := by
  decide +kernel

private theorem mul45_q3_covered :
    (let m := ok0infMask
     (List.range 512).all fun lu =>
       m.testBit lu ||
       (List.range 512).all fun lv =>
         m.testBit (symActGen 4 5 .P lv) ||
         m.testBit (symActGen 4 5 .P (symActGen 4 5 .R (lu ^^^ lv)))) = true := by
  decide +kernel

private theorem testBit_two_pow_sub_two_45 {n h : ℕ} (hpos : 0 < h) (hlt : h < n) :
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

private theorem mul45_plane_sealed {h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ 9) (γ : Bool) :
    OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym 4 5 (hypEmbed 9 h γ y))) := by
  have hmem : (orbitMask 4 5 allM45Reps_45).testBit h = true := by
    rw [mul45_all_planes_covered]
    exact testBit_two_pow_sub_two_45 hpos (by omega)
  exact oneSlackSealed_mul_hypEmbed_of_orbitMask checkPascalValid_4_5 allM45Reps_45 allM45Reps_45_sealed hmem γ

/-! ## Section 2: `Mul_{4,5}` Ambient Properties & Explicit `rk2Closure` Characterization -/

private theorem mul45_ambient_eq :
    certAmbientSubspace cert_self_4_5_none = ambientSubspace (polyMulF2Asym 4 5) := by
  obtain ⟨_, heq⟩ := certAmbientSubspace_eq_mul_none (na := 4) (nb := 5) (by decide)
    cert_self_4_5_none
    [1, 2, 4, 8, 16, 32, 64, 128]
    [1, 2, 4, 8, 16, 32, 64, 128]
    cert_self_4_5_none_ok.1 cert_self_4_5_none_ok.2
  exact heq

private theorem mul45_finrank :
    Module.finrank (ZMod 2) (ambientSubspace (polyMulF2Asym 4 5)) = 9 + 1 + 8 := by
  rw [← mul45_ambient_eq]
  exact finrank_certAmbientSubspace_of_tier1Cert cert_self_4_5_none cert_self_4_5_none_ok.1

private theorem mul45_rk2Closure_decomp {u : F2Fun 9}
    (hu : u ∈ rk2Closure (ambientSubspace (polyMulF2Asym 4 5))) :
    ∃ (a0 a1 a2 c : ZMod 2) (l : ℕ), l < 2 ^ 9 ∧
      u = a0 • mul45Q0 + a1 • mul45Q1 + a2 • mul45QInf + linForm (natToVec 9 l) + constFun c := by
  have hq_eq : rk2Closure (ambientSubspace (polyMulF2Asym 4 5)) = certQstarSpace cert_self_4_5_none :=
    (congrArg rk2Closure mul45_ambient_eq.symm).trans
      (rk2Closure_eq_qstar_of_tier1Cert cert_self_4_5_none cert_self_4_5_none_ok.1)
  rw [hq_eq] at hu
  change u ∈ affineSubspace 9 ⊔ Submodule.span (ZMod 2)
    (Set.range fun j : Fin (certQstarP cert_self_4_5_none).length =>
      quadFunOfAlt (natToAltMat 9 (certQstarP cert_self_4_5_none)[j.val])) at hu
  rcases Submodule.mem_sup.mp hu with ⟨aff, haff, q, hq, rfl⟩
  have hqP : certQstarP cert_self_4_5_none =
      [wedgePacked 9 16 1, wedgePacked 9 496 15, wedgePacked 9 256 8] := by
    decide +kernel
  have hq_span : q ∈ Submodule.span (ZMod 2) ({mul45Q0, mul45Q1, mul45QInf} : Set (F2Fun 9)) ⊔ affineSubspace 9 := by
    have hle : Submodule.span (ZMod 2) (Set.range fun j : Fin (certQstarP cert_self_4_5_none).length =>
        quadFunOfAlt (natToAltMat 9 (certQstarP cert_self_4_5_none)[j.val])) ≤
        Submodule.span (ZMod 2) ({mul45Q0, mul45Q1, mul45QInf} : Set (F2Fun 9)) ⊔ affineSubspace 9 := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      have hquad_eq : ∀ (a b : ℕ) (ha : a < 2 ^ 9) (hb : b < 2 ^ 9),
          quadFunOfAlt (natToAltMat 9 (wedgePacked 9 a b)) +
            linForm (natToVec 9 b) * linForm (natToVec 9 a) ∈ affineSubspace 9 := by
        intro a b ha hb
        have hlm : linForm (natToVec 9 b) * linForm (natToVec 9 a) ∈ polySubspace 9 2 := by
          have h1 : linForm (natToVec 9 b) ∈ polySubspace 9 1 := by
            rw [polySubspace_one_eq_affineSubspace]; exact linForm_mem_affineSubspace _
          have h2 : linForm (natToVec 9 a) ∈ polySubspace 9 1 := by
            rw [polySubspace_one_eq_affineSubspace]; exact linForm_mem_affineSubspace _
          exact polySubspace_mul_mem h1 h2
        obtain ⟨af, haf, heq⟩ := eq_quadFunOfAlt_add_affine hlm
        rw [altMat_linForm_mul_linForm] at heq
        have hw : natToAltMat 9 (wedgePacked 9 a b) = wedgeMat (natToVec 9 b) (natToVec 9 a) := by
          rw [natToAltMat_wedgePacked (by decide) ha hb]
          ext i j; simp [wedgeMat]; ring
        rw [hw, heq, ← add_assoc, f2fun_add_self, zero_add]
        exact haf
      have hj_lt : j.val < 3 := by
        have := j.isLt; simp only [hqP, List.length_cons, List.length_nil] at this; exact this
      interval_cases hjv : j.val
      · have hval : (certQstarP cert_self_4_5_none)[j.val] = wedgePacked 9 16 1 := by
          simp [hqP, hjv]
        dsimp only; rw [hval]
        have hdiff := hquad_eq 16 1 (by decide) (by decide)
        have hq0 : quadFunOfAlt (natToAltMat 9 (wedgePacked 9 16 1)) =
            mul45Q0 + (quadFunOfAlt (natToAltMat 9 (wedgePacked 9 16 1)) + mul45Q0) := by
          rw [add_comm (quadFunOfAlt _), ← add_assoc, f2fun_add_self, zero_add]
        rw [hq0]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span (by simp)))
          (Submodule.mem_sup_right hdiff)
      · have hval : (certQstarP cert_self_4_5_none)[j.val] = wedgePacked 9 496 15 := by
          simp [hqP, hjv]
        dsimp only; rw [hval]
        have hdiff := hquad_eq 496 15 (by decide) (by decide)
        have hq1 : quadFunOfAlt (natToAltMat 9 (wedgePacked 9 496 15)) =
            mul45Q1 + (quadFunOfAlt (natToAltMat 9 (wedgePacked 9 496 15)) + mul45Q1) := by
          rw [add_comm (quadFunOfAlt _), ← add_assoc, f2fun_add_self, zero_add]
        rw [hq1]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span (by simp)))
          (Submodule.mem_sup_right hdiff)
      · have hval : (certQstarP cert_self_4_5_none)[j.val] = wedgePacked 9 256 8 := by
          simp [hqP, hjv]
        dsimp only; rw [hval]
        have hdiff := hquad_eq 256 8 (by decide) (by decide)
        have hqi : quadFunOfAlt (natToAltMat 9 (wedgePacked 9 256 8)) =
            mul45QInf + (quadFunOfAlt (natToAltMat 9 (wedgePacked 9 256 8)) + mul45QInf) := by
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
  calc aff + (a0 • mul45Q0 + (a1 • mul45Q1 + a2 • mul45QInf) + aff2)
      = a0 • mul45Q0 + a1 • mul45Q1 + a2 • mul45QInf + (aff + aff2) := by ring
    _ = a0 • mul45Q0 + a1 • mul45Q1 + a2 • mul45QInf + (constFun c + linForm w) := by rw [haff_eq]
    _ = a0 • mul45Q0 + a1 • mul45Q1 + a2 • mul45QInf + linForm w + constFun c := by ring

/-! ## Section 3: Drop-by-1 Absorption & Sealing Helpers + 3-Factor Q-Orb 3 + 64-Case Dispatch -/

private abbrev DropTarget45 (u v : F2Fun 9) : Prop :=
  ∃ (d' : ℕ) (φ : (Fin d' → Bool) → (Fin 9 → Bool)),
    IsAffineMap φ ∧
    pullbackLin φ (u * v) ∈ rk2Closure (ambientSubspace (fun y => polyMulF2Asym 4 5 (φ y))) ∧
    OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym 4 5 (φ y)))

private theorem drop45_of_swap {u v : F2Fun 9} (h : DropTarget45 v u) : DropTarget45 u v := by
  unfold DropTarget45 at h ⊢
  simpa [mul_comm] using h

private theorem drop45_of_shear {u v : F2Fun 9}
    (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2Asym 4 5)))
    (h : DropTarget45 (u + v) v) : DropTarget45 u v := by
  obtain ⟨d', φ, hφ, hAbs, hSeal⟩ := h
  refine ⟨d', φ, hφ, ?_, hSeal⟩
  have heq : u * v = (u + v) * v + v := by
    rw [add_mul, f2fun_mul_self, add_assoc, f2fun_add_self, add_zero]
  rw [heq, map_add]
  have hv' : pullbackLin φ v ∈ rk2Closure (ambientSubspace (fun y => polyMulF2Asym 4 5 (φ y))) :=
    pullbackLin_rk2Closure_le hφ (pullbackLin_ambientSubspace_le hφ (polyMulF2Asym 4 5)) ⟨v, hv, rfl⟩
  exact Submodule.add_mem _ hAbs hv'

private theorem drop45_of_symGen (g : SymGen) {u v : F2Fun 9}
    (h : DropTarget45 (pullbackLin (mulSymGen 4 5 g) u) (pullbackLin (mulSymGen 4 5 g) v)) :
    DropTarget45 u v := by
  obtain ⟨d', φ', hφ', hAbs, hSeal⟩ := h
  let φ : (Fin d' → Bool) → (Fin 9 → Bool) := fun y => mulSymGen 4 5 g (φ' y)
  have hφ : IsAffineMap φ := isAffineMap_comp hφ' (mulSymGen_isAffineMap 4 5 g)
  have hA : ambientSubspace (fun y => polyMulF2Asym 4 5 (φ y)) =
      ambientSubspace (fun y => polyMulF2Asym 4 5 (φ' y)) := by
    have h1 := sup_map_pullbackLin_ambientSubspace hφ' (fun x => polyMulF2Asym 4 5 (mulSymGen 4 5 g x))
    have h2 := map_pullbackLin_ambientSubspace_of_leftInv (mulSymGen_isAffineMap 4 5 g)
      (mulSymGen_isAffineMap 4 5 g) (mulSymGen_invol checkPascalValid_4_5 g) (polyMulF2Asym 4 5)
    have h3 := sup_map_pullbackLin_ambientSubspace hφ' (polyMulF2Asym 4 5)
    change ambientSubspace (fun y => polyMulF2Asym 4 5 (mulSymGen 4 5 g (φ' y))) =
      ambientSubspace (fun y => polyMulF2Asym 4 5 (φ' y))
    rw [← h1, ← h2, mulSymGen_ambientSubspace checkPascalValid_4_5 g, h3]
  refine ⟨d', φ, hφ, ?_, hA.symm ▸ hSeal⟩
  rw [hA]
  exact hAbs

private theorem rk2Closure_symGen_mem (g : SymGen) {w : F2Fun 9}
    (hw : w ∈ rk2Closure (ambientSubspace (polyMulF2Asym 4 5))) :
    pullbackLin (mulSymGen 4 5 g) w ∈ rk2Closure (ambientSubspace (polyMulF2Asym 4 5)) := by
  have hle : Submodule.map (pullbackLin (mulSymGen 4 5 g)) (ambientSubspace (polyMulF2Asym 4 5)) ≤
      ambientSubspace (polyMulF2Asym 4 5) := le_of_eq (mulSymGen_ambientSubspace checkPascalValid_4_5 g)
  exact pullbackLin_rk2Closure_le (mulSymGen_isAffineMap 4 5 g) hle ⟨w, hw, rfl⟩

private theorem drop45_of_linear_factor {h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ 9) (c : ZMod 2)
    (v : F2Fun 9) :
    DropTarget45 (linForm (natToVec 9 h) + constFun c) v := by
  let γ : Bool := z2ToBool c
  refine ⟨8, hypEmbed 9 h γ, hypEmbed_isAffineMap hpos hlt γ, ?_, mul45_plane_sealed hpos hlt γ⟩
  rw [pullbackLin_mul]
  have hu0 : pullbackLin (hypEmbed 9 h γ) (linForm (natToVec 9 h) + constFun c) = 0 := by
    funext y
    simp only [pullbackLin_apply, Pi.add_apply, constFun, Pi.zero_apply]
    rw [hypEmbed_linForm hpos hlt γ y, show boolToZ2 γ = c from boolToZ2_z2ToBool c,
      MulMCFiniteLadder.z2_add_self]
  rw [hu0, zero_mul]
  exact Submodule.zero_mem _

private theorem drop45_of_embed_step {na nb : ℕ}
    (hP : checkPascalValid na nb = true)
    (reps : List Nat)
    (hReps : ∀ h0 ∈ reps, 0 < h0 ∧ h0 < 2 ^ (na + nb) ∧
      ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y))))
    (hSelf : OneSlackSealed (ambientSubspace (polyMulF2Asym na nb)))
    (embed : (Fin (na + nb) → Bool) → (Fin 9 → Bool))
    (hEmbAff : IsAffineMap embed)
    (hEmbAmb : ambientSubspace (fun y => polyMulF2Asym 4 5 (embed y)) = ambientSubspace (polyMulF2Asym na nb))
    {u v : F2Fun 9} (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2Asym 4 5)))
    {h' : ℕ} (hh'lt : h' < 2 ^ (na + nb)) (c' : ZMod 2)
    (hPull : pullbackLin embed u = constFun c' + linForm (natToVec (na + nb) h'))
    (hCov : ((orbitMask na nb reps) ||| 1).testBit h' = true) :
    DropTarget45 u v := by
  by_cases hh'0 : h' = 0
  · subst hh'0
    refine ⟨na + nb, embed, hEmbAff, ?_, hEmbAmb.symm ▸ hSelf⟩
    rw [pullbackLin_mul, hPull, natToVec_zero, linForm_zero, add_zero]
    have hconst : constFun c' * pullbackLin embed v = c' • pullbackLin embed v := by
      funext y; simp [constFun]
    rw [hconst]
    have hv' : pullbackLin embed v ∈ rk2Closure (ambientSubspace (fun y => polyMulF2Asym 4 5 (embed y))) :=
      pullbackLin_rk2Closure_le hEmbAff (pullbackLin_ambientSubspace_le hEmbAff (polyMulF2Asym 4 5)) ⟨v, hv, rfl⟩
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
    let φ : (Fin (na + nb - 1) → Bool) → (Fin 9 → Bool) := fun y => embed (hypEmbed (na + nb) h' γ y)
    have hφ : IsAffineMap φ := isAffineMap_comp (hypEmbed_isAffineMap hpos hh'lt γ) hEmbAff
    have hA : ambientSubspace (fun y => polyMulF2Asym 4 5 (φ y)) =
        ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h' γ y)) := by
      rw [← sup_map_pullbackLin_ambientSubspace (hypEmbed_isAffineMap hpos hh'lt γ) (fun z => polyMulF2Asym 4 5 (embed z)),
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

private theorem drop45_of_q0_factor {l : ℕ} (hl : l < 2 ^ 9) (c : ZMod 2)
    {v : F2Fun 9} (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2Asym 4 5))) :
    DropTarget45 (mul45Q0 + linForm (natToVec 9 l) + constFun c) v := by
  have hcov := List.all_eq_true.mp mul45_q12_covered l (List.mem_range.mpr hl)
  simp only [Bool.or_eq_true] at hcov
  rcases hcov with ((h | h) | h) | h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul45B0_q0 l c false
    exact drop45_of_embed_step checkPascalValid_4_4 allM4Reps_45 allM4Reps_45_sealed
      cert_self_4_4_none_sealed (embedMul45B0 false) (embedMul45B0_isAffineMap false)
      (ambientSubspace_embedMul45B0 false) hv (projMul45B0_lt l false) c' hc' h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul45B0_q0 l c true
    exact drop45_of_embed_step checkPascalValid_4_4 allM4Reps_45 allM4Reps_45_sealed
      cert_self_4_4_none_sealed (embedMul45B0 true) (embedMul45B0_isAffineMap true)
      (ambientSubspace_embedMul45B0 true) hv (projMul45B0_lt l true) c' hc' h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul45A0_q0 l c false
    exact drop45_of_embed_step checkPascalValid_3_5 allM35Reps_45 allM35Reps_45_sealed
      cert_self_3_5_none_sealed (embedMul45A0 false) (embedMul45A0_isAffineMap false)
      (ambientSubspace_embedMul45A0 false) hv (projMul45A0_lt l false) c' hc' h
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul45A0_q0 l c true
    exact drop45_of_embed_step checkPascalValid_3_5 allM35Reps_45 allM35Reps_45_sealed
      cert_self_3_5_none_sealed (embedMul45A0 true) (embedMul45A0_isAffineMap true)
      (ambientSubspace_embedMul45A0 true) hv (projMul45A0_lt l true) c' hc' h

private theorem drop45_of_weight1 {a0 a1 a2 c : ZMod 2} {l : ℕ} (hl : l < 2 ^ 9)
    (hw : (a0 = 1 ∧ a1 = 0 ∧ a2 = 0) ∨ (a0 = 0 ∧ a1 = 1 ∧ a2 = 0) ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 1))
    {v : F2Fun 9} (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2Asym 4 5))) :
    DropTarget45 (a0 • mul45Q0 + a1 • mul45Q1 + a2 • mul45QInf + linForm (natToVec 9 l) + constFun c) v := by
  rcases hw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simpa using drop45_of_q0_factor hl c hv
  · apply drop45_of_symGen .P
    have hpull : pullbackLin (mulSymGen 4 5 .P)
        ((0 : ZMod 2) • mul45Q0 + (1 : ZMod 2) • mul45Q1 + (0 : ZMod 2) • mul45QInf + linForm (natToVec 9 l) + constFun c) =
        mul45Q0 + linForm (natToVec 9 (symActGen 4 5 .P l)) + constFun c := by
      simp only [zero_smul, one_smul, zero_add, add_zero, map_add, mulSymGen, pullbackLin_mulSymP_mul45Q1]
      have hlin : pullbackLin (mulSymP 4 5) (linForm (natToVec 9 l)) =
          linForm (natToVec 9 (symActGen 4 5 .P l)) := by
        funext x; exact mulSymGen_linForm 4 5 .P l x
      rw [hlin]; rfl
    rw [hpull]
    exact drop45_of_q0_factor (symActGen_lt 4 5 .P hl) c (rk2Closure_symGen_mem .P hv)
  · apply drop45_of_symGen .R
    have hpull : pullbackLin (mulSymGen 4 5 .R)
        ((0 : ZMod 2) • mul45Q0 + (0 : ZMod 2) • mul45Q1 + (1 : ZMod 2) • mul45QInf + linForm (natToVec 9 l) + constFun c) =
        mul45Q0 + linForm (natToVec 9 (symActGen 4 5 .R l)) + constFun c := by
      simp only [zero_smul, one_smul, zero_add, add_zero, map_add, mulSymGen, pullbackLin_mulSymR_mul45QInf]
      have hlin : pullbackLin (mulSymR 4 5) (linForm (natToVec 9 l)) =
          linForm (natToVec 9 (symActGen 4 5 .R l)) := by
        funext x; exact mulSymGen_linForm 4 5 .R l x
      rw [hlin]; rfl
    rw [hpull]
    exact drop45_of_q0_factor (symActGen_lt 4 5 .R hl) c (rk2Closure_symGen_mem .R hv)

private theorem drop45_of_lag_hyp (lid : Fin 3) {l : ℕ} (c : ZMod 2) (c1 c2 : Bool)
    {v : F2Fun 9}
    {reps : List Nat}
    (hReps : ∀ h3 ∈ reps, 0 < h3 ∧ h3 < 2 ^ 7 ∧
      ∀ c1' c2' γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym 4 5 (embedMul45Lag lid c1' c2' (hypEmbed 7 h3 γ y)))))
    (hmem : reps.any (· == projMul45Lag lid l c1 c2) = true) :
    DropTarget45 (mul45Q0 + mul45QInf + linForm (natToVec 9 l) + constFun c) v := by
  rcases List.any_eq_true.mp hmem with ⟨h3, hh3_mem, hh3_eq⟩
  have hh3_val : h3 = projMul45Lag lid l c1 c2 := beq_iff_eq.mp hh3_eq
  obtain ⟨hpos, hlt, hSeal⟩ := hReps h3 hh3_mem
  obtain ⟨c', hc'⟩ := pullbackLin_embedMul45Lag_q0inf lid l c c1 c2
  rw [← hh3_val] at hc'
  let γ : Bool := z2ToBool c'
  let φ : (Fin 6 → Bool) → (Fin 9 → Bool) := fun y => embedMul45Lag lid c1 c2 (hypEmbed 7 h3 γ y)
  have hφ : IsAffineMap φ := isAffineMap_comp (hypEmbed_isAffineMap hpos hlt γ) (embedMul45Lag_isAffineMap lid c1 c2)
  refine ⟨6, φ, hφ, ?_, hSeal c1 c2 γ⟩
  rw [pullbackLin_mul]
  have hu0 : pullbackLin φ (mul45Q0 + mul45QInf + linForm (natToVec 9 l) + constFun c) = 0 := by
    change pullbackLin (hypEmbed 7 h3 γ) (pullbackLin (embedMul45Lag lid c1 c2) (mul45Q0 + mul45QInf + linForm (natToVec 9 l) + constFun c)) = 0
    rw [hc']
    funext y
    simp only [pullbackLin_apply, Pi.add_apply, constFun, Pi.zero_apply]
    rw [hypEmbed_linForm hpos hlt γ y, show boolToZ2 γ = c' from boolToZ2_z2ToBool c',
      MulMCFiniteLadder.z2_add_self]
  rw [hu0, zero_mul]
  exact Submodule.zero_mem _

private theorem drop45_of_lagCheckPair {l : ℕ} (c : ZMod 2) (c1 c2 : Bool)
    {v : F2Fun 9} (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2Asym 4 5)))
    (hok : lagCheckPair l c1 c2 = true) :
    DropTarget45 (mul45Q0 + mul45QInf + linForm (natToVec 9 l) + constFun c) v := by
  unfold lagCheckPair at hok
  dsimp only at hok
  simp only [Bool.or_eq_true, beq_iff_eq] at hok
  rcases hok with ((hp0 | h12) | h13) | h14
  · obtain ⟨c', hc'⟩ := pullbackLin_embedMul45Lag_q0inf ⟨0, by omega⟩ l c c1 c2
    rw [hp0, natToVec_zero, linForm_zero, add_zero] at hc'
    refine ⟨7, embedMul45Lag ⟨0, by omega⟩ c1 c2, embedMul45Lag_isAffineMap ⟨0, by omega⟩ c1 c2, ?_,
      cert_self_lag12_none_sealed c1 c2⟩
    rw [pullbackLin_mul, hc']
    have hconst : constFun c' * pullbackLin (embedMul45Lag ⟨0, by omega⟩ c1 c2) v =
        c' • pullbackLin (embedMul45Lag ⟨0, by omega⟩ c1 c2) v := by
      funext y; simp [constFun]
    rw [hconst]
    have hv' : pullbackLin (embedMul45Lag ⟨0, by omega⟩ c1 c2) v ∈
        rk2Closure (ambientSubspace (fun y => polyMulF2Asym 4 5 (embedMul45Lag ⟨0, by omega⟩ c1 c2 y))) :=
      pullbackLin_rk2Closure_le (embedMul45Lag_isAffineMap ⟨0, by omega⟩ c1 c2)
        (pullbackLin_ambientSubspace_le (embedMul45Lag_isAffineMap ⟨0, by omega⟩ c1 c2) (polyMulF2Asym 4 5))
        ⟨v, hv, rfl⟩
    exact Submodule.smul_mem _ c' hv'
  · exact drop45_of_lag_hyp ⟨0, by omega⟩ c c1 c2 allLag12Reps_sealed h12
  · exact drop45_of_lag_hyp ⟨1, by omega⟩ c c1 c2 allLag13Reps_sealed h13
  · exact drop45_of_lag_hyp ⟨2, by omega⟩ c c1 c2 allLag14Reps_sealed h14

private theorem drop45_of_q0inf_ok {l : ℕ} (hl : l < 2 ^ 9) (hok : ok0infMask.testBit l = true)
    (c : ZMod 2) {v : F2Fun 9} (hv : v ∈ rk2Closure (ambientSubspace (polyMulF2Asym 4 5))) :
    DropTarget45 (mul45Q0 + mul45QInf + linForm (natToVec 9 l) + constFun c) v := by
  have hs := List.all_eq_true.mp ok0infMask_sound l (List.mem_range.mpr hl)
  simp only [hok, Bool.not_true, Bool.false_or] at hs
  unfold lagOkFor at hs
  simp only [Bool.or_eq_true] at hs
  rcases hs with ((h | h) | h) | h
  · exact drop45_of_lagCheckPair c false false hv h
  · exact drop45_of_lagCheckPair c false true hv h
  · exact drop45_of_lagCheckPair c true false hv h
  · exact drop45_of_lagCheckPair c true true hv h

private theorem drop45_of_q0inf_q1inf {lu lv : ℕ} (hlu : lu < 2 ^ 9) (hlv : lv < 2 ^ 9)
    (cu cv : ZMod 2)
    (hu : mul45Q0 + mul45QInf + linForm (natToVec 9 lu) + constFun cu ∈ rk2Closure (ambientSubspace (polyMulF2Asym 4 5)))
    (hv : mul45Q1 + mul45QInf + linForm (natToVec 9 lv) + constFun cv ∈ rk2Closure (ambientSubspace (polyMulF2Asym 4 5))) :
    DropTarget45
      (mul45Q0 + mul45QInf + linForm (natToVec 9 lu) + constFun cu)
      (mul45Q1 + mul45QInf + linForm (natToVec 9 lv) + constFun cv) := by
  have h1 := List.all_eq_true.mp mul45_q3_covered lu (List.mem_range.mpr hlu)
  rcases (Bool.or_eq_true _ _).mp h1 with hok_u | h2
  · exact drop45_of_q0inf_ok hlu hok_u cu hv
  · have h3 := List.all_eq_true.mp h2 lv (List.mem_range.mpr hlv)
    rcases (Bool.or_eq_true _ _).mp h3 with hok_v | hok_uv
    · apply drop45_of_swap
      apply drop45_of_symGen .P
      have hpull : pullbackLin (mulSymGen 4 5 .P)
          (mul45Q1 + mul45QInf + linForm (natToVec 9 lv) + constFun cv) =
          mul45Q0 + mul45QInf + linForm (natToVec 9 (symActGen 4 5 .P lv)) + constFun cv := by
        simp only [map_add, mulSymGen, pullbackLin_mulSymP_mul45Q1, pullbackLin_mulSymP_mul45QInf]
        have hlin : pullbackLin (mulSymP 4 5) (linForm (natToVec 9 lv)) =
            linForm (natToVec 9 (symActGen 4 5 .P lv)) := by
          funext x; exact mulSymGen_linForm 4 5 .P lv x
        rw [hlin]; rfl
      rw [hpull]
      exact drop45_of_q0inf_ok (symActGen_lt 4 5 .P hlv) hok_v cv (rk2Closure_symGen_mem .P hu)
    · apply drop45_of_shear hv
      have hsum : (mul45Q0 + mul45QInf + linForm (natToVec 9 lu) + constFun cu) +
          (mul45Q1 + mul45QInf + linForm (natToVec 9 lv) + constFun cv) =
          mul45Q0 + mul45Q1 + linForm (natToVec 9 (lu ^^^ lv)) + constFun (cu + cv) := by
        have hlin : linForm (natToVec 9 lu) + linForm (natToVec 9 lv) = linForm (natToVec 9 (lu ^^^ lv)) := by
          rw [natToVec_xor]; funext x; simp [linForm, add_mul, Finset.sum_add_distrib]
        have hcon : constFun (d := 9) cu + constFun cv = constFun (cu + cv) := rfl
        calc _ = mul45Q0 + mul45Q1 + (mul45QInf + mul45QInf) +
                 (linForm (natToVec 9 lu) + linForm (natToVec 9 lv)) + (constFun cu + constFun cv) := by ring
          _ = mul45Q0 + mul45Q1 + 0 + linForm (natToVec 9 (lu ^^^ lv)) + constFun (cu + cv) := by
                rw [f2fun_add_self, hlin, hcon]
          _ = _ := by rw [add_zero]
      rw [hsum]
      apply drop45_of_symGen .R
      apply drop45_of_symGen .P
      have hpull : pullbackLin (mulSymGen 4 5 .P) (pullbackLin (mulSymGen 4 5 .R)
          (mul45Q0 + mul45Q1 + linForm (natToVec 9 (lu ^^^ lv)) + constFun (cu + cv))) =
          mul45Q0 + mul45QInf + linForm (natToVec 9 (symActGen 4 5 .P (symActGen 4 5 .R (lu ^^^ lv)))) +
            constFun (cu + cv) := by
        simp only [map_add, mulSymGen, pullbackLin_mulSymR_mul45Q0, pullbackLin_mulSymR_mul45Q1,
          pullbackLin_mulSymP_mul45QInf, pullbackLin_mulSymP_mul45Q1]
        have hlin : pullbackLin (mulSymP 4 5) (pullbackLin (mulSymR 4 5) (linForm (natToVec 9 (lu ^^^ lv)))) =
            linForm (natToVec 9 (symActGen 4 5 .P (symActGen 4 5 .R (lu ^^^ lv)))) := by
          funext x
          change linForm (natToVec (4 + 5) (lu ^^^ lv)) (mulSymGen 4 5 .R (mulSymGen 4 5 .P x)) = _
          rw [mulSymGen_linForm 4 5 .R (lu ^^^ lv), mulSymGen_linForm 4 5 .P]
        rw [hlin, add_comm mul45QInf mul45Q0]; rfl
      rw [hpull]
      exact drop45_of_q0inf_ok
        (symActGen_lt 4 5 .P (symActGen_lt 4 5 .R (Nat.xor_lt_two_pow hlu hlv)))
        hok_uv (cu + cv) (rk2Closure_symGen_mem .P (rk2Closure_symGen_mem .R hv))

private theorem drop45_of_q0inf_q01 {lu lv : ℕ} (hlu : lu < 2 ^ 9) (hlv : lv < 2 ^ 9)
    (cu cv : ZMod 2)
    (hu : mul45Q0 + mul45QInf + linForm (natToVec 9 lu) + constFun cu ∈ rk2Closure (ambientSubspace (polyMulF2Asym 4 5)))
    (hv : mul45Q0 + mul45Q1 + linForm (natToVec 9 lv) + constFun cv ∈ rk2Closure (ambientSubspace (polyMulF2Asym 4 5))) :
    DropTarget45
      (mul45Q0 + mul45QInf + linForm (natToVec 9 lu) + constFun cu)
      (mul45Q0 + mul45Q1 + linForm (natToVec 9 lv) + constFun cv) := by
  apply drop45_of_symGen .R
  have hpu : pullbackLin (mulSymGen 4 5 .R)
      (mul45Q0 + mul45QInf + linForm (natToVec 9 lu) + constFun cu) =
      mul45Q0 + mul45QInf + linForm (natToVec 9 (symActGen 4 5 .R lu)) + constFun cu := by
    simp only [map_add, mulSymGen, pullbackLin_mulSymR_mul45Q0, pullbackLin_mulSymR_mul45QInf]
    have hlin : pullbackLin (mulSymR 4 5) (linForm (natToVec 9 lu)) =
        linForm (natToVec 9 (symActGen 4 5 .R lu)) := by
      funext x; exact mulSymGen_linForm 4 5 .R lu x
    rw [hlin, add_comm mul45QInf mul45Q0]; rfl
  have hpv : pullbackLin (mulSymGen 4 5 .R)
      (mul45Q0 + mul45Q1 + linForm (natToVec 9 lv) + constFun cv) =
      mul45Q1 + mul45QInf + linForm (natToVec 9 (symActGen 4 5 .R lv)) + constFun cv := by
    simp only [map_add, mulSymGen, pullbackLin_mulSymR_mul45Q0, pullbackLin_mulSymR_mul45Q1]
    have hlin : pullbackLin (mulSymR 4 5) (linForm (natToVec 9 lv)) =
        linForm (natToVec 9 (symActGen 4 5 .R lv)) := by
      funext x; exact mulSymGen_linForm 4 5 .R lv x
    rw [hlin, add_comm mul45QInf mul45Q1]; rfl
  rw [hpu, hpv]
  exact drop45_of_q0inf_q1inf (symActGen_lt 4 5 .R hlu) (symActGen_lt 4 5 .R hlv) cu cv
    (hpu ▸ rk2Closure_symGen_mem .R hu) (hpv ▸ rk2Closure_symGen_mem .R hv)

private theorem drop45_of_q1inf_q01 {lu lv : ℕ} (hlu : lu < 2 ^ 9) (hlv : lv < 2 ^ 9)
    (cu cv : ZMod 2)
    (hu : mul45Q1 + mul45QInf + linForm (natToVec 9 lu) + constFun cu ∈ rk2Closure (ambientSubspace (polyMulF2Asym 4 5)))
    (hv : mul45Q0 + mul45Q1 + linForm (natToVec 9 lv) + constFun cv ∈ rk2Closure (ambientSubspace (polyMulF2Asym 4 5))) :
    DropTarget45
      (mul45Q1 + mul45QInf + linForm (natToVec 9 lu) + constFun cu)
      (mul45Q0 + mul45Q1 + linForm (natToVec 9 lv) + constFun cv) := by
  apply drop45_of_symGen .P
  have hpu : pullbackLin (mulSymGen 4 5 .P)
      (mul45Q1 + mul45QInf + linForm (natToVec 9 lu) + constFun cu) =
      mul45Q0 + mul45QInf + linForm (natToVec 9 (symActGen 4 5 .P lu)) + constFun cu := by
    simp only [map_add, mulSymGen, pullbackLin_mulSymP_mul45Q1, pullbackLin_mulSymP_mul45QInf]
    have hlin : pullbackLin (mulSymP 4 5) (linForm (natToVec 9 lu)) =
        linForm (natToVec 9 (symActGen 4 5 .P lu)) := by
      funext x; exact mulSymGen_linForm 4 5 .P lu x
    rw [hlin]; rfl
  have hpv : pullbackLin (mulSymGen 4 5 .P)
      (mul45Q0 + mul45Q1 + linForm (natToVec 9 lv) + constFun cv) =
      mul45Q0 + mul45Q1 + linForm (natToVec 9 (symActGen 4 5 .P lv)) + constFun cv := by
    simp only [map_add, mulSymGen, pullbackLin_mulSymP_mul45Q0, pullbackLin_mulSymP_mul45Q1]
    have hlin : pullbackLin (mulSymP 4 5) (linForm (natToVec 9 lv)) =
        linForm (natToVec 9 (symActGen 4 5 .P lv)) := by
      funext x; exact mulSymGen_linForm 4 5 .P lv x
    rw [hlin, add_comm mul45Q1 mul45Q0]; rfl
  rw [hpu, hpv]
  exact drop45_of_q0inf_q01 (symActGen_lt 4 5 .P hlu) (symActGen_lt 4 5 .P hlv) cu cv
    (hpu ▸ rk2Closure_symGen_mem .P hu) (hpv ▸ rk2Closure_symGen_mem .P hv)

private theorem drop45_of_weight3_weight2 {b0 b1 b2 cu cv : ZMod 2} {lu lv : ℕ}
    (hlu : lu < 2 ^ 9) (hlv : lv < 2 ^ 9)
    (hw : (b0 = 1 ∧ b1 = 0 ∧ b2 = 1) ∨ (b0 = 0 ∧ b1 = 1 ∧ b2 = 1) ∨ (b0 = 1 ∧ b1 = 1 ∧ b2 = 0))
    (hv : b0 • mul45Q0 + b1 • mul45Q1 + b2 • mul45QInf + linForm (natToVec 9 lv) + constFun cv ∈
      rk2Closure (ambientSubspace (polyMulF2Asym 4 5))) :
    DropTarget45
      ((1 : ZMod 2) • mul45Q0 + (1 : ZMod 2) • mul45Q1 + (1 : ZMod 2) • mul45QInf + linForm (natToVec 9 lu) + constFun cu)
      (b0 • mul45Q0 + b1 • mul45Q1 + b2 • mul45QInf + linForm (natToVec 9 lv) + constFun cv) := by
  apply drop45_of_shear hv
  have hsum : ((1 : ZMod 2) • mul45Q0 + (1 : ZMod 2) • mul45Q1 + (1 : ZMod 2) • mul45QInf +
        linForm (natToVec 9 lu) + constFun cu) +
      (b0 • mul45Q0 + b1 • mul45Q1 + b2 • mul45QInf + linForm (natToVec 9 lv) + constFun cv) =
      (1 + b0) • mul45Q0 + (1 + b1) • mul45Q1 + (1 + b2) • mul45QInf +
        linForm (natToVec 9 (lu ^^^ lv)) + constFun (cu + cv) := by
    have hlin : linForm (natToVec 9 lu) + linForm (natToVec 9 lv) = linForm (natToVec 9 (lu ^^^ lv)) := by
      rw [natToVec_xor]; funext x; simp [linForm, add_mul, Finset.sum_add_distrib]
    have hcon : constFun (d := 9) cu + constFun cv = constFun (cu + cv) := rfl
    simp only [add_smul]
    calc _ = ((1 : ZMod 2) • mul45Q0 + b0 • mul45Q0) + ((1 : ZMod 2) • mul45Q1 + b1 • mul45Q1) +
             ((1 : ZMod 2) • mul45QInf + b2 • mul45QInf) +
             (linForm (natToVec 9 lu) + linForm (natToVec 9 lv)) + (constFun cu + constFun cv) := by ring
      _ = _ := by rw [hlin, hcon]
  rw [hsum]
  rcases hw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact drop45_of_weight1 (Nat.xor_lt_two_pow hlu hlv) (Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)) hv
  · exact drop45_of_weight1 (Nat.xor_lt_two_pow hlu hlv) (Or.inl ⟨by decide, by decide, by decide⟩) hv
  · exact drop45_of_weight1 (Nat.xor_lt_two_pow hlu hlv) (Or.inr (Or.inr ⟨by decide, by decide, by decide⟩)) hv

private theorem mul45_hDrop :
    ∀ u ∈ rk2Closure (ambientSubspace (polyMulF2Asym 4 5)),
    ∀ v ∈ rk2Closure (ambientSubspace (polyMulF2Asym 4 5)),
      u * v ∉ ambientSubspace (polyMulF2Asym 4 5) → DropTarget45 u v := by
  intro u hu v hv huv_notA
  have hrk2_le_A : rk2Closure (ambientSubspace (polyMulF2Asym 4 5)) ≤ ambientSubspace (polyMulF2Asym 4 5) := by
    apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨hfA, _⟩; exact hfA
  obtain ⟨a0, a1, a2, cu, lu, hlu, rfl⟩ := mul45_rk2Closure_decomp hu
  obtain ⟨b0, b1, b2, cv, lv, hlv, rfl⟩ := mul45_rk2Closure_decomp hv
  have hconst_absurd : ∀ (c : ZMod 2) (w : F2Fun 9),
      w ∈ rk2Closure (ambientSubspace (polyMulF2Asym 4 5)) →
      constFun c * w ∈ ambientSubspace (polyMulF2Asym 4 5) := by
    intro c w hw
    have heq : constFun c * w = c • w := by funext x; simp [constFun]
    rw [heq]; exact Submodule.smul_mem _ c (hrk2_le_A hw)
  have hlin_kill : ∀ (c : ZMod 2) (l : ℕ) (hl : l < 2 ^ 9) (w : F2Fun 9),
      w ∈ rk2Closure (ambientSubspace (polyMulF2Asym 4 5)) →
      (linForm (natToVec 9 l) + constFun c) * w ∉ ambientSubspace (polyMulF2Asym 4 5) →
      DropTarget45 (linForm (natToVec 9 l) + constFun c) w := by
    intro c l hl w hw hnot
    by_cases hl0 : l = 0
    · exfalso; subst hl0
      rw [natToVec_zero, linForm_zero, zero_add] at hnot
      exact hnot (hconst_absurd c w hw)
    · exact drop45_of_linear_factor (by omega) hl c w
  have hsame_kill : a0 = b0 → a1 = b1 → a2 = b2 →
      DropTarget45 (a0 • mul45Q0 + a1 • mul45Q1 + a2 • mul45QInf + linForm (natToVec 9 lu) + constFun cu)
        (b0 • mul45Q0 + b1 • mul45Q1 + b2 • mul45QInf + linForm (natToVec 9 lv) + constFun cv) := by
    intro h0 h1 h2; subst h0; subst h1; subst h2
    apply drop45_of_shear hv
    have hsum : (a0 • mul45Q0 + a1 • mul45Q1 + a2 • mul45QInf + linForm (natToVec 9 lu) + constFun cu) +
        (a0 • mul45Q0 + a1 • mul45Q1 + a2 • mul45QInf + linForm (natToVec 9 lv) + constFun cv) =
        linForm (natToVec 9 (lu ^^^ lv)) + constFun (cu + cv) := by
      have hq : ∀ f : F2Fun 9, f + f = 0 := f2fun_add_self
      have hlin : linForm (natToVec 9 lu) + linForm (natToVec 9 lv) = linForm (natToVec 9 (lu ^^^ lv)) := by
        rw [natToVec_xor]; funext x; simp [linForm, add_mul, Finset.sum_add_distrib]
      have hcon : constFun (d := 9) cu + constFun cv = constFun (cu + cv) := rfl
      calc _ = ((a0 • mul45Q0 + a1 • mul45Q1 + a2 • mul45QInf) + (a0 • mul45Q0 + a1 • mul45Q1 + a2 • mul45QInf)) +
               (linForm (natToVec 9 lu) + linForm (natToVec 9 lv)) + (constFun cu + constFun cv) := by ring
        _ = 0 + linForm (natToVec 9 (lu ^^^ lv)) + constFun (cu + cv) := by rw [hq, hlin, hcon]
        _ = _ := by rw [zero_add]
    rw [hsum]
    apply hlin_kill (cu + cv) (lu ^^^ lv) (Nat.xor_lt_two_pow hlu hlv) _ hv
    intro hmem
    apply huv_notA
    have hshear : ∀ a b : F2Fun 9, a * b = (a + b) * b + b := fun a b => by
      rw [add_mul, f2fun_mul_self, add_assoc, f2fun_add_self, add_zero]
    rw [hshear, hsum]
    exact Submodule.add_mem _ hmem (hrk2_le_A hv)
  have hlin_swap_kill : (b0 = 0 ∧ b1 = 0 ∧ b2 = 0) →
      DropTarget45 (a0 • mul45Q0 + a1 • mul45Q1 + a2 • mul45QInf + linForm (natToVec 9 lu) + constFun cu)
        (b0 • mul45Q0 + b1 • mul45Q1 + b2 • mul45QInf + linForm (natToVec 9 lv) + constFun cv) := by
    rintro ⟨rfl, rfl, rfl⟩
    apply drop45_of_swap
    simp only [zero_smul, zero_add] at huv_notA ⊢
    refine hlin_kill cv lv hlv _ hu ?_
    intro hmem
    apply huv_notA
    rw [mul_comm (_ + constFun cu)]
    exact hmem
  rcases z2_eq_zero_or_one a0 with rfl | rfl <;>
  rcases z2_eq_zero_or_one a1 with rfl | rfl <;>
  rcases z2_eq_zero_or_one a2 with rfl | rfl
  · simp only [zero_smul, zero_add] at huv_notA ⊢
    exact hlin_kill cu lu hlu _ hv huv_notA
  · exact drop45_of_weight1 hlu (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hv
  · exact drop45_of_weight1 hlu (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hv
  · -- u has Weight 2: (0, 1, 1) = q_1 + q_∞
    rcases z2_eq_zero_or_one b0 with rfl | rfl <;>
    rcases z2_eq_zero_or_one b1 with rfl | rfl <;>
    rcases z2_eq_zero_or_one b2 with rfl | rfl
    · exact hlin_swap_kill ⟨rfl, rfl, rfl⟩
    · exact drop45_of_swap (drop45_of_weight1 hlv (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hu)
    · exact drop45_of_swap (drop45_of_weight1 hlv (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hu)
    · exact hsame_kill rfl rfl rfl
    · exact drop45_of_swap (drop45_of_weight1 hlv (Or.inl ⟨rfl, rfl, rfl⟩) hu)
    · simp only [zero_smul, one_smul, zero_add, add_zero] at hu hv ⊢
      exact drop45_of_swap (drop45_of_q0inf_q1inf hlv hlu cv cu hv hu)
    · simp only [zero_smul, one_smul, zero_add, add_zero] at hu hv ⊢
      exact drop45_of_q1inf_q01 hlu hlv cu cv hu hv
    · exact drop45_of_swap (drop45_of_weight3_weight2 hlv hlu (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hu)
  · exact drop45_of_weight1 hlu (Or.inl ⟨rfl, rfl, rfl⟩) hv
  · -- u has Weight 2: (1, 0, 1) = q_0 + q_∞
    rcases z2_eq_zero_or_one b0 with rfl | rfl <;>
    rcases z2_eq_zero_or_one b1 with rfl | rfl <;>
    rcases z2_eq_zero_or_one b2 with rfl | rfl
    · exact hlin_swap_kill ⟨rfl, rfl, rfl⟩
    · exact drop45_of_swap (drop45_of_weight1 hlv (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hu)
    · exact drop45_of_swap (drop45_of_weight1 hlv (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hu)
    · simp only [zero_smul, one_smul, zero_add, add_zero] at hu hv ⊢
      exact drop45_of_q0inf_q1inf hlu hlv cu cv hu hv
    · exact drop45_of_swap (drop45_of_weight1 hlv (Or.inl ⟨rfl, rfl, rfl⟩) hu)
    · exact hsame_kill rfl rfl rfl
    · simp only [zero_smul, one_smul, add_zero] at hu hv ⊢
      exact drop45_of_q0inf_q01 hlu hlv cu cv hu hv
    · exact drop45_of_swap (drop45_of_weight3_weight2 hlv hlu (Or.inl ⟨rfl, rfl, rfl⟩) hu)
  · -- u has Weight 2: (1, 1, 0) = q_0 + q_1
    rcases z2_eq_zero_or_one b0 with rfl | rfl <;>
    rcases z2_eq_zero_or_one b1 with rfl | rfl <;>
    rcases z2_eq_zero_or_one b2 with rfl | rfl
    · exact hlin_swap_kill ⟨rfl, rfl, rfl⟩
    · exact drop45_of_swap (drop45_of_weight1 hlv (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hu)
    · exact drop45_of_swap (drop45_of_weight1 hlv (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hu)
    · simp only [zero_smul, one_smul, zero_add, add_zero] at hu hv ⊢
      exact drop45_of_swap (drop45_of_q1inf_q01 hlv hlu cv cu hv hu)
    · exact drop45_of_swap (drop45_of_weight1 hlv (Or.inl ⟨rfl, rfl, rfl⟩) hu)
    · simp only [zero_smul, one_smul, add_zero] at hu hv ⊢
      exact drop45_of_swap (drop45_of_q0inf_q01 hlv hlu cv cu hv hu)
    · exact hsame_kill rfl rfl rfl
    · exact drop45_of_swap (drop45_of_weight3_weight2 hlv hlu (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hu)
  · -- u has Weight 3: (1, 1, 1) = q_0 + q_1 + q_∞
    rcases z2_eq_zero_or_one b0 with rfl | rfl <;>
    rcases z2_eq_zero_or_one b1 with rfl | rfl <;>
    rcases z2_eq_zero_or_one b2 with rfl | rfl
    · exact hlin_swap_kill ⟨rfl, rfl, rfl⟩
    · exact drop45_of_swap (drop45_of_weight1 hlv (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hu)
    · exact drop45_of_swap (drop45_of_weight1 hlv (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hu)
    · exact drop45_of_weight3_weight2 hlu hlv (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hv
    · exact drop45_of_swap (drop45_of_weight1 hlv (Or.inl ⟨rfl, rfl, rfl⟩) hu)
    · exact drop45_of_weight3_weight2 hlu hlv (Or.inl ⟨rfl, rfl, rfl⟩) hv
    · exact drop45_of_weight3_weight2 hlu hlv (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hv
    · exact hsame_kill rfl rfl rfl

/-! ## Section 4: Unconditional Lower-Bound Theorems (`11 ≤ MC(Mul_{4,5}) ≤ 12` & `11 ≤ C_{B₂}^{nl}(Mul_{4,5})`) -/

/-- **Unconditional Lower Bound (`polyMulF2Asym_4_5_mc_ge_11`):**
Every unrestricted `MCCircuit 9 8` computing `polyMulF2Asym 4 5 : 𝔽₂⁹ → 𝔽₂⁸` requires at least
**`11` `AND` gates** (strictly beating the `1-slack = 10` floor). -/
theorem polyMulF2Asym_4_5_mc_ge_11 :
    ∀ C : MCCircuit 9 8, (∀ x, C.eval x = polyMulF2Asym 4 5 x) → 11 ≤ C.mcSize := by
  intro C hC
  have hSelf := cert_self_4_5_none_sealed
  exact mc_ge_of_homomorphism_drop_by_one (polyMulF2Asym 4 5) hSelf.2.1 hSelf.2.2.1 mul45_finrank mul45_hDrop C hC

/-- **Full-`B₂` Nonlinear-Gate Lower Bound (`polyMulF2Asym_4_5_b2_nonlinear_ge_11`):**
Every unrestricted `B2Circuit 9 8` over the full 16-gate binary basis `B₂` computing
`polyMulF2Asym 4 5` requires at least **`11` nonlinear gates**. -/
theorem polyMulF2Asym_4_5_b2_nonlinear_ge_11 :
    ∀ C : B2Circuit 9 8, (∀ x, C.eval x = polyMulF2Asym 4 5 x) → 11 ≤ C.nonlinearGateCount := by
  intro C hC
  have hSelf := cert_self_4_5_none_sealed
  exact b2_nonlinear_ge_of_homomorphism_drop_by_one (polyMulF2Asym 4 5) hSelf.2.1 hSelf.2.2.1 mul45_finrank mul45_hDrop C hC

/-- **Explicit 12-`AND` Upper Bound (`polyMulF2Asym_4_5_mc_le_12`):**
Re-exported alongside the unconditional `11` lower bound, bracketing `11 ≤ MC(Mul_{4,5}) ≤ 12`. -/
theorem polyMulF2Asym_4_5_mc_le_12 :
    ∃ C : MCCircuit 9 8, C.mcSize ≤ 12 ∧ ∀ x, C.eval x = polyMulF2Asym 4 5 x :=
  MulMCFiniteLadder.Mul45.Core.polyMulF2Asym_4_5_mc_le_12

end MulMCFiniteLadder.Mul45.Floor
