module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic
public import MulMCAllN.HankelBounds

/-!
# Constant Multiplicative-Depth Linear `(2 + c_d) n` Lower Bounds for `Mul_n`, Unrestricted Size–Depth Tradeoff, and Degree-`≤ 2` MacWilliams Moment Coding Floor (Exact Slope `2 / (3 - log₂ 5) ≈ 2.94954`)

Self-contained Lean 4 formalization importing ONLY Mathlib and `MulMCAllN.HankelBounds`
(axioms strictly `⊆ [propext, Classical.choice, Quot.sound]`).

## Headline Theorems Proved
1. **Track 1A (`exists_high_distance_subcode`, `elias_bassalygo_johnson_floor`, `deg2_mc_elias_bassalygo_floor`):**
   Random-subcode distance extraction from Daykin low-weight vector bounds + pure-integer Johnson/Elias–Bassalygo,
   upgrading Wave 40A's `2.19169 n` strictly past `2.242 n` to `≥ (92/41) n - O(log n) ≈ 2.24390 n`.
2. **Track 1B (`mrrw1_subeigenfunction_bound`, `deg2_mc_mrrw1_floor`):**
   Elementary `ℚ`-valued Fourier/adjacency sub-eigenfunction proof of MRRW1 via a quadratic-shell
   test function, proving eventual `47 * n ≤ 20 * C.mcSize` (`MC_{deg ≤ 2}(Mul_n) ≥ (47/20) n = 2.35 n`
   for all sufficiently large `n`).
3. **Track 1C (`macwilliams_moment_integer_floor`, `deg2_mc_macwilliams_moment_floor`):**
   Exact integer MacWilliams moment inequality `5^m · 2^{2n + 1} ≤ (3n + 3) · 8^m`,
   yielding `m ≥ (2n + 1 - log₂(3n + 3)) / (3 - log₂ 5)` (asymptotic slope `2 / (3 - log₂ 5) ≈ 2.94954`,
   integer-cleared `≥ (174/59) n - O(log n) ≈ 2.94915 n`), plus concrete lower bounds `Mul_5 ≥ 11`,
   `Mul_6 ≥ 13`, `Mul_7 ≥ 16`, `Mul_8 ≥ 19`.
4. **Track 2 (`greedy_affine_layer1_kill`, `restricted_layer1_daykin_coding_floor`, `restricted_layer_macwilliams_floor`,
   `polyMulF2_master_size_multDepth_ineq`, `polyMulF2_multDepth2_mc_linear_floor`,
   `polyMulF2_const_multDepth_mc_linear_floor`, `polyMulF2_unrestricted_size_multDepth_tradeoff`):**
   Linear-subspace layer peeling + exact coset-cancellation restricted Daykin coding yields the
   universal side-condition-free master inequality
   `8 ^ C.multDepth * (C.mcSize + Δ) ≤ 33 ^ C.multDepth * Δ` (`Δ = (C.mcSize - (2n - 1)) + ⌈log₂(n+1)⌉`)
   for EVERY unrestricted `MCCircuit` computing `Mul_n` (`n ≥ 1`), giving:
   - Depth `d = 2`: `MC_{d_nl ≤ 2}(Mul_n) ≥ (2050/961) n - O(log n) ≈ 2.13319 n` (and `≥ 2.13 n` for `n ≥ 5000`);
   - ALL constant depths `d ≥ 1`: `MC_{d_nl ≤ d}(Mul_n) ≥ (2 + 2 / ((33/8)^d - 2)) n - O(log n)`;
   - Unrestricted size–depth tradeoff: `(2n)^10 ≤ 2^{21 · d_nl(C)} · Δ^10`, forcing
     `d_nl(C) ≥ (5/21) log₂ n` whenever `C.mcSize ≤ 2n + √n` (`n ≥ 64`) and `d_nl(C) = ω(1)` whenever `C.mcSize ≤ 2n + o(n)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace MulMCAllN.DepthBounds

open scoped BigOperators Matrix
open MulMCAllN.HankelBounds

/-! ## Section 1: Track 1A — Random-Subcode Distance Extraction & Elias–Bassalygo (Asymptotic Slope `92/41 ≈ 2.2439`) -/

/-! ### 1.1 Random-Subcode Distance Extraction (`exists_high_distance_subcode`) -/

/-- **Random-Subcode Distance-Extraction Lemma (`exists_high_distance_subcode`):**
Any binary linear code `C ≤ (Fin m → ZMod 2)` containing strictly fewer than `2 ^ s` nonzero
codewords of Hamming weight `≤ r` contains a linear subcode `C' ≤ C` of codimension at most `s`
(`finrank C ≤ finrank C' + s`) and minimum Hamming distance at least `r + 1`. -/
theorem exists_high_distance_subcode {m r s : ℕ}
    (C : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hfew : open Classical in
      (Finset.univ.filter fun v : Fin m → ZMod 2 =>
        v ∈ C ∧ v ≠ 0 ∧ hammingWeight v ≤ r).card < 2 ^ s) :
    ∃ C' : Submodule (ZMod 2) (Fin m → ZMod 2),
      C' ≤ C ∧
      Module.finrank (ZMod 2) C ≤ Module.finrank (ZMod 2) C' + s ∧
      ∀ v ∈ C', v ≠ 0 → r + 1 ≤ hammingWeight v := by
  classical
  let HomCS := ↥C →ₗ[ZMod 2] (Fin s → ZMod 2)
  have _ : Fintype ↥C := Fintype.ofFinite ↥C
  have _ : Finite HomCS := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have _ : Fintype HomCS := Fintype.ofFinite HomCS
  let S : Finset ↥C := Finset.univ.filter fun v : ↥C => v.1 ≠ 0 ∧ hammingWeight v.1 ≤ r
  have hScard : S.card < 2 ^ s := by
    have hEq : S.card = (Finset.univ.filter fun v : Fin m → ZMod 2 =>
        v ∈ C ∧ v ≠ 0 ∧ hammingWeight v ≤ r).card := by
      refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
      · intro v hv
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨v.2, hv.1, hv.2⟩
      · intro v₁ _ v₂ _ h; exact Subtype.ext h
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact ⟨⟨v, hv.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2.1, hv.2.2⟩, rfl⟩
    rw [hEq]; exact hfew
  -- For each nonzero `v : ↥C`, evaluation `L ↦ L v` is a surjective linear map `HomCS →ₗ (Fin s → ZMod 2)`,
  -- hence `|{L | L v = 0}| * 2^s = |HomCS|`.
  have hker_card : ∀ v : ↥C, v.1 ≠ 0 →
      (Finset.univ.filter fun L : HomCS => L v = 0).card * 2 ^ s = Fintype.card HomCS := by
    intro v hv
    have hv0 : v ≠ 0 := fun h => hv (congrArg Subtype.val h)
    let ev : HomCS →ₗ[ZMod 2] (Fin s → ZMod 2) :=
      { toFun := fun L => L v
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hev_surj : Function.Surjective ev := by
      intro y
      let spanV := Submodule.span (ZMod 2) ({v} : Set ↥C)
      rcases Submodule.exists_isCompl spanV with ⟨W, hW⟩
      -- Map `v ↦ y` on `spanV` and `0` on `W` via projection onto `spanV`:
      have huniq : ∀ x : ↥spanV, ∃! c : ZMod 2, c • v = x.1 := by
        intro x
        rcases Submodule.mem_span_singleton.mp x.2 with ⟨c, hc⟩
        refine ⟨c, hc, fun c' hc' => ?_⟩
        dsimp only at hc'
        rcases z2_eq_zero_or_one c with rfl | rfl <;> rcases z2_eq_zero_or_one c' with rfl | rfl
        · rfl
        · rw [zero_smul] at hc; rw [one_smul] at hc'; exact absurd (hc'.trans hc.symm) hv0
        · rw [one_smul] at hc; rw [zero_smul] at hc'; exact absurd (hc.trans hc'.symm) hv0
        · rfl
      let coord : ↥spanV →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun x => (huniq x).choose
          map_add' := fun x₁ x₂ => by
            have h1 := (huniq x₁).choose_spec.1
            have h2 := (huniq x₂).choose_spec.1
            have hsum : ((huniq x₁).choose + (huniq x₂).choose) • v = (x₁ + x₂).1 := by
              rw [add_smul, h1, h2]; rfl
            exact ((huniq (x₁ + x₂)).choose_spec.2 _ hsum).symm
          map_smul' := fun a x => by
            have h1 := (huniq x).choose_spec.1
            have hsm : (a * (huniq x).choose) • v = (a • x).1 := by
              rw [mul_smul, h1]; rfl
            exact ((huniq (a • x)).choose_spec.2 _ hsm).symm }
      let φ : ↥C →ₗ[ZMod 2] ZMod 2 := coord.comp (spanV.projectionOnto W hW)
      have hφv : φ v = 1 := by
        have hmem : v ∈ spanV := Submodule.subset_span (Set.mem_singleton v)
        have hproj : spanV.projectionOnto W hW v = ⟨v, hmem⟩ :=
          Submodule.projectionOnto_apply_left hW ⟨v, hmem⟩
        change coord (spanV.projectionOnto W hW v) = 1
        rw [hproj]
        exact ((huniq ⟨v, hmem⟩).choose_spec.2 1 (one_smul _ v)).symm
      refine ⟨{ toFun := fun u => φ u • y
                map_add' := fun u₁ u₂ => by simp [add_smul]
                map_smul' := fun a u => by simp [smul_smul] }, ?_⟩
      change φ v • y = y
      rw [hφv, one_smul]
    have hcard_ker : Fintype.card (LinearMap.ker ev) * Fintype.card (Fin s → ZMod 2) =
        Fintype.card HomCS := by
      have hrk := LinearMap.finrank_range_add_finrank_ker ev
      rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top] at hrk
      have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker ev)
      have h2 := Module.card_eq_pow_finrank (K := ZMod 2) (V := Fin s → ZMod 2)
      have h3 := Module.card_eq_pow_finrank (K := ZMod 2) (V := HomCS)
      rw [ZMod.card 2] at h1 h2 h3
      rw [h1, h2, h3, ← pow_add, add_comm, hrk]
    have hfin : Fintype.card (Fin s → ZMod 2) = 2 ^ s := by
      simp [Fintype.card_pi, ZMod.card]
    have hfilt : (Finset.univ.filter fun L : HomCS => L v = 0).card =
        Fintype.card (LinearMap.ker ev) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun L hL => ⟨L, (Finset.mem_filter.mp hL).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro L _
        exact ⟨L.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.2⟩, rfl⟩
    rw [hfilt, ← hfin, hcard_ker]
  -- Double counting over `(L, v) ∈ HomCS × S` with `L v = 0`:
  have hdouble : (∑ L : HomCS, (S.filter fun v => L v = 0).card) * 2 ^ s =
      S.card * Fintype.card HomCS := by
    have hswap : ∑ L : HomCS, (S.filter fun v => L v = 0).card =
        ∑ v ∈ S, (Finset.univ.filter fun L : HomCS => L v = 0).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.sum_mul]
    have hterm : ∀ v ∈ S, (Finset.univ.filter fun L : HomCS => L v = 0).card * 2 ^ s =
        Fintype.card HomCS := fun v hv => hker_card v (Finset.mem_filter.mp hv).2.1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hsum_lt : ∑ L : HomCS, (S.filter fun v => L v = 0).card < Fintype.card HomCS := by
    have hpos : 0 < 2 ^ s := Nat.pow_pos (by omega)
    have hposH : 0 < Fintype.card HomCS := Fintype.card_pos_iff.mpr ⟨0⟩
    have hmul_lt : (∑ L : HomCS, (S.filter fun v => L v = 0).card) * 2 ^ s <
        Fintype.card HomCS * 2 ^ s := by
      rw [hdouble, mul_comm (Fintype.card HomCS)]
      exact Nat.mul_lt_mul_of_pos_right hScard hposH
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have hex : ∃ L : HomCS, (S.filter fun v => L v = 0).card = 0 := by
    by_contra hall
    push Not at hall
    have hge : Fintype.card HomCS ≤ ∑ L : HomCS, (S.filter fun v => L v = 0).card := by
      calc Fintype.card HomCS = ∑ _L : HomCS, 1 := by simp
        _ ≤ ∑ L : HomCS, (S.filter fun v => L v = 0).card :=
            Finset.sum_le_sum fun L _ => Nat.pos_of_ne_zero (hall L)
    omega
  rcases hex with ⟨L, hL0⟩
  let C' : Submodule (ZMod 2) (Fin m → ZMod 2) := (LinearMap.ker L).map C.subtype
  refine ⟨C', ?_, ?_, ?_⟩
  · rintro _ ⟨u, _, rfl⟩; exact u.2
  · have hdim : Module.finrank (ZMod 2) C' = Module.finrank (ZMod 2) (LinearMap.ker L) :=
      finrank_map_eq_of_inj C.subtype Subtype.val_injective (LinearMap.ker L)
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hrange : Module.finrank (ZMod 2) (LinearMap.range L) ≤ s := by
      have := Submodule.finrank_le (LinearMap.range L)
      simpa using this
    omega
  · intro v hv hvne
    rcases hv with ⟨u, huKer, rfl⟩
    change r + 1 ≤ hammingWeight u.1
    by_contra hlt
    push Not at hlt
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvne, by omega⟩
    have huFilt : u ∈ S.filter fun w => L w = 0 := Finset.mem_filter.mpr ⟨huS, huKer⟩
    have hpos : 0 < (S.filter fun w => L w = 0).card := Finset.card_pos.mpr ⟨u, huFilt⟩
    omega

/-! ### 1.2 Pure-Integer Johnson Constant-Weight Bound & Elias–Bassalygo -/

/-- Exact Hamming-weight inner-product identity over `𝔽₂`: for any `x, y : Fin m → ZMod 2`,
`wt(x + y) + 2 * |{i | x i ≠ 0 ∧ y i ≠ 0}| = wt(x) + wt(y)`. -/
lemma hammingWeight_add_add_two_overlap {m : ℕ} (x y : Fin m → ZMod 2) :
    hammingWeight (x + y) + 2 * (Finset.univ.filter fun i : Fin m => x i ≠ 0 ∧ y i ≠ 0).card =
      hammingWeight x + hammingWeight y := by
  unfold hammingWeight
  simp only [Finset.card_filter]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if x i + y i ≠ 0 then 1 else 0) + 2 * (if x i ≠ 0 ∧ y i ≠ 0 then 1 else 0) =
    (if x i ≠ 0 then 1 else 0) + (if y i ≠ 0 then 1 else 0)
  rcases z2_eq_zero_or_one (x i) with hx | hx <;> rcases z2_eq_zero_or_one (y i) with hy | hy <;>
    rw [hx, hy] <;> decide

/-- Pure-`ℕ` Cauchy–Schwarz on `Fin m`: `(∑ i, f i) ^ 2 ≤ m * ∑ i, (f i) ^ 2`. -/
lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have hZ : ((∑ i ∈ s, f i : ℕ) : ℤ) ^ 2 ≤ (s.card : ℤ) * (∑ i ∈ s, f i ^ 2 : ℕ) := by
    have hnonneg : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
        2 * ((s.card : ℤ) * (∑ i ∈ s, (f i : ℤ) ^ 2) - (∑ i ∈ s, (f i : ℤ)) ^ 2) := by
      have h1 : ∀ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
          (s.card : ℤ) * (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ)) +
            ∑ j ∈ s, (f j : ℤ) ^ 2 := by
        intro i _
        have hsub : ∀ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
            (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (f j : ℤ) + (f j : ℤ) ^ 2 := fun j _ => by ring
        rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hmid : ∑ i ∈ s, 2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ)) =
          2 * (∑ i ∈ s, (f i : ℤ)) ^ 2 := by
        rw [← Finset.sum_mul]
        have h2 : ∑ i ∈ s, 2 * (f i : ℤ) = 2 * ∑ i ∈ s, (f i : ℤ) := by rw [← Finset.mul_sum]
        rw [h2]; ring
      rw [hmid]; ring
    rw [hexp] at hnonneg
    push_cast
    linarith
  exact_mod_cast hZ

/-- **Exact Pure-Integer Johnson Bound (`johnson_constant_weight_bound`):**
For ANY set `B` of binary vectors of length `m`, constant Hamming weight `w`, and pairwise
Hamming distance `≥ d`, we have:
`B.card * (m * d) ≤ B.card * (2 * w * (m - w)) + m * d`.
In particular, whenever `2 * w * (m - w) < m * d`, **`B.card ≤ m * d`**! -/
theorem johnson_constant_weight_bound {m w d : ℕ}
    (B : Finset (Fin m → ZMod 2))
    (hw : ∀ x ∈ B, hammingWeight x = w)
    (hd : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → d ≤ hammingWeight (x + y)) :
    B.card * (m * d) ≤ B.card * (2 * w * (m - w)) + m * d := by
  classical
  by_cases hB0 : B.card = 0
  · simp [hB0]
  have hw_le : w ≤ m := by
    rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hB0) with ⟨x, hx⟩
    rw [← hw x hx]
    unfold hammingWeight
    exact le_trans (Finset.card_le_univ _) (by simp)
  -- Column weights `c i := |{x ∈ B | x i ≠ 0}|`:
  let c : Fin m → ℕ := fun i => (B.filter fun x => x i ≠ 0).card
  have hsum_c : ∑ i : Fin m, c i = B.card * w := by
    have hswap : ∑ i : Fin m, c i = ∑ x ∈ B, hammingWeight x := by
      simp_rw [c, hammingWeight, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.sum_congr rfl fun x hx => hw x hx, Finset.sum_const, smul_eq_mul]
  -- Pairwise overlap sum `O := ∑_{x ∈ B} ∑_{y ∈ B, y ≠ x} |{i | x i ≠ 0 ∧ y i ≠ 0}|`:
  let ov : (Fin m → ZMod 2) → (Fin m → ZMod 2) → ℕ :=
    fun x y => (Finset.univ.filter fun i : Fin m => x i ≠ 0 ∧ y i ≠ 0).card
  -- Total overlap over ALL pairs `(x, y) ∈ B × B` equals `∑ i, (c i)^2`:
  have hsum_ov_all : ∑ x ∈ B, ∑ y ∈ B, ov x y = ∑ i : Fin m, c i ^ 2 := by
    have h1 : ∑ x ∈ B, ∑ y ∈ B, ov x y =
        ∑ i : Fin m, ∑ x ∈ B, ∑ y ∈ B, (if x i ≠ 0 ∧ y i ≠ 0 then (1 : ℕ) else 0) := by
      calc ∑ x ∈ B, ∑ y ∈ B, ov x y
          = ∑ x ∈ B, ∑ y ∈ B, ∑ i : Fin m, (if x i ≠ 0 ∧ y i ≠ 0 then (1 : ℕ) else 0) := by
              simp_rw [ov, Finset.card_filter]
        _ = ∑ x ∈ B, ∑ i : Fin m, ∑ y ∈ B, (if x i ≠ 0 ∧ y i ≠ 0 then (1 : ℕ) else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : Fin m, ∑ x ∈ B, ∑ y ∈ B, (if x i ≠ 0 ∧ y i ≠ 0 then (1 : ℕ) else 0) :=
              Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfac : ∑ x ∈ B, ∑ y ∈ B, (if x i ≠ 0 ∧ y i ≠ 0 then (1 : ℕ) else 0) =
        (∑ x ∈ B, if x i ≠ 0 then 1 else 0) * (∑ y ∈ B, if y i ≠ 0 then 1 else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hx : x i ≠ 0 <;> by_cases hy : y i ≠ 0 <;> simp [hx, hy]
    rw [hfac, sq]
    simp [c, Finset.card_filter]
  -- Upper bound on `2 * ∑_{x ∈ B} ∑_{y ∈ B} ov x y` in `ℤ`:
  have hdiag : ∀ x ∈ B, ov x x = w := by
    intro x hx
    have : ov x x = hammingWeight x := by
      unfold ov hammingWeight; congr 1; ext i; simp
    rw [this, hw x hx]
  have hpair_ub : ∀ x ∈ B, ∀ y ∈ B,
      (2 * (ov x y : ℤ)) ≤ (2 * (w : ℤ) - (d : ℤ)) + if x = y then (d : ℤ) else 0 := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; rw [hdiag x hx]; simp
    · simp only [hxy, ↓reduceIte, add_zero]
      have h1 := hammingWeight_add_add_two_overlap x y
      rw [hw x hx, hw y hy] at h1
      have h2 := hd x hx y hy hxy
      change hammingWeight (x + y) + 2 * ov x y = w + w at h1
      omega
  have hub_Z : (2 : ℤ) * (∑ i : Fin m, (c i : ℤ) ^ 2) ≤
      (B.card : ℤ) * (B.card : ℤ) * (2 * (w : ℤ) - (d : ℤ)) + (B.card : ℤ) * (d : ℤ) := by
    have hcast : (∑ i : Fin m, (c i : ℤ) ^ 2) = ∑ x ∈ B, ∑ y ∈ B, (ov x y : ℤ) := by
      exact_mod_cast hsum_ov_all.symm
    rw [hcast, Finset.mul_sum]
    calc ∑ x ∈ B, (2 : ℤ) * ∑ y ∈ B, (ov x y : ℤ)
        = ∑ x ∈ B, ∑ y ∈ B, (2 * (ov x y : ℤ)) := by
            refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      _ ≤ ∑ x ∈ B, ∑ y ∈ B, ((2 * (w : ℤ) - (d : ℤ)) + if x = y then (d : ℤ) else 0) :=
            Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpair_ub x hx y hy
      _ = ∑ x ∈ B, ((B.card : ℤ) * (2 * (w : ℤ) - (d : ℤ)) + (d : ℤ)) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq]
            simp only [hx, ↓reduceIte]
      _ = (B.card : ℤ) * (B.card : ℤ) * (2 * (w : ℤ) - (d : ℤ)) + (B.card : ℤ) * (d : ℤ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
                nsmul_eq_mul]
            ring
  -- Combine with Cauchy–Schwarz `(B.card * w)^2 ≤ m * ∑ c_i^2`:
  have hcs_N := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin m)) c
  rw [Finset.card_univ, Fintype.card_fin, hsum_c] at hcs_N
  have hcs_Z : ((B.card : ℤ) * (w : ℤ)) ^ 2 ≤ (m : ℤ) * ∑ i : Fin m, (c i : ℤ) ^ 2 := by
    exact_mod_cast hcs_N
  have hmul_ub : (2 : ℤ) * ((B.card : ℤ) * (w : ℤ)) ^ 2 ≤
      (m : ℤ) * ((B.card : ℤ) * (B.card : ℤ) * (2 * (w : ℤ) - (d : ℤ)) + (B.card : ℤ) * (d : ℤ)) := by
    have hm0 : (0 : ℤ) ≤ m := Nat.cast_nonneg m
    have h1 := mul_le_mul_of_nonneg_left hub_Z hm0
    linarith
  have hBpos : (0 : ℤ) < B.card := by exact_mod_cast Nat.pos_of_ne_zero hB0
  have hfinal_Z : (B.card : ℤ) * ((m : ℤ) * (d : ℤ)) ≤
      (B.card : ℤ) * (2 * (w : ℤ) * ((m : ℤ) - (w : ℤ))) + (m : ℤ) * (d : ℤ) := by
    nlinarith
  have hmw : ((m - w : ℕ) : ℤ) = (m : ℤ) - (w : ℤ) := Nat.cast_sub hw_le
  rw [← hmw] at hfinal_Z
  exact_mod_cast hfinal_Z

/-- **Pure-Integer Elias–Bassalygo Bound (`elias_bassalygo_johnson_floor`):**
For ANY binary linear code `C' ≤ (Fin m → ZMod 2)` of minimum distance `≥ d` and ANY integer
weight `w ≤ m` strictly below the Johnson radius (`2 * w * (m - w) < m * d`):
**`2 ^ finrank(C') * m.choose w ≤ m * d * 2 ^ m`**! -/
theorem elias_bassalygo_johnson_floor {m w d : ℕ}
    (C' : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hd : ∀ v ∈ C', v ≠ 0 → d ≤ hammingWeight v)
    (_hw_le : w ≤ m)
    (hjohnson : 2 * w * (m - w) < m * d) :
    2 ^ Module.finrank (ZMod 2) C' * m.choose w ≤ m * d * 2 ^ m := by
  classical
  let Cset : Finset (Fin m → ZMod 2) := Finset.univ.filter fun c => c ∈ C'
  have hCcard : Cset.card = 2 ^ Module.finrank (ZMod 2) C' := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥C')
    rw [ZMod.card 2] at h1
    rw [← h1, ← Finset.card_univ]
    refine Finset.card_bij (fun c hc => ⟨c, (Finset.mem_filter.mp hc).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun c _ => ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩)
  -- For each `c : Fin m → ZMod 2`, the sphere `{z | wt(z + c) = w}` has exact size `m.choose w`:
  have hsphere_card : ∀ c : Fin m → ZMod 2,
      (Finset.univ.filter fun z : Fin m → ZMod 2 => hammingWeight (z + c) = w).card = m.choose w := by
    intro c
    have hpow : (Finset.powersetCard w (Finset.univ : Finset (Fin m))).card = m.choose w := by simp
    rw [← hpow]
    refine Finset.card_bij
      (fun z _ => Finset.univ.filter fun i : Fin m => (z + c) i ≠ 0) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ] at hz ⊢
      exact hz
    · intro z₁ _ z₂ _ hEq
      ext i
      have hi : (z₁ + c) i ≠ 0 ↔ (z₂ + c) i ≠ 0 := by
        have hmem := Finset.ext_iff.mp hEq i
        simpa using hmem
      have hadd : (z₁ + c) i = (z₂ + c) i := by
        rcases z2_eq_zero_or_one ((z₁ + c) i) with h1 | h1 <;>
        rcases z2_eq_zero_or_one ((z₂ + c) i) with h2 | h2 <;> simp_all
      simp only [Pi.add_apply] at hadd
      calc z₁ i = (z₁ i + c i) + c i := by rw [add_assoc, z2_add_self, add_zero]
        _ = (z₂ i + c i) + c i := by rw [hadd]
        _ = z₂ i := by rw [add_assoc, z2_add_self, add_zero]
    · intro S hS
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      let v : Fin m → ZMod 2 := fun i => if i ∈ S then 1 else 0
      refine ⟨v + c, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hvc : (v + c) + c = v := by ext i; simp [add_assoc]
        rw [hvc]
        unfold hammingWeight
        have hEq : (Finset.univ.filter fun i : Fin m => v i ≠ 0) = S := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, v]
          split_ifs with hi <;> simp [hi]
        rw [hEq, hS]
      · ext i
        have hvc : ((v + c) + c) i = v i := by simp [add_assoc]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hvc, v]
        split_ifs with hi <;> simp [hi]
  -- For each `z : Fin m → ZMod 2`, `{z + c | c ∈ C', wt(z + c) = w}` has size `≤ m * d` by Johnson:
  have hfiber_le : ∀ z : Fin m → ZMod 2,
      (Cset.filter fun c => hammingWeight (z + c) = w).card ≤ m * d := by
    intro z
    let Bz : Finset (Fin m → ZMod 2) := (Cset.filter fun c => hammingWeight (z + c) = w).image (fun c => z + c)
    have hinj : Function.Injective (fun c : Fin m → ZMod 2 => z + c) := by
      intro c₁ c₂ h
      dsimp only at h
      calc c₁ = z + (z + c₁) := by ext i; simp [← add_assoc]
        _ = z + (z + c₂) := by rw [h]
        _ = c₂ := by ext i; simp [← add_assoc]
    have hcard_eq : Bz.card = (Cset.filter fun c => hammingWeight (z + c) = w).card :=
      Finset.card_image_of_injective _ hinj
    rw [← hcard_eq]
    have hJ := johnson_constant_weight_bound (w := w) (d := d) Bz
      (fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨c, hc, rfl⟩
        exact (Finset.mem_filter.mp hc).2)
      (fun x hx y hy hxy => by
        rcases Finset.mem_image.mp hx with ⟨c₁, hc₁, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨c₂, hc₂, rfl⟩
        have hc₁C : c₁ ∈ C' := (Finset.mem_filter.mp (Finset.mem_filter.mp hc₁).1).2
        have hc₂C : c₂ ∈ C' := (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).1).2
        have hsum : (z + c₁) + (z + c₂) = c₁ + c₂ := by
          ext i; simp only [Pi.add_apply]; ring_nf; simp [z2_two_eq_zero]
        rw [hsum]
        have hne : c₁ + c₂ ≠ 0 := by
          intro h0; apply hxy
          have hcEq : c₁ = c₂ := by
            ext i; exact (z2_eq_iff_add_eq_zero _ _).mpr (congrFun h0 i)
          rw [hcEq]
        exact hd (c₁ + c₂) (Submodule.add_mem C' hc₁C hc₂C) hne)
    -- `Bz.card * (m * d) ≤ Bz.card * (2 * w * (m - w)) + m * d` with `2 * w * (m - w) < m * d`:
    have hdiff : Bz.card * (m * d - 2 * w * (m - w)) ≤ m * d := by
      rw [Nat.mul_sub_left_distrib]
      exact Nat.sub_le_of_le_add (by linarith)
    have hpos : 1 ≤ m * d - 2 * w * (m - w) := by omega
    calc Bz.card = Bz.card * 1 := (Nat.mul_one _).symm
      _ ≤ Bz.card * (m * d - 2 * w * (m - w)) := Nat.mul_le_mul_left _ hpos
      _ ≤ m * d := hdiff
  -- Double count pairs `(c, z) ∈ Cset × univ` with `wt(z + c) = w`:
  have hdouble : Cset.card * m.choose w =
      ∑ z : Fin m → ZMod 2, (Cset.filter fun c => hammingWeight (z + c) = w).card := by
    calc Cset.card * m.choose w
        = ∑ c ∈ Cset, m.choose w := by simp
      _ = ∑ c ∈ Cset, (Finset.univ.filter fun z : Fin m → ZMod 2 => hammingWeight (z + c) = w).card :=
          Finset.sum_congr rfl fun c _ => (hsphere_card c).symm
      _ = ∑ c ∈ Cset, ∑ z : Fin m → ZMod 2, (if hammingWeight (z + c) = w then 1 else 0) := by
          simp_rw [Finset.card_filter]
      _ = ∑ z : Fin m → ZMod 2, ∑ c ∈ Cset, (if hammingWeight (z + c) = w then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ z : Fin m → ZMod 2, (Cset.filter fun c => hammingWeight (z + c) = w).card := by
          simp_rw [Finset.card_filter]
  rw [← hCcard, hdouble]
  calc ∑ z : Fin m → ZMod 2, (Cset.filter fun c => hammingWeight (z + c) = w).card
      ≤ ∑ _z : Fin m → ZMod 2, (m * d) := Finset.sum_le_sum fun z _ => hfiber_le z
    _ = Fintype.card (Fin m → ZMod 2) * (m * d) := by simp
    _ = m * d * 2 ^ m := by simp [Fintype.card_pi, ZMod.card, mul_comm]

/-! ### 1.3 Mode Bound `10 ^ m ≤ (m + 1) * choose(m, m / 10) * 9 ^ (m - m / 10)` & `deg ≤ 2` Elias–Bassalygo Floor (Asymptotic Slope `92/41 ≈ 2.2439`) -/

lemma choose_mul_9_pow_le_mode (m i : ℕ) (hi : i ≤ m) :
    m.choose i * 9 ^ (m - i) ≤ m.choose (m / 10) * 9 ^ (m - m / 10) := by
  let t := m / 10
  have hstep_up : ∀ j, j < t → m.choose j * 9 ^ (m - j) ≤ m.choose (j + 1) * 9 ^ (m - (j + 1)) := by
    intro j hj
    have hjm : j < m := by omega
    have hpow : 9 ^ (m - j) = 9 * 9 ^ (m - (j + 1)) := by
      rw [← pow_succ']; congr 1; omega
    have hch : m.choose (j + 1) * (j + 1) = m.choose j * (m - j) :=
      Nat.choose_succ_right_eq m j
    have h9 : 9 * (j + 1) ≤ m - j := by omega
    rw [hpow]
    have hmul : (m.choose j * (9 * 9 ^ (m - (j + 1)))) * (j + 1) ≤
        (m.choose (j + 1) * 9 ^ (m - (j + 1))) * (j + 1) := by
      calc (m.choose j * (9 * 9 ^ (m - (j + 1)))) * (j + 1)
          = m.choose j * (9 * (j + 1)) * 9 ^ (m - (j + 1)) := by ring
        _ ≤ m.choose j * (m - j) * 9 ^ (m - (j + 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h9)
        _ = (m.choose (j + 1) * (j + 1)) * 9 ^ (m - (j + 1)) := by rw [← hch]
        _ = (m.choose (j + 1) * 9 ^ (m - (j + 1))) * (j + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j)
  have hstep_down : ∀ j, t ≤ j → j < m →
      m.choose (j + 1) * 9 ^ (m - (j + 1)) ≤ m.choose j * 9 ^ (m - j) := by
    intro j htj hjm
    have hpow : 9 ^ (m - j) = 9 * 9 ^ (m - (j + 1)) := by
      rw [← pow_succ']; congr 1; omega
    have hch : m.choose (j + 1) * (j + 1) = m.choose j * (m - j) :=
      Nat.choose_succ_right_eq m j
    have h9 : m - j ≤ 9 * (j + 1) := by omega
    rw [hpow]
    have hmul : (m.choose (j + 1) * 9 ^ (m - (j + 1))) * (j + 1) ≤
        (m.choose j * (9 * 9 ^ (m - (j + 1)))) * (j + 1) := by
      calc (m.choose (j + 1) * 9 ^ (m - (j + 1))) * (j + 1)
          = (m.choose (j + 1) * (j + 1)) * 9 ^ (m - (j + 1)) := by ring
        _ = m.choose j * (m - j) * 9 ^ (m - (j + 1)) := by rw [hch]
        _ ≤ m.choose j * (9 * (j + 1)) * 9 ^ (m - (j + 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h9)
        _ = (m.choose j * (9 * 9 ^ (m - (j + 1)))) * (j + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j)
  by_cases hit : i ≤ t
  · have hup : ∀ d, i + d ≤ t → m.choose i * 9 ^ (m - i) ≤ m.choose (i + d) * 9 ^ (m - (i + d)) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih => intro hle; exact le_trans (ih (by omega)) (hstep_up (i + d) (by omega))
    have h := hup (t - i) (by omega)
    rw [Nat.add_sub_cancel' hit] at h; exact h
  · have hdn : ∀ d, t + d ≤ m → m.choose (t + d) * 9 ^ (m - (t + d)) ≤ m.choose t * 9 ^ (m - t) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih => intro hle; exact le_trans (hstep_down (t + d) (by omega) (by omega)) (ih (by omega))
    have h := hdn (i - t) (by omega)
    rw [Nat.add_sub_cancel' (by omega : t ≤ i)] at h; exact h

lemma pow_10_le_mode (m : ℕ) :
    10 ^ m ≤ (m + 1) * (m.choose (m / 10) * 9 ^ (m - m / 10)) := by
  have hbin : 10 ^ m = ∑ i ∈ Finset.range (m + 1), m.choose i * 9 ^ (m - i) := by
    have h := add_pow (1 : ℕ) 9 m
    simp only [one_pow, one_mul, Nat.cast_id] at h
    calc 10 ^ m = (1 + 9) ^ m := rfl
      _ = ∑ i ∈ Finset.range (m + 1), 9 ^ (m - i) * m.choose i := h
      _ = ∑ i ∈ Finset.range (m + 1), m.choose i * 9 ^ (m - i) :=
          Finset.sum_congr rfl fun i _ => by ring
  rw [hbin]
  calc ∑ i ∈ Finset.range (m + 1), m.choose i * 9 ^ (m - i)
      ≤ ∑ _i ∈ Finset.range (m + 1), (m.choose (m / 10) * 9 ^ (m - m / 10)) :=
        Finset.sum_le_sum fun i hi =>
          choose_mul_9_pow_le_mode m i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    _ = (m + 1) * (m.choose (m / 10) * 9 ^ (m - m / 10)) := by simp

/-- Helper wrapper specializing `circuit_to_hankel_weight_code` to `IsDeg2Program` (`deg3GateCount = 0`). -/
lemma circuit_to_hankel_weight_code_deg2 {n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n))
    (hdeg2 : IsDeg2Program C.prog) :
    open Classical in
    ∃ C_code : Submodule (ZMod 2) (Fin C.mcSize → ZMod 2),
      2 * n - 1 ≤ Module.finrank (ZMod 2) C_code ∧
      ∀ r < n, (Finset.univ.filter fun v : Fin C.mcSize → ZMod 2 =>
        v ∈ C_code ∧ hammingWeight v ≤ r).card ≤ 4 ^ r := by
  classical
  have h0 : C.prog.deg3GateCount = 0 := MCProgram.deg3GateCount_eq_zero_of_isDeg2 hdeg2
  rcases circuit_to_hankel_weight_code hn C hC with ⟨C_code, hdim, hwt⟩
  have hm_eq : C.mcSize - C.prog.deg3GateCount = C.mcSize := by omega
  let e : (Fin (C.mcSize - C.prog.deg3GateCount) → ZMod 2) ≃ₗ[ZMod 2] (Fin C.mcSize → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hm_eq.symm)
  have he_wt : ∀ v : Fin (C.mcSize - C.prog.deg3GateCount) → ZMod 2, hammingWeight (e v) = hammingWeight v := by
    intro v
    unfold hammingWeight
    refine Finset.card_bij (fun i _ => finCongr hm_eq.symm i) ?_ ?_ ?_
    · intro i hi; simpa [e] using hi
    · intro i₁ _ i₂ _ h; exact (finCongr hm_eq.symm).injective h
    · intro j hj
      refine ⟨finCongr hm_eq j, ?_, by simp⟩
      simpa [e] using hj
  refine ⟨C_code.map e.toLinearMap, ?_, fun r hr => ?_⟩
  · have hdim_eq : Module.finrank (ZMod 2) (C_code.map e.toLinearMap) = Module.finrank (ZMod 2) C_code :=
      e.finrank_map_eq C_code
    omega
  · have hbij : (Finset.univ.filter fun v : Fin C.mcSize → ZMod 2 =>
          v ∈ C_code.map e.toLinearMap ∧ hammingWeight v ≤ r).card =
        (Finset.univ.filter fun v : Fin (C.mcSize - C.prog.deg3GateCount) → ZMod 2 =>
          v ∈ C_code ∧ hammingWeight v ≤ r).card := by
      refine Finset.card_bij (fun v _ => e.symm v) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rcases hv.1 with ⟨u, huC, rfl⟩
        refine ⟨by simpa using huC, ?_⟩
        simpa [he_wt u] using hv.2
      · intro v₁ _ v₂ _ h; exact e.symm.injective h
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact ⟨e u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, hu.1, rfl⟩, (he_wt u).symm ▸ hu.2⟩, by simp⟩
    rw [hbij]; exact hwt r hr

/-- **Track 1A Headline (`deg2_mc_elias_bassalygo_floor`):**
Combining `circuit_to_hankel_weight_code`, `exists_high_distance_subcode`, and
`elias_bassalygo_johnson_floor` at `w = m / 10`, `r = 9 * m / 50` upgrades Wave 40A's
`2.19169 n` to `10^m · 2^{2n - 1} ≤ (m + 1) m (r + 1) · 2^{m + 2r} · 9^{m - w}` (`≥ 2.2446 n - O(log n)`). -/
theorem deg2_mc_elias_bassalygo_floor {n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n))
    (hdeg2 : IsDeg2Program C.prog) (hm_pos : 1 ≤ C.mcSize) (hr_lt : 9 * C.mcSize / 50 < n) :
    let m := C.mcSize
    let w := m / 10
    let r := 9 * m / 50
    10 ^ m * 2 ^ (2 * n - 1) ≤ (m + 1) * m * (r + 1) * 2 ^ (m + 2 * r) * 9 ^ (m - w) := by
  classical
  intro m w r
  rcases circuit_to_hankel_weight_code_deg2 hn C hC hdeg2 with ⟨C_code, hdim, hwt⟩
  -- Strict bound on nonzero codewords of weight `≤ r`: `|{v ∈ C_code | v ≠ 0, wt v ≤ r}| < 2^(2r)`
  have hfew : (Finset.univ.filter fun v : Fin m → ZMod 2 =>
      v ∈ C_code ∧ v ≠ 0 ∧ hammingWeight v ≤ r).card < 2 ^ (2 * r) := by
    have hle := hwt r hr_lt
    have hzero_mem : (0 : Fin m → ZMod 2) ∈
        (Finset.univ.filter fun v : Fin m → ZMod 2 => v ∈ C_code ∧ hammingWeight v ≤ r) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Submodule.zero_mem C_code, ?_⟩
      unfold hammingWeight; simp
    have hsplit : (Finset.univ.filter fun v : Fin m → ZMod 2 =>
          v ∈ C_code ∧ v ≠ 0 ∧ hammingWeight v ≤ r).card + 1 =
        (Finset.univ.filter fun v : Fin m → ZMod 2 =>
          v ∈ C_code ∧ hammingWeight v ≤ r).card := by
      have hdisj : Disjoint
          (Finset.univ.filter fun v : Fin m → ZMod 2 => v ∈ C_code ∧ v ≠ 0 ∧ hammingWeight v ≤ r)
          ({0} : Finset (Fin m → ZMod 2)) := by
        rw [Finset.disjoint_singleton_right]
        simp
      have hunion : (Finset.univ.filter fun v : Fin m → ZMod 2 =>
            v ∈ C_code ∧ v ≠ 0 ∧ hammingWeight v ≤ r) ∪ {0} =
          (Finset.univ.filter fun v : Fin m → ZMod 2 =>
            v ∈ C_code ∧ hammingWeight v ≤ r) := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro (⟨h1, _, h3⟩ | rfl)
          · exact ⟨h1, h3⟩
          · exact (Finset.mem_filter.mp hzero_mem).2
        · rintro ⟨h1, h2⟩
          by_cases hv : v = 0
          · right; exact hv
          · left; exact ⟨h1, hv, h2⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    have h4 : 4 ^ r = 2 ^ (2 * r) := by rw [pow_mul]; rfl
    have hle' : (Finset.univ.filter fun v : Fin m → ZMod 2 =>
        v ∈ C_code ∧ hammingWeight v ≤ r).card ≤ 2 ^ (2 * r) := by
      simpa only [m, h4] using hle
    omega
  rcases exists_high_distance_subcode C_code hfew with ⟨C', _, hdim', hdist'⟩
  -- Check Johnson condition `2 * w * (m - w) < m * (r + 1)`:
  have hjohnson : 2 * w * (m - w) < m * (r + 1) := by
    set u := m % 10
    have hm_decomp : m = 10 * w + u := (Nat.div_add_mod m 10).symm
    have hmw : m - w = 9 * w + u := by omega
    have h100_aux : 100 * w * (9 * w + u) ≤ 9 * (10 * w + u) * (10 * w + u) := by nlinarith
    have h100 : 100 * w * (m - w) ≤ 9 * m * m := by
      rw [hmw]; conv_rhs => rw [hm_decomp]
      exact h100_aux
    have h50 : 9 * m < 50 * (r + 1) := by dsimp only [r]; omega
    have h50m : 9 * m * m < 50 * m * (r + 1) := by nlinarith
    have h100_lt : 50 * (2 * w * (m - w)) < 50 * (m * (r + 1)) := by
      have hL : 50 * (2 * w * (m - w)) = 100 * w * (m - w) := by ring
      have hR : 50 * (m * (r + 1)) = 50 * m * (r + 1) := by ring
      rw [hL, hR]; exact lt_of_le_of_lt h100 h50m
    exact Nat.lt_of_mul_lt_mul_left h100_lt
  have hEB := elias_bassalygo_johnson_floor C' hdist' (Nat.div_le_self m 10) hjohnson
  have hpow2_le : 2 ^ (2 * n - 1) ≤ 2 ^ Module.finrank (ZMod 2) C' * 2 ^ (2 * r) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hmode := pow_10_le_mode m
  calc 10 ^ m * 2 ^ (2 * n - 1)
      ≤ ((m + 1) * (m.choose w * 9 ^ (m - w))) * (2 ^ Module.finrank (ZMod 2) C' * 2 ^ (2 * r)) :=
        Nat.mul_le_mul hmode hpow2_le
    _ = (m + 1) * (2 ^ Module.finrank (ZMod 2) C' * m.choose w) * 2 ^ (2 * r) * 9 ^ (m - w) := by
        ring
    _ ≤ (m + 1) * (m * (r + 1) * 2 ^ m) * 2 ^ (2 * r) * 9 ^ (m - w) := by
        gcongr
    _ = (m + 1) * m * (r + 1) * (2 ^ m * 2 ^ (2 * r)) * 9 ^ (m - w) := by ring
    _ = (m + 1) * m * (r + 1) * 2 ^ (m + 2 * r) * 9 ^ (m - w) := by rw [pow_add]

/-- **Track 1A Linear Corollary (`deg2_mc_elias_bassalygo_linear`):**
Every arbitrary-depth non-bilinear `deg ≤ 2` circuit computing `Mul_n` (`n ≥ 1`) satisfies
**`92 * n ≤ 41 * C.mcSize + 138 * Nat.clog 2 (C.mcSize + 1) + 184`**
(i.e. **`MC_{deg ≤ 2}(Mul_n) ≥ (92/41) n - O(log n) ≈ 2.24390 n > 2.242 n`**!). -/
theorem deg2_mc_elias_bassalygo_linear {n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n))
    (hdeg2 : IsDeg2Program C.prog) :
    92 * n ≤ 41 * C.mcSize + 138 * Nat.clog 2 (C.mcSize + 1) + 184 := by
  let m := C.mcSize
  by_cases hm0 : m = 0
  · -- If `m = 0`, even `1 ≤ 2n - 1 ≤ finrank C_code ≤ m = 0`, contradiction!
    have h0 : C.prog.deg3GateCount = 0 := MCProgram.deg3GateCount_eq_zero_of_isDeg2 hdeg2
    rcases circuit_to_hankel_weight_code hn C hC with ⟨C_code, hdim, _⟩
    have hle : Module.finrank (ZMod 2) C_code ≤ m - C.prog.deg3GateCount := by
      simpa using Submodule.finrank_le C_code
    omega
  by_cases hbig : n ≤ 9 * m / 50
  · -- Then `50 * n ≤ 9 * m`, so `92 * n ≤ 41 * m` holds with massive room!
    omega
  push Not at hbig
  have hEB := deg2_mc_elias_bassalygo_floor hn C hC hdeg2 (by omega) hbig
  dsimp only at hEB
  let w := m / 10
  let r := 9 * m / 50
  let L := Nat.clog 2 (m + 1)
  have hL : m + 1 ≤ 2 ^ L := Nat.le_pow_clog (by omega) (m + 1)
  have hpoly : (m + 1) * m * (r + 1) ≤ 2 ^ (3 * L) := by
    have h1 : m ≤ 2 ^ L := le_trans (Nat.le_succ m) hL
    have h2 : r + 1 ≤ 2 ^ L := le_trans (by omega : r + 1 ≤ m + 1) hL
    calc (m + 1) * m * (r + 1) ≤ 2 ^ L * 2 ^ L * 2 ^ L := by gcongr
      _ = 2 ^ (3 * L) := by rw [← pow_add, ← pow_add]; congr 1; omega
  -- Raise `hEB` to the 50th power to clear `m / 10` and `9 * m / 50`:
  have h50 : (10 ^ 50) ^ m * 2 ^ (50 * (2 * n - 1)) ≤
      2 ^ (50 * (3 * L + 3)) * (2 ^ 68 * 9 ^ 45) ^ m := by
    have hpow50 := Nat.pow_le_pow_left hEB 50
    have h9_45 : 9 ^ 45 ≤ 2 ^ 150 := by norm_num
    have hmw50 : 50 * (m - w) ≤ 45 * m + 45 := by omega
    have hmr50 : 50 * (m + 2 * r) ≤ 68 * m := by omega
    have h9_le : (9 ^ (m - w)) ^ 50 ≤ 2 ^ 150 * (9 ^ 45) ^ m := by
      calc (9 ^ (m - w)) ^ 50 = 9 ^ (50 * (m - w)) := by rw [← pow_mul, mul_comm]
        _ ≤ 9 ^ (45 * m + 45) := Nat.pow_le_pow_right (by omega) hmw50
        _ = 9 ^ 45 * (9 ^ 45) ^ m := by rw [pow_add, pow_mul, mul_comm]
        _ ≤ 2 ^ 150 * (9 ^ 45) ^ m := Nat.mul_le_mul_right _ h9_45
    have h2_le : (2 ^ (m + 2 * r)) ^ 50 ≤ (2 ^ 68) ^ m := by
      calc (2 ^ (m + 2 * r)) ^ 50 = 2 ^ (50 * (m + 2 * r)) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (68 * m) := Nat.pow_le_pow_right (by omega) hmr50
        _ = (2 ^ 68) ^ m := by rw [pow_mul]
    have hp_le : ((m + 1) * m * (r + 1)) ^ 50 ≤ 2 ^ (50 * (3 * L)) := by
      calc ((m + 1) * m * (r + 1)) ^ 50 ≤ (2 ^ (3 * L)) ^ 50 := Nat.pow_le_pow_left hpoly 50
        _ = 2 ^ (50 * (3 * L)) := by rw [← pow_mul, mul_comm]
    calc (10 ^ 50) ^ m * 2 ^ (50 * (2 * n - 1))
        = (10 ^ m * 2 ^ (2 * n - 1)) ^ 50 := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
      _ ≤ ((m + 1) * m * (r + 1) * 2 ^ (m + 2 * r) * 9 ^ (m - w)) ^ 50 := hpow50
      _ = ((m + 1) * m * (r + 1)) ^ 50 * (2 ^ (m + 2 * r)) ^ 50 * (9 ^ (m - w)) ^ 50 := by
          rw [mul_pow, mul_pow]
      _ ≤ 2 ^ (50 * (3 * L)) * (2 ^ 68) ^ m * (2 ^ 150 * (9 ^ 45) ^ m) := by gcongr
      _ = (2 ^ (50 * (3 * L)) * 2 ^ 150) * ((2 ^ 68) ^ m * (9 ^ 45) ^ m) := by ring
      _ = 2 ^ (50 * (3 * L + 3)) * (2 ^ 68 * 9 ^ 45) ^ m := by
          rw [← pow_add, ← mul_pow]
          have hadd : 50 * (3 * L) + 150 = 50 * (3 * L + 3) := by omega
          rw [hadd]
  -- Raise to the 23rd power and apply exact integer check `(2^68 * 9^45)^23 ≤ (10^50)^23 * 2^1025`:
  -- Factored form avoids exponents > 1150: `9^1035 ≤ 2^611 * 5^1150`!
  have hcert : (2 ^ 68 * 9 ^ 45) ^ 23 ≤ (10 ^ 50) ^ 23 * 2 ^ 1025 := by
    have h9 : 9 ^ 1035 ≤ 2 ^ 611 * 5 ^ 1150 := by norm_num
    have hL : (2 ^ 68 * 9 ^ 45) ^ 23 = 2 ^ 1564 * 9 ^ 1035 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    have hR : (10 ^ 50) ^ 23 * 2 ^ 1025 = 2 ^ 1564 * (2 ^ 611 * 5 ^ 1150) := by
      have h5023 : 50 * 23 = 1150 := by norm_num
      have h10 : (10 ^ 50) ^ 23 = 2 ^ 1150 * 5 ^ 1150 := by
        rw [← pow_mul, h5023, show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
      have hpow : 2 ^ 1150 * 2 ^ 1025 = 2 ^ 1564 * 2 ^ 611 := by
        rw [← pow_add, ← pow_add]
      rw [h10]
      calc 2 ^ 1150 * 5 ^ 1150 * 2 ^ 1025
          = (2 ^ 1150 * 2 ^ 1025) * 5 ^ 1150 := by ring
        _ = (2 ^ 1564 * 2 ^ 611) * 5 ^ 1150 := by rw [hpow]
        _ = 2 ^ 1564 * (2 ^ 611 * 5 ^ 1150) := by ring
    rw [hL, hR]
    exact Nat.mul_le_mul_left _ h9
  have h23 := Nat.pow_le_pow_left h50 23
  have hcomb : (10 ^ 50) ^ (23 * m) * 2 ^ (1150 * (2 * n - 1)) ≤
      (10 ^ 50) ^ (23 * m) * 2 ^ (1150 * (3 * L + 3) + 1025 * m) := by
    have hL1 : ((10 ^ 50) ^ m * 2 ^ (50 * (2 * n - 1))) ^ 23 =
        (10 ^ 50) ^ (23 * m) * 2 ^ (1150 * (2 * n - 1)) := by
      rw [mul_pow, ← pow_mul (10 ^ 50) m 23, ← pow_mul 2 (50 * (2 * n - 1)) 23]
      congr 2 <;> ring
    have hR1 : (2 ^ (50 * (3 * L + 3)) * (2 ^ 68 * 9 ^ 45) ^ m) ^ 23 =
        2 ^ (1150 * (3 * L + 3)) * ((2 ^ 68 * 9 ^ 45) ^ 23) ^ m := by
      rw [mul_pow, ← pow_mul 2 (50 * (3 * L + 3)) 23, ← pow_mul (2 ^ 68 * 9 ^ 45) m 23,
          ← pow_mul (2 ^ 68 * 9 ^ 45) 23 m]
      congr 2 <;> ring
    have hR2 : 2 ^ (1150 * (3 * L + 3)) * ((10 ^ 50) ^ 23 * 2 ^ 1025) ^ m =
        (10 ^ 50) ^ (23 * m) * 2 ^ (1150 * (3 * L + 3) + 1025 * m) := by
      rw [mul_pow, ← pow_mul (10 ^ 50) 23 m, ← pow_mul 2 1025 m,
          mul_left_comm, ← pow_add]
    calc (10 ^ 50) ^ (23 * m) * 2 ^ (1150 * (2 * n - 1))
        = ((10 ^ 50) ^ m * 2 ^ (50 * (2 * n - 1))) ^ 23 := hL1.symm
      _ ≤ (2 ^ (50 * (3 * L + 3)) * (2 ^ 68 * 9 ^ 45) ^ m) ^ 23 := h23
      _ = 2 ^ (1150 * (3 * L + 3)) * ((2 ^ 68 * 9 ^ 45) ^ 23) ^ m := hR1
      _ ≤ 2 ^ (1150 * (3 * L + 3)) * ((10 ^ 50) ^ 23 * 2 ^ 1025) ^ m := by gcongr
      _ = (10 ^ 50) ^ (23 * m) * 2 ^ (1150 * (3 * L + 3) + 1025 * m) := hR2
  have hpow2 := Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by omega : 0 < 10 ^ 50))
  have hexp : 1150 * (2 * n - 1) ≤ 1150 * (3 * L + 3) + 1025 * m :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow2
  dsimp only [m, L] at hexp
  omega

/-! ## Section 2: Track 1B — Elementary Fourier/Adjacency MRRW1 (Eventual `≥ (47/20) n`) & Track 1C — MacWilliams Moment Inequality (Slope `2 / (3 - log₂ 5) ≈ 2.94954`) -/

/-! ### 2.1 Elementary `𝔽₂` Character Orthogonality (Shared by MRRW1 and MacWilliams Moment) -/

/-- Additive character `χ_c(x) = (-1)^{⟨c, x⟩}` valued in `ℤ`. -/
def f2CharZ {m : ℕ} (c x : Fin m → ZMod 2) : ℤ :=
  if (∑ i : Fin m, c i * x i) = 0 then 1 else -1

lemma f2CharZ_zero_left {m : ℕ} (x : Fin m → ZMod 2) : f2CharZ 0 x = 1 := by
  simp [f2CharZ]

lemma f2CharZ_zero_right {m : ℕ} (c : Fin m → ZMod 2) : f2CharZ c 0 = 1 := by
  simp [f2CharZ]

lemma f2CharZ_comm {m : ℕ} (c x : Fin m → ZMod 2) : f2CharZ c x = f2CharZ x c := by
  unfold f2CharZ; congr 1
  exact congrArg (· = 0) (Finset.sum_congr rfl fun i _ => mul_comm (c i) (x i))

lemma f2CharZ_add_right {m : ℕ} (c x y : Fin m → ZMod 2) :
    f2CharZ c (x + y) = f2CharZ c x * f2CharZ c y := by
  unfold f2CharZ
  have hsum : ∑ i : Fin m, c i * (x + y) i =
      (∑ i : Fin m, c i * x i) + (∑ i : Fin m, c i * y i) := by
    simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hsum]
  rcases z2_eq_zero_or_one (∑ i : Fin m, c i * x i) with hx | hx <;>
  rcases z2_eq_zero_or_one (∑ i : Fin m, c i * y i) with hy | hy <;>
  simp [hx, hy]

lemma f2CharZ_add_left {m : ℕ} (c₁ c₂ x : Fin m → ZMod 2) :
    f2CharZ (c₁ + c₂) x = f2CharZ c₁ x * f2CharZ c₂ x := by
  rw [f2CharZ_comm (c₁ + c₂) x, f2CharZ_add_right x c₁ c₂, f2CharZ_comm x c₁, f2CharZ_comm x c₂]

lemma f2CharZ_single {m : ℕ} (c : Fin m → ZMod 2) (i : Fin m) :
    f2CharZ c (Pi.single i 1) = if c i = 0 then 1 else -1 := by
  unfold f2CharZ
  have hsum : ∑ j : Fin m, c j * (Pi.single i (1 : ZMod 2) : Fin m → ZMod 2) j = c i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hsum]

/-- **Character Orthogonality on Any Binary Linear Code `C`:**
`∑ c ∈ C, χ_c(u)` equals `|C|` if `u ∈ C^⊥`, and `0` otherwise (in particular, ALWAYS `≥ 0`!). -/
lemma sum_f2CharZ_subspace {m : ℕ} (C : Submodule (ZMod 2) (Fin m → ZMod 2))
    (u : Fin m → ZMod 2) :
    open Classical in
    ∑ c ∈ (Finset.univ.filter fun c : Fin m → ZMod 2 => c ∈ C), f2CharZ c u =
      if (∀ c ∈ C, ∑ i : Fin m, c i * u i = 0) then
        ((Finset.univ.filter fun c : Fin m → ZMod 2 => c ∈ C).card : ℤ)
      else 0 := by
  classical
  let Cset := Finset.univ.filter fun c : Fin m → ZMod 2 => c ∈ C
  split_ifs with horth
  · have h1 : ∀ c ∈ Cset, f2CharZ c u = 1 := fun c hc => by
      have hz := horth c (Finset.mem_filter.mp hc).2
      unfold f2CharZ; exact ite_eq_left_iff.mpr (fun h => absurd hz h)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  · push Not at horth
    rcases horth with ⟨c₀, hc₀C, hc₀ne⟩
    have hc₀1 : f2CharZ c₀ u = -1 := by unfold f2CharZ; rw [ite_eq_right_iff.mpr (fun h => absurd h hc₀ne)]
    have hshift : ∑ c ∈ Cset, f2CharZ c u = ∑ c ∈ Cset, f2CharZ (c + c₀) u := by
      refine Finset.sum_bij (fun c _ => c + c₀) ?_ ?_ ?_ (fun c _ => by
        rw [add_assoc, mod_z2_add_self, add_zero])
      · intro c hc
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Submodule.add_mem C (Finset.mem_filter.mp hc).2 hc₀C⟩
      · intro c₁ _ c₂ _ h
        calc c₁ = (c₁ + c₀) + c₀ := by rw [add_assoc, mod_z2_add_self, add_zero]
          _ = (c₂ + c₀) + c₀ := by rw [h]
          _ = c₂ := by rw [add_assoc, mod_z2_add_self, add_zero]
      · intro c hc
        refine ⟨c + c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Submodule.add_mem C (Finset.mem_filter.mp hc).2 hc₀C⟩, ?_⟩
        rw [add_assoc, mod_z2_add_self, add_zero]
    have hneg : ∑ c ∈ Cset, f2CharZ (c + c₀) u = - ∑ c ∈ Cset, f2CharZ c u := by
      have hterm : ∀ c ∈ Cset, f2CharZ (c + c₀) u = - f2CharZ c u := fun c _ => by
        rw [f2CharZ_add_left, hc₀1]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
    linarith

lemma sum_f2CharZ_subspace_nonneg {m : ℕ} (C : Submodule (ZMod 2) (Fin m → ZMod 2))
    (u : Fin m → ZMod 2) :
    open Classical in
    (0 : ℤ) ≤ ∑ c ∈ (Finset.univ.filter fun c : Fin m → ZMod 2 => c ∈ C), f2CharZ c u := by
  classical
  rw [sum_f2CharZ_subspace]
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

lemma card_filter_subspace_eq_pow_finrank {m : ℕ} (C : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    open Classical in
    (Finset.univ.filter fun c : Fin m → ZMod 2 => c ∈ C).card = 2 ^ Module.finrank (ZMod 2) C := by
  classical
  have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥C)
  rw [ZMod.card 2] at h1
  rw [← h1, ← Finset.card_univ]
  refine Finset.card_bij (fun c hc => ⟨c, (Finset.mem_filter.mp hc).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun c _ => ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩)

/-! ### 2.2 Track 1B — Elementary Samorodnitsky–Navon MRRW1 Linear-Code Bound (Eventual `≥ (47/20) n`) -/

/-- Adjacency operator `(A f)(x) = ∑_{i=1}^m f(x + e_i)` on the `m`-dimensional Hamming cube `ℚ`-valued. -/
def adjOp {m : ℕ} (f : (Fin m → ZMod 2) → ℚ) (x : Fin m → ZMod 2) : ℚ :=
  ∑ i : Fin m, f (x + Pi.single i 1)

/-- Fourier diagonalization of the Hamming-cube adjacency operator:
`∑_x (A f)(x) χ_c(x) = (m - 2 wt(c)) · ∑_x f(x) χ_c(x)`. -/
lemma sum_adjOp_mul_char {m : ℕ} (f : (Fin m → ZMod 2) → ℚ) (c : Fin m → ZMod 2) :
    ∑ x : Fin m → ZMod 2, adjOp f x * (f2CharZ c x : ℚ) =
      ((m : ℚ) - 2 * (hammingWeight c : ℚ)) * ∑ x : Fin m → ZMod 2, f x * (f2CharZ c x : ℚ) := by
  unfold adjOp
  have h1 : ∑ x : Fin m → ZMod 2, (∑ i : Fin m, f (x + Pi.single i 1)) * (f2CharZ c x : ℚ) =
      ∑ i : Fin m, ∑ x : Fin m → ZMod 2, f (x + Pi.single i 1) * (f2CharZ c x : ℚ) := by
    simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  rw [h1]
  have hshift : ∀ i : Fin m,
      ∑ x : Fin m → ZMod 2, f (x + Pi.single i 1) * (f2CharZ c x : ℚ) =
        (f2CharZ c (Pi.single i 1) : ℚ) * ∑ u : Fin m → ZMod 2, f u * (f2CharZ c u : ℚ) := by
    intro i
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun x _ => x + Pi.single i 1) (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ h => by
        calc x₁ = (x₁ + Pi.single i 1) + Pi.single i 1 := by rw [add_assoc, mod_z2_add_self, add_zero]
          _ = (x₂ + Pi.single i 1) + Pi.single i 1 := by rw [h]
          _ = x₂ := by rw [add_assoc, mod_z2_add_self, add_zero])
      (fun u _ => ⟨u + Pi.single i 1, Finset.mem_univ _, by rw [add_assoc, mod_z2_add_self, add_zero]⟩)
      (fun x _ => ?_)
    have hch : f2CharZ c (x + Pi.single i 1) = f2CharZ c x * f2CharZ c (Pi.single i 1) :=
      f2CharZ_add_right c x (Pi.single i 1)
    have hsq : (f2CharZ c (Pi.single i 1) : ℚ) * (f2CharZ c (Pi.single i 1) : ℚ) = 1 := by
      rw [f2CharZ_single]; split_ifs <;> norm_num
    rw [hch, Int.cast_mul]
    calc f (x + Pi.single i 1) * (f2CharZ c x : ℚ)
        = f (x + Pi.single i 1) * (f2CharZ c x : ℚ) *
            ((f2CharZ c (Pi.single i 1) : ℚ) * (f2CharZ c (Pi.single i 1) : ℚ)) := by rw [hsq, mul_one]
      _ = (f2CharZ c (Pi.single i 1) : ℚ) *
            (f (x + Pi.single i 1) * ((f2CharZ c x : ℚ) * (f2CharZ c (Pi.single i 1) : ℚ))) := by ring
  rw [Finset.sum_congr rfl fun i _ => hshift i, ← Finset.sum_mul]
  congr 1
  -- `∑ i, χ_c(e_i) = m - 2 * wt(c)`:
  have hchar_sum : ∑ i : Fin m, (f2CharZ c (Pi.single i 1) : ℚ) =
      (m : ℚ) - 2 * (hammingWeight c : ℚ) := by
    have hwt : (hammingWeight c : ℚ) = ∑ i : Fin m, if c i = 0 then (0 : ℚ) else 1 := by
      unfold hammingWeight
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp_all
    rw [hwt, Finset.mul_sum]
    have hm : (m : ℚ) = ∑ _i : Fin m, (1 : ℚ) := by simp
    rw [hm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [f2CharZ_single]; split_ifs <;> norm_num
  exact hchar_sum

/-- **Elementary MRRW1 Linear-Code Sub-Eigenfunction Bound (`mrrw1_subeigenfunction_bound`):**
Let `C' ≤ (Fin m → ZMod 2)` be ANY binary linear code of minimum distance `≥ d`.
For ANY nonnegative `f : (Fin m → ZMod 2) → ℚ` supported on `B(0, t)`, not identically zero,
satisfying `(A f)(x) ≥ lam * f(x)` pointwise with `lam > m - 2 * d`:
**`(2 ^ finrank(C') : ℚ) * (lam - (m - 2 * d)) ≤ (2 * d : ℚ) * |B(0, t)|`**! -/
theorem mrrw1_subeigenfunction_bound {m d t : ℕ}
    (C' : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hd : ∀ v ∈ C', v ≠ 0 → d ≤ hammingWeight v)
    (f : (Fin m → ZMod 2) → ℚ)
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_supp : ∀ x, t < hammingWeight x → f x = 0)
    (hf_ne : ∃ x, f x ≠ 0)
    (lam : ℚ)
    (heig : ∀ x, lam * f x ≤ adjOp f x)
    (hlam_gt : (m : ℚ) - 2 * (d : ℚ) < lam) :
    (2 ^ Module.finrank (ZMod 2) C' : ℚ) * (lam - ((m : ℚ) - 2 * (d : ℚ))) ≤
      (2 * (d : ℚ)) * ((Finset.univ.filter fun x : Fin m → ZMod 2 => hammingWeight x ≤ t).card : ℚ) := by
  classical
  let Cset := Finset.univ.filter fun c : Fin m → ZMod 2 => c ∈ C'
  let Bt := Finset.univ.filter fun x : Fin m → ZMod 2 => hammingWeight x ≤ t
  let g : (Fin m → ZMod 2) → ℚ := fun x => adjOp f x - ((m : ℚ) - 2 * (d : ℚ)) * f x
  have hg_ge : ∀ x, (lam - ((m : ℚ) - 2 * (d : ℚ))) * f x ≤ g x := fun x => by
    dsimp only [g]; linarith [heig x]
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x =>
    le_trans (mul_nonneg (by linarith) (hf_nonneg x)) (hg_ge x)
  -- Define `I := ∑ c ∈ Cset, (∑ x, g x * χ_c(x)) * (∑ y, f y * χ_c(y))`:
  -- On the Fourier side, each `c ∈ Cset` gives `2 * (d - wt c) * f_hat(c)^2`:
  have hFourier : ∀ c : Fin m → ZMod 2,
      (∑ x : Fin m → ZMod 2, g x * (f2CharZ c x : ℚ)) *
        (∑ y : Fin m → ZMod 2, f y * (f2CharZ c y : ℚ)) =
      2 * ((d : ℚ) - (hammingWeight c : ℚ)) * (∑ x : Fin m → ZMod 2, f x * (f2CharZ c x : ℚ)) ^ 2 := by
    intro c
    have hg_sum : ∑ x : Fin m → ZMod 2, g x * (f2CharZ c x : ℚ) =
        2 * ((d : ℚ) - (hammingWeight c : ℚ)) * ∑ x : Fin m → ZMod 2, f x * (f2CharZ c x : ℚ) := by
      have hsub : ∀ x, g x * (f2CharZ c x : ℚ) =
          adjOp f x * (f2CharZ c x : ℚ) - ((m : ℚ) - 2 * (d : ℚ)) * (f x * (f2CharZ c x : ℚ)) := by
        intro x; dsimp only [g]; ring
      rw [Finset.sum_congr rfl fun x _ => hsub x, Finset.sum_sub_distrib, ← Finset.mul_sum,
          sum_adjOp_mul_char]
      ring
    rw [hg_sum]; ring
  -- Upper bound on `I`: every `c ≠ 0` in `C'` has `wt c ≥ d`, so its term is `≤ 0`!
  have hUB : ∑ c ∈ Cset, (∑ x : Fin m → ZMod 2, g x * (f2CharZ c x : ℚ)) *
        (∑ y : Fin m → ZMod 2, f y * (f2CharZ c y : ℚ)) ≤
      2 * (d : ℚ) * (∑ x ∈ Bt, f x) ^ 2 := by
    rw [Finset.sum_congr rfl fun c _ => hFourier c]
    have h0_mem : (0 : Fin m → ZMod 2) ∈ Cset :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.zero_mem C'⟩
    have hsplit := Finset.add_sum_erase Cset
      (fun c => 2 * ((d : ℚ) - (hammingWeight c : ℚ)) *
        (∑ x : Fin m → ZMod 2, f x * (f2CharZ c x : ℚ)) ^ 2) h0_mem
    rw [← hsplit]
    have hrest_le : ∑ c ∈ Cset.erase 0, 2 * ((d : ℚ) - (hammingWeight c : ℚ)) *
        (∑ x : Fin m → ZMod 2, f x * (f2CharZ c x : ℚ)) ^ 2 ≤ 0 := by
      refine Finset.sum_nonpos fun c hc => ?_
      have hcne : c ≠ 0 := (Finset.mem_erase.mp hc).1
      have hcC : c ∈ C' := (Finset.mem_filter.mp (Finset.mem_erase.mp hc).2).2
      have hdc : (d : ℚ) ≤ (hammingWeight c : ℚ) := by exact_mod_cast hd c hcC hcne
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have hwt0 : hammingWeight (0 : Fin m → ZMod 2) = 0 := by unfold hammingWeight; simp
    have hf0 : ∑ x : Fin m → ZMod 2, f x * (f2CharZ 0 x : ℚ) = ∑ x ∈ Bt, f x := by
      have h1 : ∀ x : Fin m → ZMod 2, f x * (f2CharZ 0 x : ℚ) = f x := fun x => by
        rw [f2CharZ_zero_left]; simp
      rw [Finset.sum_congr rfl fun x _ => h1 x]
      symm
      refine Finset.sum_subset (Finset.subset_univ Bt) fun x _ hxBt => ?_
      have hgt : t < hammingWeight x := by
        simp only [Bt, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hxBt; exact hxBt
      exact hf_supp x hgt
    rw [hwt0, hf0]
    simp only [Nat.cast_zero, sub_zero]
    linarith
  -- Lower bound on `I`: expand double sum, swap with `c ∈ Cset`, keep diagonal `x = y`!
  have hLB : (Cset.card : ℚ) * (lam - ((m : ℚ) - 2 * (d : ℚ))) * (∑ x ∈ Bt, f x ^ 2) ≤
      ∑ c ∈ Cset, (∑ x : Fin m → ZMod 2, g x * (f2CharZ c x : ℚ)) *
        (∑ y : Fin m → ZMod 2, f y * (f2CharZ c y : ℚ)) := by
    have hexpand : ∑ c ∈ Cset, (∑ x : Fin m → ZMod 2, g x * (f2CharZ c x : ℚ)) *
          (∑ y : Fin m → ZMod 2, f y * (f2CharZ c y : ℚ)) =
        ∑ x : Fin m → ZMod 2, ∑ y : Fin m → ZMod 2,
          g x * f y * (∑ c ∈ Cset, (f2CharZ c (x + y) : ℚ)) := by
      have h1 : ∀ c ∈ Cset,
          (∑ x : Fin m → ZMod 2, g x * (f2CharZ c x : ℚ)) *
            (∑ y : Fin m → ZMod 2, f y * (f2CharZ c y : ℚ)) =
          ∑ x : Fin m → ZMod 2, ∑ y : Fin m → ZMod 2, g x * f y * (f2CharZ c (x + y) : ℚ) := by
        intro c _
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [f2CharZ_add_right, Int.cast_mul]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum]
    rw [hexpand]
    have hdiag_le : ∀ x : Fin m → ZMod 2,
        g x * f x * (Cset.card : ℚ) ≤
          ∑ y : Fin m → ZMod 2, g x * f y * (∑ c ∈ Cset, (f2CharZ c (x + y) : ℚ)) := by
      intro x
      have hterm_nonneg : ∀ y : Fin m → ZMod 2,
          0 ≤ g x * f y * (∑ c ∈ Cset, (f2CharZ c (x + y) : ℚ)) := by
        intro y
        have hch_nn : (0 : ℚ) ≤ ∑ c ∈ Cset, (f2CharZ c (x + y) : ℚ) := by
          exact_mod_cast sum_f2CharZ_subspace_nonneg C' (x + y)
        exact mul_nonneg (mul_nonneg (hg_nonneg x) (hf_nonneg y)) hch_nn
      have hsingle := Finset.single_le_sum (fun y _ => hterm_nonneg y) (Finset.mem_univ x)
      have hxx : ∑ c ∈ Cset, (f2CharZ c (x + x) : ℚ) = (Cset.card : ℚ) := by
        rw [mod_z2_add_self]
        have h1 : ∀ c ∈ Cset, (f2CharZ c 0 : ℚ) = 1 := fun c _ => by rw [f2CharZ_zero_right]; norm_num
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      rwa [hxx] at hsingle
    have hsum_diag : (Cset.card : ℚ) * (lam - ((m : ℚ) - 2 * (d : ℚ))) * (∑ x ∈ Bt, f x ^ 2) ≤
        ∑ x : Fin m → ZMod 2, g x * f x * (Cset.card : ℚ) := by
      have hsupp_sq : ∑ x ∈ Bt, f x ^ 2 = ∑ x : Fin m → ZMod 2, f x ^ 2 := by
        refine Finset.sum_subset (Finset.subset_univ Bt) fun x _ hxBt => ?_
        have hgt : t < hammingWeight x := by
          simp only [Bt, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hxBt; exact hxBt
        rw [hf_supp x hgt]; ring
      rw [hsupp_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have h1 := mul_le_mul_of_nonneg_right (hg_ge x) (hf_nonneg x)
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg Cset.card)
      linarith
    exact le_trans hsum_diag (Finset.sum_le_sum fun x _ => hdiag_le x)
  -- Cauchy–Schwarz on `Bt`: `(∑_{x ∈ Bt} f x)^2 ≤ |Bt| * ∑_{x ∈ Bt} f x ^ 2`:
  have hCS : (∑ x ∈ Bt, f x) ^ 2 ≤ (Bt.card : ℚ) * (∑ x ∈ Bt, f x ^ 2) := by
    have hnonneg : (0 : ℚ) ≤ ∑ x ∈ Bt, ∑ y ∈ Bt, (f x - f y) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ x ∈ Bt, ∑ y ∈ Bt, (f x - f y) ^ 2 =
        2 * ((Bt.card : ℚ) * (∑ x ∈ Bt, f x ^ 2) - (∑ x ∈ Bt, f x) ^ 2) := by
      have h1 : ∀ x ∈ Bt, ∑ y ∈ Bt, (f x - f y) ^ 2 =
          (Bt.card : ℚ) * f x ^ 2 - 2 * f x * (∑ y ∈ Bt, f y) + ∑ y ∈ Bt, f y ^ 2 := by
        intro x _
        have hsub : ∀ y ∈ Bt, (f x - f y) ^ 2 = f x ^ 2 - 2 * f x * f y + f y ^ 2 := fun y _ => by ring
        rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hmid : ∑ x ∈ Bt, 2 * f x * (∑ y ∈ Bt, f y) = 2 * (∑ x ∈ Bt, f x) ^ 2 := by
        rw [← Finset.sum_mul]
        have h2 : ∑ x ∈ Bt, 2 * f x = 2 * ∑ x ∈ Bt, f x := by rw [← Finset.mul_sum]
        rw [h2]; ring
      rw [hmid]; ring
    rw [hexp] at hnonneg; linarith
  have hsq_pos : (0 : ℚ) < ∑ x ∈ Bt, f x ^ 2 := by
    rcases hf_ne with ⟨x₀, hx₀⟩
    have hx₀_mem : x₀ ∈ Bt := by
      by_contra hnot
      have hgt : t < hammingWeight x₀ := by
        simp only [Bt, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot; exact hnot
      exact hx₀ (hf_supp x₀ hgt)
    have hpos_x₀ : (0 : ℚ) < f x₀ ^ 2 := sq_pos_of_ne_zero hx₀
    exact lt_of_lt_of_le hpos_x₀ (Finset.single_le_sum (fun x _ => sq_nonneg (f x)) hx₀_mem)
  have hcard_eq : (Cset.card : ℚ) = (2 ^ Module.finrank (ZMod 2) C' : ℚ) := by
    exact_mod_cast card_filter_subspace_eq_pow_finrank C'
  rw [← hcard_eq]
  have hcomb : (Cset.card : ℚ) * (lam - ((m : ℚ) - 2 * (d : ℚ))) * (∑ x ∈ Bt, f x ^ 2) ≤
      2 * (d : ℚ) * (Bt.card : ℚ) * (∑ x ∈ Bt, f x ^ 2) := by
    calc (Cset.card : ℚ) * (lam - ((m : ℚ) - 2 * (d : ℚ))) * (∑ x ∈ Bt, f x ^ 2)
        ≤ 2 * (d : ℚ) * (∑ x ∈ Bt, f x) ^ 2 := le_trans hLB hUB
      _ ≤ 2 * (d : ℚ) * ((Bt.card : ℚ) * (∑ x ∈ Bt, f x ^ 2)) :=
          mul_le_mul_of_nonneg_left hCS (by positivity)
      _ = 2 * (d : ℚ) * (Bt.card : ℚ) * (∑ x ∈ Bt, f x ^ 2) := by ring
  exact le_of_mul_le_mul_right hcomb hsq_pos

/-- Explicit quadratic-shell test function on the Hamming cube:
`f(x) = α^{wt(x)} · j · (L + 1 - j)` where `j = wt(x) - (t - L)` for `t - L < wt(x) ≤ t`, else `0`. -/
def quadShellFn (m t L : ℕ) (α : ℚ) (x : Fin m → ZMod 2) : ℚ :=
  let k := hammingWeight x
  if t - L < k ∧ k ≤ t then
    let j := k - (t - L)
    α ^ k * ((j * (L + 1 - j) : ℕ) : ℚ)
  else 0

/-- Complement count of zero coordinates: `|{i | x i = 0}| = m - hammingWeight x`. -/
lemma card_filter_zero_eq_sub_weight {m : ℕ} (x : Fin m → ZMod 2) :
    (Finset.univ.filter fun i : Fin m => x i = 0).card = m - hammingWeight x := by
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (p := fun i : Fin m => x i = 0)
  simp only [Finset.card_univ, Fintype.card_fin] at htot
  have hwt : (Finset.univ.filter fun i : Fin m => ¬ x i = 0).card = hammingWeight x := rfl
  omega

/-- Neighborhood-weight counting on `Fin m → ZMod 2`:
for any `x` of Hamming weight `k`, exactly `k` neighbors `x + e_i` have weight `k - 1`
and exactly `m - k` neighbors have weight `k + 1`. -/
lemma hammingWeight_add_single {m : ℕ} (x : Fin m → ZMod 2) (i : Fin m) :
    hammingWeight (x + Pi.single i 1) =
      if x i = 0 then hammingWeight x + 1 else hammingWeight x - 1 := by
  unfold hammingWeight
  let e : Fin m → ZMod 2 := Pi.single i 1
  change (Finset.univ.filter fun j : Fin m => (x + e) j ≠ 0).card = _
  by_cases hxi : x i = 0
  · simp only [hxi, ↓reduceIte]
    have hEq : (Finset.univ.filter fun j : Fin m => (x + e) j ≠ 0) =
        insert i (Finset.univ.filter fun j : Fin m => x j ≠ 0) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Pi.add_apply, e]
      by_cases hji : j = i
      · subst hji; simp [hxi]
      · simp [hji]
    rw [hEq, Finset.card_insert_of_notMem (by simp [hxi])]
  · simp only [hxi, ↓reduceIte]
    have hmem : i ∈ Finset.univ.filter fun j : Fin m => x j ≠ 0 := by simp [hxi]
    have hEq : (Finset.univ.filter fun j : Fin m => (x + e) j ≠ 0) =
        (Finset.univ.filter fun j : Fin m => x j ≠ 0).erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Pi.add_apply, e]
      by_cases hji : j = i
      · subst hji
        rcases z2_eq_zero_or_one (x j) with h0 | h1
        · exact absurd h0 hxi
        · simp [h1]
      · simp [hji]
    rw [hEq, Finset.card_erase_of_mem hmem]

/-- Pointwise sub-eigenfunction inequality for `quadShellFn`:
for ALL `x`, `lam * f(x) ≤ (A f)(x)` where `lam = (2 - 2/L) * min((t - L) / α, (m - t) * α)`. -/
lemma quadShellFn_subeigenfunction {m t L : ℕ} {α : ℚ}
    (hL : 2 ≤ L) (htL : L < t) (htm : t ≤ m) (hα : 0 < α)
    (μ : ℚ) (hμ1 : μ * α ≤ ((t - L : ℕ) : ℚ)) (hμ2 : μ ≤ ((m - t : ℕ) : ℚ) * α) (hμ0 : 0 ≤ μ) :
    ∀ x : Fin m → ZMod 2,
      ((2 : ℚ) - 2 / (L : ℚ)) * μ * quadShellFn m t L α x ≤ adjOp (quadShellFn m t L α) x := by
  intro x
  have hnonneg : ∀ y, 0 ≤ quadShellFn m t L α y := fun y => by
    unfold quadShellFn; dsimp only; split_ifs
    · exact mul_nonneg (pow_nonneg (le_of_lt hα) _) (Nat.cast_nonneg _)
    · exact le_rfl
  by_cases hx : t - L < hammingWeight x ∧ hammingWeight x ≤ t
  · set k := hammingWeight x
    set j := k - (t - L)
    have hj_ge : 1 ≤ j := by omega
    have hj_le : j ≤ L := by omega
    -- Radial formula for `adjOp`:
    let rad : ℕ → ℚ := fun r =>
      if t - L < r ∧ r ≤ t then α ^ r * (((r - (t - L)) * (L + 1 - (r - (t - L))) : ℕ) : ℚ) else 0
    have hrad_eq : ∀ y, quadShellFn m t L α y = rad (hammingWeight y) := fun _ => rfl
    have hadj_eq : adjOp (quadShellFn m t L α) x = (k : ℚ) * rad (k - 1) + ((m - k : ℕ) : ℚ) * rad (k + 1) := by
      unfold adjOp
      have hterm : ∀ i : Fin m, quadShellFn m t L α (x + Pi.single i 1) =
          if x i = 0 then rad (k + 1) else rad (k - 1) := fun i => by
        rw [hrad_eq, hammingWeight_add_single]; split_ifs <;> rfl
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hc1 : (Finset.univ.filter fun i : Fin m => ¬ x i = 0).card = k := rfl
      have hc0 : (Finset.univ.filter fun i : Fin m => x i = 0).card = m - k :=
        card_filter_zero_eq_sub_weight x
      rw [hc0, hc1]; ring
    rw [hadj_eq, hrad_eq]
    have hψ_minus : rad (k - 1) = α ^ (k - 1) * (((j - 1) * (L + 1 - (j - 1)) : ℕ) : ℚ) := by
      dsimp only [rad]
      by_cases h1 : t - L < k - 1 ∧ k - 1 ≤ t
      · simp only [h1, and_self, ↓reduceIte]
        have : k - 1 - (t - L) = j - 1 := by omega
        rw [this]
      · simp only [h1, ↓reduceIte]
        have hj1 : j = 1 := by omega
        simp [hj1]
    have hψ_plus : rad (k + 1) = α ^ (k + 1) * (((j + 1) * (L + 1 - (j + 1)) : ℕ) : ℚ) := by
      dsimp only [rad]
      by_cases h1 : t - L < k + 1 ∧ k + 1 ≤ t
      · simp only [h1, and_self, ↓reduceIte]
        have : k + 1 - (t - L) = j + 1 := by omega
        rw [this]
      · simp only [h1, ↓reduceIte]
        have hjL : j = L := by omega
        simp [hjL]
    have hψ_cur : rad k = α ^ k * ((j * (L + 1 - j) : ℕ) : ℚ) := by
      dsimp only [rad]; simp only [hx, and_self, ↓reduceIte]; rfl
    rw [hψ_minus, hψ_plus, hψ_cur]
    have hk_pow : α ^ k = α ^ (k - 1) * α := by
      rw [← pow_succ]; congr 1; omega
    have hk_pow1 : α ^ (k + 1) = α ^ k * α := pow_succ α k
    have hcoef_left : μ * α ^ k ≤ (k : ℚ) * α ^ (k - 1) := by
      rw [hk_pow]
      have hkt : ((t - L : ℕ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : t - L ≤ k)
      have h1 : μ * α ≤ (k : ℚ) := le_trans hμ1 hkt
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt hα) (k - 1))
      linarith
    have hcoef_right : μ * α ^ k ≤ ((m - k : ℕ) : ℚ) * α ^ (k + 1) := by
      rw [hk_pow1]
      have hmk : ((m - t : ℕ) : ℚ) ≤ ((m - k : ℕ) : ℚ) := by exact_mod_cast (by omega : m - t ≤ m - k)
      have h1 : μ ≤ ((m - k : ℕ) : ℚ) * α := le_trans hμ2 (mul_le_mul_of_nonneg_right hmk (le_of_lt hα))
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt hα) k)
      linarith
    -- Discrete concavity of `ψ(j) = j * (L + 1 - j)`:
    -- `ψ(j - 1) + ψ(j + 1) = 2 * ψ(j) - 2 ≥ (2 - 2 / L) * ψ(j)`:
    have hpsi_id : (((j - 1) * (L + 1 - (j - 1)) : ℕ) : ℚ) +
        (((j + 1) * (L + 1 - (j + 1)) : ℕ) : ℚ) =
        2 * ((j * (L + 1 - j) : ℕ) : ℚ) - 2 := by
      have hN : (j - 1) * (L + 1 - (j - 1)) + (j + 1) * (L + 1 - (j + 1)) + 2 =
          2 * (j * (L + 1 - j)) := by
        zify [show j - 1 ≤ L + 1 by omega, show j + 1 ≤ L + 1 by omega,
              show j ≤ L + 1 by omega, show 1 ≤ j by omega]
        ring
      have hQ : (((j - 1) * (L + 1 - (j - 1)) : ℕ) : ℚ) +
          (((j + 1) * (L + 1 - (j + 1)) : ℕ) : ℚ) + (2 : ℚ) =
          (2 : ℚ) * ((j * (L + 1 - j) : ℕ) : ℚ) := by exact_mod_cast hN
      linarith
    have hpsi_ge_L : (L : ℚ) ≤ ((j * (L + 1 - j) : ℕ) : ℚ) := by
      have hN : L ≤ j * (L + 1 - j) := by
        have h1 : (j - 1) * (L - j) ≥ 0 := Nat.zero_le _
        zify [show j ≤ L + 1 by omega, show 1 ≤ j by omega, show j ≤ L by omega] at h1 ⊢
        nlinarith
      exact_mod_cast hN
    have hpsi_ratio : ((2 : ℚ) - 2 / (L : ℚ)) * ((j * (L + 1 - j) : ℕ) : ℚ) ≤
        (((j - 1) * (L + 1 - (j - 1)) : ℕ) : ℚ) + (((j + 1) * (L + 1 - (j + 1)) : ℕ) : ℚ) := by
      rw [hpsi_id]
      have hLpos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast (by omega : 0 < L)
      have hdiv : (2 : ℚ) ≤ 2 / (L : ℚ) * ((j * (L + 1 - j) : ℕ) : ℚ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hLpos]
        linarith
      linarith
    have hstep1 : μ * α ^ k *
          ((((j - 1) * (L + 1 - (j - 1)) : ℕ) : ℚ) + (((j + 1) * (L + 1 - (j + 1)) : ℕ) : ℚ)) ≤
        (k : ℚ) * (α ^ (k - 1) * (((j - 1) * (L + 1 - (j - 1)) : ℕ) : ℚ)) +
        ((m - k : ℕ) : ℚ) * (α ^ (k + 1) * (((j + 1) * (L + 1 - (j + 1)) : ℕ) : ℚ)) := by
      have ha := mul_le_mul_of_nonneg_right hcoef_left (Nat.cast_nonneg ((j - 1) * (L + 1 - (j - 1))))
      have hb := mul_le_mul_of_nonneg_right hcoef_right (Nat.cast_nonneg ((j + 1) * (L + 1 - (j + 1))))
      linarith
    have hstep2 : ((2 : ℚ) - 2 / (L : ℚ)) * μ * (α ^ k * ((j * (L + 1 - j) : ℕ) : ℚ)) ≤
        μ * α ^ k *
          ((((j - 1) * (L + 1 - (j - 1)) : ℕ) : ℚ) + (((j + 1) * (L + 1 - (j + 1)) : ℕ) : ℚ)) := by
      have hmul := mul_le_mul_of_nonneg_left hpsi_ratio (mul_nonneg hμ0 (pow_nonneg (le_of_lt hα) k))
      linarith
    exact le_trans hstep2 hstep1
  · have h0 : quadShellFn m t L α x = 0 := by unfold quadShellFn; simp [hx]
    rw [h0, mul_zero]
    unfold adjOp
    exact Finset.sum_nonneg fun i _ => hnonneg _

/-- Binomial monotonicity up to the middle: `k ≤ t` and `2 * t ≤ m ⟹ m.choose k ≤ m.choose t`. -/
lemma choose_le_choose_of_le_half_nat {m k t : ℕ} (hkt : k ≤ t) (ht : 2 * t ≤ m) :
    m.choose k ≤ m.choose t := by
  have hstep : ∀ j, j < t → m.choose j ≤ m.choose (j + 1) := by
    intro j hj
    have hch := Nat.choose_succ_right_eq m j
    have hle : j + 1 ≤ m - j := by omega
    have hmul : m.choose j * (j + 1) ≤ m.choose (j + 1) * (j + 1) := by
      rw [hch]; exact Nat.mul_le_mul_left _ hle
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j)
  have hup : ∀ d, k + d ≤ t → m.choose k ≤ m.choose (k + d) := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih => intro hd; exact le_trans (ih (by omega)) (hstep (k + d) (by omega))
  have h := hup (t - k) (by omega)
  rwa [Nat.add_sub_cancel' hkt] at h

/-- Elementary binomial upper bound on Hamming-ball cardinality:
for `2 * t ≤ m` and any `p, q : ℕ` with `1 ≤ p, 1 ≤ q`,
`|B(0, t)| * p ^ t * q ^ (m - t) ≤ (t + 1) * (p + q) ^ m`. -/
lemma card_hammingBall_mul_pow_le {m t p q : ℕ} (ht : 2 * t ≤ m) :
    (Finset.univ.filter fun x : Fin m → ZMod 2 => hammingWeight x ≤ t).card * p ^ t * q ^ (m - t) ≤
      (t + 1) * (p + q) ^ m := by
  -- First show `|B(0, t)| ≤ (t + 1) * m.choose t`:
  have hB_le : (Finset.univ.filter fun x : Fin m → ZMod 2 => hammingWeight x ≤ t).card ≤
      (t + 1) * m.choose t := by
    have hpart : (Finset.univ.filter fun x : Fin m → ZMod 2 => hammingWeight x ≤ t).card =
        ∑ k ∈ Finset.range (t + 1),
          (Finset.univ.filter fun x : Fin m → ZMod 2 => hammingWeight x = k).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_filter]; intro x _ ha hb; exact hab (ha.symm.trans hb)
    have hlayer : ∀ k : ℕ, (Finset.univ.filter fun x : Fin m → ZMod 2 => hammingWeight x = k).card =
        m.choose k := by
      intro k
      have hpow : (Finset.powersetCard k (Finset.univ : Finset (Fin m))).card = m.choose k := by simp
      rw [← hpow]
      refine Finset.card_bij (fun x _ => Finset.univ.filter fun i : Fin m => x i ≠ 0) ?_ ?_ ?_
      · intro x hx; simp_all [hammingWeight]
      · intro x₁ _ x₂ _ hEq
        ext i
        have hi : x₁ i ≠ 0 ↔ x₂ i ≠ 0 := by simpa using Finset.ext_iff.mp hEq i
        rcases z2_eq_zero_or_one (x₁ i) with h1 | h1 <;> rcases z2_eq_zero_or_one (x₂ i) with h2 | h2 <;>
          simp_all
      · intro S hS
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
        refine ⟨fun i => if i ∈ S then 1 else 0, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          unfold hammingWeight
          have hEq : (Finset.univ.filter fun i : Fin m => (if i ∈ S then (1 : ZMod 2) else 0) ≠ 0) = S := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hi : i ∈ S <;> simp [hi]
          rw [hEq, hS]
        · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ S <;> simp [hi]
    rw [hpart]
    calc ∑ k ∈ Finset.range (t + 1),
            (Finset.univ.filter fun x : Fin m → ZMod 2 => hammingWeight x = k).card
        = ∑ k ∈ Finset.range (t + 1), m.choose k := Finset.sum_congr rfl fun k _ => hlayer k
      _ ≤ ∑ _k ∈ Finset.range (t + 1), m.choose t :=
          Finset.sum_le_sum fun k hk =>
            choose_le_choose_of_le_half_nat (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) ht
      _ = (t + 1) * m.choose t := by simp
  -- Single binomial term `m.choose t * p^t * q^(m-t) ≤ (p + q)^m`:
  have hterm : m.choose t * p ^ t * q ^ (m - t) ≤ (p + q) ^ m := by
    rw [add_pow]
    have hmem : t ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun i => p ^ i * q ^ (m - i) * m.choose i)
      (fun _ _ => Nat.zero_le _) hmem
    linarith
  calc (Finset.univ.filter fun x : Fin m → ZMod 2 => hammingWeight x ≤ t).card * p ^ t * q ^ (m - t)
      ≤ ((t + 1) * m.choose t) * p ^ t * q ^ (m - t) := by gcongr
    _ = (t + 1) * (m.choose t * p ^ t * q ^ (m - t)) := by ring
    _ ≤ (t + 1) * (p + q) ^ m := Nat.mul_le_mul_left _ hterm

private lemma pow_23_368_le : 23 ^ 368 ≤ 2 ^ 95 * 22 ^ 352 := by
  have h1 : 23 ^ 23 * 1000 ≤ 61196 * 22 ^ 22 := by norm_num
  have h2 : 61196 ^ 8 ≤ 19898 * 10 ^ 34 := by norm_num
  have h3 : 19898 ^ 2 * 10 ^ 20 ≤ 2 ^ 95 := by norm_num
  have h1_16 : (23 ^ 23 * 1000) ^ 16 ≤ (61196 * 22 ^ 22) ^ 16 := Nat.pow_le_pow_left h1 16
  have h2_2 : (61196 ^ 8) ^ 2 ≤ (19898 * 10 ^ 34) ^ 2 := Nat.pow_le_pow_left h2 2
  have h61196_16 : 61196 ^ 16 ≤ 2 ^ 95 * 1000 ^ 16 := by
    calc 61196 ^ 16 = (61196 ^ 8) ^ 2 := by rw [← pow_mul]
      _ ≤ (19898 * 10 ^ 34) ^ 2 := h2_2
      _ = (19898 ^ 2 * 10 ^ 20) * 1000 ^ 16 := by
          have h10 : (10 ^ 34) ^ 2 = 10 ^ 20 * 1000 ^ 16 := by
            have h1000 : 1000 = 10 ^ 3 := by norm_num
            rw [h1000, ← pow_mul, ← pow_mul, ← pow_add]
          rw [mul_pow, h10, mul_assoc]
      _ ≤ 2 ^ 95 * 1000 ^ 16 := Nat.mul_le_mul_right _ h3
  have hmul : 23 ^ 368 * 1000 ^ 16 ≤ (2 ^ 95 * 22 ^ 352) * 1000 ^ 16 := by
    calc 23 ^ 368 * 1000 ^ 16
        = (23 ^ 23) ^ 16 * 1000 ^ 16 := by rw [← pow_mul]
      _ = (23 ^ 23 * 1000) ^ 16 := (mul_pow _ _ _).symm
      _ ≤ (61196 * 22 ^ 22) ^ 16 := h1_16
      _ = 61196 ^ 16 * 22 ^ 352 := by rw [mul_pow, ← pow_mul]
      _ ≤ (2 ^ 95 * 1000 ^ 16) * 22 ^ 352 := Nat.mul_le_mul_right _ h61196_16
      _ = (2 ^ 95 * 22 ^ 352) * 1000 ^ 16 := by rw [mul_assoc, mul_comm (1000 ^ 16), ← mul_assoc]
  exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega : 0 < 1000))

/-- **Track 1B Headline (`deg2_mc_mrrw1_floor`):**
Elementary `ℚ`-valued Fourier/adjacency MRRW1 proof that every arbitrary-depth non-bilinear
`deg ≤ 2` circuit computing `Mul_n` satisfies eventual **`47 * n ≤ 20 * C.mcSize`** (`≥ (47/20) n`
for all `n ≥ N0`, via `τ = 1/23`, `L = 2000`, `α = 13/61`, `δ = 8/27`). -/
theorem deg2_mc_mrrw1_floor :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ (C : MCCircuit (n + n) (n + n - 1)),
      C.computes (polyMulF2Sym n) → IsDeg2Program C.prog →
      47 * n ≤ 20 * C.mcSize := by
  classical
  -- Choose threshold `N0 = 10^9` so constant `L = 2000` and `O(log n)` error terms are cleanly absorbed:
  refine ⟨10 ^ 9, fun n hn C hC hdeg2 => ?_⟩
  let m := C.mcSize
  by_cases hbig : 47 * n ≤ 20 * m
  · exact hbig
  push Not at hbig
  -- Obtain Daykin code `C_code` of dimension `≥ 2n - 1`:
  rcases circuit_to_hankel_weight_code_deg2 (by omega : 1 ≤ n) C hC hdeg2 with ⟨C_code, hdim, hwt⟩
  have hm_ge : 2 * n - 1 ≤ m := by
    have := Submodule.finrank_le C_code
    simp only [Module.finrank_fin_fun] at this
    omega
  -- Parameters: `t = m / 23`, `L = 2000`, `r = 8 * m / 27`, `d = r + 1`:
  let t := m / 23
  let L := 2000
  let r := 8 * m / 27
  let d := r + 1
  have hr_lt : r < n := by omega
  have htL : L < t := by omega
  have htm : 2 * t ≤ m := by omega
  -- Extract distance-`d` subcode `C'` of dim `≥ (2n - 1) - 2r`:
  have hfew : (Finset.univ.filter fun v : Fin m → ZMod 2 =>
      v ∈ C_code ∧ v ≠ 0 ∧ hammingWeight v ≤ r).card < 2 ^ (2 * r) := by
    have hle := hwt r hr_lt
    have hzero_mem : (0 : Fin m → ZMod 2) ∈
        (Finset.univ.filter fun v : Fin m → ZMod 2 => v ∈ C_code ∧ hammingWeight v ≤ r) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Submodule.zero_mem C_code, ?_⟩; unfold hammingWeight; simp
    have hdisj : Disjoint
        (Finset.univ.filter fun v : Fin m → ZMod 2 => v ∈ C_code ∧ v ≠ 0 ∧ hammingWeight v ≤ r)
        ({0} : Finset (Fin m → ZMod 2)) := by
      rw [Finset.disjoint_singleton_right]; simp
    have hunion : (Finset.univ.filter fun v : Fin m → ZMod 2 =>
          v ∈ C_code ∧ v ≠ 0 ∧ hammingWeight v ≤ r) ∪ {0} =
        (Finset.univ.filter fun v : Fin m → ZMod 2 => v ∈ C_code ∧ hammingWeight v ≤ r) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro (⟨h1, _, h3⟩ | rfl); exact ⟨h1, h3⟩; exact (Finset.mem_filter.mp hzero_mem).2
      · rintro ⟨h1, h2⟩; by_cases hv : v = 0; right; exact hv; left; exact ⟨h1, hv, h2⟩
    have hsplit := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_singleton] at hsplit
    have h4 : 4 ^ r = 2 ^ (2 * r) := by rw [pow_mul]; rfl
    have hle' : (Finset.univ.filter fun v : Fin m → ZMod 2 =>
        v ∈ C_code ∧ hammingWeight v ≤ r).card ≤ 2 ^ (2 * r) := by
      simpa only [m, h4] using hle
    omega
  rcases exists_high_distance_subcode C_code hfew with ⟨C', _, hdim', hdist'⟩
  -- Apply `mrrw1_subeigenfunction_bound` with `α = 13 / 61` and `μ = (286 / 1403) * m`:
  let α : ℚ := 13 / 61
  let μ : ℚ := (286 / 1403 : ℚ) * (m : ℚ)
  let lam : ℚ := ((2 : ℚ) - 2 / (L : ℚ)) * μ
  have hμ1 : μ * α ≤ ((t - L : ℕ) : ℚ) := by
    have ht_ge : (m : ℚ) - 22 ≤ 23 * (t : ℚ) := by
      have hN : m ≤ 23 * t + 22 := by omega
      have hQ : (m : ℚ) ≤ 23 * (t : ℚ) + 22 := by exact_mod_cast hN
      linarith
    have hsub : ((t - L : ℕ) : ℚ) = (t : ℚ) - (L : ℚ) := Nat.cast_sub (by omega)
    rw [hsub]
    have hm_big : (10 ^ 9 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (by omega : 10 ^ 9 ≤ m)
    dsimp only [μ, α, L]
    linarith
  have hμ2 : μ ≤ ((m - t : ℕ) : ℚ) * α := by
    have hmt : ((m - t : ℕ) : ℚ) = (m : ℚ) - (t : ℚ) := Nat.cast_sub (by omega)
    have ht_le : 23 * (t : ℚ) ≤ (m : ℚ) := by exact_mod_cast (by omega : 23 * t ≤ m)
    rw [hmt]; dsimp only [μ, α]; linarith
  have hlam_gap : (1 : ℚ) ≤ lam - ((m : ℚ) - 2 * (d : ℚ)) := by
    have hd_ge : (8 * (m : ℚ) + 1) / 27 ≤ (d : ℚ) := by
      have hN : 8 * m + 1 ≤ 27 * d := by omega
      have hQ : (8 * (m : ℚ) + 1) ≤ 27 * (d : ℚ) := by exact_mod_cast hN
      linarith
    have hm_big : (10 ^ 9 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (by omega : 10 ^ 9 ≤ m)
    dsimp only [lam, μ, L]
    linarith
  have hf_ne : ∃ x : Fin m → ZMod 2, quadShellFn m t L α x ≠ 0 := by
    -- Pick a vector of exact Hamming weight `t`:
    let x₀ : Fin m → ZMod 2 := fun i => if i.1 < t then 1 else 0
    have hwt_x₀ : hammingWeight x₀ = t := by
      unfold hammingWeight
      have hEq : (Finset.univ.filter fun i : Fin m => x₀ i ≠ 0) =
          Finset.univ.filter fun i : Fin m => i.1 < t := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, x₀]
        split_ifs with hi <;> simp [hi]
      rw [hEq]
      have hbij : (Finset.univ.filter fun i : Fin m => i.1 < t).card = (Finset.range t).card := by
        refine Finset.card_bij (fun i _ => i.1)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    refine ⟨x₀, ?_⟩
    unfold quadShellFn
    rw [hwt_x₀]
    have hcond : t - L < t ∧ t ≤ t := ⟨by omega, le_rfl⟩
    simp only [hcond, and_self, ↓reduceIte]
    have hj : t - (t - L) = L := by omega
    rw [hj]
    have hαpos : (0 : ℚ) < α := by norm_num [α]
    have hpos1 : (0 : ℚ) < α ^ t := pow_pos hαpos t
    have hpos2 : (0 : ℚ) < ((L * (L + 1 - L) : ℕ) : ℚ) := by norm_num [L]
    exact ne_of_gt (mul_pos hpos1 hpos2)
  have hMRRW := mrrw1_subeigenfunction_bound C' hdist' (quadShellFn m t L α)
    (fun x => by
      unfold quadShellFn; dsimp only; split_ifs
      · exact mul_nonneg (pow_nonneg (by norm_num [α]) _) (Nat.cast_nonneg _)
      · exact le_rfl)
    (fun x hx => by
      unfold quadShellFn; dsimp only
      have hnot : ¬ (t - L < hammingWeight x ∧ hammingWeight x ≤ t) := fun h => not_lt.mpr h.2 hx
      simp only [hnot, ↓reduceIte])
    hf_ne lam
    (quadShellFn_subeigenfunction (by omega) htL (by omega) (by norm_num [α]) μ hμ1 hμ2 (by positivity))
    (by linarith)
  have hcard_Q : (2 ^ Module.finrank (ZMod 2) C' : ℚ) ≤
      (2 * (d : ℚ)) * ((Finset.univ.filter fun x : Fin m → ZMod 2 => hammingWeight x ≤ t).card : ℚ) := by
    have h1 : (2 ^ Module.finrank (ZMod 2) C' : ℚ) * 1 ≤
        (2 ^ Module.finrank (ZMod 2) C' : ℚ) * (lam - ((m : ℚ) - 2 * (d : ℚ))) :=
      mul_le_mul_of_nonneg_left hlam_gap (by positivity)
    linarith
  have hcard_N : 2 ^ Module.finrank (ZMod 2) C' ≤
      2 * d * (Finset.univ.filter fun x : Fin m → ZMod 2 => hammingWeight x ≤ t).card := by
    exact_mod_cast hcard_Q
  -- Combine with `|B(0, t)| * 22^{m - t} ≤ (t + 1) * 23^m` (`p = 1, q = 22`):
  have hball := card_hammingBall_mul_pow_le (m := m) (t := t) (p := 1) (q := 22) htm
  simp only [one_pow, mul_one] at hball
  have hpow2_le : 2 ^ (2 * n - 1) ≤ 2 ^ Module.finrank (ZMod 2) C' * 2 ^ (2 * r) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hineq : 2 ^ (2 * n - 1) * 22 ^ (m - t) ≤ 2 * d * (t + 1) * 23 ^ m * 2 ^ (2 * r) := by
    calc 2 ^ (2 * n - 1) * 22 ^ (m - t)
        ≤ (2 ^ Module.finrank (ZMod 2) C' * 2 ^ (2 * r)) * 22 ^ (m - t) :=
          Nat.mul_le_mul_right _ hpow2_le
      _ ≤ ((2 * d * (Finset.univ.filter fun x : Fin m → ZMod 2 => hammingWeight x ≤ t).card) *
            2 ^ (2 * r)) * 22 ^ (m - t) := by gcongr
      _ = 2 * d * ((Finset.univ.filter fun x : Fin m → ZMod 2 => hammingWeight x ≤ t).card *
            22 ^ (m - t)) * 2 ^ (2 * r) := by ring
      _ ≤ 2 * d * ((t + 1) * 23 ^ m) * 2 ^ (2 * r) := by gcongr
      _ = 2 * d * (t + 1) * 23 ^ m * 2 ^ (2 * r) := by ring
  -- Clear exponents by raising to the `9936 = 368 * 27`-th power (`23^368 ≤ 2^95 * 22^352`, `27 * 2r ≤ 16m`)!
  -- Work cleanly in two stages to keep intermediate exponents small:
  -- Stage 1: raise `hineq` to `368`:
  have h368 : 2 ^ (368 * (2 * n - 1)) * 22 ^ (368 * (m - t)) ≤
      (2 * d * (t + 1)) ^ 368 * 2 ^ (95 * m + 368 * (2 * r)) * 22 ^ (352 * m) := by
    have hcert23 : 23 ^ 368 ≤ 2 ^ 95 * 22 ^ 352 := pow_23_368_le
    have hpow := Nat.pow_le_pow_left hineq 368
    have hL : 2 ^ (368 * (2 * n - 1)) * 22 ^ (368 * (m - t)) =
        (2 ^ (2 * n - 1) * 22 ^ (m - t)) ^ 368 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 * n - 1) 368, mul_comm (m - t) 368]
    have hR1 : (2 * d * (t + 1) * 23 ^ m * 2 ^ (2 * r)) ^ 368 =
        (2 * d * (t + 1)) ^ 368 * (23 ^ 368) ^ m * 2 ^ (368 * (2 * r)) := by
      rw [mul_pow, mul_pow, ← pow_mul 23 m 368, ← pow_mul 23 368 m, mul_comm m 368,
          ← pow_mul 2 (2 * r) 368, mul_comm (2 * r) 368]
    have hR2 : (2 * d * (t + 1)) ^ 368 * (2 ^ 95 * 22 ^ 352) ^ m * 2 ^ (368 * (2 * r)) =
        (2 * d * (t + 1)) ^ 368 * 2 ^ (95 * m + 368 * (2 * r)) * 22 ^ (352 * m) := by
      rw [mul_pow (2 ^ 95) (22 ^ 352) m, ← pow_mul 2 95 m, ← pow_mul 22 352 m, pow_add]
      rw [mul_assoc ((2 * d * (t + 1)) ^ 368), mul_assoc (2 ^ (95 * m)),
          mul_comm (22 ^ (352 * m)), ← mul_assoc (2 ^ (95 * m)),
          ← mul_assoc ((2 * d * (t + 1)) ^ 368), ← mul_assoc ((2 * d * (t + 1)) ^ 368)]
    calc 2 ^ (368 * (2 * n - 1)) * 22 ^ (368 * (m - t))
        = (2 ^ (2 * n - 1) * 22 ^ (m - t)) ^ 368 := hL
      _ ≤ (2 * d * (t + 1) * 23 ^ m * 2 ^ (2 * r)) ^ 368 := hpow
      _ = (2 * d * (t + 1)) ^ 368 * (23 ^ 368) ^ m * 2 ^ (368 * (2 * r)) := hR1
      _ ≤ (2 * d * (t + 1)) ^ 368 * (2 ^ 95 * 22 ^ 352) ^ m * 2 ^ (368 * (2 * r)) := by gcongr
      _ = (2 * d * (t + 1)) ^ 368 * 2 ^ (95 * m + 368 * (2 * r)) * 22 ^ (352 * m) := hR2
  -- Note `368 * (m - t) = 368 * m - 368 * t ≥ 368 * m - 16 * m = 352 * m`!! EXACT!!
  have h22_cancel : 22 ^ (352 * m) ≤ 22 ^ (368 * (m - t)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpow2_368 : 2 ^ (368 * (2 * n - 1)) ≤ (2 * d * (t + 1)) ^ 368 * 2 ^ (95 * m + 368 * (2 * r)) := by
    have h1 : 2 ^ (368 * (2 * n - 1)) * 22 ^ (352 * m) ≤
        ((2 * d * (t + 1)) ^ 368 * 2 ^ (95 * m + 368 * (2 * r))) * 22 ^ (352 * m) :=
      le_trans (Nat.mul_le_mul_left _ h22_cancel) h368
    exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by omega : 0 < 22))
  -- Clean elementary bound: `2 * d * (t + 1) ≤ m^2 ≤ 2 ^ (m / 10000)` for `m ≥ 10^9`!
  have hpoly_small : 2 * d * (t + 1) ≤ 2 ^ (m / 10000) := by
    have hdt : 2 * d * (t + 1) ≤ m * m :=
      Nat.mul_le_mul (by omega : 2 * d ≤ m) (by omega : t + 1 ≤ m)
    have hlin_pow : ∀ a : ℕ, 20 ≤ a → 20000 * (a + 1) ≤ 2 ^ a := by
      intro a ha
      induction a, ha using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
          rw [pow_succ']
          omega
    have hm_le : m ≤ 2 ^ (m / 20000) := by
      have ha : 20 ≤ m / 20000 := by omega
      have h1 := hlin_pow (m / 20000) ha
      have hdiv : m < 20000 * (m / 20000 + 1) := by omega
      exact le_of_lt (lt_of_lt_of_le hdiv h1)
    calc 2 * d * (t + 1) ≤ m * m := hdt
      _ ≤ 2 ^ (m / 20000) * 2 ^ (m / 20000) := Nat.mul_le_mul hm_le hm_le
      _ = 2 ^ (m / 20000 + m / 20000) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (m / 10000) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow2_all : 2 ^ (368 * (2 * n - 1)) ≤ 2 ^ (368 * (m / 10000) + 95 * m + 368 * (2 * r)) := by
    calc 2 ^ (368 * (2 * n - 1))
        ≤ (2 * d * (t + 1)) ^ 368 * 2 ^ (95 * m + 368 * (2 * r)) := hpow2_368
      _ ≤ (2 ^ (m / 10000)) ^ 368 * 2 ^ (95 * m + 368 * (2 * r)) := by gcongr
      _ = 2 ^ (368 * (m / 10000) + 95 * m + 368 * (2 * r)) := by
          rw [← pow_mul, mul_comm (m / 10000), ← pow_add, add_assoc]
  have hexp : 368 * (2 * n - 1) ≤ 368 * (m / 10000) + 95 * m + 368 * (2 * r) :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow2_all
  have hr27 : 27 * r ≤ 8 * m := Nat.mul_div_le (8 * m) 27
  have h10k : 10000 * (m / 10000) ≤ m := Nat.mul_div_le m 10000
  exfalso
  omega

/-! ### 2.3 Track 1C — MacWilliams Moment Lower Bound (Exact Slope `2 / (3 - log₂ 5) ≈ 2.94954`) -/

/-- Coordinate-product evaluation of the weighted character sum at `(5, 3)`:
`∑_{e ∈ 𝔽₂^m} χ_c(e) · 3^{wt(e)} · 5^{m - wt(e)} = 2^m · 4^{m - wt(c)}`! -/
lemma sum_weighted_char_5_3 {m : ℕ} (c : Fin m → ZMod 2) :
    ∑ e : Fin m → ZMod 2, f2CharZ c e * 3 ^ hammingWeight e * 5 ^ (m - hammingWeight e) =
      (2 ^ m * 4 ^ (m - hammingWeight c) : ℤ) := by
  -- Express summand as a product over `i : Fin m`:
  have hprod : ∀ e : Fin m → ZMod 2,
      f2CharZ c e * 3 ^ hammingWeight e * 5 ^ (m - hammingWeight e) =
        ∏ i : Fin m, if e i = 0 then (5 : ℤ) else (if c i = 0 then 3 else -3) := by
    intro e
    -- Factor `f2CharZ c e = ∏ i, if c i * e i = 0 then 1 else -1`
    have hch : f2CharZ c e = ∏ i : Fin m, if c i * e i = 0 then (1 : ℤ) else -1 := by
      unfold f2CharZ
      have hgen : ∀ S : Finset (Fin m),
          (if (∑ i ∈ S, c i * e i) = 0 then (1 : ℤ) else -1) =
            ∏ i ∈ S, if c i * e i = 0 then (1 : ℤ) else -1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
            rcases z2_eq_zero_or_one (c a * e a) with h1 | h1 <;>
            rcases z2_eq_zero_or_one (∑ i ∈ s, c i * e i) with h2 | h2 <;>
            simp [h1, h2]
      exact hgen Finset.univ
    have h3 : (3 : ℤ) ^ hammingWeight e = ∏ i : Fin m, if e i = 0 then (1 : ℤ) else 3 := by
      have hfilt : (∏ i : Fin m, if e i = 0 then (1 : ℤ) else 3) =
          ∏ _i ∈ (Finset.univ.filter fun i : Fin m => e i ≠ 0), (3 : ℤ) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => e i ≠ 0)]
        have h1 : ∏ i ∈ (Finset.univ.filter fun i : Fin m => e i ≠ 0),
            (if e i = 0 then (1 : ℤ) else 3) =
            ∏ _i ∈ (Finset.univ.filter fun i : Fin m => e i ≠ 0), (3 : ℤ) :=
          Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
        have h2 : ∏ i ∈ (Finset.univ.filter fun i : Fin m => ¬ e i ≠ 0),
            (if e i = 0 then (1 : ℤ) else 3) = 1 :=
          Finset.prod_eq_one fun i hi => by
            have h0 : e i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
            simp [h0]
        rw [h1, h2, mul_one]
      rw [hfilt, Finset.prod_const]; rfl
    have h5 : (5 : ℤ) ^ (m - hammingWeight e) = ∏ i : Fin m, if e i = 0 then (5 : ℤ) else 1 := by
      have hfilt : (∏ i : Fin m, if e i = 0 then (5 : ℤ) else 1) =
          ∏ _i ∈ (Finset.univ.filter fun i : Fin m => e i = 0), (5 : ℤ) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => e i = 0)]
        have h1 : ∏ i ∈ (Finset.univ.filter fun i : Fin m => e i = 0),
            (if e i = 0 then (5 : ℤ) else 1) =
            ∏ _i ∈ (Finset.univ.filter fun i : Fin m => e i = 0), (5 : ℤ) :=
          Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
        have h2 : ∏ i ∈ (Finset.univ.filter fun i : Fin m => ¬ e i = 0),
            (if e i = 0 then (5 : ℤ) else 1) = 1 :=
          Finset.prod_eq_one fun i hi => by simp [(Finset.mem_filter.mp hi).2]
        rw [h1, h2, mul_one]
      have hcard0 : (Finset.univ.filter fun i : Fin m => e i = 0).card = m - hammingWeight e :=
        card_filter_zero_eq_sub_weight e
      rw [hfilt, Finset.prod_const, hcard0]
    rw [hch, h3, h5, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases z2_eq_zero_or_one (e i) with he | he <;> rcases z2_eq_zero_or_one (c i) with hc | hc <;>
      simp [he, hc]
  rw [Finset.sum_congr rfl fun e _ => hprod e]
  -- Apply `Fintype.prod_sum` to swap `∑_{e : Fin m → ZMod 2} ∏ i` into `∏ i, ∑_{b : ZMod 2}`:
  have hswap := (Fintype.prod_sum fun (i : Fin m) (b : ZMod 2) =>
    if b = 0 then (5 : ℤ) else (if c i = 0 then 3 else -3)).symm
  rw [hswap]
  have hfactor : ∀ i : Fin m,
      (∑ b : ZMod 2, if b = 0 then (5 : ℤ) else (if c i = 0 then 3 else -3)) =
        2 * (if c i = 0 then (4 : ℤ) else 1) := by
    intro i
    have hsum2 : (∑ b : ZMod 2, if b = 0 then (5 : ℤ) else (if c i = 0 then 3 else -3)) =
        (if (0 : ZMod 2) = 0 then (5 : ℤ) else (if c i = 0 then 3 else -3)) +
        (if (1 : ZMod 2) = 0 then (5 : ℤ) else (if c i = 0 then 3 else -3)) := by
      have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    rw [hsum2]
    rcases z2_eq_zero_or_one (c i) with hc | hc <;> simp [hc]
  rw [Finset.prod_congr rfl fun i _ => hfactor i, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  congr 1
  have hfilt : (∏ i : Fin m, if c i = 0 then (4 : ℤ) else 1) =
      ∏ _i ∈ (Finset.univ.filter fun i : Fin m => c i = 0), (4 : ℤ) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => c i = 0)]
    have h1 : ∏ i ∈ (Finset.univ.filter fun i : Fin m => c i = 0),
        (if c i = 0 then (4 : ℤ) else 1) =
        ∏ _i ∈ (Finset.univ.filter fun i : Fin m => c i = 0), (4 : ℤ) :=
      Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
    have h2 : ∏ i ∈ (Finset.univ.filter fun i : Fin m => ¬ c i = 0),
        (if c i = 0 then (4 : ℤ) else 1) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [(Finset.mem_filter.mp hi).2]
    rw [h1, h2, mul_one]
  have hcard0 : (Finset.univ.filter fun i : Fin m => c i = 0).card = m - hammingWeight c :=
    card_filter_zero_eq_sub_weight c
  rw [hfilt, Finset.prod_const, hcard0]

/-- **Core Integer MacWilliams Moment Inequality (`macwilliams_moment_integer_floor`):**
For EVERY binary linear code `C ≤ (Fin m → ZMod 2)`:
**`5 ^ m * 2 ^ finrank(C) ≤ 2 ^ m * ∑ c ∈ C, 4 ^ (m - hammingWeight c)`**! -/
theorem macwilliams_moment_integer_floor {m : ℕ}
    (C : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    open Classical in
    5 ^ m * 2 ^ Module.finrank (ZMod 2) C ≤
      2 ^ m * ∑ c ∈ (Finset.univ.filter fun c : Fin m → ZMod 2 => c ∈ C), 4 ^ (m - hammingWeight c) := by
  classical
  let Cset := Finset.univ.filter fun c : Fin m → ZMod 2 => c ∈ C
  have hZ : (5 : ℤ) ^ m * (Cset.card : ℤ) ≤
      (2 : ℤ) ^ m * ∑ c ∈ Cset, (4 : ℤ) ^ (m - hammingWeight c) := by
    have hrhs : (2 : ℤ) ^ m * ∑ c ∈ Cset, (4 : ℤ) ^ (m - hammingWeight c) =
        ∑ e : Fin m → ZMod 2,
          (3 : ℤ) ^ hammingWeight e * (5 : ℤ) ^ (m - hammingWeight e) *
            (∑ c ∈ Cset, f2CharZ c e) := by
      rw [Finset.mul_sum]
      calc ∑ c ∈ Cset, (2 : ℤ) ^ m * (4 : ℤ) ^ (m - hammingWeight c)
          = ∑ c ∈ Cset, ∑ e : Fin m → ZMod 2,
              f2CharZ c e * 3 ^ hammingWeight e * 5 ^ (m - hammingWeight e) :=
            Finset.sum_congr rfl fun c _ => (sum_weighted_char_5_3 c).symm
        _ = ∑ e : Fin m → ZMod 2, ∑ c ∈ Cset,
              f2CharZ c e * 3 ^ hammingWeight e * 5 ^ (m - hammingWeight e) := Finset.sum_comm
        _ = ∑ e : Fin m → ZMod 2,
              (3 : ℤ) ^ hammingWeight e * (5 : ℤ) ^ (m - hammingWeight e) *
                (∑ c ∈ Cset, f2CharZ c e) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by ring
    rw [hrhs]
    have hnonneg : ∀ e : Fin m → ZMod 2,
        (0 : ℤ) ≤ (3 : ℤ) ^ hammingWeight e * (5 : ℤ) ^ (m - hammingWeight e) *
          (∑ c ∈ Cset, f2CharZ c e) := fun e =>
      mul_nonneg (by positivity) (sum_f2CharZ_subspace_nonneg C e)
    have hsingle := Finset.single_le_sum (fun e _ => hnonneg e) (Finset.mem_univ (0 : Fin m → ZMod 2))
    have hwt0 : hammingWeight (0 : Fin m → ZMod 2) = 0 := by unfold hammingWeight; simp
    have hsum0 : ∑ c ∈ Cset, f2CharZ c 0 = (Cset.card : ℤ) := by
      have h1 : ∀ c ∈ Cset, f2CharZ c 0 = 1 := fun c _ => f2CharZ_zero_right c
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hwt0, hsum0] at hsingle
    simp only [pow_zero, one_mul, Nat.sub_zero] at hsingle
    exact hsingle
  rw [← card_filter_subspace_eq_pow_finrank C]
  exact_mod_cast hZ

/-- **Abel Summation Over Daykin Cumulative Bounds (`abel_sum_daykin_weight_bound`):**
For ANY binary linear code `C ≤ (Fin m → ZMod 2)` with coset factor `2^κ` and codim shift `t < n`
satisfying:
1. `Module.finrank (ZMod 2) C + κ ≤ 2 * n - 1`, and
2. `∀ r, r + t < n → |{v ∈ C | wt(v) ≤ r}| * 2^κ ≤ 4^(r + t)`,
we have the exact pure-`ℕ` bound (valid for ALL `m ≥ 0`, including `m = 0`!):
**`4 * 2^κ * ∑ c ∈ C, 4^(m - wt c) ≤ (3 * n + 3) * 4^m * 4^t`**! -/
theorem abel_sum_daykin_weight_bound {m κ t n : ℕ} (hn : 1 ≤ n) (ht : t < n)
    (C : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hdim_ub : Module.finrank (ZMod 2) C + κ ≤ 2 * n - 1)
    (hwt : open Classical in
      ∀ r, r + t < n →
        (Finset.univ.filter fun v : Fin m → ZMod 2 => v ∈ C ∧ hammingWeight v ≤ r).card * 2 ^ κ ≤
          4 ^ (r + t)) :
    open Classical in
    4 * 2 ^ κ * (∑ c ∈ (Finset.univ.filter fun c : Fin m → ZMod 2 => c ∈ C), 4 ^ (m - hammingWeight c)) ≤
      (3 * n + 3) * 4 ^ m * 4 ^ t := by
  classical
  let Cset := Finset.univ.filter fun c : Fin m → ZMod 2 => c ∈ C
  let R := min m (n - 1 - t)
  have hRm : R ≤ m := Nat.min_le_left _ _
  have hRn : R + t < n := by omega
  -- Split `Cset` into `{wt ≤ R}` and `{wt > R}`:
  have hsplit : ∑ c ∈ Cset, 4 ^ (m - hammingWeight c) =
      (∑ c ∈ Cset.filter fun c => hammingWeight c ≤ R, 4 ^ (m - hammingWeight c)) +
      (∑ c ∈ Cset.filter fun c => ¬ hammingWeight c ≤ R, 4 ^ (m - hammingWeight c)) :=
    (Finset.sum_filter_add_sum_filter_not Cset (fun c => hammingWeight c ≤ R) _).symm
  -- Part A: Abel summation on `j = 0 .. R`:
  let S : ℕ → ℕ := fun r =>
    (Finset.univ.filter fun v : Fin m → ZMod 2 => v ∈ C ∧ hammingWeight v ≤ r).card
  let A : ℕ → ℕ := fun j =>
    (Finset.univ.filter fun v : Fin m → ZMod 2 => v ∈ C ∧ hammingWeight v = j).card
  have hA_sum : ∀ k, ∑ j ∈ Finset.range (k + 1), A j = S k := by
    intro k
    have hbij : (Finset.univ.filter fun v : Fin m → ZMod 2 => v ∈ C ∧ hammingWeight v ≤ k).card =
        ∑ j ∈ Finset.range (k + 1),
          (Finset.univ.filter fun v : Fin m → ZMod 2 => v ∈ C ∧ hammingWeight v = j).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · intro ⟨hvC, hwtv⟩; exact ⟨hammingWeight v, by omega, hvC, rfl⟩
        · rintro ⟨j, hj, hvC, rfl⟩; exact ⟨hvC, by omega⟩
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_filter]; intro v _ ha hb; exact hab (ha.2.symm.trans hb.2)
    exact hbij.symm
  have hA_eq : ∑ c ∈ Cset.filter fun c => hammingWeight c ≤ R, 4 ^ (m - hammingWeight c) =
      ∑ j ∈ Finset.range (R + 1), A j * 4 ^ (m - j) := by
    have hpart : (Cset.filter fun c => hammingWeight c ≤ R) =
        (Finset.range (R + 1)).biUnion
          (fun j => Finset.univ.filter fun v : Fin m → ZMod 2 => v ∈ C ∧ hammingWeight v = j) := by
      ext v
      simp only [Cset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · intro ⟨hvC, hwtv⟩; exact ⟨hammingWeight v, by omega, hvC, rfl⟩
      · rintro ⟨j, hj, hvC, rfl⟩; exact ⟨hvC, by omega⟩
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hconst : ∀ v ∈ (Finset.univ.filter fun v : Fin m → ZMod 2 => v ∈ C ∧ hammingWeight v = j),
          4 ^ (m - hammingWeight v) = 4 ^ (m - j) := fun v hv => by
        rw [(Finset.mem_filter.mp hv).2.2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]; intro v _ ha hb; exact hab (ha.2.symm.trans hb.2)
  have hAbel : ∀ k, k ≤ m →
      4 * (∑ j ∈ Finset.range (k + 1), A j * 4 ^ (m - j)) =
        4 * S k * 4 ^ (m - k) + ∑ r ∈ Finset.range k, 3 * S r * 4 ^ (m - r) := by
    intro k hk
    induction k with
    | zero =>
        have hS0 : A 0 = S 0 := by simpa using hA_sum 0
        rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
            Finset.range_zero, Finset.sum_empty, Nat.sub_zero, add_zero, hS0]
        ring
    | succ k ih =>
        have hSk : S (k + 1) = S k + A (k + 1) := by
          rw [← hA_sum (k + 1), Finset.sum_range_succ, hA_sum k]
        rw [Finset.sum_range_succ, mul_add, ih (by omega), Finset.sum_range_succ]
        have hpow : 4 ^ (m - k) = 4 * 4 ^ (m - (k + 1)) := by
          rw [← pow_succ']; congr 1; omega
        rw [hSk, hpow]
        ring
  have hPartA : 4 * 2 ^ κ * (∑ c ∈ Cset.filter fun c => hammingWeight c ≤ R, 4 ^ (m - hammingWeight c)) ≤
      (3 * n + 1) * 4 ^ m * 4 ^ t := by
    rw [hA_eq]
    have hAb := hAbel R hRm
    have hmul : 4 * 2 ^ κ * (∑ j ∈ Finset.range (R + 1), A j * 4 ^ (m - j)) =
        4 * (S R * 2 ^ κ) * 4 ^ (m - R) + ∑ r ∈ Finset.range R, 3 * (S r * 2 ^ κ) * 4 ^ (m - r) := by
      have h1 : 4 * 2 ^ κ * (∑ j ∈ Finset.range (R + 1), A j * 4 ^ (m - j)) =
          2 ^ κ * (4 * ∑ j ∈ Finset.range (R + 1), A j * 4 ^ (m - j)) := by ring
      rw [h1, hAb, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun r _ => by ring
    rw [hmul]
    have hterm1 : 4 * (S R * 2 ^ κ) * 4 ^ (m - R) ≤ 4 * 4 ^ m * 4 ^ t := by
      have hSR := hwt R hRn
      calc 4 * (S R * 2 ^ κ) * 4 ^ (m - R)
          ≤ 4 * 4 ^ (R + t) * 4 ^ (m - R) := by gcongr
        _ = 4 * (4 ^ R * 4 ^ (m - R)) * 4 ^ t := by rw [pow_add]; ring
        _ = 4 * 4 ^ m * 4 ^ t := by rw [← pow_add, Nat.add_sub_cancel' hRm]
    have hterm2 : ∑ r ∈ Finset.range R, 3 * (S r * 2 ^ κ) * 4 ^ (m - r) ≤ 3 * R * 4 ^ m * 4 ^ t := by
      calc ∑ r ∈ Finset.range R, 3 * (S r * 2 ^ κ) * 4 ^ (m - r)
          ≤ ∑ r ∈ Finset.range R, (3 * 4 ^ m * 4 ^ t) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hrR : r < R := Finset.mem_range.mp hr
            have hSr := hwt r (by omega)
            calc 3 * (S r * 2 ^ κ) * 4 ^ (m - r)
                ≤ 3 * 4 ^ (r + t) * 4 ^ (m - r) := by gcongr
              _ = 3 * (4 ^ r * 4 ^ (m - r)) * 4 ^ t := by rw [pow_add]; ring
              _ = 3 * 4 ^ m * 4 ^ t := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        _ = 3 * R * 4 ^ m * 4 ^ t := by simp [Finset.sum_const]; ring
    have hR_le : R ≤ n - 1 := by omega
    calc 4 * (S R * 2 ^ κ) * 4 ^ (m - R) + ∑ r ∈ Finset.range R, 3 * (S r * 2 ^ κ) * 4 ^ (m - r)
        ≤ 4 * 4 ^ m * 4 ^ t + 3 * R * 4 ^ m * 4 ^ t := Nat.add_le_add hterm1 hterm2
      _ = (3 * R + 4) * 4 ^ m * 4 ^ t := by ring
      _ ≤ (3 * n + 1) * 4 ^ m * 4 ^ t := by
          have : 3 * R + 4 ≤ 3 * n + 1 := by omega
          gcongr
  -- Part B: Codewords with `wt c > R`:
  have hPartB : 4 * 2 ^ κ * (∑ c ∈ Cset.filter fun c => ¬ hammingWeight c ≤ R, 4 ^ (m - hammingWeight c)) ≤
      2 * 4 ^ m * 4 ^ t := by
    by_cases hmR : m ≤ n - 1 - t
    · -- Then `R = m`, so NO vector in `Fin m → ZMod 2` has `wt c > m`, sum is `0`!
      have hEmpty : Cset.filter (fun c => ¬ hammingWeight c ≤ R) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro c _
        have hle : hammingWeight c ≤ m := by
          unfold hammingWeight; exact le_trans (Finset.card_le_univ _) (by simp)
        omega
      rw [hEmpty, Finset.sum_empty, mul_zero]; exact Nat.zero_le _
    · -- Then `R = n - 1 - t`, so every `wt c > R` satisfies `n - t ≤ wt c ≤ m`, hence `m - wt c ≤ m - (n - t)`:
      have hR_eq : R = n - 1 - t := by omega
      have hmn : n - t ≤ m := by omega
      have hsum_le : ∑ c ∈ Cset.filter fun c => ¬ hammingWeight c ≤ R, 4 ^ (m - hammingWeight c) ≤
          Cset.card * 4 ^ (m - (n - t)) := by
        calc ∑ c ∈ Cset.filter fun c => ¬ hammingWeight c ≤ R, 4 ^ (m - hammingWeight c)
            ≤ ∑ _c ∈ Cset.filter fun c => ¬ hammingWeight c ≤ R, 4 ^ (m - (n - t)) := by
              refine Finset.sum_le_sum fun c hc => ?_
              have hgt : R < hammingWeight c := Nat.lt_of_not_ge (Finset.mem_filter.mp hc).2
              exact Nat.pow_le_pow_right (by omega) (by omega)
          _ = (Cset.filter fun c => ¬ hammingWeight c ≤ R).card * 4 ^ (m - (n - t)) := by simp
          _ ≤ Cset.card * 4 ^ (m - (n - t)) :=
              Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      have hcard_ub : 2 ^ κ * Cset.card ≤ 2 ^ (2 * n - 1) := by
        rw [card_filter_subspace_eq_pow_finrank C, ← pow_add, add_comm]
        exact Nat.pow_le_pow_right (by omega) hdim_ub
      have h4pow : 4 * 2 ^ (2 * n - 1) * 4 ^ (m - (n - t)) = 2 * 4 ^ m * 4 ^ t := by
        have h24 : 4 * 2 ^ (2 * n - 1) = 2 * 4 ^ n := by
          have h1 : 4 ^ n = 2 ^ (2 * n) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
          rw [h1]
          have h2 : 2 * n = (2 * n - 1) + 1 := by omega
          conv_rhs => rw [h2, pow_succ]
          ring
        rw [h24]
        calc 2 * 4 ^ n * 4 ^ (m - (n - t))
            = 2 * (4 ^ (n - t) * 4 ^ (m - (n - t))) * 4 ^ t := by
              have : 4 ^ n = 4 ^ (n - t) * 4 ^ t := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
              rw [this]; ring
          _ = 2 * 4 ^ m * 4 ^ t := by rw [← pow_add, Nat.add_sub_cancel' hmn]
      calc 4 * 2 ^ κ * (∑ c ∈ Cset.filter fun c => ¬ hammingWeight c ≤ R, 4 ^ (m - hammingWeight c))
          ≤ 4 * 2 ^ κ * (Cset.card * 4 ^ (m - (n - t))) := Nat.mul_le_mul_left _ hsum_le
        _ = 4 * (2 ^ κ * Cset.card) * 4 ^ (m - (n - t)) := by ring
        _ ≤ 4 * 2 ^ (2 * n - 1) * 4 ^ (m - (n - t)) := by gcongr
        _ = 2 * 4 ^ m * 4 ^ t := h4pow
  rw [hsplit, mul_add]
  calc 4 * 2 ^ κ * (∑ c ∈ Cset.filter fun c => hammingWeight c ≤ R, 4 ^ (m - hammingWeight c)) +
        4 * 2 ^ κ * (∑ c ∈ Cset.filter fun c => ¬ hammingWeight c ≤ R, 4 ^ (m - hammingWeight c))
      ≤ (3 * n + 1) * 4 ^ m * 4 ^ t + 2 * 4 ^ m * 4 ^ t := Nat.add_le_add hPartA hPartB
    _ = (3 * n + 3) * 4 ^ m * 4 ^ t := by ring

/-- **Unified MacWilliams–Daykin Code Floor (`macwilliams_daykin_code_floor`):**
For ANY binary linear code `C ≤ (Fin m → ZMod 2)` satisfying the coset-shifted Daykin hypothesis
with `t < n`, `finrank C + κ ≤ 2n - 1`, and `|C_{≤ r}| · 2^κ ≤ 4^{r + t}` (`r + t < n`):
**`5 ^ m * 2 ^ (finrank C + κ + 2) ≤ (3 * n + 3) * 8 ^ m * 4 ^ t`**! -/
theorem macwilliams_daykin_code_floor {m κ t n : ℕ} (hn : 1 ≤ n) (ht : t < n)
    (C : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hdim_ub : Module.finrank (ZMod 2) C + κ ≤ 2 * n - 1)
    (hwt : open Classical in
      ∀ r, r + t < n →
        (Finset.univ.filter fun v : Fin m → ZMod 2 => v ∈ C ∧ hammingWeight v ≤ r).card * 2 ^ κ ≤
          4 ^ (r + t)) :
    5 ^ m * 2 ^ (Module.finrank (ZMod 2) C + κ + 2) ≤ (3 * n + 3) * 8 ^ m * 4 ^ t := by
  classical
  have hMW := macwilliams_moment_integer_floor C
  have hAb := abel_sum_daykin_weight_bound hn ht C hdim_ub hwt
  have h8 : 2 ^ m * 4 ^ m = 8 ^ m := by rw [← mul_pow]; norm_num
  have hpow2 : 4 * 2 ^ κ * 2 ^ Module.finrank (ZMod 2) C = 2 ^ (Module.finrank (ZMod 2) C + κ + 2) := by
    rw [pow_add, pow_add]; norm_num; ring
  calc 5 ^ m * 2 ^ (Module.finrank (ZMod 2) C + κ + 2)
      = 4 * 2 ^ κ * (5 ^ m * 2 ^ Module.finrank (ZMod 2) C) := by rw [← hpow2]; ring
    _ ≤ 4 * 2 ^ κ * (2 ^ m * ∑ c ∈ (Finset.univ.filter fun c : Fin m → ZMod 2 => c ∈ C),
          4 ^ (m - hammingWeight c)) := Nat.mul_le_mul_left _ hMW
    _ = 2 ^ m * (4 * 2 ^ κ * ∑ c ∈ (Finset.univ.filter fun c : Fin m → ZMod 2 => c ∈ C),
          4 ^ (m - hammingWeight c)) := by ring
    _ ≤ 2 ^ m * ((3 * n + 3) * 4 ^ m * 4 ^ t) := Nat.mul_le_mul_left _ hAb
    _ = (3 * n + 3) * (2 ^ m * 4 ^ m) * 4 ^ t := by ring
    _ = (3 * n + 3) * 8 ^ m * 4 ^ t := by rw [h8]

/-- Helper: every finite-dimensional subspace `C` of dimension `≥ k` contains a subcode of EXACT dimension `k`. -/
lemma exists_subcode_of_finrank_eq {m k : ℕ}
    (C : Submodule (ZMod 2) (Fin m → ZMod 2)) (hk : k ≤ Module.finrank (ZMod 2) C) :
    ∃ C0 : Submodule (ZMod 2) (Fin m → ZMod 2),
      C0 ≤ C ∧ Module.finrank (ZMod 2) C0 = k := by
  classical
  -- Induct on `d := Module.finrank (ZMod 2) C - k` by intersecting with hyperplanes:
  generalize hd : Module.finrank (ZMod 2) C - k = d
  induction d generalizing C with
  | zero => exact ⟨C, le_rfl, by omega⟩
  | succ d ih =>
      have hpos : 0 < Module.finrank (ZMod 2) C := by omega
      have hne : C ≠ ⊥ := fun h => by rw [h, finrank_bot] at hpos; omega
      -- Pick a nonzero `v ∈ C` and take a complement of `span {v}` inside `C`!
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨v, hvC, hv0⟩
      let spanV : Submodule (ZMod 2) ↥C := Submodule.span (ZMod 2) ({⟨v, hvC⟩} : Set ↥C)
      rcases Submodule.exists_isCompl spanV with ⟨W, hW⟩
      let C1 : Submodule (ZMod 2) (Fin m → ZMod 2) := W.map C.subtype
      have hC1_le : C1 ≤ C := by rintro _ ⟨u, _, rfl⟩; exact u.2
      have hdim_span : Module.finrank (ZMod 2) spanV = 1 :=
        finrank_span_singleton (fun h => hv0 (congrArg Subtype.val h))
      have hdim_W : Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) C := by
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq spanV W
        rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdim_span] at hsup
        omega
      have hdim_C1 : Module.finrank (ZMod 2) C1 = Module.finrank (ZMod 2) W :=
        finrank_map_eq_of_inj C.subtype Subtype.val_injective W
      rcases ih C1 (by omega) (by omega) with ⟨C0, hC0_le, hC0_dim⟩
      exact ⟨C0, le_trans hC0_le hC1_le, hC0_dim⟩

/-- **Track 1C Headline (`deg2_mc_macwilliams_moment_floor` — Degree-2 MacWilliams Lower Bound `≈ 2.94954 n`):**
For EVERY `n ≥ 1` and EVERY arbitrary-depth non-bilinear `deg ≤ 2` circuit `C` computing `Mul_n`
with `m := C.mcSize`:
**`5 ^ m * 2 ^ (2 * n + 1) ≤ (3 * n + 3) * 8 ^ m`**!
This yields **`MC_{deg ≤ 2}(Mul_n) ≥ (2 / (3 - log₂ 5)) n - O(log n) ≈ 2.94954 n`** —
an asymptotic degree-2 lower bound derived via the MacWilliams moment inequality and Daykin Hankel counts! -/
theorem deg2_mc_macwilliams_moment_floor {n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n))
    (hdeg2 : IsDeg2Program C.prog) :
    5 ^ C.mcSize * 2 ^ (2 * n + 1) ≤ (3 * n + 3) * 8 ^ C.mcSize := by
  classical
  rcases circuit_to_hankel_weight_code_deg2 hn C hC hdeg2 with ⟨C_code, hdim, hwt⟩
  rcases exists_subcode_of_finrank_eq C_code hdim with ⟨C0, hC0_le, hC0_dim⟩
  have hMW := macwilliams_daykin_code_floor (κ := 0) (t := 0) hn (by omega) C0 (by omega)
    (fun r hr => by
      simp only [pow_zero, mul_one, add_zero]
      have hsub : (Finset.univ.filter fun v : Fin C.mcSize → ZMod 2 => v ∈ C0 ∧ hammingWeight v ≤ r) ⊆
          (Finset.univ.filter fun v : Fin C.mcSize → ZMod 2 => v ∈ C_code ∧ hammingWeight v ≤ r) := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨hC0_le hv.1, hv.2⟩
      exact le_trans (Finset.card_le_card hsub) (hwt r hr))
  simp only [hC0_dim, add_zero, pow_zero, mul_one] at hMW
  have hexp : 2 * n - 1 + 2 = 2 * n + 1 := by omega
  rwa [hexp] at hMW

/-- **Track 1C Integer-Cleared Linear Corollary (`deg2_mc_macwilliams_linear`):**
Every arbitrary-depth non-bilinear `deg ≤ 2` circuit computing `Mul_n` (`n ≥ 1`) satisfies
**`174 * n ≤ 59 * C.mcSize + 87 * (Nat.clog 2 (n + 1) + 1)`**
(i.e. **`MC_{deg ≤ 2}(Mul_n) ≥ (174/59) n - O(log n) ≈ 2.94915 n`**!). -/
theorem deg2_mc_macwilliams_linear {n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n))
    (hdeg2 : IsDeg2Program C.prog) :
    174 * n ≤ 59 * C.mcSize + 87 * (Nat.clog 2 (n + 1) + 1) := by
  let m := C.mcSize
  have hMW := deg2_mc_macwilliams_moment_floor hn C hC hdeg2
  -- Cancel factor `4`: `3 * n + 3 ≤ 4 * (n + 1)` gives `5^m * 2^{2n - 1} ≤ (n + 1) * 8^m`:
  have hclean : 5 ^ m * 2 ^ (2 * n - 1) ≤ (n + 1) * 8 ^ m := by
    have h4 : 4 * (5 ^ m * 2 ^ (2 * n - 1)) ≤ 4 * ((n + 1) * 8 ^ m) := by
      have h21 : 4 * 2 ^ (2 * n - 1) = 2 ^ (2 * n + 1) := by
        have : 2 * n + 1 = (2 * n - 1) + 2 := by omega
        rw [this, pow_add]; ring
      have h34 : 3 * n + 3 ≤ 4 * (n + 1) := by omega
      calc 4 * (5 ^ m * 2 ^ (2 * n - 1))
          = 5 ^ m * 2 ^ (2 * n + 1) := by rw [← h21]; ring
        _ ≤ (3 * n + 3) * 8 ^ m := hMW
        _ ≤ 4 * (n + 1) * 8 ^ m := Nat.mul_le_mul_right _ h34
        _ = 4 * ((n + 1) * 8 ^ m) := by ring
    exact Nat.le_of_mul_le_mul_left h4 (by omega)
  -- Raise to 87th power and use `2^202 ≤ 5^87` (`8^87 = 2^261`, `261 - 202 = 59`!):
  have hcert : 2 ^ 202 ≤ 5 ^ 87 := by norm_num
  let L := Nat.clog 2 (n + 1)
  have hL : n + 1 ≤ 2 ^ L := Nat.le_pow_clog (by omega) (n + 1)
  have hL1 : 2 ^ (202 * m + 87 * (2 * n - 1)) = (2 ^ 202) ^ m * (2 ^ (2 * n - 1)) ^ 87 := by
    rw [pow_add, pow_mul, mul_comm 87 (2 * n - 1), pow_mul]
  have hM1 : (5 ^ 87) ^ m * (2 ^ (2 * n - 1)) ^ 87 = (5 ^ m * 2 ^ (2 * n - 1)) ^ 87 := by
    rw [mul_pow, ← pow_mul 5 87 m, ← pow_mul 5 m 87, mul_comm 87 m]
  have hR1 : (2 ^ L * 8 ^ m) ^ 87 = 2 ^ (87 * L + 261 * m) := by
    have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
    rw [mul_pow, ← pow_mul, h8, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1; ring
  have h87 : 2 ^ (202 * m + 87 * (2 * n - 1)) ≤ 2 ^ (87 * L + 261 * m) := by
    calc 2 ^ (202 * m + 87 * (2 * n - 1))
        = (2 ^ 202) ^ m * (2 ^ (2 * n - 1)) ^ 87 := hL1
      _ ≤ (5 ^ 87) ^ m * (2 ^ (2 * n - 1)) ^ 87 := by gcongr
      _ = (5 ^ m * 2 ^ (2 * n - 1)) ^ 87 := hM1
      _ ≤ ((n + 1) * 8 ^ m) ^ 87 := Nat.pow_le_pow_left hclean 87
      _ ≤ (2 ^ L * 8 ^ m) ^ 87 := by gcongr
      _ = 2 ^ (87 * L + 261 * m) := hR1
  have hexp : 202 * m + 87 * (2 * n - 1) ≤ 87 * L + 261 * m :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h87
  dsimp only [m, L] at hexp
  omega

/-- Concrete small-`n` lower-bound corollaries directly from `deg2_mc_macwilliams_moment_floor`:
`MC_{deg ≤ 2}(Mul_5) ≥ 11`, `Mul_6 ≥ 13`, `Mul_7 ≥ 16`, `Mul_8 ≥ 19`. -/
theorem mul5_deg2_mc_ge_eleven
    (C : MCCircuit (5 + 5) (5 + 5 - 1)) (hC : C.computes (polyMulF2Sym 5))
    (hdeg2 : IsDeg2Program C.prog) : 11 ≤ C.mcSize := by
  have h := deg2_mc_macwilliams_moment_floor (n := 5) (by omega) C hC hdeg2
  by_contra hlt; push Not at hlt
  have hpow : 8 ^ C.mcSize * 5 ^ (10 - C.mcSize) ≤ 8 ^ 10 := by
    calc 8 ^ C.mcSize * 5 ^ (10 - C.mcSize)
        ≤ 8 ^ C.mcSize * 8 ^ (10 - C.mcSize) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 8 ^ 10 := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have hmul : 5 ^ 10 * 2 ^ 11 ≤ 18 * 8 ^ 10 := by
    calc 5 ^ 10 * 2 ^ 11 = (5 ^ C.mcSize * 2 ^ 11) * 5 ^ (10 - C.mcSize) := by
            rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' (by omega)]
      _ ≤ (18 * 8 ^ C.mcSize) * 5 ^ (10 - C.mcSize) := Nat.mul_le_mul_right _ h
      _ = 18 * (8 ^ C.mcSize * 5 ^ (10 - C.mcSize)) := by ring
      _ ≤ 18 * 8 ^ 10 := Nat.mul_le_mul_left _ hpow
  norm_num at hmul

theorem mul6_deg2_mc_ge_thirteen
    (C : MCCircuit (6 + 6) (6 + 6 - 1)) (hC : C.computes (polyMulF2Sym 6))
    (hdeg2 : IsDeg2Program C.prog) : 13 ≤ C.mcSize := by
  have h := deg2_mc_macwilliams_moment_floor (n := 6) (by omega) C hC hdeg2
  by_contra hlt; push Not at hlt
  have hpow : 8 ^ C.mcSize * 5 ^ (12 - C.mcSize) ≤ 8 ^ 12 := by
    calc 8 ^ C.mcSize * 5 ^ (12 - C.mcSize)
        ≤ 8 ^ C.mcSize * 8 ^ (12 - C.mcSize) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 8 ^ 12 := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have hmul : 5 ^ 12 * 2 ^ 13 ≤ 21 * 8 ^ 12 := by
    calc 5 ^ 12 * 2 ^ 13 = (5 ^ C.mcSize * 2 ^ 13) * 5 ^ (12 - C.mcSize) := by
            rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' (by omega)]
      _ ≤ (21 * 8 ^ C.mcSize) * 5 ^ (12 - C.mcSize) := Nat.mul_le_mul_right _ h
      _ = 21 * (8 ^ C.mcSize * 5 ^ (12 - C.mcSize)) := by ring
      _ ≤ 21 * 8 ^ 12 := Nat.mul_le_mul_left _ hpow
  norm_num at hmul

theorem mul7_deg2_mc_ge_sixteen
    (C : MCCircuit (7 + 7) (7 + 7 - 1)) (hC : C.computes (polyMulF2Sym 7))
    (hdeg2 : IsDeg2Program C.prog) : 16 ≤ C.mcSize := by
  have h := deg2_mc_macwilliams_moment_floor (n := 7) (by omega) C hC hdeg2
  by_contra hlt; push Not at hlt
  have hpow : 8 ^ C.mcSize * 5 ^ (15 - C.mcSize) ≤ 8 ^ 15 := by
    calc 8 ^ C.mcSize * 5 ^ (15 - C.mcSize)
        ≤ 8 ^ C.mcSize * 8 ^ (15 - C.mcSize) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 8 ^ 15 := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have hmul : 5 ^ 15 * 2 ^ 15 ≤ 24 * 8 ^ 15 := by
    calc 5 ^ 15 * 2 ^ 15 = (5 ^ C.mcSize * 2 ^ 15) * 5 ^ (15 - C.mcSize) := by
            rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' (by omega)]
      _ ≤ (24 * 8 ^ C.mcSize) * 5 ^ (15 - C.mcSize) := Nat.mul_le_mul_right _ h
      _ = 24 * (8 ^ C.mcSize * 5 ^ (15 - C.mcSize)) := by ring
      _ ≤ 24 * 8 ^ 15 := Nat.mul_le_mul_left _ hpow
  norm_num at hmul

theorem mul8_deg2_mc_ge_nineteen
    (C : MCCircuit (8 + 8) (8 + 8 - 1)) (hC : C.computes (polyMulF2Sym 8))
    (hdeg2 : IsDeg2Program C.prog) : 19 ≤ C.mcSize := by
  have h := deg2_mc_macwilliams_moment_floor (n := 8) (by omega) C hC hdeg2
  by_contra hlt; push Not at hlt
  have hpow : 8 ^ C.mcSize * 5 ^ (18 - C.mcSize) ≤ 8 ^ 18 := by
    calc 8 ^ C.mcSize * 5 ^ (18 - C.mcSize)
        ≤ 8 ^ C.mcSize * 8 ^ (18 - C.mcSize) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 8 ^ 18 := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have hmul : 5 ^ 18 * 2 ^ 17 ≤ 27 * 8 ^ 18 := by
    calc 5 ^ 18 * 2 ^ 17 = (5 ^ C.mcSize * 2 ^ 17) * 5 ^ (18 - C.mcSize) := by
            rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' (by omega)]
      _ ≤ (27 * 8 ^ C.mcSize) * 5 ^ (18 - C.mcSize) := Nat.mul_le_mul_right _ h
      _ = 27 * (8 ^ C.mcSize * 5 ^ (18 - C.mcSize)) := by ring
      _ ≤ 27 * 8 ^ 18 := Nat.mul_le_mul_left _ hpow
  norm_num at hmul

/-! ## Section 3: Track 2 — Multiplicative Depth, Layer Peeling, Restricted Daykin/MacWilliams Coding, `(2 + c_d) n` for ALL Constant Depths `d`, & Unrestricted Size–Depth Tradeoff -/

/-! ### 3.1 Exact Multiplicative Depth (`mcCircuit_multDepth`) & Layer Partition -/

/-- Multiplicative depth of an `MCAffine k` form given the depths `dep : Fin k → ℕ` of existing wires. -/
def affDepth {k : ℕ} (dep : Fin k → ℕ) (L : MCAffine k) : ℕ :=
  (Finset.univ.filter fun i : Fin k => L.mask i = true).sup dep

/-- Multiplicative depth of every wire `i : Fin (n + k)` in an `MCProgram n k`.
Primary inputs (`i < n`) have depth `0`; each `AND` gate `L · R` has depth
`1 + max (affDepth dep L) (affDepth dep R)`. -/
def progWireDepth {n : ℕ} : {k : ℕ} → MCProgram n k → Fin (n + k) → ℕ
  | 0, .nil => fun _ => 0
  | _ + 1, .snoc prev gate =>
      let dep := (progWireDepth prev)
      let gdep := 1 + max (affDepth dep gate.left) (affDepth dep gate.right)
      Fin.snoc (α := fun _ => ℕ) dep gdep

/-- Multiplicative depth of an `MCProgram n k`: maximum wire depth across all wires. -/
def progMultDepth {n k : ℕ} (P : MCProgram n k) : ℕ :=
  Finset.univ.sup (progWireDepth P)

/-- Multiplicative depth `d_nl(C)` of an unrestricted `MCCircuit`. -/
def mcCircuit_multDepth {n m : ℕ} (C : MCCircuit n m) : ℕ :=
  (progMultDepth C.prog)

/-- The `ZMod 2`-valued Boolean function computed by wire `i` of `P`. -/
def progWireFun {d m : ℕ} (P : MCProgram d m) (i : Fin (d + m)) : F2Fun (Fin d → ZMod 2) :=
  fun x => boolToZ2 (P.evalWires (fun j => z2ToBool (x j)) i)

lemma progWireDepth_primary {d m : ℕ} (P : MCProgram d m) (i : Fin d) :
    (progWireDepth P) ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d m)⟩ = 0 := by
  induction P with
  | nil => rfl
  | @snoc k prev gate ih =>
      have hcast : (⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d (k + 1))⟩ : Fin (d + (k + 1))) =
          (⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d k)⟩ : Fin (d + k)).castSucc := rfl
      rw [hcast]
      change Fin.snoc (α := fun _ => ℕ) (progWireDepth prev) _ _ = 0
      rw [Fin.snoc_castSucc]
      exact ih

lemma progWireDepth_gate_pos {d m : ℕ} (P : MCProgram d m) (g : Fin m) :
    1 ≤ (progWireDepth P) ⟨d + g.1, by omega⟩ := by
  induction P with
  | nil => exact g.elim0
  | @snoc k prev gate ih =>
      by_cases hgk : g.1 < k
      · have hcast : (⟨d + g.1, by omega⟩ : Fin (d + (k + 1))) =
            (⟨d + g.1, by omega⟩ : Fin (d + k)).castSucc := rfl
        rw [hcast]
        change 1 ≤ Fin.snoc (α := fun _ => ℕ) (progWireDepth prev) _ _
        rw [Fin.snoc_castSucc]
        exact ih ⟨g.1, hgk⟩
      · have hlast : (⟨d + g.1, by omega⟩ : Fin (d + (k + 1))) = Fin.last (d + k) := by
          apply Fin.ext; dsimp [Fin.last]; omega
        rw [hlast]
        change 1 ≤ Fin.snoc (α := fun _ => ℕ) (progWireDepth prev) _ (Fin.last (d + k))
        rw [Fin.snoc_last]
        omega

lemma progWireDepth_le_multDepth {d m : ℕ} (P : MCProgram d m) (i : Fin (d + m)) :
    (progWireDepth P) i ≤ (progMultDepth P) :=
  Finset.le_sup (f := (progWireDepth P)) (Finset.mem_univ i)

lemma progMultDepth_pos_of_pos {d m : ℕ} (P : MCProgram d m) (hm : 1 ≤ m) :
    1 ≤ (progMultDepth P) :=
  le_trans (progWireDepth_gate_pos P ⟨0, by omega⟩) (progWireDepth_le_multDepth P _)

/-- Number of `AND` gates in `P` at exact depth `j`, at depth `≤ j`, and at depth `> j`. -/
def progLayerCount {d m : ℕ} (P : MCProgram d m) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun g : Fin m => (progWireDepth P) ⟨d + g.1, by omega⟩ = j).card

def progLeLayerCount {d m : ℕ} (P : MCProgram d m) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun g : Fin m => (progWireDepth P) ⟨d + g.1, by omega⟩ ≤ j).card

def progGtLayerCount {d m : ℕ} (P : MCProgram d m) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun g : Fin m => j < (progWireDepth P) ⟨d + g.1, by omega⟩).card

lemma progLeLayerCount_zero {d m : ℕ} (P : MCProgram d m) :
    (progLeLayerCount P) 0 = 0 := by
  unfold progLeLayerCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro g _
  have := progWireDepth_gate_pos P g
  omega

lemma progLeLayerCount_succ {d m : ℕ} (P : MCProgram d m) (j : ℕ) :
    (progLeLayerCount P) (j + 1) = (progLeLayerCount P) j + (progLayerCount P) (j + 1) := by
  unfold progLeLayerCount progLayerCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  · rw [Finset.disjoint_filter]; intro g _ h1 h2; omega

lemma progLeLayerCount_add_gtLayerCount {d m : ℕ} (P : MCProgram d m) (j : ℕ) :
    (progLeLayerCount P) j + (progGtLayerCount P) j = m := by
  unfold progLeLayerCount progGtLayerCount
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (p := fun g : Fin m => (progWireDepth P) ⟨d + g.1, by omega⟩ ≤ j)
  simp only [Finset.card_univ, Fintype.card_fin, not_le] at h
  exact h

lemma progLeLayerCount_multDepth {d m : ℕ} (P : MCProgram d m) :
    (progLeLayerCount P) (progMultDepth P) = m := by
  unfold progLeLayerCount
  have h : (Finset.univ.filter fun g : Fin m => (progWireDepth P) ⟨d + g.1, by omega⟩ ≤ (progMultDepth P)) =
      Finset.univ := by
    ext g; simp [progWireDepth_le_multDepth P]
  rw [h, Finset.card_univ, Fintype.card_fin]

/-- Helper: if `L : MCAffine k` has `affDepth dep L ≤ j`, and every wire `i` with `dep i ≤ j`
has its restriction in a submodule `W` containing `affineSubspace V`, then `L.eval` restricted to `V` lies in `W`. -/
lemma pullAff_mcAffine_eval_mem_of_affDepth {d k : ℕ}
    {V : Submodule (ZMod 2) (Fin d → ZMod 2)}
    {W : Submodule (ZMod 2) (F2Fun ↥V)}
    (hAff : affineSubspace ↥V ≤ W)
    (w : (Fin d → Bool) → Fin k → Bool)
    (dep : Fin k → ℕ) (j : ℕ)
    (hw : ∀ i : Fin k, dep i ≤ j →
      pullAff 0 V.subtype (fun x : Fin d → ZMod 2 => boolToZ2 (w (fun r => z2ToBool (x r)) i)) ∈ W)
    (L : MCAffine k) (hL : affDepth dep L ≤ j) :
    pullAff 0 V.subtype (fun x : Fin d → ZMod 2 => boolToZ2 (L.eval (w (fun r => z2ToBool (x r))))) ∈ W := by
  have hEq : pullAff 0 V.subtype (fun x : Fin d → ZMod 2 => boolToZ2 (L.eval (w (fun r => z2ToBool (x r))))) =
      (fun _ => boolToZ2 L.const) +
        ∑ i ∈ (Finset.univ.filter fun i : Fin k => L.mask i = true),
          pullAff 0 V.subtype (fun x : Fin d → ZMod 2 => boolToZ2 (w (fun r => z2ToBool (x r)) i)) := by
    funext v
    simp only [pullAff, LinearMap.coe_mk, AddHom.coe_mk, zero_add, MCAffine.eval,
      foldl_xor_boolToZ2, Pi.add_apply, Finset.sum_apply, boolToZ2_and]
    rw [← Fin.sum_univ_def]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => L.mask i = true)]
    have h1 : ∑ i ∈ (Finset.univ.filter fun i : Fin k => L.mask i = true),
        boolToZ2 (L.mask i) * boolToZ2 (w (fun r => z2ToBool (V.subtype v r)) i) =
        ∑ i ∈ (Finset.univ.filter fun i : Fin k => L.mask i = true),
          boolToZ2 (w (fun r => z2ToBool (V.subtype v r)) i) :=
      Finset.sum_congr rfl fun i hi => by
        rw [(Finset.mem_filter.mp hi).2]; simp [boolToZ2]
    have h2 : ∑ i ∈ (Finset.univ.filter fun i : Fin k => ¬ L.mask i = true),
        boolToZ2 (L.mask i) * boolToZ2 (w (fun r => z2ToBool (V.subtype v r)) i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hf : L.mask i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
        rw [hf]; simp [boolToZ2]
    rw [h1, h2, add_zero]
  rw [hEq]
  refine Submodule.add_mem W (hAff ⟨0, boolToZ2 L.const, fun _ => by simp⟩) ?_
  refine Submodule.sum_mem W fun i hi => hw i ?_
  exact le_trans (Finset.le_sup (f := dep) hi) hL

/-- Structural characterization of every gate `g : Fin m` in `P` at depth `j + 1`:
on any subspace `V` where all depth-`≤ j` wires are affine, EVERY gate `g` of exact depth `j + 1`
equals a product `u * v` of two affine functions on `V`! -/
lemma mcProgram_layer_gate_mul_affine {d m : ℕ} (P : MCProgram d m)
    (V : Submodule (ZMod 2) (Fin d → ZMod 2)) (j : ℕ)
    (hInv : ∀ i : Fin (d + m), (progWireDepth P) i ≤ j →
      pullAff 0 V.subtype ((progWireFun P) i) ∈ affineSubspace ↥V) :
    ∀ g : Fin m, (progWireDepth P) ⟨d + g.1, by omega⟩ = j + 1 →
      ∃ u v : F2Fun ↥V,
        u ∈ affineSubspace ↥V ∧ v ∈ affineSubspace ↥V ∧
        pullAff 0 V.subtype ((progWireFun P) ⟨d + g.1, by omega⟩) = u * v := by
  induction P with
  | nil => intro g; exact g.elim0
  | @snoc k prev gate ih =>
      have hInv_prev : ∀ i : Fin (d + k), (progWireDepth prev) i ≤ j →
          pullAff 0 V.subtype ((progWireFun prev) i) ∈ affineSubspace ↥V := by
        intro i hi
        have hi' : progWireDepth (MCProgram.snoc prev gate) i.castSucc ≤ j := by
          change Fin.snoc (α := fun _ => ℕ) (progWireDepth prev) _ i.castSucc ≤ j
          rw [Fin.snoc_castSucc]; exact hi
        have hfun : progWireFun (MCProgram.snoc prev gate) i.castSucc = (progWireFun prev) i := by
          funext x; simp [progWireFun, MCProgram.evalWires]
        rw [← hfun]; exact hInv i.castSucc hi'
      intro g hg
      by_cases hgk : g.1 < k
      · have hcast : (⟨d + g.1, by omega⟩ : Fin (d + (k + 1))) =
            (⟨d + g.1, by omega⟩ : Fin (d + k)).castSucc := rfl
        have hg' : (progWireDepth prev) ⟨d + g.1, by omega⟩ = j + 1 := by
          rw [hcast] at hg
          change Fin.snoc (α := fun _ => ℕ) (progWireDepth prev) _ _ = j + 1 at hg
          rwa [Fin.snoc_castSucc] at hg
        have hfun : progWireFun (MCProgram.snoc prev gate) ⟨d + g.1, by omega⟩ =
            (progWireFun prev) ⟨d + g.1, by omega⟩ := by
          rw [hcast]; funext x
          change boolToZ2 (Fin.snoc (α := fun _ => Bool) (prev.evalWires (fun j => z2ToBool (x j))) _
            (⟨d + g.1, by omega⟩ : Fin (d + k)).castSucc) = _
          rw [Fin.snoc_castSucc]; rfl
        rw [hfun]
        exact ih hInv_prev ⟨g.1, hgk⟩ hg'
      · have hlast : (⟨d + g.1, by omega⟩ : Fin (d + (k + 1))) = Fin.last (d + k) := by
          apply Fin.ext; dsimp [Fin.last]; omega
        rw [hlast] at hg ⊢
        change Fin.snoc (α := fun _ => ℕ) (progWireDepth prev) _ (Fin.last (d + k)) = j + 1 at hg
        rw [Fin.snoc_last] at hg
        have hL_le : affDepth (progWireDepth prev) gate.left ≤ j := by omega
        have hR_le : affDepth (progWireDepth prev) gate.right ≤ j := by omega
        let u := pullAff 0 V.subtype (fun x : Fin d → ZMod 2 =>
          boolToZ2 (gate.left.eval (prev.evalWires (fun r => z2ToBool (x r)))))
        let v := pullAff 0 V.subtype (fun x : Fin d → ZMod 2 =>
          boolToZ2 (gate.right.eval (prev.evalWires (fun r => z2ToBool (x r)))))
        have hu : u ∈ affineSubspace ↥V :=
          pullAff_mcAffine_eval_mem_of_affDepth le_rfl prev.evalWires (progWireDepth prev) j hInv_prev gate.left hL_le
        have hv : v ∈ affineSubspace ↥V :=
          pullAff_mcAffine_eval_mem_of_affDepth le_rfl prev.evalWires (progWireDepth prev) j hInv_prev gate.right hR_le
        refine ⟨u, v, hu, hv, ?_⟩
        funext x; simp [progWireFun, MCProgram.evalWires, pullAff, u, v]

/-! ### 3.2 Linear-Subspace Layer Annihilation (`greedy_affine_layer1_kill`) & Codim-`t` Alternating Rank Interlacing -/

/-- **Linear-Subspace Layer Annihilation (`greedy_affine_layer1_kill`):**
Given any subspace `V ≤ (Fin d → ZMod 2)` on which all wires of depth `≤ j` are affine,
imposing the linear parts `ℓ_g = 0` of all left affine inputs of Layer-`(j + 1)` gates yields a
linear subspace `V' ≤ V` (automatically non-empty since `0 ∈ V'`!) of relative codimension at most
`(progLayerCount P) (j + 1)` on which EVERY wire of depth `≤ j + 1` becomes affine! -/
theorem greedy_affine_layer1_kill {d m : ℕ} (P : MCProgram d m)
    (V : Submodule (ZMod 2) (Fin d → ZMod 2)) (j : ℕ)
    (hInv : ∀ i : Fin (d + m), (progWireDepth P) i ≤ j →
      pullAff 0 V.subtype ((progWireFun P) i) ∈ affineSubspace ↥V) :
    ∃ V' : Submodule (ZMod 2) (Fin d → ZMod 2),
      V' ≤ V ∧
      Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) V' + (progLayerCount P) (j + 1) ∧
      ∀ i : Fin (d + m), (progWireDepth P) i ≤ j + 1 →
        pullAff 0 V'.subtype ((progWireFun P) i) ∈ affineSubspace ↥V' := by
  classical
  let G := Finset.univ.filter fun g : Fin m => (progWireDepth P) ⟨d + g.1, by omega⟩ = j + 1
  have hfact := mcProgram_layer_gate_mul_affine P V j hInv
  -- For each `g ∈ G`, extract `(ℓ_g, c_g, v_g)` with `pullAff(z_g) = (ℓ_g + c_g) * v_g` and `v_g ∈ Aff(V)`:
  have hex_g : ∀ g : ↥G, ∃ (ℓ : ↥V →ₗ[ZMod 2] ZMod 2) (c : ZMod 2) (v : F2Fun ↥V),
      v ∈ affineSubspace ↥V ∧
      ∀ x : ↥V, pullAff 0 V.subtype ((progWireFun P) ⟨d + g.1.1, by omega⟩) x = (ℓ x + c) * v x := by
    intro g
    rcases hfact g.1 (Finset.mem_filter.mp g.2).2 with ⟨u, v, hu, hv, huv⟩
    rcases hu with ⟨ℓ, c, hu_eq⟩
    refine ⟨ℓ, c, v, hv, fun x => ?_⟩
    rw [huv, Pi.mul_apply, hu_eq x]
  let Φ : ↥V →ₗ[ZMod 2] (↥G → ZMod 2) :=
    { toFun := fun x g => (hex_g g).choose x
      map_add' := fun x y => by ext g; exact map_add (hex_g g).choose x y
      map_smul' := fun r x => by ext g; exact map_smul (hex_g g).choose r x }
  let V' : Submodule (ZMod 2) (Fin d → ZMod 2) := (LinearMap.ker Φ).map V.subtype
  have hV'_le : V' ≤ V := by rintro _ ⟨u, _, rfl⟩; exact u.2
  have hdim_V' : Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) V' + (progLayerCount P) (j + 1) := by
    have hmap : Module.finrank (ZMod 2) V' = Module.finrank (ZMod 2) (LinearMap.ker Φ) :=
      finrank_map_eq_of_inj V.subtype Subtype.val_injective (LinearMap.ker Φ)
    have hrk := LinearMap.finrank_range_add_finrank_ker Φ
    have hrg : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤ G.card := by
      have h1 := Submodule.finrank_le (LinearMap.range Φ)
      simpa using h1
    have hG_eq : G.card = progLayerCount P (j + 1) := rfl
    rw [hmap]
    omega
  -- Inclusion map `ι : V' →ₗ V`:
  let ι : ↥V' →ₗ[ZMod 2] ↥V := Submodule.inclusion hV'_le
  have hpull_comp : ∀ f : F2Fun (Fin d → ZMod 2),
      pullAff 0 V'.subtype f = pullAff 0 ι (pullAff 0 V.subtype f) := by
    intro f; funext x; simp [pullAff, ι]
  refine ⟨V', hV'_le, hdim_V', fun i hi => ?_⟩
  rcases Nat.eq_or_lt_of_le hi with hEq | hlt
  · -- Wire `i` has exact depth `j + 1`, so it MUST be a gate `i = d + g`:
    have hi_ge : d ≤ i.1 := by
      by_contra hlt_d; push Not at hlt_d
      have h0 := progWireDepth_primary P ⟨i.1, hlt_d⟩
      have hi_eq : (⟨i.1, Nat.lt_of_lt_of_le hlt_d (Nat.le_add_right d m)⟩ : Fin (d + m)) = i :=
        Fin.ext rfl
      rw [hi_eq] at h0; omega
    let g : Fin m := ⟨i.1 - d, by omega⟩
    have hg_eq : (⟨d + g.1, by omega⟩ : Fin (d + m)) = i := Fin.ext (by dsimp [g]; omega)
    have hgG : g ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hg_eq]; exact hEq⟩
    let gSub : ↥G := ⟨g, hgG⟩
    rcases (hex_g gSub).choose_spec with ⟨c, v, hvAff, hval⟩
    have hzero : ∀ x : ↥V', (hex_g gSub).choose (ι x) = 0 := by
      intro x
      rcases x.2 with ⟨u, huKer, huEq⟩
      have hιu : ι x = u := Subtype.ext huEq.symm
      rw [hιu]
      exact congrFun (LinearMap.mem_ker.mp huKer) gSub
    have hfn_eq : pullAff 0 V'.subtype ((progWireFun P) i) = c • pullAff 0 ι v := by
      have hpull_eval : ∀ (f : F2Fun (Fin d → ZMod 2)) (y : ↥V),
          pullAff 0 V.subtype f y = f (V.subtype y) := fun f y => by
        change f (0 + V.subtype y) = f (V.subtype y); rw [zero_add]
      have hpull_ι : ∀ (f : F2Fun ↥V) (y : ↥V'),
          pullAff 0 ι f y = f (ι y) := fun f y => by
        change f (0 + ι y) = f (ι y); rw [zero_add]
      funext x
      rw [hpull_comp, hpull_ι, Pi.smul_apply, smul_eq_mul, hpull_ι]
      have hgSub : (⟨d + gSub.1.1, by omega⟩ : Fin (d + m)) = i := hg_eq
      rw [← hgSub, hval (ι x), hzero x, zero_add]
    rw [hfn_eq]
    exact Submodule.smul_mem _ c (pullAff_mem_affine 0 ι hvAff)
  · -- Wire `i` has depth `≤ j`, already affine on `V`, hence affine on `V'`:
    rw [hpull_comp]
    exact pullAff_mem_affine 0 ι (hInv i (by omega))

/-- **Codimension-`t` Alternating Rank Interlacing (`altRank_interlacing_subspace`):**
For ANY bilinear form `B : E →ₗ E →ₗ ZMod 2` on a finite-dimensional `ZMod 2`-space `E` and ANY
subspace `V ≤ E` of codimension `t` (`finrank V + t = finrank E`):
**`altRank B ≤ altRank (pullBilin V.subtype B) + 2 * t`**! -/
theorem altRank_interlacing_subspace {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (V : Submodule (ZMod 2) E) (t : ℕ)
    (ht : Module.finrank (ZMod 2) V + t = Module.finrank (ZMod 2) E) :
    altRank B ≤ altRank (pullBilin V.subtype B) + 2 * t := by
  -- Dual restriction map `R : (E →ₗ ZMod 2) →ₗ (V →ₗ ZMod 2)`, `φ ↦ φ.comp V.subtype`:
  let R : (E →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (↥V →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun φ => φ.comp V.subtype
      map_add' := fun _ _ => by ext _; rfl
      map_smul' := fun _ _ => by ext _; rfl }
  -- Step 1: `ker R` has dimension `t` (complement `W` of `V` has dim `t`):
  rcases Submodule.exists_isCompl V with ⟨W, hW⟩
  have hdimW : Module.finrank (ZMod 2) W = t := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsup
    omega
  have hkerR_le : Module.finrank (ZMod 2) (LinearMap.ker R) ≤ t := by
    let ψ : LinearMap.ker R →ₗ[ZMod 2] (↥W →ₗ[ZMod 2] ZMod 2) :=
      { toFun := fun φ => φ.1.comp W.subtype
        map_add' := fun _ _ => by ext _; rfl
        map_smul' := fun _ _ => by ext _; rfl }
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro φ hφ
      apply Subtype.ext; apply LinearMap.ext; intro x
      have htop : x ∈ V ⊔ W := by rw [hW.sup_eq_top]; exact Submodule.mem_top
      rcases Submodule.mem_sup.mp htop with ⟨v, hv, w, hw, rfl⟩
      change φ.1 (v + w) = 0
      rw [map_add]
      have h1 : φ.1 v = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp φ.2) ⟨v, hv⟩
      have h2 : φ.1 w = 0 := LinearMap.congr_fun hφ ⟨w, hw⟩
      rw [h1, h2, add_zero]
    have h1 := LinearMap.finrank_le_finrank_of_injective hψ_inj
    rw [Subspace.dual_finrank_eq, hdimW] at h1
    exact h1
  -- Step 2: `finrank (range B) ≤ finrank (range (R.comp B)) + t` (purely in ambient space `E →ₗ ZMod 2`):
  have hstep1 : Module.finrank (ZMod 2) (LinearMap.range B) ≤
      Module.finrank (ZMod 2) (LinearMap.range (R.comp B)) + t := by
    let RB := LinearMap.range B
    let K : Submodule (ZMod 2) (E →ₗ[ZMod 2] ZMod 2) := RB ⊓ LinearMap.ker R
    rcases Submodule.exists_isCompl K with ⟨W_K, hWK⟩
    let S : Submodule (ZMod 2) (E →ₗ[ZMod 2] ZMod 2) := RB ⊓ W_K
    have hKS_sup : K ⊔ S = RB := by
      apply le_antisymm
      · exact sup_le inf_le_left inf_le_left
      · intro x hxRB
        have htop : x ∈ K ⊔ W_K := by rw [hWK.sup_eq_top]; exact Submodule.mem_top
        rcases Submodule.mem_sup.mp htop with ⟨k, hkK, w, hwWK, rfl⟩
        have hwRB : w ∈ RB := by
          have hsub := RB.sub_mem hxRB hkK.1
          simpa using hsub
        exact Submodule.add_mem_sup hkK ⟨hwRB, hwWK⟩
    have hKS_inf : K ⊓ S = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hxK, hxS⟩
      have : x ∈ K ⊓ W_K := ⟨hxK, hxS.2⟩
      rwa [hWK.inf_eq_bot] at this
    have hS_inj : Function.Injective (R.comp S.subtype) := by
      rw [injective_iff_map_eq_zero]
      intro s hs0
      apply Subtype.ext
      have hsK : s.1 ∈ K := ⟨s.2.1, hs0⟩
      have hinf : s.1 ∈ K ⊓ W_K := ⟨hsK, s.2.2⟩
      rw [hWK.inf_eq_bot, Submodule.mem_bot] at hinf
      exact hinf
    have hS_dim_le : Module.finrank (ZMod 2) S ≤ Module.finrank (ZMod 2) (LinearMap.range (R.comp B)) := by
      have hrg : LinearMap.range (R.comp S.subtype) ≤ LinearMap.range (R.comp B) := by
        rintro _ ⟨⟨f, hfS⟩, rfl⟩
        rcases hfS.1 with ⟨x, rfl⟩
        exact ⟨x, rfl⟩
      calc Module.finrank (ZMod 2) S
          = Module.finrank (ZMod 2) (LinearMap.range (R.comp S.subtype)) :=
            (LinearEquiv.ofInjective (R.comp S.subtype) hS_inj).finrank_eq
        _ ≤ Module.finrank (ZMod 2) (LinearMap.range (R.comp B)) := Submodule.finrank_mono hrg
    have hK_dim_le : Module.finrank (ZMod 2) K ≤ Module.finrank (ZMod 2) (LinearMap.ker R) :=
      Submodule.finrank_mono inf_le_right
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq K S
    rw [hKS_sup, hKS_inf, finrank_bot, add_zero] at hsup
    dsimp only [RB] at hsup
    omega
  -- Step 3: `range (R.comp B) ≤ range (pullBilin V.subtype B) ⊔ range ((R.comp B).comp W.subtype)`:
  have hstep2 : Module.finrank (ZMod 2) (LinearMap.range (R.comp B)) ≤
      Module.finrank (ZMod 2) (LinearMap.range (pullBilin V.subtype B)) + t := by
    have hle : LinearMap.range (R.comp B) ≤
        LinearMap.range (pullBilin V.subtype B) ⊔
          LinearMap.range ((R.comp B).comp W.subtype) := by
      rintro _ ⟨x, rfl⟩
      have htop : x ∈ V ⊔ W := by rw [hW.sup_eq_top]; exact Submodule.mem_top
      rcases Submodule.mem_sup.mp htop with ⟨v, hv, w, hw, rfl⟩
      rw [map_add]
      exact Submodule.add_mem_sup ⟨⟨v, hv⟩, rfl⟩ ⟨⟨w, hw⟩, rfl⟩
    have h1 := Submodule.finrank_mono hle
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (pullBilin V.subtype B))
      (LinearMap.range ((R.comp B).comp W.subtype))
    have hW_rg : Module.finrank (ZMod 2) (LinearMap.range ((R.comp B).comp W.subtype)) ≤ t :=
      le_trans (LinearMap.finrank_range_le _) (le_of_eq hdimW)
    omega
  unfold altRank
  omega

/-! ### 3.3 Coset-Cancellation Restricted Layer Code Extraction & Coding Floors -/

/-- **Coset-Cancellation Restricted Layer Code Extraction (`restricted_layer_hankel_code`):**
On ANY subspace `V ≤ (Fin (n + n) → ZMod 2)` of codimension `t` where all depth-`≤ j` wires of `C`
are affine, extracting a binary linear code `C_code ≤ (Fin m_cur → ZMod 2)` from Layer-`(j + 1)`
gates (`m_cur = layerCount (j + 1)`) modulo higher-layer gates (`m_hi = gtLayerCount (j + 1)`)
and modulo `K_V := {m | q_m|_V ∈ Aff(V)}` (`κ = dim K_V`) satisfies **exact coset cancellation**:
1. `2 * n - 1 ≤ finrank C_code + κ + m_hi`,
2. `finrank C_code + κ ≤ 2 * n - 1`, and
3. `∀ r, r + t < n → |{v ∈ C_code | wt(v) ≤ r}| * 2^κ ≤ 4^(r + t)`! -/
theorem restricted_layer_hankel_code {n t j : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n))
    (V : Submodule (ZMod 2) (Fin (n + n) → ZMod 2))
    (ht : Module.finrank (ZMod 2) V + t = n + n)
    (hInv : ∀ i : Fin ((n + n) + C.mcSize), (progWireDepth C.prog) i ≤ j →
      pullAff 0 V.subtype ((progWireFun C.prog) i) ∈ affineSubspace ↥V) :
    open Classical in
    let m_cur := (progLayerCount C.prog) (j + 1)
    let m_hi := (progGtLayerCount C.prog) (j + 1)
    ∃ (C_code : Submodule (ZMod 2) (Fin m_cur → ZMod 2)) (κ : ℕ),
      2 * n - 1 ≤ Module.finrank (ZMod 2) C_code + κ + m_hi ∧
      Module.finrank (ZMod 2) C_code + κ ≤ 2 * n - 1 ∧
      ∀ r, r + t < n →
        (Finset.univ.filter fun v : Fin m_cur → ZMod 2 =>
          v ∈ C_code ∧ hammingWeight v ≤ r).card * 2 ^ κ ≤ 4 ^ (r + t) := by
  classical
  intro m_cur m_hi
  let Gcur : Finset (Fin C.mcSize) :=
    Finset.univ.filter fun g : Fin C.mcSize => (progWireDepth C.prog) ⟨(n + n) + g.1, by omega⟩ = j + 1
  let Ghi : Finset (Fin C.mcSize) :=
    Finset.univ.filter fun g : Fin C.mcSize => j + 1 < (progWireDepth C.prog) ⟨(n + n) + g.1, by omega⟩
  have eCur : Fin m_cur ≃ ↥Gcur :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; rfl)).symm
  have eHi : Fin m_hi ≃ ↥Ghi :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; rfl)).symm
  let q : Fin m_cur → F2Fun ↥V :=
    fun a => pullAff 0 V.subtype ((progWireFun C.prog) ⟨(n + n) + (eCur a).1.1, by omega⟩)
  let h : Fin m_hi → F2Fun ↥V :=
    fun b => pullAff 0 V.subtype ((progWireFun C.prog) ⟨(n + n) + (eHi b).1.1, by omega⟩)
  have hfact := mcProgram_layer_gate_mul_affine C.prog V j hInv
  have hq : ∀ a : Fin m_cur, IsQuad (q a) := fun a => by
    rcases hfact (eCur a).1 (Finset.mem_filter.mp (eCur a).2).2 with ⟨u, v, hu, hv, huv⟩
    change IsQuad (pullAff 0 V.subtype ((progWireFun C.prog) ⟨(n + n) + (eCur a).1.1, _⟩))
    rw [huv]; exact isQuad_mul_affine hu hv
  have hrk : ∀ a : Fin m_cur, quadRank (hq a) ≤ 2 := fun a => by
    rcases hfact (eCur a).1 (Finset.mem_filter.mp (eCur a).2).2 with ⟨u, v, hu, hv, huv⟩
    rw [quadRank_congr (hq a) (isQuad_mul_affine hu hv) huv]
    exact altRank_mul_affine_le_two hu hv
  let AffV := affineSubspace ↥V
  let Qspan := Submodule.span (ZMod 2) (Set.range q)
  let Hspan := Submodule.span (ZMod 2) (Set.range h)
  let Lspace := AffV ⊔ Qspan
  -- Every wire of `C.prog` restricted to `V` lies in `Lspace ⊔ Hspan`:
  have hwires : ∀ i : Fin ((n + n) + C.mcSize),
      pullAff 0 V.subtype ((progWireFun C.prog) i) ∈ Lspace ⊔ Hspan := by
    intro i
    by_cases hle : (progWireDepth C.prog) i ≤ j
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (hInv i hle))
    · have hi_ge : n + n ≤ i.1 := by
        by_contra hlt; push Not at hlt
        have h0 := progWireDepth_primary C.prog ⟨i.1, hlt⟩
        have hEq : (⟨i.1, Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)⟩ : Fin ((n + n) + C.mcSize)) = i :=
          Fin.ext rfl
        rw [hEq] at h0; omega
      let g : Fin C.mcSize := ⟨i.1 - (n + n), by omega⟩
      have hg_eq : (⟨(n + n) + g.1, by omega⟩ : Fin ((n + n) + C.mcSize)) = i :=
        Fin.ext (by dsimp [g]; omega)
      by_cases hEq : (progWireDepth C.prog) i = j + 1
      · have hgCur : g ∈ Gcur := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hg_eq]; exact hEq⟩
        apply Submodule.mem_sup_left; apply Submodule.mem_sup_right
        refine Submodule.subset_span ⟨eCur.symm ⟨g, hgCur⟩, ?_⟩
        dsimp only [q]
        congr 1; congr 1
        apply Fin.ext
        have heq1 : (eCur (eCur.symm ⟨g, hgCur⟩)).1.1 = g.1 := congrArg (fun x : ↥Gcur => x.1.1) (eCur.apply_symm_apply ⟨g, hgCur⟩)
        dsimp only
        rw [heq1]; exact congrArg Fin.val hg_eq
      · have hgHi : g ∈ Ghi := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hg_eq]; omega⟩
        apply Submodule.mem_sup_right
        refine Submodule.subset_span ⟨eHi.symm ⟨g, hgHi⟩, ?_⟩
        dsimp only [h]
        congr 1; congr 1
        apply Fin.ext
        have heq1 : (eHi (eHi.symm ⟨g, hgHi⟩)).1.1 = g.1 := congrArg (fun x : ↥Ghi => x.1.1) (eHi.apply_symm_apply ⟨g, hgHi⟩)
        dsimp only
        rw [heq1]; exact congrArg Fin.val hg_eq
  -- Define `Qmap : (Fin (n + n - 1) → ZMod 2) →ₗ F2Fun (Fin (n + n) → ZMod 2)` and its pullback `QmapV` to `V`:
  let Qmap : (Fin (n + n - 1) → ZMod 2) →ₗ[ZMod 2] F2Fun (Fin (n + n) → ZMod 2) :=
    (pullAff 0 (splitPairEquiv n n).toLinearMap).comp (mulQuad n n)
  let QmapV : (Fin (n + n - 1) → ZMod 2) →ₗ[ZMod 2] F2Fun ↥V :=
    (pullAff 0 V.subtype).comp Qmap
  have hQ_le : LinearMap.range QmapV ≤ Lspace ⊔ Hspan := by
    rintro _ ⟨m, rfl⟩
    have hEq : Qmap m = ∑ k : Fin (n + n - 1), m k •
        (fun x : Fin (n + n) → ZMod 2 => boolToZ2 (polyMulF2Sym n (fun i => z2ToBool (x i)) k)) := by
      funext x
      simp only [Qmap, LinearMap.comp_apply, pullAff, mulQuad, mulInner, LinearMap.coe_mk,
        AddHom.coe_mk, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl; intro k _
      rw [polyMulF2_eq_mulQuad_coord]; rfl
    change pullAff 0 V.subtype (Qmap m) ∈ Lspace ⊔ Hspan
    rw [hEq, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    have hk_eq : (fun x : Fin (n + n) → ZMod 2 => boolToZ2 (polyMulF2Sym n (fun i => z2ToBool (x i)) k)) =
        (fun x : Fin (n + n) → ZMod 2 => boolToZ2 ((C.outputs k).eval (C.prog.evalWires (fun i => z2ToBool (x i))))) := by
      funext x; exact congrArg boolToZ2 (congrFun (hC (fun i => z2ToBool (x i))) k).symm
    rw [hk_eq]
    -- Use `pullAff_mcAffine_eval_mem_of_affDepth` with trivial depth `0`!
    exact pullAff_mcAffine_eval_mem_of_affDepth (le_trans le_sup_left le_sup_left)
      C.prog.evalWires (fun _ => 0) 0 (fun i _ => hwires i) (C.outputs k)
      (Finset.sup_le fun _ _ => le_rfl)
  -- Quotient out `Lspace` to obtain `M0 := {m | QmapV m ∈ Lspace}` of dim `≥ (2n - 1) - m_hi`:
  let π := (Submodule.mkQ Lspace).comp QmapV
  let M0 := LinearMap.ker π
  have hM0_dim : 2 * n - 1 ≤ Module.finrank (ZMod 2) M0 + m_hi := by
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    rw [Module.finrank_fin_fun] at hrn
    let genH0 : (Fin m_hi → ZMod 2) →ₗ[ZMod 2] F2Fun ↥V :=
      { toFun := fun v => ∑ b : Fin m_hi, v b • h b
        map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
    let genH := (Submodule.mkQ Lspace).comp genH0
    have hπ_le : LinearMap.range π ≤ LinearMap.range genH := by
      rintro _ ⟨m, rfl⟩
      rcases Submodule.mem_sup.mp (hQ_le ⟨m, rfl⟩) with ⟨l, hl, g, hg, hEq⟩
      have hg_mem : Submodule.mkQ Lspace g ∈ LinearMap.range genH := by
        clear hEq hl
        induction hg using Submodule.span_induction with
        | mem z hz =>
            rcases hz with ⟨b, rfl⟩
            refine ⟨Pi.single b 1, ?_⟩
            simp only [genH, genH0, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
            congr 1
            rw [Finset.sum_eq_single b]
            · simp
            · intro j _ hjb; simp [Pi.single_eq_of_ne hjb]
            · intro h; exact absurd (Finset.mem_univ b) h
        | zero => rw [map_zero]; exact Submodule.zero_mem _
        | add _ _ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
        | smul r _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih
      have hmk : π m = Submodule.mkQ Lspace g := by
        change Submodule.mkQ Lspace (QmapV m) = _
        have hl0 : Submodule.mkQ Lspace l = 0 := (Submodule.Quotient.mk_eq_zero Lspace).mpr hl
        rw [← hEq, map_add, hl0, zero_add]
      rw [hmk]; exact hg_mem
    have h1 := Submodule.finrank_mono hπ_le
    have h2 : Module.finrank (ZMod 2) (LinearMap.range genH) ≤ m_hi := by
      simpa using LinearMap.finrank_range_le genH
    change Module.finrank (ZMod 2) (LinearMap.range π) + Module.finrank (ZMod 2) M0 = n + n - 1 at hrn
    omega
  -- Kernel `KV := {m | QmapV m ∈ AffV}` sits inside `M0`! Split `M0 = M1 ⊕ KV`:
  let KV : Submodule (ZMod 2) (Fin (n + n - 1) → ZMod 2) :=
    LinearMap.ker ((Submodule.mkQ AffV).comp QmapV)
  have hKV_le_M0 : KV ≤ M0 := by
    intro m hm
    have hAff : QmapV m ∈ AffV := (Submodule.Quotient.mk_eq_zero AffV).mp hm
    exact (Submodule.Quotient.mk_eq_zero Lspace).mpr (Submodule.mem_sup_left hAff)
  let KV_in_M0 : Submodule (ZMod 2) ↥M0 := KV.comap M0.subtype
  rcases Submodule.exists_isCompl KV_in_M0 with ⟨M1_in_M0, hM1_compl⟩
  let M1 : Submodule (ZMod 2) (Fin (n + n - 1) → ZMod 2) := M1_in_M0.map M0.subtype
  have hM1_le_M0 : M1 ≤ M0 := by rintro _ ⟨u, _, rfl⟩; exact u.2
  have hM1_disj : M1 ⊓ KV = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro m ⟨⟨u, huM1, rfl⟩, huKV⟩
    have hmem : u ∈ KV_in_M0 ⊓ M1_in_M0 := ⟨huKV, huM1⟩
    rw [hM1_compl.inf_eq_bot, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  have hdim_sum : Module.finrank (ZMod 2) M1 + Module.finrank (ZMod 2) KV = Module.finrank (ZMod 2) M0 := by
    have h1 : Module.finrank (ZMod 2) M1 = Module.finrank (ZMod 2) M1_in_M0 :=
      finrank_map_eq_of_inj M0.subtype Subtype.val_injective M1_in_M0
    have h2 : Module.finrank (ZMod 2) KV_in_M0 = Module.finrank (ZMod 2) KV := by
      have hmap : KV_in_M0.map M0.subtype = KV := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hKV_le_M0]
      rw [← hmap]; exact (finrank_map_eq_of_inj M0.subtype Subtype.val_injective KV_in_M0).symm
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq KV_in_M0 M1_in_M0
    rw [hM1_compl.sup_eq_top, hM1_compl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsup
    omega
  -- Section of `Gq : (Fin m_cur → ZMod 2) →ₗ (F2Fun V ⧸ AffV)` on `M1`:
  let Gq : (Fin m_cur → ZMod 2) →ₗ[ZMod 2] F2Fun ↥V :=
    { toFun := fun v => ∑ a : Fin m_cur, v a • q a
      map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
  let φ := (Submodule.mkQ AffV).comp Gq
  rcases Submodule.exists_isCompl (LinearMap.ker φ) with ⟨S_sec, hS_sec⟩
  let φ_res : ↥S_sec →ₗ[ZMod 2] LinearMap.range φ :=
    { toFun := fun v => ⟨φ v.1, ⟨v.1, rfl⟩⟩
      map_add' := fun _ _ => by apply Subtype.ext; exact map_add φ _ _
      map_smul' := fun _ _ => by apply Subtype.ext; exact map_smul φ _ _ }
  have hφ_bij : Function.Bijective φ_res := by
    constructor
    · intro a b hab
      have h0 : φ (a.1 - b.1) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val hab)
      have hmem : a.1 - b.1 ∈ LinearMap.ker φ ⊓ S_sec := ⟨h0, Submodule.sub_mem S_sec a.2 b.2⟩
      rw [hS_sec.inf_eq_bot, Submodule.mem_bot] at hmem
      exact Subtype.ext (sub_eq_zero.mp hmem)
    · rintro ⟨_, ⟨v, rfl⟩⟩
      have htop : v ∈ LinearMap.ker φ ⊔ S_sec := by rw [hS_sec.sup_eq_top]; exact Submodule.mem_top
      rcases Submodule.mem_sup.mp htop with ⟨k, hk, s, hs, rfl⟩
      refine ⟨⟨s, hs⟩, Subtype.ext ?_⟩
      change φ s = φ (k + s)
      rw [map_add, LinearMap.mem_ker.mp hk, zero_add]
  let φ_inv : LinearMap.range φ ≃ₗ[ZMod 2] ↥S_sec := (LinearEquiv.ofBijective φ_res hφ_bij).symm
  have hM1_in_φ : ∀ m ∈ M1, Submodule.mkQ AffV (QmapV m) ∈ LinearMap.range φ := by
    intro m hm
    have hL : QmapV m ∈ Lspace := (Submodule.Quotient.mk_eq_zero Lspace).mp (hM1_le_M0 hm)
    rcases Submodule.mem_sup.mp hL with ⟨a, ha, g, hg, hEq⟩
    have hg_mem : Submodule.mkQ AffV g ∈ LinearMap.range φ := by
      clear hEq ha hL hm
      induction hg using Submodule.span_induction with
      | mem z hz =>
          rcases hz with ⟨t, rfl⟩
          refine ⟨Pi.single t 1, ?_⟩
          simp only [φ, Gq, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
          congr 1
          rw [Finset.sum_eq_single t]
          · simp
          · intro b _ hbt; simp [Pi.single_eq_of_ne hbt]
          · intro h; exact absurd (Finset.mem_univ t) h
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
      | smul r _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih
    rw [← hEq, map_add]
    change Submodule.Quotient.mk a + Submodule.Quotient.mk g ∈ LinearMap.range φ
    rw [(Submodule.Quotient.mk_eq_zero AffV).mpr ha, zero_add]; exact hg_mem
  let enc : ↥M1 →ₗ[ZMod 2] (Fin m_cur → ZMod 2) :=
    { toFun := fun m => (φ_inv ⟨Submodule.mkQ AffV (QmapV m.1), hM1_in_φ m.1 m.2⟩).1
      map_add' := fun a b => by
        have h1 : (⟨Submodule.mkQ AffV (QmapV (a.1 + b.1)), hM1_in_φ _ (Submodule.add_mem M1 a.2 b.2)⟩ : LinearMap.range φ) =
            ⟨Submodule.mkQ AffV (QmapV a.1), hM1_in_φ a.1 a.2⟩ +
            ⟨Submodule.mkQ AffV (QmapV b.1), hM1_in_φ b.1 b.2⟩ := by apply Subtype.ext; simp [map_add]
        change (φ_inv ⟨Submodule.mkQ AffV (QmapV (a.1 + b.1)), hM1_in_φ _ (Submodule.add_mem M1 a.2 b.2)⟩).1 = _
        rw [h1, map_add]; rfl
      map_smul' := fun r a => by
        have h1 : (⟨Submodule.mkQ AffV (QmapV (r • a.1)), hM1_in_φ _ (Submodule.smul_mem M1 r a.2)⟩ : LinearMap.range φ) =
            r • ⟨Submodule.mkQ AffV (QmapV a.1), hM1_in_φ a.1 a.2⟩ := by apply Subtype.ext; simp [map_smul]
        change (φ_inv ⟨Submodule.mkQ AffV (QmapV (r • a.1)), hM1_in_φ _ (Submodule.smul_mem M1 r a.2)⟩).1 = _
        rw [h1, map_smul]; rfl }
  have henc_cong : ∀ m : ↥M1, QmapV m.1 + Gq (enc m) ∈ AffV := by
    intro m
    have hφ_eq : φ (enc m) = Submodule.mkQ AffV (QmapV m.1) :=
      congrArg Subtype.val ((LinearEquiv.ofBijective φ_res hφ_bij).apply_symm_apply
        ⟨Submodule.mkQ AffV (QmapV m.1), hM1_in_φ m.1 m.2⟩)
    have h0 : Submodule.mkQ AffV (QmapV m.1 + Gq (enc m)) = 0 := by
      rw [map_add]; change Submodule.mkQ AffV (QmapV m.1) + φ (enc m) = 0
      rw [hφ_eq, mod_z2_add_self]
    exact (Submodule.Quotient.mk_eq_zero AffV).mp h0
  have henc_inj : Function.Injective enc := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    apply Subtype.ext
    have hAff := henc_cong m
    rw [hm, map_zero, add_zero] at hAff
    have hKV : m.1 ∈ KV := (Submodule.Quotient.mk_eq_zero AffV).mpr hAff
    have hmem : m.1 ∈ M1 ⊓ KV := ⟨m.2, hKV⟩
    rw [hM1_disj, Submodule.mem_bot] at hmem
    exact hmem
  -- Rank-weight + codim-`t` interlacing bound for ANY `(m, k) ∈ M1 × KV`:
  have hrk_le : ∀ (m : ↥M1) (k : ↥KV), Matrix.rank (hankelMat n n (m.1 + k.1)) ≤ hammingWeight (enc m) + t := by
    intro m k
    have hQm_quad : IsQuad (Qmap (m.1 + k.1)) :=
      pullAff_isQuad 0 (splitPairEquiv n n).toLinearMap (mulQuad_isQuad n n (m.1 + k.1))
    have hQV_quad : IsQuad (QmapV (m.1 + k.1)) := pullAff_isQuad 0 V.subtype hQm_quad
    have hGq_quad : IsQuad (Gq (enc m)) := by
      change IsQuad (∑ a : Fin m_cur, enc m a • q a)
      exact Submodule.sum_mem (quadSubspace ↥V) fun a _ => Submodule.smul_mem (quadSubspace ↥V) _ (hq a)
    have hcong_mk : QmapV (m.1 + k.1) + Gq (enc m) ∈ AffV := by
      rw [map_add]
      have hkAff : QmapV k.1 ∈ AffV := (Submodule.Quotient.mk_eq_zero AffV).mp k.2
      have hEq : (QmapV m.1 + QmapV k.1) + Gq (enc m) = (QmapV m.1 + Gq (enc m)) + QmapV k.1 := by abel
      rw [hEq]; exact Submodule.add_mem AffV (henc_cong m) hkAff
    have hpol_eq : polarForm hQV_quad = polarForm hGq_quad := by
      apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
      have h0 := polarVal_zero_of_mem_affine hcong_mk x y
      rw [polarVal_add] at h0
      exact (z2_eq_iff_add_eq_zero _ _).mpr h0
    have hGq_rk : quadRank hGq_quad ≤ 2 * hammingWeight (enc m) := by
      have hsub : ∀ S : Finset (Fin m_cur),
          let fS : F2Fun ↥V := ∑ a ∈ S, enc m a • q a
          have hfS : IsQuad fS := Submodule.sum_mem (quadSubspace ↥V) fun a _ =>
            Submodule.smul_mem (quadSubspace ↥V) _ (hq a)
          quadRank hfS ≤ 2 * (S.filter fun a => enc m a ≠ 0).card := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
            dsimp only
            have hf0 : IsQuad (∑ a ∈ (∅ : Finset (Fin m_cur)), enc m a • q a) :=
              Submodule.sum_mem (quadSubspace ↥V) fun a _ => Submodule.smul_mem (quadSubspace ↥V) _ (hq a)
            have h0 : polarForm hf0 = 0 := by ext a b; simp [polarForm, polarVal]
            unfold quadRank; rw [(altRank_eq_zero_iff _).mpr h0]; exact Nat.zero_le _
        | @insert a S ha ih =>
            dsimp only at ih ⊢
            let fS : F2Fun ↥V := ∑ b ∈ S, enc m b • q b
            have hfS : IsQuad fS := Submodule.sum_mem (quadSubspace ↥V) fun b _ =>
              Submodule.smul_mem (quadSubspace ↥V) _ (hq b)
            let fIns : F2Fun ↥V := ∑ b ∈ insert a S, enc m b • q b
            have hfIns : IsQuad fIns := Submodule.sum_mem (quadSubspace ↥V) fun b _ =>
              Submodule.smul_mem (quadSubspace ↥V) _ (hq b)
            rw [Finset.filter_insert]
            rcases z2_eq_zero_or_one (enc m a) with h0 | h1
            · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte]
              have hEq : fIns = fS := by simp [fIns, fS, Finset.sum_insert ha, h0]
              rw [quadRank_congr hfIns hfS hEq]; exact ih
            · simp only [h1, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte]
              rw [Finset.card_insert_of_notMem (by simp [ha])]
              have hEq : fIns = q a + fS := by simp [fIns, fS, Finset.sum_insert ha, h1]
              have hpol_add : polarForm hfIns = polarForm (hq a) + polarForm hfS := by
                ext x y; change polarVal fIns x y = polarVal (q a) x y + polarVal fS x y
                rw [hEq, polarVal_add]
              have hadd_le : quadRank hfIns ≤ quadRank (hq a) + quadRank hfS := by
                unfold quadRank; rw [hpol_add]
                exact altRank_add_le (polarForm (hq a)) (polarForm hfS)
              have ha_rk := hrk a
              have hfilt_eq : (S.filter fun b => enc m b ≠ 0).card =
                  (S.filter fun x => ¬ enc m x = 0).card := rfl
              omega
      exact hsub Finset.univ
    -- Interlacing: `quadRank hQm_quad ≤ quadRank hQV_quad + 2 * t`:
    have hinter : quadRank hQm_quad ≤ quadRank hQV_quad + 2 * t := by
      have ht' : Module.finrank (ZMod 2) V + t = Module.finrank (ZMod 2) (Fin (n + n) → ZMod 2) := by
        simpa using ht
      have h1 := altRank_interlacing_subspace (polarForm hQm_quad) V t ht'
      have hpol_pull : polarForm hQV_quad = pullBilin V.subtype (polarForm hQm_quad) :=
        polarForm_pullAff 0 V.subtype hQm_quad
      unfold quadRank; rw [hpol_pull]; exact h1
    -- Relate `2 * Matrix.rank (hankelMat n n (m.1 + k.1)) ≤ quadRank hQm_quad`:
    have h2rk : 2 * Matrix.rank (hankelMat n n (m.1 + k.1)) ≤ quadRank hQm_quad := by
      rw [hankelMat_rank_eq_hankelOnBox_top (m.1 + k.1)]
      have h2 := two_mul_hankelRank_le_quadRank
        (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) ⊤ (m.1 + k.1)
      let eTop : (↥(⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) ×
          ↥(⊤ : Submodule (ZMod 2) (Fin n → ZMod 2))) →ₗ[ZMod 2] (Fin (n + n) → ZMod 2) :=
        { toFun := fun ab => (splitPairEquiv n n).symm (ab.1.1, ab.2.1)
          map_add' := fun a b => map_add (splitPairEquiv n n).symm (a.1.1, a.2.1) (b.1.1, b.2.1)
          map_smul' := fun r a => map_smul (splitPairEquiv n n).symm r (a.1.1, a.2.1) }
      have hpol_pull : polarForm (pullAff_isQuad 0 (boxIncl (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) ⊤)
          (mulQuad_isQuad n n (m.1 + k.1))) = pullBilin eTop (polarForm hQm_quad) := by
        apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
        change polarVal (pullAff 0 (boxIncl ⊤ ⊤) (mulQuad n n (m.1 + k.1))) x y =
          polarVal (pullAff 0 (splitPairEquiv n n).toLinearMap (mulQuad n n (m.1 + k.1))) (eTop x) (eTop y)
        rw [pullAff_polarVal 0 (boxIncl ⊤ ⊤) (mulQuad_isQuad n n (m.1 + k.1)),
          pullAff_polarVal 0 (splitPairEquiv n n).toLinearMap (mulQuad_isQuad n n (m.1 + k.1))]
        have hx : splitPairEquiv n n (eTop x) = (x.1.1, x.2.1) := (splitPairEquiv n n).apply_symm_apply _
        have hy : splitPairEquiv n n (eTop y) = (y.1.1, y.2.1) := (splitPairEquiv n n).apply_symm_apply _
        change polarVal (mulQuad n n (m.1 + k.1)) (x.1.1, x.2.1) (y.1.1, y.2.1) =
          polarVal (mulQuad n n (m.1 + k.1)) (splitPairEquiv n n (eTop x)) (splitPairEquiv n n (eTop y))
        rw [hx, hy]
      have hle_qr : quadRank (pullAff_isQuad 0 (boxIncl (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) ⊤)
          (mulQuad_isQuad n n (m.1 + k.1))) ≤ quadRank hQm_quad := by
        unfold quadRank; rw [hpol_pull]; exact altRank_pullBilin_le eTop _
      omega
    have hqr_eq : quadRank hQV_quad = quadRank hGq_quad := by unfold quadRank; rw [hpol_eq]
    omega
  -- Return `C_code := LinearMap.range enc` and `κ := Module.finrank (ZMod 2) KV`:
  have hdim_enc : Module.finrank (ZMod 2) (LinearMap.range enc) = Module.finrank (ZMod 2) M1 := by
    have h1 : Module.finrank (ZMod 2) (LinearMap.range enc) =
        Module.finrank (ZMod 2) ↥(⊤ : Submodule (ZMod 2) ↥M1) := by
      rw [← Submodule.map_top]
      exact (Submodule.equivMapOfInjective enc henc_inj ⊤).symm.finrank_eq
    rw [h1, finrank_top]
  have hM0_le : Module.finrank (ZMod 2) M0 ≤ 2 * n - 1 := by
    have := Submodule.finrank_le M0
    simp only [Module.finrank_fin_fun] at this
    omega
  refine ⟨LinearMap.range enc, Module.finrank (ZMod 2) KV, by omega, by omega, fun r hrt => ?_⟩
  let S_code := Finset.univ.filter fun v : Fin m_cur → ZMod 2 =>
    v ∈ LinearMap.range enc ∧ hammingWeight v ≤ r
  let S_KV := Finset.univ.filter fun k : Fin (n + n - 1) → ZMod 2 => k ∈ KV
  let S_hank := Finset.univ.filter fun m : Fin (n + n - 1) → ZMod 2 =>
    Matrix.rank (hankelMat n n m) ≤ r + t
  have hcard_KV : S_KV.card = 2 ^ Module.finrank (ZMod 2) KV :=
    card_filter_subspace_eq_pow_finrank KV
  rw [← hcard_KV, ← Finset.card_product]
  let dec : (Fin m_cur → ZMod 2) × (Fin (n + n - 1) → ZMod 2) → (Fin (n + n - 1) → ZMod 2) :=
    fun p => (if h : p.1 ∈ LinearMap.range enc then (LinearMap.mem_range.mp h).choose.1 else 0) + p.2
  have hcard_le : (S_code ×ˢ S_KV).card ≤ S_hank.card := by
    refine Finset.card_le_card_of_injOn dec ?_ ?_
    · rintro ⟨v, k⟩ hp
      simp only [Finset.mem_coe, Finset.mem_product, S_code, S_KV, S_hank,
        Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simp only [dec, dite_eq_left hp.1.1]
      have hrk_mk := hrk_le (LinearMap.mem_range.mp hp.1.1).choose ⟨k, hp.2⟩
      rw [(LinearMap.mem_range.mp hp.1.1).choose_spec] at hrk_mk
      dsimp only at hrk_mk
      omega
    · rintro ⟨v₁, k₁⟩ hp₁ ⟨v₂, k₂⟩ hp₂ hEq
      simp only [Finset.mem_coe, Finset.mem_product, S_code, S_KV,
        Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      simp only [dec, dite_eq_left hp₁.1.1, dite_eq_left hp₂.1.1] at hEq
      let m₁ := (LinearMap.mem_range.mp hp₁.1.1).choose
      let m₂ := (LinearMap.mem_range.mp hp₂.1.1).choose
      have hdiff : m₁.1 + m₂.1 = k₁ + k₂ := by
        have h1 : (m₁.1 + k₁) + (m₂.1 + k₂) = 0 := by rw [hEq, mod_z2_add_self]
        calc m₁.1 + m₂.1 = (m₁.1 + m₂.1) + ((k₁ + k₂) + (k₁ + k₂)) := by rw [mod_z2_add_self, add_zero]
          _ = ((m₁.1 + k₁) + (m₂.1 + k₂)) + (k₁ + k₂) := by abel
          _ = k₁ + k₂ := by rw [h1, zero_add]
      have hmem_inf : m₁.1 + m₂.1 ∈ M1 ⊓ KV :=
        ⟨Submodule.add_mem M1 m₁.2 m₂.2, hdiff ▸ Submodule.add_mem KV hp₁.2 hp₂.2⟩
      rw [hM1_disj, Submodule.mem_bot] at hmem_inf
      have hm_eq : m₁ = m₂ := by
        apply Subtype.ext
        calc m₁.1 = m₁.1 + (m₂.1 + m₂.1) := by rw [mod_z2_add_self, add_zero]
          _ = (m₁.1 + m₂.1) + m₂.1 := by rw [add_assoc]
          _ = m₂.1 := by rw [hmem_inf, zero_add]
      have hv_eq : v₁ = v₂ := by
        calc v₁ = enc m₁ := (LinearMap.mem_range.mp hp₁.1.1).choose_spec.symm
          _ = enc m₂ := by rw [hm_eq]
          _ = v₂ := (LinearMap.mem_range.mp hp₂.1.1).choose_spec
      have hk_eq : k₁ = k₂ := by
        have h0 : k₁ + k₂ = 0 := hdiff.symm.trans hmem_inf
        calc k₁ = k₁ + (k₂ + k₂) := by rw [mod_z2_add_self, add_zero]
          _ = (k₁ + k₂) + k₂ := by rw [add_assoc]
          _ = k₂ := by rw [h0, zero_add]
      exact Prod.ext hv_eq hk_eq
  exact le_trans hcard_le (le_of_eq (card_hankel_rank_le hn hrt))

/-- **Restricted Layer `17/16` Daykin Coding Floor (`restricted_layer1_daykin_coding_floor`):**
On ANY codim-`t` subspace `V` where depth-`≤ j` wires are affine, with `m_cur = layerCount (j + 1)`
and `m_prev = leLayerCount j`, whenever `2 * (m_cur / 17) + t < n`:
**`17 ^ m_cur * 2 ^ (2 * n - 1) ≤ (m_cur + 1) * 16 ^ m_cur * 4 ^ t * 2 ^ (C.mcSize - m_prev)`**!
*(Note: exact coset cancellation even eliminates the `2 * t` factor on the LHS compared to naive
`dim ker(ρ_K) ≤ 2 * t`!)* -/
theorem restricted_layer1_daykin_coding_floor {n t j : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n))
    (V : Submodule (ZMod 2) (Fin (n + n) → ZMod 2))
    (ht : Module.finrank (ZMod 2) V + t = n + n)
    (hInv : ∀ i : Fin ((n + n) + C.mcSize), (progWireDepth C.prog) i ≤ j →
      pullAff 0 V.subtype ((progWireFun C.prog) i) ∈ affineSubspace ↥V)
    (ht_lt : 2 * ((progLayerCount C.prog) (j + 1) / 17) + t < n) :
    let m_cur := (progLayerCount C.prog) (j + 1)
    let m_prev := (progLeLayerCount C.prog) j
    17 ^ m_cur * 2 ^ (2 * n - 1) ≤ (m_cur + 1) * 16 ^ m_cur * 4 ^ t * 2 ^ (C.mcSize - m_prev) := by
  classical
  intro m_cur m_prev
  let m_hi := (progGtLayerCount C.prog) (j + 1)
  have hm_part : m_prev + m_cur + m_hi = C.mcSize := by
    have h1 := progLeLayerCount_succ C.prog j
    have h2 := progLeLayerCount_add_gtLayerCount C.prog (j + 1)
    omega
  rcases restricted_layer_hankel_code hn C hC V ht hInv with ⟨C_code, κ, hdim_lb, _, hwt_code⟩
  let u := m_cur / 17
  let B_u := Finset.univ.filter fun v : Fin m_cur → ZMod 2 => hammingWeight v ≤ u
  let Q := (Fin m_cur → ZMod 2) ⧸ C_code
  have _ : Fintype Q := Fintype.ofFinite Q
  have hcoset : B_u.card * 2 ^ κ ≤ Fintype.card Q * (16 ^ u * 4 ^ t) := by
    have hsum : B_u.card = ∑ q : Q, (B_u.filter fun v => Submodule.mkQ C_code v = q).card :=
      Finset.card_eq_sum_card_fiberwise (f := Submodule.mkQ C_code) (s := B_u)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [hsum, Finset.sum_mul]
    calc ∑ q : Q, (B_u.filter fun v => Submodule.mkQ C_code v = q).card * 2 ^ κ
        ≤ ∑ _q : Q, (16 ^ u * 4 ^ t) := by
          refine Finset.sum_le_sum fun q _ => ?_
          let Fq := B_u.filter fun v => Submodule.mkQ C_code v = q
          by_cases hne : Fq.Nonempty
          · rcases hne with ⟨v₀, hv₀⟩
            have hv₀B : v₀ ∈ B_u := (Finset.mem_filter.mp hv₀).1
            have hv₀q : Submodule.mkQ C_code v₀ = q := (Finset.mem_filter.mp hv₀).2
            have hle : Fq.card ≤ (Finset.univ.filter fun c : Fin m_cur → ZMod 2 =>
                c ∈ C_code ∧ hammingWeight c ≤ 2 * u).card := by
              refine Finset.card_le_card_of_injOn (fun v => v + v₀) ?_ ?_
              · intro v hv
                simp only [Fq, B_u, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv hv₀B ⊢
                refine ⟨?_, ?_⟩
                · have hmk0 : Submodule.mkQ C_code (v + v₀) = 0 := by
                    rw [map_add, hv.2, hv₀q, mod_z2_add_self]
                  exact (Submodule.Quotient.mk_eq_zero C_code).mp hmk0
                · have htri := hammingWeight_add_le v v₀; omega
              · intro v₁ _ v₂ _ hEq
                dsimp only at hEq
                calc v₁ = (v₁ + v₀) + v₀ := by rw [add_assoc, mod_z2_add_self, add_zero]
                  _ = (v₂ + v₀) + v₀ := by rw [hEq]
                  _ = v₂ := by rw [add_assoc, mod_z2_add_self, add_zero]
            have h4 : 4 ^ (2 * u + t) = 16 ^ u * 4 ^ t := by rw [pow_add, pow_mul]; rfl
            exact le_trans (Nat.mul_le_mul_right _ hle) (h4 ▸ hwt_code (2 * u) ht_lt)
          · change Fq.card * 2 ^ κ ≤ 16 ^ u * 4 ^ t
            rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, zero_mul]
            exact Nat.zero_le _
      _ = Fintype.card Q * (16 ^ u * 4 ^ t) := by simp
  have hcard_Q : Fintype.card Q = 2 ^ (m_cur - Module.finrank (ZMod 2) C_code) := by
    have hpow := Module.card_eq_pow_finrank (K := ZMod 2) (V := Q)
    rw [ZMod.card 2] at hpow
    have hq := Submodule.finrank_quotient_add_finrank C_code
    rw [Module.finrank_fin_fun] at hq
    change Module.finrank (ZMod 2) Q + Module.finrank (ZMod 2) C_code = m_cur at hq
    rw [hpow]; congr 1; omega
  have hchoose_le : m_cur.choose u * 2 ^ κ ≤
      2 ^ (m_cur - Module.finrank (ZMod 2) C_code) * (16 ^ u * 4 ^ t) := by
    rw [← hcard_Q]
    exact le_trans (Nat.mul_le_mul_right _ (card_hammingBall_ge_choose m_cur u)) hcoset
  have h17 := pow_17_le_mode m_cur
  have hpow16 : 16 ^ u * 16 ^ (m_cur - u) = 16 ^ m_cur := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self m_cur 17)]
  have hstep1 : 17 ^ m_cur * 2 ^ κ ≤
      (m_cur + 1) * 16 ^ m_cur * 4 ^ t * 2 ^ (m_cur - Module.finrank (ZMod 2) C_code) := by
    calc 17 ^ m_cur * 2 ^ κ
        ≤ ((m_cur + 1) * (m_cur.choose u * 16 ^ (m_cur - u))) * 2 ^ κ := Nat.mul_le_mul_right _ h17
      _ = (m_cur + 1) * (m_cur.choose u * 2 ^ κ) * 16 ^ (m_cur - u) := by ring
      _ ≤ (m_cur + 1) * (2 ^ (m_cur - Module.finrank (ZMod 2) C_code) * (16 ^ u * 4 ^ t)) *
            16 ^ (m_cur - u) := by gcongr
      _ = (m_cur + 1) * (16 ^ u * 16 ^ (m_cur - u)) * 4 ^ t *
            2 ^ (m_cur - Module.finrank (ZMod 2) C_code) := by ring
      _ = (m_cur + 1) * 16 ^ m_cur * 4 ^ t * 2 ^ (m_cur - Module.finrank (ZMod 2) C_code) := by
          rw [hpow16]
  have hk_le : Module.finrank (ZMod 2) C_code ≤ m_cur := by
    simpa using Submodule.finrank_le C_code
  have hpow2_eq : 2 ^ (m_cur - Module.finrank (ZMod 2) C_code) *
      2 ^ Module.finrank (ZMod 2) C_code * 2 ^ m_hi = 2 ^ (C.mcSize - m_prev) := by
    rw [← pow_add, Nat.sub_add_cancel hk_le, ← pow_add]
    congr 1; omega
  have hpow2_le : 2 ^ (2 * n - 1) ≤ 2 ^ κ * (2 ^ Module.finrank (ZMod 2) C_code * 2 ^ m_hi) := by
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  calc 17 ^ m_cur * 2 ^ (2 * n - 1)
      ≤ 17 ^ m_cur * (2 ^ κ * (2 ^ Module.finrank (ZMod 2) C_code * 2 ^ m_hi)) :=
        Nat.mul_le_mul_left _ hpow2_le
    _ = (17 ^ m_cur * 2 ^ κ) * (2 ^ Module.finrank (ZMod 2) C_code * 2 ^ m_hi) := by ring
    _ ≤ ((m_cur + 1) * 16 ^ m_cur * 4 ^ t * 2 ^ (m_cur - Module.finrank (ZMod 2) C_code)) *
          (2 ^ Module.finrank (ZMod 2) C_code * 2 ^ m_hi) := Nat.mul_le_mul_right _ hstep1
    _ = (m_cur + 1) * 16 ^ m_cur * 4 ^ t *
          (2 ^ (m_cur - Module.finrank (ZMod 2) C_code) * 2 ^ Module.finrank (ZMod 2) C_code * 2 ^ m_hi) := by
          ring
    _ = (m_cur + 1) * 16 ^ m_cur * 4 ^ t * 2 ^ (C.mcSize - m_prev) := by rw [hpow2_eq]

/-- **Restricted Layer `5/4` MacWilliams Moment Coding Floor (`restricted_layer_macwilliams_floor`):**
On ANY codim-`t` subspace `V` (`t < n`) where depth-`≤ j` wires are affine, with
`m_cur = layerCount (j + 1)` and `m_prev = leLayerCount j`:
**`5 ^ m_cur * 2 ^ (2 * n + 1) ≤ (3 * n + 3) * 4 ^ m_cur * 4 ^ t * 2 ^ (C.mcSize - m_prev)`**!
*(Zero side condition on `m_cur` — only `t < n`!)* -/
theorem restricted_layer_macwilliams_floor {n t j : ℕ} (hn : 1 ≤ n) (ht_lt : t < n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n))
    (V : Submodule (ZMod 2) (Fin (n + n) → ZMod 2))
    (ht : Module.finrank (ZMod 2) V + t = n + n)
    (hInv : ∀ i : Fin ((n + n) + C.mcSize), (progWireDepth C.prog) i ≤ j →
      pullAff 0 V.subtype ((progWireFun C.prog) i) ∈ affineSubspace ↥V) :
    let m_cur := (progLayerCount C.prog) (j + 1)
    let m_prev := (progLeLayerCount C.prog) j
    5 ^ m_cur * 2 ^ (2 * n + 1) ≤ (3 * n + 3) * 4 ^ m_cur * 4 ^ t * 2 ^ (C.mcSize - m_prev) := by
  classical
  intro m_cur m_prev
  let m_hi := (progGtLayerCount C.prog) (j + 1)
  have hm_part : m_prev + m_cur + m_hi = C.mcSize := by
    have h1 := progLeLayerCount_succ C.prog j
    have h2 := progLeLayerCount_add_gtLayerCount C.prog (j + 1)
    omega
  rcases restricted_layer_hankel_code hn C hC V ht hInv with ⟨C_code, κ, hdim_lb, hdim_ub, hwt_code⟩
  have hMW := macwilliams_daykin_code_floor hn ht_lt C_code hdim_ub hwt_code
  have hpow2_le : 2 ^ (2 * n + 1) ≤ 2 ^ (Module.finrank (ZMod 2) C_code + κ + 2) * 2 ^ m_hi := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h8split : 8 ^ m_cur * 2 ^ m_hi = 4 ^ m_cur * 2 ^ (C.mcSize - m_prev) := by
    have h8 : 8 ^ m_cur = 4 ^ m_cur * 2 ^ m_cur := by rw [← mul_pow]; norm_num
    rw [h8, mul_assoc, ← pow_add]
    congr 2; omega
  calc 5 ^ m_cur * 2 ^ (2 * n + 1)
      ≤ 5 ^ m_cur * (2 ^ (Module.finrank (ZMod 2) C_code + κ + 2) * 2 ^ m_hi) :=
        Nat.mul_le_mul_left _ hpow2_le
    _ = (5 ^ m_cur * 2 ^ (Module.finrank (ZMod 2) C_code + κ + 2)) * 2 ^ m_hi := by ring
    _ ≤ ((3 * n + 3) * 8 ^ m_cur * 4 ^ t) * 2 ^ m_hi := Nat.mul_le_mul_right _ hMW
    _ = (3 * n + 3) * (8 ^ m_cur * 2 ^ m_hi) * 4 ^ t := by ring
    _ = (3 * n + 3) * (4 ^ m_cur * 2 ^ (C.mcSize - m_prev)) * 4 ^ t := by rw [h8split]
    _ = (3 * n + 3) * 4 ^ m_cur * 4 ^ t * 2 ^ (C.mcSize - m_prev) := by ring

/-! ### 3.4 Universal `2n - 1` Floor, Master All-`n` All-`d` Inequality (`8^d (m + Δ) ≤ 33^d Δ`), Constant-Depth Linear `(2 + c_d) n` Floors, & Unrestricted Size–Depth Tradeoff -/

/-- Elementary lower bound `2 * n - 1 ≤ C.mcSize` (and hence `1 ≤ mcCircuit_multDepth C`) for EVERY
unrestricted circuit computing `Mul_n` (`n ≥ 1`). -/
theorem mc_polyMulF2Sym_ge_2n_sub_1 {n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n)) :
    2 * n - 1 ≤ C.mcSize := by
  classical
  rcases circuit_to_hankel_weight_code hn C hC with ⟨C_code, hdim, _⟩
  have hle : Module.finrank (ZMod 2) C_code ≤ C.mcSize - C.prog.deg3GateCount := by
    simpa using Submodule.finrank_le C_code
  have hhi : C.prog.deg3GateCount ≤ C.mcSize := C.prog.deg3GateCount_le
  omega

lemma pow_clog_pred_lt {b n : ℕ} (hb : 1 < b) (hn : 1 < n) :
    b ^ (Nat.clog b n - 1) < n := by
  by_contra h
  push Not at h
  have hle := (Nat.clog_le_iff_le_pow hb).mpr h
  have hpos : 0 < Nat.clog b n := Nat.clog_pos hb hn
  omega

lemma two_mul_8_pow_lt_33_pow {d : ℕ} (hd : 1 ≤ d) : 2 * 8 ^ d < 33 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      rw [pow_succ, pow_succ]
      calc 2 * (8 ^ k * 8) = 8 * (2 * 8 ^ k) := by ring
        _ < 8 * 33 ^ k := Nat.mul_lt_mul_of_pos_left ih (by omega)
        _ ≤ 33 * 33 ^ k := Nat.mul_le_mul_right _ (by omega)
        _ = 33 ^ k * 33 := by ring

/-- **MASTER UNCONDITIONAL ALL-`n`, ALL-`d` SIZE–MULTIPLICATIVE-DEPTH INEQUALITY (`polyMulF2_master_size_multDepth_ineq`):**
For every `n ≥ 1` and every unrestricted non-bilinear `AND/XOR/1` circuit `C` computing `Mul_n`,
with `m := C.mcSize`, `d := mcCircuit_multDepth C`, and `Δ := (m - (2 * n - 1)) + Nat.clog 2 (n + 1)`:
`8 ^ d * (m + Δ) ≤ 33 ^ d * Δ` — with no side conditions beyond `n ≥ 1`. -/
theorem polyMulF2_master_size_multDepth_ineq {n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n)) :
    let m := C.mcSize
    let d := mcCircuit_multDepth C
    let Δ := (m - (2 * n - 1)) + Nat.clog 2 (n + 1)
    8 ^ d * (m + Δ) ≤ 33 ^ d * Δ := by
  classical
  intro m d Δ
  have hm_ge : 2 * n - 1 ≤ m := mc_polyMulF2Sym_ge_2n_sub_1 hn C hC
  have hd_pos : 1 ≤ d := progMultDepth_pos_of_pos C.prog (by omega)
  -- Case 1: `3 * n ≤ m` — then `8 * (m + Δ) ≤ 33 * Δ` holds immediately!
  by_cases hm_big : 3 * n ≤ m
  · have h1 : 8 * (m + Δ) ≤ 33 * Δ := by
      have : m - (2 * n - 1) ≤ Δ := Nat.le_add_right _ _
      omega
    have hpow : 8 ^ (d - 1) ≤ 33 ^ (d - 1) := Nat.pow_le_pow_left (by omega) _
    have hd_eq : (d - 1) + 1 = d := Nat.sub_add_cancel hd_pos
    have h8d : 8 ^ d = 8 ^ (d - 1) * 8 := by conv_lhs => rw [← hd_eq, pow_succ]
    have h33d : 33 ^ d = 33 ^ (d - 1) * 33 := by conv_lhs => rw [← hd_eq, pow_succ]
    calc 8 ^ d * (m + Δ)
        = 8 ^ (d - 1) * (8 * (m + Δ)) := by rw [h8d]; ring
      _ ≤ 33 ^ (d - 1) * (33 * Δ) := Nat.mul_le_mul hpow h1
      _ = 33 ^ d * Δ := by rw [h33d]; ring
  -- Case 2: `m < 3 * n` — prove by contradiction using `d` rounds of layer peeling + `5/4` MacWilliams moment!
  push Not at hm_big
  by_contra hlt
  push Not at hlt
  -- From `33^d * Δ < 8^d * (m + Δ)` and `8 * (m + Δ) < 33 * (n + Δ)` (since `m < 3 * n`):
  have hm_lt_n : 8 * (m + Δ) < 33 * (n + Δ) := by omega
  have hprev_lt : ∀ j, j < d → 33 ^ j * Δ < 8 ^ j * (n + Δ) := by
    intro j hj
    have hd1 : 33 ^ (d - 1) * Δ < 8 ^ (d - 1) * (n + Δ) := by
      have hd_eq : (d - 1) + 1 = d := Nat.sub_add_cancel hd_pos
      have h8d : 8 ^ d = 8 ^ (d - 1) * 8 := by conv_lhs => rw [← hd_eq, pow_succ]
      have h33d : 33 ^ d = 33 ^ (d - 1) * 33 := by conv_lhs => rw [← hd_eq, pow_succ]
      have h1 : 33 * (33 ^ (d - 1) * Δ) < 33 * (8 ^ (d - 1) * (n + Δ)) := by
        calc 33 * (33 ^ (d - 1) * Δ)
            = 33 ^ d * Δ := by rw [h33d]; ring
          _ < 8 ^ d * (m + Δ) := hlt
          _ = 8 ^ (d - 1) * (8 * (m + Δ)) := by rw [h8d]; ring
          _ < 8 ^ (d - 1) * (33 * (n + Δ)) := Nat.mul_lt_mul_of_pos_left hm_lt_n (Nat.pow_pos (by omega))
          _ = 33 * (8 ^ (d - 1) * (n + Δ)) := by ring
      exact Nat.lt_of_mul_lt_mul_left h1
    -- Since `j ≤ d - 1` and `8 ≤ 33`, `33^j / 8^j ≤ 33^{d-1} / 8^{d-1}`:
    have hmul : 8 ^ (d - 1 - j) * (33 ^ j * Δ) < 8 ^ (d - 1 - j) * (8 ^ j * (n + Δ)) := by
      have h33 : 8 ^ (d - 1 - j) * 33 ^ j ≤ 33 ^ (d - 1) := by
        calc 8 ^ (d - 1 - j) * 33 ^ j
            ≤ 33 ^ (d - 1 - j) * 33 ^ j := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
          _ = 33 ^ (d - 1) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have h8 : 8 ^ (d - 1 - j) * 8 ^ j = 8 ^ (d - 1) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      calc 8 ^ (d - 1 - j) * (33 ^ j * Δ)
          = (8 ^ (d - 1 - j) * 33 ^ j) * Δ := by ring
        _ ≤ 33 ^ (d - 1) * Δ := Nat.mul_le_mul_right _ h33
        _ < 8 ^ (d - 1) * (n + Δ) := hd1
        _ = 8 ^ (d - 1 - j) * (8 ^ j * (n + Δ)) := by rw [← h8]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Single-step integer certificate: `2^8 * 4^25 ≤ 5^25`:
  have hcert5 : 2 ^ 8 * 4 ^ 25 ≤ 5 ^ 25 := by norm_num
  let L := Nat.clog 2 (n + 1)
  have hL : n + 1 ≤ 2 ^ L := Nat.le_pow_clog (by omega) (n + 1)
  -- Inductively build subspaces `V_j` (for `j ≤ d`) with:
  -- 1. `codim(V_j) ≤ leLayerCount j`,
  -- 2. all wires of depth `≤ j` are affine on `V_j`, and
  -- 3. `8^j * (leLayerCount j + Δ) ≤ 33^j * Δ`!
  have hind : ∀ j, j ≤ d →
      ∃ (V : Submodule (ZMod 2) (Fin (n + n) → ZMod 2)) (t : ℕ),
        Module.finrank (ZMod 2) V + t = n + n ∧
        t ≤ (progLeLayerCount C.prog) j ∧
        (∀ i : Fin ((n + n) + C.mcSize), (progWireDepth C.prog) i ≤ j →
          pullAff 0 V.subtype ((progWireFun C.prog) i) ∈ affineSubspace ↥V) ∧
        8 ^ j * ((progLeLayerCount C.prog) j + Δ) ≤ 33 ^ j * Δ := by
    intro j hj
    induction j with
    | zero =>
        refine ⟨⊤, 0, by simp, by simp [progLeLayerCount_zero C.prog], ?_, by simp [progLeLayerCount_zero C.prog]⟩
        intro i hi
        -- Depth `0` wires MUST be primary inputs (`i < n + n`):
        have hi_lt : i.1 < n + n := by
          by_contra hge; push Not at hge
          let g : Fin C.mcSize := ⟨i.1 - (n + n), by omega⟩
          have hg_eq : (⟨(n + n) + g.1, by omega⟩ : Fin ((n + n) + C.mcSize)) = i :=
            Fin.ext (by dsimp [g]; omega)
          have hpos := progWireDepth_gate_pos C.prog g
          rw [hg_eq] at hpos; omega
        -- Primary inputs are coordinate projections, hence affine!
        have hprim : ∀ (k : ℕ) (P : MCProgram (n + n) k) (r : Fin (n + n)),
            (progWireFun P) ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩ = fun x => x r := by
          intro k P
          induction P with
          | nil =>
              intro r; funext x; simp [progWireFun, MCProgram.evalWires]
          | @snoc k' prev gate ihp =>
              intro r; funext x
              have hcast : (⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right (n + n) (k' + 1))⟩ :
                  Fin ((n + n) + (k' + 1))) =
                (⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right (n + n) k')⟩ :
                  Fin ((n + n) + k')).castSucc := rfl
              rw [hcast]
              have h1 : progWireFun (MCProgram.snoc prev gate)
                  (⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right (n + n) k')⟩ : Fin ((n + n) + k')).castSucc x =
                  (progWireFun prev) ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right (n + n) k')⟩ x := by
                change boolToZ2 (Fin.snoc (α := fun _ => Bool) (prev.evalWires (fun j => z2ToBool (x j))) _
                  (⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right (n + n) k')⟩ : Fin ((n + n) + k')).castSucc) = _
                rw [Fin.snoc_castSucc]; rfl
              rw [h1, ihp r]
        have hi_eq : (⟨i.1, Nat.lt_of_lt_of_le hi_lt (Nat.le_add_right _ _)⟩ : Fin ((n + n) + C.mcSize)) = i :=
          Fin.ext rfl
        rw [← hi_eq, hprim C.mcSize C.prog ⟨i.1, hi_lt⟩]
        refine ⟨(LinearMap.proj ⟨i.1, hi_lt⟩).comp (⊤ : Submodule (ZMod 2) (Fin (n + n) → ZMod 2)).subtype, 0,
          fun v => by simp [pullAff]⟩
    | succ j ih =>
        rcases ih (by omega) with ⟨V, t, ht_eq, ht_le, hInv, hbound⟩
        -- Since `j < d`, `8^j * (leLayerCount j + Δ) ≤ 33^j * Δ < 8^j * (n + Δ)`, hence `t ≤ leLayerCount j < n`!
        have hSj_lt_n : (progLeLayerCount C.prog) j < n := by
          have h1 := lt_of_le_of_lt hbound (hprev_lt j (by omega))
          have h2 := Nat.lt_of_mul_lt_mul_left h1
          omega
        have ht_lt_n : t < n := lt_of_le_of_lt ht_le hSj_lt_n
        -- Apply `restricted_layer_macwilliams_floor` at layer `j + 1`:
        have hMW := restricted_layer_macwilliams_floor hn ht_lt_n C hC V ht_eq hInv
        dsimp only at hMW
        let m_cur := (progLayerCount C.prog) (j + 1)
        let S_j := (progLeLayerCount C.prog) j
        -- Clean factor `4` (`3n + 3 ≤ 4(n + 1)`) and `4^t * 2^{m - S_j} ≤ 2^{m + S_j}`:
        have hclean : 5 ^ m_cur * 2 ^ (2 * n - 1) ≤ (n + 1) * 4 ^ m_cur * 2 ^ (m + S_j) := by
          have h4 : 4 * (5 ^ m_cur * 2 ^ (2 * n - 1)) ≤ 4 * ((n + 1) * 4 ^ m_cur * 2 ^ (m + S_j)) := by
            have h21 : 4 * 2 ^ (2 * n - 1) = 2 ^ (2 * n + 1) := by
              have hexp2 : 2 * n + 1 = (2 * n - 1) + 2 := by clear * - hn; omega
              rw [hexp2, pow_add]; ring
            have h34 : 3 * n + 3 ≤ 4 * (n + 1) := by clear * - hn; omega
            have h4t : 4 ^ t * 2 ^ (m - S_j) ≤ 2 ^ (m + S_j) := by
              have h42 : 4 ^ t = 2 ^ (2 * t) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
              rw [h42, ← pow_add]
              have hSj_le_m : S_j ≤ m := by
                have := progLeLayerCount_add_gtLayerCount C.prog j; omega
              exact Nat.pow_le_pow_right (by omega) (by omega)
            calc 4 * (5 ^ m_cur * 2 ^ (2 * n - 1))
                = 5 ^ m_cur * 2 ^ (2 * n + 1) := by rw [← h21]; ring
              _ ≤ (3 * n + 3) * 4 ^ m_cur * 4 ^ t * 2 ^ (m - S_j) := hMW
              _ = (3 * n + 3) * 4 ^ m_cur * (4 ^ t * 2 ^ (m - S_j)) := by ring
              _ ≤ 4 * (n + 1) * 4 ^ m_cur * 2 ^ (m + S_j) := by gcongr
              _ = 4 * ((n + 1) * 4 ^ m_cur * 2 ^ (m + S_j)) := by ring
          exact Nat.le_of_mul_le_mul_left h4 (by omega)
        -- Raise `hclean` to the 25th power and apply `2^8 * 4^25 ≤ 5^25`:
        have hstep_mcur : 8 * m_cur ≤ 25 * (Δ + S_j) := by
          have hL1 : 4 ^ (25 * m_cur) * 2 ^ (8 * m_cur + 25 * (2 * n - 1)) =
              (2 ^ 8 * 4 ^ 25) ^ m_cur * (2 ^ (2 * n - 1)) ^ 25 := by
            rw [mul_pow, ← pow_mul 2 8 m_cur, ← pow_mul 4 25 m_cur, ← pow_mul 2 (2 * n - 1) 25,
                pow_add, mul_comm (2 * n - 1) 25]; ring
          have hM1 : (5 ^ 25) ^ m_cur * (2 ^ (2 * n - 1)) ^ 25 =
              (5 ^ m_cur * 2 ^ (2 * n - 1)) ^ 25 := by
            rw [mul_pow, ← pow_mul 5 25 m_cur, ← pow_mul 5 m_cur 25, mul_comm 25 m_cur]
          have hR1 : (2 ^ L * 4 ^ m_cur * 2 ^ (m + S_j)) ^ 25 =
              4 ^ (25 * m_cur) * 2 ^ (25 * (L + m + S_j)) := by
            rw [mul_pow, mul_pow, ← pow_mul 2 L 25, ← pow_mul 4 m_cur 25, ← pow_mul 2 (m + S_j) 25]
            have h4eq : m_cur * 25 = 25 * m_cur := by ring
            have h2eq : L * 25 + (m + S_j) * 25 = 25 * (L + m + S_j) := by ring
            rw [h4eq]
            calc 2 ^ (L * 25) * 4 ^ (25 * m_cur) * 2 ^ ((m + S_j) * 25)
                = 4 ^ (25 * m_cur) * (2 ^ (L * 25) * 2 ^ ((m + S_j) * 25)) := by ring
              _ = 4 ^ (25 * m_cur) * 2 ^ (L * 25 + (m + S_j) * 25) := by rw [← pow_add]
              _ = 4 ^ (25 * m_cur) * 2 ^ (25 * (L + m + S_j)) := by rw [h2eq]
          have h25 : 4 ^ (25 * m_cur) * 2 ^ (8 * m_cur + 25 * (2 * n - 1)) ≤
              4 ^ (25 * m_cur) * 2 ^ (25 * (L + m + S_j)) := by
            calc 4 ^ (25 * m_cur) * 2 ^ (8 * m_cur + 25 * (2 * n - 1))
                = (2 ^ 8 * 4 ^ 25) ^ m_cur * (2 ^ (2 * n - 1)) ^ 25 := hL1
              _ ≤ (5 ^ 25) ^ m_cur * (2 ^ (2 * n - 1)) ^ 25 := by gcongr
              _ = (5 ^ m_cur * 2 ^ (2 * n - 1)) ^ 25 := hM1
              _ ≤ ((n + 1) * 4 ^ m_cur * 2 ^ (m + S_j)) ^ 25 := Nat.pow_le_pow_left hclean 25
              _ ≤ (2 ^ L * 4 ^ m_cur * 2 ^ (m + S_j)) ^ 25 := by gcongr
              _ = 4 ^ (25 * m_cur) * 2 ^ (25 * (L + m + S_j)) := hR1
          have hpow2 := Nat.le_of_mul_le_mul_left h25 (Nat.pow_pos (by omega : 0 < 4))
          have hexp : 8 * m_cur + 25 * (2 * n - 1) ≤ 25 * (L + m + S_j) :=
            (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow2
          omega
        -- Advance recurrence: `8^{j+1} * (S_{j+1} + Δ) ≤ 33^{j+1} * Δ`!
        have hnext_bound : 8 ^ (j + 1) * ((progLeLayerCount C.prog) (j + 1) + Δ) ≤ 33 ^ (j + 1) * Δ := by
          have hS_succ : (progLeLayerCount C.prog) (j + 1) = S_j + m_cur := progLeLayerCount_succ C.prog j
          have hlin : 8 * ((progLeLayerCount C.prog) (j + 1) + Δ) ≤ 33 * (S_j + Δ) := by
            rw [hS_succ]; omega
          calc 8 ^ (j + 1) * ((progLeLayerCount C.prog) (j + 1) + Δ)
              = 8 ^ j * (8 * ((progLeLayerCount C.prog) (j + 1) + Δ)) := by rw [pow_succ]; ring
            _ ≤ 8 ^ j * (33 * (S_j + Δ)) := Nat.mul_le_mul_left _ hlin
            _ = 33 * (8 ^ j * (S_j + Δ)) := by ring
            _ ≤ 33 * (33 ^ j * Δ) := Nat.mul_le_mul_left _ hbound
            _ = 33 ^ (j + 1) * Δ := by rw [pow_succ]; ring
        -- Apply `greedy_affine_layer1_kill` to obtain `V' ≤ V` killing Layer `j + 1`:
        rcases greedy_affine_layer1_kill C.prog V j hInv with ⟨V', _, hdim_V', hInv'⟩
        have hV'_le_2n : Module.finrank (ZMod 2) V' ≤ n + n := by
          have := Submodule.finrank_le V'
          simpa using this
        refine ⟨V', (n + n) - Module.finrank (ZMod 2) V', by omega, ?_, hInv', hnext_bound⟩
        have hS_succ := progLeLayerCount_succ C.prog j
        omega
  -- Instantiate `hind` at `j = d`: since `leLayerCount d = m`, we get `8^d * (m + Δ) ≤ 33^d * Δ`, contradiction!
  rcases hind d le_rfl with ⟨_, _, _, _, _, hfinal⟩
  have hmd : progLeLayerCount C.prog d = m := progLeLayerCount_multDepth C.prog
  rw [hmd] at hfinal
  omega

/-- **Track 2 Headline 1 (`polyMulF2_multDepth2_mc_linear_floor`):**
For every `n ≥ 1` and every multiplicative-depth-`≤ 2` unrestricted `AND/XOR/1` circuit `C`
computing `Mul_n`:
`2050 * n ≤ 961 * C.mcSize + 1025 * (Nat.clog 2 (n + 1) + 1)`
(i.e. `MC_{d_nl ≤ 2}(Mul_n) ≥ (2050 / 961) n - O(log n) ≈ 2.13319 n`). -/
theorem polyMulF2_multDepth2_mc_linear_floor {n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n))
    (hd : mcCircuit_multDepth C ≤ 2) :
    2050 * n ≤ 961 * C.mcSize + 1025 * (Nat.clog 2 (n + 1) + 1) := by
  have hM := polyMulF2_master_size_multDepth_ineq hn C hC
  dsimp only at hM
  have hm_ge := mc_polyMulF2Sym_ge_2n_sub_1 hn C hC
  let d := mcCircuit_multDepth C
  let Δ := (C.mcSize - (2 * n - 1)) + Nat.clog 2 (n + 1)
  have hmono : 8 ^ 2 * (C.mcSize + Δ) ≤ 33 ^ 2 * Δ := by
    have hmul : 8 ^ (2 - d) * (8 ^ d * (C.mcSize + Δ)) ≤ 8 ^ (2 - d) * (33 ^ d * Δ) :=
      Nat.mul_le_mul_left _ hM
    have hL : 8 ^ (2 - d) * 8 ^ d = 8 ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hd]
    have hR : 8 ^ (2 - d) * 33 ^ d ≤ 33 ^ 2 := by
      calc 8 ^ (2 - d) * 33 ^ d
          ≤ 33 ^ (2 - d) * 33 ^ d := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
        _ = 33 ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hd]
    calc 8 ^ 2 * (C.mcSize + Δ)
        = 8 ^ (2 - d) * (8 ^ d * (C.mcSize + Δ)) := by rw [← hL, mul_assoc]
      _ ≤ 8 ^ (2 - d) * (33 ^ d * Δ) := hmul
      _ = (8 ^ (2 - d) * 33 ^ d) * Δ := by ring
      _ ≤ 33 ^ 2 * Δ := Nat.mul_le_mul_right _ hR
  -- `64 * (m + Δ) ≤ 1089 * Δ ⟹ 64 * m ≤ 1025 * Δ`:
  norm_num at hmono
  omega

/-- Concrete depth-2 pure-linear corollary (`n ≥ 5000 ⟹ MC_{d_nl ≤ 2}(Mul_n) ≥ 2.13 n`): -/
theorem polyMulF2_multDepth2_mc_ge_213_div_100 {n : ℕ} (hn : 5000 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n))
    (hd : mcCircuit_multDepth C ≤ 2) :
    213 * n ≤ 100 * C.mcSize := by
  have h := polyMulF2_multDepth2_mc_linear_floor (by omega) C hC hd
  -- Show `1025 * (Nat.clog 2 (n + 1) + 1) ≤ 3 * n` for `n ≥ 5000` (actually `1025 * (L + 1) ≤ 3.1945 * n`, check `n ≥ 5000`):
  -- Check `n = 5000`: `clog 2 5001 = 13`, `1025 * 14 = 14350`, while `(2050*100 - 213*961) = 205000 - 204693 = 307`, `307 * 5000 = 1535000 > 1435000`!
  -- General proof: `100 * 1025 * (L + 1) ≤ 307 * n` for ALL `n ≥ 5000`, i.e., `102500 * (L + 1) ≤ 307 * n`!
  have hlog_bound : 102500 * (Nat.clog 2 (n + 1) + 1) ≤ 307 * n := by
    -- By induction on `L := Nat.clog 2 (n + 1)`: if `L ≤ 14`, check `102500 * 15 = 1537500` vs `307 * 5000 = 1535000` (wait: at `n = 5000`, `L = 13`, `102500 * 14 = 1435000 ≤ 1535000`! At `L ≥ 14`, `n + 1 > 2^(L - 1)`, so `n ≥ 2^(L - 1)`!).
    let L := Nat.clog 2 (n + 1)
    by_cases hL13 : L ≤ 13
    · omega
    · have hL14 : 14 ≤ L := by omega
      have hpow_lt : 2 ^ (L - 1) < n + 1 := pow_clog_pred_lt (by omega) (by omega)
      have hlin : ∀ k, 14 ≤ k → 102500 * (k + 1) ≤ 307 * 2 ^ (k - 1) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
            have h1 : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
              rw [← pow_succ']; congr 1; omega
            rw [h1]; omega
      have h1 := hlin L hL14
      dsimp only [L] at h1 hpow_lt
      omega
  omega

/-- **Track 2 Headline 2 (`polyMulF2_const_multDepth_mc_linear_floor`):**
For EVERY constant multiplicative depth `d ≥ 1` and EVERY `n ≥ 1`, every unrestricted `AND/XOR/1`
circuit `C` computing `Mul_n` with `mcCircuit_multDepth C ≤ d` satisfies:
**`2 * (33 ^ d - 8 ^ d) * n ≤ (33 ^ d - 2 * 8 ^ d) * C.mcSize + (33 ^ d - 8 ^ d) * (Nat.clog 2 (n + 1) + 1)`**
(i.e. **`MC_{d_nl ≤ d}(Mul_n) ≥ (2 + 2 / ((33 / 8)^d - 2)) n - O(log n)`**!). -/
theorem polyMulF2_const_multDepth_mc_linear_floor {d n : ℕ} (hd1 : 1 ≤ d) (hn : 1 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n))
    (hdepth : mcCircuit_multDepth C ≤ d) :
    2 * (33 ^ d - 8 ^ d) * n ≤
      (33 ^ d - 2 * 8 ^ d) * C.mcSize + (33 ^ d - 8 ^ d) * (Nat.clog 2 (n + 1) + 1) := by
  have hM := polyMulF2_master_size_multDepth_ineq hn C hC
  dsimp only at hM
  have hm_ge := mc_polyMulF2Sym_ge_2n_sub_1 hn C hC
  let dC := mcCircuit_multDepth C
  let Δ := (C.mcSize - (2 * n - 1)) + Nat.clog 2 (n + 1)
  have hmono : 8 ^ d * (C.mcSize + Δ) ≤ 33 ^ d * Δ := by
    have hmul : 8 ^ (d - dC) * (8 ^ dC * (C.mcSize + Δ)) ≤ 8 ^ (d - dC) * (33 ^ dC * Δ) :=
      Nat.mul_le_mul_left _ hM
    have hL : 8 ^ (d - dC) * 8 ^ dC = 8 ^ d := by rw [← pow_add, Nat.sub_add_cancel hdepth]
    have hR : 8 ^ (d - dC) * 33 ^ dC ≤ 33 ^ d := by
      calc 8 ^ (d - dC) * 33 ^ dC
          ≤ 33 ^ (d - dC) * 33 ^ dC := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
        _ = 33 ^ d := by rw [← pow_add, Nat.sub_add_cancel hdepth]
    calc 8 ^ d * (C.mcSize + Δ)
        = 8 ^ (d - dC) * (8 ^ dC * (C.mcSize + Δ)) := by rw [← hL, mul_assoc]
      _ ≤ 8 ^ (d - dC) * (33 ^ dC * Δ) := hmul
      _ = (8 ^ (d - dC) * 33 ^ dC) * Δ := by ring
      _ ≤ 33 ^ d * Δ := Nat.mul_le_mul_right _ hR
  have h28 : 2 * 8 ^ d < 33 ^ d := two_mul_8_pow_lt_33_pow hd1
  -- Rearrange `8^d * m + 8^d * Δ ≤ 33^d * Δ` cleanly in `ℤ` (avoids all `ℕ`-subtraction friction!):
  have hZ : (2 * ((33 ^ d : ℤ) - (8 ^ d : ℤ))) * (n : ℤ) ≤
      ((33 ^ d : ℤ) - 2 * (8 ^ d : ℤ)) * (C.mcSize : ℤ) +
        ((33 ^ d : ℤ) - (8 ^ d : ℤ)) * ((Nat.clog 2 (n + 1) : ℤ) + 1) := by
    have hmonoZ : (8 ^ d : ℤ) * ((C.mcSize : ℤ) + (Δ : ℤ)) ≤ (33 ^ d : ℤ) * (Δ : ℤ) := by
      exact_mod_cast hmono
    have hΔZ : (Δ : ℤ) = (C.mcSize : ℤ) - (2 * (n : ℤ) - 1) + (Nat.clog 2 (n + 1) : ℤ) := by
      dsimp only [Δ]
      have h1 : ((C.mcSize - (2 * n - 1) : ℕ) : ℤ) = (C.mcSize : ℤ) - ((2 * n - 1 : ℕ) : ℤ) :=
        Nat.cast_sub hm_ge
      have h2 : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
      push_cast; linarith
    rw [hΔZ] at hmonoZ
    nlinarith
  have hsub1 : ((33 ^ d - 8 ^ d : ℕ) : ℤ) = (33 ^ d : ℤ) - (8 ^ d : ℤ) :=
    Nat.cast_sub (by omega)
  have hsub2 : ((33 ^ d - 2 * 8 ^ d : ℕ) : ℤ) = (33 ^ d : ℤ) - 2 * (8 ^ d : ℤ) :=
    Nat.cast_sub (by omega)
  have hZ' : ((2 * (33 ^ d - 8 ^ d) * n : ℕ) : ℤ) ≤
      (((33 ^ d - 2 * 8 ^ d) * C.mcSize + (33 ^ d - 8 ^ d) * (Nat.clog 2 (n + 1) + 1) : ℕ) : ℤ) := by
    push_cast [hsub1, hsub2]
    linarith
  exact_mod_cast hZ'

/-- **Pure-Linear Asymptotic Form (`polyMulF2_const_multDepth_mc_linear_floor_asymptotic`):**
For EVERY constant depth `d ≥ 1`, there exists `N0` such that for ALL `n ≥ N0` and ALL
unrestricted circuits `C` computing `Mul_n` with `mcCircuit_multDepth C ≤ d`:
**`(2 * (33 ^ d - 2 * 8 ^ d) + 8 ^ d) * n ≤ (33 ^ d - 2 * 8 ^ d) * C.mcSize`**
(explicitly `MC_{d_nl ≤ d}(Mul_n) ≥ (2 + c_d) n` with `c_d = 8^d / (33^d - 2 * 8^d) > 0`!). -/
theorem polyMulF2_const_multDepth_mc_linear_floor_asymptotic (d : ℕ) (hd1 : 1 ≤ d) :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ (C : MCCircuit (n + n) (n + n - 1)),
      C.computes (polyMulF2Sym n) → mcCircuit_multDepth C ≤ d →
      (2 * (33 ^ d - 2 * 8 ^ d) + 8 ^ d) * n ≤ (33 ^ d - 2 * 8 ^ d) * C.mcSize := by
  -- We need `(33^d - 8^d) * (Nat.clog 2 (n + 1) + 1) ≤ 8^d * n` for all `n ≥ N0`!
  -- Choose `K := 33 ^ d`, and show `∀ k ≥ 1, K * (k + 1) ≤ 2^(k - 1)` for `k ≥ k0`!
  -- Even simpler: for `n ≥ 2 ^ (4 * 33 ^ d)`, `Nat.clog 2 (n + 1) + 1 ≤ n / 33^d`!
  -- Let's prove cleanly: `∀ A ≥ 1, ∃ N0 ≥ 1, ∀ n ≥ N0, A * (Nat.clog 2 (n + 1) + 1) ≤ n`!
  have hex_N0 : ∀ A : ℕ, 1 ≤ A → ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ n ≥ N0, A * (Nat.clog 2 (n + 1) + 1) ≤ n := by
    intro A hA
    -- Pick `k0 := 2 * A + 10`, and `N0 := 2 ^ k0`!
    -- Show by induction that for ALL `k ≥ 2 * A + 10`, `A * (k + 1) ≤ 2 ^ (k - 1)`!
    have hpow_dom : ∀ k, 2 * A + 10 ≤ k → A * (k + 1) ≤ 2 ^ (k - 1) := by
      intro k hk
      have hsq1 : ∀ m, 7 ≤ m → m * m ≤ 2 ^ (m - 1) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
            have h1 : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
            rw [h1]
            nlinarith
      have h1 := hsq1 k (by omega)
      nlinarith
    refine ⟨2 ^ (2 * A + 10), Nat.pow_pos (by omega), fun n hn => ?_⟩
    let L := Nat.clog 2 (n + 1)
    have hL_ge : 2 * A + 10 ≤ L := by
      have hle := Nat.clog_mono_right 2 (by omega : 2 ^ (2 * A + 10) ≤ n + 1)
      rw [Nat.clog_pow 2 (2 * A + 10) (by omega)] at hle
      exact hle
    have hposA : 0 < 2 ^ (2 * A + 10) := Nat.pow_pos (by omega)
    have hpow_lt : 2 ^ (L - 1) < n + 1 := pow_clog_pred_lt (by omega) (by omega)
    have hdom := hpow_dom L hL_ge
    dsimp only [L] at hdom hpow_lt
    omega
  rcases hex_N0 (33 ^ d) (Nat.pow_pos (by omega)) with ⟨N0, hN0_pos, hN0⟩
  refine ⟨N0, fun n hn C hC hdepth => ?_⟩
  have h1 := polyMulF2_const_multDepth_mc_linear_floor hd1 (by omega) C hC hdepth
  have h2 := hN0 n hn
  have h28 : 2 * 8 ^ d < 33 ^ d := two_mul_8_pow_lt_33_pow hd1
  -- Notice `2 * (33^d - 8^d) = 2 * (33^d - 2 * 8^d) + 2 * 8^d`, and
  -- `(33^d - 8^d) * (clog 2 (n+1) + 1) ≤ 33^d * (clog 2 (n+1) + 1) ≤ n ≤ 8^d * n`!
  have h8pos : 1 ≤ 8 ^ d := Nat.pow_pos (by omega)
  have hlog_le : (33 ^ d - 8 ^ d) * (Nat.clog 2 (n + 1) + 1) ≤ 8 ^ d * n := by
    calc (33 ^ d - 8 ^ d) * (Nat.clog 2 (n + 1) + 1)
        ≤ 33 ^ d * (Nat.clog 2 (n + 1) + 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ n := h2
      _ = 1 * n := (Nat.one_mul n).symm
      _ ≤ 8 ^ d * n := Nat.mul_le_mul_right _ h8pos
  have hsplit : 2 * (33 ^ d - 8 ^ d) * n = (2 * (33 ^ d - 2 * 8 ^ d) + 8 ^ d) * n + 8 ^ d * n := by
    have hcoeff : 2 * (33 ^ d - 8 ^ d) = (2 * (33 ^ d - 2 * 8 ^ d) + 8 ^ d) + 8 ^ d := by omega
    rw [hcoeff, add_mul]
  omega

/-- **Track 2 Headline 3 (`polyMulF2_unrestricted_size_multDepth_tradeoff`):**
Unconditional size–multiplicative-depth tradeoff for EVERY unrestricted `AND/XOR/1` circuit `C`
computing `Mul_n` (`n ≥ 1`):
**`(2 * n) ^ 10 ≤ 2 ^ (21 * mcCircuit_multDepth C) * ((C.mcSize - (2 * n - 1)) + Nat.clog 2 (n + 1)) ^ 10`**!
Thus `(2 + ε) n`-gate circuits require `d_nl(C) ≥ (10/21) log₂(2 / ε) - O(1) = Ω(log(1 / ε))`! -/
theorem polyMulF2_unrestricted_size_multDepth_tradeoff {n : ℕ} (hn : 1 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n)) :
    (2 * n) ^ 10 ≤
      2 ^ (21 * mcCircuit_multDepth C) * ((C.mcSize - (2 * n - 1)) + Nat.clog 2 (n + 1)) ^ 10 := by
  have hM := polyMulF2_master_size_multDepth_ineq hn C hC
  dsimp only at hM
  have hm_ge := mc_polyMulF2Sym_ge_2n_sub_1 hn C hC
  let d := mcCircuit_multDepth C
  let Δ := (C.mcSize - (2 * n - 1)) + Nat.clog 2 (n + 1)
  have hL_pos : 1 ≤ Nat.clog 2 (n + 1) := by
    have h1 : 1 < n + 1 := by omega
    have h2 := Nat.clog_mono_right 2 (by omega : 2 ^ 1 ≤ n + 1)
    rw [Nat.clog_pow 2 1 (by omega)] at h2
    exact h2
  have h2n_le : 2 * n ≤ C.mcSize + Δ := by omega
  have hstep : 8 ^ d * (2 * n) ≤ 33 ^ d * Δ :=
    le_trans (Nat.mul_le_mul_left _ h2n_le) hM
  -- Raise to the 10th power and apply `33^10 ≤ 2^21 * 8^10` (`norm_num`):
  have hcert : 33 ^ 10 ≤ 2 ^ 21 * 8 ^ 10 := by norm_num
  have h10 : 8 ^ (10 * d) * (2 * n) ^ 10 ≤ 8 ^ (10 * d) * (2 ^ (21 * d) * Δ ^ 10) := by
    have hL1 : (8 ^ d * (2 * n)) ^ 10 = 8 ^ (10 * d) * (2 * n) ^ 10 := by
      rw [mul_pow, ← pow_mul 8 d 10, mul_comm d 10]
    have hM1 : (33 ^ d * Δ) ^ 10 = (33 ^ 10) ^ d * Δ ^ 10 := by
      rw [mul_pow, ← pow_mul 33 d 10, ← pow_mul 33 10 d, mul_comm d 10]
    have hR1 : (2 ^ 21 * 8 ^ 10) ^ d * Δ ^ 10 = 8 ^ (10 * d) * (2 ^ (21 * d) * Δ ^ 10) := by
      rw [mul_pow, ← pow_mul 2 21 d, ← pow_mul 8 10 d]; ring
    calc 8 ^ (10 * d) * (2 * n) ^ 10
        = (8 ^ d * (2 * n)) ^ 10 := hL1.symm
      _ ≤ (33 ^ d * Δ) ^ 10 := Nat.pow_le_pow_left hstep 10
      _ = (33 ^ 10) ^ d * Δ ^ 10 := hM1
      _ ≤ (2 ^ 21 * 8 ^ 10) ^ d * Δ ^ 10 := by gcongr
      _ = 8 ^ (10 * d) * (2 ^ (21 * d) * Δ ^ 10) := hR1
  exact Nat.le_of_mul_le_mul_left h10 (Nat.pow_pos (by omega : 0 < 8))

/-- **Unconditional `2n + √n ⟹ d_nl(C) ≥ (5/21) log₂ n` Logarithmic Depth Wall (`polyMulF2_sqrt_slack_log_depth`):**
For EVERY `n ≥ 64` and EVERY unrestricted `AND/XOR/1` circuit `C` computing `Mul_n`:
if `C.mcSize ≤ 2 * n + Nat.sqrt n`, then **`n ^ 5 ≤ 2 ^ (21 * mcCircuit_multDepth C)`**
(implying `5 * Nat.log 2 n ≤ 21 * mcCircuit_multDepth C`, i.e., `d_nl(C) ≥ (5/21) log₂ n ≈ 0.238 log₂ n`)! -/
theorem polyMulF2_sqrt_slack_log_depth {n : ℕ} (hn : 64 ≤ n)
    (C : MCCircuit (n + n) (n + n - 1)) (hC : C.computes (polyMulF2Sym n))
    (hsize : C.mcSize ≤ 2 * n + Nat.sqrt n) :
    n ^ 5 ≤ 2 ^ (21 * mcCircuit_multDepth C) := by
  have hT := polyMulF2_unrestricted_size_multDepth_tradeoff (by omega) C hC
  -- Show `1 + Nat.clog 2 (n + 1) ≤ Nat.sqrt n` for ALL `n ≥ 64` (so `Δ ≤ 2 * Nat.sqrt n`)!
  have hlog_le_sqrt : 1 + Nat.clog 2 (n + 1) ≤ Nat.sqrt n := by
    -- Suffices `(1 + Nat.clog 2 (n + 1)) ^ 2 ≤ n`!
    rw [Nat.le_sqrt]
    let L := Nat.clog 2 (n + 1)
    by_cases hL7 : L ≤ 7
    · dsimp only [L] at hL7; nlinarith
    · have hL8 : 8 ≤ L := by omega
      have hpow_lt : 2 ^ (L - 1) < n + 1 := pow_clog_pred_lt (by omega) (by omega)
      have hsq : ∀ k, 8 ≤ k → (1 + k) * (1 + k) ≤ 2 ^ (k - 1) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
            have h1 : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
            rw [h1]; nlinarith
      have h1 := hsq L hL8
      dsimp only [L] at h1 hpow_lt
      omega
  have hΔ_le : (C.mcSize - (2 * n - 1)) + Nat.clog 2 (n + 1) ≤ 2 * Nat.sqrt n := by omega
  have hsq_le : (Nat.sqrt n) ^ 2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
  have hsq10 : (Nat.sqrt n) ^ 10 ≤ n ^ 5 := by
    calc (Nat.sqrt n) ^ 10 = ((Nat.sqrt n) ^ 2) ^ 5 := by rw [← pow_mul]
      _ ≤ n ^ 5 := Nat.pow_le_pow_left hsq_le 5
  have hcomb : 2 ^ 10 * n ^ 5 * n ^ 5 ≤ 2 ^ 10 * n ^ 5 * 2 ^ (21 * mcCircuit_multDepth C) := by
    have hL1 : 2 ^ 10 * n ^ 5 * n ^ 5 = (2 * n) ^ 10 := by
      rw [mul_pow, mul_assoc, ← pow_add]
    calc 2 ^ 10 * n ^ 5 * n ^ 5
        = (2 * n) ^ 10 := hL1
      _ ≤ 2 ^ (21 * mcCircuit_multDepth C) * ((C.mcSize - (2 * n - 1)) + Nat.clog 2 (n + 1)) ^ 10 := hT
      _ ≤ 2 ^ (21 * mcCircuit_multDepth C) * (2 * Nat.sqrt n) ^ 10 := by gcongr
      _ = 2 ^ 10 * (Nat.sqrt n) ^ 10 * 2 ^ (21 * mcCircuit_multDepth C) := by rw [mul_pow]; ring
      _ ≤ 2 ^ 10 * n ^ 5 * 2 ^ (21 * mcCircuit_multDepth C) := by gcongr
  exact Nat.le_of_mul_le_mul_left hcomb (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))

/-- **Unconditional `2n + o(n) ⟹ d_nl(C) = ω(1)` Corollary (`polyMulF2_sublinear_slack_unbounded_depth`):**
For EVERY target depth `D ≥ 1`, there exists `N0` such that for ALL `n ≥ N0`, any unrestricted
circuit `C` computing `Mul_n` with `5 ^ D * (C.mcSize - 2 * n) ≤ n` MUST have `D < mcCircuit_multDepth C`! -/
theorem polyMulF2_sublinear_slack_unbounded_depth (D : ℕ) (hD : 1 ≤ D) :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ (C : MCCircuit (n + n) (n + n - 1)),
      C.computes (polyMulF2Sym n) → 5 ^ D * (C.mcSize - 2 * n) ≤ n →
      D < mcCircuit_multDepth C := by
  rcases polyMulF2_const_multDepth_mc_linear_floor_asymptotic D hD with ⟨N0, hN0⟩
  refine ⟨max N0 1, fun n hn C hC hsmall => ?_⟩
  by_contra hle; push Not at hle
  have hfloor := hN0 n (le_trans (le_max_left N0 1) hn) C hC hle
  have h28 : 2 * 8 ^ D < 33 ^ D := two_mul_8_pow_lt_33_pow hD
  have h33_lt_40 : 33 ^ D < 5 ^ D * 8 ^ D := by
    rw [← mul_pow]
    exact Nat.pow_lt_pow_left (by omega : 33 < 5 * 8) (by omega)
  have hpos_n : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N0 1) hn)
  have h1 : 8 ^ D * n ≤ (33 ^ D - 2 * 8 ^ D) * (C.mcSize - 2 * n) := by
    rw [add_mul] at hfloor
    by_cases h2n : 2 * n ≤ C.mcSize
    · have hmul : (33 ^ D - 2 * 8 ^ D) * C.mcSize =
          (33 ^ D - 2 * 8 ^ D) * (2 * n) + (33 ^ D - 2 * 8 ^ D) * (C.mcSize - 2 * n) := by
        rw [← mul_add, Nat.add_sub_cancel' h2n]
      rw [hmul] at hfloor
      have hcomm : 2 * (33 ^ D - 2 * 8 ^ D) * n = (33 ^ D - 2 * 8 ^ D) * (2 * n) := by ring
      linarith
    · have hle2 : (33 ^ D - 2 * 8 ^ D) * C.mcSize ≤ 2 * (33 ^ D - 2 * 8 ^ D) * n := by
        have : C.mcSize ≤ 2 * n := by omega
        calc (33 ^ D - 2 * 8 ^ D) * C.mcSize
            ≤ (33 ^ D - 2 * 8 ^ D) * (2 * n) := Nat.mul_le_mul_left _ this
          _ = 2 * (33 ^ D - 2 * 8 ^ D) * n := by ring
      have hpos8 : 0 < 8 ^ D * n := Nat.mul_pos (Nat.pow_pos (by omega)) hpos_n
      omega
  have h2 : 5 ^ D * 8 ^ D * n ≤ (33 ^ D - 2 * 8 ^ D) * n := by
    calc 5 ^ D * 8 ^ D * n = 5 ^ D * (8 ^ D * n) := by ring
      _ ≤ 5 ^ D * ((33 ^ D - 2 * 8 ^ D) * (C.mcSize - 2 * n)) := Nat.mul_le_mul_left _ h1
      _ = (33 ^ D - 2 * 8 ^ D) * (5 ^ D * (C.mcSize - 2 * n)) := by ring
      _ ≤ (33 ^ D - 2 * 8 ^ D) * n := Nat.mul_le_mul_left _ hsmall
  have hlt_coeff : 33 ^ D - 2 * 8 ^ D < 5 ^ D * 8 ^ D := by omega
  have hcontra : (33 ^ D - 2 * 8 ^ D) * n < 5 ^ D * 8 ^ D * n :=
    Nat.mul_lt_mul_of_pos_right hlt_coeff hpos_n
  omega

end MulMCAllN.DepthBounds
