module

public import MulMCFiniteLadder.Foundation.B2Bridge

/-!
# Wave 36D — Self-Contained Multiplicative Complexity Core & Theorem 33.1 (Homomorphism Drop-by-1)

Lightweight, self-contained foundation shared by Mission 1 (`Mul6OneSlackFloor`), the Zero-SAT
certificate engine (`Mul5ZeroSATEngine`), all Mission-2 orbit shards (`Mul5ExactMC12Shard*`), and
the `Mul₅` lower-bound floor (`Mul5ExactMC12Floor`).

Imports ONLY `MulMCFiniteLadder.Foundation.B2Bridge` (`MCCircuit`, `B2Circuit`, `f2Degree`),
keeping peak memory low and incremental compilation fast.

Contents:
1. **Section 1:** `F2Fun`, ANF Möbius expansion (`f2_anf_expansion`), `affineSubspace`,
   `polySubspace`, `anfCoeffAt`, `parallelogramFunctional`, `altMat`, `colSpace`, `HasAltRankLe`,
   and universal quadratic-product rigidity (`quad_prod_rigidity`) plus exact rank-2 hyperplane
   factorization (`rank2_of_mul_nonconst_affine_eq_zero`, `typeF_rank2_hyperplane_deg2`).
2. **Section 2:** `polyMulF2` (imported from `MulMCFiniteLadder.Spec`),
   `polyMulF2Asym`, `mulQuadMask`, `hankelEntry`, `ambientSubspace`, `IsMulClosedIn`, `rk2Closure`,
   `rk2Closure_isMulClosedIn`, `mc_ge_of_mulClosed_proper`, `mc_ge_of_oneSlack_closure`, and
   `b2_nonlinear_ge_of_oneSlack_closure`.
3. **Section 3:** **Theorem 33.1** (`mc_ge_of_homomorphism_drop_by_one` and
   `b2_nonlinear_ge_of_homomorphism_drop_by_one`), `IsOneSlackSealed`, translation invariance
   (`ambientSubspace_comp_xor`), linear symmetry invariance (`ambientSubspace_comp_sym`), and
   hyperplane orbit pullback (`isOneSlackSealed_hyperplane_orbit`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace MulMCFiniteLadder.Mul5.Core

open scoped BigOperators Matrix
open MulMCFiniteLadder

/-! ## Section 1: Self-Contained `F2Fun`, ANF Calculus, `altMat`, & `quad_prod_rigidity` -/

abbrev F2Fun (d : ℕ) : Type := (Fin d → Bool) → ZMod 2

def boolFunToZ2 {d : ℕ} (f : (Fin d → Bool) → Bool) : F2Fun d :=
  fun x => boolToZ2 (f x)

def f2ToBool {d : ℕ} (f : F2Fun d) : (Fin d → Bool) → Bool :=
  fun x => decide (f x = 1)

theorem z2_eq_0_or_1 (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem z2_mul_self (a : ZMod 2) : a * a = a := by
  rcases z2_eq_0_or_1 a with rfl | rfl <;> decide

theorem z2_eq_of_add_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  rcases z2_eq_0_or_1 a with rfl | rfl <;> rcases z2_eq_0_or_1 b with rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

theorem boolToZ2_inj {a b : Bool} (h : boolToZ2 a = boolToZ2 b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem f2fun_add_self {d : ℕ} (f : F2Fun d) : f + f = 0 := by
  funext x; exact z2_add_self (f x)

theorem f2fun_mul_self {d : ℕ} (f : F2Fun d) : f * f = f := by
  funext x; exact z2_mul_self (f x)

theorem boolFunToZ2_f2ToBool {d : ℕ} (f : F2Fun d) : boolFunToZ2 (f2ToBool f) = f := by
  funext x
  rcases z2_eq_0_or_1 (f x) with h | h <;> simp [boolFunToZ2, f2ToBool, h, boolToZ2]

theorem f2ToBool_boolFunToZ2 {d : ℕ} (f : (Fin d → Bool) → Bool) : f2ToBool (boolFunToZ2 f) = f := by
  funext x; cases h : f x <;> simp [f2ToBool, boolFunToZ2, h, boolToZ2]

/-! ### 1.1 Support, Monomials, ANF Möbius Expansion, `affineSubspace`, & `polySubspace` -/

def boolSupp {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i = true

def subsetToBoolVec {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ S)

theorem mem_boolSupp {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    i ∈ boolSupp x ↔ x i = true := by
  simp [boolSupp]

@[simp] theorem boolSupp_subsetToBoolVec {n : ℕ} (S : Finset (Fin n)) :
    boolSupp (subsetToBoolVec S) = S := by
  ext i; simp [boolSupp, subsetToBoolVec]

@[simp] theorem subsetToBoolVec_boolSupp {n : ℕ} (x : Fin n → Bool) :
    subsetToBoolVec (boolSupp x) = x := by
  funext i; cases h : x i <;> simp [boolSupp, subsetToBoolVec, h]

theorem mem_f2Cube_iff_boolSupp_subset {n : ℕ} (x : Fin n → Bool) (S : Finset (Fin n)) :
    x ∈ f2Cube S ↔ boolSupp x ⊆ S := by
  simp only [f2Cube, Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_iff, mem_boolSupp]
  constructor
  · intro h i hi
    by_contra hnot
    have := h i hnot
    simp [hi] at this
  · intro h i hnot
    cases hx : x i
    · rfl
    · exact absurd (h hx) hnot

def monomialEvalZ2 {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ZMod 2 :=
  ∏ i ∈ S, boolToZ2 (x i)

theorem monomialEvalZ2_eq_ite {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    monomialEvalZ2 S x = if S ⊆ boolSupp x then 1 else 0 := by
  unfold monomialEvalZ2
  by_cases h : S ⊆ boolSupp x
  · simp only [h, ↓reduceIte]
    refine Finset.prod_eq_one fun i hi => ?_
    have hxi : x i = true := (mem_boolSupp x i).mp (h hi)
    simp [hxi, boolToZ2]
  · simp only [h, ↓reduceIte]
    rw [Finset.not_subset] at h
    obtain ⟨i, hiS, hnot⟩ := h
    have hxi : x i = false := by cases hx : x i <;> simp_all [mem_boolSupp]
    exact Finset.prod_eq_zero hiS (by simp [hxi, boolToZ2])

theorem monomialEvalZ2_mul {n : ℕ} (A B : Finset (Fin n)) :
    monomialEvalZ2 A * monomialEvalZ2 B = monomialEvalZ2 (A ∪ B) := by
  funext x
  change monomialEvalZ2 A x * monomialEvalZ2 B x = monomialEvalZ2 (A ∪ B) x
  rw [monomialEvalZ2_eq_ite, monomialEvalZ2_eq_ite, monomialEvalZ2_eq_ite]
  by_cases hA : A ⊆ boolSupp x <;> by_cases hB : B ⊆ boolSupp x <;>
    simp [hA, hB, Finset.union_subset_iff]

theorem monomialEvalZ2_singleton {d : ℕ} (k : Fin d) (x : Fin d → Bool) :
    monomialEvalZ2 ({k} : Finset (Fin d)) x = boolToZ2 (x k) := by
  simp [monomialEvalZ2]

theorem monomialEvalZ2_pair {d : ℕ} {a b : Fin d} (hab : a ≠ b) (x : Fin d → Bool) :
    monomialEvalZ2 ({a, b} : Finset (Fin d)) x = boolToZ2 (x a) * boolToZ2 (x b) := by
  simp [monomialEvalZ2, hab]

private theorem two_pow_eq_ite_z2 (k : ℕ) :
    ((2 : ZMod 2) ^ k) = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp
  | succ k' =>
      have h2 : (2 : ZMod 2) = 0 := rfl
      simp [pow_succ, h2]

private theorem card_interval_subsets_z2 {n : ℕ} (A B : Finset (Fin n)) (hAB : A ⊆ B) :
    (((Finset.univ.filter fun S : Finset (Fin n) => A ⊆ S ∧ S ⊆ B).card : ℕ) : ZMod 2) =
      if A = B then 1 else 0 := by
  have hbij : (Finset.univ.filter fun S : Finset (Fin n) => A ⊆ S ∧ S ⊆ B).card =
      (B \ A).powerset.card := by
    refine Finset.card_bij (fun S _ => S \ A) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hS.2 (Finset.Subset.refl A))
    · intro S₁ hS₁ S₂ hS₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      rw [← Finset.sdiff_union_of_subset hS₁.1, ← Finset.sdiff_union_of_subset hS₂.1, hEq]
    · intro T hT
      have hTsub : T ⊆ B \ A := Finset.mem_powerset.mp hT
      refine ⟨A ∪ T, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.subset_union_left, Finset.union_subset hAB (hTsub.trans Finset.sdiff_subset)⟩
      · have hdisj : Disjoint A T := Finset.disjoint_of_subset_right hTsub disjoint_sdiff_self_right
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hiA | hiT, hnot⟩
          · exact absurd hiA hnot
          · exact hiT
        · intro hiT
          exact ⟨Or.inr hiT, Finset.disjoint_right.mp hdisj hiT⟩
  rw [hbij, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat, two_pow_eq_ite_z2]
  have hiff : (B \ A).card = 0 ↔ A = B := by
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun hBA => Finset.Subset.antisymm hAB hBA, fun h => h ▸ Finset.Subset.refl A⟩
  by_cases h : A = B
  · simp [h]
  · simp [h, mt hiff.mp h]

theorem f2_anf_expansion {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    boolToZ2 (f x) = ∑ S : Finset (Fin n), f2MonomialCoeff f S * monomialEvalZ2 S x := by
  classical
  simp_rw [f2MonomialCoeff, monomialEvalZ2_eq_ite, Finset.sum_mul]
  have hrewrite :
      (∑ S : Finset (Fin n), ∑ y ∈ f2Cube S, boolToZ2 (f y) * (if S ⊆ boolSupp x then (1 : ZMod 2) else 0)) =
      ∑ S : Finset (Fin n), ∑ y : Fin n → Bool,
        if boolSupp y ⊆ S ∧ S ⊆ boolSupp x then boolToZ2 (f y) else 0 := by
    refine Finset.sum_congr rfl fun S _ => ?_
    have hfilt : f2Cube S = Finset.univ.filter (fun y => y ∈ f2Cube S) := by ext y; simp
    conv_lhs => rw [hfilt]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [mem_f2Cube_iff_boolSupp_subset]
    by_cases h1 : boolSupp y ⊆ S <;> by_cases h2 : S ⊆ boolSupp x <;> simp [h1, h2]
  rw [hrewrite, Finset.sum_comm]
  have hinner : ∀ y : Fin n → Bool,
      (∑ S : Finset (Fin n), if boolSupp y ⊆ S ∧ S ⊆ boolSupp x then boolToZ2 (f y) else 0) =
      if y = x then boolToZ2 (f x) else 0 := fun y => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases hsub : boolSupp y ⊆ boolSupp x
    · rw [card_interval_subsets_z2 (boolSupp y) (boolSupp x) hsub]
      have heq_iff : boolSupp y = boolSupp x ↔ y = x :=
        ⟨fun h => by rw [← subsetToBoolVec_boolSupp y, ← subsetToBoolVec_boolSupp x, h],
         fun h => by rw [h]⟩
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx, mt heq_iff.mp hyx]
    · have hempty : (Finset.univ.filter fun S : Finset (Fin n) =>
          boolSupp y ⊆ S ∧ S ⊆ boolSupp x) = ∅ := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro h1 h2; exact hsub (h1.trans h2)
      have hne : y ≠ x := fun h => hsub (by rw [h])
      simp [hempty, hne]
  simp_rw [hinner]
  simp

/-- The `ZMod 2`-linear functional extracting the ANF coefficient of monomial `S`. -/
def anfCoeffAt {n : ℕ} (S : Finset (Fin n)) : F2Fun n →ₗ[ZMod 2] ZMod 2 where
  toFun := fun f => ∑ x ∈ f2Cube S, f x
  map_add' := fun f g => by simp [Finset.sum_add_distrib]
  map_smul' := fun r f => by simp [Finset.mul_sum]

theorem anfCoeffAt_boolFunToZ2 {n : ℕ} (S : Finset (Fin n)) (g : (Fin n → Bool) → Bool) :
    anfCoeffAt S (boolFunToZ2 g) = f2MonomialCoeff g S := rfl

theorem anfCoeffAt_monomialEvalZ2 {d : ℕ} (S T : Finset (Fin d)) :
    anfCoeffAt S (monomialEvalZ2 T) = if T = S then 1 else 0 := by
  classical
  by_cases hsub : T ⊆ S
  · by_cases heq : T = S
    · subst heq
      simp only [↓reduceIte]
      change ∑ x ∈ f2Cube T, ∏ i ∈ T, boolToZ2 (x i) = 1
      let ind : Fin d → Bool := fun j => decide (j ∈ T)
      have hind_mem : ind ∈ f2Cube T := by simp [f2Cube, ind]
      rw [Finset.sum_eq_single ind]
      · refine Finset.prod_eq_one fun i hi => by simp [ind, hi, boolToZ2]
      · intro x hx hne
        have hex : ∃ i ∈ T, x i = false := by
          by_contra hall; push Not at hall; apply hne; funext j
          by_cases hj : j ∈ T
          · cases hxj : x j
            · exact absurd hxj (hall j hj)
            · simp [ind, hj]
          · have hfalse : x j = false := (Finset.mem_filter.mp hx).2 j hj
            simp [ind, hj, hfalse]
        obtain ⟨i, hi, hxi⟩ := hex
        exact Finset.prod_eq_zero hi (by simp [hxi, boolToZ2])
      · intro hnot; exact absurd hind_mem hnot
    · simp only [heq, ↓reduceIte]
      have hssub : T ⊂ S := lt_of_le_of_ne hsub heq
      obtain ⟨j, hjS, hjT⟩ := Finset.exists_of_ssubset hssub
      have hfun : monomialEvalZ2 T = boolFunToZ2 (f2ToBool (monomialEvalZ2 T)) :=
        (boolFunToZ2_f2ToBool _).symm
      rw [hfun, anfCoeffAt_boolFunToZ2]
      refine f2MonomialCoeff_of_indep _ S hjS fun x => ?_
      apply boolToZ2_inj
      rw [show boolToZ2 (f2ToBool (monomialEvalZ2 T) (Function.update x j false)) =
            monomialEvalZ2 T (Function.update x j false) from
              congrFun (boolFunToZ2_f2ToBool (monomialEvalZ2 T)) _,
          show boolToZ2 (f2ToBool (monomialEvalZ2 T) (Function.update x j true)) =
            monomialEvalZ2 T (Function.update x j true) from
              congrFun (boolFunToZ2_f2ToBool (monomialEvalZ2 T)) _]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := fun h => hjT (h ▸ hi)
      simp [Function.update_of_ne hij]
  · have hne : T ≠ S := fun h => hsub (h ▸ Finset.Subset.refl _)
    simp only [hne, ↓reduceIte]
    obtain ⟨j, hjT, hjS⟩ := Finset.not_subset.mp hsub
    change ∑ x ∈ f2Cube S, ∏ i ∈ T, boolToZ2 (x i) = 0
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxj : x j = false := (Finset.mem_filter.mp hx).2 j hjS
    exact Finset.prod_eq_zero hjT (by simp [hxj, boolToZ2])

def affineBasis (n : ℕ) : Fin (n + 1) → F2Fun n :=
  Fin.cons (1 : F2Fun n) (fun i x => boolToZ2 (x i))

def affineSubspace (n : ℕ) : Submodule (ZMod 2) (F2Fun n) :=
  Submodule.span (ZMod 2) (Set.range (affineBasis n))

theorem one_mem_affineSubspace (n : ℕ) : (1 : F2Fun n) ∈ affineSubspace n :=
  Submodule.subset_span ⟨0, rfl⟩

theorem coord_mem_affineSubspace (n : ℕ) (i : Fin n) :
    (fun x : Fin n → Bool => boolToZ2 (x i)) ∈ affineSubspace n :=
  Submodule.subset_span ⟨i.succ, rfl⟩

def linForm {d : ℕ} (w : Fin d → ZMod 2) : F2Fun d :=
  fun x => ∑ k : Fin d, w k * boolToZ2 (x k)

def constFun {d : ℕ} (c : ZMod 2) : F2Fun d := fun _ => c

theorem linForm_add {d : ℕ} (u v : Fin d → ZMod 2) :
    linForm (u + v) = linForm u + linForm v := by
  funext x; simp only [linForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem linForm_smul {d : ℕ} (c : ZMod 2) (u : Fin d → ZMod 2) :
    linForm (c • u) = c • linForm u := by
  funext x; simp only [linForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem linForm_zero {d : ℕ} : linForm (0 : Fin d → ZMod 2) = 0 := by
  funext x; simp [linForm]

theorem linForm_eq_sum {d : ℕ} (w : Fin d → ZMod 2) :
    linForm w = ∑ k : Fin d, w k • monomialEvalZ2 ({k} : Finset (Fin d)) := by
  funext x; simp [linForm, monomialEvalZ2_singleton]

theorem linForm_mem_affineSubspace {d : ℕ} (w : Fin d → ZMod 2) :
    linForm w ∈ affineSubspace d := by
  have heq : linForm w = ∑ k : Fin d, w k • (fun x : Fin d → Bool => boolToZ2 (x k)) := by
    funext x; simp [linForm]
  rw [heq]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (coord_mem_affineSubspace d k)

theorem constFun_mem_affineSubspace {d : ℕ} (c : ZMod 2) :
    constFun c ∈ affineSubspace d := by
  have heq : constFun c = c • (1 : F2Fun d) := by funext x; simp [constFun]
  rw [heq]; exact Submodule.smul_mem _ _ (one_mem_affineSubspace d)

theorem affineSubspace_eq_const_add_linForm {d : ℕ} {f : F2Fun d} (hf : f ∈ affineSubspace d) :
    ∃ (c : ZMod 2) (w : Fin d → ZMod 2), f = constFun c + linForm w := by
  refine Submodule.span_induction
    (p := fun u _ => ∃ (c : ZMod 2) (w : Fin d → ZMod 2), u = constFun c + linForm w)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨idx, rfl⟩
    refine Fin.cases ?_ ?_ idx
    · exact ⟨1, 0, by funext x; simp [affineBasis, constFun, linForm]⟩
    · intro i
      refine ⟨0, Pi.single i 1, ?_⟩
      funext x
      simp only [affineBasis, Fin.cons_succ, Pi.add_apply, constFun, linForm, zero_add]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ i) h
  · exact ⟨0, 0, by funext x; simp [constFun, linForm]⟩
  · rintro u v _ _ ⟨c₁, w₁, rfl⟩ ⟨c₂, w₂, rfl⟩
    refine ⟨c₁ + c₂, w₁ + w₂, ?_⟩
    funext x
    simp only [Pi.add_apply, constFun, linForm, add_mul, Finset.sum_add_distrib]
    ring
  · rintro r u _ ⟨c, w, rfl⟩
    refine ⟨r * c, r • w, ?_⟩
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, constFun, linForm, mul_add,
      Finset.mul_sum, mul_assoc]

def polySubspace (n d : ℕ) : Submodule (ZMod 2) (F2Fun n) :=
  Submodule.span (ZMod 2)
    { f : F2Fun n | ∃ S : Finset (Fin n), S.card ≤ d ∧ f = monomialEvalZ2 S }

theorem monomialEvalZ2_mem_polySubspace {n d : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ d) :
    monomialEvalZ2 S ∈ polySubspace n d :=
  Submodule.subset_span ⟨S, hS, rfl⟩

theorem polySubspace_mono {d a b : ℕ} (hab : a ≤ b) :
    polySubspace d a ≤ polySubspace d b := by
  apply Submodule.span_le.mpr
  rintro _ ⟨S, hS, rfl⟩
  exact monomialEvalZ2_mem_polySubspace (hS.trans hab)

theorem polySubspace_mul_mem {d a b : ℕ} {f g : F2Fun d}
    (hf : f ∈ polySubspace d a) (hg : g ∈ polySubspace d b) :
    f * g ∈ polySubspace d (a + b) := by
  refine Submodule.span_induction (p := fun u _ => u * g ∈ polySubspace d (a + b))
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨A, hA, rfl⟩
    refine Submodule.span_induction (p := fun v _ => monomialEvalZ2 A * v ∈ polySubspace d (a + b))
      ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨B, hB, rfl⟩
      rw [monomialEvalZ2_mul]
      exact monomialEvalZ2_mem_polySubspace ((Finset.card_union_le A B).trans (Nat.add_le_add hA hB))
    · simp
    · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
    · intro r u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu
  · simp
  · intro u v _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
  · intro r u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu

theorem affineSubspace_le_polySubspace {n d : ℕ} (hd : 1 ≤ d) :
    affineSubspace n ≤ polySubspace n d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨idx, rfl⟩
  refine Fin.cases ?_ ?_ idx
  · have h1 : affineBasis n 0 = monomialEvalZ2 (∅ : Finset (Fin n)) := by
      funext x; simp [affineBasis, monomialEvalZ2]
    rw [h1]; exact monomialEvalZ2_mem_polySubspace (by simp)
  · intro i
    have hi : affineBasis n i.succ = monomialEvalZ2 ({i} : Finset (Fin n)) := by
      funext x; simp [affineBasis, monomialEvalZ2]
    rw [hi]; exact monomialEvalZ2_mem_polySubspace (by simp [hd])

theorem polySubspace_zero_iff {d : ℕ} (f : F2Fun d) :
    f ∈ polySubspace d 0 ↔ ∃ c : ZMod 2, f = fun _ => c := by
  constructor
  · intro hf
    have hle : polySubspace d 0 ≤ Submodule.span (ZMod 2) {(1 : F2Fun d)} := by
      apply Submodule.span_le.mpr
      rintro _ ⟨S, hS, rfl⟩
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
      subst hS0
      have h1 : monomialEvalZ2 (∅ : Finset (Fin d)) = (1 : F2Fun d) := by
        funext x; simp [monomialEvalZ2]
      rw [h1]; exact Submodule.subset_span (Set.mem_singleton _)
    rcases Submodule.mem_span_singleton.mp (hle hf) with ⟨c, rfl⟩
    exact ⟨c, by funext x; simp⟩
  · rintro ⟨c, rfl⟩
    have h1 : (fun _ : Fin d → Bool => c) = c • monomialEvalZ2 (∅ : Finset (Fin d)) := by
      funext x; simp [monomialEvalZ2]
    rw [h1]; exact Submodule.smul_mem _ c (monomialEvalZ2_mem_polySubspace (by simp))

theorem polySubspace_one_eq_affineSubspace (d : ℕ) :
    polySubspace d 1 = affineSubspace d := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨S, hS, rfl⟩
    have hcases : S.card = 0 ∨ S.card = 1 := by omega
    rcases hcases with h0 | h1
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp h0
      subst hS0
      have heq : monomialEvalZ2 (∅ : Finset (Fin d)) = (1 : F2Fun d) := by
        funext x; simp [monomialEvalZ2]
      rw [heq]; exact one_mem_affineSubspace d
    · rcases Finset.card_eq_one.mp h1 with ⟨i, rfl⟩
      have heq : monomialEvalZ2 ({i} : Finset (Fin d)) = fun x => boolToZ2 (x i) := by
        funext x; simp [monomialEvalZ2]
      rw [heq]; exact coord_mem_affineSubspace d i
  · exact affineSubspace_le_polySubspace (by decide)

theorem anfCoeffAt_eq_zero_of_mem_polySubspace {k d : ℕ} {S : Finset (Fin k)}
    (hS : d < S.card) {f : F2Fun k} (hf : f ∈ polySubspace k d) :
    anfCoeffAt S f = 0 := by
  have hker : polySubspace k d ≤ LinearMap.ker (anfCoeffAt S) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨A, hA, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, anfCoeffAt_monomialEvalZ2]
    have hne : A ≠ S := fun h => by rw [h] at hA; omega
    simp [hne]
  exact LinearMap.mem_ker.mp (hker hf)

theorem mem_polySubspace_iff_f2Degree_le {d k : ℕ} (f : F2Fun d) :
    f ∈ polySubspace d k ↔ f2Degree (f2ToBool f) ≤ k := by
  constructor
  · intro hf
    rw [f2Degree_le_iff]
    intro S hne
    by_contra hgt
    have hz : anfCoeffAt S f = 0 := anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) hf
    rw [← boolFunToZ2_f2ToBool f, anfCoeffAt_boolFunToZ2] at hz
    exact hne hz
  · intro hdeg
    have hexp : f = ∑ S : Finset (Fin d), f2MonomialCoeff (f2ToBool f) S • monomialEvalZ2 S := by
      funext x
      have h1 := f2_anf_expansion (f2ToBool f) x
      rw [← congrFun (boolFunToZ2_f2ToBool f) x]
      simpa [boolFunToZ2, Finset.sum_apply, Pi.smul_apply] using h1
    rw [hexp]
    refine Submodule.sum_mem _ fun S _ => ?_
    by_cases h0 : f2MonomialCoeff (f2ToBool f) S = 0
    · simp [h0]
    · exact Submodule.smul_mem _ _ (monomialEvalZ2_mem_polySubspace (f2Degree_le_iff.mp hdeg S h0))

theorem comp_mem_polySubspace_of_affine {n m k : ℕ}
    (φ : (Fin m → Bool) → (Fin n → Bool))
    (hφ : ∀ i : Fin n, (fun x : Fin m → Bool => boolToZ2 (φ x i)) ∈ affineSubspace m)
    {f : F2Fun n} (hf : f ∈ polySubspace n k) :
    (fun x : Fin m → Bool => f (φ x)) ∈ polySubspace m k := by
  refine Submodule.span_induction
    (p := fun u _ => (fun x : Fin m → Bool => u (φ x)) ∈ polySubspace m k)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    have hprod : ∀ (T : Finset (Fin n)),
        (fun x : Fin m → Bool => monomialEvalZ2 T (φ x)) ∈ polySubspace m T.card := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
          have h1 : (fun x : Fin m → Bool => monomialEvalZ2 (∅ : Finset (Fin n)) (φ x)) =
              monomialEvalZ2 (∅ : Finset (Fin m)) := by funext x; simp [monomialEvalZ2]
          rw [h1]; exact monomialEvalZ2_mem_polySubspace le_rfl
      | @insert a s ha ih =>
          have hstep : (fun x : Fin m → Bool => monomialEvalZ2 (insert a s) (φ x)) =
              (fun x => boolToZ2 (φ x a)) * (fun x => monomialEvalZ2 s (φ x)) := by
            funext x; simp [monomialEvalZ2, Finset.prod_insert ha]
          rw [hstep, Finset.card_insert_of_notMem ha, add_comm]
          have ha1 : (fun x => boolToZ2 (φ x a)) ∈ polySubspace m 1 := by
            rw [polySubspace_one_eq_affineSubspace]; exact hφ a
          exact polySubspace_mul_mem ha1 ih
    exact polySubspace_mono hS (hprod S)
  · exact Submodule.zero_mem _
  · intro u v _ _ hu hv; exact Submodule.add_mem _ hu hv
  · intro r u _ hu; exact Submodule.smul_mem _ r hu

theorem comp_mem_affineSubspace_of_affine {n m : ℕ}
    (φ : (Fin m → Bool) → (Fin n → Bool))
    (hφ : ∀ i : Fin n, (fun x : Fin m → Bool => boolToZ2 (φ x i)) ∈ affineSubspace m)
    {f : F2Fun n} (hf : f ∈ affineSubspace n) :
    (fun x : Fin m → Bool => f (φ x)) ∈ affineSubspace m := by
  rw [← polySubspace_one_eq_affineSubspace] at hf ⊢
  exact comp_mem_polySubspace_of_affine φ hφ hf

/-! ### 1.2 Coordinate Splitting, Affine Straightening, & `quad_prod_rigidity` -/

private def coordFn {d : ℕ} (i : Fin d) : F2Fun d := fun x => boolToZ2 (x i)

private def Indep {d : ℕ} (i : Fin d) (f : F2Fun d) : Prop :=
  ∀ x : Fin d → Bool, f (Function.update x i true) = f (Function.update x i false)

private def split0 {d : ℕ} (i : Fin d) (f : F2Fun d) : F2Fun d :=
  fun x => f (Function.update x i false)

private def split1 {d : ℕ} (i : Fin d) (f : F2Fun d) : F2Fun d :=
  fun x => f (Function.update x i true) + f (Function.update x i false)

private theorem indep_split0 {d : ℕ} (i : Fin d) (f : F2Fun d) : Indep i (split0 i f) := by
  intro x; simp [split0]

private theorem indep_split1 {d : ℕ} (i : Fin d) (f : F2Fun d) : Indep i (split1 i f) := by
  intro x; simp [split1]

private theorem indep_eq_of_update {d : ℕ} {i : Fin d} {f : F2Fun d} (hi : Indep i f)
    (x : Fin d → Bool) (b : Bool) : f (Function.update x i b) = f x := by
  cases hxi : x i
  · have hfx : Function.update x i false = x := by
      funext k; by_cases hki : k = i <;> simp [Function.update, hki, hxi]
    cases b
    · rw [hfx]
    · rw [hi x, hfx]
  · have htx : Function.update x i true = x := by
      funext k; by_cases hki : k = i <;> simp [Function.update, hki, hxi]
    cases b
    · rw [← hi x, htx]
    · rw [htx]

private theorem split1_eq_zero_iff_indep {d : ℕ} (i : Fin d) (f : F2Fun d) :
    split1 i f = 0 ↔ Indep i f := by
  constructor
  · intro h x
    have hx := congrFun h x
    dsimp [split1] at hx
    have hadd := congrArg (· + f (Function.update x i false)) hx
    simpa [add_assoc, z2_add_self] using hadd
  · intro h; funext x; simp [split1, h x, z2_add_self]

private theorem eq_coord_mul_split1_add_split0 {d : ℕ} (i : Fin d) (f : F2Fun d) :
    f = coordFn i * split1 i f + split0 i f := by
  funext x
  change f x = boolToZ2 (x i) * (f (Function.update x i true) + f (Function.update x i false)) +
    f (Function.update x i false)
  cases hxi : x i
  · have hfx : Function.update x i false = x := by
      funext k; by_cases hki : k = i <;> simp [Function.update, hki, hxi]
    simp [boolToZ2, hfx]
  · have htx : Function.update x i true = x := by
      funext k; by_cases hki : k = i <;> simp [Function.update, hki, hxi]
    simp [boolToZ2, htx, add_assoc, z2_add_self]

private theorem split_unique {d : ℕ} (i : Fin d) (g h : F2Fun d)
    (hg : Indep i g) (hh : Indep i h) :
    split1 i (coordFn i * g + h) = g ∧ split0 i (coordFn i * g + h) = h := by
  constructor
  · funext x
    simp only [split1, Pi.add_apply, Pi.mul_apply, coordFn, Function.update_self]
    rw [indep_eq_of_update hg x true, indep_eq_of_update hh x true, indep_eq_of_update hh x false]
    simp [boolToZ2, add_assoc, z2_add_self]
  · funext x
    simp only [split0, Pi.add_apply, Pi.mul_apply, coordFn, Function.update_self]
    rw [indep_eq_of_update hh x false]
    simp [boolToZ2]

private theorem split0_mem_polySubspace {d k : ℕ} (i : Fin d) {f : F2Fun d}
    (hf : f ∈ polySubspace d k) : split0 i f ∈ polySubspace d k := by
  refine comp_mem_polySubspace_of_affine (fun x => Function.update x i false) (fun j => ?_) hf
  by_cases hji : j = i
  · subst hji
    have hz : (fun x : Fin d → Bool => boolToZ2 (Function.update x j false j)) = 0 := by
      funext x; simp [boolToZ2]
    rw [hz]; exact Submodule.zero_mem (affineSubspace d)
  · simpa [Function.update, hji] using coord_mem_affineSubspace d j

private theorem split1_monomialEvalZ2 {d : ℕ} (i : Fin d) (S : Finset (Fin d)) :
    split1 i (monomialEvalZ2 S) =
      if i ∈ S then monomialEvalZ2 (S.erase i) else 0 := by
  funext x
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, split1, monomialEvalZ2]
    have hprod : ∀ b : Bool,
        (∏ j ∈ S, boolToZ2 (Function.update x i b j)) =
        boolToZ2 b * ∏ j ∈ S.erase i, boolToZ2 (x j) := fun b => by
      rw [← Finset.mul_prod_erase S _ hi, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [Function.update, hne]
    rw [hprod true, hprod false]
    simp [boolToZ2]
  · simp only [hi, ↓reduceIte, split1, monomialEvalZ2]
    have heq : (∏ j ∈ S, boolToZ2 (Function.update x i true j)) =
        ∏ j ∈ S, boolToZ2 (Function.update x i false j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp [Function.update, hne]
    rw [heq, z2_add_self]; rfl

private theorem split1_add {d : ℕ} (i : Fin d) (f g : F2Fun d) :
    split1 i (f + g) = split1 i f + split1 i g := by
  funext x; simp [split1]; ring

private theorem split1_smul {d : ℕ} (i : Fin d) (c : ZMod 2) (f : F2Fun d) :
    split1 i (c • f) = c • split1 i f := by
  funext x; simp [split1, mul_add]

private theorem split1_mem_polySubspace_succ {d k : ℕ} (i : Fin d) {f : F2Fun d}
    (hf : f ∈ polySubspace d (k + 1)) : split1 i f ∈ polySubspace d k := by
  refine Submodule.span_induction (p := fun u _ => split1 i u ∈ polySubspace d k)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    rw [split1_monomialEvalZ2]
    split_ifs with hi
    · exact monomialEvalZ2_mem_polySubspace (by rw [Finset.card_erase_of_mem hi]; omega)
    · exact Submodule.zero_mem _
  · have hz : split1 i (0 : F2Fun d) = 0 := by funext x; simp [split1]
    rw [hz]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv; rw [split1_add]; exact Submodule.add_mem _ hu hv
  · intro r u _ hu; rw [split1_smul]; exact Submodule.smul_mem _ r hu

private theorem split1_eq_zero_of_polySubspace_zero {d : ℕ} (i : Fin d) {f : F2Fun d}
    (hf : f ∈ polySubspace d 0) : split1 i f = 0 := by
  rcases (polySubspace_zero_iff f).mp hf with ⟨c, rfl⟩
  funext x; simp [split1, z2_add_self]

private theorem split1_indep_other {d : ℕ} {i j : Fin d} {f : F2Fun d} (hij : i ≠ j)
    (hj : Indep j f) : Indep j (split1 i f) := by
  intro x
  simp only [split1]
  rw [Function.update_comm hij.symm, Function.update_comm hij.symm, hj, hj,
    Function.update_comm hij, Function.update_comm hij]

private theorem split0_indep_other {d : ℕ} {i j : Fin d} {f : F2Fun d} (hij : i ≠ j)
    (hj : Indep j f) : Indep j (split0 i f) := by
  intro x
  simp only [split0]
  rw [Function.update_comm hij.symm, hj, Function.update_comm hij]

private theorem indep_add {d : ℕ} {i : Fin d} {f g : F2Fun d} (hf : Indep i f) (hg : Indep i g) :
    Indep i (f + g) := fun x => by simp [hf x, hg x]

private theorem indep_mul {d : ℕ} {i : Fin d} {f g : F2Fun d} (hf : Indep i f) (hg : Indep i g) :
    Indep i (f * g) := fun x => by simp [hf x, hg x]

private theorem indep_smul {d : ℕ} {i : Fin d} (c : ZMod 2) {f : F2Fun d} (hf : Indep i f) :
    Indep i (c • f) := fun x => by simp [hf x]

private theorem indep_const {d : ℕ} (i : Fin d) (c : ZMod 2) :
    Indep i (fun _ : Fin d → Bool => c) := fun _ => rfl

private theorem straighten_affine_from {d : ℕ} (m : Fin d) (L : F2Fun d)
    (hL : L ∈ affineSubspace d) (hLnc : L ∉ polySubspace d 0)
    (hL_ind : ∀ k : Fin d, k < m → Indep k L) :
    ∃ φ ψ : (Fin d → Bool) → (Fin d → Bool),
      (∀ x, φ (ψ x) = x) ∧
      (∀ x, ψ (φ x) = x) ∧
      (∀ i, (fun x => boolToZ2 (φ x i)) ∈ affineSubspace d) ∧
      (∀ i, (fun x => boolToZ2 (ψ x i)) ∈ affineSubspace d) ∧
      (∀ x (k : Fin d), k < m → φ x k = x k) ∧
      (fun x => L (φ x)) = coordFn m := by
  have hex : ∃ p : Fin d, split1 p L = 1 := by
    by_contra hall
    push Not at hall
    have hind : ∀ p : Fin d, Indep p L := fun p => by
      have hp0 : split1 p L ∈ polySubspace d 0 :=
        split1_mem_polySubspace_succ p (by rwa [polySubspace_one_eq_affineSubspace])
      rcases (polySubspace_zero_iff _).mp hp0 with ⟨c, hc⟩
      rcases z2_eq_0_or_1 c with rfl | rfl
      · exact (split1_eq_zero_iff_indep p L).mp (by funext x; exact congrFun hc x)
      · exact False.elim (hall p (by funext x; exact congrFun hc x))
    have hconst : L = fun _ => L (fun _ => false) := by
      funext x
      have hupd : ∀ n : ℕ, ∀ (y : Fin d → Bool),
          (∀ i : Fin d, n ≤ i.val → y i = false) → L y = L (fun _ => false) := by
        intro n
        induction n with
        | zero =>
            intro y hy
            have : y = fun _ => false := funext fun i => hy i (Nat.zero_le _)
            rw [this]
        | succ n ih =>
            intro y hy
            by_cases hn : n < d
            · let idx : Fin d := ⟨n, hn⟩
              have h1 := indep_eq_of_update (hind idx) y false
              rw [← h1]
              apply ih (Function.update y idx false)
              intro i hi
              by_cases hin : i.val = n
              · have heq : i = idx := Fin.ext hin
                subst heq; simp
              · have hne : i ≠ idx := fun h => hin (congrArg Fin.val h)
                rw [Function.update_of_ne hne]
                exact hy i (by omega)
            · exact ih y fun i hi => hy i (by omega)
      exact hupd d x fun i hi => absurd i.isLt (not_lt_of_ge hi)
    exact hLnc ((polySubspace_zero_iff L).mpr ⟨L (fun _ => false), hconst⟩)
  rcases hex with ⟨p, hp⟩
  have hpm : ¬ (p < m) := fun hlt => by
    have hz := (split1_eq_zero_iff_indep p L).mpr (hL_ind p hlt)
    rw [hz] at hp
    exact zero_ne_one (congrFun hp (fun _ => false))
  let sw : Equiv.Perm (Fin d) := Equiv.swap m p
  let L₁ : F2Fun d := fun x => L (fun i => x (sw i))
  have hL₁_aff : L₁ ∈ affineSubspace d :=
    comp_mem_affineSubspace_of_affine (fun x i => x (sw i))
      (fun i => coord_mem_affineSubspace d (sw i)) hL
  have hL₁_m : split1 m L₁ = 1 := by
    funext x
    change L (fun i => Function.update x m true (sw i)) +
      L (fun i => Function.update x m false (sw i)) = 1
    have hu : ∀ b : Bool, (fun i => Function.update x m b (sw i)) =
        Function.update (fun i => x (sw i)) p b := fun b => by
      funext i
      by_cases hip : i = p
      · subst hip; simp [sw]
      · have hne : sw i ≠ m := fun h => hip (by
          have := congrArg sw h; simp [sw] at this; exact this)
        simp [Function.update, hip, hne]
    rw [hu true, hu false]
    exact congrFun hp (fun i => x (sw i))
  let R : F2Fun d := split0 m L₁
  have hR_aff : R ∈ affineSubspace d := by
    rw [← polySubspace_one_eq_affineSubspace] at hL₁_aff ⊢
    exact split0_mem_polySubspace m hL₁_aff
  have hR_ind_m : Indep m R := indep_split0 m L₁
  have hL₁_eq : L₁ = coordFn m + R := by
    have h := eq_coord_mul_split1_add_split0 m L₁
    rw [hL₁_m, mul_one] at h
    exact h
  let τ : (Fin d → Bool) → (Fin d → Bool) :=
    fun x => Function.update x m (xor (x m) (f2ToBool R x))
  have hR_τ : ∀ x, R (τ x) = R x := fun x => indep_eq_of_update hR_ind_m x _
  have hτ_inv : ∀ x, τ (τ x) = x := fun x => by
    funext i
    by_cases him : i = m
    · subst him
      have h1 : τ (τ x) i = xor (τ x i) (f2ToBool R (τ x)) := by simp [τ]
      rw [h1, show f2ToBool R (τ x) = f2ToBool R x from by simp [f2ToBool, hR_τ x]]
      simp only [τ, Function.update_self]
      cases x i <;> cases f2ToBool R x <;> rfl
    · simp [τ, him]
  have hτ_aff : ∀ i, (fun x => boolToZ2 (τ x i)) ∈ affineSubspace d := fun i => by
    by_cases him : i = m
    · subst him
      have heq : (fun x => boolToZ2 (τ x i)) = coordFn i + R := by
        funext x
        simp only [τ, Function.update_self, boolToZ2_xor]
        change boolToZ2 (x i) + boolFunToZ2 (f2ToBool R) x = _
        rw [boolFunToZ2_f2ToBool]; rfl
      rw [heq]
      exact Submodule.add_mem _ (coord_mem_affineSubspace d i) hR_aff
    · have heq : (fun x => boolToZ2 (τ x i)) = coordFn i := by
        funext x; simp [τ, him]; rfl
      rw [heq]
      exact coord_mem_affineSubspace d i
  have hL₁_τ : ∀ x, L₁ (τ x) = coordFn m x := fun x => by
    rw [hL₁_eq]
    change boolToZ2 (τ x m) + R (τ x) = boolToZ2 (x m)
    rw [hR_τ]
    simp only [τ, Function.update_self, boolToZ2_xor]
    have hR1 : boolToZ2 (f2ToBool R x) = R x := congrFun (boolFunToZ2_f2ToBool R) x
    rw [hR1, add_assoc, z2_add_self, add_zero]
  let φ : (Fin d → Bool) → (Fin d → Bool) := fun x i => τ x (sw i)
  let ψ : (Fin d → Bool) → (Fin d → Bool) := fun x => τ (fun i => x (sw i))
  refine ⟨φ, ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; funext i
    change τ (τ (fun j => x (sw j))) (sw i) = x i
    rw [hτ_inv]; simp [sw]
  · intro x
    change τ (fun i => τ x (sw (sw i))) = x
    have hsw : (fun i => τ x (sw (sw i))) = τ x := by funext i; simp [sw]
    rw [hsw, hτ_inv]
  · intro i; exact hτ_aff (sw i)
  · intro i
    exact comp_mem_affineSubspace_of_affine (fun x j => x (sw j))
      (fun j => coord_mem_affineSubspace d (sw j)) (hτ_aff i)
  · intro x k hk
    have hkm : k ≠ m := ne_of_lt hk
    have hkp : k ≠ p := fun h => hpm (h ▸ hk)
    have hswk : sw k = k := Equiv.swap_apply_of_ne_of_ne hkm hkp
    simp [φ, hswk, τ, hkm]
  · funext x; exact hL₁_τ x

private theorem affine_mul_mem_affine {d : ℕ} (G M : F2Fun d)
    (hG : G ∈ affineSubspace d) (hGnc : G ∉ polySubspace d 0)
    (hM : M ∈ affineSubspace d) (hGM : G * M ∈ affineSubspace d) :
    ∃ c : ZMod 2, G * M = c • G := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact False.elim (hGnc ((polySubspace_zero_iff G).mpr ⟨G Fin.elim0, funext fun x => by
      congr 1; funext i; exact Fin.elim0 i⟩))
  let i0 : Fin d := ⟨0, hd⟩
  obtain ⟨φ, ψ, hφψ, _, hφ_aff, _, _, hGφ⟩ :=
    straighten_affine_from i0 G hG hGnc (fun k hk => absurd hk (Nat.not_lt_zero k.val))
  let M' : F2Fun d := fun x => M (φ x)
  have hGM' : coordFn i0 * M' ∈ affineSubspace d := by
    have heq : coordFn i0 * M' = fun x => (G * M) (φ x) := by
      funext x; change coordFn i0 x * M (φ x) = G (φ x) * M (φ x); rw [congrFun hGφ x]
    rw [heq]; exact comp_mem_affineSubspace_of_affine φ hφ_aff hGM
  have hM'_split : M' = coordFn i0 * split1 i0 M' + split0 i0 M' :=
    eq_coord_mul_split1_add_split0 i0 M'
  have hprod : coordFn i0 * M' = coordFn i0 * (split1 i0 M' + split0 i0 M') + 0 := by
    calc coordFn i0 * M'
        = coordFn i0 * (coordFn i0 * split1 i0 M' + split0 i0 M') := by rw [← hM'_split]
      _ = (coordFn i0 * coordFn i0) * split1 i0 M' + coordFn i0 * split0 i0 M' := by ring
      _ = coordFn i0 * (split1 i0 M' + split0 i0 M') + 0 := by rw [f2fun_mul_self]; ring
  have hs1 : split1 i0 (coordFn i0 * M') = split1 i0 M' + split0 i0 M' := by
    rw [hprod]
    exact (split_unique i0 (split1 i0 M' + split0 i0 M') 0
      (indep_add (indep_split1 i0 M') (indep_split0 i0 M')) (indep_const i0 0)).1
  have hconst : split1 i0 M' + split0 i0 M' ∈ polySubspace d 0 := by
    rw [← hs1]; exact split1_mem_polySubspace_succ i0 (by rwa [polySubspace_one_eq_affineSubspace])
  rcases (polySubspace_zero_iff _).mp hconst with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  funext x
  have h1 : coordFn i0 (ψ x) * M' (ψ x) = c * coordFn i0 (ψ x) := by
    have hpx := congrFun hprod (ψ x)
    simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply, add_zero] at hpx
    have hcx : split1 i0 M' (ψ x) + split0 i0 M' (ψ x) = c := congrFun hc (ψ x)
    rw [hpx, hcx, mul_comm]
  have hGψ : coordFn i0 (ψ x) = G x := by
    have := congrFun hGφ (ψ x); rw [hφψ x] at this; exact this.symm
  have hMψ : M' (ψ x) = M x := by simp [M', hφψ x]
  change G x * M x = c * G x; rw [← hGψ, ← hMψ, h1]

private theorem quad_mul_affine_mem_affine {d : ℕ} (G M : F2Fun d)
    (hG : G ∈ polySubspace d 2) (hGna : G ∉ affineSubspace d)
    (hM : M ∈ affineSubspace d) (hMne : M ≠ 0) (hGM : G * M ∈ affineSubspace d) :
    ∃ (γ : ZMod 2) (A : F2Fun d),
      A ∈ affineSubspace d ∧ G = (M + 1) * A + (fun _ => γ) ∧ G * M = γ • M := by
  have hMnc : M ∉ polySubspace d 0 := by
    intro hM0
    rcases (polySubspace_zero_iff M).mp hM0 with ⟨c, rfl⟩
    rcases z2_eq_0_or_1 c with rfl | rfl
    · exact hMne rfl
    · have h1 : G * (fun _ => (1 : ZMod 2)) = G := by funext x; simp
      rw [h1] at hGM; exact hGna hGM
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact False.elim (hMnc ((polySubspace_zero_iff M).mpr ⟨M Fin.elim0, funext fun x => by
      congr 1; funext i; exact Fin.elim0 i⟩))
  let i0 : Fin d := ⟨0, hd⟩
  obtain ⟨φ, ψ, hφψ, _, hφ_aff, hψ_aff, _, hMφ⟩ :=
    straighten_affine_from i0 M hM hMnc (fun k hk => absurd hk (Nat.not_lt_zero k.val))
  let G' : F2Fun d := fun x => G (φ x)
  have hG' : G' ∈ polySubspace d 2 := comp_mem_polySubspace_of_affine φ hφ_aff hG
  have hGM' : coordFn i0 * G' ∈ affineSubspace d := by
    have heq : coordFn i0 * G' = fun x => (G * M) (φ x) := by
      funext x; change coordFn i0 x * G (φ x) = G (φ x) * M (φ x); rw [congrFun hMφ x, mul_comm]
    rw [heq]; exact comp_mem_affineSubspace_of_affine φ hφ_aff hGM
  have hG'_split : G' = coordFn i0 * split1 i0 G' + split0 i0 G' :=
    eq_coord_mul_split1_add_split0 i0 G'
  have hprod : coordFn i0 * G' = coordFn i0 * (split1 i0 G' + split0 i0 G') + 0 := by
    calc coordFn i0 * G'
        = coordFn i0 * (coordFn i0 * split1 i0 G' + split0 i0 G') := by rw [← hG'_split]
      _ = (coordFn i0 * coordFn i0) * split1 i0 G' + coordFn i0 * split0 i0 G' := by ring
      _ = coordFn i0 * (split1 i0 G' + split0 i0 G') + 0 := by rw [f2fun_mul_self]; ring
  have hs1 : split1 i0 (coordFn i0 * G') = split1 i0 G' + split0 i0 G' := by
    rw [hprod]
    exact (split_unique i0 (split1 i0 G' + split0 i0 G') 0
      (indep_add (indep_split1 i0 G') (indep_split0 i0 G')) (indep_const i0 0)).1
  have hconst : split1 i0 G' + split0 i0 G' ∈ polySubspace d 0 := by
    rw [← hs1]; exact split1_mem_polySubspace_succ i0 (by rwa [polySubspace_one_eq_affineSubspace])
  rcases (polySubspace_zero_iff _).mp hconst with ⟨γ, hγ⟩
  have hG1_aff : split1 i0 G' ∈ affineSubspace d := by
    rw [← polySubspace_one_eq_affineSubspace]; exact split1_mem_polySubspace_succ i0 hG'
  have hG0_eq : split0 i0 G' = split1 i0 G' + (fun _ => γ) := by
    funext x
    have hadd := congrArg (split1 i0 G' x + ·) (congrFun hγ x)
    simpa [← add_assoc, z2_add_self] using hadd
  have hG'_eq : G' = (coordFn i0 + 1) * split1 i0 G' + (fun _ => γ) := by
    funext x
    have h1 := congrFun hG'_split x; have h2 := congrFun hG0_eq x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.one_apply] at h1 h2 ⊢
    rw [h1, h2]; ring
  let A : F2Fun d := fun x => split1 i0 G' (ψ x)
  have hA_aff : A ∈ affineSubspace d := comp_mem_affineSubspace_of_affine ψ hψ_aff hG1_aff
  refine ⟨γ, A, hA_aff, ?_, ?_⟩
  · funext x
    have h1 := congrFun hG'_eq (ψ x)
    have hMψ : coordFn i0 (ψ x) = M x := by
      have := congrFun hMφ (ψ x); rw [hφψ x] at this; exact this.symm
    change G x = (M x + 1) * A x + γ
    have hGx : G x = G' (ψ x) := by simp [G', hφψ x]
    rw [hGx, h1, ← hMψ]; rfl
  · funext x
    have h1 := congrFun hG'_eq (ψ x)
    have hMψ : coordFn i0 (ψ x) = M x := by
      have := congrFun hMφ (ψ x); rw [hφψ x] at this; exact this.symm
    have hGx : G x = G' (ψ x) := by simp [G', hφψ x]
    change G x * M x = γ * M x
    rw [hGx, h1, ← hMψ]
    change ((coordFn i0 (ψ x) + 1) * split1 i0 G' (ψ x) + γ) * coordFn i0 (ψ x) =
      γ * coordFn i0 (ψ x)
    have hsq : (coordFn i0 (ψ x) + 1) * coordFn i0 (ψ x) = 0 := by
      have hmul := z2_mul_self (coordFn i0 (ψ x))
      have hadd := z2_add_self (coordFn i0 (ψ x))
      calc (coordFn i0 (ψ x) + 1) * coordFn i0 (ψ x)
          = coordFn i0 (ψ x) * coordFn i0 (ψ x) + coordFn i0 (ψ x) := by ring
        _ = 0 := by rw [hmul, hadd]
    calc ((coordFn i0 (ψ x) + 1) * split1 i0 G' (ψ x) + γ) * coordFn i0 (ψ x)
        = (coordFn i0 (ψ x) + 1) * coordFn i0 (ψ x) * split1 i0 G' (ψ x) + γ * coordFn i0 (ψ x) := by ring
      _ = γ * coordFn i0 (ψ x) := by rw [hsq, zero_mul, zero_add]

private theorem triple_affine_mem_affine_eq_zero {d : ℕ} (U V W : F2Fun d)
    (hU : U ∈ affineSubspace d) (hV : V ∈ affineSubspace d) (hW : W ∈ affineSubspace d)
    (hUV_na : U * V ∉ affineSubspace d) (hUVW : U * V * W ∈ affineSubspace d) :
    U * V * W = 0 := by
  have hUnc : U ∉ polySubspace d 0 := by
    intro h0; rcases (polySubspace_zero_iff U).mp h0 with ⟨c, rfl⟩
    have heq : (fun _ => c) * V = c • V := rfl
    rw [heq] at hUV_na; exact hUV_na (Submodule.smul_mem _ c hV)
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · exact False.elim (hUnc ((polySubspace_zero_iff U).mpr ⟨U Fin.elim0, funext fun x => by
      congr 1; funext i; exact Fin.elim0 i⟩))
  let i0 : Fin d := ⟨0, hd1⟩
  obtain ⟨φ₁, ψ₁, hφψ₁, _, hφ₁_aff, _, _, hUφ₁⟩ :=
    straighten_affine_from i0 U hU hUnc (fun k hk => absurd hk (Nat.not_lt_zero k.val))
  let V₁ : F2Fun d := fun x => V (φ₁ x)
  have hV₁_aff : V₁ ∈ affineSubspace d := comp_mem_affineSubspace_of_affine φ₁ hφ₁_aff hV
  let V' : F2Fun d := split1 i0 V₁ + split0 i0 V₁
  have hV'_aff : V' ∈ affineSubspace d := by
    have hs1 : split1 i0 V₁ ∈ polySubspace d 0 :=
      split1_mem_polySubspace_succ i0 (by rwa [polySubspace_one_eq_affineSubspace])
    have hs0 : split0 i0 V₁ ∈ polySubspace d 1 :=
      split0_mem_polySubspace i0 (by rwa [polySubspace_one_eq_affineSubspace])
    rw [← polySubspace_one_eq_affineSubspace]
    exact Submodule.add_mem _ (polySubspace_mono (by decide) hs1) hs0
  have hV'_ind : Indep i0 V' := indep_add (indep_split1 i0 V₁) (indep_split0 i0 V₁)
  have hUV₁ : (fun x => (U * V) (φ₁ x)) = coordFn i0 * V' := by
    funext x
    change U (φ₁ x) * V₁ x = coordFn i0 x * (split1 i0 V₁ x + split0 i0 V₁ x)
    rw [congrFun hUφ₁ x, congrFun (eq_coord_mul_split1_add_split0 i0 V₁) x]
    change coordFn i0 x * (coordFn i0 x * split1 i0 V₁ x + split0 i0 V₁ x) = _
    have hsq := z2_mul_self (coordFn i0 x)
    calc coordFn i0 x * (coordFn i0 x * split1 i0 V₁ x + split0 i0 V₁ x)
        = (coordFn i0 x * coordFn i0 x) * split1 i0 V₁ x + coordFn i0 x * split0 i0 V₁ x := by ring
      _ = coordFn i0 x * (split1 i0 V₁ x + split0 i0 V₁ x) := by rw [hsq]; ring
  have hV'_nc : V' ∉ polySubspace d 0 := by
    intro h0; rcases (polySubspace_zero_iff V').mp h0 with ⟨c, hc⟩
    have hUV_aff : U * V ∈ affineSubspace d := by
      have heq : U * V = c • U := by
        funext x
        have h1 := congrFun hUV₁ (ψ₁ x)
        rw [hφψ₁ x] at h1
        simp only [Pi.mul_apply, congrFun hc (ψ₁ x)] at h1
        have hUψ : coordFn i0 (ψ₁ x) = U x := by
          have := congrFun hUφ₁ (ψ₁ x); rw [hφψ₁ x] at this; exact this.symm
        change U x * V x = c * U x
        rw [h1, hUψ, mul_comm]
      rw [heq]; exact Submodule.smul_mem _ c hU
    exact hUV_na hUV_aff
  have hd2 : 1 < d := by
    by_contra hle
    have hd1' : d = 1 := by omega
    subst hd1'
    exact hV'_nc ((polySubspace_zero_iff V').mpr ⟨V' (fun _ => false), funext fun x => by
      have hx : x = Function.update (fun _ => false) i0 (x i0) := by
        funext k; have hk : k = i0 := Fin.ext (by omega); subst hk; simp
      rw [hx, indep_eq_of_update hV'_ind]⟩)
  let i1 : Fin d := ⟨1, hd2⟩
  obtain ⟨φ₂, ψ₂, hφψ₂, _, hφ₂_aff, _, hφ₂_fix, hV'φ₂⟩ :=
    straighten_affine_from i1 V' hV'_aff hV'_nc (fun k hk => by
      have hk0 : k = i0 := Fin.ext (by have hlt : k.val < 1 := hk; change k.val = 0; omega)
      subst hk0; exact hV'_ind)
  let φ : (Fin d → Bool) → (Fin d → Bool) := fun x => φ₁ (φ₂ x)
  let ψ : (Fin d → Bool) → (Fin d → Bool) := fun x => ψ₂ (ψ₁ x)
  have hφψ : ∀ x, φ (ψ x) = x := fun x => by simp [φ, ψ, hφψ₂, hφψ₁]
  have hφ_aff : ∀ i, (fun x => boolToZ2 (φ x i)) ∈ affineSubspace d := fun i =>
    comp_mem_affineSubspace_of_affine φ₂ hφ₂_aff (hφ₁_aff i)
  have hUVφ : (fun x => (U * V) (φ x)) = coordFn i0 * coordFn i1 := by
    funext x
    change (U * V) (φ₁ (φ₂ x)) = coordFn i0 x * coordFn i1 x
    rw [congrFun hUV₁ (φ₂ x)]
    change coordFn i0 (φ₂ x) * V' (φ₂ x) = coordFn i0 x * coordFn i1 x
    rw [congrFun hV'φ₂ x]
    have h0lt : i0 < i1 := by simp [i0, i1]
    simp [coordFn, hφ₂_fix x i0 h0lt]
  let W' : F2Fun d := fun x => W (φ x)
  have hP_aff : coordFn i0 * coordFn i1 * W' ∈ affineSubspace d := by
    have heq : coordFn i0 * coordFn i1 * W' = fun x => (U * V * W) (φ x) := by
      funext x
      have huv := congrFun hUVφ x
      simp only [Pi.mul_apply] at huv ⊢; rw [huv]
    rw [heq]; exact comp_mem_affineSubspace_of_affine φ hφ_aff hUVW
  have hP_split : split1 i1 (split1 i0 (coordFn i0 * coordFn i1 * W')) = 0 := by
    have h0 : split1 i0 (coordFn i0 * coordFn i1 * W') ∈ polySubspace d 0 :=
      split1_mem_polySubspace_succ i0 (by rwa [polySubspace_one_eq_affineSubspace])
    exact split1_eq_zero_of_polySubspace_zero i1 h0
  have hW'_zero : ∀ x, coordFn i0 x * coordFn i1 x * W' x = 0 := by
    intro x
    by_cases h0 : x i0 = true
    · by_cases h1 : x i1 = true
      · have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; change (0 : ℕ) = 1 at this; omega
        have hderiv := congrFun hP_split x
        simp only [split1, Pi.zero_apply] at hderiv
        have hval : ∀ (b0 b1 : Bool),
            (coordFn i0 * coordFn i1 * W') (Function.update (Function.update x i1 b1) i0 b0) =
            boolToZ2 b0 * boolToZ2 b1 * W' (Function.update (Function.update x i1 b1) i0 b0) :=
          fun b0 b1 => by
            change boolToZ2 (Function.update (Function.update x i1 b1) i0 b0 i0) *
              boolToZ2 (Function.update (Function.update x i1 b1) i0 b0 i1) * _ = _
            rw [Function.update_self, Function.update_of_ne hne.symm, Function.update_self]
        rw [hval true true, hval false true, hval true false, hval false false] at hderiv
        simp [boolToZ2] at hderiv
        have hx_eq : Function.update (Function.update x i1 true) i0 true = x := by
          funext k
          by_cases hk0 : k = i0
          · subst hk0; simp [h0]
          · by_cases hk1 : k = i1
            · subst hk1; simp [hk0, h1]
            · simp [hk0, hk1]
        rw [hx_eq] at hderiv
        simpa [coordFn, h0, h1, boolToZ2] using hderiv
      · simp [coordFn, h1, boolToZ2]
    · simp [coordFn, h0, boolToZ2]
  funext x
  have h1 := hW'_zero (ψ x)
  have huv := congrFun hUVφ (ψ x); rw [hφψ x] at huv
  change (U * V) x * W x = 0
  rw [huv]; simpa [W', hφψ x] using h1

private theorem straighten_quad_not_aff {d : ℕ} (F : F2Fun d)
    (hF : F ∈ polySubspace d 2) (hFna : F ∉ affineSubspace d) :
    ∃ (hd : 2 ≤ d) (φ ψ : (Fin d → Bool) → (Fin d → Bool)) (G : F2Fun d),
      (∀ x, φ (ψ x) = x) ∧
      (∀ x, ψ (φ x) = x) ∧
      (∀ i, (fun x => boolToZ2 (φ x i)) ∈ affineSubspace d) ∧
      (∀ i, (fun x => boolToZ2 (ψ x i)) ∈ affineSubspace d) ∧
      G ∈ polySubspace d 2 ∧
      Indep ⟨0, by omega⟩ G ∧
      Indep ⟨1, by omega⟩ G ∧
      (fun x => F (φ x)) = coordFn ⟨0, by omega⟩ * coordFn ⟨1, by omega⟩ + G := by
  have hdeg2 : f2Degree (f2ToBool F) ≤ 2 := (mem_polySubspace_iff_f2Degree_le F).mp hF
  have hnot1 : ¬ (f2Degree (f2ToBool F) ≤ 1) := fun h1 => by
    rw [← polySubspace_one_eq_affineSubspace] at hFna
    exact hFna ((mem_polySubspace_iff_f2Degree_le F).mpr h1)
  have hexS : ∃ S : Finset (Fin d), S.card = 2 ∧ f2MonomialCoeff (f2ToBool F) S ≠ 0 := by
    by_contra hall; push Not at hall; apply hnot1
    rw [f2Degree_le_iff]; intro S hne
    have hle2 : S.card ≤ 2 := f2Degree_le_iff.mp hdeg2 S hne
    by_contra hgt1
    exact hne (hall S (by omega))
  rcases hexS with ⟨S, hScard, hSne⟩
  rcases Finset.card_eq_two.mp hScard with ⟨p, q, hpq, rfl⟩
  have hd : 2 ≤ d := by
    have h1 : ({p, q} : Finset (Fin d)).card ≤ (Finset.univ : Finset (Fin d)).card :=
      Finset.card_le_univ _
    simpa [hScard] using h1
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; change (0 : ℕ) = 1 at this; omega
  have hsplit_pq : split1 q (split1 p F) = 1 := by
    have hF_exp : F = ∑ A : Finset (Fin d), f2MonomialCoeff (f2ToBool F) A • monomialEvalZ2 A := by
      funext x
      have h1 := f2_anf_expansion (f2ToBool F) x
      rw [← congrFun (boolFunToZ2_f2ToBool F) x]
      simpa [boolFunToZ2, Finset.sum_apply, Pi.smul_apply] using h1
    have hsum_s1 : ∀ (i : Fin d) (T : Finset (Finset (Fin d)))
        (c : Finset (Fin d) → ZMod 2) (fn : Finset (Fin d) → F2Fun d),
        split1 i (∑ A ∈ T, c A • fn A) = ∑ A ∈ T, c A • split1 i (fn A) := fun i T c fn => by
      induction T using Finset.induction_on with
      | empty => funext x; simp [split1]
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha, split1_add, split1_smul, ih, Finset.sum_insert ha]
    rw [hF_exp, hsum_s1 p, hsum_s1 q]
    have hterm : ∀ A : Finset (Fin d),
        f2MonomialCoeff (f2ToBool F) A • split1 q (split1 p (monomialEvalZ2 A)) =
        if A = {p, q} then f2MonomialCoeff (f2ToBool F) {p, q} • (1 : F2Fun d) else 0 := fun A => by
      by_cases hA0 : f2MonomialCoeff (f2ToBool F) A = 0
      · by_cases hApq : A = {p, q}
        · subst hApq; simp [hA0]
        · simp [hA0, hApq]
      · have hAle : A.card ≤ 2 := f2Degree_le_iff.mp hdeg2 A hA0
        rw [split1_monomialEvalZ2]
        by_cases hpA : p ∈ A
        · simp only [hpA, ↓reduceIte, split1_monomialEvalZ2]
          by_cases hqA : q ∈ A.erase p
          · simp only [hqA, ↓reduceIte]
            have hsub : ({p, q} : Finset (Fin d)) ⊆ A := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact hpA
              · exact (Finset.mem_erase.mp hqA).2
            have hAeq : A = {p, q} :=
              (Finset.eq_of_subset_of_card_le hsub (by rw [hScard]; exact hAle)).symm
            subst hAeq
            have he : (({p, q} : Finset (Fin d)).erase p).erase q = ∅ := by
              ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
                Finset.notMem_empty, iff_false]; tauto
            rw [he]
            have h1 : monomialEvalZ2 (∅ : Finset (Fin d)) = (1 : F2Fun d) := by
              funext x; simp [monomialEvalZ2]
            simp [h1]
          · simp only [hqA, ↓reduceIte, smul_zero]
            have hne : A ≠ {p, q} := fun h => hqA (by rw [h]; simp [hpq.symm])
            simp [hne]
        · simp only [hpA, ↓reduceIte]
          have hs0 : split1 q (0 : F2Fun d) = 0 := by funext x; simp [split1]
          rw [hs0, smul_zero]
          have hne : A ≠ {p, q} := fun h => hpA (by rw [h]; simp)
          simp [hne]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hcoeff1 : f2MonomialCoeff (f2ToBool F) {p, q} = 1 := by
      rcases z2_eq_0_or_1 (f2MonomialCoeff (f2ToBool F) {p, q}) with h0 | h1
      · exact False.elim (hSne h0)
      · exact h1
    rw [hcoeff1, one_smul]
  let sw1 : Equiv.Perm (Fin d) := Equiv.swap i0 p
  let q' : Fin d := sw1.symm q
  have hq'0 : q' ≠ i0 := fun h => hpq (by have := congrArg sw1 h; simpa [q', sw1] using this.symm)
  let sw2 : Equiv.Perm (Fin d) := Equiv.swap i1 q'
  let π : Equiv.Perm (Fin d) := sw2.trans sw1
  have hπ0 : π i0 = p := by
    have hsw2_0 : sw2 i0 = i0 := Equiv.swap_apply_of_ne_of_ne hi01 hq'0.symm
    simp [π, hsw2_0, sw1]
  have hπ1 : π i1 = q := by
    have hsw2_1 : sw2 i1 = q' := Equiv.swap_apply_left i1 q'
    simp [π, hsw2_1, q']
  let F₁ : F2Fun d := fun x => F (fun k => x (π.symm k))
  have hF₁_mem : F₁ ∈ polySubspace d 2 :=
    comp_mem_polySubspace_of_affine (fun x k => x (π.symm k))
      (fun k => coord_mem_affineSubspace d (π.symm k)) hF
  have hupd_π : ∀ (x : Fin d → Bool) (i : Fin d) (b : Bool),
      (fun k => Function.update x i b (π.symm k)) =
      Function.update (fun k => x (π.symm k)) (π i) b := fun x i b => by
    funext k
    by_cases hk : k = π i
    · subst hk; simp
    · have hne : π.symm k ≠ i := fun h => hk (by rw [← h]; simp)
      simp [Function.update, hk, hne]
  have hF₁_01 : split1 i1 (split1 i0 F₁) = 1 := by
    funext x; simp only [split1, F₁, hupd_π, hπ0, hπ1]
    exact congrFun hsplit_pq (fun k => x (π.symm k))
  let A : F2Fun d := split0 i1 (split1 i0 F₁)
  let B : F2Fun d := split1 i1 (split0 i0 F₁)
  let C : F2Fun d := split0 i1 (split0 i0 F₁)
  have hA_aff : A ∈ affineSubspace d := by
    rw [← polySubspace_one_eq_affineSubspace]
    exact split0_mem_polySubspace i1 (split1_mem_polySubspace_succ i0 hF₁_mem)
  have hB_aff : B ∈ affineSubspace d := by
    rw [← polySubspace_one_eq_affineSubspace]
    exact split1_mem_polySubspace_succ i1 (split0_mem_polySubspace i0 hF₁_mem)
  have hC_mem : C ∈ polySubspace d 2 :=
    split0_mem_polySubspace i1 (split0_mem_polySubspace i0 hF₁_mem)
  have hA_i0 : Indep i0 A := split0_indep_other hi01.symm (indep_split1 i0 F₁)
  have hA_i1 : Indep i1 A := indep_split0 i1 _
  have hB_i0 : Indep i0 B := split1_indep_other hi01.symm (indep_split0 i0 F₁)
  have hB_i1 : Indep i1 B := indep_split1 i1 _
  have hC_i0 : Indep i0 C := split0_indep_other hi01.symm (indep_split0 i0 F₁)
  have hC_i1 : Indep i1 C := indep_split0 i1 _
  have hF₁_eq : F₁ = coordFn i0 * coordFn i1 + coordFn i0 * A + coordFn i1 * B + C := by
    have h1 := eq_coord_mul_split1_add_split0 i0 F₁
    have h2 := eq_coord_mul_split1_add_split0 i1 (split1 i0 F₁)
    have h3 := eq_coord_mul_split1_add_split0 i1 (split0 i0 F₁)
    rw [hF₁_01, mul_one] at h2
    calc F₁ = coordFn i0 * split1 i0 F₁ + split0 i0 F₁ := h1
      _ = coordFn i0 * (coordFn i1 + A) + (coordFn i1 * B + C) := by rw [h2, h3]
      _ = coordFn i0 * coordFn i1 + coordFn i0 * A + coordFn i1 * B + C := by ring
  let σ : (Fin d → Bool) → (Fin d → Bool) :=
    fun x => Function.update (Function.update x i0 (xor (x i0) (f2ToBool B x)))
                             i1 (xor (x i1) (f2ToBool A x))
  have hind_σ : ∀ f : F2Fun d, Indep i0 f → Indep i1 f → ∀ x, f (σ x) = f x :=
    fun f hf0 hf1 x => by dsimp only [σ]; rw [indep_eq_of_update hf1, indep_eq_of_update hf0]
  have hσ_inv : ∀ x, σ (σ x) = x := fun x => by
    funext k
    have hAσ : f2ToBool A (σ x) = f2ToBool A x := by simp [f2ToBool, hind_σ A hA_i0 hA_i1 x]
    have hBσ : f2ToBool B (σ x) = f2ToBool B x := by simp [f2ToBool, hind_σ B hB_i0 hB_i1 x]
    by_cases hk1 : k = i1
    · subst hk1
      have h1 : σ (σ x) i1 = xor (σ x i1) (f2ToBool A (σ x)) := by simp [σ]
      rw [h1, hAσ]; simp only [σ, Function.update_self]
      cases x i1 <;> cases f2ToBool A x <;> rfl
    · by_cases hk0 : k = i0
      · subst hk0
        have h1 : σ (σ x) i0 = xor (σ x i0) (f2ToBool B (σ x)) := by
          simp [σ, Function.update_of_ne hi01]
        rw [h1, hBσ]; simp only [σ, Function.update_of_ne hi01, Function.update_self]
        cases x i0 <;> cases f2ToBool B x <;> rfl
      · simp [σ, hk1, hk0]
  have hσ_aff : ∀ k, (fun x => boolToZ2 (σ x k)) ∈ affineSubspace d := fun k => by
    by_cases hk1 : k = i1
    · subst hk1
      have heq : (fun x => boolToZ2 (σ x i1)) = coordFn i1 + A := by
        funext x; simp only [σ, Function.update_self, boolToZ2_xor]
        change boolToZ2 (x i1) + boolFunToZ2 (f2ToBool A) x = _
        rw [boolFunToZ2_f2ToBool]; rfl
      rw [heq]; exact Submodule.add_mem _ (coord_mem_affineSubspace d i1) hA_aff
    · by_cases hk0 : k = i0
      · subst hk0
        have heq : (fun x => boolToZ2 (σ x i0)) = coordFn i0 + B := by
          funext x; simp only [σ, Function.update_of_ne hi01, Function.update_self, boolToZ2_xor]
          change boolToZ2 (x i0) + boolFunToZ2 (f2ToBool B) x = _
          rw [boolFunToZ2_f2ToBool]; rfl
        rw [heq]; exact Submodule.add_mem _ (coord_mem_affineSubspace d i0) hB_aff
      · have heq : (fun x => boolToZ2 (σ x k)) = coordFn k := by funext x; simp [σ, hk1, hk0]; rfl
        rw [heq]; exact coord_mem_affineSubspace d k
  let G : F2Fun d := C + A * B
  have hG_mem : G ∈ polySubspace d 2 := by
    have hA1 : A ∈ polySubspace d 1 := by rwa [polySubspace_one_eq_affineSubspace]
    have hB1 : B ∈ polySubspace d 1 := by rwa [polySubspace_one_eq_affineSubspace]
    have hAB : A * B ∈ polySubspace d 2 := polySubspace_mul_mem hA1 hB1
    exact Submodule.add_mem _ hC_mem hAB
  have hG_i0 : Indep i0 G := indep_add hC_i0 (indep_mul hA_i0 hB_i0)
  have hG_i1 : Indep i1 G := indep_add hC_i1 (indep_mul hA_i1 hB_i1)
  let φ : (Fin d → Bool) → (Fin d → Bool) := fun x k => σ x (π.symm k)
  let ψ : (Fin d → Bool) → (Fin d → Bool) := fun x => σ (fun k => x (π k))
  refine ⟨hd, φ, ψ, G, ?_, ?_, ?_, ?_, hG_mem, hG_i0, hG_i1, ?_⟩
  · intro x; funext k; change σ (σ (fun j => x (π j))) (π.symm k) = x k; rw [hσ_inv]; simp
  · intro x; change σ (fun k => σ x (π.symm (π k))) = x
    have h : (fun k => σ x (π.symm (π k))) = σ x := by funext k; simp
    rw [h, hσ_inv]
  · intro k; exact hσ_aff (π.symm k)
  · intro k
    exact comp_mem_affineSubspace_of_affine (fun x j => x (π j))
      (fun j => coord_mem_affineSubspace d (π j)) (hσ_aff k)
  · funext x
    change F₁ (σ x) = coordFn i0 x * coordFn i1 x + (C x + A x * B x)
    rw [hF₁_eq]
    have hσ0 : coordFn i0 (σ x) = coordFn i0 x + B x := by
      simp only [coordFn, σ, Function.update_of_ne hi01, Function.update_self, boolToZ2_xor]
      exact congrArg (boolToZ2 (x i0) + ·) (congrFun (boolFunToZ2_f2ToBool B) x)
    have hσ1 : coordFn i1 (σ x) = coordFn i1 x + A x := by
      simp only [coordFn, σ, Function.update_self, boolToZ2_xor]
      exact congrArg (boolToZ2 (x i1) + ·) (congrFun (boolFunToZ2_f2ToBool A) x)
    change coordFn i0 (σ x) * coordFn i1 (σ x) + coordFn i0 (σ x) * A (σ x) +
      coordFn i1 (σ x) * B (σ x) + C (σ x) = _
    rw [hσ0, hσ1, hind_σ A hA_i0 hA_i1 x, hind_σ B hB_i0 hB_i1 x, hind_σ C hC_i0 hC_i1 x]
    have h2 : (2 : ZMod 2) = 0 := by decide
    have hcalc : (coordFn i0 x + B x) * (coordFn i1 x + A x) + (coordFn i0 x + B x) * A x +
        (coordFn i1 x + A x) * B x + C x =
        coordFn i0 x * coordFn i1 x + C x + A x * B x +
        (2 : ZMod 2) * (coordFn i0 x * A x + coordFn i1 x * B x + A x * B x) := by ring
    rw [hcalc, h2, zero_mul, add_zero]; ring

/-- **Universal Quadratic-Product Rigidity (`quad_prod_rigidity`):**
If `F, H, F * H ∈ polySubspace d 2`, then either `F * H = a * b` for affine `a, b` (rank `≤ 2`),
or `F * H = α • F + β • H + c • 1`. -/
theorem quad_prod_rigidity {d : ℕ} (F H : F2Fun d)
    (hF : F ∈ polySubspace d 2) (hH : H ∈ polySubspace d 2)
    (hFH : F * H ∈ polySubspace d 2) :
    (∃ a b : F2Fun d, a ∈ affineSubspace d ∧ b ∈ affineSubspace d ∧ F * H = a * b) ∨
    (∃ α β c : ZMod 2, F * H = α • F + β • H + c • (1 : F2Fun d)) := by
  by_cases hFaff : F ∈ affineSubspace d
  · by_cases hF0 : F ∈ polySubspace d 0
    · rcases (polySubspace_zero_iff F).mp hF0 with ⟨c, rfl⟩
      right; refine ⟨0, c, 0, by funext x; simp⟩
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact False.elim (hF0 ((polySubspace_zero_iff F).mpr ⟨F Fin.elim0, funext fun x => by
          congr 1; funext i; exact Fin.elim0 i⟩))
      let i0 : Fin d := ⟨0, hd⟩
      obtain ⟨φ, ψ, hφψ, _, hφ_aff, hψ_aff, _, hFφ⟩ :=
        straighten_affine_from i0 F hFaff hF0 (fun k hk => absurd hk (Nat.not_lt_zero k.val))
      let H' : F2Fun d := fun x => H (φ x)
      have hFH' : coordFn i0 * H' ∈ polySubspace d 2 := by
        have heq : coordFn i0 * H' = fun x => (F * H) (φ x) := by
          funext x; change coordFn i0 x * H (φ x) = F (φ x) * H (φ x); rw [congrFun hFφ x]
        rw [heq]; exact comp_mem_polySubspace_of_affine φ hφ_aff hFH
      have hH'_split : H' = coordFn i0 * split1 i0 H' + split0 i0 H' :=
        eq_coord_mul_split1_add_split0 i0 H'
      have hprod : coordFn i0 * H' = coordFn i0 * (split1 i0 H' + split0 i0 H') + 0 := by
        calc coordFn i0 * H'
            = coordFn i0 * (coordFn i0 * split1 i0 H' + split0 i0 H') := by rw [← hH'_split]
          _ = (coordFn i0 * coordFn i0) * split1 i0 H' + coordFn i0 * split0 i0 H' := by ring
          _ = coordFn i0 * (split1 i0 H' + split0 i0 H') + 0 := by rw [f2fun_mul_self]; ring
      have hs1 : split1 i0 (coordFn i0 * H') = split1 i0 H' + split0 i0 H' := by
        rw [hprod]
        exact (split_unique i0 (split1 i0 H' + split0 i0 H') 0
          (indep_add (indep_split1 i0 H') (indep_split0 i0 H')) (indep_const i0 0)).1
      have hB_aff : split1 i0 H' + split0 i0 H' ∈ affineSubspace d := by
        rw [← polySubspace_one_eq_affineSubspace, ← hs1]
        exact split1_mem_polySubspace_succ i0 hFH'
      left
      refine ⟨F, fun x => (split1 i0 H' + split0 i0 H') (ψ x), hFaff,
        comp_mem_affineSubspace_of_affine ψ hψ_aff hB_aff, ?_⟩
      funext x
      have h1 := congrFun hprod (ψ x)
      have hFψ : coordFn i0 (ψ x) = F x := by
        have := congrFun hFφ (ψ x); rw [hφψ x] at this; exact this.symm
      have hHψ : H' (ψ x) = H x := by simp [H', hφψ x]
      change F x * H x = F x * (split1 i0 H' + split0 i0 H') (ψ x)
      rw [← hFψ, ← hHψ]; simpa [add_zero] using h1
  · obtain ⟨hd, φ, ψ, G, hφψ, _, hφ_aff, hψ_aff, hG_mem, hG_i0, hG_i1, hFφ⟩ :=
      straighten_quad_not_aff F hF hFaff
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    let F' : F2Fun d := coordFn i0 * coordFn i1 + G
    let H' : F2Fun d := fun x => H (φ x)
    have hH'_mem : H' ∈ polySubspace d 2 := comp_mem_polySubspace_of_affine φ hφ_aff hH
    have hFH'_mem : F' * H' ∈ polySubspace d 2 := by
      have heq : F' * H' = fun x => (F * H) (φ x) := by
        funext x; change F' x * H (φ x) = F (φ x) * H (φ x); rw [congrFun hFφ x]
      rw [heq]; exact comp_mem_polySubspace_of_affine φ hφ_aff hFH
    have hκ_mem : split1 i1 (split1 i0 H') ∈ polySubspace d 0 :=
      split1_mem_polySubspace_succ i1 (split1_mem_polySubspace_succ i0 hH'_mem)
    rcases (polySubspace_zero_iff _).mp hκ_mem with ⟨κ, hκ⟩
    let M₀ : F2Fun d := split0 i1 (split1 i0 H')
    let M₁ : F2Fun d := split1 i1 (split0 i0 H')
    let N : F2Fun d := split0 i1 (split0 i0 H')
    have hM₀_aff : M₀ ∈ affineSubspace d := by
      rw [← polySubspace_one_eq_affineSubspace]
      exact split0_mem_polySubspace i1 (split1_mem_polySubspace_succ i0 hH'_mem)
    have hM₁_aff : M₁ ∈ affineSubspace d := by
      rw [← polySubspace_one_eq_affineSubspace]
      exact split1_mem_polySubspace_succ i1 (split0_mem_polySubspace i0 hH'_mem)
    have hM₀_i0 : Indep i0 M₀ := split0_indep_other hi01.symm (indep_split1 i0 H')
    have hM₀_i1 : Indep i1 M₀ := indep_split0 i1 _
    have hM₁_i0 : Indep i0 M₁ := split1_indep_other hi01.symm (indep_split0 i0 H')
    have hM₁_i1 : Indep i1 M₁ := indep_split1 i1 _
    have hN_i0 : Indep i0 N := split0_indep_other hi01.symm (indep_split0 i0 H')
    have hN_i1 : Indep i1 N := indep_split0 i1 _
    have hH'_eq : H' = κ • (coordFn i0 * coordFn i1) + coordFn i0 * M₀ + coordFn i1 * M₁ + N := by
      have h1 := eq_coord_mul_split1_add_split0 i0 H'
      have h2 := eq_coord_mul_split1_add_split0 i1 (split1 i0 H')
      have h3 := eq_coord_mul_split1_add_split0 i1 (split0 i0 H')
      rw [hκ] at h2
      funext x
      have hx1 := congrFun h1 x; have hx2 := congrFun h2 x; have hx3 := congrFun h3 x
      simp only [Pi.add_apply, Pi.mul_apply] at hx1 hx2 hx3
      change H' x = κ * (coordFn i0 x * coordFn i1 x) + coordFn i0 x * M₀ x + coordFn i1 x * M₁ x + N x
      rw [hx1, hx2, hx3]; ring
    let P11 : F2Fun d := (fun _ => κ) + M₀ + M₁ + N + κ • G
    let P10 : F2Fun d := G * M₀
    let P01 : F2Fun d := G * M₁
    let P00 : F2Fun d := G * N
    have hFH'_exp : F' * H' =
        coordFn i0 * (coordFn i1 * P11 + P10) + (coordFn i1 * P01 + P00) := by
      funext x
      rw [hH'_eq]
      change (coordFn i0 x * coordFn i1 x + G x) *
        (κ * (coordFn i0 x * coordFn i1 x) + coordFn i0 x * M₀ x + coordFn i1 x * M₁ x + N x) =
        coordFn i0 x * (coordFn i1 x * (κ + M₀ x + M₁ x + N x + κ * G x) + G x * M₀ x) +
        (coordFn i1 x * (G x * M₁ x) + G x * N x)
      have h0 : coordFn i0 x * coordFn i0 x = coordFn i0 x := z2_mul_self _
      have h1 : coordFn i1 x * coordFn i1 x = coordFn i1 x := z2_mul_self _
      calc (coordFn i0 x * coordFn i1 x + G x) *
            (κ * (coordFn i0 x * coordFn i1 x) + coordFn i0 x * M₀ x + coordFn i1 x * M₁ x + N x)
          = κ * ((coordFn i0 x * coordFn i0 x) * (coordFn i1 x * coordFn i1 x)) +
            (coordFn i0 x * coordFn i0 x) * coordFn i1 x * M₀ x +
            coordFn i0 x * (coordFn i1 x * coordFn i1 x) * M₁ x +
            coordFn i0 x * coordFn i1 x * N x +
            κ * (coordFn i0 x * coordFn i1 x) * G x +
            coordFn i0 x * (G x * M₀ x) + coordFn i1 x * (G x * M₁ x) + G x * N x := by ring
        _ = coordFn i0 x * (coordFn i1 x * (κ + M₀ x + M₁ x + N x + κ * G x) + G x * M₀ x) +
            (coordFn i1 x * (G x * M₁ x) + G x * N x) := by rw [h0, h1]; ring
    have hP11_i0 : Indep i0 P11 :=
      indep_add (indep_add (indep_add (indep_add (indep_const i0 κ) hM₀_i0) hM₁_i0) hN_i0) (indep_smul κ hG_i0)
    have hP11_i1 : Indep i1 P11 :=
      indep_add (indep_add (indep_add (indep_add (indep_const i1 κ) hM₀_i1) hM₁_i1) hN_i1) (indep_smul κ hG_i1)
    have hP10_i0 : Indep i0 P10 := indep_mul hG_i0 hM₀_i0
    have hP10_i1 : Indep i1 P10 := indep_mul hG_i1 hM₀_i1
    have hP01_i0 : Indep i0 P01 := indep_mul hG_i0 hM₁_i0
    have hP01_i1 : Indep i1 P01 := indep_mul hG_i1 hM₁_i1
    have hP00_i0 : Indep i0 P00 := indep_mul hG_i0 hN_i0
    have hP00_i1 : Indep i1 P00 := indep_mul hG_i1 hN_i1
    have hcoord1_i0 : Indep i0 (coordFn i1) := fun x => by
      simp [coordFn, Function.update_of_ne hi01.symm]
    have hsp0 := split_unique i0 (coordFn i1 * P11 + P10) (coordFn i1 * P01 + P00)
      (indep_add (indep_mul hcoord1_i0 hP11_i0) hP10_i0)
      (indep_add (indep_mul hcoord1_i0 hP01_i0) hP00_i0)
    rw [← hFH'_exp] at hsp0
    have hsp1a := split_unique i1 P11 P10 hP11_i1 hP10_i1
    rw [← hsp0.1] at hsp1a
    have hsp1b := split_unique i1 P01 P00 hP01_i1 hP00_i1
    rw [← hsp0.2] at hsp1b
    have hP11_const : P11 ∈ polySubspace d 0 := by
      rw [← hsp1a.1]
      exact split1_mem_polySubspace_succ i1 (split1_mem_polySubspace_succ i0 hFH'_mem)
    rcases (polySubspace_zero_iff P11).mp hP11_const with ⟨lam, hlam⟩
    have hGM₀_aff : G * M₀ ∈ affineSubspace d := by
      change P10 ∈ affineSubspace d
      rw [← polySubspace_one_eq_affineSubspace, ← hsp1a.2]
      exact split0_mem_polySubspace i1 (split1_mem_polySubspace_succ i0 hFH'_mem)
    have hGM₁_aff : G * M₁ ∈ affineSubspace d := by
      change P01 ∈ affineSubspace d
      rw [← polySubspace_one_eq_affineSubspace, ← hsp1b.1]
      exact split1_mem_polySubspace_succ i1 (split0_mem_polySubspace i0 hFH'_mem)
    let δ : ZMod 2 := lam + κ
    have hN_eq : N = (fun _ => δ) + M₀ + M₁ + κ • G := by
      funext x
      have hx := congrFun hlam x
      change (κ + M₀ x + M₁ x + N x + κ * G x) = lam at hx
      have hadd := congrArg (· + (κ + M₀ x + M₁ x + κ * G x)) hx
      have h2 : (2 : ZMod 2) = 0 := by decide
      have hsim : (κ + M₀ x + M₁ x + N x + κ * G x) + (κ + M₀ x + M₁ x + κ * G x) = N x := by
        have : (κ + M₀ x + M₁ x + N x + κ * G x) + (κ + M₀ x + M₁ x + κ * G x) =
            N x + (2 : ZMod 2) * (κ + M₀ x + M₁ x + κ * G x) := by ring
        rw [this, h2, zero_mul, add_zero]
      rw [hsim] at hadd
      change N x = (lam + κ) + M₀ x + M₁ x + κ * G x
      rw [hadd]; ring
    have hH'_master : H' = κ • F' + (coordFn i0 + 1) * M₀ + (coordFn i1 + 1) * M₁ + (fun _ => δ) := by
      funext x; rw [hH'_eq, hN_eq]
      change κ * (coordFn i0 x * coordFn i1 x) + coordFn i0 x * M₀ x + coordFn i1 x * M₁ x +
        (δ + M₀ x + M₁ x + κ * G x) =
        κ * (coordFn i0 x * coordFn i1 x + G x) + (coordFn i0 x + 1) * M₀ x +
        (coordFn i1 x + 1) * M₁ x + δ
      ring
    have hFH'_master : F' * H' =
        lam • F' + (coordFn i0 + 1) * (G * M₀) + (coordFn i1 + 1) * (G * M₁) := by
      funext x; rw [hH'_master]
      have hsq : F' x * F' x = F' x := z2_mul_self _
      have h0 : F' x * (coordFn i0 x + 1) = (coordFn i0 x + 1) * G x := by
        change (coordFn i0 x * coordFn i1 x + G x) * (coordFn i0 x + 1) = (coordFn i0 x + 1) * G x
        have hm := z2_mul_self (coordFn i0 x); have ha := z2_add_self (coordFn i0 x)
        calc (coordFn i0 x * coordFn i1 x + G x) * (coordFn i0 x + 1)
            = (coordFn i0 x * coordFn i0 x + coordFn i0 x) * coordFn i1 x + (coordFn i0 x + 1) * G x := by ring
          _ = (coordFn i0 x + 1) * G x := by rw [hm, ha, zero_mul, zero_add]
      have h1 : F' x * (coordFn i1 x + 1) = (coordFn i1 x + 1) * G x := by
        change (coordFn i0 x * coordFn i1 x + G x) * (coordFn i1 x + 1) = (coordFn i1 x + 1) * G x
        have hm := z2_mul_self (coordFn i1 x); have ha := z2_add_self (coordFn i1 x)
        calc (coordFn i0 x * coordFn i1 x + G x) * (coordFn i1 x + 1)
            = coordFn i0 x * (coordFn i1 x * coordFn i1 x + coordFn i1 x) + (coordFn i1 x + 1) * G x := by ring
          _ = (coordFn i1 x + 1) * G x := by rw [hm, ha, mul_zero, zero_add]
      have hlam_eq : κ + δ = lam := by
        dsimp only [δ]; have h2 : (2 : ZMod 2) = 0 := by decide
        have : κ + (lam + κ) = lam + (2 : ZMod 2) * κ := by ring
        rw [this, h2, zero_mul, add_zero]
      change F' x * (κ * F' x + (coordFn i0 x + 1) * M₀ x + (coordFn i1 x + 1) * M₁ x + δ) =
        lam * F' x + (coordFn i0 x + 1) * (G x * M₀ x) + (coordFn i1 x + 1) * (G x * M₁ x)
      calc F' x * (κ * F' x + (coordFn i0 x + 1) * M₀ x + (coordFn i1 x + 1) * M₁ x + δ)
          = κ * (F' x * F' x) + δ * F' x + (F' x * (coordFn i0 x + 1)) * M₀ x +
            (F' x * (coordFn i1 x + 1)) * M₁ x := by ring
        _ = (κ + δ) * F' x + (coordFn i0 x + 1) * (G x * M₀ x) +
            (coordFn i1 x + 1) * (G x * M₁ x) := by rw [hsq, h0, h1]; ring
        _ = lam * F' x + (coordFn i0 x + 1) * (G x * M₀ x) +
            (coordFn i1 x + 1) * (G x * M₁ x) := by rw [hlam_eq]
    have hpull_rk2 : ∀ (a' b' : F2Fun d), a' ∈ affineSubspace d → b' ∈ affineSubspace d →
        F' * H' = a' * b' →
        (∃ a b : F2Fun d, a ∈ affineSubspace d ∧ b ∈ affineSubspace d ∧ F * H = a * b) := by
      intro a' b' ha' hb' heq
      refine ⟨fun x => a' (ψ x), fun x => b' (ψ x),
        comp_mem_affineSubspace_of_affine ψ hψ_aff ha',
        comp_mem_affineSubspace_of_affine ψ hψ_aff hb', ?_⟩
      funext x
      have h1 := congrFun heq (ψ x)
      have hFψ : F' (ψ x) = F x := by have := congrFun hFφ (ψ x); rw [hφψ x] at this; exact this.symm
      have hHψ : H' (ψ x) = H x := by simp [H', hφψ x]
      change F x * H x = a' (ψ x) * b' (ψ x); rw [← hFψ, ← hHψ]; exact h1
    have hpull_lin : ∀ (α β c : ZMod 2), F' * H' = α • F' + β • H' + c • (1 : F2Fun d) →
        (∃ α β c : ZMod 2, F * H = α • F + β • H + c • (1 : F2Fun d)) := by
      intro α β c heq
      refine ⟨α, β, c, ?_⟩
      funext x
      have h1 := congrFun heq (ψ x)
      have hFψ : F' (ψ x) = F x := by have := congrFun hFφ (ψ x); rw [hφψ x] at this; exact this.symm
      have hHψ : H' (ψ x) = H x := by simp [H', hφψ x]
      change F x * H x = α * F x + β * H x + c * 1; rw [← hFψ, ← hHψ]; exact h1
    have hdone_gamma : ∀ γ : ZMod 2, G * M₀ = γ • M₀ → G * M₁ = γ • M₁ →
        (∃ α β c : ZMod 2, F * H = α • F + β • H + c • (1 : F2Fun d)) := fun γ h0 h1 => by
      rcases z2_eq_0_or_1 γ with rfl | rfl
      · apply hpull_lin lam 0 0; rw [hFH'_master, h0, h1]; funext x; simp
      · apply hpull_lin δ 1 δ
        funext x
        have hfhx := congrFun hFH'_master x; have hhx := congrFun hH'_master x
        have h0x := congrFun h0 x; have h1x := congrFun h1 x
        simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply] at hfhx hhx h0x h1x ⊢
        rw [hfhx, hhx, h0x, h1x]; dsimp only [δ]
        have h2 : (2 : ZMod 2) = 0 := by decide
        have h1' : (lam + κ) + κ = lam := by
          have : (lam + κ) + κ = lam + (2 : ZMod 2) * κ := by ring
          rw [this, h2, zero_mul, add_zero]
        have h2' : (lam + κ) + (lam + κ) = 0 := z2_add_self _
        calc lam * F' x + (coordFn i0 x + 1) * (1 * M₀ x) + (coordFn i1 x + 1) * (1 * M₁ x)
            = ((lam + κ) + κ) * F' x + (coordFn i0 x + 1) * M₀ x + (coordFn i1 x + 1) * M₁ x +
              ((lam + κ) + (lam + κ)) := by rw [h1', h2']; ring
          _ = (lam + κ) * F' x +
              1 * (κ * F' x + (coordFn i0 x + 1) * M₀ x + (coordFn i1 x + 1) * M₁ x + (lam + κ)) +
              (lam + κ) * 1 := by ring
    by_cases hG0 : G ∈ polySubspace d 0
    · rcases (polySubspace_zero_iff G).mp hG0 with ⟨γ, hγ⟩
      right; exact hdone_gamma γ (by rw [hγ]; rfl) (by rw [hγ]; rfl)
    · by_cases hGaff : G ∈ affineSubspace d
      · obtain ⟨c0, hc0⟩ := affine_mul_mem_affine G M₀ hGaff hG0 hM₀_aff hGM₀_aff
        obtain ⟨c1, hc1⟩ := affine_mul_mem_affine G M₁ hGaff hG0 hM₁_aff hGM₁_aff
        have h1_aff : (1 : F2Fun d) ∈ affineSubspace d := one_mem_affineSubspace d
        have hx0_aff : coordFn i0 ∈ affineSubspace d := coord_mem_affineSubspace d i0
        have hx1_aff : coordFn i1 ∈ affineSubspace d := coord_mem_affineSubspace d i1
        rcases z2_eq_0_or_1 lam with rfl | rfl
        · left
          refine hpull_rk2 (c0 • (coordFn i0 + 1) + c1 • (coordFn i1 + 1)) G
            (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _ hx0_aff h1_aff))
                                 (Submodule.smul_mem _ _ (Submodule.add_mem _ hx1_aff h1_aff)))
            hGaff ?_
          rw [hFH'_master, hc0, hc1]; funext x; simp; ring
        · rcases z2_eq_0_or_1 c0 with rfl | rfl <;> rcases z2_eq_0_or_1 c1 with rfl | rfl
          · right; apply hpull_lin 1 0 0; rw [hFH'_master, hc0, hc1]; funext x; simp
          · left
            refine hpull_rk2 (coordFn i1) (coordFn i0 + G) hx1_aff
              (Submodule.add_mem _ hx0_aff hGaff) ?_
            rw [hFH'_master, hc0, hc1]; funext x
            change 1 * (coordFn i0 x * coordFn i1 x + G x) +
              (coordFn i0 x + 1) * (0 * G x) + (coordFn i1 x + 1) * (1 * G x) =
              coordFn i1 x * (coordFn i0 x + G x)
            have h2 : (2 : ZMod 2) = 0 := by decide
            have : 1 * (coordFn i0 x * coordFn i1 x + G x) + (coordFn i0 x + 1) * (0 * G x) +
                (coordFn i1 x + 1) * (1 * G x) =
                coordFn i1 x * (coordFn i0 x + G x) + (2 : ZMod 2) * G x := by ring
            rw [this, h2, zero_mul, add_zero]
          · left
            refine hpull_rk2 (coordFn i0) (coordFn i1 + G) hx0_aff
              (Submodule.add_mem _ hx1_aff hGaff) ?_
            rw [hFH'_master, hc0, hc1]; funext x
            change 1 * (coordFn i0 x * coordFn i1 x + G x) +
              (coordFn i0 x + 1) * (1 * G x) + (coordFn i1 x + 1) * (0 * G x) =
              coordFn i0 x * (coordFn i1 x + G x)
            have h2 : (2 : ZMod 2) = 0 := by decide
            have : 1 * (coordFn i0 x * coordFn i1 x + G x) + (coordFn i0 x + 1) * (1 * G x) +
                (coordFn i1 x + 1) * (0 * G x) =
                coordFn i0 x * (coordFn i1 x + G x) + (2 : ZMod 2) * G x := by ring
            rw [this, h2, zero_mul, add_zero]
          · left
            refine hpull_rk2 (coordFn i0 + G) (coordFn i1 + G)
              (Submodule.add_mem _ hx0_aff hGaff) (Submodule.add_mem _ hx1_aff hGaff) ?_
            rw [hFH'_master, hc0, hc1]; funext x
            change 1 * (coordFn i0 x * coordFn i1 x + G x) +
              (coordFn i0 x + 1) * (1 * G x) + (coordFn i1 x + 1) * (1 * G x) =
              (coordFn i0 x + G x) * (coordFn i1 x + G x)
            have h2 : (2 : ZMod 2) = 0 := by decide
            have hGsq : G x * G x = G x := z2_mul_self _
            calc 1 * (coordFn i0 x * coordFn i1 x + G x) + (coordFn i0 x + 1) * (1 * G x) +
                (coordFn i1 x + 1) * (1 * G x)
              = coordFn i0 x * coordFn i1 x + coordFn i0 x * G x + coordFn i1 x * G x + G x +
                (2 : ZMod 2) * G x := by ring
              _ = coordFn i0 x * coordFn i1 x + coordFn i0 x * G x + coordFn i1 x * G x + G x * G x := by
                rw [h2, zero_mul, add_zero, hGsq]
              _ = (coordFn i0 x + G x) * (coordFn i1 x + G x) := by ring
      · right
        by_cases hM0z : M₀ = 0
        · by_cases hM1z : M₁ = 0
          · exact hdone_gamma 0 (by simp [hM0z]) (by simp [hM1z])
          · obtain ⟨γ₁, _, _, _, hGM1⟩ := quad_mul_affine_mem_affine G M₁ hG_mem hGaff hM₁_aff hM1z hGM₁_aff
            exact hdone_gamma γ₁ (by simp [hM0z]) hGM1
        · obtain ⟨γ₀, A₀, hA₀_aff, hG_fac, hGM0⟩ :=
            quad_mul_affine_mem_affine G M₀ hG_mem hGaff hM₀_aff hM0z hGM₀_aff
          by_cases hM1z : M₁ = 0
          · exact hdone_gamma γ₀ hGM0 (by simp [hM1z])
          · obtain ⟨γ₁, _, _, _, hGM1⟩ :=
              quad_mul_affine_mem_affine G M₁ hG_mem hGaff hM₁_aff hM1z hGM₁_aff
            have hUV_na : (M₀ + 1) * A₀ ∉ affineSubspace d := fun haff => by
              have hG_a : G ∈ affineSubspace d := by
                rw [hG_fac]
                exact Submodule.add_mem _ haff
                  (by rw [← polySubspace_one_eq_affineSubspace]
                      exact polySubspace_mono (by decide) ((polySubspace_zero_iff _).mpr ⟨γ₀, rfl⟩))
              exact hGaff hG_a
            have hUVW_eq : (M₀ + 1) * A₀ * M₁ = (γ₁ + γ₀) • M₁ := by
              funext x
              have h1 := congrFun hGM1 x
              rw [hG_fac] at h1
              change ((M₀ x + 1) * A₀ x + γ₀) * M₁ x = γ₁ * M₁ x at h1
              have hadd := congrArg (· + γ₀ * M₁ x) h1
              have h2 : (2 : ZMod 2) = 0 := by decide
              have hsim : ((M₀ x + 1) * A₀ x + γ₀) * M₁ x + γ₀ * M₁ x =
                  (M₀ x + 1) * A₀ x * M₁ x := by
                have : ((M₀ x + 1) * A₀ x + γ₀) * M₁ x + γ₀ * M₁ x =
                    (M₀ x + 1) * A₀ x * M₁ x + (2 : ZMod 2) * (γ₀ * M₁ x) := by ring
                rw [this, h2, zero_mul, add_zero]
              rw [hsim] at hadd
              change (M₀ x + 1) * A₀ x * M₁ x = (γ₁ + γ₀) * M₁ x
              rw [hadd]; ring
            have hUVW_aff : (M₀ + 1) * A₀ * M₁ ∈ affineSubspace d := by
              rw [hUVW_eq]; exact Submodule.smul_mem _ _ hM₁_aff
            have hUVW_zero := triple_affine_mem_affine_eq_zero (M₀ + 1) A₀ M₁
              (Submodule.add_mem _ hM₀_aff (one_mem_affineSubspace d)) hA₀_aff hM₁_aff
              hUV_na hUVW_aff
            rw [hUVW_eq] at hUVW_zero
            have hγeq : γ₀ = γ₁ := by
              by_contra hne
              have hsum1 : γ₁ + γ₀ = 1 := by
                rcases z2_eq_0_or_1 γ₀ with rfl | rfl <;> rcases z2_eq_0_or_1 γ₁ with rfl | rfl
                · exact False.elim (hne rfl)
                · decide
                · decide
                · exact False.elim (hne rfl)
              rw [hsum1, one_smul] at hUVW_zero
              exact hM1z hUVW_zero
            rw [← hγeq] at hGM1
            exact hdone_gamma γ₀ hGM0 hGM1

/-! ### 1.3 Parallelogram Functional, Symplectic `altMat`, & Rank-2 Type-F Factorization -/

def basisVec {d : ℕ} (i : Fin d) : Fin d → Bool :=
  fun k => decide (k = i)

def basisVec2 {d : ℕ} (i j : Fin d) : Fin d → Bool :=
  fun k => xor (decide (k = i)) (decide (k = j))

def parallelogramFunctional {d : ℕ} (i j : Fin d) : F2Fun d →ₗ[ZMod 2] ZMod 2 where
  toFun := fun f => f (fun _ => false) + f (basisVec i) + f (basisVec j) + f (basisVec2 i j)
  map_add' := fun f g => by simp only [Pi.add_apply]; ring
  map_smul' := fun r f => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem parallelogramFunctional_eq_zero_of_affine {d : ℕ} (i j : Fin d) {f : F2Fun d}
    (hf : f ∈ affineSubspace d) :
    parallelogramFunctional i j f = 0 := by
  refine Submodule.span_induction (p := fun u _ => parallelogramFunctional i j u = 0) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨idx, rfl⟩
    refine Fin.cases ?_ ?_ idx
    · change (1 : ZMod 2) + 1 + 1 + 1 = 0; decide
    · intro k
      change boolToZ2 false + boolToZ2 (decide (k = i)) + boolToZ2 (decide (k = j)) +
        boolToZ2 (xor (decide (k = i)) (decide (k = j))) = 0
      cases decide (k = i) <;> cases decide (k = j) <;> decide
  · exact map_zero _
  · intro u v _ _ hu hv; rw [map_add, hu, hv, add_zero]
  · intro r u _ hu; rw [map_smul, hu, smul_zero]

private theorem affine_eval_on_basis {d : ℕ} {a : F2Fun d} (ha : a ∈ affineSubspace d)
    (i j : Fin d) :
    a (basisVec2 i j) = a (fun _ => false) + a (basisVec i) + a (basisVec j) := by
  have h := parallelogramFunctional_eq_zero_of_affine i j ha
  change a (fun _ => false) + a (basisVec i) + a (basisVec j) + a (basisVec2 i j) = 0 at h
  have hadd := congrArg (· + a (basisVec2 i j)) h
  simpa [add_assoc, z2_add_self] using hadd.symm

theorem parallelogramFunctional_aff_mul_aff {d : ℕ} (i j : Fin d) {a b : F2Fun d}
    (ha : a ∈ affineSubspace d) (hb : b ∈ affineSubspace d) :
    parallelogramFunctional i j (a * b) =
      (a (basisVec i) + a (fun _ => false)) * (b (basisVec j) + b (fun _ => false)) +
      (a (basisVec j) + a (fun _ => false)) * (b (basisVec i) + b (fun _ => false)) := by
  change a (fun _ => false) * b (fun _ => false) + a (basisVec i) * b (basisVec i) +
    a (basisVec j) * b (basisVec j) + a (basisVec2 i j) * b (basisVec2 i j) = _
  rw [affine_eval_on_basis ha i j, affine_eval_on_basis hb i j]
  have h2 : (2 : ZMod 2) = 0 := by decide
  have heq : a (fun _ => false) * b (fun _ => false) + a (basisVec i) * b (basisVec i) +
      a (basisVec j) * b (basisVec j) +
      (a (fun _ => false) + a (basisVec i) + a (basisVec j)) *
        (b (fun _ => false) + b (basisVec i) + b (basisVec j)) =
      (a (basisVec i) + a (fun _ => false)) * (b (basisVec j) + b (fun _ => false)) +
      (a (basisVec j) + a (fun _ => false)) * (b (basisVec i) + b (fun _ => false)) +
      (2 : ZMod 2) * (a (basisVec i) * b (basisVec i) + a (basisVec j) * b (basisVec j)) := by ring
  rw [heq, h2, zero_mul, add_zero]

theorem parallelogramFunctional_monomialPair {d : ℕ} {p q : Fin d} (hpq : p ≠ q)
    (a b : Fin d) :
    parallelogramFunctional a b (monomialEvalZ2 ({p, q} : Finset (Fin d))) =
      if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then 1 else 0 := by
  simp only [parallelogramFunctional, LinearMap.coe_mk, AddHom.coe_mk,
    monomialEvalZ2_pair hpq, basisVec, basisVec2]
  by_cases hpa : p = a <;> by_cases hqa : q = a <;> by_cases hpb : p = b <;> by_cases hqb : q = b
  all_goals
    try subst hpa
    try subst hqa
    try subst hpb
    try subst hqb
    try exact absurd rfl hpq
  all_goals
    simp_all [Ne.symm, boolToZ2]

def altMat {d : ℕ} (f : F2Fun d) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  Matrix.of fun i j => parallelogramFunctional i j f

def colSpace {d : ℕ} (M : Matrix (Fin d) (Fin d) (ZMod 2)) : Submodule (ZMod 2) (Fin d → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun j : Fin d => fun i : Fin d => M i j)

def HasAltRankLe {d : ℕ} (k : ℕ) (M : Matrix (Fin d) (Fin d) (ZMod 2)) : Prop :=
  Module.finrank (ZMod 2) (colSpace M) ≤ k

theorem altMat_add {d : ℕ} (f g : F2Fun d) :
    altMat (f + g) = altMat f + altMat g := by
  ext i j; simp [altMat]

theorem altMat_smul {d : ℕ} (c : ZMod 2) (f : F2Fun d) :
    altMat (c • f) = c • altMat f := by
  ext i j; simp [altMat]

theorem altMat_eq_zero_of_affine {d : ℕ} {a : F2Fun d} (ha : a ∈ affineSubspace d) :
    altMat a = 0 := by
  ext i j; exact parallelogramFunctional_eq_zero_of_affine i j ha

theorem altMat_symm {d : ℕ} (f : F2Fun d) (i j : Fin d) :
    altMat f i j = altMat f j i := by
  simp only [altMat, Matrix.of_apply, parallelogramFunctional, LinearMap.coe_mk, AddHom.coe_mk]
  have hbv : basisVec2 i j = basisVec2 j i := by funext k; simp [basisVec2, Bool.xor_comm]
  rw [hbv]; ring

theorem altMat_diag {d : ℕ} (f : F2Fun d) (i : Fin d) :
    altMat f i i = 0 := by
  simp only [altMat, Matrix.of_apply, parallelogramFunctional, LinearMap.coe_mk, AddHom.coe_mk]
  have hbv : basisVec2 i i = fun _ => false := by funext k; simp [basisVec2]
  rw [hbv]
  have h2 : (2 : ZMod 2) = 0 := by decide
  have : f (fun _ => false) + f (basisVec i) + f (basisVec i) + f (fun _ => false) =
      (2 : ZMod 2) * (f (fun _ => false) + f (basisVec i)) := by ring
  rw [this, h2, zero_mul]

theorem mem_affineSubspace_of_altMat_eq_zero {d : ℕ} {f : F2Fun d}
    (hf : f ∈ polySubspace d 2) (halt : altMat f = 0) :
    f ∈ affineSubspace d := by
  rw [← polySubspace_one_eq_affineSubspace, mem_polySubspace_iff_f2Degree_le, f2Degree_le_iff]
  intro S hne
  have hle2 : S.card ≤ 2 := f2Degree_le_iff.mp ((mem_polySubspace_iff_f2Degree_le f).mp hf) S hne
  by_contra hgt1
  have h2 : S.card = 2 := by omega
  rcases Finset.card_eq_two.mp h2 with ⟨i, j, hij, rfl⟩
  have hcube : f2Cube ({i, j} : Finset (Fin d)) =
      {fun _ => false, basisVec i, basisVec j, basisVec2 i j} := by
    ext x
    simp only [f2Cube, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx
      cases hi : x i <;> cases hj : x j
      · left; funext k; by_cases hki : k = i
        · subst hki; exact hi
        · by_cases hkj : k = j
          · subst hkj; exact hj
          · exact hx k (by simp [hki, hkj])
      · right; right; left; funext k; by_cases hki : k = i
        · subst hki; simp [basisVec, hi, hij]
        · by_cases hkj : k = j
          · subst hkj; simp [basisVec, hj]
          · simp [basisVec, hkj, hx k (by simp [hki, hkj])]
      · right; left; funext k; by_cases hki : k = i
        · subst hki; simp [basisVec, hi]
        · by_cases hkj : k = j
          · subst hkj; simp [basisVec, hj, hij.symm]
          · simp [basisVec, hki, hx k (by simp [hki, hkj])]
      · right; right; right; funext k; by_cases hki : k = i
        · subst hki; simp [basisVec2, hi, hij]
        · by_cases hkj : k = j
          · subst hkj; simp [basisVec2, hj, hij.symm]
          · simp [basisVec2, hki, hkj, hx k (by simp [hki, hkj])]
    · rintro (rfl | rfl | rfl | rfl) k hk
      · rfl
      · simp only [not_or] at hk; simp [basisVec, hk.1]
      · simp only [not_or] at hk; simp [basisVec, hk.2]
      · simp only [not_or] at hk; simp [basisVec2, hk.1, hk.2]
  have h01 : (fun _ : Fin d => false) ≠ basisVec i := fun h => by
    have := congrFun h i; simp [basisVec] at this
  have h02 : (fun _ : Fin d => false) ≠ basisVec j := fun h => by
    have := congrFun h j; simp [basisVec] at this
  have h03 : (fun _ : Fin d => false) ≠ basisVec2 i j := fun h => by
    have := congrFun h i; simp [basisVec2, hij] at this
  have h12 : basisVec i ≠ basisVec j := fun h => by
    have := congrFun h i; simp [basisVec, hij] at this
  have h13 : basisVec i ≠ basisVec2 i j := fun h => by
    have := congrFun h j; simp [basisVec, basisVec2, hij.symm] at this
  have h23 : basisVec j ≠ basisVec2 i j := fun h => by
    have := congrFun h i; simp [basisVec, basisVec2, hij] at this
  have hcoeff : f2MonomialCoeff (f2ToBool f) {i, j} = altMat f i j := by
    rw [← anfCoeffAt_boolFunToZ2, boolFunToZ2_f2ToBool]
    change ∑ x ∈ f2Cube ({i, j} : Finset (Fin d)), f x = _
    rw [hcube, Finset.sum_insert (by simp [h01, h02, h03]),
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    simp only [altMat, Matrix.of_apply, parallelogramFunctional, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  rw [hcoeff, halt] at hne
  exact hne rfl

theorem finrank_span_range_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {m : ℕ} (v : Fin m → V) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) ≤ m := by
  let ψ : (Fin m → ZMod 2) →ₗ[ZMod 2] V :=
    { toFun := fun c => ∑ i : Fin m, c i • v i
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.smul_sum, smul_smul] }
  have hrange : LinearMap.range ψ = Submodule.span (ZMod 2) (Set.range v) := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      show ∑ i : Fin m, c i • v i ∈ Submodule.span (ZMod 2) (Set.range v)
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, by simp [ψ]⟩
  rw [← hrange]
  calc Module.finrank (ZMod 2) (LinearMap.range ψ)
      ≤ Module.finrank (ZMod 2) (Fin m → ZMod 2) := LinearMap.finrank_range_le ψ
    _ = m := by simp

theorem affineSubspace_finrank_le (n : ℕ) :
    Module.finrank (ZMod 2) (affineSubspace n) ≤ n + 1 :=
  finrank_span_range_le (affineBasis n)

theorem colSpace_add_le {d : ℕ} (M N : Matrix (Fin d) (Fin d) (ZMod 2)) :
    colSpace (M + N) ≤ colSpace M ⊔ colSpace N := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  have hcol : (fun i : Fin d => (M + N) i j) = (fun i => M i j) + (fun i => N i j) := rfl
  dsimp only; rw [SetLike.mem_coe, hcol]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self j)))
    (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self j)))

theorem hasAltRankLe_add {d k₁ k₂ : ℕ} {M N : Matrix (Fin d) (Fin d) (ZMod 2)}
    (h1 : HasAltRankLe k₁ M) (h2 : HasAltRankLe k₂ N) :
    HasAltRankLe (k₁ + k₂) (M + N) := by
  unfold HasAltRankLe at h1 h2 ⊢
  have hle := Submodule.finrank_mono (colSpace_add_le M N)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (colSpace M) (colSpace N)
  omega

theorem colSpace_altMat_aff_mul_aff {d : ℕ} {a b : F2Fun d}
    (ha : a ∈ affineSubspace d) (hb : b ∈ affineSubspace d) :
    colSpace (altMat (a * b)) ≤
      Submodule.span (ZMod 2)
        ({fun i => a (basisVec i) + a (fun _ => false),
          fun i => b (basisVec i) + b (fun _ => false)} : Set (Fin d → ZMod 2)) := by
  set va : Fin d → ZMod 2 := fun i => a (basisVec i) + a (fun _ => false)
  set vb : Fin d → ZMod 2 := fun i => b (basisVec i) + b (fun _ => false)
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  have hcol : (fun i : Fin d => altMat (a * b) i j) = vb j • va + va j • vb := by
    funext i
    simp only [altMat, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, va, vb,
      parallelogramFunctional_aff_mul_aff i j ha hb]
    ring
  dsimp only; rw [SetLike.mem_coe, hcol]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem hasAltRankLe_aff_mul_aff {d : ℕ} {a b : F2Fun d}
    (ha : a ∈ affineSubspace d) (hb : b ∈ affineSubspace d) :
    HasAltRankLe 2 (altMat (a * b)) := by
  unfold HasAltRankLe
  have hle := Submodule.finrank_mono (colSpace_altMat_aff_mul_aff ha hb)
  set va : Fin d → ZMod 2 := fun i => a (basisVec i) + a (fun _ => false)
  set vb : Fin d → ZMod 2 := fun i => b (basisVec i) + b (fun _ => false)
  have h2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({va, vb} : Set (Fin d → ZMod 2))) ≤ 2 := by
    have hrange : ({va, vb} : Set (Fin d → ZMod 2)) = Set.range ![va, vb] := by ext v; simp; tauto
    rw [hrange]; exact finrank_span_range_le ![va, vb]
  exact hle.trans h2

theorem finrank_colSpace_ge_of_submatrix_det_ne_zero {d : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin d) (Fin d) (ZMod 2)) (r c : ι → Fin d)
    (hdet : (M.submatrix r c).det ≠ 0) :
    Fintype.card ι ≤ Module.finrank (ZMod 2) (colSpace M) := by
  let cols : ι → Fin d → ZMod 2 := fun j i => M i (c j)
  have hli : LinearIndependent (ZMod 2) cols := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have hmul : (M.submatrix r c) *ᵥ α = 0 := by
      funext u
      have hu := congrFun hα (r u)
      simpa [Matrix.mulVec, dotProduct, cols, Matrix.submatrix_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm] using hu
    have hisUnit : IsUnit (M.submatrix r c).det := isUnit_iff_ne_zero.mpr hdet
    have hinv : (M.submatrix r c)⁻¹ *ᵥ ((M.submatrix r c) *ᵥ α) = α := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hisUnit, Matrix.one_mulVec]
    rw [hmul, Matrix.mulVec_zero] at hinv
    intro i; exact congrFun hinv.symm i
  have hspan_le : Submodule.span (ZMod 2) (Set.range cols) ≤ colSpace M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨c j, rfl⟩
  have hcard : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range cols)) = Fintype.card ι :=
    finrank_span_eq_card hli
  rw [← hcard]
  exact Submodule.finrank_mono hspan_le

theorem dotProduct_eq_zero_of_mem_colSpace_altMat {d : ℕ} (f : F2Fun d)
    {v w : Fin d → ZMod 2} (hv : v ∈ colSpace (altMat f)) (hw : altMat f *ᵥ w = 0) :
    dotProduct v w = 0 := by
  refine Submodule.span_induction (p := fun u _ => dotProduct u w = 0) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨j, rfl⟩
    have hj := congrFun hw j
    simpa [dotProduct, Matrix.mulVec, altMat_symm f] using hj
  · simp [dotProduct]
  · intro u₁ u₂ _ _ h1 h2; rw [add_dotProduct, h1, h2, add_zero]
  · intro r u _ hu; rw [smul_dotProduct, hu, smul_zero]

theorem colSpace_le_of_add_eq_rk4 {d : ℕ} {M N₁ N₂ : Matrix (Fin d) (Fin d) (ZMod 2)}
    (heq : M = N₁ + N₂) (hM : 4 ≤ Module.finrank (ZMod 2) (colSpace M))
    (h1 : HasAltRankLe 2 N₁) (h2 : HasAltRankLe 2 N₂) :
    colSpace N₂ ≤ colSpace M := by
  have hle : colSpace M ≤ colSpace N₁ ⊔ colSpace N₂ := by
    rw [heq]; exact colSpace_add_le N₁ N₂
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (colSpace N₁) (colSpace N₂)
  unfold HasAltRankLe at h1 h2
  have hEq : colSpace M = colSpace N₁ ⊔ colSpace N₂ :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  rw [hEq]; exact le_sup_right

theorem mem_colSpace_and_ne_zero_of_eq_sum_two_prods {d : ℕ} {f : F2Fun d}
    {m a b c : Fin d → ZMod 2}
    (heq : altMat f = altMat (linForm m * linForm a + linForm b * linForm c))
    (hM : 4 ≤ Module.finrank (ZMod 2) (colSpace (altMat f))) :
    m ≠ 0 ∧ m ∈ colSpace (altMat f) := by
  have hlinVec : ∀ (w : Fin d → ZMod 2),
      (fun i => linForm w (basisVec i) + linForm w (fun _ => false)) = w := by
    intro w; funext i
    simp only [linForm, basisVec, boolToZ2]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hle1 : colSpace (altMat (linForm m * linForm a)) ≤ Submodule.span (ZMod 2) ({m, a} : Set _) := by
    simpa [hlinVec] using colSpace_altMat_aff_mul_aff
      (linForm_mem_affineSubspace m) (linForm_mem_affineSubspace a)
  have hle2 : colSpace (altMat (linForm b * linForm c)) ≤ Submodule.span (ZMod 2) ({b, c} : Set _) := by
    simpa [hlinVec] using colSpace_altMat_aff_mul_aff
      (linForm_mem_affineSubspace b) (linForm_mem_affineSubspace c)
  have hle : colSpace (altMat f) ≤ Submodule.span (ZMod 2) ({m, a, b, c} : Set _) := by
    rw [heq, altMat_add]
    refine (colSpace_add_le _ _).trans (sup_le ?_ ?_)
    · exact hle1.trans (Submodule.span_mono (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto))
    · exact hle2.trans (Submodule.span_mono (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto))
  have h4 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({m, a, b, c} : Set _)) ≤ 4 := by
    have hrange : ({m, a, b, c} : Set (Fin d → ZMod 2)) = Set.range ![m, a, b, c] := by ext v; simp; tauto
    rw [hrange]; exact finrank_span_range_le ![m, a, b, c]
  have hEq : colSpace (altMat f) = Submodule.span (ZMod 2) ({m, a, b, c} : Set _) :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  refine ⟨?_, ?_⟩
  · intro hm0
    have h3 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({m, a, b, c} : Set _)) ≤ 3 := by
      have hsub : Submodule.span (ZMod 2) ({m, a, b, c} : Set _) ≤
          Submodule.span (ZMod 2) ({a, b, c} : Set _) := by
        apply Submodule.span_le.mpr
        rintro x (rfl | rfl | rfl | rfl)
        · rw [hm0]; exact Submodule.zero_mem _
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
      have hrange3 : ({a, b, c} : Set (Fin d → ZMod 2)) = Set.range ![a, b, c] := by ext v; simp; tauto
      exact (Submodule.finrank_mono hsub).trans (by rw [hrange3]; exact finrank_span_range_le ![a, b, c])
    rw [hEq] at hM; omega
  · rw [hEq]; exact Submodule.subset_span (by simp)

/-- If `f ∈ polySubspace d 2` is annihilated by a nonconstant affine function `L`, then
`f = (L + 1) * a` for some `a ∈ affineSubspace d` (so `f` has symplectic rank `≤ 2`). -/
theorem rank2_of_mul_nonconst_affine_eq_zero {d : ℕ} {f L : F2Fun d}
    (hf : f ∈ polySubspace d 2) (hL : L ∈ affineSubspace d) (hLnc : L ∉ polySubspace d 0)
    (h0 : f * L = 0) :
    ∃ a : F2Fun d, a ∈ affineSubspace d ∧ f = (L + 1) * a := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact False.elim (hLnc ((polySubspace_zero_iff L).mpr ⟨L Fin.elim0, funext fun x => by
      congr 1; funext i; exact Fin.elim0 i⟩))
  let i0 : Fin d := ⟨0, hd⟩
  obtain ⟨φ, ψ, hφψ, _, hφ_aff, hψ_aff, _, hLφ⟩ :=
    straighten_affine_from i0 L hL hLnc (fun k hk => absurd hk (Nat.not_lt_zero k.val))
  let f' : F2Fun d := fun x => f (φ x)
  have hf' : f' ∈ polySubspace d 2 := comp_mem_polySubspace_of_affine φ hφ_aff hf
  have hprod0 : coordFn i0 * f' = 0 := by
    funext x
    have hfx := congrFun h0 (φ x)
    change coordFn i0 x * f (φ x) = 0
    rw [← congrFun hLφ x, mul_comm]; exact hfx
  have hf'_sp : f' = coordFn i0 * split1 i0 f' + split0 i0 f' :=
    eq_coord_mul_split1_add_split0 i0 f'
  have hsum0 : split1 i0 f' + split0 i0 f' = 0 := by
    have hmul : coordFn i0 * (split1 i0 f' + split0 i0 f') + 0 = 0 := by
      calc coordFn i0 * (split1 i0 f' + split0 i0 f') + 0
          = (coordFn i0 * coordFn i0) * split1 i0 f' + coordFn i0 * split0 i0 f' := by
              rw [f2fun_mul_self]; ring
        _ = coordFn i0 * (coordFn i0 * split1 i0 f' + split0 i0 f') := by ring
        _ = coordFn i0 * f' := by rw [← hf'_sp]
        _ = 0 := hprod0
    have hsp := (split_unique i0 (split1 i0 f' + split0 i0 f') 0
      (indep_add (indep_split1 i0 f') (indep_split0 i0 f')) (indep_const i0 0)).1
    rw [hmul] at hsp
    have hz : split1 i0 (0 : F2Fun d) = 0 := by funext x; simp [split1]
    rw [hz] at hsp; exact hsp.symm
  have hs0_eq : split0 i0 f' = split1 i0 f' := by
    funext x; exact (z2_eq_of_add_zero (congrFun hsum0 x)).symm
  have hf'_fac : f' = (coordFn i0 + 1) * split1 i0 f' := by
    calc f' = coordFn i0 * split1 i0 f' + split0 i0 f' := hf'_sp
      _ = coordFn i0 * split1 i0 f' + split1 i0 f' := by rw [hs0_eq]
      _ = (coordFn i0 + 1) * split1 i0 f' := by ring
  have hs1_aff : split1 i0 f' ∈ affineSubspace d := by
    rw [← polySubspace_one_eq_affineSubspace]; exact split1_mem_polySubspace_succ i0 hf'
  refine ⟨fun x => split1 i0 f' (ψ x), comp_mem_affineSubspace_of_affine ψ hψ_aff hs1_aff, ?_⟩
  funext x
  have h1 := congrFun hf'_fac (ψ x)
  have hLψ : coordFn i0 (ψ x) = L x := by
    have := congrFun hLφ (ψ x); rw [hφψ x] at this; exact this.symm
  have hfψ : f' (ψ x) = f x := by simp [f', hφψ x]
  change f x = (L x + 1) * split1 i0 f' (ψ x)
  rw [← hfψ, ← hLψ]; exact h1

/-- **Universal Rank-2 Type-F Hyperplane Factorization (`typeF_rank2_hyperplane_deg2`):**
If `f ∈ polySubspace d 2` satisfies `f * (y₀ + 1) = 0` where `altMat y₀ = altMat (linForm α * linForm β)`
(rank 2, so `linForm α * linForm β ∉ affineSubspace d`), then EITHER `f` is a rank-`≤ 2` product
of affine functions or equals `y₀`, OR `y₀ + 1 = (linForm α + ca) * (linForm β + cb)` for some
`ca, cb : ZMod 2` (forcing `y₀ = 1` on both hyperplanes `α · x = ca` and `β · x = cb`)! -/
theorem typeF_rank2_hyperplane_deg2 {d : ℕ} {f y₀ : F2Fun d}
    {α β : Fin d → ZMod 2}
    (hf : f ∈ polySubspace d 2) (hy₀ : y₀ ∈ polySubspace d 2)
    (hαβ : linForm α * linForm β ∉ affineSubspace d)
    (halt : altMat y₀ = altMat (linForm α * linForm β))
    (h0 : f * (y₀ + 1) = 0) :
    (∃ a b : F2Fun d, a ∈ affineSubspace d ∧ b ∈ affineSubspace d ∧ f = a * b) ∨
    f = y₀ ∨
    (∃ ca cb : ZMod 2, y₀ + 1 = (linForm α + constFun ca) * (linForm β + constFun cb)) := by
  have hdiff_aff : y₀ + 1 + linForm α * linForm β ∈ affineSubspace d := by
    have hmem : y₀ + 1 + linForm α * linForm β ∈ polySubspace d 2 := by
      have h1 : (1 : F2Fun d) ∈ polySubspace d 2 := affineSubspace_le_polySubspace (by decide) (one_mem_affineSubspace d)
      have hα1 : linForm α ∈ polySubspace d 1 := by rw [polySubspace_one_eq_affineSubspace]; exact linForm_mem_affineSubspace α
      have hβ1 : linForm β ∈ polySubspace d 1 := by rw [polySubspace_one_eq_affineSubspace]; exact linForm_mem_affineSubspace β
      have hq : linForm α * linForm β ∈ polySubspace d 2 := polySubspace_mul_mem hα1 hβ1
      exact Submodule.add_mem _ (Submodule.add_mem _ hy₀ h1) hq
    refine mem_affineSubspace_of_altMat_eq_zero hmem ?_
    rw [altMat_add, altMat_add, altMat_eq_zero_of_affine (one_mem_affineSubspace d), add_zero, halt]
    ext i j; exact z2_add_self _
  have hα_nc : linForm α ∉ polySubspace d 0 := fun h => by
    rcases (polySubspace_zero_iff _).mp h with ⟨c, hc⟩
    have hmul : linForm α * linForm β = c • linForm β := by funext x; simp [congrFun hc x]
    exact hαβ (hmul ▸ Submodule.smul_mem _ c (linForm_mem_affineSubspace β))
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · exact False.elim (hα_nc ((polySubspace_zero_iff _).mpr ⟨linForm α Fin.elim0, funext fun x => by
      congr 1; funext i; exact Fin.elim0 i⟩))
  let i0 : Fin d := ⟨0, hd1⟩
  obtain ⟨φ₁, ψ₁, hφψ₁, _, hφ₁_aff, hψ₁_aff, _, hαφ₁⟩ :=
    straighten_affine_from i0 (linForm α) (linForm_mem_affineSubspace α) hα_nc
      (fun k hk => absurd hk (Nat.not_lt_zero k.val))
  let β₁ : F2Fun d := fun x => linForm β (φ₁ x)
  have hβ₁_aff : β₁ ∈ affineSubspace d :=
    comp_mem_affineSubspace_of_affine φ₁ hφ₁_aff (linForm_mem_affineSubspace β)
  have hβ₁_c0 : split1 i0 β₁ ∈ polySubspace d 0 :=
    split1_mem_polySubspace_succ i0 (by rwa [polySubspace_one_eq_affineSubspace])
  rcases (polySubspace_zero_iff _).mp hβ₁_c0 with ⟨c₀, hc₀⟩
  let β₀ : F2Fun d := split0 i0 β₁
  have hβ₀_aff : β₀ ∈ affineSubspace d := by
    rw [← polySubspace_one_eq_affineSubspace]
    exact split0_mem_polySubspace i0 (by rwa [polySubspace_one_eq_affineSubspace])
  have hβ₀_ind : Indep i0 β₀ := indep_split0 i0 β₁
  have hβ₁_eq : β₁ = c₀ • coordFn i0 + β₀ := by
    have h := eq_coord_mul_split1_add_split0 i0 β₁
    rw [hc₀] at h; funext x; have hx := congrFun h x; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢; rw [hx]; ring
  have hβ₀_nc : β₀ ∉ polySubspace d 0 := fun h => by
    rcases (polySubspace_zero_iff β₀).mp h with ⟨c, hc⟩
    have haff : linForm α * linForm β ∈ affineSubspace d := by
      have heq : linForm α * linForm β = (c₀ + c) • linForm α := by
        funext x
        have hαψ : coordFn i0 (ψ₁ x) = linForm α x := by
          have := congrFun hαφ₁ (ψ₁ x); rw [hφψ₁ x] at this; exact this.symm
        have hβψ : β₁ (ψ₁ x) = linForm β x := by simp [β₁, hφψ₁ x]
        have h1 := congrFun hβ₁_eq (ψ₁ x)
        have h2 := congrFun hc (ψ₁ x)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
        change linForm α x * linForm β x = (c₀ + c) * linForm α x
        rw [← hβψ, h1, h2, hαψ]
        have hsq := z2_mul_self (linForm α x)
        calc linForm α x * (c₀ * linForm α x + c)
            = c₀ * (linForm α x * linForm α x) + c * linForm α x := by ring
          _ = (c₀ + c) * linForm α x := by rw [hsq]; ring
      rw [heq]; exact Submodule.smul_mem _ _ (linForm_mem_affineSubspace α)
    exact hαβ haff
  have hd2 : 1 < d := by
    by_contra hle
    exact hβ₀_nc ((polySubspace_zero_iff β₀).mpr ⟨β₀ (fun _ => false), funext fun x => by
      have hx : x = Function.update (fun _ => false) i0 (x i0) := by
        funext k; have hk : k = i0 := Fin.ext (by have := k.isLt; change k.val = 0; omega); subst hk; simp
      rw [hx, indep_eq_of_update hβ₀_ind]⟩)
  let i1 : Fin d := ⟨1, hd2⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; change (0 : ℕ) = 1 at this; omega
  obtain ⟨φ₂, ψ₂, hφψ₂, _, hφ₂_aff, hψ₂_aff, hφ₂_fix, hβ₀φ₂⟩ :=
    straighten_affine_from i1 β₀ hβ₀_aff hβ₀_nc (fun k hk => by
      have hk0 : k = i0 := Fin.ext (by have hlt : k.val < 1 := hk; change k.val = 0; omega)
      subst hk0; exact hβ₀_ind)
  let φ : (Fin d → Bool) → (Fin d → Bool) := fun x => φ₁ (φ₂ x)
  let ψ : (Fin d → Bool) → (Fin d → Bool) := fun x => ψ₂ (ψ₁ x)
  have hφψ : ∀ x, φ (ψ x) = x := fun x => by simp [φ, ψ, hφψ₂, hφψ₁]
  have hφ_aff : ∀ i, (fun x => boolToZ2 (φ x i)) ∈ affineSubspace d := fun i =>
    comp_mem_affineSubspace_of_affine φ₂ hφ₂_aff (hφ₁_aff i)
  have hψ_aff : ∀ i, (fun x => boolToZ2 (ψ x i)) ∈ affineSubspace d := fun i =>
    comp_mem_affineSubspace_of_affine ψ₁ hψ₁_aff (hψ₂_aff i)
  have hαφ : (fun x => linForm α (φ x)) = coordFn i0 := by
    funext x; change linForm α (φ₁ (φ₂ x)) = coordFn i0 x
    rw [congrFun hαφ₁ (φ₂ x)]
    have h0lt : i0 < i1 := by simp [i0, i1]
    simp [coordFn, hφ₂_fix x i0 h0lt]
  have hβφ : (fun x => linForm β (φ x)) = c₀ • coordFn i0 + coordFn i1 := by
    funext x; change β₁ (φ₂ x) = _
    rw [congrFun hβ₁_eq (φ₂ x)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, congrFun hβ₀φ₂ x]
    have h0lt : i0 < i1 := by simp [i0, i1]
    simp [coordFn, hφ₂_fix x i0 h0lt]
  let L' : F2Fun d := fun x => (y₀ + 1 + linForm α * linForm β) (φ x)
  have hL'_aff : L' ∈ affineSubspace d := comp_mem_affineSubspace_of_affine φ hφ_aff hdiff_aff
  have hL'1 : split1 i0 L' ∈ polySubspace d 0 :=
    split1_mem_polySubspace_succ i0 (by rwa [polySubspace_one_eq_affineSubspace])
  rcases (polySubspace_zero_iff _).mp hL'1 with ⟨a₁, ha₁⟩
  have hL'0 : split0 i0 L' ∈ affineSubspace d := by
    rw [← polySubspace_one_eq_affineSubspace]
    exact split0_mem_polySubspace i0 (by rwa [polySubspace_one_eq_affineSubspace])
  have hL'01 : split1 i1 (split0 i0 L') ∈ polySubspace d 0 :=
    split1_mem_polySubspace_succ i1 (by rwa [polySubspace_one_eq_affineSubspace])
  rcases (polySubspace_zero_iff _).mp hL'01 with ⟨a₀, ha₀⟩
  let G : F2Fun d := split0 i1 (split0 i0 L') + constFun (a₀ * (a₁ + c₀))
  have hG_aff : G ∈ affineSubspace d := by
    have hs : split0 i1 (split0 i0 L') ∈ affineSubspace d := by
      rw [← polySubspace_one_eq_affineSubspace]
      exact split0_mem_polySubspace i1 (by rwa [polySubspace_one_eq_affineSubspace])
    exact Submodule.add_mem _ hs (constFun_mem_affineSubspace _)
  have hG_i0 : Indep i0 G :=
    indep_add (split0_indep_other hi01.symm (indep_split0 i0 L')) (indep_const i0 _)
  have hG_i1 : Indep i1 G := indep_add (indep_split0 i1 _) (indep_const i1 _)
  let ca : ZMod 2 := a₀
  let cb : ZMod 2 := a₁ + c₀
  have hy1_φ : ∀ x, (y₀ + 1) (φ x) =
      (coordFn i0 x + ca) * (coordFn i1 x + cb) + G x := by
    have hL'_eq : L' = a₁ • coordFn i0 + a₀ • coordFn i1 + split0 i1 (split0 i0 L') := by
      have h1 := eq_coord_mul_split1_add_split0 i0 L'
      have h2 := eq_coord_mul_split1_add_split0 i1 (split0 i0 L')
      rw [ha₁] at h1; rw [ha₀] at h2
      funext x; have hx1 := congrFun h1 x; have hx2 := congrFun h2 x
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2 ⊢
      rw [hx1, hx2]; ring
    intro x
    have hL'x : L' x = (y₀ + 1) (φ x) + linForm α (φ x) * linForm β (φ x) := rfl
    have hadd := congrArg (· + linForm α (φ x) * linForm β (φ x)) hL'x
    simp only [add_assoc, z2_add_self, add_zero] at hadd
    rw [← hadd, congrFun hL'_eq x, congrFun hαφ x, congrFun hβφ x]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constFun, G, ca, cb]
    have hsq := z2_mul_self (coordFn i0 x)
    have h0a := z2_add_self (a₀ * (a₁ + c₀))
    calc a₁ * coordFn i0 x + a₀ * coordFn i1 x + split0 i1 (split0 i0 L') x +
          coordFn i0 x * (c₀ * coordFn i0 x + coordFn i1 x)
        = a₁ * coordFn i0 x + a₀ * coordFn i1 x + split0 i1 (split0 i0 L') x +
          c₀ * (coordFn i0 x * coordFn i0 x) + coordFn i0 x * coordFn i1 x + 0 := by ring
      _ = a₁ * coordFn i0 x + a₀ * coordFn i1 x + split0 i1 (split0 i0 L') x +
          c₀ * coordFn i0 x + coordFn i0 x * coordFn i1 x + (a₀ * (a₁ + c₀) + a₀ * (a₁ + c₀)) := by
            rw [hsq, h0a]
      _ = (coordFn i0 x + a₀) * (coordFn i1 x + (a₁ + c₀)) +
          (split0 i1 (split0 i0 L') x + a₀ * (a₁ + c₀)) := by ring
  let sh : (Fin d → Bool) → (Fin d → Bool) := fun x =>
    Function.update (Function.update x i0 (xor (x i0) (decide (ca = 1))))
                    i1 (xor (x i1) (decide (cb = 1)))
  have hsh_inv : ∀ x, sh (sh x) = x := fun x => by
    funext k
    by_cases hk1 : k = i1
    · subst hk1; simp [sh]
    · by_cases hk0 : k = i0
      · subst hk0; simp [sh, hi01]
      · simp [sh, hk1, hk0]
  have hsh_aff : ∀ i, (fun x => boolToZ2 (sh x i)) ∈ affineSubspace d := fun i => by
    by_cases hi1' : i = i1
    · subst hi1'
      have heq : (fun x => boolToZ2 (sh x i1)) = coordFn i1 + constFun cb := by
        funext x; simp only [sh, Function.update_self, boolToZ2_xor, Pi.add_apply, coordFn, constFun]
        rcases z2_eq_0_or_1 cb with hcb | hcb
        · rw [hcb]; cases x i1 <;> decide
        · rw [hcb]; cases x i1 <;> decide
      rw [heq]; exact Submodule.add_mem _ (coord_mem_affineSubspace d i1) (constFun_mem_affineSubspace _)
    · by_cases hi0' : i = i0
      · subst hi0'
        have heq : (fun x => boolToZ2 (sh x i0)) = coordFn i0 + constFun ca := by
          funext x; simp only [sh, Function.update_of_ne hi01, Function.update_self, boolToZ2_xor,
            Pi.add_apply, coordFn, constFun]
          rcases z2_eq_0_or_1 ca with hca | hca
          · rw [hca]; cases x i0 <;> decide
          · rw [hca]; cases x i0 <;> decide
        rw [heq]; exact Submodule.add_mem _ (coord_mem_affineSubspace d i0) (constFun_mem_affineSubspace _)
      · have heq : (fun x => boolToZ2 (sh x i)) = coordFn i := by funext x; simp [sh, hi1', hi0']; rfl
        rw [heq]; exact coord_mem_affineSubspace d i
  have hG_sh : ∀ x, G (sh x) = G x := fun x => by
    dsimp only [sh]; rw [indep_eq_of_update hG_i1, indep_eq_of_update hG_i0]
  let φ' : (Fin d → Bool) → (Fin d → Bool) := fun x => φ (sh x)
  let ψ' : (Fin d → Bool) → (Fin d → Bool) := fun x => sh (ψ x)
  have hφ'ψ' : ∀ x, φ' (ψ' x) = x := fun x => by simp [φ', ψ', hsh_inv, hφψ]
  have hφ'_aff : ∀ i, (fun x => boolToZ2 (φ' x i)) ∈ affineSubspace d := fun i =>
    comp_mem_affineSubspace_of_affine sh hsh_aff (hφ_aff i)
  have hψ'_aff : ∀ i, (fun x => boolToZ2 (ψ' x i)) ∈ affineSubspace d := fun i =>
    comp_mem_affineSubspace_of_affine ψ hψ_aff (hsh_aff i)
  have hy1_φ' : ∀ x, (y₀ + 1) (φ' x) = coordFn i0 x * coordFn i1 x + G x := fun x => by
    change (y₀ + 1) (φ (sh x)) = coordFn i0 x * coordFn i1 x + G x
    rw [hy1_φ (sh x), hG_sh x]
    have h0s : coordFn i0 (sh x) + ca = coordFn i0 x := by
      simp only [coordFn, sh, Function.update_of_ne hi01, Function.update_self, boolToZ2_xor]
      rcases z2_eq_0_or_1 ca with hca | hca
      · rw [hca]; cases x i0 <;> decide
      · rw [hca]; cases x i0 <;> decide
    have h1s : coordFn i1 (sh x) + cb = coordFn i1 x := by
      simp only [coordFn, sh, Function.update_self, boolToZ2_xor]
      rcases z2_eq_0_or_1 cb with hcb | hcb
      · rw [hcb]; cases x i1 <;> decide
      · rw [hcb]; cases x i1 <;> decide
    rw [h0s, h1s]
  let f' : F2Fun d := fun x => f (φ' x)
  have hf'_mem : f' ∈ polySubspace d 2 := comp_mem_polySubspace_of_affine φ' hφ'_aff hf
  have hf'_ann : f' * (coordFn i0 * coordFn i1 + G) = 0 := by
    funext x
    have hfx : f (φ' x) * (y₀ + 1) (φ' x) = 0 := congrFun h0 (φ' x)
    change f (φ' x) * (coordFn i0 x * coordFn i1 x + G x) = 0
    rw [← hy1_φ' x]; exact hfx
  by_cases hG0 : G ∈ polySubspace d 0
  · rcases (polySubspace_zero_iff G).mp hG0 with ⟨γ, hγ⟩
    rcases z2_eq_0_or_1 γ with rfl | rfl
    · right; right
      refine ⟨ca, cb + c₀ * ca + c₀, ?_⟩
      funext x
      have hy := hy1_φ (ψ x)
      rw [hφψ x, congrFun hγ (ψ x)] at hy
      have hαψ : coordFn i0 (ψ x) = linForm α x := by
        have := congrFun hαφ (ψ x); rw [hφψ x] at this; exact this.symm
      have hβψ : c₀ * coordFn i0 (ψ x) + coordFn i1 (ψ x) = linForm β x := by
        have := congrFun hβφ (ψ x); rw [hφψ x] at this; exact this.symm
      have h1ψ : coordFn i1 (ψ x) = linForm β x + c₀ * linForm α x := by
        have hadd := congrArg (· + c₀ * linForm α x) hβψ
        rw [hαψ] at hadd
        have h2 : (2 : ZMod 2) = 0 := by decide
        have hsim : c₀ * linForm α x + coordFn i1 (ψ x) + c₀ * linForm α x = coordFn i1 (ψ x) := by
          have : c₀ * linForm α x + coordFn i1 (ψ x) + c₀ * linForm α x =
              coordFn i1 (ψ x) + (2 : ZMod 2) * (c₀ * linForm α x) := by ring
          rw [this, h2, zero_mul, add_zero]
        rw [hsim] at hadd; exact hadd
      simp only [add_zero] at hy
      simp only [Pi.mul_apply, Pi.add_apply, constFun]
      change (y₀ + 1) x = _
      rw [hy, hαψ, h1ψ]
      rcases z2_eq_0_or_1 c₀ with rfl | rfl <;>
        rcases z2_eq_0_or_1 (linForm α x) with hαv | hαv <;>
        rcases z2_eq_0_or_1 (linForm β x) with hβv | hβv <;>
        rcases z2_eq_0_or_1 ca with hcav | hcav <;>
        rcases z2_eq_0_or_1 cb with hcbv | hcbv <;>
        rw [hαv, hβv, hcav, hcbv] <;> decide
    · have hf'_eq_mul : f' = f' * (coordFn i0 * coordFn i1) := by
        funext x
        have hx : f' x * (coordFn i0 x * coordFn i1 x + G x) = 0 := congrFun hf'_ann x
        rw [congrFun hγ x] at hx
        have hadd := congrArg (· + f' x) hx
        simp only [zero_add] at hadd
        have hsim : f' x * (coordFn i0 x * coordFn i1 x + 1) + f' x = f' x * (coordFn i0 x * coordFn i1 x) := by
          have h2 : (2 : ZMod 2) = 0 := by decide
          have : f' x * (coordFn i0 x * coordFn i1 x + 1) + f' x =
              f' x * (coordFn i0 x * coordFn i1 x) + (2 : ZMod 2) * f' x := by ring
          rw [this, h2, zero_mul, add_zero]
        rw [hsim] at hadd; exact hadd.symm
      have hf'_const : split1 i1 (split1 i0 f') ∈ polySubspace d 0 :=
        split1_mem_polySubspace_succ i1 (split1_mem_polySubspace_succ i0 hf'_mem)
      rcases (polySubspace_zero_iff _).mp hf'_const with ⟨κ, hκ⟩
      have hf'_is : f' = κ • (coordFn i0 * coordFn i1) := by
        funext x
        have h1 := congrFun hf'_eq_mul x
        by_cases h0x : x i0 = true
        · by_cases h1x : x i1 = true
          · have hkx := congrFun hκ x
            simp only [split1] at hkx
            have hval : ∀ b0 b1 : Bool,
                f' (Function.update (Function.update x i1 b1) i0 b0) =
                boolToZ2 b0 * boolToZ2 b1 * f' (Function.update (Function.update x i1 b1) i0 b0) := fun b0 b1 => by
              have hb := congrFun hf'_eq_mul (Function.update (Function.update x i1 b1) i0 b0)
              simp only [Pi.mul_apply, coordFn, Function.update_self, Function.update_of_ne hi01.symm] at hb
              calc f' (Function.update (Function.update x i1 b1) i0 b0)
                  = f' (Function.update (Function.update x i1 b1) i0 b0) * (boolToZ2 b0 * boolToZ2 b1) := hb
                _ = boolToZ2 b0 * boolToZ2 b1 * f' (Function.update (Function.update x i1 b1) i0 b0) := by ring
            rw [hval true true, hval false true, hval true false, hval false false] at hkx
            simp only [boolToZ2, Bool.false_eq_true, ↓reduceIte, zero_mul, mul_zero, add_zero, one_mul] at hkx
            have hxupd : Function.update (Function.update x i1 true) i0 true = x := by
              funext k
              by_cases hk0 : k = i0
              · subst hk0; simp [h0x]
              · by_cases hk1 : k = i1
                · subst hk1; simp [hk0, h1x]
                · simp [hk0, hk1]
            rw [hxupd] at hkx
            simp [coordFn, h0x, h1x, boolToZ2, hkx]
          · simp [coordFn, h1x, boolToZ2] at h1 ⊢; exact h1
        · simp [coordFn, h0x, boolToZ2] at h1 ⊢; exact h1
      rcases z2_eq_0_or_1 κ with rfl | rfl
      · left; refine ⟨0, 0, Submodule.zero_mem _, Submodule.zero_mem _, ?_⟩
        funext x
        have h1 := congrFun hf'_is (ψ' x)
        simp [f', hφ'ψ'] at h1; exact h1
      · right; left; funext x
        have h1 := congrFun hf'_is (ψ' x)
        have h2 := hy1_φ' (ψ' x)
        rw [hφ'ψ' x, congrFun hγ (ψ' x)] at h2
        simp only [f', hφ'ψ', one_smul, Pi.mul_apply, Pi.add_apply, Pi.one_apply] at h1 h2
        have hadd := congrArg (· + 1) h2
        simp only [add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero] at hadd
        rw [h1, ← hadd]
  · have hd3 : 2 < d := by
      by_contra hle
      exact hG0 ((polySubspace_zero_iff G).mpr ⟨G (fun _ => false), funext fun x => by
        have hx : x = Function.update (Function.update (fun _ => false) i0 (x i0)) i1 (x i1) := by
          funext k
          have hkv : k.val = 0 ∨ k.val = 1 := by have := k.isLt; omega
          rcases hkv with hk0 | hk1
          · have : k = i0 := Fin.ext hk0; subst this; simp [hi01]
          · have : k = i1 := Fin.ext hk1; subst this; simp
        rw [hx, indep_eq_of_update hG_i1, indep_eq_of_update hG_i0]⟩)
    let i2 : Fin d := ⟨2, hd3⟩
    have hi02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; change (0 : ℕ) = 2 at this; omega
    have hi12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; change (1 : ℕ) = 2 at this; omega
    obtain ⟨φ₃, ψ₃, hφψ₃, _, hφ₃_aff, hψ₃_aff, hφ₃_fix, hGφ₃⟩ :=
      straighten_affine_from i2 G hG_aff hG0 (fun k hk => by
        have hkv : k.val = 0 ∨ k.val = 1 := by have : k.val < 2 := hk; omega
        rcases hkv with hk0 | hk1
        · have : k = i0 := Fin.ext hk0; subst this; exact hG_i0
        · have : k = i1 := Fin.ext hk1; subst this; exact hG_i1)
    let φ'' : (Fin d → Bool) → (Fin d → Bool) := fun x => φ' (φ₃ x)
    let ψ'' : (Fin d → Bool) → (Fin d → Bool) := fun x => ψ₃ (ψ' x)
    have hφ''ψ'' : ∀ x, φ'' (ψ'' x) = x := fun x => by simp [φ'', ψ'', hφψ₃, hφ'ψ']
    have hψ''_aff : ∀ i, (fun x => boolToZ2 (ψ'' x i)) ∈ affineSubspace d := fun i =>
      comp_mem_affineSubspace_of_affine ψ' hψ'_aff (hψ₃_aff i)
    let f'' : F2Fun d := fun x => f' (φ₃ x)
    have hf''_mem : f'' ∈ polySubspace d 2 := comp_mem_polySubspace_of_affine φ₃ hφ₃_aff hf'_mem
    have hy1_φ'' : ∀ x, (y₀ + 1) (φ'' x) = coordFn i0 x * coordFn i1 x + coordFn i2 x := fun x => by
      change (y₀ + 1) (φ' (φ₃ x)) = _
      rw [hy1_φ' (φ₃ x), congrFun hGφ₃ x]
      have h0lt : i0 < i2 := by simp [i0, i2]
      have h1lt : i1 < i2 := by simp [i1, i2]
      simp [coordFn, hφ₃_fix x i0 h0lt, hφ₃_fix x i1 h1lt]
    have hf''_ann : f'' * (coordFn i0 * coordFn i1 + coordFn i2) = 0 := by
      funext x
      have hfx : f (φ'' x) * (y₀ + 1) (φ'' x) = 0 := congrFun h0 (φ'' x)
      change f (φ'' x) * (coordFn i0 x * coordFn i1 x + coordFn i2 x) = 0
      rw [← hy1_φ'' x]; exact hfx
    let A : F2Fun d := split1 i2 f''
    let B : F2Fun d := split0 i2 f''
    have hA_aff : A ∈ affineSubspace d := by
      rw [← polySubspace_one_eq_affineSubspace]; exact split1_mem_polySubspace_succ i2 hf''_mem
    have hB_mem : B ∈ polySubspace d 2 := split0_mem_polySubspace i2 hf''_mem
    have hA_i2 : Indep i2 A := indep_split1 i2 f''
    have hB_i2 : Indep i2 B := indep_split0 i2 f''
    have hf''_sp : f'' = coordFn i2 * A + B := eq_coord_mul_split1_add_split0 i2 f''
    have hprod_sp : f'' * (coordFn i0 * coordFn i1 + coordFn i2) =
        coordFn i2 * (A * (coordFn i0 * coordFn i1 + 1) + B) + B * (coordFn i0 * coordFn i1) := by
      rw [hf''_sp]; funext x; simp only [Pi.add_apply, Pi.mul_apply, Pi.one_apply]
      have hsq := z2_mul_self (coordFn i2 x)
      calc (coordFn i2 x * A x + B x) * (coordFn i0 x * coordFn i1 x + coordFn i2 x)
          = coordFn i2 x * (A x * (coordFn i0 x * coordFn i1 x) + B x) +
            (coordFn i2 x * coordFn i2 x) * A x + B x * (coordFn i0 x * coordFn i1 x) := by ring
        _ = coordFn i2 x * (A x * (coordFn i0 x * coordFn i1 x + 1) + B x) +
            B x * (coordFn i0 x * coordFn i1 x) := by rw [hsq]; ring
    have hc0_i2 : Indep i2 (coordFn i0) := fun x => by simp [coordFn, Function.update_of_ne hi02]
    have hc1_i2 : Indep i2 (coordFn i1) := fun x => by simp [coordFn, Function.update_of_ne hi12]
    have hsp := split_unique i2 (A * (coordFn i0 * coordFn i1 + 1) + B) (B * (coordFn i0 * coordFn i1))
      (indep_add (indep_mul hA_i2 (indep_add (indep_mul hc0_i2 hc1_i2) (indep_const i2 1))) hB_i2)
      (indep_mul hB_i2 (indep_mul hc0_i2 hc1_i2))
    rw [← hprod_sp, hf''_ann] at hsp
    have hz1 : split1 i2 (0 : F2Fun d) = 0 := by funext x; simp [split1]
    rw [hz1] at hsp
    have hB_eq : B = A * (coordFn i0 * coordFn i1 + 1) := by
      funext x; exact (z2_eq_of_add_zero (congrFun hsp.1.symm x)).symm
    have hA_mul_mem : A * (coordFn i0 * coordFn i1) ∈ polySubspace d 2 := by
      have heq : A * (coordFn i0 * coordFn i1) = B + A := by
        rw [hB_eq]; funext x; simp only [Pi.add_apply, Pi.mul_apply, Pi.one_apply]
        have hAA := z2_add_self (A x)
        calc A x * (coordFn i0 x * coordFn i1 x)
            = A x * (coordFn i0 x * coordFn i1 x) + 0 := by ring
          _ = A x * (coordFn i0 x * coordFn i1 x) + (A x + A x) := by rw [hAA]
          _ = A x * (coordFn i0 x * coordFn i1 x + 1) + A x := by ring
      rw [heq]; exact Submodule.add_mem _ hB_mem (affineSubspace_le_polySubspace (by decide) hA_aff)
    have hA1 : split1 i0 A ∈ polySubspace d 0 :=
      split1_mem_polySubspace_succ i0 (by rwa [polySubspace_one_eq_affineSubspace])
    rcases (polySubspace_zero_iff _).mp hA1 with ⟨d₀, hd₀⟩
    have hA01 : split1 i1 (split0 i0 A) ∈ polySubspace d 0 :=
      split1_mem_polySubspace_succ i1 (split0_mem_polySubspace i0 (by rwa [polySubspace_one_eq_affineSubspace]))
    rcases (polySubspace_zero_iff _).mp hA01 with ⟨d₁, hd₁'⟩
    let A₀ : F2Fun d := split0 i1 (split0 i0 A)
    have hA₀_i0 : Indep i0 A₀ := split0_indep_other hi01.symm (indep_split0 i0 A)
    have hA₀_i1 : Indep i1 A₀ := indep_split0 i1 _
    have hA_eq : A = d₀ • coordFn i0 + d₁ • coordFn i1 + A₀ := by
      have h1 := eq_coord_mul_split1_add_split0 i0 A
      have h2 := eq_coord_mul_split1_add_split0 i1 (split0 i0 A)
      rw [hd₀] at h1; rw [hd₁'] at h2
      funext x; have hx1 := congrFun h1 x; have hx2 := congrFun h2 x
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2 ⊢
      rw [hx1, hx2]; ring
    have hprod_A : A * (coordFn i0 * coordFn i1) =
        coordFn i0 * (coordFn i1 * (constFun (d₀ + d₁) + A₀) + 0) + 0 := by
      rw [hA_eq]; funext x
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, constFun, add_zero]
      have h0s := z2_mul_self (coordFn i0 x); have h1s := z2_mul_self (coordFn i1 x)
      calc (d₀ * coordFn i0 x + d₁ * coordFn i1 x + A₀ x) * (coordFn i0 x * coordFn i1 x)
          = d₀ * (coordFn i0 x * coordFn i0 x) * coordFn i1 x +
            d₁ * coordFn i0 x * (coordFn i1 x * coordFn i1 x) +
            coordFn i0 x * (coordFn i1 x * A₀ x) := by ring
        _ = coordFn i0 x * (coordFn i1 x * (d₀ + d₁ + A₀ x)) := by rw [h0s, h1s]; ring
    have hc1_i0 : Indep i0 (coordFn i1) := fun x => by simp [coordFn, Function.update_of_ne hi01.symm]
    have hsA0 := (split_unique i0 (coordFn i1 * (constFun (d₀ + d₁) + A₀) + 0) 0
      (indep_add (indep_mul hc1_i0 (indep_add (indep_const i0 _) hA₀_i0)) (indep_const i0 0))
      (indep_const i0 0)).1
    rw [← hprod_A] at hsA0
    have hsA1 := (split_unique i1 (constFun (d₀ + d₁) + A₀) 0
      (indep_add (indep_const i1 _) hA₀_i1) (indep_const i1 0)).1
    rw [← hsA0] at hsA1
    have hA₀_const : constFun (d₀ + d₁) + A₀ ∈ polySubspace d 0 := by
      rw [← hsA1]; exact split1_mem_polySubspace_succ i1 (split1_mem_polySubspace_succ i0 hA_mul_mem)
    rcases (polySubspace_zero_iff _).mp hA₀_const with ⟨d₂', hd₂'⟩
    let d₂ : ZMod 2 := d₂' + d₀ + d₁
    have hA₀_eq : A₀ = constFun d₂ := by
      funext x
      have hx := congrFun hd₂' x
      simp only [Pi.add_apply, constFun] at hx ⊢
      have hadd := congrArg (· + (d₀ + d₁)) hx
      have h2 : (2 : ZMod 2) = 0 := by decide
      have hsim : (d₀ + d₁ + A₀ x) + (d₀ + d₁) = A₀ x := by
        have : (d₀ + d₁ + A₀ x) + (d₀ + d₁) = A₀ x + (2 : ZMod 2) * (d₀ + d₁) := by ring
        rw [this, h2, zero_mul, add_zero]
      rw [hsim] at hadd; rw [hadd]; dsimp [d₂]; ring
    have hf''_form : f'' = coordFn i2 * (d₀ • coordFn i0 + d₁ • coordFn i1 + constFun d₂) +
        (d₀ • coordFn i0 + d₁ • coordFn i1 + constFun d₂) * (coordFn i0 * coordFn i1 + 1) := by
      rw [hf''_sp, hB_eq, hA_eq, hA₀_eq]
    have hpull_ab : ∀ (a' b' : F2Fun d), a' ∈ affineSubspace d → b' ∈ affineSubspace d →
        f'' = a' * b' →
        (∃ a b : F2Fun d, a ∈ affineSubspace d ∧ b ∈ affineSubspace d ∧ f = a * b) := by
      intro a' b' ha' hb' heq
      refine ⟨fun x => a' (ψ'' x), fun x => b' (ψ'' x),
        comp_mem_affineSubspace_of_affine ψ'' hψ''_aff ha',
        comp_mem_affineSubspace_of_affine ψ'' hψ''_aff hb', ?_⟩
      funext x; have h1 := congrFun heq (ψ'' x)
      have hfψ : f'' (ψ'' x) = f x := by simp [f'', f', ψ'', hφψ₃, hφ'ψ']
      rw [← hfψ]; exact h1
    have hx0 : coordFn i0 ∈ affineSubspace d := coord_mem_affineSubspace d i0
    have hx1 : coordFn i1 ∈ affineSubspace d := coord_mem_affineSubspace d i1
    have hx2 : coordFn i2 ∈ affineSubspace d := coord_mem_affineSubspace d i2
    have h1a : (1 : F2Fun d) ∈ affineSubspace d := one_mem_affineSubspace d
    rcases z2_eq_0_or_1 d₀ with rfl | rfl <;> rcases z2_eq_0_or_1 d₁ with rfl | rfl <;>
      rcases z2_eq_0_or_1 d₂ with hd2v | hd2v
    · left; refine hpull_ab 0 0 (Submodule.zero_mem _) (Submodule.zero_mem _) ?_
      rw [hf''_form, hd2v]; funext x; simp [constFun]
    · right; left; funext x
      have h1 := congrFun hf''_form (ψ'' x)
      have h2 := hy1_φ'' (ψ'' x); rw [hφ''ψ'' x] at h2
      have hfψ : f'' (ψ'' x) = f x := by simp [f'', f', ψ'', hφψ₃, hφ'ψ']
      rw [hfψ, hd2v] at h1
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, constFun,
        zero_mul, zero_add, one_mul, mul_one] at h1 h2
      have hadd := congrArg (· + 1) h2
      simp only [add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero] at hadd
      rw [h1, hadd]; ring
    · left; refine hpull_ab (coordFn i1) (coordFn i2 + coordFn i0 + 1) hx1
        (Submodule.add_mem _ (Submodule.add_mem _ hx2 hx0) h1a) ?_
      rw [hf''_form, hd2v]; funext x
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, constFun]
      rcases z2_eq_0_or_1 (coordFn i0 x) with h0v | h0v <;>
        rcases z2_eq_0_or_1 (coordFn i1 x) with h1v | h1v <;>
        rcases z2_eq_0_or_1 (coordFn i2 x) with h2v | h2v <;>
        rw [h0v, h1v, h2v] <;> decide
    · left; refine hpull_ab (coordFn i1 + 1) (coordFn i2 + 1)
        (Submodule.add_mem _ hx1 h1a) (Submodule.add_mem _ hx2 h1a) ?_
      rw [hf''_form, hd2v]; funext x
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, constFun]
      rcases z2_eq_0_or_1 (coordFn i0 x) with h0v | h0v <;>
        rcases z2_eq_0_or_1 (coordFn i1 x) with h1v | h1v <;>
        rcases z2_eq_0_or_1 (coordFn i2 x) with h2v | h2v <;>
        rw [h0v, h1v, h2v] <;> decide
    · left; refine hpull_ab (coordFn i0) (coordFn i2 + coordFn i1 + 1) hx0
        (Submodule.add_mem _ (Submodule.add_mem _ hx2 hx1) h1a) ?_
      rw [hf''_form, hd2v]; funext x
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, constFun]
      rcases z2_eq_0_or_1 (coordFn i0 x) with h0v | h0v <;>
        rcases z2_eq_0_or_1 (coordFn i1 x) with h1v | h1v <;>
        rcases z2_eq_0_or_1 (coordFn i2 x) with h2v | h2v <;>
        rw [h0v, h1v, h2v] <;> decide
    · left; refine hpull_ab (coordFn i0 + 1) (coordFn i2 + 1)
        (Submodule.add_mem _ hx0 h1a) (Submodule.add_mem _ hx2 h1a) ?_
      rw [hf''_form, hd2v]; funext x
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, constFun]
      rcases z2_eq_0_or_1 (coordFn i0 x) with h0v | h0v <;>
        rcases z2_eq_0_or_1 (coordFn i1 x) with h1v | h1v <;>
        rcases z2_eq_0_or_1 (coordFn i2 x) with h2v | h2v <;>
        rw [h0v, h1v, h2v] <;> decide
    · left; refine hpull_ab (coordFn i0 + coordFn i1) (coordFn i2 + 1)
        (Submodule.add_mem _ hx0 hx1) (Submodule.add_mem _ hx2 h1a) ?_
      rw [hf''_form, hd2v]; funext x
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, constFun]
      rcases z2_eq_0_or_1 (coordFn i0 x) with h0v | h0v <;>
        rcases z2_eq_0_or_1 (coordFn i1 x) with h1v | h1v <;>
        rcases z2_eq_0_or_1 (coordFn i2 x) with h2v | h2v <;>
        rw [h0v, h1v, h2v] <;> decide
    · left; refine hpull_ab (coordFn i0 + coordFn i2 + 1) (coordFn i1 + coordFn i2 + 1)
        (Submodule.add_mem _ (Submodule.add_mem _ hx0 hx2) h1a)
        (Submodule.add_mem _ (Submodule.add_mem _ hx1 hx2) h1a) ?_
      rw [hf''_form, hd2v]; funext x
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, constFun]
      rcases z2_eq_0_or_1 (coordFn i0 x) with h0v | h0v <;>
        rcases z2_eq_0_or_1 (coordFn i1 x) with h1v | h1v <;>
        rcases z2_eq_0_or_1 (coordFn i2 x) with h2v | h2v <;>
        rw [h0v, h1v, h2v] <;> decide

/-! ## Section 2: `polyMulF2`, `polyMulF2Asym`, Wire Spaces, & Multiplicative Closure -/

theorem polyMulF2Asym_5_5 : polyMulF2Asym 5 5 = polyMulF2 5 := rfl
theorem polyMulF2Asym_6_6 : polyMulF2Asym 6 6 = polyMulF2 6 := rfl
theorem polyMulF2Asym_4_4 : polyMulF2Asym 4 4 = polyMulF2 4 := rfl

def mulOutFun (na nb : ℕ) (r : Fin (na + nb - 1)) : F2Fun (na + nb) :=
  boolFunToZ2 (fun x => polyMulF2Asym na nb x r)

def mulQuadMask (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) : F2Fun (na + nb) :=
  ∑ r : Fin (na + nb - 1), m r • mulOutFun na nb r

def hankelEntry (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) (i : Fin na) (j : Fin nb) : ZMod 2 :=
  m ⟨i.val + j.val, by omega⟩

theorem mcAffine_mem_subspace {n w : ℕ} {S : Submodule (ZMod 2) (F2Fun n)}
    (h1 : (1 : F2Fun n) ∈ S) (a : MCAffine w) (W : Fin w → (Fin n → Bool) → Bool)
    (hW : ∀ i, boolFunToZ2 (W i) ∈ S) :
    boolFunToZ2 (fun x => a.eval (fun i => W i x)) ∈ S := by
  have heq : boolFunToZ2 (fun x => a.eval (fun i => W i x)) =
      boolToZ2 a.const • (1 : F2Fun n) + ∑ i : Fin w, boolToZ2 (a.mask i) • boolFunToZ2 (W i) := by
    funext x; unfold boolFunToZ2; rw [MCAffine.boolToZ2_eval, MCAffine.evalZ2]
    simp [Finset.sum_apply, Pi.smul_apply]
  rw [heq]
  exact S.add_mem (S.smul_mem _ h1) (S.sum_mem fun i _ => S.smul_mem _ (hW i))

def mcProgramGateFuns {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → Fin g → F2Fun n
  | 0, .empty => Fin.elim0
  | _ + 1, .gate prev line =>
      Fin.snoc (mcProgramGateFuns prev)
        (fun x => boolToZ2 (line.lhs.eval (prev.allWires x) && line.rhs.eval (prev.allWires x)))

def mcProgramWireSpace {n g : ℕ} (P : MCProgram n g) : Submodule (ZMod 2) (F2Fun n) :=
  affineSubspace n ⊔ Submodule.span (ZMod 2) (Set.range (mcProgramGateFuns P))

theorem mcProgram_allWires_mem_wireSpace {n : ℕ} :
    ∀ {g : ℕ} (P : MCProgram n g) (idx : Fin (n + g)),
      boolFunToZ2 (fun x => P.allWires x idx) ∈ mcProgramWireSpace P
  | 0, .empty, idx => Submodule.mem_sup_left (coord_mem_affineSubspace n idx)
  | g + 1, .gate prev line, idx => by
      have hmono : mcProgramWireSpace prev ≤ mcProgramWireSpace (.gate prev line) := by
        apply sup_le le_sup_left
        refine le_trans ?_ le_sup_right
        apply Submodule.span_le.mpr
        rintro f ⟨t, rfl⟩
        exact Submodule.subset_span ⟨t.castSucc, by simp [mcProgramGateFuns]⟩
      refine Fin.lastCases ?_ ?_ idx
      · have hlast : boolFunToZ2 (fun x => (MCProgram.gate prev line).allWires x (Fin.last _)) =
            mcProgramGateFuns (.gate prev line) (Fin.last g) := by
          funext x; simp [boolFunToZ2, MCProgram.allWires, mcProgramGateFuns]
        rw [hlast]; exact Submodule.mem_sup_right (Submodule.subset_span ⟨Fin.last g, rfl⟩)
      · intro idx'
        have hcs : boolFunToZ2 (fun x => (MCProgram.gate prev line).allWires x idx'.castSucc) =
            boolFunToZ2 (fun x => prev.allWires x idx') := by
          funext x; simp [boolFunToZ2, MCProgram.allWires]
        rw [hcs]; exact hmono (mcProgram_allWires_mem_wireSpace prev idx')

theorem mcProgram_gate_is_prod_earlier {n : ℕ} :
    ∀ {g : ℕ} (P : MCProgram n g) (j : Fin g),
      ∃ u v : F2Fun n,
        u ∈ affineSubspace n ⊔ Submodule.span (ZMod 2)
              (Set.image (mcProgramGateFuns P) {t : Fin g | t.val < j.val}) ∧
        v ∈ affineSubspace n ⊔ Submodule.span (ZMod 2)
              (Set.image (mcProgramGateFuns P) {t : Fin g | t.val < j.val}) ∧
        mcProgramGateFuns P j = u * v
  | 0, .empty, j => Fin.elim0 j
  | g + 1, .gate prev line, j => by
      refine Fin.lastCases ?_ ?_ j
      · have hle : mcProgramWireSpace prev ≤
            affineSubspace n ⊔ Submodule.span (ZMod 2)
              (Set.image (mcProgramGateFuns (.gate prev line))
                {t : Fin (g + 1) | t.val < (Fin.last g).val}) := by
          apply sup_le le_sup_left
          refine le_trans ?_ le_sup_right
          apply Submodule.span_le.mpr
          rintro f ⟨t, rfl⟩
          exact Submodule.subset_span ⟨t.castSucc, t.isLt, by simp [mcProgramGateFuns]⟩
        refine ⟨boolFunToZ2 (fun x => line.lhs.eval (prev.allWires x)),
                boolFunToZ2 (fun x => line.rhs.eval (prev.allWires x)),
                hle (mcAffine_mem_subspace (Submodule.mem_sup_left (one_mem_affineSubspace n))
                  line.lhs (fun i x => prev.allWires x i)
                  (fun i => mcProgram_allWires_mem_wireSpace prev i)),
                hle (mcAffine_mem_subspace (Submodule.mem_sup_left (one_mem_affineSubspace n))
                  line.rhs (fun i x => prev.allWires x i)
                  (fun i => mcProgram_allWires_mem_wireSpace prev i)),
                ?_⟩
        funext x
        simp only [mcProgramGateFuns, Fin.snoc_last, Pi.mul_apply, boolFunToZ2, boolToZ2_and]
      · intro j'
        obtain ⟨u, v, hu, hv, hprod⟩ := mcProgram_gate_is_prod_earlier prev j'
        have hle :
            affineSubspace n ⊔ Submodule.span (ZMod 2)
              (Set.image (mcProgramGateFuns prev) {t : Fin g | t.val < j'.val}) ≤
            affineSubspace n ⊔ Submodule.span (ZMod 2)
              (Set.image (mcProgramGateFuns (.gate prev line))
                {t : Fin (g + 1) | t.val < j'.castSucc.val}) := by
          apply sup_le le_sup_left
          refine le_trans ?_ le_sup_right
          apply Submodule.span_le.mpr
          rintro f ⟨t, ht, rfl⟩
          exact Submodule.subset_span ⟨t.castSucc, ht, by simp [mcProgramGateFuns]⟩
        refine ⟨u, v, hle hu, hle hv, ?_⟩
        simpa [mcProgramGateFuns] using hprod

theorem mcCircuit_outputs_mem_wireSpace {n k : ℕ} (C : MCCircuit n k) (j : Fin k) :
    boolFunToZ2 (fun x => C.eval x j) ∈ mcProgramWireSpace C.program :=
  mcAffine_mem_subspace (Submodule.mem_sup_left (one_mem_affineSubspace n))
    (C.outputs j) (fun i x => C.program.allWires x i)
    (fun i => mcProgram_allWires_mem_wireSpace C.program i)

def ambientSubspace {d r₁ : ℕ} (F : (Fin d → Bool) → Fin r₁ → Bool) : Submodule (ZMod 2) (F2Fun d) :=
  affineSubspace d ⊔ Submodule.span (ZMod 2) (Set.range fun j : Fin r₁ => boolFunToZ2 (fun x => F x j))

def IsMulClosedIn {d : ℕ} (A V : Submodule (ZMod 2) (F2Fun d)) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, u * v ∈ A → u * v ∈ V

def rk2Closure {d : ℕ} (A : Submodule (ZMod 2) (F2Fun d)) : Submodule (ZMod 2) (F2Fun d) :=
  affineSubspace d ⊔
    Submodule.span (ZMod 2)
      { f : F2Fun d | f ∈ A ∧ ∃ a b : F2Fun d, a ∈ affineSubspace d ∧ b ∈ affineSubspace d ∧ f = a * b }

theorem rk2Closure_le {d : ℕ} {A : Submodule (ZMod 2) (F2Fun d)}
    (hAff : affineSubspace d ≤ A) :
    rk2Closure A ≤ A := by
  apply sup_le hAff
  apply Submodule.span_le.mpr
  rintro f ⟨hfA, _⟩
  exact hfA

theorem rk2Closure_isMulClosedIn {d : ℕ} {A : Submodule (ZMod 2) (F2Fun d)}
    (hAff : affineSubspace d ≤ A) (hP2 : A ≤ polySubspace d 2) :
    IsMulClosedIn A (rk2Closure A) := by
  have hle : rk2Closure A ≤ A := rk2Closure_le hAff
  intro u hu v hv huvA
  rcases quad_prod_rigidity u v (hP2 (hle hu)) (hP2 (hle hv)) (hP2 huvA) with
    ⟨a, b, ha, hb, heq⟩ | ⟨α, β, c, heq⟩
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨huvA, a, b, ha, hb, heq⟩)
  · rw [heq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ α hu)
      (Submodule.smul_mem _ β hv))
      (Submodule.smul_mem _ c (Submodule.mem_sup_left (one_mem_affineSubspace d)))

theorem finrank_mcProgramWireSpace_le {d g : ℕ} (P : MCProgram d g) :
    Module.finrank (ZMod 2) (mcProgramWireSpace P) ≤ d + 1 + g := by
  unfold mcProgramWireSpace
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (affineSubspace d)
    (Submodule.span (ZMod 2) (Set.range (mcProgramGateFuns P)))
  have h2 := affineSubspace_finrank_le d
  have h3 := finrank_span_range_le (mcProgramGateFuns P)
  omega

theorem ambientSubspace_le_wireSpace {d r₁ : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    (C : MCCircuit d r₁) (hC : ∀ x, C.eval x = F x) :
    ambientSubspace F ≤ mcProgramWireSpace C.program := by
  apply sup_le le_sup_left
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  have heq : boolFunToZ2 (fun x => F x j) = boolFunToZ2 (fun x => C.eval x j) := by
    funext x; simp [boolFunToZ2, congrFun (hC x) j]
  dsimp only; rw [heq]
  exact mcCircuit_outputs_mem_wireSpace C j

theorem all_gates_mem_of_isMulClosedIn {d g : ℕ} (P : MCProgram d g)
    {A V : Submodule (ZMod 2) (F2Fun d)}
    (hAff : affineSubspace d ≤ V)
    (hWire : mcProgramWireSpace P ≤ A)
    (hClosed : IsMulClosedIn A V) :
    mcProgramWireSpace P ≤ V := by
  have hgate : ∀ t : Fin g, mcProgramGateFuns P t ∈ V := by
    intro t
    induction ht : t.val using Nat.strong_induction_on generalizing t with
    | ind k ih =>
        obtain ⟨u, v, hu, hv, hprod⟩ := mcProgram_gate_is_prod_earlier P t
        have hpre : affineSubspace d ⊔
            Submodule.span (ZMod 2) (Set.image (mcProgramGateFuns P) {s : Fin g | s.val < t.val}) ≤ V := by
          apply sup_le hAff
          apply Submodule.span_le.mpr
          rintro _ ⟨s, hs, rfl⟩
          exact ih s.val (by rw [← ht]; exact hs) s rfl
        have hmemA : mcProgramGateFuns P t ∈ A :=
          hWire (Submodule.mem_sup_right (Submodule.subset_span ⟨t, rfl⟩))
        rw [hprod] at hmemA ⊢
        exact hClosed u (hpre hu) v (hpre hv) hmemA
  apply sup_le hAff
  apply Submodule.span_le.mpr
  rintro _ ⟨t, rfl⟩
  exact hgate t

theorem finrank_sup_span_singleton_of_not_mem {d : ℕ}
    (A : Submodule (ZMod 2) (F2Fun d)) {g : F2Fun d} (hg : g ∉ A) :
    Module.finrank (ZMod 2) ↥(A ⊔ Submodule.span (ZMod 2) {g}) =
      Module.finrank (ZMod 2) A + 1 := by
  have hg0 : g ≠ 0 := fun h => hg (h ▸ A.zero_mem)
  have hinf : A ⊓ Submodule.span (ZMod 2) {g} = ⊥ := by
    apply le_antisymm _ bot_le
    intro x ⟨hxA, hxg⟩
    rcases Submodule.mem_span_singleton.mp hxg with ⟨c, rfl⟩
    rcases z2_eq_0_or_1 c with rfl | rfl
    · simp
    · rw [one_smul] at hxA; exact absurd hxA hg
  have hspan : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {g}) = 1 :=
    finrank_span_singleton hg0
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span (ZMod 2) {g})
  rw [hinf, finrank_bot, add_zero, hspan] at hsum
  exact hsum

theorem mc_ge_of_mulClosed_proper {d r₁ : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    (Vstar : Submodule (ZMod 2) (F2Fun d))
    (hAff : affineSubspace d ≤ Vstar)
    (hClosed : IsMulClosedIn (ambientSubspace F) Vstar)
    (hProper : ¬ ambientSubspace F ≤ Vstar)
    (hIndep : Module.finrank (ZMod 2) (ambientSubspace F) = d + 1 + r₁)
    (C : MCCircuit d r₁) (hC : ∀ x, C.eval x = F x) :
    r₁ + 1 ≤ C.mcSize := by
  have hA_le : ambientSubspace F ≤ mcProgramWireSpace C.program :=
    ambientSubspace_le_wireSpace F C hC
  have hW_rk : Module.finrank (ZMod 2) (mcProgramWireSpace C.program) ≤ d + 1 + C.mcSize :=
    finrank_mcProgramWireSpace_le C.program
  have hA_rk : d + 1 + r₁ ≤ Module.finrank (ZMod 2) (mcProgramWireSpace C.program) := by
    rw [← hIndep]; exact Submodule.finrank_mono hA_le
  by_contra hlt
  have hEq : ambientSubspace F = mcProgramWireSpace C.program :=
    Submodule.eq_of_le_of_finrank_le hA_le (by omega)
  have hW_le_V : mcProgramWireSpace C.program ≤ Vstar :=
    all_gates_mem_of_isMulClosedIn C.program hAff (le_of_eq hEq.symm) hClosed
  exact hProper (hA_le.trans hW_le_V)

theorem mc_ge_of_oneSlack_closure {d r₁ : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    (Vstar : Submodule (ZMod 2) (F2Fun d))
    (hAff : affineSubspace d ≤ Vstar)
    (hClosed : IsMulClosedIn (ambientSubspace F) Vstar)
    (hProper : ¬ ambientSubspace F ≤ Vstar)
    (hIndep : Module.finrank (ZMod 2) (ambientSubspace F) = d + 1 + r₁)
    (hOneSlack : ∀ u ∈ Vstar, ∀ v ∈ Vstar, u * v ∉ ambientSubspace F →
      ∃ W : Submodule (ZMod 2) (F2Fun d),
        Vstar ⊔ Submodule.span (ZMod 2) {u * v} ≤ W ∧
        IsMulClosedIn (ambientSubspace F ⊔ Submodule.span (ZMod 2) {u * v}) W ∧
        ¬ ambientSubspace F ≤ W)
    (C : MCCircuit d r₁) (hC : ∀ x, C.eval x = F x) :
    r₁ + 2 ≤ C.mcSize := by
  have hge1 : r₁ + 1 ≤ C.mcSize :=
    mc_ge_of_mulClosed_proper F Vstar hAff hClosed hProper hIndep C hC
  by_contra hlt
  have hsz : C.mcSize = r₁ + 1 := by omega
  have hA_le : ambientSubspace F ≤ mcProgramWireSpace C.program :=
    ambientSubspace_le_wireSpace F C hC
  have hex : ∃ k : ℕ, ∃ hk : k < C.mcSize, mcProgramGateFuns C.program ⟨k, hk⟩ ∉ Vstar := by
    by_contra hall; push Not at hall
    have hW_le : mcProgramWireSpace C.program ≤ Vstar := by
      apply sup_le hAff; apply Submodule.span_le.mpr
      rintro _ ⟨t, rfl⟩; exact hall t.val t.isLt
    exact hProper (hA_le.trans hW_le)
  classical
  let k₀ : ℕ := Nat.find hex
  obtain ⟨hk₀, hnotV⟩ := Nat.find_spec hex
  have hmin : ∀ s : Fin C.mcSize, s.val < k₀ → mcProgramGateFuns C.program s ∈ Vstar := by
    intro s hs; by_contra hns; exact Nat.find_min hex hs ⟨s.isLt, hns⟩
  let t₀ : Fin C.mcSize := ⟨k₀, hk₀⟩
  let g : F2Fun d := mcProgramGateFuns C.program t₀
  obtain ⟨u, v, hu, hv, hprod⟩ := mcProgram_gate_is_prod_earlier C.program t₀
  have hpre : affineSubspace d ⊔
      Submodule.span (ZMod 2) (Set.image (mcProgramGateFuns C.program) {s : Fin C.mcSize | s.val < t₀.val}) ≤
      Vstar := by
    apply sup_le hAff; apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩; exact hmin s hs
  have huV : u ∈ Vstar := hpre hu
  have hvV : v ∈ Vstar := hpre hv
  have hg_not_A : g ∉ ambientSubspace F := by
    intro hgA
    have : g ∈ Vstar := by rw [show g = u * v from hprod]; exact hClosed u huV v hvV (by rwa [← hprod])
    exact hnotV this
  have hAg_le : ambientSubspace F ⊔ Submodule.span (ZMod 2) {g} ≤ mcProgramWireSpace C.program := by
    apply sup_le hA_le
    rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨t₀, rfl⟩)
  have hAg_rk : Module.finrank (ZMod 2) ↥(ambientSubspace F ⊔ Submodule.span (ZMod 2) {g}) = d + 1 + r₁ + 1 := by
    rw [finrank_sup_span_singleton_of_not_mem (ambientSubspace F) hg_not_A, hIndep]
  have hW_rk : Module.finrank (ZMod 2) (mcProgramWireSpace C.program) ≤ d + 1 + (r₁ + 1) := by
    rw [← hsz]; exact finrank_mcProgramWireSpace_le C.program
  have hWire_eq : mcProgramWireSpace C.program = ambientSubspace F ⊔ Submodule.span (ZMod 2) {g} :=
    (Submodule.eq_of_le_of_finrank_le hAg_le (by omega)).symm
  obtain ⟨W, hVW, hWClosed, hWProper⟩ := hOneSlack u huV v hvV (by rwa [← hprod])
  rw [← hprod] at hVW hWClosed
  have hW_le : mcProgramWireSpace C.program ≤ W :=
    all_gates_mem_of_isMulClosedIn C.program (hAff.trans (le_sup_left.trans hVW))
      (le_of_eq hWire_eq) hWClosed
  exact hWProper (hA_le.trans hW_le)

theorem b2_nonlinear_ge_of_oneSlack_closure {d r₁ : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    (Vstar : Submodule (ZMod 2) (F2Fun d))
    (hAff : affineSubspace d ≤ Vstar)
    (hClosed : IsMulClosedIn (ambientSubspace F) Vstar)
    (hProper : ¬ ambientSubspace F ≤ Vstar)
    (hIndep : Module.finrank (ZMod 2) (ambientSubspace F) = d + 1 + r₁)
    (hOneSlack : ∀ u ∈ Vstar, ∀ v ∈ Vstar, u * v ∉ ambientSubspace F →
      ∃ W : Submodule (ZMod 2) (F2Fun d),
        Vstar ⊔ Submodule.span (ZMod 2) {u * v} ≤ W ∧
        IsMulClosedIn (ambientSubspace F ⊔ Submodule.span (ZMod 2) {u * v}) W ∧
        ¬ ambientSubspace F ≤ W)
    (C : B2Circuit d r₁) (hC : ∀ x, C.eval x = F x) :
    r₁ + 2 ≤ C.nonlinearGateCount := by
  let M : MCCircuit d r₁ := b2Circuit_to_mcCircuit C
  have hM : ∀ x, M.eval x = F x := fun x => (b2Circuit_to_mcCircuit_eval C x).trans (hC x)
  have h := mc_ge_of_oneSlack_closure F Vstar hAff hClosed hProper hIndep hOneSlack M hM
  rwa [b2Circuit_to_mcCircuit_mcSize] at h

/-! ### 2.1 Bitmask Helpers -/

def maskOfNat (r₁ x : ℕ) : Fin r₁ → ZMod 2 :=
  fun r => boolToZ2 (x.testBit r.val)

def natOfMask {r₁ : ℕ} (m : Fin r₁ → ZMod 2) : ℕ :=
  ∑ r : Fin r₁, if m r = 1 then 2 ^ r.val else 0

def parityBits (r₁ z : ℕ) : Bool :=
  (List.range r₁).foldl (fun acc i => xor acc (z.testBit i)) false

private theorem sum_pow_two_fin (n : ℕ) : (∑ r : Fin n, 2 ^ r.val) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      calc (∑ i : Fin k, 2 ^ i.val) + 2 ^ k + 1
          = ((∑ i : Fin k, 2 ^ i.val) + 1) + 2 ^ k := by omega
        _ = 2 ^ k + 2 ^ k := by rw [ih]
        _ = 2 ^ (k + 1) := by ring

theorem natOfMask_lt {r₁ : ℕ} (m : Fin r₁ → ZMod 2) : natOfMask m < 2 ^ r₁ := by
  have hle : natOfMask m ≤ ∑ r : Fin r₁, 2 ^ r.val := by
    unfold natOfMask; refine Finset.sum_le_sum fun r _ => ?_
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have hsum := sum_pow_two_fin r₁; omega

theorem testBit_natOfMask {r₁ : ℕ} (m : Fin r₁ → ZMod 2) (j : Fin r₁) :
    (natOfMask m).testBit j.val = decide (m j = 1) := by
  have hsum_rec : ∀ (n : ℕ) (f : Fin n → Bool) (k : ℕ),
      (∑ r : Fin n, if f r then 2 ^ r.val else 0).testBit k =
        if h : k < n then f ⟨k, h⟩ else false := by
    intro n
    induction n with
    | zero => intro f k; simp
    | succ n ih =>
        intro f k
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
        set S := ∑ r : Fin n, if f r.castSucc then 2 ^ r.val else 0
        have hSlt : S < 2 ^ n := by
          have h1 : S ≤ ∑ r : Fin n, 2 ^ r.val := Finset.sum_le_sum fun r _ => by
            split_ifs
            · exact le_rfl
            · exact Nat.zero_le _
          have h2 := sum_pow_two_fin n; omega
        by_cases hkn : k < n
        · have hkn1 : k < n + 1 := by omega
          simp only [hkn1, ↓reduceDIte]
          cases hlast : f (Fin.last n)
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            rw [ih (fun r => f r.castSucc) k]; simp [hkn]
          · simp only [↓reduceIte]
            have hbit : (S + 2 ^ n).testBit k = S.testBit k := by
              rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
              have hd : 2 ^ n = 2 ^ (n - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
              rw [hd, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
              have hdiv2 : 2 ^ (n - k) % 2 = 0 := by
                have hpos : 1 ≤ n - k := by omega
                have h2 : 2 ^ (n - k) = 2 * 2 ^ (n - k - 1) := by
                  rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hpos]
                rw [h2]; omega
              simp [Nat.add_mod, hdiv2]
            rw [hbit, ih (fun r => f r.castSucc) k]; simp [hkn]
        · by_cases hkeq : k = n
          · subst hkeq
            have hlt1 : k < k + 1 := Nat.lt_succ_self k
            simp only [hlt1, ↓reduceDIte]
            have hSdiv : S / 2 ^ k = 0 := Nat.div_eq_of_lt hSlt
            have hfk : (⟨k, hlt1⟩ : Fin (k + 1)) = Fin.last k := rfl
            rw [hfk]
            cases hlast : f (Fin.last k)
            · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hSdiv]; rfl
            · simp only [↓reduceIte]
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
                Nat.add_div_right _ (Nat.pow_pos (by decide : 0 < 2)), hSdiv]
              rfl
          · have hgt : ¬ (k < n + 1) := by omega
            simp only [hgt, ↓reduceDIte]
            have htot : S + (if f (Fin.last n) then 2 ^ n else 0) < 2 ^ k := by
              have hle2 : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
              have h2n : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
              split_ifs <;> omega
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt htot]; rfl
  have h := hsum_rec r₁ (fun r => decide (m r = 1)) j.val
  simp only [j.isLt, ↓reduceDIte] at h
  simpa [natOfMask] using h

theorem maskOfNat_natOfMask {r₁ : ℕ} (m : Fin r₁ → ZMod 2) :
    maskOfNat r₁ (natOfMask m) = m := by
  funext j; unfold maskOfNat; rw [testBit_natOfMask]
  rcases z2_eq_0_or_1 (m j) with h | h <;> simp [h, boolToZ2]

theorem natOfMask_maskOfNat {r₁ x : ℕ} (hx : x < 2 ^ r₁) :
    natOfMask (maskOfNat r₁ x) = x := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < r₁
  · have h := testBit_natOfMask (maskOfNat r₁ x) ⟨k, hk⟩
    rw [h]; unfold maskOfNat; cases x.testBit k <;> decide
  · have h1 : (natOfMask (maskOfNat r₁ x)).testBit k = false :=
      Nat.testBit_lt_two_pow ((natOfMask_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : x.testBit k = false :=
      Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1, h2]

theorem parityBits_eq_sum (r₁ z : ℕ) :
    boolToZ2 (parityBits r₁ z) = ∑ r : Fin r₁, boolToZ2 (z.testBit r.val) := by
  have hfold : ∀ (l : List ℕ) (acc : Bool),
      boolToZ2 (l.foldl (fun a i => xor a (z.testBit i)) acc) =
      boolToZ2 acc + (l.map (fun i => boolToZ2 (z.testBit i))).sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons a t ih =>
        intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih, boolToZ2_xor]; ring
  unfold parityBits
  rw [hfold, show boolToZ2 false = 0 from rfl, zero_add]
  have hr : List.range r₁ = (List.finRange r₁).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [hr, List.map_map, Fin.sum_univ_def]; rfl

theorem dotProduct_maskOfNat {r₁ : ℕ} (x y : ℕ) :
    dotProduct (maskOfNat r₁ x) (maskOfNat r₁ y) = boolToZ2 (parityBits r₁ (x &&& y)) := by
  rw [parityBits_eq_sum]; unfold dotProduct maskOfNat
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Nat.testBit_and]; cases x.testBit r.val <;> cases y.testBit r.val <;> decide

/-! ## Section 3: Theorem 33.1 (`mc_ge_of_homomorphism_drop_by_one`) & Symmetry Orbit Pullbacks -/

/-- A Boolean map `φ : (Fin d' → Bool) → (Fin d → Bool)` is affine if every coordinate is affine. -/
def IsAffineMap {d' d : ℕ} (φ : (Fin d' → Bool) → (Fin d → Bool)) : Prop :=
  ∀ i : Fin d, (fun y : Fin d' → Bool => boolToZ2 (φ y i)) ∈ affineSubspace d'

/-- Pointwise pullback `f ∘ φ` along `φ`. -/
def pullbackFun {d' d : ℕ} (φ : (Fin d' → Bool) → (Fin d → Bool)) (f : F2Fun d) : F2Fun d' :=
  fun y => f (φ y)

/-- Pullback as a `ZMod 2`-linear map `F2Fun d →ₗ[ZMod 2] F2Fun d'`. -/
def pullbackLinMap {d' d : ℕ} (φ : (Fin d' → Bool) → (Fin d → Bool)) :
    F2Fun d →ₗ[ZMod 2] F2Fun d' where
  toFun := pullbackFun φ
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

@[simp] theorem pullbackFun_mul {d' d : ℕ} (φ : (Fin d' → Bool) → (Fin d → Bool))
    (u v : F2Fun d) :
    pullbackFun φ (u * v) = pullbackFun φ u * pullbackFun φ v := rfl

@[simp] theorem pullbackFun_add {d' d : ℕ} (φ : (Fin d' → Bool) → (Fin d → Bool))
    (u v : F2Fun d) :
    pullbackFun φ (u + v) = pullbackFun φ u + pullbackFun φ v := rfl

theorem pullbackFun_mem_affineSubspace {d' d : ℕ} {φ : (Fin d' → Bool) → (Fin d → Bool)}
    (hφ : IsAffineMap φ) {a : F2Fun d} (ha : a ∈ affineSubspace d) :
    pullbackFun φ a ∈ affineSubspace d' :=
  comp_mem_affineSubspace_of_affine φ hφ ha

theorem pullbackFun_mem_polySubspace {d' d k : ℕ} {φ : (Fin d' → Bool) → (Fin d → Bool)}
    (hφ : IsAffineMap φ) {f : F2Fun d} (hf : f ∈ polySubspace d k) :
    pullbackFun φ f ∈ polySubspace d' k :=
  comp_mem_polySubspace_of_affine φ hφ hf

/-- Exact characterization of `ambientSubspace (F ∘ φ)` via pullback: for any affine map `φ`,
`ambientSubspace (fun y => F (φ y)) = affineSubspace d' ⊔ (ambientSubspace F).map (pullbackLinMap φ)`. -/
theorem ambientSubspace_comp_eq {d' d r₁ : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    {φ : (Fin d' → Bool) → (Fin d → Bool)} (hφ : IsAffineMap φ) :
    ambientSubspace (fun y => F (φ y)) =
      affineSubspace d' ⊔ (ambientSubspace F).map (pullbackLinMap φ) := by
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    refine Submodule.mem_sup_right ?_
    exact ⟨boolFunToZ2 (fun x => F x j),
      Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩), rfl⟩
  · apply sup_le le_sup_left
    rintro _ ⟨f, hf, rfl⟩
    rcases Submodule.mem_sup.mp hf with ⟨a, ha, q, hq, rfl⟩
    rw [map_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (pullbackFun_mem_affineSubspace hφ ha)) ?_
    refine Submodule.span_induction
      (p := fun u _ => pullbackLinMap φ u ∈ ambientSubspace (fun y => F (φ y)))
      ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨j, rfl⟩
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
    · simp
    · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
    · intro r u _ hu; rw [map_smul]; exact Submodule.smul_mem _ r hu

/-- **1-Slack Sealing Predicate (`IsOneSlackSealed A`):**
`A ≤ polySubspace d 2` contains `affineSubspace d`, strictly exceeds `rk2Closure A`, and every
single-gate escape `u * v ∉ A` (`u, v ∈ rk2Closure A`) admits a proper trap subspace `W`
containing `rk2Closure A ⊔ span {u * v}` that is multiplicatively closed inside `A ⊔ span {u * v}`. -/
def IsOneSlackSealed {d : ℕ} (A : Submodule (ZMod 2) (F2Fun d)) : Prop :=
  affineSubspace d ≤ A ∧
  A ≤ polySubspace d 2 ∧
  ¬ A ≤ rk2Closure A ∧
  ∀ u ∈ rk2Closure A, ∀ v ∈ rk2Closure A, u * v ∉ A →
    ∃ W : Submodule (ZMod 2) (F2Fun d),
      rk2Closure A ⊔ Submodule.span (ZMod 2) {u * v} ≤ W ∧
      IsMulClosedIn (A ⊔ Submodule.span (ZMod 2) {u * v}) W ∧
      ¬ A ≤ W

theorem mc_ge_of_oneSlackSealed {d r₁ : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    (hSeal : IsOneSlackSealed (ambientSubspace F))
    (hIndep : Module.finrank (ZMod 2) (ambientSubspace F) = d + 1 + r₁)
    (C : MCCircuit d r₁) (hC : ∀ x, C.eval x = F x) :
    r₁ + 2 ≤ C.mcSize :=
  mc_ge_of_oneSlack_closure F (rk2Closure (ambientSubspace F)) le_sup_left
    (rk2Closure_isMulClosedIn hSeal.1 hSeal.2.1) hSeal.2.2.1 hIndep hSeal.2.2.2 C hC

theorem b2_nonlinear_ge_of_oneSlackSealed {d r₁ : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    (hSeal : IsOneSlackSealed (ambientSubspace F))
    (hIndep : Module.finrank (ZMod 2) (ambientSubspace F) = d + 1 + r₁)
    (C : B2Circuit d r₁) (hC : ∀ x, C.eval x = F x) :
    r₁ + 2 ≤ C.nonlinearGateCount :=
  b2_nonlinear_ge_of_oneSlack_closure F (rk2Closure (ambientSubspace F)) le_sup_left
    (rk2Closure_isMulClosedIn hSeal.1 hSeal.2.1) hSeal.2.2.1 hIndep hSeal.2.2.2 C hC

/-- **THEOREM 33.1 — Homomorphism Drop-by-1 2-Slack Obstruction (`mc_ge_of_homomorphism_drop_by_one`):**
Suppose `F : (Fin d → Bool) → Fin r₁ → Bool` is quadratic (`ambientSubspace F ≤ polySubspace d 2`)
with `finrank (ambientSubspace F) = d + 1 + r₁` and `¬ ambientSubspace F ≤ rk2Closure (ambientSubspace F)`.
If for EVERY first escape gate `g₁ = u * v ∉ ambientSubspace F` (`u, v ∈ rk2Closure (ambientSubspace F)`),
there exists an affine map `φ : (Fin d' → Bool) → (Fin d → Bool)` such that:
1. `pullbackFun φ (u * v) ∈ rk2Closure (ambientSubspace (F ∘ φ))` (collapsing the first escape gate!), AND
2. `IsOneSlackSealed (ambientSubspace (F ∘ φ))` (sealing the remaining 1-slack!),
then EVERY unrestricted-depth `MCCircuit d r₁` computing `F` satisfies **`r₁ + 3 ≤ C.mcSize`**!
(Requires NO injectivity of `φ` and NO `finrank` calculation on the restricted subspace!) -/
theorem mc_ge_of_homomorphism_drop_by_one {d r₁ : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    (hP2 : ambientSubspace F ≤ polySubspace d 2)
    (hProper : ¬ ambientSubspace F ≤ rk2Closure (ambientSubspace F))
    (hIndep : Module.finrank (ZMod 2) (ambientSubspace F) = d + 1 + r₁)
    (hDrop : ∀ u ∈ rk2Closure (ambientSubspace F), ∀ v ∈ rk2Closure (ambientSubspace F),
      u * v ∉ ambientSubspace F →
      ∃ (d' : ℕ) (φ : (Fin d' → Bool) → (Fin d → Bool)),
        IsAffineMap φ ∧
        pullbackFun φ (u * v) ∈ rk2Closure (ambientSubspace (fun y => F (φ y))) ∧
        IsOneSlackSealed (ambientSubspace (fun y => F (φ y))))
    (C : MCCircuit d r₁) (hC : ∀ x, C.eval x = F x) :
    r₁ + 3 ≤ C.mcSize := by
  by_contra hlt
  have hle2 : C.mcSize ≤ r₁ + 2 := by omega
  set A := ambientSubspace F
  set Vstar := rk2Closure A
  have hAffA : affineSubspace d ≤ A := le_sup_left
  have hClosedA : IsMulClosedIn A Vstar := rk2Closure_isMulClosedIn hAffA hP2
  have hA_le_W : A ≤ mcProgramWireSpace C.program := ambientSubspace_le_wireSpace F C hC
  -- Step 1: Find the first gate `t₀` outside `Vstar = rk2Closure A`.
  have hex : ∃ k : ℕ, ∃ hk : k < C.mcSize, mcProgramGateFuns C.program ⟨k, hk⟩ ∉ Vstar := by
    by_contra hall; push Not at hall
    have hW_le : mcProgramWireSpace C.program ≤ Vstar := by
      apply sup_le le_sup_left; apply Submodule.span_le.mpr
      rintro _ ⟨t, rfl⟩; exact hall t.val t.isLt
    exact hProper (hA_le_W.trans hW_le)
  classical
  let k₀ : ℕ := Nat.find hex
  obtain ⟨hk₀, hnotV⟩ := Nat.find_spec hex
  have hmin : ∀ s : Fin C.mcSize, s.val < k₀ → mcProgramGateFuns C.program s ∈ Vstar := by
    intro s hs; by_contra hns; exact Nat.find_min hex hs ⟨s.isLt, hns⟩
  let t₀ : Fin C.mcSize := ⟨k₀, hk₀⟩
  let g₁ : F2Fun d := mcProgramGateFuns C.program t₀
  obtain ⟨u, v, hu, hv, hprod⟩ := mcProgram_gate_is_prod_earlier C.program t₀
  have hpre : affineSubspace d ⊔
      Submodule.span (ZMod 2) (Set.image (mcProgramGateFuns C.program) {s : Fin C.mcSize | s.val < t₀.val}) ≤
      Vstar := by
    apply sup_le le_sup_left; apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩; exact hmin s hs
  have huV : u ∈ Vstar := hpre hu
  have hvV : v ∈ Vstar := hpre hv
  have hg₁_not_A : g₁ ∉ A := by
    intro hgA
    have : g₁ ∈ Vstar := by rw [show g₁ = u * v from hprod]; exact hClosedA u huV v hvV (by rwa [← hprod])
    exact hnotV this
  -- Step 2: Bound `W = mcProgramWireSpace C.program ≤ A ⊔ span {g₁} ⊔ span {h}` for a single `h`.
  have hAg₁_le : A ⊔ Submodule.span (ZMod 2) {g₁} ≤ mcProgramWireSpace C.program := by
    apply sup_le hA_le_W
    rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨t₀, rfl⟩)
  have hAg₁_rk : Module.finrank (ZMod 2) ↥(A ⊔ Submodule.span (ZMod 2) {g₁}) = d + 1 + r₁ + 1 := by
    rw [finrank_sup_span_singleton_of_not_mem A hg₁_not_A, hIndep]
  have hW_rk : Module.finrank (ZMod 2) (mcProgramWireSpace C.program) ≤ d + 1 + r₁ + 2 := by
    have := finrank_mcProgramWireSpace_le C.program; omega
  have hex_h : ∃ h : F2Fun d, mcProgramWireSpace C.program ≤
      (A ⊔ Submodule.span (ZMod 2) {g₁}) ⊔ Submodule.span (ZMod 2) {h} := by
    by_cases heq : mcProgramWireSpace C.program ≤ A ⊔ Submodule.span (ZMod 2) {g₁}
    · exact ⟨0, heq.trans le_sup_left⟩
    · have hex2 : ∃ h ∈ mcProgramWireSpace C.program, h ∉ A ⊔ Submodule.span (ZMod 2) {g₁} := by
        by_contra hall; push Not at hall; exact heq hall
      rcases hex2 with ⟨h, hhW, hh_not⟩
      have hle_W : (A ⊔ Submodule.span (ZMod 2) {g₁}) ⊔ Submodule.span (ZMod 2) {h} ≤
          mcProgramWireSpace C.program :=
        sup_le hAg₁_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hhW))
      have hrk2 : Module.finrank (ZMod 2)
          ↥((A ⊔ Submodule.span (ZMod 2) {g₁}) ⊔ Submodule.span (ZMod 2) {h}) = d + 1 + r₁ + 2 := by
        rw [finrank_sup_span_singleton_of_not_mem _ hh_not, hAg₁_rk]
      have hEqW := Submodule.eq_of_le_of_finrank_le hle_W (by omega)
      exact ⟨h, le_of_eq hEqW.symm⟩
  rcases hex_h with ⟨h, hW_le_span⟩
  -- Step 3: Pull back along the affine homomorphism `φ` killing `g₁ = u * v`!
  obtain ⟨d', φ, hφ_aff, hg₁_kill, hSeal'⟩ := hDrop u huV v hvV (by rwa [← hprod])
  rw [← hprod] at hg₁_kill
  set A' := ambientSubspace (fun y => F (φ y))
  set Vstar' := rk2Closure A'
  let g' : Fin C.mcSize → F2Fun d' := fun t => pullbackFun φ (mcProgramGateFuns C.program t)
  set W' : Submodule (ZMod 2) (F2Fun d') := affineSubspace d' ⊔ Submodule.span (ZMod 2) (Set.range g')
  -- `A' ≤ W'` because `A ≤ W` and `W.map (pullbackLinMap φ) ≤ W'`.
  have hMapW_le : (mcProgramWireSpace C.program).map (pullbackLinMap φ) ≤ W' := by
    rintro _ ⟨w, hw, rfl⟩
    rcases Submodule.mem_sup.mp hw with ⟨a, ha, q, hq, rfl⟩
    rw [map_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (pullbackFun_mem_affineSubspace hφ_aff ha)) ?_
    refine Submodule.span_induction (p := fun z _ => pullbackLinMap φ z ∈ W') ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨t, rfl⟩; exact Submodule.mem_sup_right (Submodule.subset_span ⟨t, rfl⟩)
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro r x _ hx; rw [map_smul]; exact Submodule.smul_mem _ r hx
  have hA'_le_W' : A' ≤ W' := by
    dsimp only [A']
    rw [ambientSubspace_comp_eq F hφ_aff]
    exact sup_le le_sup_left ((Submodule.map_mono hA_le_W).trans hMapW_le)
  -- `W' ≤ A' ⊔ span {pullbackFun φ h}` because `g₁` collapses into `Vstar' ≤ A'`!
  have hW'_le_1slack : W' ≤ A' ⊔ Submodule.span (ZMod 2) {pullbackFun φ h} := by
    apply sup_le (hSeal'.1.trans le_sup_left)
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    have htW : mcProgramGateFuns C.program t ∈
        (A ⊔ Submodule.span (ZMod 2) {g₁}) ⊔ Submodule.span (ZMod 2) {h} :=
      hW_le_span (Submodule.mem_sup_right (Submodule.subset_span ⟨t, rfl⟩))
    rcases Submodule.mem_sup.mp htW with ⟨x1, hx1, x2, hx2, heq⟩
    rcases Submodule.mem_sup.mp hx1 with ⟨a, haA, s1, hs1, rfl⟩
    rcases Submodule.mem_span_singleton.mp hs1 with ⟨c1, rfl⟩
    rcases Submodule.mem_span_singleton.mp hx2 with ⟨c2, rfl⟩
    have hg'eq : g' t = pullbackFun φ a + c1 • pullbackFun φ g₁ + c2 • pullbackFun φ h := by
      funext y; simp only [g', pullbackFun, ← heq, Pi.add_apply, Pi.smul_apply]
    rw [hg'eq]
    have haA' : pullbackFun φ a ∈ A' := by
      dsimp only [A']
      rw [ambientSubspace_comp_eq F hφ_aff]
      exact Submodule.mem_sup_right ⟨a, haA, rfl⟩
    have hg1A' : pullbackFun φ g₁ ∈ A' := rk2Closure_le hSeal'.1 hg₁_kill
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left haA')
      (Submodule.mem_sup_left (Submodule.smul_mem _ c1 hg1A')))
      (Submodule.mem_sup_right (Submodule.smul_mem _ c2 (Submodule.subset_span (Set.mem_singleton _))))
  -- Step 4: Find the FIRST pulled-back gate `t₁` outside `Vstar' = rk2Closure A'`!
  have hex' : ∃ k : ℕ, ∃ hk : k < C.mcSize, g' ⟨k, hk⟩ ∉ Vstar' := by
    by_contra hall; push Not at hall
    have hW'_le : W' ≤ Vstar' := by
      apply sup_le le_sup_left; apply Submodule.span_le.mpr
      rintro _ ⟨t, rfl⟩; exact hall t.val t.isLt
    exact hSeal'.2.2.1 (hA'_le_W'.trans hW'_le)
  let k₁ : ℕ := Nat.find hex'
  obtain ⟨hk₁, hnotV'⟩ := Nat.find_spec hex'
  have hmin' : ∀ s : Fin C.mcSize, s.val < k₁ → g' s ∈ Vstar' := by
    intro s hs; by_contra hns; exact Nat.find_min hex' hs ⟨s.isLt, hns⟩
  let t₁ : Fin C.mcSize := ⟨k₁, hk₁⟩
  obtain ⟨u₁, v₁, hu₁, hv₁, hprod₁⟩ := mcProgram_gate_is_prod_earlier C.program t₁
  have hpull_pre : ∀ z,
      z ∈ affineSubspace d ⊔ Submodule.span (ZMod 2)
        (Set.image (mcProgramGateFuns C.program) {s : Fin C.mcSize | s.val < t₁.val}) →
      pullbackFun φ z ∈ Vstar' := by
    intro z hz
    rcases Submodule.mem_sup.mp hz with ⟨a, ha, q, hq, rfl⟩
    rw [pullbackFun_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (pullbackFun_mem_affineSubspace hφ_aff ha)) ?_
    refine Submodule.span_induction (p := fun w _ => pullbackFun φ w ∈ Vstar') ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨s, hs, rfl⟩; exact hmin' s hs
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
    · intro r x _ hx; exact Submodule.smul_mem _ r hx
  have hu₁' : pullbackFun φ u₁ ∈ Vstar' := hpull_pre u₁ hu₁
  have hv₁' : pullbackFun φ v₁ ∈ Vstar' := hpull_pre v₁ hv₁
  have hg't₁_prod : g' t₁ = pullbackFun φ u₁ * pullbackFun φ v₁ := by
    change pullbackFun φ (mcProgramGateFuns C.program t₁) = _; rw [hprod₁]; rfl
  have hg't₁_not_A' : g' t₁ ∉ A' := by
    intro hmem
    have hcl := rk2Closure_isMulClosedIn hSeal'.1 hSeal'.2.1
    have : g' t₁ ∈ Vstar' := by rw [hg't₁_prod]; exact hcl _ hu₁' _ hv₁' (by rwa [← hg't₁_prod])
    exact hnotV' this
  -- Since `g' t₁ ∈ W' ≤ A' ⊔ span {h'}` and `g' t₁ ∉ A'`, `h' ∈ A' ⊔ span {g' t₁}` so `W' ≤ A' ⊔ span {g' t₁}`!
  have hW'_le_g1 : W' ≤ A' ⊔ Submodule.span (ZMod 2) {g' t₁} := by
    have ht1_mem : g' t₁ ∈ A' ⊔ Submodule.span (ZMod 2) {pullbackFun φ h} :=
      hW'_le_1slack (Submodule.mem_sup_right (Submodule.subset_span ⟨t₁, rfl⟩))
    rcases Submodule.mem_sup.mp ht1_mem with ⟨a', ha', sh', hsh', heq⟩
    rcases Submodule.mem_span_singleton.mp hsh' with ⟨c, rfl⟩
    rcases z2_eq_0_or_1 c with rfl | rfl
    · rw [zero_smul, add_zero] at heq; exact absurd (heq ▸ ha') hg't₁_not_A'
    · rw [one_smul] at heq
      have hh'_mem : pullbackFun φ h ∈ A' ⊔ Submodule.span (ZMod 2) {g' t₁} := by
        have hh'_eq : pullbackFun φ h = a' + g' t₁ := by
          have hadd := congrArg (a' + ·) heq
          simpa [← add_assoc, f2fun_add_self] using hadd
        rw [hh'_eq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left ha')
          (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
      exact hW'_le_1slack.trans (sup_le le_sup_left
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hh'_mem)))
  -- Step 5: Apply `IsOneSlackSealed A'` to `pullbackFun φ u₁ * pullbackFun φ v₁ = g' t₁`!
  obtain ⟨W_trap, hVW_trap, hTrapClosed, hTrapProper⟩ :=
    hSeal'.2.2.2 (pullbackFun φ u₁) hu₁' (pullbackFun φ v₁) hv₁' (by rwa [← hg't₁_prod])
  rw [← hg't₁_prod] at hVW_trap hTrapClosed
  have hAff_trap : affineSubspace d' ≤ W_trap :=
    le_sup_left.trans (le_sup_left.trans hVW_trap)
  -- By strong induction on gate index, EVERY pulled-back gate `g' t` lies in `W_trap`!
  have hall_trap : ∀ t : Fin C.mcSize, g' t ∈ W_trap := by
    intro t
    induction ht : t.val using Nat.strong_induction_on generalizing t with
    | ind k ih =>
        obtain ⟨ut, vt, hut, hvt, hpt⟩ := mcProgram_gate_is_prod_earlier C.program t
        have hpull_t : ∀ z,
            z ∈ affineSubspace d ⊔ Submodule.span (ZMod 2)
              (Set.image (mcProgramGateFuns C.program) {s : Fin C.mcSize | s.val < t.val}) →
            pullbackFun φ z ∈ W_trap := by
          intro z hz
          rcases Submodule.mem_sup.mp hz with ⟨a, ha, q, hq, rfl⟩
          rw [pullbackFun_add]
          refine Submodule.add_mem _ (hAff_trap (pullbackFun_mem_affineSubspace hφ_aff ha)) ?_
          refine Submodule.span_induction (p := fun w _ => pullbackFun φ w ∈ W_trap) ?_ ?_ ?_ ?_ hq
          · rintro _ ⟨s, hs, rfl⟩; exact ih s.val (by rw [← ht]; exact hs) s rfl
          · exact Submodule.zero_mem _
          · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
          · intro r x _ hx; exact Submodule.smul_mem _ r hx
        have hmem_top : g' t ∈ A' ⊔ Submodule.span (ZMod 2) {g' t₁} :=
          hW'_le_g1 (Submodule.mem_sup_right (Submodule.subset_span ⟨t, rfl⟩))
        have hprod_t : g' t = pullbackFun φ ut * pullbackFun φ vt := by
          change pullbackFun φ (mcProgramGateFuns C.program t) = _; rw [hpt]; rfl
        rw [hprod_t] at hmem_top ⊢
        exact hTrapClosed _ (hpull_t ut hut) _ (hpull_t vt hvt) hmem_top
  have hW'_le_trap : W' ≤ W_trap := by
    apply sup_le hAff_trap
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩; exact hall_trap t
  exact hTrapProper (hA'_le_W'.trans hW'_le_trap)

/-- Full-`B₂` nonlinear-gate transfer of Theorem 33.1 (`mc_ge_of_homomorphism_drop_by_one`). -/
theorem b2_nonlinear_ge_of_homomorphism_drop_by_one {d r₁ : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    (hP2 : ambientSubspace F ≤ polySubspace d 2)
    (hProper : ¬ ambientSubspace F ≤ rk2Closure (ambientSubspace F))
    (hIndep : Module.finrank (ZMod 2) (ambientSubspace F) = d + 1 + r₁)
    (hDrop : ∀ u ∈ rk2Closure (ambientSubspace F), ∀ v ∈ rk2Closure (ambientSubspace F),
      u * v ∉ ambientSubspace F →
      ∃ (d' : ℕ) (φ : (Fin d' → Bool) → (Fin d → Bool)),
        IsAffineMap φ ∧
        pullbackFun φ (u * v) ∈ rk2Closure (ambientSubspace (fun y => F (φ y))) ∧
        IsOneSlackSealed (ambientSubspace (fun y => F (φ y))))
    (C : B2Circuit d r₁) (hC : ∀ x, C.eval x = F x) :
    r₁ + 3 ≤ C.nonlinearGateCount := by
  let M : MCCircuit d r₁ := b2Circuit_to_mcCircuit C
  have hM : ∀ x, M.eval x = F x := fun x => (b2Circuit_to_mcCircuit_eval C x).trans (hC x)
  have h := mc_ge_of_homomorphism_drop_by_one F hP2 hProper hIndep hDrop M hM
  rwa [b2Circuit_to_mcCircuit_mcSize] at h

/-! ### 3.1 Translation Invariance, Symmetry Invariance, & Affine Orbit Pullbacks -/

def xorVec {d : ℕ} (x₀ x : Fin d → Bool) : Fin d → Bool :=
  fun i => xor (x₀ i) (x i)

theorem isAffineMap_xorVec {d : ℕ} (x₀ : Fin d → Bool) : IsAffineMap (xorVec x₀) := by
  intro i
  have heq : (fun y : Fin d → Bool => boolToZ2 (xorVec x₀ y i)) =
      constFun (boolToZ2 (x₀ i)) + (fun y => boolToZ2 (y i)) := by
    funext y; simp [xorVec, boolToZ2_xor, constFun]
  rw [heq]
  exact Submodule.add_mem _ (constFun_mem_affineSubspace _) (coord_mem_affineSubspace d i)

/-- Shifting any degree-`≤ 2` Boolean function by a constant vector `x₀` changes it only by an
affine function! -/
theorem quad_shift_sub_mem_affine {d : ℕ} (x₀ : Fin d → Bool) {f : F2Fun d}
    (hf : f ∈ polySubspace d 2) :
    pullbackFun (xorVec x₀) f + f ∈ affineSubspace d := by
  refine Submodule.span_induction
    (p := fun u _ => pullbackFun (xorVec x₀) u + u ∈ affineSubspace d) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp h0
      subst hS0
      have hz : pullbackFun (xorVec x₀) (monomialEvalZ2 (∅ : Finset (Fin d))) +
          monomialEvalZ2 (∅ : Finset (Fin d)) = 0 := by
        funext x; simp [pullbackFun, monomialEvalZ2, z2_add_self]
      rw [hz]; exact Submodule.zero_mem _
    · rcases Finset.card_eq_one.mp h1 with ⟨i, rfl⟩
      have hc : pullbackFun (xorVec x₀) (monomialEvalZ2 ({i} : Finset (Fin d))) +
          monomialEvalZ2 ({i} : Finset (Fin d)) = constFun (boolToZ2 (x₀ i)) := by
        funext x
        simp only [Pi.add_apply, pullbackFun, monomialEvalZ2_singleton, xorVec, boolToZ2_xor, constFun]
        have h2 : (2 : ZMod 2) = 0 := by decide
        calc boolToZ2 (x₀ i) + boolToZ2 (x i) + boolToZ2 (x i)
            = boolToZ2 (x₀ i) + (2 : ZMod 2) * boolToZ2 (x i) := by ring
          _ = boolToZ2 (x₀ i) := by rw [h2, zero_mul, add_zero]
      rw [hc]; exact constFun_mem_affineSubspace _
    · rcases Finset.card_eq_two.mp h2 with ⟨i, j, hij, rfl⟩
      have ha : pullbackFun (xorVec x₀) (monomialEvalZ2 ({i, j} : Finset (Fin d))) +
          monomialEvalZ2 ({i, j} : Finset (Fin d)) =
          constFun (boolToZ2 (x₀ i) * boolToZ2 (x₀ j)) +
          boolToZ2 (x₀ i) • (fun x => boolToZ2 (x j)) +
          boolToZ2 (x₀ j) • (fun x => boolToZ2 (x i)) := by
        funext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pullbackFun, monomialEvalZ2_pair hij,
          xorVec, boolToZ2_xor, constFun]
        have h2 : (2 : ZMod 2) = 0 := by decide
        calc (boolToZ2 (x₀ i) + boolToZ2 (x i)) * (boolToZ2 (x₀ j) + boolToZ2 (x j)) +
              boolToZ2 (x i) * boolToZ2 (x j)
            = boolToZ2 (x₀ i) * boolToZ2 (x₀ j) + boolToZ2 (x₀ i) * boolToZ2 (x j) +
              boolToZ2 (x₀ j) * boolToZ2 (x i) + (2 : ZMod 2) * (boolToZ2 (x i) * boolToZ2 (x j)) := by ring
          _ = boolToZ2 (x₀ i) * boolToZ2 (x₀ j) + boolToZ2 (x₀ i) * boolToZ2 (x j) +
              boolToZ2 (x₀ j) * boolToZ2 (x i) := by rw [h2, zero_mul, add_zero]
      rw [ha]
      exact Submodule.add_mem _ (Submodule.add_mem _ (constFun_mem_affineSubspace _)
        (Submodule.smul_mem _ _ (coord_mem_affineSubspace d j)))
        (Submodule.smul_mem _ _ (coord_mem_affineSubspace d i))
  · have hz : pullbackFun (xorVec x₀) (0 : F2Fun d) + 0 = 0 := by funext x; simp [pullbackFun]
    rw [hz]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv
    have heq : pullbackFun (xorVec x₀) (u + v) + (u + v) =
        (pullbackFun (xorVec x₀) u + u) + (pullbackFun (xorVec x₀) v + v) := by
      funext x; simp [pullbackFun]; ring
    rw [heq]; exact Submodule.add_mem _ hu hv
  · intro r u _ hu
    have heq : pullbackFun (xorVec x₀) (r • u) + (r • u) =
        r • (pullbackFun (xorVec x₀) u + u) := by
      funext x; simp [pullbackFun, mul_add]
    rw [heq]; exact Submodule.smul_mem _ r hu

/-- **Exact Translation Invariance (`ambientSubspace_comp_xor`):**
For any quadratic `F`, translating the inputs by `x₀` leaves `ambientSubspace F` unchanged! -/
theorem ambientSubspace_comp_xor {d r₁ : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    (hP2 : ambientSubspace F ≤ polySubspace d 2) (x₀ : Fin d → Bool) :
    ambientSubspace (fun x => F (xorVec x₀ x)) = ambientSubspace F := by
  have hle : ∀ (G : (Fin d → Bool) → Fin r₁ → Bool)
      (_hG : ambientSubspace G ≤ polySubspace d 2) (y₀ : Fin d → Bool),
      ambientSubspace (fun x => G (xorVec y₀ x)) ≤ ambientSubspace G := fun G hG y₀ => by
    apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hjA : boolFunToZ2 (fun x => G x j) ∈ ambientSubspace G :=
      Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
    have hdiff := quad_shift_sub_mem_affine y₀ (hG hjA)
    have heq : boolFunToZ2 (fun x => G (xorVec y₀ x) j) =
        (pullbackFun (xorVec y₀) (boolFunToZ2 (fun x => G x j)) + boolFunToZ2 (fun x => G x j)) +
        boolFunToZ2 (fun x => G x j) := by
      funext x; simp [boolFunToZ2, pullbackFun, add_assoc, z2_add_self]
    change boolFunToZ2 (fun x => G (xorVec y₀ x) j) ∈ ambientSubspace G
    rw [heq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hdiff) hjA
  apply le_antisymm (hle F hP2 x₀)
  have hback : ambientSubspace F =
      ambientSubspace (fun x => F (xorVec x₀ (xorVec x₀ x))) := by
    congr 1; funext x; congr 1; funext i; unfold xorVec; cases x₀ i <;> cases x i <;> rfl
  rw [hback]
  exact hle (fun x => F (xorVec x₀ x)) ((hle F hP2 x₀).trans hP2) x₀

/-- **Invariance of `IsOneSlackSealed` under Affine Bijections (`isOneSlackSealed_of_affine_equiv`):**
If `T : (Fin d → Bool) → (Fin d → Bool)` is an affine bijection with affine inverse `Tinv`
mapping `A₁` onto `A₂` via `pullbackFun`, then `IsOneSlackSealed A₂ → IsOneSlackSealed A₁`. -/
theorem isOneSlackSealed_of_affine_equiv {d : ℕ}
    {A₁ A₂ : Submodule (ZMod 2) (F2Fun d)}
    (T Tinv : (Fin d → Bool) → (Fin d → Bool))
    (hTTinv : ∀ x, T (Tinv x) = x) (hTinvT : ∀ x, Tinv (T x) = x)
    (hT_aff : IsAffineMap T) (hTinv_aff : IsAffineMap Tinv)
    (hA_iff : ∀ f : F2Fun d, f ∈ A₂ ↔ pullbackFun T f ∈ A₁)
    (hSeal : IsOneSlackSealed A₂) :
    IsOneSlackSealed A₁ := by
  have hA1_iff : ∀ g : F2Fun d, g ∈ A₁ ↔ pullbackFun Tinv g ∈ A₂ := fun g => by
    rw [hA_iff]
    have heq : pullbackFun T (pullbackFun Tinv g) = g := by
      funext x; simp [pullbackFun, hTinvT]
    rw [heq]
  have hAff_iff : ∀ g : F2Fun d, g ∈ affineSubspace d ↔ pullbackFun Tinv g ∈ affineSubspace d := fun g =>
    ⟨fun h => pullbackFun_mem_affineSubspace hTinv_aff h, fun h => by
      have heq : g = pullbackFun T (pullbackFun Tinv g) := by funext x; simp [pullbackFun, hTinvT]
      rw [heq]; exact pullbackFun_mem_affineSubspace hT_aff h⟩
  have hRk2_map : ∀ g : F2Fun d, g ∈ rk2Closure A₁ ↔ pullbackFun Tinv g ∈ rk2Closure A₂ := by
    have hdir : ∀ {B₁ B₂ : Submodule (ZMod 2) (F2Fun d)} (ψ : (Fin d → Bool) → (Fin d → Bool)),
        IsAffineMap ψ → (∀ f ∈ B₁, pullbackFun ψ f ∈ B₂) →
        ∀ g ∈ rk2Closure B₁, pullbackFun ψ g ∈ rk2Closure B₂ := by
      intro B₁ B₂ ψ hψ hB g hg
      rcases Submodule.mem_sup.mp hg with ⟨a, ha, q, hq, rfl⟩
      rw [pullbackFun_add]
      refine Submodule.add_mem _ (Submodule.mem_sup_left (pullbackFun_mem_affineSubspace hψ ha)) ?_
      refine Submodule.span_induction (p := fun u _ => pullbackFun ψ u ∈ rk2Closure B₂) ?_ ?_ ?_ ?_ hq
      · rintro f ⟨hfB, a, b, ha, hb, rfl⟩
        exact Submodule.mem_sup_right (Submodule.subset_span
          ⟨hB _ hfB, pullbackFun ψ a, pullbackFun ψ b,
           pullbackFun_mem_affineSubspace hψ ha, pullbackFun_mem_affineSubspace hψ hb, rfl⟩)
      · exact Submodule.zero_mem _
      · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
      · intro r x _ hx; exact Submodule.smul_mem _ r hx
    intro g
    constructor
    · exact hdir Tinv hTinv_aff (fun f hf => (hA1_iff f).mp hf) g
    · intro h
      have heq : g = pullbackFun T (pullbackFun Tinv g) := by funext x; simp [pullbackFun, hTinvT]
      rw [heq]
      exact hdir T hT_aff (fun f hf => (hA_iff f).mp hf) _ h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha; rw [hA1_iff]; exact hSeal.1 ((hAff_iff a).mp ha)
  · intro g hg
    have hg2 : pullbackFun Tinv g ∈ polySubspace d 2 := hSeal.2.1 ((hA1_iff g).mp hg)
    have heq : g = pullbackFun T (pullbackFun Tinv g) := by funext x; simp [pullbackFun, hTinvT]
    rw [heq]; exact pullbackFun_mem_polySubspace hT_aff hg2
  · intro hle; apply hSeal.2.2.1; intro f hf
    have h1 : pullbackFun T f ∈ rk2Closure A₁ := hle ((hA_iff f).mp hf)
    have h2 := (hRk2_map (pullbackFun T f)).mp h1
    have heq : pullbackFun Tinv (pullbackFun T f) = f := by funext x; simp [pullbackFun, hTTinv]
    rwa [heq] at h2
  · intro u hu v hv huv_not
    have hu' := (hRk2_map u).mp hu
    have hv' := (hRk2_map v).mp hv
    have huv_not' : pullbackFun Tinv u * pullbackFun Tinv v ∉ A₂ := by
      intro hmem; apply huv_not
      rw [hA1_iff]; exact hmem
    obtain ⟨W₂, hVW₂, hCl₂, hProp₂⟩ := hSeal.2.2.2 _ hu' _ hv' huv_not'
    let W₁ : Submodule (ZMod 2) (F2Fun d) := W₂.comap (pullbackLinMap Tinv)
    refine ⟨W₁, ?_, ?_, ?_⟩
    · apply sup_le
      · intro x hx; exact hVW₂ (Submodule.mem_sup_left ((hRk2_map x).mp hx))
      · rw [Submodule.span_singleton_le_iff_mem]
        exact hVW₂ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
    · intro x hx y hy hxy
      have hxy' : pullbackFun Tinv x * pullbackFun Tinv y ∈
          A₂ ⊔ Submodule.span (ZMod 2) {pullbackFun Tinv u * pullbackFun Tinv v} := by
        rcases Submodule.mem_sup.mp hxy with ⟨a, ha, s, hs, heq⟩
        rcases Submodule.mem_span_singleton.mp hs with ⟨c, rfl⟩
        have hpeq : pullbackFun Tinv (x * y) = pullbackFun Tinv a + c • pullbackFun Tinv (u * v) := by
          funext z; simp only [pullbackFun, ← heq, Pi.add_apply, Pi.smul_apply]
        change pullbackFun Tinv (x * y) ∈ _
        rw [hpeq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left ((hA1_iff a).mp ha))
          (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))))
      exact hCl₂ _ hx _ hy hxy'
    · intro hle; apply hProp₂; intro f hf
      have h1 : pullbackFun T f ∈ W₁ := hle ((hA_iff f).mp hf)
      have heq : pullbackFun Tinv (pullbackFun T f) = f := by funext x; simp [pullbackFun, hTTinv]
      change pullbackFun Tinv (pullbackFun T f) ∈ W₂ at h1
      rwa [heq] at h1

/-- Standard affine parameterization of the hyperplane `{x | ⟨h, x⟩ = c}` with pivot coordinate `p`
(`h p = true`), inserting `x_p = c ⊕ ∑_{j} h(p.succAbove j) * y_j`. -/
def hyperplaneParam {d : ℕ} (h : Fin (d + 1) → Bool) (p : Fin (d + 1)) (c : Bool)
    (y : Fin d → Bool) : Fin (d + 1) → Bool :=
  Fin.insertNth p
    (z2ToBool (boolToZ2 c + ∑ j : Fin d, boolToZ2 (h (p.succAbove j)) * boolToZ2 (y j)))
    y

/-- Linear projection dropping coordinate `p` (left inverse of `hyperplaneParam`). -/
def hyperplaneProj {d : ℕ} (p : Fin (d + 1)) (x : Fin (d + 1) → Bool) : Fin d → Bool :=
  fun j => x (p.succAbove j)

theorem isAffineMap_hyperplaneParam {d : ℕ} (h : Fin (d + 1) → Bool) (p : Fin (d + 1)) (c : Bool) :
    IsAffineMap (hyperplaneParam h p c) := by
  intro i
  refine Fin.succAboveCases p ?_ ?_ i
  · have heq : (fun y : Fin d → Bool => boolToZ2 (hyperplaneParam h p c y p)) =
        constFun (boolToZ2 c) + linForm (fun j => boolToZ2 (h (p.succAbove j))) := by
      funext y
      simp only [hyperplaneParam, Fin.insertNth_apply_same, boolToZ2_z2ToBool, Pi.add_apply,
        constFun, linForm]
    rw [heq]
    exact Submodule.add_mem _ (constFun_mem_affineSubspace _) (linForm_mem_affineSubspace _)
  · intro j
    have heq : (fun y : Fin d → Bool => boolToZ2 (hyperplaneParam h p c y (p.succAbove j))) =
        fun y => boolToZ2 (y j) := by
      funext y; simp [hyperplaneParam]
    rw [heq]; exact coord_mem_affineSubspace d j

theorem hyperplaneParam_dot_eq {d : ℕ} (h : Fin (d + 1) → Bool) (p : Fin (d + 1))
    (hp : h p = true) (c : Bool) (y : Fin d → Bool) :
    (∑ i : Fin (d + 1), boolToZ2 (h i) * boolToZ2 (hyperplaneParam h p c y i)) = boolToZ2 c := by
  rw [Fin.sum_univ_succAbove _ p]
  simp only [hyperplaneParam, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    hp, boolToZ2_z2ToBool]
  have h1 : boolToZ2 true = 1 := rfl
  rw [h1, one_mul]
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc boolToZ2 c + (∑ j : Fin d, boolToZ2 (h (p.succAbove j)) * boolToZ2 (y j)) +
        ∑ j : Fin d, boolToZ2 (h (p.succAbove j)) * boolToZ2 (y j)
      = boolToZ2 c + (2 : ZMod 2) * (∑ j : Fin d, boolToZ2 (h (p.succAbove j)) * boolToZ2 (y j)) := by ring
    _ = boolToZ2 c := by rw [h2, zero_mul, add_zero]

theorem hyperplaneProj_param {d : ℕ} (h : Fin (d + 1) → Bool) (p : Fin (d + 1)) (c : Bool)
    (y : Fin d → Bool) :
    hyperplaneProj p (hyperplaneParam h p c y) = y := by
  funext j; simp [hyperplaneProj, hyperplaneParam]

theorem hyperplaneParam_proj_of_dot {d : ℕ} (h : Fin (d + 1) → Bool) (p : Fin (d + 1))
    (hp : h p = true) (c : Bool) (x : Fin (d + 1) → Bool)
    (hdot : (∑ i : Fin (d + 1), boolToZ2 (h i) * boolToZ2 (x i)) = boolToZ2 c) :
    hyperplaneParam h p c (hyperplaneProj p x) = x := by
  funext i
  refine Fin.succAboveCases p ?_ ?_ i
  · apply boolToZ2_inj
    simp only [hyperplaneParam, hyperplaneProj, Fin.insertNth_apply_same, boolToZ2_z2ToBool]
    rw [Fin.sum_univ_succAbove _ p, hp] at hdot
    have h1 : boolToZ2 true = 1 := rfl
    rw [h1, one_mul] at hdot
    have hadd := congrArg (· + ∑ j : Fin d, boolToZ2 (h (p.succAbove j)) * boolToZ2 (x (p.succAbove j))) hdot
    have h2 : (2 : ZMod 2) = 0 := by decide
    have hsim : boolToZ2 (x p) +
        (∑ j : Fin d, boolToZ2 (h (p.succAbove j)) * boolToZ2 (x (p.succAbove j))) +
        (∑ j : Fin d, boolToZ2 (h (p.succAbove j)) * boolToZ2 (x (p.succAbove j))) =
        boolToZ2 (x p) := by
      have : boolToZ2 (x p) +
          (∑ j : Fin d, boolToZ2 (h (p.succAbove j)) * boolToZ2 (x (p.succAbove j))) +
          (∑ j : Fin d, boolToZ2 (h (p.succAbove j)) * boolToZ2 (x (p.succAbove j))) =
          boolToZ2 (x p) +
          (2 : ZMod 2) * (∑ j : Fin d, boolToZ2 (h (p.succAbove j)) * boolToZ2 (x (p.succAbove j))) := by ring
      rw [this, h2, zero_mul, add_zero]
    rw [hsim] at hadd; exact hadd.symm
  · intro j; simp [hyperplaneParam, hyperplaneProj]

/-- Shifting constant `c` on a hyperplane preserves `ambientSubspace (F ∘ hyperplaneParam h p c)`
identically for every quadratic `F`! -/
theorem ambientSubspace_hyperplane_shift {d r₁ : ℕ}
    (F : (Fin (d + 1) → Bool) → Fin r₁ → Bool)
    (hP2 : ambientSubspace F ≤ polySubspace (d + 1) 2)
    (h : Fin (d + 1) → Bool) (p : Fin (d + 1)) (c : Bool) :
    ambientSubspace (fun y => F (hyperplaneParam h p c y)) =
      ambientSubspace (fun y => F (hyperplaneParam h p false y)) := by
  let x₀ : Fin (d + 1) → Bool := fun i => if i = p then c else false
  have hparam_eq : ∀ y, hyperplaneParam h p c y = xorVec x₀ (hyperplaneParam h p false y) := fun y => by
    funext i
    refine Fin.succAboveCases p ?_ ?_ i
    · apply boolToZ2_inj
      simp only [hyperplaneParam, Fin.insertNth_apply_same, boolToZ2_z2ToBool, xorVec, x₀,
        ↓reduceIte, boolToZ2_xor]
      simp [boolToZ2]
    · intro j
      have hne : p.succAbove j ≠ p := Fin.succAbove_ne p j
      simp [hyperplaneParam, xorVec, x₀, hne]
  have hF_eq : (fun y => F (hyperplaneParam h p c y)) =
      (fun y => (fun x => F (xorVec x₀ x)) (hyperplaneParam h p false y)) := by
    funext y; rw [hparam_eq y]
  rw [hF_eq, ambientSubspace_comp_eq (fun x => F (xorVec x₀ x)) (isAffineMap_hyperplaneParam h p false),
    ambientSubspace_comp_xor F hP2 x₀,
    ← ambientSubspace_comp_eq F (isAffineMap_hyperplaneParam h p false)]

/-- **Symmetry Orbit Pullback for Hyperplane 1-Slack Sealing (`isOneSlackSealed_hyperplane_orbit`):**
If `S, Sinv` are inverse affine symmetries preserving `ambientSubspace F` and `S` maps the
hyperplane `{⟨h₂, x⟩ = 0}` into `{⟨h₁, x⟩ = 0}` (and `Sinv` maps `{⟨h₁, x⟩ = 0}` into `{⟨h₂, x⟩ = 0}`),
then `IsOneSlackSealed (ambientSubspace (F ∘ hyperplaneParam h₁ p₁ false))` implies
`IsOneSlackSealed (ambientSubspace (F ∘ hyperplaneParam h₂ p₂ false))`! -/
theorem isOneSlackSealed_hyperplane_orbit {d r₁ : ℕ}
    (F : (Fin (d + 1) → Bool) → Fin r₁ → Bool)
    (S Sinv : (Fin (d + 1) → Bool) → (Fin (d + 1) → Bool))
    (hSSinv : ∀ x, S (Sinv x) = x) (hSinvS : ∀ x, Sinv (S x) = x)
    (hS_aff : IsAffineMap S) (hSinv_aff : IsAffineMap Sinv)
    (hS_sym : ambientSubspace (fun x => F (S x)) = ambientSubspace F)
    (h₁ h₂ : Fin (d + 1) → Bool) (p₁ p₂ : Fin (d + 1))
    (hp₁ : h₁ p₁ = true) (hp₂ : h₂ p₂ = true)
    (hMap12 : ∀ x, (∑ i, boolToZ2 (h₂ i) * boolToZ2 (x i)) = 0 →
      (∑ i, boolToZ2 (h₁ i) * boolToZ2 (S x i)) = 0)
    (hMap21 : ∀ x, (∑ i, boolToZ2 (h₁ i) * boolToZ2 (x i)) = 0 →
      (∑ i, boolToZ2 (h₂ i) * boolToZ2 (Sinv x i)) = 0)
    (hSeal₁ : IsOneSlackSealed (ambientSubspace (fun y => F (hyperplaneParam h₁ p₁ false y)))) :
    IsOneSlackSealed (ambientSubspace (fun y => F (hyperplaneParam h₂ p₂ false y))) := by
  let T : (Fin d → Bool) → (Fin d → Bool) := fun y => hyperplaneProj p₁ (S (hyperplaneParam h₂ p₂ false y))
  let Tinv : (Fin d → Bool) → (Fin d → Bool) := fun y => hyperplaneProj p₂ (Sinv (hyperplaneParam h₁ p₁ false y))
  have hS_param : ∀ y, hyperplaneParam h₁ p₁ false (T y) = S (hyperplaneParam h₂ p₂ false y) := fun y =>
    hyperplaneParam_proj_of_dot h₁ p₁ hp₁ false _
      (hMap12 _ (by simpa [boolToZ2] using hyperplaneParam_dot_eq h₂ p₂ hp₂ false y))
  have hSinv_param : ∀ y, hyperplaneParam h₂ p₂ false (Tinv y) = Sinv (hyperplaneParam h₁ p₁ false y) := fun y =>
    hyperplaneParam_proj_of_dot h₂ p₂ hp₂ false _
      (hMap21 _ (by simpa [boolToZ2] using hyperplaneParam_dot_eq h₁ p₁ hp₁ false y))
  have hTTinv : ∀ y, T (Tinv y) = y := fun y => by
    dsimp only [T]; rw [hSinv_param y, hSSinv, hyperplaneProj_param]
  have hTinvT : ∀ y, Tinv (T y) = y := fun y => by
    dsimp only [Tinv]; rw [hS_param y, hSinvS, hyperplaneProj_param]
  have hT_aff : IsAffineMap T := fun j =>
    comp_mem_affineSubspace_of_affine (hyperplaneParam h₂ p₂ false)
      (isAffineMap_hyperplaneParam h₂ p₂ false) (hS_aff (p₁.succAbove j))
  have hTinv_aff : IsAffineMap Tinv := fun j =>
    comp_mem_affineSubspace_of_affine (hyperplaneParam h₁ p₁ false)
      (isAffineMap_hyperplaneParam h₁ p₁ false) (hSinv_aff (p₂.succAbove j))
  have hA_eq : ambientSubspace (fun y => F (hyperplaneParam h₂ p₂ false y)) =
      ambientSubspace (fun y => F (hyperplaneParam h₁ p₁ false (T y))) := by
    have h1 : (fun y => F (hyperplaneParam h₁ p₁ false (T y))) =
        (fun y => (fun x => F (S x)) (hyperplaneParam h₂ p₂ false y)) := by
      funext y; rw [hS_param y]
    rw [h1, ambientSubspace_comp_eq (fun x => F (S x)) (isAffineMap_hyperplaneParam h₂ p₂ false),
      hS_sym, ← ambientSubspace_comp_eq F (isAffineMap_hyperplaneParam h₂ p₂ false)]
  refine isOneSlackSealed_of_affine_equiv T Tinv hTTinv hTinvT hT_aff hTinv_aff ?_ hSeal₁
  intro f
  rw [hA_eq, ambientSubspace_comp_eq (fun y => F (hyperplaneParam h₁ p₁ false y)) hT_aff]
  constructor
  · intro hf; exact Submodule.mem_sup_right ⟨f, hf, rfl⟩
  · intro hf
    rcases Submodule.mem_sup.mp hf with ⟨a, ha, q, hq, heq⟩
    rcases hq with ⟨f', hf', rfl⟩
    have hf_eq : f = pullbackFun Tinv a + f' := by
      funext y
      have h1 := congrFun heq (Tinv y)
      change a (Tinv y) + pullbackFun T f' (Tinv y) = f (T (Tinv y)) at h1
      rw [pullbackFun, hTTinv] at h1
      exact h1.symm
    rw [hf_eq]
    exact Submodule.add_mem _ (hSeal₁.1 (pullbackFun_mem_affineSubspace hTinv_aff ha)) hf'

end MulMCFiniteLadder.Mul5.Core
