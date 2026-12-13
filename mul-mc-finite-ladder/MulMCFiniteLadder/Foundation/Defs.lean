module

public import MulMCFiniteLadder.Foundation.B2Bridge

/-!
# Algebraic Normal Form, Subspaces, & Circuit Wire Space

`F2Fun`, `affineSubspace`, `mcProgramWireSpace`, `polySubspace`, `anfCoeffAt`,
`monomialEvalZ2_union`, and bilinear circuit constructors (`affineOfMask`, `affineOfGates`,
`mkBilinearProg`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace MulMCFiniteLadder.Foundation

open scoped BigOperators Matrix
open MulMCFiniteLadder

/-- Support of a Boolean vector `x : Fin n → Bool`. -/
def boolSupp {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i = true

/-- Characteristic Boolean vector of a subset `S : Finset (Fin n)`. -/
def subsetToBoolVec {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ S)

@[simp] theorem mem_boolSupp {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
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

/-- Indicator of the monomial `∏_{i ∈ S} x_i` in `ZMod 2`. -/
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

/-- Exact `𝔽₂` Möbius inversion (ANF expansion). -/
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
      have heq_iff : boolSupp y = boolSupp x ↔ y = x := by
        constructor
        · intro h; rw [← subsetToBoolVec_boolSupp y, ← subsetToBoolVec_boolSupp x, h]
        · intro h; rw [h]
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

theorem f2MonomialCoeff_monomial {n : ℕ} (A S : Finset (Fin n)) :
    (∑ x ∈ f2Cube S, monomialEvalZ2 A x) = if A = S then 1 else 0 := by
  classical
  simp_rw [monomialEvalZ2_eq_ite]
  have hsum : (∑ x ∈ f2Cube S, if A ⊆ boolSupp x then (1 : ZMod 2) else 0) =
      (((f2Cube S).filter fun x => A ⊆ boolSupp x).card : ZMod 2) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  have hcard : ((f2Cube S).filter fun x => A ⊆ boolSupp x).card =
      (Finset.univ.filter fun T : Finset (Fin n) => A ⊆ T ∧ T ⊆ S).card := by
    refine Finset.card_bij (fun x _ => boolSupp x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.2, (mem_f2Cube_iff_boolSupp_subset x S).mp hx.1⟩
    · intro x₁ _ x₂ _ hEq
      rw [← subsetToBoolVec_boolSupp x₁, ← subsetToBoolVec_boolSupp x₂, hEq]
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      refine ⟨subsetToBoolVec T, ?_, boolSupp_subsetToBoolVec T⟩
      simp only [Finset.mem_filter, mem_f2Cube_iff_boolSupp_subset, boolSupp_subsetToBoolVec]
      exact ⟨hT.2, hT.1⟩
  rw [hcard]
  by_cases hAS : A ⊆ S
  · exact card_interval_subsets_z2 A S hAS
  · have hempty : (Finset.univ.filter fun T : Finset (Fin n) => A ⊆ T ∧ T ⊆ S) = ∅ := by
      ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro h1 h2; exact hAS (h1.trans h2)
    have hne : A ≠ S := fun h => hAS (by rw [h])
    simp [hempty, hne]

theorem f2MonomialCoeff_of_anf_sum {n : ℕ} (c : Finset (Fin n) → ZMod 2)
    (f : (Fin n → Bool) → Bool)
    (hf : ∀ x, boolToZ2 (f x) = ∑ A : Finset (Fin n), c A * monomialEvalZ2 A x)
    (S : Finset (Fin n)) :
    f2MonomialCoeff f S = c S := by
  unfold f2MonomialCoeff
  simp_rw [hf]
  rw [Finset.sum_comm]
  have hterm : ∀ A : Finset (Fin n),
      (∑ x ∈ f2Cube S, c A * monomialEvalZ2 A x) = if A = S then c S else 0 := fun A => by
    rw [← Finset.mul_sum, f2MonomialCoeff_monomial]
    by_cases h : A = S
    · subst h; simp
    · simp [h]
  simp_rw [hterm]
  simp

/-! ## Section 4: `F2Fun`, Affine/Polynomial Subspaces, & Circuit Wire Space -/

/-- The `𝔽₂`-algebra of functions `(Fin n → Bool) → ZMod 2`. -/
abbrev F2Fun (n : ℕ) := (Fin n → Bool) → ZMod 2

/-- Lift a Boolean function `(Fin n → Bool) → Bool` into `F2Fun n`. -/
def boolFunToZ2 {n : ℕ} (f : (Fin n → Bool) → Bool) : F2Fun n :=
  fun x => boolToZ2 (f x)

/-- The `n + 1` standard generators `{1, x_0, ..., x_{n-1}}` of `affineSubspace n`. -/
def affineBasis (n : ℕ) : Fin (n + 1) → F2Fun n :=
  Fin.cons (1 : F2Fun n) (fun i x => boolToZ2 (x i))

/-- The subspace of `𝔽₂`-affine functions inside `F2Fun n`. -/
def affineSubspace (n : ℕ) : Submodule (ZMod 2) (F2Fun n) :=
  Submodule.span (ZMod 2) (Set.range (affineBasis n))

theorem one_mem_affineSubspace (n : ℕ) : (1 : F2Fun n) ∈ affineSubspace n :=
  Submodule.subset_span ⟨0, rfl⟩

theorem coord_mem_affineSubspace (n : ℕ) (i : Fin n) :
    (fun x : Fin n → Bool => boolToZ2 (x i)) ∈ affineSubspace n :=
  Submodule.subset_span ⟨i.succ, rfl⟩

private theorem finrank_span_range_le_defs {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {m : ℕ} (v : Fin m → V) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) ≤ m := by
  let ψ : (Fin m → ZMod 2) →ₗ[ZMod 2] V :=
    { toFun := fun c => ∑ i : Fin m, c i • v i
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [mul_smul, Finset.smul_sum] }
  have hrange : Submodule.span (ZMod 2) (Set.range v) = LinearMap.range ψ := by
    ext x
    rw [Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_range]
    rfl
  rw [hrange]
  calc Module.finrank (ZMod 2) (LinearMap.range ψ)
      ≤ Module.finrank (ZMod 2) (Fin m → ZMod 2) := LinearMap.finrank_range_le ψ
    _ = m := by simp

theorem affineSubspace_finrank_le (n : ℕ) :
    Module.finrank (ZMod 2) (affineSubspace n) ≤ n + 1 :=
  finrank_span_range_le_defs (affineBasis n)

theorem mcAffine_mem_subspace {n w : ℕ} {S : Submodule (ZMod 2) (F2Fun n)}
    (h1 : (1 : F2Fun n) ∈ S) (a : MCAffine w) (W : Fin w → (Fin n → Bool) → Bool)
    (hW : ∀ i, boolFunToZ2 (W i) ∈ S) :
    boolFunToZ2 (fun x => a.eval (fun i => W i x)) ∈ S := by
  have heq : boolFunToZ2 (fun x => a.eval (fun i => W i x)) =
      boolToZ2 a.const • (1 : F2Fun n) + ∑ i : Fin w, boolToZ2 (a.mask i) • boolFunToZ2 (W i) := by
    funext x
    unfold boolFunToZ2
    rw [MCAffine.boolToZ2_eval, MCAffine.evalZ2]
    simp [Finset.sum_apply, Pi.smul_apply]
  rw [heq]
  exact S.add_mem (S.smul_mem _ h1) (S.sum_mem fun i _ => S.smul_mem _ (hW i))

/-- The `g` `AND`-gate output functions computed by an `MCProgram n g`. -/
def mcProgramGateFuns {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → Fin g → F2Fun n
  | 0, .empty => Fin.elim0
  | _ + 1, .gate prev line =>
      Fin.snoc (mcProgramGateFuns prev)
        (fun x => boolToZ2 (line.lhs.eval (prev.allWires x) && line.rhs.eval (prev.allWires x)))

/-- The wire subspace `affineSubspace n ⊔ span(mcProgramGateFuns P)` of an `MCProgram n g`. -/
def mcProgramWireSpace {n g : ℕ} (P : MCProgram n g) : Submodule (ZMod 2) (F2Fun n) :=
  affineSubspace n ⊔ Submodule.span (ZMod 2) (Set.range (mcProgramGateFuns P))

theorem mcProgram_allWires_mem_wireSpace {n : ℕ} :
    ∀ {g : ℕ} (P : MCProgram n g) (idx : Fin (n + g)),
      boolFunToZ2 (fun x => P.allWires x idx) ∈ mcProgramWireSpace P
  | 0, .empty, idx => by
      have hmem : boolFunToZ2 (fun x => MCProgram.empty.allWires x idx) ∈ affineSubspace n :=
        coord_mem_affineSubspace n idx
      exact Submodule.mem_sup_left hmem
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
          funext x
          simp [boolFunToZ2, MCProgram.allWires, mcProgramGateFuns]
        rw [hlast]
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨Fin.last g, rfl⟩)
      · intro idx'
        have hcs : boolFunToZ2 (fun x => (MCProgram.gate prev line).allWires x idx'.castSucc) =
            boolFunToZ2 (fun x => prev.allWires x idx') := by
          funext x
          simp [boolFunToZ2, MCProgram.allWires]
        rw [hcs]
        exact hmono (mcProgram_allWires_mem_wireSpace prev idx')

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
          apply Submodule.subset_span
          exact ⟨t.castSucc, t.isLt, by simp [mcProgramGateFuns]⟩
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
          apply Submodule.subset_span
          exact ⟨t.castSucc, ht, by simp [mcProgramGateFuns]⟩
        refine ⟨u, v, hle hu, hle hv, ?_⟩
        simpa [mcProgramGateFuns] using hprod

theorem mcCircuit_outputs_mem_wireSpace {n k : ℕ} (C : MCCircuit n k) (j : Fin k) :
    boolFunToZ2 (fun x => C.eval x j) ∈ mcProgramWireSpace C.program :=
  mcAffine_mem_subspace (Submodule.mem_sup_left (one_mem_affineSubspace n))
    (C.outputs j) (fun i x => C.program.allWires x i)
    (fun i => mcProgram_allWires_mem_wireSpace C.program i)

/-- The subspace `Poly_{≤ d}(n) ⊆ F2Fun n` spanned by Boolean monomials of degree `≤ d`. -/
def polySubspace (n d : ℕ) : Submodule (ZMod 2) (F2Fun n) :=
  Submodule.span (ZMod 2)
    { f : F2Fun n | ∃ S : Finset (Fin n), S.card ≤ d ∧ f = monomialEvalZ2 S }

theorem monomialEvalZ2_mem_polySubspace {n d : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ d) :
    monomialEvalZ2 S ∈ polySubspace n d :=
  Submodule.subset_span ⟨S, hS, rfl⟩

theorem boolFunToZ2_mem_polySubspace_of_f2Degree_le {n d : ℕ} {g : (Fin n → Bool) → Bool}
    (hdeg : f2Degree g ≤ d) :
    boolFunToZ2 g ∈ polySubspace n d := by
  have hexp : boolFunToZ2 g =
      ∑ S : Finset (Fin n), f2MonomialCoeff g S • monomialEvalZ2 S := by
    funext x
    unfold boolFunToZ2
    rw [f2_anf_expansion g x]
    simp [Finset.sum_apply, Pi.smul_apply]
  rw [hexp]
  refine Submodule.sum_mem _ fun S _ => ?_
  by_cases h0 : f2MonomialCoeff g S = 0
  · simp [h0]
  · have hcard : S.card ≤ d := f2Degree_le_iff.mp hdeg S h0
    exact Submodule.smul_mem _ _ (monomialEvalZ2_mem_polySubspace hcard)

theorem affineSubspace_le_polySubspace {n d : ℕ} (hd : 1 ≤ d) :
    affineSubspace n ≤ polySubspace n d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨idx, rfl⟩
  refine Fin.cases ?_ ?_ idx
  · have h1 : affineBasis n 0 = monomialEvalZ2 (∅ : Finset (Fin n)) := by
      funext x; simp [affineBasis, monomialEvalZ2]
    rw [h1]
    exact monomialEvalZ2_mem_polySubspace (by simp)
  · intro i
    have hi : affineBasis n i.succ = monomialEvalZ2 ({i} : Finset (Fin n)) := by
      funext x; simp [affineBasis, monomialEvalZ2]
    rw [hi]
    exact monomialEvalZ2_mem_polySubspace (by simp [hd])

private theorem f2Degree_monomialBool_le {n : ℕ} (S : Finset (Fin n)) :
    f2Degree (fun x : Fin n → Bool => decide (S ⊆ boolSupp x)) ≤ S.card := by
  rw [f2Degree_le_iff]
  intro T hne
  have hfn : ∀ x : Fin n → Bool,
      boolToZ2 (decide (S ⊆ boolSupp x)) =
        ∑ A : Finset (Fin n), (if A = S then (1 : ZMod 2) else 0) * monomialEvalZ2 A x := fun x => by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      monomialEvalZ2_eq_ite]
    by_cases h : S ⊆ boolSupp x <;> simp [h, boolToZ2]
  have hc := f2MonomialCoeff_of_anf_sum (fun A => if A = S then 1 else 0)
    (fun x => decide (S ⊆ boolSupp x)) hfn T
  rw [hc] at hne
  by_cases hTS : T = S
  · subst hTS; exact le_rfl
  · simp [hTS] at hne

theorem polySubspace_le_ker_iff_kills_f2Degree {n d : ℕ}
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Φ : F2Fun n →ₗ[ZMod 2] V) :
    polySubspace n d ≤ LinearMap.ker Φ ↔
      ∀ g : (Fin n → Bool) → Bool, f2Degree g ≤ d → Φ (boolFunToZ2 g) = 0 := by
  constructor
  · intro hker g hdeg
    exact LinearMap.mem_ker.mp (hker (boolFunToZ2_mem_polySubspace_of_f2Degree_le hdeg))
  · intro hkill
    apply Submodule.span_le.mpr
    rintro _ ⟨S, hS, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hmon : monomialEvalZ2 S = boolFunToZ2 (fun x : Fin n → Bool => decide (S ⊆ boolSupp x)) := by
      funext x
      unfold boolFunToZ2
      rw [monomialEvalZ2_eq_ite]
      by_cases h : S ⊆ boolSupp x <;> simp [h, boolToZ2]
    rw [hmon]
    exact hkill _ ((f2Degree_monomialBool_le S).trans hS)

/-- Exact `ZMod 2`-linear Möbius/ANF coefficient functional `f ↦ ∑_{u ∈ f2Cube S} f(u)`. -/
def anfCoeffAt {k : ℕ} (S : Finset (Fin k)) : F2Fun k →ₗ[ZMod 2] ZMod 2 where
  toFun := fun f => ∑ x ∈ f2Cube S, f x
  map_add' := fun f g => by simp [Finset.sum_add_distrib]
  map_smul' := fun r f => by simp [Finset.mul_sum]

@[simp] theorem anfCoeffAt_boolFunToZ2 {k : ℕ} (S : Finset (Fin k)) (g : (Fin k → Bool) → Bool) :
    anfCoeffAt S (boolFunToZ2 g) = f2MonomialCoeff g S := rfl

theorem anfCoeffAt_eq_zero_of_f2Degree_le {k d : ℕ} {S : Finset (Fin k)} (hS : d < S.card)
    {g : (Fin k → Bool) → Bool} (hdeg : f2Degree g ≤ d) :
    anfCoeffAt S (boolFunToZ2 g) = 0 := by
  by_contra hne
  have hle : S.card ≤ d := f2Degree_le_iff.mp hdeg S hne
  omega



theorem monomialEvalZ2_union {n : ℕ} (A B : Finset (Fin n)) (x : Fin n → Bool) :
    monomialEvalZ2 A x * monomialEvalZ2 B x = monomialEvalZ2 (A ∪ B) x := by
  rw [monomialEvalZ2_eq_ite, monomialEvalZ2_eq_ite, monomialEvalZ2_eq_ite]
  by_cases hA : A ⊆ boolSupp x <;> by_cases hB : B ⊆ boolSupp x <;>
    simp [hA, hB, Finset.union_subset_iff]

/-- Homogeneous `MCAffine w` selecting input coordinates `offset + i` for `i` set in `mask`. -/
def affineOfMask {w : ℕ} (offset n mask : ℕ) : MCAffine w :=
  ⟨false, fun i => decide (offset ≤ i.val ∧ i.val < offset + n ∧ mask.testBit (i.val - offset))⟩

/-- Homogeneous `MCAffine w` selecting gate wires `offset + g` for `g ∈ gates`. -/
def affineOfGates {w gNum : ℕ} (offset : ℕ) (gates : List (Fin gNum)) : MCAffine w :=
  ⟨false, fun i => decide (offset ≤ i.val ∧ (gates.map Fin.val).contains (i.val - offset))⟩

/-- Depth-1 bilinear `MCProgram` whose `k`-th `AND` gate computes `(u k · A) ∧ (v k · B)`. -/
def mkBilinearProg (na nb : ℕ) (u v : ℕ → ℕ) : (g : ℕ) → MCProgram (na + nb) g
  | 0 => .empty
  | g + 1 => .gate (mkBilinearProg na nb u v g) ⟨affineOfMask 0 na (u g), affineOfMask na nb (v g)⟩

end MulMCFiniteLadder.Foundation
