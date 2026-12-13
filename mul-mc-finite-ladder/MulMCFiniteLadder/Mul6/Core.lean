module

public import MulMCFiniteLadder.Mul6.CoreBase
public import MulMCFiniteLadder.Mul6.CoreSoundness

/-!
# `Mul_6` Core: `finrank`, Hyperplane Embeddings, `G(n_a, n_b)` Symmetries, & Explicit 17-AND Circuit (Sections 4–5)

Re-exports `Mul6.CoreBase` and `Mul6.CoreSoundness` and adds hyperplane embeddings, `G(n_a, n_b)`
symmetry orbits, `Mul_6` Q-Orb embeddings, and the explicit `17`-AND bilinear circuit proving
`polyMulF2_6_mc_le_17`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace MulMCFiniteLadder.Mul6.Core

open scoped BigOperators Matrix
open MulMCFiniteLadder
open MulMCFiniteLadder.Foundation

/-! ## Section 4: `finrank`, Hyperplane Embeddings, `G(n_a, n_b)` Symmetries, & `Mul_6` Q-Orb Embeddings -/

/-! ### 4.1 `finrank` & `rk2Closure` Exports from `checkTier1Cert` -/

theorem affineSubspace_finrank_eq (d : ℕ) :
    Module.finrank (ZMod 2) (affineSubspace d) = d + 1 := by
  apply le_antisymm (affineSubspace_finrank_le d)
  let φ : (ZMod 2 × (Fin d → ZMod 2)) →ₗ[ZMod 2] F2Fun d :=
    { toFun := fun p => constFun p.1 + linForm p.2
      map_add' := fun p q => by
        funext x; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, constFun, linForm, add_mul,
          Finset.sum_add_distrib]; ring
      map_smul' := fun r p => by
        funext x; simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Pi.smul_apply,
          smul_eq_mul, Pi.add_apply, constFun, linForm, mul_add, Finset.mul_sum, mul_assoc] }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨c, w⟩ h0
    have hc : c = 0 := by
      have := congrFun h0 (fun _ => false)
      simpa [φ, constFun, linForm, boolToZ2] using this
    subst hc
    have hw : w = 0 := by
      funext k
      have hk := congrFun h0 (fun j => decide (j = k))
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, constFun, zero_add, linForm,
        Pi.zero_apply] at hk
      rw [Finset.sum_eq_single k] at hk
      · simpa [boolToZ2] using hk
      · intro j _ hjk; simp [hjk, boolToZ2]
      · intro h; exact absurd (Finset.mem_univ k) h
    subst hw
    rfl
  have hle : LinearMap.range φ ≤ affineSubspace d := by
    rintro _ ⟨⟨c, w⟩, rfl⟩
    exact Submodule.add_mem _ (constFun_mem_affineSubspace c) (linForm_mem_affineSubspace w)
  calc d + 1 = 1 + d := by omega
    _ = Module.finrank (ZMod 2) (ZMod 2 × (Fin d → ZMod 2)) := by
        rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi]; simp
    _ = Module.finrank (ZMod 2) (LinearMap.range φ) := (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ Module.finrank (ZMod 2) (affineSubspace d) := Submodule.finrank_mono hle

theorem rk2Closure_eq_qstar_of_tier1Cert (c : Tier1Cert) (hchk : checkTier1Cert c = true) :
    rk2Closure (certAmbientSubspace c) = certQstarSpace c := by
  unfold checkTier1Cert at hchk
  obtain ⟨hdims, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hbAlt_b, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨_, hchk⟩ := bool_guard_bne_false hchk
  obtain ⟨hS2, _⟩ := bool_guard_not_false hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdims hS2
  have hd16 : c.d ≤ 16 := by omega
  have hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S) := fun S hS =>
    isAltMat_of_isPackedAltMat (List.all_eq_true.mp hbAlt_b S hS)
  exact cert_rk2Closure_eq_qstar c hd16 hdims.2 hbAlt hS2.1.1 hS2.2.1 hS2.2.2

theorem finrank_certAmbientSubspace_of_tier1Cert (c : Tier1Cert) (hchk : checkTier1Cert c = true) :
    Module.finrank (ZMod 2) (certAmbientSubspace c) = c.d + 1 + c.r1 := by
  unfold checkTier1Cert at hchk
  obtain ⟨hdims, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hbAlt_b, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hinj_eq, _⟩ := bool_guard_bne_false hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdims
  rcases hdims with ⟨⟨⟨⟨_, _⟩, hr1_pos⟩, _⟩, hbLen⟩
  have hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S) := fun S hS =>
    isAltMat_of_isPackedAltMat (List.all_eq_true.mp hbAlt_b S hS)
  have hinj := cert_inj c hr1_pos hbLen hinj_eq
  let Q : Submodule (ZMod 2) (F2Fun c.d) :=
    Submodule.span (ZMod 2) (Set.range fun j : Fin c.basisS.length =>
      quadFunOfAlt (natToAltMat c.d c.basisS[j.val]))
  let ψ : (Fin c.r1 → ZMod 2) →ₗ[ZMod 2] F2Fun c.d :=
    { toFun := fun v => ∑ j : Fin c.r1, v j • quadFunOfAlt (natToAltMat c.d (c.basisS[j.val]'(by omega)))
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.smul_sum, smul_smul] }
  have hψ_eq : ∀ v : Fin c.r1 → ZMod 2,
      ψ v = quadFunOfAlt (natToAltMat c.d (xorList c.basisS (vecToNat v) 0)) := by
    intro v
    have hnat := natToAltMat_xorList c.d c.basisS (vecToNat v)
    rw [hnat]
    have hsum : (∑ j : Fin c.basisS.length,
        (if (vecToNat v).testBit j.val then (1 : ZMod 2) else 0) • natToAltMat c.d c.basisS[j.val]) =
        ∑ j : Fin c.r1, v j • natToAltMat c.d (c.basisS[j.val]'(by omega)) := by
      refine Finset.sum_equiv (finCongr hbLen) (fun _ => by simp) fun j _ => ?_
      have htb := natToVec_vecToNat v
      have hvj : (if (vecToNat v).testBit j.val then (1 : ZMod 2) else 0) = v ⟨j.val, by omega⟩ := by
        simpa [natToVec] using congrFun htb ⟨j.val, by omega⟩
      rw [hvj]; rfl
    rw [hsum]
    have hlin : ∀ (s : Finset (Fin c.r1)) (M : Fin c.r1 → Matrix (Fin c.d) (Fin c.d) (ZMod 2)),
        quadFunOfAlt (∑ j ∈ s, M j) = ∑ j ∈ s, quadFunOfAlt (M j) := by
      intro s M
      induction s using Finset.induction_on with
      | empty => simp [quadFunOfAlt_zero]
      | @insert a s ha ih => rw [Finset.sum_insert ha, quadFunOfAlt_add, ih, Finset.sum_insert ha]
    rw [hlin]
    change ∑ j : Fin c.r1, v j • quadFunOfAlt (natToAltMat c.d (c.basisS[j.val]'(by omega))) = _
    refine Finset.sum_congr rfl fun j _ => (quadFunOfAlt_smul _ _).symm
  have hrange : LinearMap.range ψ = Q := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      change ∑ j : Fin c.r1, v j • quadFunOfAlt (natToAltMat c.d (c.basisS[j.val]'(by omega))) ∈ Q
      exact Submodule.sum_mem Q fun (j : Fin c.r1) _ => Submodule.smul_mem Q _
        (Submodule.subset_span (Set.mem_range_self (⟨j.val, by omega⟩ : Fin c.basisS.length)))
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      let e : Fin c.r1 → ZMod 2 := Pi.single (⟨j.val, by omega⟩ : Fin c.r1) (1 : ZMod 2)
      refine ⟨e, ?_⟩
      change ∑ i : Fin c.r1, e i • quadFunOfAlt (natToAltMat c.d (c.basisS[i.val]'(by omega))) = _
      rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
      · simp [e]
      · intro i _ hi; simp [e, Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [hψ_eq] at hv
    have halt : natToAltMat c.d (xorList c.basisS (vecToNat v) 0) = 0 := by
      rw [← altMat_quadFunOfAlt (isAltMat_xorList hbAlt (vecToNat v)), hv]
      exact altMat_eq_zero_of_affine (Submodule.zero_mem _)
    have hm0 : vecToNat v = 0 := hinj (vecToNat v) (vecToNat_lt v) halt
    have := natToVec_vecToNat v
    rw [hm0, natToVec_zero] at this
    exact this.symm
  have hQ_rk : Module.finrank (ZMod 2) Q = c.r1 := by
    rw [← hrange, LinearMap.finrank_range_of_inj hψ_inj, Module.finrank_pi]; simp
  have hinf : affineSubspace c.d ⊓ Q = ⊥ := by
    apply le_antisymm _ bot_le
    intro f ⟨hfAff, hfQ⟩
    rw [← hrange] at hfQ
    rcases hfQ with ⟨v, rfl⟩
    have hv0 : v = 0 := by
      have halt : altMat (ψ v) = 0 := altMat_eq_zero_of_affine hfAff
      rw [hψ_eq, altMat_quadFunOfAlt (isAltMat_xorList hbAlt (vecToNat v))] at halt
      have hm0 : vecToNat v = 0 := hinj (vecToNat v) (vecToNat_lt v) halt
      have := natToVec_vecToNat v
      rw [hm0, natToVec_zero] at this
      exact this.symm
    simp [hv0]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (affineSubspace c.d) Q
  rw [hinf, finrank_bot, add_zero, affineSubspace_finrank_eq, hQ_rk] at hsum
  exact hsum

/-! ### 4.2 Pullback Ambient Subspace Lemmas, Hyperplane Embeddings, & `checkRestrictedMulMatch` -/

theorem sup_map_pullbackLin_ambientSubspace {d' d r₁ : ℕ}
    {φ : (Fin d' → Bool) → (Fin d → Bool)} (hφ : IsAffineMap φ)
    (F : (Fin d → Bool) → Fin r₁ → Bool) :
    affineSubspace d' ⊔ Submodule.map (pullbackLin φ) (ambientSubspace F) =
      ambientSubspace (fun y => F (φ y)) := by
  apply le_antisymm
  · exact sup_le le_sup_left (pullbackLin_ambientSubspace_le hφ F)
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_sup_right ⟨boolFunToZ2 (fun x => F x j),
      Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩), rfl⟩

theorem isAffineMap_comp {d'' d' d : ℕ}
    {ψ : (Fin d'' → Bool) → (Fin d' → Bool)} {φ : (Fin d' → Bool) → (Fin d → Bool)}
    (hψ : IsAffineMap ψ) (hφ : IsAffineMap φ) :
    IsAffineMap (fun z => φ (ψ z)) := fun i =>
  pullbackLin_mem_affineSubspace hψ (hφ i)

theorem pullbackLin_comp {d'' d' d : ℕ}
    (ψ : (Fin d'' → Bool) → (Fin d' → Bool)) (φ : (Fin d' → Bool) → (Fin d → Bool))
    (f : F2Fun d) :
    pullbackLin (fun z => φ (ψ z)) f = pullbackLin ψ (pullbackLin φ f) := rfl

theorem map_pullbackLin_ambientSubspace_of_leftInv {d' d r₁ : ℕ}
    {φ : (Fin d' → Bool) → (Fin d → Bool)} {π : (Fin d → Bool) → (Fin d' → Bool)}
    (hφ : IsAffineMap φ) (hπ : IsAffineMap π) (hinv : ∀ y, π (φ y) = y)
    (F : (Fin d → Bool) → Fin r₁ → Bool) :
    Submodule.map (pullbackLin φ) (ambientSubspace F) = ambientSubspace (fun y => F (φ y)) := by
  rw [← sup_map_pullbackLin_ambientSubspace hφ F]
  symm
  apply sup_eq_right.mpr
  intro f hf
  refine ⟨pullbackLin π f, Submodule.mem_sup_left (pullbackLin_mem_affineSubspace hπ hf), ?_⟩
  funext y; simp [hinv y]

/-- Lowest set bit index of `h`, scanning `0, 1, ..., d - 1`. -/
def lsbIdxAux (h : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | fuel + 1, i => if h.testBit i then i else lsbIdxAux h fuel (i + 1)

def lsbIdx (d h : ℕ) : ℕ := lsbIdxAux h d 0

private theorem lsbIdxAux_spec (h : ℕ) : ∀ (fuel i : ℕ),
    (∃ k, i ≤ k ∧ k < i + fuel ∧ h.testBit k = true) →
    lsbIdxAux h fuel i < i + fuel ∧ h.testBit (lsbIdxAux h fuel i) = true
  | 0, i, ⟨k, h1, h2, _⟩ => by omega
  | fuel + 1, i, ⟨k, h1, h2, hk⟩ => by
      simp only [lsbIdxAux]
      by_cases hi : h.testBit i = true
      · simp only [hi, ↓reduceIte]; exact ⟨by omega, trivial⟩
      · simp only [hi, Bool.false_eq_true, ↓reduceIte]
        have hne : k ≠ i := fun heq => hi (heq ▸ hk)
        have ih := lsbIdxAux_spec h fuel (i + 1) ⟨k, by omega, by omega, hk⟩
        exact ⟨by omega, ih.2⟩

private theorem exists_testBit_true_of_pos {d h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ d) :
    ∃ k < d, h.testBit k = true := by
  by_contra hall
  push Not at hall
  have hz : h = 0 := Nat.eq_of_testBit_eq fun k => by
    by_cases hk : k < d
    · simpa using Bool.eq_false_iff.mpr (hall k hk)
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))]
      simp
  omega

theorem lsbIdx_lt {d h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ d) : lsbIdx d h < d := by
  obtain ⟨k, hk, htb⟩ := exists_testBit_true_of_pos hpos hlt
  have hspec := lsbIdxAux_spec h d 0 ⟨k, Nat.zero_le _, by omega, htb⟩
  simpa [lsbIdx] using hspec.1

theorem lsbIdx_testBit {d h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ d) :
    h.testBit (lsbIdx d h) = true := by
  obtain ⟨k, hk, htb⟩ := exists_testBit_true_of_pos hpos hlt
  exact (lsbIdxAux_spec h d 0 ⟨k, Nat.zero_le _, by omega, htb⟩).2

/-- Packed `(d - 1)`-bit linear mask for the pivot coordinate `p = lsbIdx d h` on `{h · x = γ}`. -/
def hypPivotMaskGo (h p : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | j + 1, acc =>
      let acc' := if j != p && h.testBit j then
          acc ||| (1 <<< (if j < p then j else j - 1))
        else acc
      hypPivotMaskGo h p j acc'

def hypPivotMask (d h p : ℕ) : ℕ := hypPivotMaskGo h p d 0

private theorem hypPivotMaskGo_lt {d h p : ℕ} (hp : p < d) :
    ∀ (n acc : ℕ), n ≤ d → acc < 2 ^ (d - 1) → hypPivotMaskGo h p n acc < 2 ^ (d - 1)
  | 0, acc, _, hacc => hacc
  | j + 1, acc, hj, hacc => by
      simp only [hypPivotMaskGo]
      apply hypPivotMaskGo_lt hp j _ (by omega)
      by_cases hc : (j != p && h.testBit j) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, bne_iff_ne] at hc
        have hpos_lt : (if j < p then j else j - 1) < d - 1 := by split_ifs <;> omega
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.or_lt_two_pow hacc (Nat.pow_lt_pow_right (by omega) hpos_lt)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact hacc

theorem hypPivotMask_lt {d h p : ℕ} (hp : p < d) : hypPivotMask d h p < 2 ^ (d - 1) :=
  hypPivotMaskGo_lt hp d 0 le_rfl (Nat.two_pow_pos _)

private theorem hypPivotMaskGo_testBit (h p k : ℕ) :
    ∀ (n acc : ℕ),
      (hypPivotMaskGo h p n acc).testBit k =
        (acc.testBit k || (decide ((if k < p then k else k + 1) < n) &&
          h.testBit (if k < p then k else k + 1)))
  | 0, acc => by simp [hypPivotMaskGo]
  | j + 1, acc => by
      simp only [hypPivotMaskGo]
      rw [hypPivotMaskGo_testBit h p k j]
      by_cases hjp : j = p
      · subst hjp
        simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have hne : (if k < j then k else k + 1) ≠ j := by split_ifs <;> omega
        have hiff : ((if k < j then k else k + 1) < j) ↔ ((if k < j then k else k + 1) < j + 1) := by
          omega
        simp [hiff]
      · have hjb : (j != p) = true := bne_iff_ne.mpr hjp
        simp only [hjb, Bool.true_and]
        by_cases hjeq : (if k < p then k else k + 1) = j
        · have hpos : (if j < p then j else j - 1) = k := by
            by_cases hkp : k < p
            · simp only [hkp, ↓reduceIte] at hjeq; subst hjeq; simp [hkp]
            · simp only [hkp, ↓reduceIte] at hjeq; subst hjeq
              have hnot : ¬ (k + 1 < p) := by omega
              simp [hnot]
          have hlt1 : ¬ ((if k < p then k else k + 1) < j) := by omega
          have hlt2 : (if k < p then k else k + 1) < j + 1 := by omega
          cases htb : h.testBit j
          · simp [htb, hjeq]
          · simp only [htb, ↓reduceIte, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
              Nat.testBit_two_pow, hpos, decide_true, Bool.or_true, Bool.true_or, hjeq,
              Nat.lt_succ_self, Bool.and_true]
        · have hpos_ne : (if j < p then j else j - 1) ≠ k := by
            intro heq
            apply hjeq
            by_cases hjp2 : j < p
            · simp only [hjp2, ↓reduceIte] at heq; subst heq; simp [hjp2]
            · simp only [hjp2, ↓reduceIte] at heq; subst heq
              have hnot : ¬ (j - 1 < p) := by omega
              simp only [hnot, ↓reduceIte]; omega
          have hiff : ((if k < p then k else k + 1) < j) ↔ ((if k < p then k else k + 1) < j + 1) := by
            omega
          cases htb : h.testBit j
          · simp [hiff]
          · simp only [↓reduceIte, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
              Nat.testBit_two_pow, decide_eq_false hpos_ne, Bool.or_false, hiff]

theorem hypPivotMask_testBit {d h p k : ℕ} (hp : p < d) (hk : k < d - 1) :
    (hypPivotMask d h p).testBit k = h.testBit (if k < p then k else k + 1) := by
  unfold hypPivotMask
  rw [hypPivotMaskGo_testBit]
  have hlt : (if k < p then k else k + 1) < d := by split_ifs <;> omega
  simp [hlt]

/-- Linear substitution mask for original variable `v` on the hyperplane `{h · x = γ}`. -/
def hypOrigLin (d h v : ℕ) : ℕ :=
  let p := lsbIdx d h
  if v < p then 1 <<< v
  else if v == p then hypPivotMask d h p
  else 1 <<< (v - 1)

theorem hypOrigLin_lt {d h v : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ d) (hv : v < d) :
    hypOrigLin d h v < 2 ^ (d - 1) := by
  have hp := lsbIdx_lt hpos hlt
  unfold hypOrigLin
  dsimp only
  split_ifs with h1 h2
  · rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  · exact hypPivotMask_lt hp
  · simp only [beq_iff_eq] at h2
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)

/-- Affine hyperplane embedding `φ_{h, γ} : (Fin (d - 1) → Bool) → (Fin d → Bool)` onto `{h · x = γ}`. -/
def hypEmbed (d h : ℕ) (γ : Bool) (y : Fin (d - 1) → Bool) (v : Fin d) : Bool :=
  let p := lsbIdx d h
  if v.val < p then
    if hv' : v.val < d - 1 then y ⟨v.val, hv'⟩ else false
  else if v.val = p then
    z2ToBool (boolToZ2 γ + linForm (natToVec (d - 1) (hypPivotMask d h p)) y)
  else
    if hv' : v.val - 1 < d - 1 then y ⟨v.val - 1, hv'⟩ else false

/-- Coordinate projection dropping pivot `p = lsbIdx d h`. -/
def hypProj (d h : ℕ) (x : Fin d → Bool) (k : Fin (d - 1)) : Bool :=
  let p := lsbIdx d h
  if hk : k.val < p then x ⟨k.val, by omega⟩ else x ⟨k.val + 1, by omega⟩

private theorem linForm_natToVec_two_pow {d k : ℕ} (hk : k < d) (y : Fin d → Bool) :
    linForm (natToVec d (1 <<< k)) y = boolToZ2 (y ⟨k, hk⟩) := by
  unfold linForm natToVec
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp [Nat.shiftLeft_eq]
  · intro j _ hjk
    have hne : k ≠ j.val := fun h => hjk (Fin.ext h.symm)
    simp [Nat.shiftLeft_eq, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem hypEmbed_coord_z2 {d h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ d) (γ : Bool)
    (y : Fin (d - 1) → Bool) (v : Fin d) :
    boolToZ2 (hypEmbed d h γ y v) =
      (if v.val = lsbIdx d h then boolToZ2 γ else 0) +
        linForm (natToVec (d - 1) (hypOrigLin d h v.val)) y := by
  have hp := lsbIdx_lt hpos hlt
  unfold hypEmbed hypOrigLin
  dsimp only
  by_cases h1 : v.val < lsbIdx d h
  · have hne : v.val ≠ lsbIdx d h := by omega
    have hv' : v.val < d - 1 := by omega
    simp only [h1, hv', ↓reduceDIte, ↓reduceIte, hne, zero_add]
    exact (linForm_natToVec_two_pow hv' y).symm
  · by_cases h2 : v.val = lsbIdx d h
    · simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte, beq_self_eq_true, boolToZ2_z2ToBool]
    · have h2b : (v.val == lsbIdx d h) = false := beq_false_of_ne h2
      have hv' : v.val - 1 < d - 1 := by have := v.isLt; omega
      simp only [h1, hv', ↓reduceDIte, h2, ↓reduceIte, h2b, Bool.false_eq_true, zero_add]
      exact (linForm_natToVec_two_pow hv' y).symm

theorem hypEmbed_isAffineMap {d h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ d) (γ : Bool) :
    IsAffineMap (hypEmbed d h γ) := by
  intro v
  have heq : (fun y => boolToZ2 (hypEmbed d h γ y v)) =
      constFun (if v.val = lsbIdx d h then boolToZ2 γ else 0) +
        linForm (natToVec (d - 1) (hypOrigLin d h v.val)) := by
    funext y; exact hypEmbed_coord_z2 hpos hlt γ y v
  rw [heq]
  exact Submodule.add_mem _ (constFun_mem_affineSubspace _) (linForm_mem_affineSubspace _)

theorem hypProj_isAffineMap (d h : ℕ) : IsAffineMap (hypProj d h) := by
  intro k
  unfold hypProj
  dsimp only
  split_ifs
  · exact coord_mem_affineSubspace d _
  · exact coord_mem_affineSubspace d _

theorem hypProj_hypEmbed {d h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ d) (γ : Bool)
    (y : Fin (d - 1) → Bool) :
    hypProj d h (hypEmbed d h γ y) = y := by
  have hp := lsbIdx_lt hpos hlt
  funext k
  unfold hypProj hypEmbed
  dsimp only
  by_cases h1 : k.val < lsbIdx d h
  · have hlt' : k.val < d - 1 := k.isLt
    simp only [h1, hlt', ↓reduceDIte, ↓reduceIte]
  · have hgt1 : ¬ (k.val + 1 < lsbIdx d h) := by omega
    have hne : k.val + 1 ≠ lsbIdx d h := by omega
    have hlt' : k.val + 1 - 1 < d - 1 := by omega
    simp only [h1, hgt1, hne, hlt', ↓reduceDIte, ↓reduceIte]
    apply congrArg y; ext; simp

theorem hypEmbed_linForm {d h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ d) (γ : Bool)
    (y : Fin (d - 1) → Bool) :
    linForm (natToVec d h) (hypEmbed d h γ y) = boolToZ2 γ := by
  have hp := lsbIdx_lt hpos hlt
  have hptb := lsbIdx_testBit hpos hlt
  let pF : Fin d := ⟨lsbIdx d h, hp⟩
  unfold linForm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pF)]
  have hpTerm : natToVec d h pF * boolToZ2 (hypEmbed d h γ y pF) =
      boolToZ2 γ + linForm (natToVec (d - 1) (hypPivotMask d h (lsbIdx d h))) y := by
    have hnat : natToVec d h pF = 1 := by simp [natToVec, pF, hptb]
    rw [hnat, one_mul, hypEmbed_coord_z2 hpos hlt γ y pF]
    simp [pF, hypOrigLin]
  have hrest : (∑ v ∈ Finset.univ.erase pF, natToVec d h v * boolToZ2 (hypEmbed d h γ y v)) =
      linForm (natToVec (d - 1) (hypPivotMask d h (lsbIdx d h))) y := by
    by_cases hd1 : d ≤ 1
    · have h0 : d - 1 = 0 := by omega
      have hU : Finset.univ.erase pF = ∅ := by
        ext v; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false, not_not]
        ext; have := v.isLt; omega
      rw [hU, Finset.sum_empty]
      unfold linForm
      exact (Finset.sum_eq_zero fun k _ => by have := k.isLt; omega).symm
    · unfold linForm
      refine Finset.sum_nbij'
        (fun v => ⟨if v.val < lsbIdx d h then v.val else v.val - 1, by
          have := v.isLt; split_ifs <;> omega⟩)
        (fun k => ⟨if k.val < lsbIdx d h then k.val else k.val + 1, by
          have := k.isLt; split_ifs <;> omega⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k _
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro heq
        have := congrArg Fin.val heq
        dsimp only [pF] at this
        split_ifs at this <;> omega
      · intro v hv
        have hne : v.val ≠ lsbIdx d h := fun h => (Finset.mem_erase.mp hv).1 (Fin.ext h)
        ext; dsimp only
        split_ifs <;> omega
      · intro k _
        ext; dsimp only
        split_ifs <;> omega
      · intro v hv
        have hne : v.val ≠ lsbIdx d h := fun h => (Finset.mem_erase.mp hv).1 (Fin.ext h)
        have h1 : (if (if v.val < lsbIdx d h then v.val else v.val - 1) < lsbIdx d h
            then (if v.val < lsbIdx d h then v.val else v.val - 1)
            else (if v.val < lsbIdx d h then v.val else v.val - 1) + 1) = v.val := by
          split_ifs <;> omega
        have htb : (hypPivotMask d h (lsbIdx d h)).testBit
            (if v.val < lsbIdx d h then v.val else v.val - 1) = h.testBit v.val := by
          rw [hypPivotMask_testBit hp (by have := v.isLt; split_ifs <;> omega), h1]
        congr 1
        · simp [natToVec, htb]
        · unfold hypEmbed; dsimp only
          by_cases hvlt : v.val < lsbIdx d h
          · have hv' : v.val < d - 1 := by omega
            simp only [hvlt, hv', ↓reduceDIte, ↓reduceIte]
          · have hv' : v.val - 1 < d - 1 := by have := v.isLt; omega
            simp only [hvlt, hne, hv', ↓reduceDIte, ↓reduceIte]
  rw [hpTerm, hrest, add_assoc, z2_add_self, add_zero]

theorem hypEmbed_hypProj {d h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ d) (γ : Bool)
    {x : Fin d → Bool} (hx : linForm (natToVec d h) x = boolToZ2 γ) :
    hypEmbed d h γ (hypProj d h x) = x := by
  have hp := lsbIdx_lt hpos hlt
  have hptb := lsbIdx_testBit hpos hlt
  let pF : Fin d := ⟨lsbIdx d h, hp⟩
  funext v
  unfold hypEmbed
  dsimp only
  by_cases h1 : v.val < lsbIdx d h
  · have hv' : v.val < d - 1 := by omega
    simp only [h1, hv', ↓reduceDIte, ↓reduceIte, hypProj]
  · by_cases h2 : v.val = lsbIdx d h
    · simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
      apply boolToZ2_inj
      rw [boolToZ2_z2ToBool]
      have hsum : linForm (natToVec d h) x =
          boolToZ2 (x pF) + linForm (natToVec (d - 1) (hypPivotMask d h (lsbIdx d h))) (hypProj d h x) := by
        unfold linForm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pF)]
        congr 1
        · simp [natToVec, pF, hptb]
        · by_cases hd1 : d ≤ 1
          · have hU : Finset.univ.erase pF = ∅ := by
              ext u; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false, not_not]
              ext; have := u.isLt; omega
            rw [hU, Finset.sum_empty]
            exact (Finset.sum_eq_zero fun k _ => by have := k.isLt; omega).symm
          · refine Finset.sum_nbij'
              (fun u => ⟨if u.val < lsbIdx d h then u.val else u.val - 1, by
                have := u.isLt; split_ifs <;> omega⟩)
              (fun k => ⟨if k.val < lsbIdx d h then k.val else k.val + 1, by
                have := k.isLt; split_ifs <;> omega⟩)
              ?_ ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro k _
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
              intro heq; have := congrArg Fin.val heq; dsimp only [pF] at this; split_ifs at this <;> omega
            · intro u hu
              have hne : u.val ≠ lsbIdx d h := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
              ext; dsimp only; split_ifs <;> omega
            · intro k _; ext; dsimp only; split_ifs <;> omega
            · intro u hu
              have hne : u.val ≠ lsbIdx d h := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
              have hidx : (if (if u.val < lsbIdx d h then u.val else u.val - 1) < lsbIdx d h
                  then (if u.val < lsbIdx d h then u.val else u.val - 1)
                  else (if u.val < lsbIdx d h then u.val else u.val - 1) + 1) = u.val := by
                split_ifs <;> omega
              have htb : (hypPivotMask d h (lsbIdx d h)).testBit
                  (if u.val < lsbIdx d h then u.val else u.val - 1) = h.testBit u.val := by
                rw [hypPivotMask_testBit hp (by have := u.isLt; split_ifs <;> omega), hidx]
              congr 1
              · simp [natToVec, htb]
              · unfold hypProj; dsimp only
                apply congrArg boolToZ2
                by_cases hu' : u.val < lsbIdx d h
                · simp only [hu', ↓reduceIte, ↓reduceDIte]
                · have hu2 : ¬ (u.val - 1 < lsbIdx d h) := by omega
                  simp only [hu', hu2, ↓reduceIte, ↓reduceDIte]
                  apply congrArg x; ext; dsimp; omega
      have hvp : v = pF := Fin.ext h2
      rw [hvp, ← hx, hsum, add_assoc, z2_add_self, add_zero]
    · have hv' : v.val - 1 < d - 1 := by have := v.isLt; omega
      have hnot : ¬ (v.val - 1 < lsbIdx d h) := by omega
      simp only [h1, h2, hv', hnot, ↓reduceDIte, ↓reduceIte, hypProj]
      apply congrArg x; ext; dsimp; omega

/-- Packed alternating matrix of the `r`-th output of `polyMulF2Asym na nb` under linear substitution `origLin`. -/
def rawMulAltRowGo (na nb dSub : ℕ) (origLin : ℕ → ℕ) (r : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc =>
      let acc' := if i ≤ r && r - i < nb then
          acc ^^^ wedgePacked dSub (origLin i) (origLin (na + (r - i)))
        else acc
      rawMulAltRowGo na nb dSub origLin r i acc'

def rawRestrictedMulAlts (na nb : ℕ) (h : Option ℕ) : List Nat :=
  let d := na + nb
  let dSub := match h with | none => d | some _ => d - 1
  let origLin : ℕ → ℕ := match h with
    | none => fun v => 1 <<< v
    | some h0 => fun v => hypOrigLin d h0 v
  (List.range (na + nb - 1)).map fun r => rawMulAltRowGo na nb dSub origLin r na 0

private theorem natToAltMat_rawMulAltRowGo (na nb dSub : ℕ) (hd : dSub ≤ 16)
    (origLin : ℕ → ℕ) (hlin_lt : ∀ v < na + nb, origLin v < 2 ^ dSub) (r : ℕ) :
    ∀ (n acc : ℕ), n ≤ na →
      natToAltMat dSub (rawMulAltRowGo na nb dSub origLin r n acc) =
        natToAltMat dSub acc +
          ∑ i : Fin na, if i.val < n then
            ∑ j : Fin nb, if i.val + j.val = r then
              wedgeMat (natToVec dSub (origLin i.val)) (natToVec dSub (origLin (na + j.val)))
            else 0
          else 0
  | 0, acc, _ => by simp [rawMulAltRowGo]
  | n + 1, acc, hn => by
      simp only [rawMulAltRowGo]
      rw [natToAltMat_rawMulAltRowGo na nb dSub hd origLin hlin_lt r n _ (by omega)]
      have hsplit : (∑ i : Fin na, if i.val < n + 1 then
            ∑ j : Fin nb, if i.val + j.val = r then
              wedgeMat (natToVec dSub (origLin i.val)) (natToVec dSub (origLin (na + j.val)))
            else 0
          else 0) =
          (∑ j : Fin nb, if n + j.val = r then
              wedgeMat (natToVec dSub (origLin n)) (natToVec dSub (origLin (na + j.val)))
            else 0) +
          (∑ i : Fin na, if i.val < n then
            ∑ j : Fin nb, if i.val + j.val = r then
              wedgeMat (natToVec dSub (origLin i.val)) (natToVec dSub (origLin (na + j.val)))
            else 0
          else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨n, by omega⟩ : Fin na))]
        congr 1
        · simp
        · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨n, by omega⟩ : Fin na))]
          have hz : (if n < n then
              ∑ j : Fin nb, if n + j.val = r then
                wedgeMat (natToVec dSub (origLin n)) (natToVec dSub (origLin (na + j.val)))
              else 0
            else 0) = 0 := by simp
          rw [hz, add_zero]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i.val ≠ n := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          have hiff : (i.val < n + 1) ↔ (i.val < n) := by omega
          simp [hiff]
      rw [hsplit]
      by_cases hc : n ≤ r ∧ r - n < nb
      · have hcb : (n ≤ r && r - n < nb) = true := by simp [hc]
        simp only [hcb, ↓reduceIte]
        rw [natToAltMat_xor, natToAltMat_wedgePacked hd (hlin_lt n (by omega)) (hlin_lt (na + (r - n)) (by omega))]
        have hjsum : (∑ j : Fin nb, if n + j.val = r then
            wedgeMat (natToVec dSub (origLin n)) (natToVec dSub (origLin (na + j.val)))
          else 0) = wedgeMat (natToVec dSub (origLin n)) (natToVec dSub (origLin (na + (r - n)))) := by
          rw [Finset.sum_eq_single ⟨r - n, hc.2⟩]
          · have : n + (r - n) = r := by omega
            simp [this]
          · intro j _ hjne
            have : n + j.val ≠ r := fun h => hjne (Fin.ext (by dsimp; omega))
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hjsum, add_assoc]
      · have hcb : (n ≤ r && r - n < nb) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [hcb, Bool.false_eq_true, ↓reduceIte]
        have hjsum : (∑ j : Fin nb, if n + j.val = r then
            wedgeMat (natToVec dSub (origLin n)) (natToVec dSub (origLin (na + j.val)))
          else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have : n + j.val ≠ r := by omega
          simp [this]
        rw [hjsum, zero_add]

private theorem altMat_polyMulF2Asym_affine_comp {na nb dSub : ℕ} (hd : dSub ≤ 16)
    (φ : (Fin dSub → Bool) → (Fin (na + nb) → Bool))
    (cVec : Fin (na + nb) → ZMod 2) (origLin : ℕ → ℕ)
    (hlin_lt : ∀ v < na + nb, origLin v < 2 ^ dSub)
    (hφ_eq : ∀ (y : Fin dSub → Bool) (v : Fin (na + nb)),
      boolToZ2 (φ y v) = cVec v + linForm (natToVec dSub (origLin v.val)) y)
    (r : Fin (na + nb - 1)) :
    altMat (boolFunToZ2 (fun y => polyMulF2Asym na nb (φ y) r)) =
      natToAltMat dSub (rawMulAltRowGo na nb dSub origLin r.val na 0) := by
  have hfun : boolFunToZ2 (fun y => polyMulF2Asym na nb (φ y) r) =
      ∑ i : Fin na, ∑ j : Fin nb,
        if i.val + j.val = r.val then
          (constFun (cVec (Fin.castAdd nb i)) + linForm (natToVec dSub (origLin i.val))) *
          (constFun (cVec (Fin.natAdd na j)) + linForm (natToVec dSub (origLin (na + j.val))))
        else 0 := by
    funext y
    simp only [boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [Pi.mul_apply, Pi.add_apply, constFun]
      rw [hφ_eq y (Fin.castAdd nb i), hφ_eq y (Fin.natAdd na j)]
      rfl
    · rfl
  rw [hfun, altMat_sum]
  have h1 : (∑ i : Fin na, altMat (∑ j : Fin nb,
      if i.val + j.val = r.val then
        (constFun (cVec (Fin.castAdd nb i)) + linForm (natToVec dSub (origLin i.val))) *
        (constFun (cVec (Fin.natAdd na j)) + linForm (natToVec dSub (origLin (na + j.val))))
      else 0)) =
      ∑ i : Fin na, ∑ j : Fin nb,
        if i.val + j.val = r.val then
          wedgeMat (natToVec dSub (origLin i.val)) (natToVec dSub (origLin (na + j.val)))
        else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [altMat_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · have hexp :
          (constFun (cVec (Fin.castAdd nb i)) + linForm (natToVec dSub (origLin i.val))) *
          (constFun (cVec (Fin.natAdd na j)) + linForm (natToVec dSub (origLin (na + j.val)))) =
          (constFun (cVec (Fin.castAdd nb i) * cVec (Fin.natAdd na j)) +
           cVec (Fin.castAdd nb i) • linForm (natToVec dSub (origLin (na + j.val))) +
           cVec (Fin.natAdd na j) • linForm (natToVec dSub (origLin i.val))) +
          linForm (natToVec dSub (origLin i.val)) * linForm (natToVec dSub (origLin (na + j.val))) := by
        funext y; simp [constFun]; ring
      rw [hexp, altMat_add, altMat_eq_zero_of_affine, zero_add, altMat_linForm_mul_linForm]
      exact Submodule.add_mem _ (Submodule.add_mem _ (constFun_mem_affineSubspace _)
        (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
        (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))
    · exact altMat_eq_zero_of_affine (Submodule.zero_mem _)
  rw [h1]
  have hraw := natToAltMat_rawMulAltRowGo na nb dSub hd origLin hlin_lt r.val na 0 le_rfl
  simpa [natToAltMat_zero] using hraw.symm

theorem altMat_polyMulF2Asym_none {na nb : ℕ} (hd : na + nb ≤ 16) (r : Fin (na + nb - 1)) :
    altMat (boolFunToZ2 (fun x => polyMulF2Asym na nb x r)) =
      natToAltMat (na + nb) ((rawRestrictedMulAlts na nb none)[r.val]'(by simp [rawRestrictedMulAlts])) := by
  have h := altMat_polyMulF2Asym_affine_comp (na := na) (nb := nb) (dSub := na + nb) hd
    id (fun _ => 0) (fun v => 1 <<< v)
    (fun v hv => by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hv)
    (fun y v => by simp [linForm_natToVec_two_pow v.isLt]) r
  simpa [rawRestrictedMulAlts] using h

theorem altMat_polyMulF2Asym_hypEmbed {na nb h0 : ℕ} (hd : na + nb - 1 ≤ 16)
    (hpos : 0 < h0) (hlt : h0 < 2 ^ (na + nb)) (γ : Bool) (r : Fin (na + nb - 1)) :
    altMat (boolFunToZ2 (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y) r)) =
      natToAltMat (na + nb - 1) ((rawRestrictedMulAlts na nb (some h0))[r.val]'(by simp [rawRestrictedMulAlts])) := by
  have h := altMat_polyMulF2Asym_affine_comp (na := na) (nb := nb) (dSub := na + nb - 1) hd
    (hypEmbed (na + nb) h0 γ)
    (fun v => if v.val = lsbIdx (na + nb) h0 then boolToZ2 γ else 0)
    (fun v => hypOrigLin (na + nb) h0 v)
    (fun v hv => hypOrigLin_lt hpos hlt hv)
    (fun y v => hypEmbed_coord_z2 hpos hlt γ y v) r
  simpa [rawRestrictedMulAlts] using h

/-- Pure-`Bool` checker verifying that `c.basisS` spans the EXACT same quadratic subspace as
`rawRestrictedMulAlts na nb h` (in both directions via `basisCoords` and `outCoords`). -/
def checkRestrictedMulMatch (na nb : ℕ) (h : Option ℕ) (c : Tier1Cert)
    (basisCoords outCoords : List Nat) : Bool :=
  let dSub := match h with | none => na + nb | some _ => na + nb - 1
  let rawAlts := rawRestrictedMulAlts na nb h
  c.d == dSub &&
  basisCoords.length == c.basisS.length &&
  (c.basisS.zip basisCoords).all (fun (S, m) => xorList rawAlts m 0 == S) &&
  outCoords.length == rawAlts.length &&
  (rawAlts.zip outCoords).all (fun (R, m) => xorList c.basisS m 0 == R)

private theorem certAmbientSubspace_eq_of_altMat_match {d r₁ : ℕ}
    (c : Tier1Cert) (hcD : c.d = d) (F : (Fin d → Bool) → Fin r₁ → Bool)
    (hF_p2 : ∀ r : Fin r₁, boolFunToZ2 (fun y => F y r) ∈ polySubspace d 2)
    (rawAlts : List Nat) (hraw_len : rawAlts.length = r₁)
    (hF_alt : ∀ r : Fin r₁, altMat (boolFunToZ2 (fun y => F y r)) =
      natToAltMat d (rawAlts[r.val]'(by omega)))
    (_hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (basisCoords outCoords : List Nat)
    (hbc_len : basisCoords.length = c.basisS.length)
    (hbc_ok : (c.basisS.zip basisCoords).all (fun (S, m) => xorList rawAlts m 0 == S) = true)
    (hoc_len : outCoords.length = rawAlts.length)
    (hoc_ok : (rawAlts.zip outCoords).all (fun (R, m) => xorList c.basisS m 0 == R) = true) :
    (hcD ▸ certAmbientSubspace c : Submodule (ZMod 2) (F2Fun d)) = ambientSubspace F := by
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
    change boolFunToZ2 (fun y => F y r) ∈ certAmbientSubspace c
    rw [hfeq]
    exact Submodule.add_mem _ (Submodule.mem_sup_right (quadFunOfAlt_xorList_mem_span c.basisS m))
      (Submodule.mem_sup_left haff)

private theorem oneSlackSealed_cast {d₁ d₂ : ℕ} (h : d₁ = d₂) {A : Submodule (ZMod 2) (F2Fun d₁)}
    (hS : OneSlackSealed A) : OneSlackSealed (h ▸ A) := by
  subst h; exact hS

private theorem polyMulF2Asym_mem_polySubspace_two {na nb dSub : ℕ}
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

theorem certAmbientSubspace_eq_mul_none {na nb : ℕ} (hd : na + nb ≤ 16)
    (c : Tier1Cert) (basisCoords outCoords : List Nat)
    (hchk : checkTier1Cert c = true)
    (hmatch : checkRestrictedMulMatch na nb none c basisCoords outCoords = true) :
    ∃ hD : c.d = na + nb,
      (hD ▸ certAmbientSubspace c : Submodule (ZMod 2) (F2Fun (na + nb))) =
        ambientSubspace (polyMulF2Asym na nb) := by
  unfold checkTier1Cert at hchk
  obtain ⟨_, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hbAlt_b, _⟩ := bool_guard_not_false hchk
  have hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S) := fun S hS =>
    isAltMat_of_isPackedAltMat (List.all_eq_true.mp hbAlt_b S hS)
  unfold checkRestrictedMulMatch at hmatch
  dsimp only at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨⟨hD, hbc_len⟩, hbc_ok⟩, hoc_len⟩, hoc_ok⟩
  refine ⟨hD, certAmbientSubspace_eq_of_altMat_match c hD (polyMulF2Asym na nb)
    (fun r => polyMulF2Asym_mem_polySubspace_two (fun i => coord_mem_affineSubspace _ i) r)
    (rawRestrictedMulAlts na nb none) (by simp [rawRestrictedMulAlts])
    (fun r => altMat_polyMulF2Asym_none hd r) hbAlt basisCoords outCoords
    hbc_len hbc_ok hoc_len hoc_ok⟩

theorem oneSlackSealed_mul_of_tier1Cert {na nb : ℕ} (hd : na + nb ≤ 16)
    (c : Tier1Cert) (basisCoords outCoords : List Nat)
    (hchk : checkTier1Cert c = true)
    (hmatch : checkRestrictedMulMatch na nb none c basisCoords outCoords = true) :
    OneSlackSealed (ambientSubspace (polyMulF2Asym na nb)) := by
  obtain ⟨hD, heq⟩ := certAmbientSubspace_eq_mul_none hd c basisCoords outCoords hchk hmatch
  exact heq ▸ oneSlackSealed_cast hD (oneSlackSealed_of_tier1Cert c hchk)

theorem oneSlackSealed_mul_hypEmbed_of_tier1Cert {na nb h0 : ℕ} (hd : na + nb - 1 ≤ 16)
    (hpos : 0 < h0) (hlt : h0 < 2 ^ (na + nb))
    (c : Tier1Cert) (basisCoords outCoords : List Nat)
    (hchk : checkTier1Cert c = true)
    (hmatch : checkRestrictedMulMatch na nb (some h0) c basisCoords outCoords = true) :
    ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y))) := by
  intro γ
  have hseal := oneSlackSealed_of_tier1Cert c hchk
  unfold checkTier1Cert at hchk
  obtain ⟨_, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hbAlt_b, _⟩ := bool_guard_not_false hchk
  have hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S) := fun S hS =>
    isAltMat_of_isPackedAltMat (List.all_eq_true.mp hbAlt_b S hS)
  unfold checkRestrictedMulMatch at hmatch
  dsimp only at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨⟨hD, hbc_len⟩, hbc_ok⟩, hoc_len⟩, hoc_ok⟩
  have heq := certAmbientSubspace_eq_of_altMat_match c hD
    (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y))
    (fun r => polyMulF2Asym_mem_polySubspace_two (hypEmbed_isAffineMap hpos hlt γ) r)
    (rawRestrictedMulAlts na nb (some h0)) (by simp [rawRestrictedMulAlts])
    (fun r => altMat_polyMulF2Asym_hypEmbed hd hpos hlt γ r) hbAlt basisCoords outCoords
    hbc_len hbc_ok hoc_len hoc_ok
  exact heq ▸ oneSlackSealed_cast hD hseal

/-! ### 4.3 Symmetry Group `G(n_a, n_b)` (`P`, `R`, `S`), Orbit Bitmasks, & Hyperplane Invariance -/

inductive SymGen where
  | P
  | R
  | S
  deriving DecidableEq, Repr

/-- Pascal/Lucas linear involution `t ↦ t + 1` on `𝔽₂^{na + nb}`. -/
def mulSymP (na nb : ℕ) (x : Fin (na + nb) → Bool) (k : Fin (na + nb)) : Bool :=
  if _ : k.val < na then
    z2ToBool (∑ i : Fin na, if (i.val &&& k.val) == k.val then boolToZ2 (x (Fin.castAdd nb i)) else 0)
  else
    z2ToBool (∑ i : Fin nb, if (i.val &&& (k.val - na)) == (k.val - na) then boolToZ2 (x (Fin.natAdd na i)) else 0)

/-- Reversal involution `t^d a(1/t), t^d b(1/t)` on `𝔽₂^{na + nb}`. -/
def mulSymR (na nb : ℕ) (x : Fin (na + nb) → Bool) (k : Fin (na + nb)) : Bool :=
  if hk : k.val < na then x ⟨na - 1 - k.val, by omega⟩
  else x ⟨na + (nb - 1 - (k.val - na)), by omega⟩

/-- Operand-swap involution `a ↔ b` (when `na = nb`; identity otherwise). -/
def mulSymS (na nb : ℕ) (x : Fin (na + nb) → Bool) (k : Fin (na + nb)) : Bool :=
  if hna : na = nb then
    if hk : k.val < na then x ⟨k.val + na, by omega⟩
    else x ⟨k.val - na, by omega⟩
  else x k

def paritySubmask (h off i : ℕ) : ℕ → Bool → Bool
  | 0, acc => acc
  | k + 1, acc =>
      paritySubmask h off i k (if (i &&& k) == k && h.testBit (off + k) then !acc else acc)

def symActPBlock (n h off : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc =>
      let acc' := if paritySubmask h off i n false then acc ||| (1 <<< (off + i)) else acc
      symActPBlock n h off i acc'

def symActRBlock (n h off : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc =>
      let acc' := if h.testBit (off + (n - 1 - i)) then acc ||| (1 <<< (off + i)) else acc
      symActRBlock n h off i acc'

/-- Dual action of a generator `g ∈ {P, R, S}` on hyperplane masks `h < 2^{na + nb}`. -/
def symActGen (na nb : ℕ) : SymGen → ℕ → ℕ
  | .P, h => symActPBlock nb h na nb (symActPBlock na h 0 na 0)
  | .R, h => symActRBlock nb h na nb (symActRBlock na h 0 na 0)
  | .S, h => if na == nb then ((h &&& ((1 <<< na) - 1)) <<< na) ||| ((h >>> na) &&& ((1 <<< na) - 1)) else h

/-- Apply a word of symmetry generators sequentially to a hyperplane mask `h`. -/
def symActWord (na nb : ℕ) (w : List SymGen) (h : ℕ) : ℕ :=
  w.foldl (fun acc g => symActGen na nb g acc) h

/-- Pure-`Bool` checker for the Pascal/Lucas involution & Vandermonde identities on `(na, nb)`. -/
def checkPascalValid (na nb : ℕ) : Bool :=
  (List.range na).all (fun k => (List.range na).all fun i =>
    let p := (List.range na).foldl (fun acc m =>
      if (m &&& i) == i && (k &&& m) == m then !acc else acc) false
    p == (k == i)) &&
  (List.range nb).all (fun k => (List.range nb).all fun i =>
    let p := (List.range nb).foldl (fun acc m =>
      if (m &&& i) == i && (k &&& m) == m then !acc else acc) false
    p == (k == i)) &&
  (List.range na).all (fun k => (List.range nb).all fun l => (List.range (na + nb - 1)).all fun r =>
    let p := (List.range na).foldl (fun acc i =>
      if i ≤ r && r - i < nb && (k &&& i) == i && (l &&& (r - i)) == (r - i) then !acc else acc) false
    p == (((k + l) &&& r) == r))

private theorem foldl_xor_bool_z2 (n : ℕ) (f : ℕ → Bool) :
    ∀ (m : ℕ) (init : Bool),
      boolToZ2 ((List.range m).foldl (fun acc k => if f k then !acc else acc) init) =
        boolToZ2 init + ∑ k : Fin m, if f k.val then (1 : ZMod 2) else 0
  | 0, init => by simp
  | m + 1, init => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Fin.sum_univ_castSucc]
      have ih := foldl_xor_bool_z2 n f m init
      have hstep : ∀ (b c : Bool),
          boolToZ2 (if c then !b else b) = boolToZ2 b + (if c then (1 : ZMod 2) else 0) := by
        intro b c; cases b <;> cases c <;> decide
      rw [hstep, ih, add_assoc]
      rfl

private theorem paritySubmask_z2 (h off i : ℕ) :
    ∀ (n : ℕ) (acc : Bool),
      boolToZ2 (paritySubmask h off i n acc) =
        boolToZ2 acc + ∑ k : Fin n, if (i &&& k.val) == k.val && h.testBit (off + k.val) then (1 : ZMod 2) else 0
  | 0, acc => by simp [paritySubmask]
  | n + 1, acc => by
      simp only [paritySubmask]
      rw [paritySubmask_z2 h off i n, Fin.sum_univ_castSucc]
      have hstep : ∀ (b c : Bool),
          boolToZ2 (if c then !b else b) = boolToZ2 b + (if c then (1 : ZMod 2) else 0) := by
        intro b c; cases b <;> cases c <;> decide
      rw [hstep]; simp only [Fin.val_castSucc, Fin.val_last]; ring

private theorem symActPBlock_lt (n h off d : ℕ) (hbound : off + n ≤ d) :
    ∀ (m acc : ℕ), m ≤ n → acc < 2 ^ d → symActPBlock n h off m acc < 2 ^ d
  | 0, acc, _, hacc => hacc
  | m + 1, acc, hm, hacc => by
      simp only [symActPBlock]
      apply symActPBlock_lt n h off d hbound m _ (by omega)
      split_ifs
      · rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.or_lt_two_pow hacc (Nat.pow_lt_pow_right (by omega) (by omega))
      · exact hacc

private theorem symActPBlock_testBit (n h off k : ℕ) :
    ∀ (m acc : ℕ),
      (symActPBlock n h off m acc).testBit k =
        (acc.testBit k || (decide (off ≤ k ∧ k < off + m) && paritySubmask h off (k - off) n false))
  | 0, acc => by simp [symActPBlock]
  | m + 1, acc => by
      simp only [symActPBlock]
      rw [symActPBlock_testBit n h off k m]
      by_cases hk : k = off + m
      · subst hk
        have hsub : off + m - off = m := by omega
        have hlt : off ≤ off + m ∧ off + m < off + (m + 1) := by omega
        rw [hsub]
        cases hp : paritySubmask h off m n false
        · simp [hlt]
        · simp [hlt, Nat.testBit_or, Nat.shiftLeft_eq]
      · have hiff : (off ≤ k ∧ k < off + m) ↔ (off ≤ k ∧ k < off + (m + 1)) := by omega
        have hne : off + m ≠ k := fun heq => hk heq.symm
        cases hp : paritySubmask h off m n false
        · simp [hiff]
        · simp [hiff, Nat.testBit_or, Nat.shiftLeft_eq, hne]

private theorem symActRBlock_lt (n h off d : ℕ) (hbound : off + n ≤ d) :
    ∀ (m acc : ℕ), m ≤ n → acc < 2 ^ d → symActRBlock n h off m acc < 2 ^ d
  | 0, acc, _, hacc => hacc
  | m + 1, acc, hm, hacc => by
      simp only [symActRBlock]
      apply symActRBlock_lt n h off d hbound m _ (by omega)
      split_ifs
      · rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.or_lt_two_pow hacc (Nat.pow_lt_pow_right (by omega) (by omega))
      · exact hacc

private theorem symActRBlock_testBit (n h off k : ℕ) :
    ∀ (m acc : ℕ),
      (symActRBlock n h off m acc).testBit k =
        (acc.testBit k || (decide (off ≤ k ∧ k < off + m) && h.testBit (off + (n - 1 - (k - off)))))
  | 0, acc => by simp [symActRBlock]
  | m + 1, acc => by
      simp only [symActRBlock]
      rw [symActRBlock_testBit n h off k m]
      by_cases hk : k = off + m
      · subst hk
        have hsub : off + m - off = m := by omega
        have hlt : off ≤ off + m ∧ off + m < off + (m + 1) := by omega
        rw [hsub]
        cases hp : h.testBit (off + (n - 1 - m))
        · simp [hlt]
        · simp [hlt, Nat.testBit_or, Nat.shiftLeft_eq]
      · have hiff : (off ≤ k ∧ k < off + m) ↔ (off ≤ k ∧ k < off + (m + 1)) := by omega
        have hne : off + m ≠ k := fun heq => hk heq.symm
        cases hp : h.testBit (off + (n - 1 - m))
        · simp [hiff]
        · simp [hiff, Nat.testBit_or, Nat.shiftLeft_eq, hne]

theorem symActGen_lt (na nb : ℕ) (g : SymGen) {h : ℕ} (hh : h < 2 ^ (na + nb)) :
    symActGen na nb g h < 2 ^ (na + nb) := by
  cases g with
  | P =>
      exact symActPBlock_lt nb h na (na + nb) le_rfl nb _ le_rfl
        (symActPBlock_lt na h 0 (na + nb) (by omega) na 0 le_rfl (Nat.two_pow_pos _))
  | R =>
      exact symActRBlock_lt nb h na (na + nb) le_rfl nb _ le_rfl
        (symActRBlock_lt na h 0 (na + nb) (by omega) na 0 le_rfl (Nat.two_pow_pos _))
  | S =>
      unfold symActGen
      split_ifs with hna
      · have heq : na = nb := beq_iff_eq.mp hna
        subst heq
        have hlo : (h &&& ((1 <<< na) - 1)) <<< na < 2 ^ (na + na) := by
          have h1 : h &&& ((1 <<< na) - 1) < 2 ^ na := by
            rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
            exact Nat.mod_lt _ (Nat.two_pow_pos _)
          rw [Nat.shiftLeft_eq, Nat.pow_add]
          exact Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
        have hhi : (h >>> na) &&& ((1 <<< na) - 1) < 2 ^ (na + na) := by
          have h1 : (h >>> na) &&& ((1 <<< na) - 1) < 2 ^ na := by
            rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
            exact Nat.mod_lt _ (Nat.two_pow_pos _)
          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
        exact Nat.or_lt_two_pow hlo hhi
      · exact hh

private theorem mulSymP_isAffineMap (na nb : ℕ) : IsAffineMap (mulSymP na nb) := by
  intro k
  unfold mulSymP
  split_ifs with hk
  · have heq : (fun x : Fin (na + nb) → Bool =>
        boolToZ2 (z2ToBool (∑ i : Fin na, if (i.val &&& k.val) == k.val then boolToZ2 (x (Fin.castAdd nb i)) else 0))) =
        ∑ i : Fin na, if (i.val &&& k.val) == k.val then (fun x : Fin (na + nb) → Bool => boolToZ2 (x (Fin.castAdd nb i))) else (0 : F2Fun (na + nb)) := by
      funext x; simp only [boolToZ2_z2ToBool, Finset.sum_apply]; refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> rfl
    rw [heq]
    exact Submodule.sum_mem _ fun i _ => by split_ifs; exact coord_mem_affineSubspace _ _; exact Submodule.zero_mem _
  · have heq : (fun x : Fin (na + nb) → Bool =>
        boolToZ2 (z2ToBool (∑ i : Fin nb, if (i.val &&& (k.val - na)) == (k.val - na) then boolToZ2 (x (Fin.natAdd na i)) else 0))) =
        ∑ i : Fin nb, if (i.val &&& (k.val - na)) == (k.val - na) then (fun x : Fin (na + nb) → Bool => boolToZ2 (x (Fin.natAdd na i))) else (0 : F2Fun (na + nb)) := by
      funext x; simp only [boolToZ2_z2ToBool, Finset.sum_apply]; refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> rfl
    rw [heq]
    exact Submodule.sum_mem _ fun i _ => by split_ifs; exact coord_mem_affineSubspace _ _; exact Submodule.zero_mem _

private theorem mulSymR_isAffineMap (na nb : ℕ) : IsAffineMap (mulSymR na nb) := by
  intro k; unfold mulSymR; split_ifs <;> exact coord_mem_affineSubspace _ _

private theorem mulSymS_isAffineMap (na nb : ℕ) : IsAffineMap (mulSymS na nb) := by
  intro k; unfold mulSymS; split_ifs <;> exact coord_mem_affineSubspace _ _

private theorem mulSymP_invol {na nb : ℕ} (hP : checkPascalValid na nb = true)
    (x : Fin (na + nb) → Bool) : mulSymP na nb (mulSymP na nb x) = x := by
  unfold checkPascalValid at hP
  obtain ⟨hPab, _⟩ := Bool.and_eq_true_iff.mp hP
  obtain ⟨hPa, hPb⟩ := Bool.and_eq_true_iff.mp hPab
  funext k
  apply boolToZ2_inj
  unfold mulSymP
  by_cases hk : k.val < na
  · simp only [hk, ↓reduceDIte, boolToZ2_z2ToBool]
    have hinner : (∑ m : Fin na, if (m.val &&& k.val) == k.val then
        boolToZ2 (if h : (Fin.castAdd nb m).val < na then
          z2ToBool (∑ i : Fin na, if (i.val &&& (Fin.castAdd nb m).val) == (Fin.castAdd nb m).val then boolToZ2 (x (Fin.castAdd nb i)) else 0)
        else
          z2ToBool (∑ i : Fin nb, if (i.val &&& ((Fin.castAdd nb m).val - na)) == ((Fin.castAdd nb m).val - na) then boolToZ2 (x (Fin.natAdd na i)) else 0))
        else 0) =
        ∑ i : Fin na, (∑ m : Fin na, if (m.val &&& k.val) == k.val && (i.val &&& m.val) == m.val then (1 : ZMod 2) else 0) *
          boolToZ2 (x (Fin.castAdd nb i)) := by
      have h1 : ∀ m : Fin na,
          (if (m.val &&& k.val) == k.val then
            boolToZ2 (if h : (Fin.castAdd nb m).val < na then
              z2ToBool (∑ i : Fin na, if (i.val &&& (Fin.castAdd nb m).val) == (Fin.castAdd nb m).val then boolToZ2 (x (Fin.castAdd nb i)) else 0)
            else
              z2ToBool (∑ i : Fin nb, if (i.val &&& ((Fin.castAdd nb m).val - na)) == ((Fin.castAdd nb m).val - na) then boolToZ2 (x (Fin.natAdd na i)) else 0))
          else 0) =
          ∑ i : Fin na, (if (m.val &&& k.val) == k.val && (i.val &&& m.val) == m.val then (1 : ZMod 2) else 0) *
            boolToZ2 (x (Fin.castAdd nb i)) := by
        intro m
        simp only [Fin.val_castAdd, m.isLt, ↓reduceDIte, boolToZ2_z2ToBool]
        by_cases hmk : ((m.val &&& k.val) == k.val) = true
        · simp only [hmk, ↓reduceIte, Bool.true_and]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases him : ((i.val &&& m.val) == m.val) = true <;> simp [him]
        · have hmkf : ((m.val &&& k.val) == k.val) = false := Bool.eq_false_iff.mpr hmk
          simp [hmkf]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    rw [hinner]
    have hcoeff : ∀ i : Fin na,
        (∑ m : Fin na, if (m.val &&& k.val) == k.val && (i.val &&& m.val) == m.val then (1 : ZMod 2) else 0) =
          if i.val = k.val then 1 else 0 := by
      intro i
      have hi_mem : i.val ∈ List.range na := List.mem_range.mpr i.isLt
      have hk_mem : k.val ∈ List.range na := List.mem_range.mpr hk
      have hok := List.all_eq_true.mp (List.all_eq_true.mp hPa i.val hi_mem) k.val hk_mem
      have heq := beq_iff_eq.mp hok
      have hfold := foldl_xor_bool_z2 na (fun m => (m &&& k.val) == k.val && (i.val &&& m) == m) na false
      rw [heq, show boolToZ2 false = 0 from rfl, zero_add] at hfold
      rw [← hfold]
      by_cases hik : i.val = k.val <;> simp [hik, boolToZ2]
    simp_rw [hcoeff]
    rw [Finset.sum_eq_single ⟨k.val, hk⟩]
    · simp only [↓reduceIte, one_mul]; congr 1
    · intro i _ hi; have hne : i.val ≠ k.val := fun h => hi (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hk, ↓reduceDIte, boolToZ2_z2ToBool]
    have hk' : k.val - na < nb := by omega
    have hinner : (∑ m : Fin nb, if (m.val &&& (k.val - na)) == (k.val - na) then
        boolToZ2 (if h : (Fin.natAdd na m).val < na then
          z2ToBool (∑ i : Fin na, if (i.val &&& (Fin.natAdd na m).val) == (Fin.natAdd na m).val then boolToZ2 (x (Fin.castAdd nb i)) else 0)
        else
          z2ToBool (∑ i : Fin nb, if (i.val &&& ((Fin.natAdd na m).val - na)) == ((Fin.natAdd na m).val - na) then boolToZ2 (x (Fin.natAdd na i)) else 0))
        else 0) =
        ∑ i : Fin nb, (∑ m : Fin nb, if (m.val &&& (k.val - na)) == (k.val - na) && (i.val &&& m.val) == m.val then (1 : ZMod 2) else 0) *
          boolToZ2 (x (Fin.natAdd na i)) := by
      have h1 : ∀ m : Fin nb,
          (if (m.val &&& (k.val - na)) == (k.val - na) then
            boolToZ2 (if h : (Fin.natAdd na m).val < na then
              z2ToBool (∑ i : Fin na, if (i.val &&& (Fin.natAdd na m).val) == (Fin.natAdd na m).val then boolToZ2 (x (Fin.castAdd nb i)) else 0)
            else
              z2ToBool (∑ i : Fin nb, if (i.val &&& ((Fin.natAdd na m).val - na)) == ((Fin.natAdd na m).val - na) then boolToZ2 (x (Fin.natAdd na i)) else 0))
          else 0) =
          ∑ i : Fin nb, (if (m.val &&& (k.val - na)) == (k.val - na) && (i.val &&& m.val) == m.val then (1 : ZMod 2) else 0) *
            boolToZ2 (x (Fin.natAdd na i)) := by
        intro m
        have hnot : ¬ ((Fin.natAdd na m).val < na) := by simp
        have hsub : (Fin.natAdd na m).val - na = m.val := by simp
        simp only [hnot, ↓reduceDIte, hsub, boolToZ2_z2ToBool]
        by_cases hmk : ((m.val &&& (k.val - na)) == (k.val - na)) = true
        · simp only [hmk, ↓reduceIte, Bool.true_and]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases him : ((i.val &&& m.val) == m.val) = true <;> simp [him]
        · have hmkf : ((m.val &&& (k.val - na)) == (k.val - na)) = false := Bool.eq_false_iff.mpr hmk
          simp [hmkf]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    rw [hinner]
    have hcoeff : ∀ i : Fin nb,
        (∑ m : Fin nb, if (m.val &&& (k.val - na)) == (k.val - na) && (i.val &&& m.val) == m.val then (1 : ZMod 2) else 0) =
          if i.val = k.val - na then 1 else 0 := by
      intro i
      have hi_mem : i.val ∈ List.range nb := List.mem_range.mpr i.isLt
      have hk_mem : k.val - na ∈ List.range nb := List.mem_range.mpr hk'
      have hok := List.all_eq_true.mp (List.all_eq_true.mp hPb i.val hi_mem) (k.val - na) hk_mem
      have heq := beq_iff_eq.mp hok
      have hfold := foldl_xor_bool_z2 nb (fun m => (m &&& (k.val - na)) == (k.val - na) && (i.val &&& m) == m) nb false
      rw [heq, show boolToZ2 false = 0 from rfl, zero_add] at hfold
      rw [← hfold]
      by_cases hik : i.val = k.val - na <;> simp [hik, boolToZ2]
    simp_rw [hcoeff]
    rw [Finset.sum_eq_single ⟨k.val - na, hk'⟩]
    · simp only [↓reduceIte, one_mul]
      congr 2; ext; simp; omega
    · intro i _ hi; have hne : i.val ≠ k.val - na := fun h => hi (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem mulSymR_invol (na nb : ℕ) (x : Fin (na + nb) → Bool) :
    mulSymR na nb (mulSymR na nb x) = x := by
  funext k
  unfold mulSymR
  by_cases hk : k.val < na
  · have h2 : na - 1 - k.val < na := by omega
    simp only [hk, ↓reduceDIte, h2]
    congr 1; ext; dsimp; omega
  · have h2 : ¬ (na + (nb - 1 - (k.val - na)) < na) := by omega
    simp only [hk, ↓reduceDIte, h2]
    congr 1; ext; dsimp; omega

private theorem mulSymS_invol (na nb : ℕ) (x : Fin (na + nb) → Bool) :
    mulSymS na nb (mulSymS na nb x) = x := by
  funext k
  unfold mulSymS
  by_cases hna : na = nb
  · subst hna
    by_cases hk : k.val < na
    · have h2 : ¬ (k.val + na < na) := by omega
      simp only [↓reduceDIte, hk, h2]
      apply congrArg x; ext; dsimp; omega
    · have h2 : k.val - na < na := by omega
      simp only [↓reduceDIte, hk, h2]
      apply congrArg x; ext; dsimp; omega
  · simp [hna]

private theorem mulSymP_linForm (na nb h : ℕ) (x : Fin (na + nb) → Bool) :
    linForm (natToVec (na + nb) h) (mulSymP na nb x) =
      linForm (natToVec (na + nb) (symActGen na nb .P h)) x := by
  unfold linForm
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  congr 1
  · have h1 : ∀ k : Fin na,
        natToVec (na + nb) h (Fin.castAdd nb k) * boolToZ2 (mulSymP na nb x (Fin.castAdd nb k)) =
        ∑ i : Fin na, (if (i.val &&& k.val) == k.val && h.testBit k.val then (1 : ZMod 2) else 0) *
          boolToZ2 (x (Fin.castAdd nb i)) := by
      intro k
      simp only [mulSymP, Fin.val_castAdd, k.isLt, ↓reduceDIte, boolToZ2_z2ToBool, natToVec,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hb : h.testBit k.val = true <;> by_cases hik : ((i.val &&& k.val) == k.val) = true
      · simp [hb, hik]
      · have hikf : ((i.val &&& k.val) == k.val) = false := Bool.eq_false_iff.mpr hik
        simp [hb, hikf]
      · have hbf : h.testBit k.val = false := Bool.eq_false_iff.mpr hb
        simp [hbf, hik]
      · have hbf : h.testBit k.val = false := Bool.eq_false_iff.mpr hb
        have hikf : ((i.val &&& k.val) == k.val) = false := Bool.eq_false_iff.mpr hik
        simp [hbf, hikf]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    have htb : (symActGen na nb .P h).testBit i.val = paritySubmask h 0 i.val na false := by
      unfold symActGen
      rw [symActPBlock_testBit, symActPBlock_testBit]
      have hnot : ¬ (na ≤ i.val ∧ i.val < na + nb) := by omega
      have hin : 0 ≤ i.val ∧ i.val < 0 + na := by omega
      simp [hnot, hin]
    have hnat : natToVec (na + nb) (symActGen na nb .P h) (Fin.castAdd nb i) =
        boolToZ2 (paritySubmask h 0 i.val na false) := by
      simp only [natToVec, Fin.val_castAdd, htb]
      cases paritySubmask h 0 i.val na false <;> rfl
    rw [hnat]
    have hp := paritySubmask_z2 h 0 i.val na false
    simpa [Nat.zero_add, show boolToZ2 false = 0 from rfl] using hp.symm
  · have h2 : ∀ k : Fin nb,
        natToVec (na + nb) h (Fin.natAdd na k) * boolToZ2 (mulSymP na nb x (Fin.natAdd na k)) =
        ∑ i : Fin nb, (if (i.val &&& k.val) == k.val && h.testBit (na + k.val) then (1 : ZMod 2) else 0) *
          boolToZ2 (x (Fin.natAdd na i)) := by
      intro k
      have hnot : ¬ (na + k.val < na) := by omega
      have hsub : na + k.val - na = k.val := by omega
      simp only [mulSymP, Fin.val_natAdd, hnot, ↓reduceDIte, hsub, boolToZ2_z2ToBool, natToVec,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hb : h.testBit (na + k.val) = true <;> by_cases hik : ((i.val &&& k.val) == k.val) = true
      · simp [hb, hik]
      · have hikf : ((i.val &&& k.val) == k.val) = false := Bool.eq_false_iff.mpr hik
        simp [hb, hikf]
      · have hbf : h.testBit (na + k.val) = false := Bool.eq_false_iff.mpr hb
        simp [hbf, hik]
      · have hbf : h.testBit (na + k.val) = false := Bool.eq_false_iff.mpr hb
        have hikf : ((i.val &&& k.val) == k.val) = false := Bool.eq_false_iff.mpr hik
        simp [hbf, hikf]
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    have htb : (symActGen na nb .P h).testBit (na + i.val) = paritySubmask h na i.val nb false := by
      unfold symActGen
      rw [symActPBlock_testBit, symActPBlock_testBit]
      have hnot : ¬ (0 ≤ na + i.val ∧ na + i.val < 0 + na) := by omega
      have hin : na ≤ na + i.val ∧ na + i.val < na + nb := by omega
      have hsub : na + i.val - na = i.val := by omega
      simp [hin, hsub]
    have hnat : natToVec (na + nb) (symActGen na nb .P h) (Fin.natAdd na i) =
        boolToZ2 (paritySubmask h na i.val nb false) := by
      simp only [natToVec, Fin.val_natAdd, htb]
      cases paritySubmask h na i.val nb false <;> rfl
    rw [hnat]
    have hp := paritySubmask_z2 h na i.val nb false
    simpa [show boolToZ2 false = 0 from rfl] using hp.symm

private theorem mulSymR_linForm (na nb h : ℕ) (x : Fin (na + nb) → Bool) :
    linForm (natToVec (na + nb) h) (mulSymR na nb x) =
      linForm (natToVec (na + nb) (symActGen na nb .R h)) x := by
  unfold linForm
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_nbij' (fun k => ⟨na - 1 - k.val, by omega⟩) (fun i => ⟨na - 1 - i.val, by omega⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun k _ => Fin.ext (by dsimp; omega)) (fun i _ => Fin.ext (by dsimp; omega)) ?_
    intro k _
    have htb : (symActGen na nb .R h).testBit (na - 1 - k.val) = h.testBit k.val := by
      unfold symActGen
      rw [symActRBlock_testBit, symActRBlock_testBit]
      have hnot : ¬ (na ≤ na - 1 - k.val ∧ na - 1 - k.val < na + nb) := by omega
      have hin : 0 ≤ na - 1 - k.val ∧ na - 1 - k.val < 0 + na := by omega
      have hback : 0 + (na - 1 - (na - 1 - k.val - 0)) = k.val := by omega
      rw [decide_eq_false hnot, decide_eq_true hin, hback]
      simp
    simp only [mulSymR, Fin.val_castAdd, k.isLt, ↓reduceDIte, natToVec, htb]
    rfl
  · refine Finset.sum_nbij' (fun k => ⟨nb - 1 - k.val, by omega⟩) (fun i => ⟨nb - 1 - i.val, by omega⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun k _ => Fin.ext (by dsimp; omega)) (fun i _ => Fin.ext (by dsimp; omega)) ?_
    intro k _
    have hnot0 : ¬ (na + k.val < na) := by omega
    have hsub0 : na + k.val - na = k.val := by omega
    have htb : (symActGen na nb .R h).testBit (na + (nb - 1 - k.val)) = h.testBit (na + k.val) := by
      unfold symActGen
      rw [symActRBlock_testBit, symActRBlock_testBit]
      have hnot : ¬ (0 ≤ na + (nb - 1 - k.val) ∧ na + (nb - 1 - k.val) < 0 + na) := by omega
      have hin : na ≤ na + (nb - 1 - k.val) ∧ na + (nb - 1 - k.val) < na + nb := by omega
      have hback : na + (nb - 1 - (na + (nb - 1 - k.val) - na)) = na + k.val := by omega
      rw [decide_eq_false hnot, decide_eq_true hin, hback]
      simp
    simp only [mulSymR, Fin.val_natAdd, hnot0, ↓reduceDIte, hsub0, natToVec, htb]
    rfl

private theorem mulSymS_linForm (na nb h : ℕ) (x : Fin (na + nb) → Bool) :
    linForm (natToVec (na + nb) h) (mulSymS na nb x) =
      linForm (natToVec (na + nb) (symActGen na nb .S h)) x := by
  by_cases hna : na = nb
  · subst hna
    unfold linForm
    rw [Fin.sum_univ_add, Fin.sum_univ_add, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hnot : ¬ (na + k.val < na) := by omega
      have hsub : na + k.val - na = k.val := by omega
      have htb : (symActGen na na .S h).testBit k.val = h.testBit (na + k.val) := by
        unfold symActGen
        simp only [beq_self_eq_true, ↓reduceIte, Nat.testBit_or, Nat.testBit_and,
          Nat.testBit_shiftRight, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
        have hlt : ¬ (na ≤ k.val) := by omega
        have h1 : ((h &&& (2 ^ na - 1)) * 2 ^ na).testBit k.val = false := by
          rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp [hlt]
        rw [h1]
        simp [k.isLt]
      simp only [mulSymS, ↓reduceDIte, Fin.val_natAdd, hnot, hsub, Fin.val_castAdd, natToVec, htb]
      rfl
    · refine Finset.sum_congr rfl fun k _ => ?_
      have htb : (symActGen na na .S h).testBit (na + k.val) = h.testBit k.val := by
        unfold symActGen
        simp only [beq_self_eq_true, ↓reduceIte, Nat.testBit_or, Nat.testBit_and,
          Nat.testBit_shiftRight, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
        have hge : na ≤ na + k.val := by omega
        have hsub : na + k.val - na = k.val := by omega
        have hnot2 : ¬ (na + k.val < na) := by omega
        have h1 : ((h &&& (2 ^ na - 1)) * 2 ^ na).testBit (na + k.val) = h.testBit k.val := by
          rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
          simp [hge, hsub, k.isLt]
        rw [h1]
        simp [hnot2]
      simp only [mulSymS, ↓reduceDIte, Fin.val_castAdd, k.isLt, Fin.val_natAdd, natToVec, htb]
      congr 1; apply congrArg boolToZ2; apply congrArg x; ext; dsimp; omega
  · have hnab : (na == nb) = false := beq_false_of_ne hna
    have hfun : mulSymS na nb x = x := by funext k; simp [mulSymS, hna]
    simp [symActGen, hnab, hfun]

private theorem mulSymP_out (na nb : ℕ) (hP : checkPascalValid na nb = true)
    (r : Fin (na + nb - 1)) :
    pullbackLin (mulSymP na nb) (mulOutFun na nb r) =
      ∑ s : Fin (na + nb - 1), if (s.val &&& r.val) == r.val then mulOutFun na nb s else 0 := by
  unfold checkPascalValid at hP
  obtain ⟨_, hVand⟩ := Bool.and_eq_true_iff.mp hP
  funext x
  simp only [pullbackLin_apply, mulOutFun, boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool,
    Finset.sum_apply]
  have hL : (∑ i : Fin na, ∑ j : Fin nb,
      if i.val + j.val = r.val then
        boolToZ2 (mulSymP na nb x (Fin.castAdd nb i)) * boolToZ2 (mulSymP na nb x (Fin.natAdd na j))
      else 0) =
      ∑ k : Fin na, ∑ l : Fin nb,
        (∑ i : Fin na,
          if i.val ≤ r.val && r.val - i.val < nb && (k.val &&& i.val) == i.val &&
             (l.val &&& (r.val - i.val)) == (r.val - i.val) then (1 : ZMod 2) else 0) *
        (boolToZ2 (x (Fin.castAdd nb k)) * boolToZ2 (x (Fin.natAdd na l))) := by
    have hstep : ∀ (i : Fin na) (j : Fin nb),
        (if i.val + j.val = r.val then
          boolToZ2 (mulSymP na nb x (Fin.castAdd nb i)) * boolToZ2 (mulSymP na nb x (Fin.natAdd na j))
        else 0) =
        ∑ k : Fin na, ∑ l : Fin nb,
          (if i.val + j.val = r.val ∧ ((k.val &&& i.val) == i.val) = true ∧ ((l.val &&& j.val) == j.val) = true
            then (1 : ZMod 2) else 0) *
          (boolToZ2 (x (Fin.castAdd nb k)) * boolToZ2 (x (Fin.natAdd na l))) := by
      intro i j
      by_cases hij : i.val + j.val = r.val
      · simp only [hij, ↓reduceIte, true_and]
        have hnotj : ¬ ((Fin.natAdd na j).val < na) := by simp
        have hsubj : (Fin.natAdd na j).val - na = j.val := by simp
        simp only [mulSymP, Fin.val_castAdd, i.isLt, ↓reduceDIte, hnotj, hsubj, boolToZ2_z2ToBool]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hki : ((k.val &&& i.val) == i.val) = true <;>
          by_cases hlj : ((l.val &&& j.val) == j.val) = true <;>
          simp [hki, hlj]
      · simp [hij]
    simp_rw [hstep]
    have hswap1 : (∑ i : Fin na, ∑ j : Fin nb, ∑ k : Fin na, ∑ l : Fin nb,
        (if i.val + j.val = r.val ∧ ((k.val &&& i.val) == i.val) = true ∧ ((l.val &&& j.val) == j.val) = true
          then (1 : ZMod 2) else 0) * (boolToZ2 (x (Fin.castAdd nb k)) * boolToZ2 (x (Fin.natAdd na l)))) =
        ∑ k : Fin na, ∑ i : Fin na, ∑ j : Fin nb, ∑ l : Fin nb,
        (if i.val + j.val = r.val ∧ ((k.val &&& i.val) == i.val) = true ∧ ((l.val &&& j.val) == j.val) = true
          then (1 : ZMod 2) else 0) * (boolToZ2 (x (Fin.castAdd nb k)) * boolToZ2 (x (Fin.natAdd na l))) := by
      have h1 : ∀ i : Fin na, (∑ j : Fin nb, ∑ k : Fin na, ∑ l : Fin nb,
          (if i.val + j.val = r.val ∧ ((k.val &&& i.val) == i.val) = true ∧ ((l.val &&& j.val) == j.val) = true
            then (1 : ZMod 2) else 0) * (boolToZ2 (x (Fin.castAdd nb k)) * boolToZ2 (x (Fin.natAdd na l)))) =
          ∑ k : Fin na, ∑ j : Fin nb, ∑ l : Fin nb,
          (if i.val + j.val = r.val ∧ ((k.val &&& i.val) == i.val) = true ∧ ((l.val &&& j.val) == j.val) = true
            then (1 : ZMod 2) else 0) * (boolToZ2 (x (Fin.castAdd nb k)) * boolToZ2 (x (Fin.natAdd na l))) :=
        fun _ => Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hswap1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcomm2 : ∀ i : Fin na,
        (∑ j : Fin nb, ∑ l : Fin nb,
          (if i.val + j.val = r.val ∧ ((k.val &&& i.val) == i.val) = true ∧ ((l.val &&& j.val) == j.val) = true
            then (1 : ZMod 2) else 0) *
          (boolToZ2 (x (Fin.castAdd nb k)) * boolToZ2 (x (Fin.natAdd na l)))) =
        ∑ l : Fin nb,
          (if i.val ≤ r.val && r.val - i.val < nb && (k.val &&& i.val) == i.val &&
              (l.val &&& (r.val - i.val)) == (r.val - i.val) then (1 : ZMod 2) else 0) *
          (boolToZ2 (x (Fin.castAdd nb k)) * boolToZ2 (x (Fin.natAdd na l))) := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hri : i.val ≤ r.val ∧ r.val - i.val < nb
      · rw [Finset.sum_eq_single ⟨r.val - i.val, hri.2⟩]
        · have heq : i.val + (r.val - i.val) = r.val := by omega
          have h1b : (i.val ≤ r.val && r.val - i.val < nb) = true := by simp [hri]
          simp only [heq, true_and, h1b, Bool.true_and]
          by_cases hki : ((k.val &&& i.val) == i.val) = true <;>
            by_cases hli : ((l.val &&& (r.val - i.val)) == (r.val - i.val)) = true
          · simp [hki, hli]
          · have hlif : ((l.val &&& (r.val - i.val)) == (r.val - i.val)) = false := Bool.eq_false_iff.mpr hli
            simp [hki, hlif]
          · have hkif : ((k.val &&& i.val) == i.val) = false := Bool.eq_false_iff.mpr hki
            simp [hkif, hli]
          · have hkif : ((k.val &&& i.val) == i.val) = false := Bool.eq_false_iff.mpr hki
            have hlif : ((l.val &&& (r.val - i.val)) == (r.val - i.val)) = false := Bool.eq_false_iff.mpr hli
            simp [hkif, hlif]
        · intro j _ hjne
          have : i.val + j.val ≠ r.val := fun h => hjne (Fin.ext (by dsimp; omega))
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have h1b : (i.val ≤ r.val && r.val - i.val < nb) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [h1b, Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_mul]
        refine Finset.sum_eq_zero fun j _ => ?_
        have : i.val + j.val ≠ r.val := by omega
        simp [this]
    simp_rw [hcomm2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
  rw [hL]
  have hcoeff : ∀ (k : Fin na) (l : Fin nb),
      (∑ i : Fin na,
        if i.val ≤ r.val && r.val - i.val < nb && (k.val &&& i.val) == i.val &&
           (l.val &&& (r.val - i.val)) == (r.val - i.val) then (1 : ZMod 2) else 0) =
        if ((k.val + l.val) &&& r.val) == r.val then 1 else 0 := by
    intro k l
    have hok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hVand
      k.val (List.mem_range.mpr k.isLt)) l.val (List.mem_range.mpr l.isLt)) r.val (List.mem_range.mpr r.isLt)
    have heq := beq_iff_eq.mp hok
    have hfold := foldl_xor_bool_z2 na (fun i =>
      i ≤ r.val && r.val - i < nb && (k.val &&& i) == i && (l.val &&& (r.val - i)) == (r.val - i)) na false
    rw [heq, show boolToZ2 false = 0 from rfl, zero_add] at hfold
    rw [← hfold]
    cases (((k.val + l.val) &&& r.val) == r.val) <;> rfl
  simp_rw [hcoeff]
  have hR : (∑ s : Fin (na + nb - 1),
      (if (s.val &&& r.val) == r.val then
        (fun x : Fin (na + nb) → Bool => ∑ k : Fin na, ∑ l : Fin nb,
          if k.val + l.val = s.val then boolToZ2 (x (Fin.castAdd nb k)) * boolToZ2 (x (Fin.natAdd na l)) else 0)
      else (0 : F2Fun (na + nb))) x) =
      ∑ k : Fin na, ∑ l : Fin nb,
        (if ((k.val + l.val) &&& r.val) == r.val then (1 : ZMod 2) else 0) *
          (boolToZ2 (x (Fin.castAdd nb k)) * boolToZ2 (x (Fin.natAdd na l))) := by
    have hstep : ∀ s : Fin (na + nb - 1),
        (if (s.val &&& r.val) == r.val then
          (fun x : Fin (na + nb) → Bool => ∑ k : Fin na, ∑ l : Fin nb,
            if k.val + l.val = s.val then boolToZ2 (x (Fin.castAdd nb k)) * boolToZ2 (x (Fin.natAdd na l)) else 0)
        else (0 : F2Fun (na + nb))) x =
        ∑ k : Fin na, ∑ l : Fin nb,
          if k.val + l.val = s.val ∧ ((s.val &&& r.val) == r.val) = true then
            boolToZ2 (x (Fin.castAdd nb k)) * boolToZ2 (x (Fin.natAdd na l))
          else 0 := by
      intro s
      by_cases hs : ((s.val &&& r.val) == r.val) = true <;> simp [hs]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hkl : k.val + l.val < na + nb - 1 := by omega
    rw [Finset.sum_eq_single ⟨k.val + l.val, hkl⟩]
    · simp only [true_and]
      by_cases hklr : (((k.val + l.val) &&& r.val) == r.val) = true <;> simp [hklr]
    · intro s _ hsne
      have : k.val + l.val ≠ s.val := fun h => hsne (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hR]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : ((s.val &&& r.val) == r.val) = true
  · simp [hs, boolFunToZ2, boolToZ2_z2ToBool]
  · have hsf : ((s.val &&& r.val) == r.val) = false := Bool.eq_false_iff.mpr hs
    simp [hsf]

private theorem mulSymR_out (na nb : ℕ) (r : Fin (na + nb - 1)) :
    pullbackLin (mulSymR na nb) (mulOutFun na nb r) =
      mulOutFun na nb ⟨na + nb - 2 - r.val, by omega⟩ := by
  funext x
  simp only [pullbackLin_apply, mulOutFun, boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool]
  refine Finset.sum_nbij' (fun i => ⟨na - 1 - i.val, by omega⟩) (fun i => ⟨na - 1 - i.val, by omega⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun i _ => Fin.ext (by dsimp; omega)) (fun i _ => Fin.ext (by dsimp; omega)) ?_
  intro i _
  refine Finset.sum_nbij' (fun j => ⟨nb - 1 - j.val, by omega⟩) (fun j => ⟨nb - 1 - j.val, by omega⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun j _ => Fin.ext (by dsimp; omega)) (fun j _ => Fin.ext (by dsimp; omega)) ?_
  intro j _
  have hnot : ¬ ((Fin.natAdd na j).val < na) := by simp
  have hsub : (Fin.natAdd na j).val - na = j.val := by simp
  have hiff : (i.val + j.val = r.val) ↔ ((na - 1 - i.val) + (nb - 1 - j.val) = na + nb - 2 - r.val) := by
    omega
  simp only [mulSymR, Fin.val_castAdd, i.isLt, ↓reduceDIte, hnot, hsub, hiff]
  split_ifs
  · rfl
  · rfl

private theorem mulSymS_out (na nb : ℕ) (r : Fin (na + nb - 1)) :
    pullbackLin (mulSymS na nb) (mulOutFun na nb r) = mulOutFun na nb r := by
  by_cases hna : na = nb
  · subst hna
    funext x
    simp only [pullbackLin_apply, mulOutFun, boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hnot : ¬ (na + j.val < na) := by omega
    have hsub : na + j.val - na = j.val := by omega
    simp only [mulSymS, ↓reduceDIte, Fin.val_castAdd, Fin.val_natAdd, i.isLt, hnot, hsub, add_comm j.val i.val]
    split_ifs
    · have h1 : (⟨i.val + na, by omega⟩ : Fin (na + na)) = Fin.natAdd na i := Fin.ext (by dsimp; omega)
      have h2 : (⟨j.val, by omega⟩ : Fin (na + na)) = Fin.castAdd na j := Fin.ext rfl
      rw [h1, h2, mul_comm]
    · rfl
  · funext x
    have hfun : mulSymS na nb x = x := by funext k; simp [mulSymS, hna]
    simp [pullbackLin_apply, hfun]

/-- Symmetry map corresponding to `g ∈ {P, R, S}` on `𝔽₂^{na + nb}`. -/
def mulSymGen (na nb : ℕ) : SymGen → (Fin (na + nb) → Bool) → (Fin (na + nb) → Bool)
  | .P => mulSymP na nb
  | .R => mulSymR na nb
  | .S => mulSymS na nb

theorem mulSymGen_isAffineMap (na nb : ℕ) (g : SymGen) : IsAffineMap (mulSymGen na nb g) := by
  cases g
  · exact mulSymP_isAffineMap na nb
  · exact mulSymR_isAffineMap na nb
  · exact mulSymS_isAffineMap na nb

theorem mulSymGen_invol {na nb : ℕ} (hP : checkPascalValid na nb = true) (g : SymGen)
    (x : Fin (na + nb) → Bool) : mulSymGen na nb g (mulSymGen na nb g x) = x := by
  cases g
  · exact mulSymP_invol hP x
  · exact mulSymR_invol na nb x
  · exact mulSymS_invol na nb x

theorem mulSymGen_linForm (na nb : ℕ) (g : SymGen) (h : ℕ) (x : Fin (na + nb) → Bool) :
    linForm (natToVec (na + nb) h) (mulSymGen na nb g x) =
      linForm (natToVec (na + nb) (symActGen na nb g h)) x := by
  cases g
  · exact mulSymP_linForm na nb h x
  · exact mulSymR_linForm na nb h x
  · exact mulSymS_linForm na nb h x

theorem mulSymGen_ambientSubspace {na nb : ℕ} (hP : checkPascalValid na nb = true) (g : SymGen) :
    Submodule.map (pullbackLin (mulSymGen na nb g)) (ambientSubspace (polyMulF2Asym na nb)) =
      ambientSubspace (polyMulF2Asym na nb) := by
  have hle : Submodule.map (pullbackLin (mulSymGen na nb g)) (ambientSubspace (polyMulF2Asym na nb)) ≤
      ambientSubspace (polyMulF2Asym na nb) := by
    rw [Submodule.map_le_iff_le_comap]
    apply sup_le
    · intro f hf; exact Submodule.mem_sup_left (pullbackLin_mem_affineSubspace (mulSymGen_isAffineMap na nb g) hf)
    · apply Submodule.span_le.mpr
      rintro _ ⟨r, rfl⟩
      change pullbackLin (mulSymGen na nb g) (mulOutFun na nb r) ∈ ambientSubspace (polyMulF2Asym na nb)
      cases g with
      | P =>
          dsimp only [mulSymGen]
          rw [mulSymP_out na nb hP r]
          exact Submodule.sum_mem _ fun s _ => by
            split_ifs
            · exact Submodule.mem_sup_right (Submodule.subset_span ⟨s, rfl⟩)
            · exact Submodule.zero_mem _
      | R =>
          dsimp only [mulSymGen]
          rw [mulSymR_out na nb r]
          exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨na + nb - 2 - r.val, by omega⟩, rfl⟩)
      | S =>
          dsimp only [mulSymGen]
          rw [mulSymS_out na nb r]
          exact Submodule.mem_sup_right (Submodule.subset_span ⟨r, rfl⟩)
  apply le_antisymm hle
  intro f hf
  refine ⟨pullbackLin (mulSymGen na nb g) f, hle ⟨f, hf, rfl⟩, ?_⟩
  funext x; simp [mulSymGen_invol hP g x]

theorem symActGen_pos {na nb : ℕ} (hP : checkPascalValid na nb = true) (g : SymGen)
    {h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ (na + nb)) :
    0 < symActGen na nb g h := by
  by_contra hz
  have h0 : symActGen na nb g h = 0 := by omega
  have hlin0 : ∀ x, linForm (natToVec (na + nb) h) x = 0 := by
    intro x
    have := mulSymGen_linForm na nb g h (mulSymGen na nb g x)
    rw [mulSymGen_invol hP g x, h0, natToVec_zero, linForm_zero] at this
    exact this
  have hv0 : natToVec (na + nb) h = 0 := by
    funext k
    have hk := hlin0 (fun j => decide (j = k))
    unfold linForm at hk
    rw [Finset.sum_eq_single k] at hk
    · simpa [boolToZ2] using hk
    · intro j _ hj; simp [hj, boolToZ2]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  have := natToVec_inj hlt (Nat.two_pow_pos _) (by rw [hv0, natToVec_zero])
  omega

theorem symActGen_invol {na nb : ℕ} (hP : checkPascalValid na nb = true) (g : SymGen)
    {h : ℕ} (hlt : h < 2 ^ (na + nb)) :
    symActGen na nb g (symActGen na nb g h) = h := by
  apply natToVec_inj (symActGen_lt na nb g (symActGen_lt na nb g hlt)) hlt
  funext k
  have h1 := mulSymGen_linForm na nb g (symActGen na nb g h) (fun j => decide (j = k))
  rw [← mulSymGen_linForm na nb g h, mulSymGen_invol hP g] at h1
  unfold linForm at h1
  rw [Finset.sum_eq_single k, Finset.sum_eq_single k] at h1
  · simpa [boolToZ2] using h1.symm
  · intro j _ hj; simp [hj, boolToZ2]
  · intro hm; exact absurd (Finset.mem_univ k) hm
  · intro j _ hj; simp [hj, boolToZ2]
  · intro hm; exact absurd (Finset.mem_univ k) hm

theorem oneSlackSealed_mul_hypEmbed_of_symGen {na nb : ℕ} (hP : checkPascalValid na nb = true)
    (g : SymGen) {h0 : ℕ} (hpos : 0 < h0) (hlt : h0 < 2 ^ (na + nb))
    (hSeal : ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y)))) :
    ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) (symActGen na nb g h0) γ y))) := by
  intro γ
  set h1 := symActGen na nb g h0
  have h1_pos : 0 < h1 := symActGen_pos hP g hpos hlt
  have h1_lt : h1 < 2 ^ (na + nb) := symActGen_lt na nb g hlt
  have h0_eq : symActGen na nb g h1 = h0 := symActGen_invol hP g hlt
  let ψFun : (Fin (na + nb - 1) → Bool) → (Fin (na + nb - 1) → Bool) :=
    fun y => hypProj (na + nb) h0 (mulSymGen na nb g (hypEmbed (na + nb) h1 γ y))
  let ψInv : (Fin (na + nb - 1) → Bool) → (Fin (na + nb - 1) → Bool) :=
    fun y => hypProj (na + nb) h1 (mulSymGen na nb g (hypEmbed (na + nb) h0 γ y))
  have hcomm1 : ∀ y, hypEmbed (na + nb) h0 γ (ψFun y) = mulSymGen na nb g (hypEmbed (na + nb) h1 γ y) := by
    intro y
    apply hypEmbed_hypProj hpos hlt γ
    rw [mulSymGen_linForm na nb g h0]
    exact hypEmbed_linForm h1_pos h1_lt γ y
  have hcomm2 : ∀ y, hypEmbed (na + nb) h1 γ (ψInv y) = mulSymGen na nb g (hypEmbed (na + nb) h0 γ y) := by
    intro y
    apply hypEmbed_hypProj h1_pos h1_lt γ
    rw [mulSymGen_linForm na nb g h1, h0_eq]
    exact hypEmbed_linForm hpos hlt γ y
  let e : (Fin (na + nb - 1) → Bool) ≃ (Fin (na + nb - 1) → Bool) :=
    { toFun := ψFun
      invFun := ψInv
      left_inv := fun y => by
        dsimp only [ψInv]
        rw [hcomm1 y, mulSymGen_invol hP g, hypProj_hypEmbed h1_pos h1_lt γ]
      right_inv := fun y => by
        dsimp only [ψFun]
        rw [hcomm2 y, mulSymGen_invol hP g, hypProj_hypEmbed hpos hlt γ] }
  have he : IsAffineMap e :=
    show IsAffineMap (fun y => hypProj (na + nb) h0 (mulSymGen na nb g (hypEmbed (na + nb) h1 γ y))) from
      isAffineMap_comp (isAffineMap_comp (hypEmbed_isAffineMap h1_pos h1_lt γ) (mulSymGen_isAffineMap na nb g))
        (hypProj_isAffineMap (na + nb) h0)
  have he_inv : IsAffineMap e.symm :=
    show IsAffineMap (fun y => hypProj (na + nb) h1 (mulSymGen na nb g (hypEmbed (na + nb) h0 γ y))) from
      isAffineMap_comp (isAffineMap_comp (hypEmbed_isAffineMap hpos hlt γ) (mulSymGen_isAffineMap na nb g))
        (hypProj_isAffineMap (na + nb) h1)
  have hA_eq : ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h1 γ y)) =
      Submodule.map (pullbackLin e) (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y))) := by
    rw [map_pullbackLin_ambientSubspace_of_leftInv he he_inv e.left_inv]
    have hfun : (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ (e y))) =
        (fun y => polyMulF2Asym na nb (mulSymGen na nb g (hypEmbed (na + nb) h1 γ y))) := by
      funext y; rw [show e y = ψFun y from rfl, hcomm1 y]
    rw [hfun]
    have h1eq := sup_map_pullbackLin_ambientSubspace (hypEmbed_isAffineMap h1_pos h1_lt γ)
      (fun x => polyMulF2Asym na nb (mulSymGen na nb g x))
    have h2eq := map_pullbackLin_ambientSubspace_of_leftInv (mulSymGen_isAffineMap na nb g)
      (mulSymGen_isAffineMap na nb g) (mulSymGen_invol hP g) (polyMulF2Asym na nb)
    rw [← h1eq, ← h2eq, mulSymGen_ambientSubspace hP g,
        sup_map_pullbackLin_ambientSubspace (hypEmbed_isAffineMap h1_pos h1_lt γ) (polyMulF2Asym na nb)]
  exact oneSlackSealed_of_affineEquiv e he he_inv hA_eq (hSeal γ)

theorem oneSlackSealed_mul_hypEmbed_of_symWord {na nb : ℕ} (hP : checkPascalValid na nb = true)
    (w : List SymGen) :
    ∀ {h0 : ℕ}, 0 < h0 → h0 < 2 ^ (na + nb) →
    (∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y)))) →
    ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) (symActWord na nb w h0) γ y))) := by
  induction w with
  | nil => intro h0 _ _ hSeal; exact hSeal
  | cons g ws ih =>
      intro h0 hpos hlt hSeal
      exact ih (symActGen_pos hP g hpos hlt) (symActGen_lt na nb g hlt)
        (oneSlackSealed_mul_hypEmbed_of_symGen hP g hpos hlt hSeal)

def setBitMask (xs : List Nat) (acc : Nat) : Nat :=
  xs.foldl (fun a x => a ||| (1 <<< x)) acc

theorem setBitMask_testBit (xs : List Nat) :
    ∀ (acc n : Nat), (setBitMask xs acc).testBit n = true ↔ acc.testBit n = true ∨ n ∈ xs := by
  induction xs with
  | nil => intro acc n; simp [setBitMask]
  | cons x xs ih =>
      intro acc n
      simp only [setBitMask, List.foldl_cons] at ih ⊢
      rw [ih, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
          decide_eq_true_eq, List.mem_cons]
      tauto

def symWords (na nb : ℕ) : List (List SymGen) :=
  if na == nb then
    [[], [.P], [.R], [.S], [.P, .R], [.P, .S], [.R, .P], [.R, .S],
     [.P, .R, .P], [.P, .R, .S], [.R, .P, .S], [.P, .R, .P, .S]]
  else
    [[], [.P], [.R], [.P, .R], [.R, .P], [.P, .R, .P]]

def orbitMask (na nb : ℕ) (reps : List Nat) : Nat :=
  setBitMask (reps.flatMap fun h0 => (symWords na nb).map fun w => symActWord na nb w h0) 0

theorem oneSlackSealed_mul_hypEmbed_of_orbitMask {na nb : ℕ} (hP : checkPascalValid na nb = true)
    (reps : List Nat)
    (hReps : ∀ h0 ∈ reps, 0 < h0 ∧ h0 < 2 ^ (na + nb) ∧
      ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y))))
    {h : ℕ} (hmem : (orbitMask na nb reps).testBit h = true) :
    ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h γ y))) := by
  unfold orbitMask at hmem
  rw [setBitMask_testBit] at hmem
  rcases hmem with hz | hflat
  · simp at hz
  · rw [List.mem_flatMap] at hflat
    rcases hflat with ⟨h0, hh0, hmap⟩
    rw [List.mem_map] at hmap
    rcases hmap with ⟨w, _, rfl⟩
    obtain ⟨hpos, hlt, hSeal⟩ := hReps h0 hh0
    exact oneSlackSealed_mul_hypEmbed_of_symWord hP w hpos hlt hSeal

theorem checkPascalValid_6_6 : checkPascalValid 6 6 = true := by decide +kernel
theorem checkPascalValid_5_6 : checkPascalValid 5 6 = true := by decide +kernel
theorem checkPascalValid_5_5 : checkPascalValid 5 5 = true := by decide +kernel
theorem checkPascalValid_4_5 : checkPascalValid 4 5 = true := by decide +kernel

/-! ### 4.4 `Mul_6` Rank-2 Basis `{q₀, q_∞, q₁}`, Full `S_3` Action, & Q-Orb 1&2 / Q-Orb 3 Embeddings -/

/-- The three rank-2 quadratic forms of `Mul_6`: `q₀ = a₀ b₀`, `q_∞ = a₅ b₅`, `q₁ = (∑ a_i)(∑ b_j)`. -/
def mul6Q0 : F2Fun 12 := linForm (natToVec 12 1) * linForm (natToVec 12 64)
def mul6QInf : F2Fun 12 := linForm (natToVec 12 32) * linForm (natToVec 12 2048)
def mul6Q1 : F2Fun 12 := linForm (natToVec 12 63) * linForm (natToVec 12 4032)

theorem mul6Q0_apply (x : Fin 12 → Bool) :
    mul6Q0 x = boolToZ2 (x ⟨0, by omega⟩) * boolToZ2 (x ⟨6, by omega⟩) := by
  show linForm (natToVec 12 (1 <<< 0)) x * linForm (natToVec 12 (1 <<< 6)) x = _
  rw [linForm_natToVec_two_pow (by omega), linForm_natToVec_two_pow (by omega)]

theorem mul6QInf_apply (x : Fin 12 → Bool) :
    mul6QInf x = boolToZ2 (x ⟨5, by omega⟩) * boolToZ2 (x ⟨11, by omega⟩) := by
  show linForm (natToVec 12 (1 <<< 5)) x * linForm (natToVec 12 (1 <<< 11)) x = _
  rw [linForm_natToVec_two_pow (by omega), linForm_natToVec_two_pow (by omega)]

theorem mul6Q1_apply (x : Fin 12 → Bool) :
    mul6Q1 x = (∑ i : Fin 6, boolToZ2 (x (Fin.castAdd 6 i))) *
      (∑ j : Fin 6, boolToZ2 (x (Fin.natAdd 6 j))) := by
  simp only [mul6Q1, Pi.mul_apply, linForm]
  rw [Fin.sum_univ_add (a := 6) (b := 6), Fin.sum_univ_add (a := 6) (b := 6)]
  have ha1 : (∑ i : Fin 6, natToVec 12 63 (Fin.castAdd 6 i) * boolToZ2 (x (Fin.castAdd 6 i))) =
      ∑ i : Fin 6, boolToZ2 (x (Fin.castAdd 6 i)) :=
    Finset.sum_congr rfl fun i _ => by
      have h : (63 : ℕ).testBit i.val = true := by
        have hi := i.isLt; interval_cases i.val <;> decide
      simp [natToVec, h]
  have ha2 : (∑ j : Fin 6, natToVec 12 63 (Fin.natAdd 6 j) * boolToZ2 (x (Fin.natAdd 6 j))) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      have h : (63 : ℕ).testBit (Fin.natAdd 6 j).val = false := by
        have hj := j.isLt; simp only [Fin.val_natAdd]; interval_cases j.val <;> decide
      simp only [natToVec, h, Bool.false_eq_true, ↓reduceIte, zero_mul]
  have hb1 : (∑ i : Fin 6, natToVec 12 4032 (Fin.castAdd 6 i) * boolToZ2 (x (Fin.castAdd 6 i))) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have h : (4032 : ℕ).testBit i.val = false := by
        have hi := i.isLt; interval_cases i.val <;> decide
      simp [natToVec, h]
  have hb2 : (∑ j : Fin 6, natToVec 12 4032 (Fin.natAdd 6 j) * boolToZ2 (x (Fin.natAdd 6 j))) =
      ∑ j : Fin 6, boolToZ2 (x (Fin.natAdd 6 j)) :=
    Finset.sum_congr rfl fun j _ => by
      have h : (4032 : ℕ).testBit (Fin.natAdd 6 j).val = true := by
        have hj := j.isLt; simp only [Fin.val_natAdd]; interval_cases j.val <;> decide
      simp only [natToVec, h, ↓reduceIte, one_mul]
  rw [ha1, ha2, hb1, hb2, add_zero, zero_add]

theorem pullbackLin_mulSymP_mul6Q0 : pullbackLin (mulSymP 6 6) mul6Q0 = mul6Q1 := by
  unfold mul6Q0 mul6Q1
  rw [pullbackLin_mul]
  have h1 : pullbackLin (mulSymP 6 6) (linForm (natToVec 12 1)) = linForm (natToVec 12 63) := by
    funext x; exact (mulSymP_linForm 6 6 1 x).trans (by
      have : symActGen 6 6 .P 1 = 63 := by decide
      rw [this])
  have h2 : pullbackLin (mulSymP 6 6) (linForm (natToVec 12 64)) = linForm (natToVec 12 4032) := by
    funext x; exact (mulSymP_linForm 6 6 64 x).trans (by
      have : symActGen 6 6 .P 64 = 4032 := by decide
      rw [this])
  rw [h1, h2]

theorem pullbackLin_mulSymP_mul6Q1 : pullbackLin (mulSymP 6 6) mul6Q1 = mul6Q0 := by
  rw [← pullbackLin_mulSymP_mul6Q0]
  funext x; simp [mulSymP_invol checkPascalValid_6_6 x]

theorem pullbackLin_mulSymP_mul6QInf : pullbackLin (mulSymP 6 6) mul6QInf = mul6QInf := by
  unfold mul6QInf
  rw [pullbackLin_mul]
  have h1 : pullbackLin (mulSymP 6 6) (linForm (natToVec 12 32)) = linForm (natToVec 12 32) := by
    funext x; exact (mulSymP_linForm 6 6 32 x).trans (by
      have : symActGen 6 6 .P 32 = 32 := by decide
      rw [this])
  have h2 : pullbackLin (mulSymP 6 6) (linForm (natToVec 12 2048)) = linForm (natToVec 12 2048) := by
    funext x; exact (mulSymP_linForm 6 6 2048 x).trans (by
      have : symActGen 6 6 .P 2048 = 2048 := by decide
      rw [this])
  rw [h1, h2]

theorem pullbackLin_mulSymR_mul6Q0 : pullbackLin (mulSymR 6 6) mul6Q0 = mul6QInf := by
  unfold mul6Q0 mul6QInf
  rw [pullbackLin_mul]
  have h1 : pullbackLin (mulSymR 6 6) (linForm (natToVec 12 1)) = linForm (natToVec 12 32) := by
    funext x; exact (mulSymR_linForm 6 6 1 x).trans (by
      have : symActGen 6 6 .R 1 = 32 := by decide
      rw [this])
  have h2 : pullbackLin (mulSymR 6 6) (linForm (natToVec 12 64)) = linForm (natToVec 12 2048) := by
    funext x; exact (mulSymR_linForm 6 6 64 x).trans (by
      have : symActGen 6 6 .R 64 = 2048 := by decide
      rw [this])
  rw [h1, h2]

theorem pullbackLin_mulSymR_mul6QInf : pullbackLin (mulSymR 6 6) mul6QInf = mul6Q0 := by
  rw [← pullbackLin_mulSymR_mul6Q0]
  funext x; simp [mulSymR_invol 6 6 x]

theorem pullbackLin_mulSymR_mul6Q1 : pullbackLin (mulSymR 6 6) mul6Q1 = mul6Q1 := by
  unfold mul6Q1
  rw [pullbackLin_mul]
  have h1 : pullbackLin (mulSymR 6 6) (linForm (natToVec 12 63)) = linForm (natToVec 12 63) := by
    funext x; exact (mulSymR_linForm 6 6 63 x).trans (by
      have : symActGen 6 6 .R 63 = 63 := by decide
      rw [this])
  have h2 : pullbackLin (mulSymR 6 6) (linForm (natToVec 12 4032)) = linForm (natToVec 12 4032) := by
    funext x; exact (mulSymR_linForm 6 6 4032 x).trans (by
      have : symActGen 6 6 .R 4032 = 4032 := by decide
      rw [this])
  rw [h1, h2]

/-- `a₀ = c₀` affine embedding `(Fin 11 → Bool) → (Fin 12 → Bool)` reducing `Mul_6` to `Mul_{5,6}`. -/
def embedMul6A0 (c0 : Bool) (y : Fin 11 → Bool) (v : Fin 12) : Bool :=
  if hv : v.val = 0 then c0 else y ⟨v.val - 1, by omega⟩

/-- `b₀ = c₀` affine embedding `(Fin 11 → Bool) → (Fin 12 → Bool)` reducing `Mul_6` to `Mul_{5,6}`. -/
def embedMul6B0 (c0 : Bool) (y : Fin 11 → Bool) : Fin 12 → Bool :=
  mulSymS 6 6 (embedMul6A0 c0 y)

/-- `a₀ = c₀, b₅ = c₅` affine embedding `(Fin 10 → Bool) → (Fin 12 → Bool)` reducing `Mul_6` to `Mul_5`. -/
def embedMul6K1 (c0 c5 : Bool) (y : Fin 10 → Bool) (v : Fin 12) : Bool :=
  if hv0 : v.val = 0 then c0
  else if hv11 : v.val = 11 then c5
  else y ⟨v.val - 1, by omega⟩

/-- `b₀ = c₀, a₅ = c₅` affine embedding `(Fin 10 → Bool) → (Fin 12 → Bool)` reducing `Mul_6` to `Mul_5`. -/
def embedMul6K2 (c0 c5 : Bool) (y : Fin 10 → Bool) : Fin 12 → Bool :=
  mulSymS 6 6 (embedMul6K1 c0 c5 (mulSymS 5 5 y))

def projMul6A0 (l : ℕ) (c0 : Bool) : ℕ :=
  ((l >>> 1) &&& 2047) ^^^ (if c0 then 1 <<< 5 else 0)

def projMul6B0 (l : ℕ) (c0 : Bool) : ℕ :=
  ((l >>> 7) &&& 31) ||| ((((l &&& 63) ^^^ (if c0 then 1 else 0)) <<< 5))

def projMul6K1 (l : ℕ) (c0 c5 : Bool) : ℕ :=
  ((l >>> 1) &&& 1023) ^^^ (if c0 then 1 <<< 5 else 0) ^^^ (if c5 then 1 <<< 4 else 0)

def projMul6K2 (l : ℕ) (c0 c5 : Bool) : ℕ :=
  ((l &&& 31) ^^^ (if c0 then 1 else 0)) ||| ((((l >>> 7) &&& 31) ^^^ (if c5 then 16 else 0)) <<< 5)

theorem embedMul6A0_isAffineMap (c0 : Bool) : IsAffineMap (embedMul6A0 c0) := by
  intro v; unfold embedMul6A0
  split_ifs
  · exact constFun_mem_affineSubspace _
  · exact coord_mem_affineSubspace _ _

theorem embedMul6B0_isAffineMap (c0 : Bool) : IsAffineMap (embedMul6B0 c0) :=
  show IsAffineMap (fun y => mulSymS 6 6 (embedMul6A0 c0 y)) from
    isAffineMap_comp (embedMul6A0_isAffineMap c0) (mulSymS_isAffineMap 6 6)

theorem embedMul6K1_isAffineMap (c0 c5 : Bool) : IsAffineMap (embedMul6K1 c0 c5) := by
  intro v; unfold embedMul6K1
  split_ifs
  · exact constFun_mem_affineSubspace _
  · exact constFun_mem_affineSubspace _
  · exact coord_mem_affineSubspace _ _

theorem embedMul6K2_isAffineMap (c0 c5 : Bool) : IsAffineMap (embedMul6K2 c0 c5) :=
  show IsAffineMap (fun y => mulSymS 6 6 (embedMul6K1 c0 c5 (mulSymS 5 5 y))) from
    isAffineMap_comp (isAffineMap_comp (mulSymS_isAffineMap 5 5) (embedMul6K1_isAffineMap c0 c5))
      (mulSymS_isAffineMap 6 6)

theorem ambientSubspace_embedMul6A0 (c0 : Bool) :
    ambientSubspace (fun y => polyMulF2 6 (embedMul6A0 c0 y)) =
      ambientSubspace (polyMulF2Asym 5 6) := by
  have hout0 : boolFunToZ2 (fun y => polyMulF2 6 (embedMul6A0 c0 y) ⟨0, by omega⟩) ∈ affineSubspace 11 := by
    have heq : boolFunToZ2 (fun y => polyMulF2 6 (embedMul6A0 c0 y) ⟨0, by omega⟩) =
        boolToZ2 c0 • (fun y : Fin 11 → Bool => boolToZ2 (y ⟨5, by omega⟩)) := by
      funext y
      simp only [boolFunToZ2, polyMulF2, boolToZ2_z2ToBool, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 6)]
      · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 6)]
        · simp [embedMul6A0]
        · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [hi0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]; exact Submodule.smul_mem _ _ (coord_mem_affineSubspace 11 _)
  have houtS : ∀ r : Fin 10,
      boolFunToZ2 (fun y => polyMulF2 6 (embedMul6A0 c0 y) ⟨r.val + 1, by omega⟩) +
        boolFunToZ2 (fun y => polyMulF2Asym 5 6 y r) ∈ affineSubspace 11 := by
    intro r
    have hdiff : boolFunToZ2 (fun y => polyMulF2 6 (embedMul6A0 c0 y) ⟨r.val + 1, by omega⟩) =
        boolFunToZ2 (fun y => polyMulF2Asym 5 6 y r) +
        ∑ j : Fin 6, if j.val = r.val + 1 then
          boolToZ2 c0 • (fun y => boolToZ2 (embedMul6A0 c0 y (Fin.natAdd 6 j)))
        else 0 := by
      funext y
      simp only [boolFunToZ2, polyMulF2, polyMulF2Asym, boolToZ2_z2ToBool, Pi.add_apply,
        Finset.sum_apply]
      rw [Fin.sum_univ_succ, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hiff : ((i.succ.val + j.val) = r.val + 1) ↔ (i.val + j.val = r.val) := by simp; omega
        simp only [hiff]
        split_ifs
        · have hi1 : (Fin.castAdd 6 i.succ).val ≠ 0 := by simp
          have hj1 : (Fin.natAdd 6 j).val ≠ 0 := by simp
          simp only [embedMul6A0, hi1, hj1, ↓reduceDIte]
          congr 2; apply congrArg y; ext; simp; omega
        · rfl
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.val_zero, zero_add]
        split_ifs
        · simp [embedMul6A0]
        · rfl
    rw [hdiff, add_comm (boolFunToZ2 _), add_assoc, f2fun_add_self, add_zero]
    refine Submodule.sum_mem _ fun j _ => ?_
    split_ifs
    · exact Submodule.smul_mem _ _ (embedMul6A0_isAffineMap c0 _)
    · exact Submodule.zero_mem _
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    by_cases hr0 : r.val = 0
    · have : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [this]; exact Submodule.mem_sup_left hout0
    · let r' : Fin 10 := ⟨r.val - 1, by omega⟩
      have hr : r = ⟨r'.val + 1, by omega⟩ := Fin.ext (by dsimp [r']; omega)
      have heq : boolFunToZ2 (fun y => polyMulF2 6 (embedMul6A0 c0 y) ⟨r'.val + 1, by omega⟩) =
          (boolFunToZ2 (fun y => polyMulF2 6 (embedMul6A0 c0 y) ⟨r'.val + 1, by omega⟩) +
           boolFunToZ2 (fun y => polyMulF2Asym 5 6 y r')) +
          boolFunToZ2 (fun y => polyMulF2Asym 5 6 y r') := by
        rw [add_assoc, f2fun_add_self, add_zero]
      dsimp only; rw [hr, heq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (houtS r'))
        (Submodule.mem_sup_right (Submodule.subset_span ⟨r', rfl⟩))
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r', rfl⟩
    have heq : boolFunToZ2 (fun y => polyMulF2Asym 5 6 y r') =
        (boolFunToZ2 (fun y => polyMulF2 6 (embedMul6A0 c0 y) ⟨r'.val + 1, by omega⟩) +
         boolFunToZ2 (fun y => polyMulF2Asym 5 6 y r')) +
        boolFunToZ2 (fun y => polyMulF2 6 (embedMul6A0 c0 y) ⟨r'.val + 1, by omega⟩) := by
      rw [add_comm (boolFunToZ2 (fun y => polyMulF2 6 _ _)), add_assoc, f2fun_add_self, add_zero]
    dsimp only; rw [heq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (houtS r'))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨r'.val + 1, by omega⟩, rfl⟩))

theorem ambientSubspace_embedMul6B0 (c0 : Bool) :
    ambientSubspace (fun y => polyMulF2 6 (embedMul6B0 c0 y)) =
      ambientSubspace (polyMulF2Asym 5 6) := by
  have heq : (fun y => polyMulF2 6 (embedMul6B0 c0 y)) = (fun y => polyMulF2 6 (embedMul6A0 c0 y)) := by
    funext y r
    apply boolToZ2_inj
    exact congrFun (mulSymS_out 6 6 r) (embedMul6A0 c0 y)
  rw [heq]
  exact ambientSubspace_embedMul6A0 c0

theorem ambientSubspace_embedMul6K1 (c0 c5 : Bool) :
    ambientSubspace (fun y => polyMulF2 6 (embedMul6K1 c0 c5 y)) =
      ambientSubspace (polyMulF2Asym 5 5) := by
  have hout0 : boolFunToZ2 (fun y => polyMulF2 6 (embedMul6K1 c0 c5 y) ⟨0, by omega⟩) ∈ affineSubspace 10 := by
    have heq : boolFunToZ2 (fun y => polyMulF2 6 (embedMul6K1 c0 c5 y) ⟨0, by omega⟩) =
        boolToZ2 c0 • (fun y : Fin 10 → Bool => boolToZ2 (y ⟨5, by omega⟩)) := by
      funext y
      simp only [boolFunToZ2, polyMulF2, boolToZ2_z2ToBool, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 6)]
      · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 6)]
        · simp [embedMul6K1]
        · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [hi0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]; exact Submodule.smul_mem _ _ (coord_mem_affineSubspace 10 _)
  have hout10 : boolFunToZ2 (fun y => polyMulF2 6 (embedMul6K1 c0 c5 y) ⟨10, by omega⟩) ∈ affineSubspace 10 := by
    have heq : boolFunToZ2 (fun y => polyMulF2 6 (embedMul6K1 c0 c5 y) ⟨10, by omega⟩) =
        boolToZ2 c5 • (fun y : Fin 10 → Bool => boolToZ2 (y ⟨4, by omega⟩)) := by
      funext y
      simp only [boolFunToZ2, polyMulF2, boolToZ2_z2ToBool, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (⟨5, by omega⟩ : Fin 6)]
      · rw [Finset.sum_eq_single (⟨5, by omega⟩ : Fin 6)]
        · simp [embedMul6K1, mul_comm]
        · intro j _ hj; have : 5 + j.val ≠ 10 := fun h => hj (Fin.ext (by dsimp; omega)); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        have hi5 : i.val ≠ 5 := fun h => hi (Fin.ext h)
        have hne : i.val + j.val ≠ (⟨10, by omega⟩ : Fin 11).val := by dsimp; omega
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]; exact Submodule.smul_mem _ _ (coord_mem_affineSubspace 10 _)
  have houtMid : ∀ r : Fin 9,
      boolFunToZ2 (fun y => polyMulF2 6 (embedMul6K1 c0 c5 y) ⟨r.val + 1, by omega⟩) +
        boolFunToZ2 (fun y => polyMulF2Asym 5 5 y r) ∈ affineSubspace 10 := by
    intro r
    have hdiff : boolFunToZ2 (fun y => polyMulF2 6 (embedMul6K1 c0 c5 y) ⟨r.val + 1, by omega⟩) =
        boolFunToZ2 (fun y => polyMulF2Asym 5 5 y r) +
        ((∑ j : Fin 6, if j.val = r.val + 1 then
            boolToZ2 c0 • (fun y => boolToZ2 (embedMul6K1 c0 c5 y (Fin.natAdd 6 j)))
          else 0) +
         (∑ i : Fin 5, if i.val + 5 = r.val then
            boolToZ2 c5 • (fun y => boolToZ2 (y (Fin.castAdd 5 i)))
          else 0)) := by
      funext y
      simp only [boolFunToZ2, polyMulF2, polyMulF2Asym, boolToZ2_z2ToBool, Pi.add_apply,
        Finset.sum_apply]
      rw [Fin.sum_univ_succ]
      have h0 : (∑ j : Fin 6, if (0 : Fin 6).val + j.val = r.val + 1 then
            boolToZ2 (embedMul6K1 c0 c5 y (Fin.castAdd 6 0)) *
              boolToZ2 (embedMul6K1 c0 c5 y (Fin.natAdd 6 j))
          else 0) =
          ∑ j : Fin 6, (if j.val = r.val + 1 then
            boolToZ2 c0 • (fun y => boolToZ2 (embedMul6K1 c0 c5 y (Fin.natAdd 6 j)))
          else 0) y := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.val_zero, zero_add]
        split_ifs
        · simp [embedMul6K1]
        · rfl
      have hsucc : (∑ i : Fin 5, ∑ j : Fin 6,
          if i.succ.val + j.val = r.val + 1 then
            boolToZ2 (embedMul6K1 c0 c5 y (Fin.castAdd 6 i.succ)) *
              boolToZ2 (embedMul6K1 c0 c5 y (Fin.natAdd 6 j))
          else 0) =
          (∑ i : Fin 5, ∑ j : Fin 5,
            if i.val + j.val = r.val then
              boolToZ2 (y (Fin.castAdd 5 i)) * boolToZ2 (y (Fin.natAdd 5 j))
            else 0) +
          ∑ i : Fin 5, (if i.val + 5 = r.val then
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
            have hi2 : (Fin.castAdd 6 i.succ).val ≠ 11 := by simp; omega
            have hj1 : (Fin.natAdd 6 (Fin.castSucc j)).val ≠ 0 := by simp
            have hj2 : (Fin.natAdd 6 (Fin.castSucc j)).val ≠ 11 := by simp; omega
            simp only [embedMul6K1, hi1, hi2, hj1, hj2, ↓reduceDIte]
            congr 2; apply congrArg y; ext; simp
          · rfl
        · have hiff : (i.succ.val + (Fin.last 5).val = r.val + 1) ↔ (i.val + 5 = r.val) := by
            simp only [Fin.val_succ, Fin.val_last]; omega
          simp only [hiff]
          split_ifs
          · have hi1 : (Fin.castAdd 6 i.succ).val ≠ 0 := by simp
            have hi2 : (Fin.castAdd 6 i.succ).val ≠ 11 := by simp; omega
            have hj2 : (Fin.natAdd 6 (Fin.last 5)).val = 11 := by simp
            simp only [embedMul6K1, hi1, hi2, hj2, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
            rw [mul_comm]
            apply congrArg (boolToZ2 c5 * ·)
            apply congrArg boolToZ2
            apply congrArg y
            ext; simp
          · rfl
      rw [h0, hsucc]; ring
    rw [hdiff, add_comm (boolFunToZ2 _), add_assoc, f2fun_add_self, add_zero]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => ?_) (Submodule.sum_mem _ fun i _ => ?_)
    · split_ifs
      · exact Submodule.smul_mem _ _ (embedMul6K1_isAffineMap c0 c5 _)
      · exact Submodule.zero_mem _
    · split_ifs
      · exact Submodule.smul_mem _ _ (coord_mem_affineSubspace 10 _)
      · exact Submodule.zero_mem _
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    by_cases hr0 : r.val = 0
    · have : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [this]; exact Submodule.mem_sup_left hout0
    · by_cases hr10 : r.val = 10
      · have : r = ⟨10, by omega⟩ := Fin.ext hr10
        rw [this]; exact Submodule.mem_sup_left hout10
      · let r' : Fin 9 := ⟨r.val - 1, by omega⟩
        have hr : r = ⟨r'.val + 1, by omega⟩ := Fin.ext (by dsimp [r']; omega)
        have heq : boolFunToZ2 (fun y => polyMulF2 6 (embedMul6K1 c0 c5 y) ⟨r'.val + 1, by omega⟩) =
            (boolFunToZ2 (fun y => polyMulF2 6 (embedMul6K1 c0 c5 y) ⟨r'.val + 1, by omega⟩) +
             boolFunToZ2 (fun y => polyMulF2Asym 5 5 y r')) +
            boolFunToZ2 (fun y => polyMulF2Asym 5 5 y r') := by
          rw [add_assoc, f2fun_add_self, add_zero]
        dsimp only; rw [hr, heq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (houtMid r'))
          (Submodule.mem_sup_right (Submodule.subset_span ⟨r', rfl⟩))
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r', rfl⟩
    have heq : boolFunToZ2 (fun y => polyMulF2Asym 5 5 y r') =
        (boolFunToZ2 (fun y => polyMulF2 6 (embedMul6K1 c0 c5 y) ⟨r'.val + 1, by omega⟩) +
         boolFunToZ2 (fun y => polyMulF2Asym 5 5 y r')) +
        boolFunToZ2 (fun y => polyMulF2 6 (embedMul6K1 c0 c5 y) ⟨r'.val + 1, by omega⟩) := by
      rw [add_comm (boolFunToZ2 (fun y => polyMulF2 6 _ _)), add_assoc, f2fun_add_self, add_zero]
    dsimp only; rw [heq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (houtMid r'))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨r'.val + 1, by omega⟩, rfl⟩))

theorem ambientSubspace_embedMul6K2 (c0 c5 : Bool) :
    ambientSubspace (fun y => polyMulF2 6 (embedMul6K2 c0 c5 y)) =
      ambientSubspace (polyMulF2Asym 5 5) := by
  have h1 : (fun y => polyMulF2 6 (embedMul6K2 c0 c5 y)) =
      (fun y => (fun z => polyMulF2 6 (embedMul6K1 c0 c5 z)) (mulSymS 5 5 y)) := by
    funext y r
    apply boolToZ2_inj
    exact congrFun (mulSymS_out 6 6 r) (embedMul6K1 c0 c5 (mulSymS 5 5 y))
  rw [h1,
      ← map_pullbackLin_ambientSubspace_of_leftInv (mulSymS_isAffineMap 5 5)
        (mulSymS_isAffineMap 5 5) (mulSymS_invol 5 5) (fun z => polyMulF2 6 (embedMul6K1 c0 c5 z)),
      ambientSubspace_embedMul6K1 c0 c5]
  exact mulSymGen_ambientSubspace checkPascalValid_5_5 .S

theorem projMul6A0_lt (l : ℕ) (c0 : Bool) : projMul6A0 l c0 < 2 ^ 11 := by
  unfold projMul6A0
  have h1 : (l >>> 1) &&& 2047 < 2 ^ 11 := by
    have : 2047 = 2 ^ 11 - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have h2 : (if c0 then 1 <<< 5 else 0) < 2 ^ 11 := by cases c0 <;> decide
  exact Nat.xor_lt_two_pow h1 h2

theorem projMul6B0_lt (l : ℕ) (c0 : Bool) : projMul6B0 l c0 < 2 ^ 11 := by
  unfold projMul6B0
  have h1 : (l >>> 7) &&& 31 < 2 ^ 11 := by
    have : 31 = 2 ^ 5 - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
    exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have h2 : ((l &&& 63) ^^^ (if c0 then 1 else 0)) <<< 5 < 2 ^ 11 := by
    have ha : l &&& 63 < 2 ^ 6 := by
      have : 63 = 2 ^ 6 - 1 := by decide
      rw [this, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    have hb : (if c0 then 1 else 0) < 2 ^ 6 := by cases c0 <;> decide
    have hx := Nat.xor_lt_two_pow ha hb
    rw [Nat.shiftLeft_eq]
    omega
  exact Nat.or_lt_two_pow h1 h2

theorem projMul6K1_lt (l : ℕ) (c0 c5 : Bool) : projMul6K1 l c0 c5 < 2 ^ 10 := by
  unfold projMul6K1
  have h1 : (l >>> 1) &&& 1023 < 2 ^ 10 := by
    have : 1023 = 2 ^ 10 - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have h2 : (if c0 then 1 <<< 5 else 0) < 2 ^ 10 := by cases c0 <;> decide
  have h3 : (if c5 then 1 <<< 4 else 0) < 2 ^ 10 := by cases c5 <;> decide
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow h1 h2) h3

theorem projMul6K2_lt (l : ℕ) (c0 c5 : Bool) : projMul6K2 l c0 c5 < 2 ^ 10 := by
  unfold projMul6K2
  have h1 : (l &&& 31) ^^^ (if c0 then 1 else 0) < 2 ^ 10 := by
    have ha : l &&& 31 < 2 ^ 5 := by
      have : 31 = 2 ^ 5 - 1 := by decide
      rw [this, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    have hb : (if c0 then 1 else 0) < 2 ^ 5 := by cases c0 <;> decide
    exact lt_trans (Nat.xor_lt_two_pow ha hb) (by decide)
  have h2 : (((l >>> 7) &&& 31) ^^^ (if c5 then 16 else 0)) <<< 5 < 2 ^ 10 := by
    have ha : (l >>> 7) &&& 31 < 2 ^ 5 := by
      have : 31 = 2 ^ 5 - 1 := by decide
      rw [this, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    have hb : (if c5 then 16 else 0) < 2 ^ 5 := by cases c5 <;> decide
    have hx := Nat.xor_lt_two_pow ha hb
    rw [Nat.shiftLeft_eq]
    omega
  exact Nat.or_lt_two_pow h1 h2

theorem pullbackLin_embedMul6A0_q0 (l : ℕ) (c : ZMod 2) (c0 : Bool) :
    ∃ c' : ZMod 2,
      pullbackLin (embedMul6A0 c0) (mul6Q0 + linForm (natToVec 12 l) + constFun c) =
        constFun c' + linForm (natToVec 11 (projMul6A0 l c0)) := by
  refine ⟨c + natToVec 12 l ⟨0, by omega⟩ * boolToZ2 c0, ?_⟩
  funext y
  simp only [pullbackLin_apply, Pi.add_apply, mul6Q0_apply, constFun, linForm]
  rw [Fin.sum_univ_succ]
  have hq : boolToZ2 (embedMul6A0 c0 y ⟨0, by omega⟩) * boolToZ2 (embedMul6A0 c0 y ⟨6, by omega⟩) =
      boolToZ2 c0 * boolToZ2 (y ⟨5, by omega⟩) := by simp [embedMul6A0]
  have h0 : natToVec 12 l 0 * boolToZ2 (embedMul6A0 c0 y 0) =
      natToVec 12 l ⟨0, by omega⟩ * boolToZ2 c0 := by simp [embedMul6A0]
  have hrest : (∑ k : Fin 11, natToVec 12 l k.succ * boolToZ2 (embedMul6A0 c0 y k.succ)) +
      boolToZ2 c0 * boolToZ2 (y ⟨5, by omega⟩) =
      ∑ k : Fin 11, natToVec 11 (projMul6A0 l c0) k * boolToZ2 (y k) := by
    have hsplit : boolToZ2 c0 * boolToZ2 (y ⟨5, by omega⟩) =
        ∑ k : Fin 11, (if k.val = 5 then boolToZ2 c0 else 0) * boolToZ2 (y k) := by
      rw [Finset.sum_eq_single (⟨5, by omega⟩ : Fin 11)]
      · simp
      · intro k _ hk; have : k.val ≠ 5 := fun h => hk (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk_eq : embedMul6A0 c0 y k.succ = y k := by
      unfold embedMul6A0
      have hk0 : k.succ.val ≠ 0 := by simp
      simp only [hk0, ↓reduceDIte]
      apply congrArg y; ext; simp
    rw [hk_eq, ← add_mul]
    congr 1
    simp only [natToVec, projMul6A0, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight,
      Fin.val_succ, add_comm 1 k.val]
    have h2047 : (2047 : ℕ).testBit k.val = true := by
      have hk := k.isLt; interval_cases k.val <;> decide
    rw [h2047, Bool.and_true]
    have hbit5 : (if c0 = true then 1 <<< 5 else 0).testBit k.val = (c0 && decide (k.val = 5)) := by
      cases c0
      · simp
      · simp only [↓reduceIte, Bool.true_and]
        rw [show (1 <<< 5 : ℕ) = 2 ^ 5 from rfl, Nat.testBit_two_pow]
        simp [eq_comm]
    rw [hbit5]
    have haux : ∀ (b a0 : Bool),
        (if b = true then (1 : ZMod 2) else 0) + (if a0 = true then 1 else 0) =
        if xor b a0 = true then 1 else 0 := by decide
    have h5e : (if k.val = 5 then boolToZ2 c0 else 0) = if (c0 && decide (k.val = 5)) = true then (1 : ZMod 2) else 0 := by
      cases c0 <;> by_cases h5 : k.val = 5 <;> simp [h5, boolToZ2]
    rw [h5e]
    exact haux (l.testBit (k.val + 1)) (c0 && decide (k.val = 5))
  rw [hq, h0]
  calc boolToZ2 c0 * boolToZ2 (y ⟨5, by omega⟩) +
        (natToVec 12 l ⟨0, by omega⟩ * boolToZ2 c0 +
          ∑ x : Fin 11, natToVec 12 l x.succ * boolToZ2 (embedMul6A0 c0 y x.succ)) + c
      = c + natToVec 12 l ⟨0, by omega⟩ * boolToZ2 c0 +
          ((∑ x : Fin 11, natToVec 12 l x.succ * boolToZ2 (embedMul6A0 c0 y x.succ)) +
            boolToZ2 c0 * boolToZ2 (y ⟨5, by omega⟩)) := by ring
    _ = _ := by rw [hrest]

theorem pullbackLin_embedMul6B0_q0 (l : ℕ) (c : ZMod 2) (c0 : Bool) :
    ∃ c' : ZMod 2,
      pullbackLin (embedMul6B0 c0) (mul6Q0 + linForm (natToVec 12 l) + constFun c) =
        constFun c' + linForm (natToVec 11 (projMul6B0 l c0)) := by
  have hS_q0 : pullbackLin (mulSymS 6 6) mul6Q0 = mul6Q0 := by
    funext x; simp [pullbackLin_apply, mul6Q0_apply, mulSymS, mul_comm]
  have hS_lin : pullbackLin (mulSymS 6 6) (linForm (natToVec 12 l)) =
      linForm (natToVec 12 (symActGen 6 6 .S l)) := by
    funext x; exact mulSymS_linForm 6 6 l x
  have hcomp : pullbackLin (embedMul6B0 c0) (mul6Q0 + linForm (natToVec 12 l) + constFun c) =
      pullbackLin (embedMul6A0 c0) (mul6Q0 + linForm (natToVec 12 (symActGen 6 6 .S l)) + constFun c) := by
    rw [show embedMul6B0 c0 = fun y => mulSymS 6 6 (embedMul6A0 c0 y) from rfl, pullbackLin_comp]
    apply congrArg (pullbackLin (embedMul6A0 c0))
    rw [map_add, map_add, hS_q0, hS_lin]
    rfl
  rw [hcomp]
  obtain ⟨c', hc'⟩ := pullbackLin_embedMul6A0_q0 (symActGen 6 6 .S l) c c0
  refine ⟨c', hc'.trans ?_⟩
  congr 1; congr 1
  funext k
  simp only [natToVec]
  have hbit : (projMul6A0 (symActGen 6 6 .S l) c0).testBit k.val = (projMul6B0 l c0).testBit k.val := by
    have h2047 : (2047 : ℕ) = 2 ^ 11 - 1 := by decide
    have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
    have h31 : (31 : ℕ) = 2 ^ 5 - 1 := by decide
    have hsh6 : (1 <<< 6 : ℕ) - 1 = 2 ^ 6 - 1 := by decide
    have h32 : ∀ j, (32 : ℕ).testBit j = decide (j = 5) := fun j => by
      rw [show (32 : ℕ) = 2 ^ 5 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
    have h1 : ∀ j, (1 : ℕ).testBit j = decide (j = 0) := fun j => by
      rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
    simp only [projMul6A0, projMul6B0, symActGen, beq_self_eq_true, ↓reduceIte,
      h2047, h63, h31, hsh6,
      Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one]
    have hk := k.isLt
    cases c0 <;> interval_cases k.val <;> simp [h32, h1]
  rw [hbit]

theorem pullbackLin_embedMul6K1_q0inf (l : ℕ) (c : ZMod 2) (c0 c5 : Bool) :
    ∃ c' : ZMod 2,
      pullbackLin (embedMul6K1 c0 c5) (mul6Q0 + mul6QInf + linForm (natToVec 12 l) + constFun c) =
        constFun c' + linForm (natToVec 10 (projMul6K1 l c0 c5)) := by
  refine ⟨c + natToVec 12 l ⟨0, by omega⟩ * boolToZ2 c0 + natToVec 12 l ⟨11, by omega⟩ * boolToZ2 c5, ?_⟩
  funext y
  simp only [pullbackLin_apply, Pi.add_apply, mul6Q0_apply, mul6QInf_apply, constFun, linForm]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hq0 : boolToZ2 (embedMul6K1 c0 c5 y ⟨0, by omega⟩) * boolToZ2 (embedMul6K1 c0 c5 y ⟨6, by omega⟩) =
      boolToZ2 c0 * boolToZ2 (y ⟨5, by omega⟩) := by simp [embedMul6K1]
  have hqi : boolToZ2 (embedMul6K1 c0 c5 y ⟨5, by omega⟩) * boolToZ2 (embedMul6K1 c0 c5 y ⟨11, by omega⟩) =
      boolToZ2 (y ⟨4, by omega⟩) * boolToZ2 c5 := by simp [embedMul6K1]
  have h0 : natToVec 12 l 0 * boolToZ2 (embedMul6K1 c0 c5 y 0) =
      natToVec 12 l ⟨0, by omega⟩ * boolToZ2 c0 := by simp [embedMul6K1]
  have h11 : natToVec 12 l (Fin.last 10).succ * boolToZ2 (embedMul6K1 c0 c5 y (Fin.last 10).succ) =
      natToVec 12 l ⟨11, by omega⟩ * boolToZ2 c5 := by simp [embedMul6K1]
  have hrest : (∑ k : Fin 10, natToVec 12 l (Fin.castSucc k).succ *
      boolToZ2 (embedMul6K1 c0 c5 y (Fin.castSucc k).succ)) +
      boolToZ2 c0 * boolToZ2 (y ⟨5, by omega⟩) + boolToZ2 (y ⟨4, by omega⟩) * boolToZ2 c5 =
      ∑ k : Fin 10, natToVec 10 (projMul6K1 l c0 c5) k * boolToZ2 (y k) := by
    have hsp5 : boolToZ2 c0 * boolToZ2 (y ⟨5, by omega⟩) =
        ∑ k : Fin 10, (if k.val = 5 then boolToZ2 c0 else 0) * boolToZ2 (y k) := by
      rw [Finset.sum_eq_single (⟨5, by omega⟩ : Fin 10)]
      · simp
      · intro k _ hk; have : k.val ≠ 5 := fun h => hk (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsp4 : boolToZ2 (y ⟨4, by omega⟩) * boolToZ2 c5 =
        ∑ k : Fin 10, (if k.val = 4 then boolToZ2 c5 else 0) * boolToZ2 (y k) := by
      rw [Finset.sum_eq_single (⟨4, by omega⟩ : Fin 10)]
      · simp [mul_comm]
      · intro k _ hk; have : k.val ≠ 4 := fun h => hk (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsp5, hsp4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk_eq : embedMul6K1 c0 c5 y (Fin.castSucc k).succ = y k := by
      unfold embedMul6K1
      have hk0 : (Fin.castSucc k).succ.val ≠ 0 := by simp
      have hk11 : (Fin.castSucc k).succ.val ≠ 11 := by simp; omega
      simp only [hk0, hk11, ↓reduceDIte]
      apply congrArg y; ext; simp
    rw [hk_eq, ← add_mul, ← add_mul]
    congr 1
    simp only [natToVec, projMul6K1, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight,
      Fin.val_succ, Fin.val_castSucc, add_comm 1 k.val]
    have h1023 : (1023 : ℕ).testBit k.val = true := by
      have hk := k.isLt; interval_cases k.val <;> decide
    rw [h1023, Bool.and_true]
    have hbit5 : (if c0 = true then 1 <<< 5 else 0).testBit k.val = (c0 && decide (k.val = 5)) := by
      cases c0
      · simp
      · simp only [↓reduceIte, Bool.true_and]
        rw [show (1 <<< 5 : ℕ) = 2 ^ 5 from rfl, Nat.testBit_two_pow]
        simp [eq_comm]
    have hbit4 : (if c5 = true then 1 <<< 4 else 0).testBit k.val = (c5 && decide (k.val = 4)) := by
      cases c5
      · simp
      · simp only [↓reduceIte, Bool.true_and]
        rw [show (1 <<< 4 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_two_pow]
        simp [eq_comm]
    rw [hbit5, hbit4]
    have haux : ∀ (b a0 a5 : Bool),
        (if b = true then (1 : ZMod 2) else 0) + (if a0 = true then 1 else 0) + (if a5 = true then 1 else 0) =
        if xor (xor b a0) a5 = true then 1 else 0 := by decide
    have h5e : (if k.val = 5 then boolToZ2 c0 else 0) = if (c0 && decide (k.val = 5)) = true then (1 : ZMod 2) else 0 := by
      cases c0 <;> by_cases h5 : k.val = 5 <;> simp [h5, boolToZ2]
    have h4e : (if k.val = 4 then boolToZ2 c5 else 0) = if (c5 && decide (k.val = 4)) = true then (1 : ZMod 2) else 0 := by
      cases c5 <;> by_cases h4 : k.val = 4 <;> simp [h4, boolToZ2]
    rw [h5e, h4e]
    exact haux (l.testBit (k.val + 1)) (c0 && decide (k.val = 5)) (c5 && decide (k.val = 4))
  rw [hq0, hqi, h0, h11]
  calc boolToZ2 c0 * boolToZ2 (y ⟨5, by omega⟩) + boolToZ2 (y ⟨4, by omega⟩) * boolToZ2 c5 +
        (natToVec 12 l ⟨0, by omega⟩ * boolToZ2 c0 +
          ((∑ x : Fin 10, natToVec 12 l (Fin.castSucc x).succ * boolToZ2 (embedMul6K1 c0 c5 y (Fin.castSucc x).succ)) +
            natToVec 12 l ⟨11, by omega⟩ * boolToZ2 c5)) + c
      = c + natToVec 12 l ⟨0, by omega⟩ * boolToZ2 c0 + natToVec 12 l ⟨11, by omega⟩ * boolToZ2 c5 +
          ((∑ x : Fin 10, natToVec 12 l (Fin.castSucc x).succ * boolToZ2 (embedMul6K1 c0 c5 y (Fin.castSucc x).succ)) +
            boolToZ2 c0 * boolToZ2 (y ⟨5, by omega⟩) + boolToZ2 (y ⟨4, by omega⟩) * boolToZ2 c5) := by ring
    _ = _ := by rw [hrest]

theorem pullbackLin_embedMul6K2_q0inf (l : ℕ) (c : ZMod 2) (c0 c5 : Bool) :
    ∃ c' : ZMod 2,
      pullbackLin (embedMul6K2 c0 c5) (mul6Q0 + mul6QInf + linForm (natToVec 12 l) + constFun c) =
        constFun c' + linForm (natToVec 10 (projMul6K2 l c0 c5)) := by
  have hS_q0 : pullbackLin (mulSymS 6 6) mul6Q0 = mul6Q0 := by
    funext x; simp [pullbackLin_apply, mul6Q0_apply, mulSymS, mul_comm]
  have hS_qinf : pullbackLin (mulSymS 6 6) mul6QInf = mul6QInf := by
    funext x; simp [pullbackLin_apply, mul6QInf_apply, mulSymS, mul_comm]
  have hS_lin : pullbackLin (mulSymS 6 6) (linForm (natToVec 12 l)) =
      linForm (natToVec 12 (symActGen 6 6 .S l)) := by
    funext x; exact mulSymS_linForm 6 6 l x
  have hcomp : pullbackLin (embedMul6K2 c0 c5) (mul6Q0 + mul6QInf + linForm (natToVec 12 l) + constFun c) =
      pullbackLin (mulSymS 5 5) (pullbackLin (embedMul6K1 c0 c5)
        (mul6Q0 + mul6QInf + linForm (natToVec 12 (symActGen 6 6 .S l)) + constFun c)) := by
    rw [show embedMul6K2 c0 c5 = fun y => mulSymS 6 6 (embedMul6K1 c0 c5 (mulSymS 5 5 y)) from rfl,
        pullbackLin_comp, pullbackLin_comp]
    apply congrArg (pullbackLin (mulSymS 5 5))
    apply congrArg (pullbackLin (embedMul6K1 c0 c5))
    rw [map_add, map_add, map_add, hS_q0, hS_qinf, hS_lin]
    rfl
  rw [hcomp]
  obtain ⟨c', hc'⟩ := pullbackLin_embedMul6K1_q0inf (symActGen 6 6 .S l) c c0 c5
  rw [hc', map_add]
  refine ⟨c', ?_⟩
  funext y
  simp only [Pi.add_apply, pullbackLin_apply, constFun]
  congr 1
  rw [mulSymS_linForm 5 5 (projMul6K1 (symActGen 6 6 .S l) c0 c5) y]
  congr 1
  funext k
  simp only [natToVec]
  have hbit : (symActGen 5 5 .S (projMul6K1 (symActGen 6 6 .S l) c0 c5)).testBit k.val =
      (projMul6K2 l c0 c5).testBit k.val := by
    have h1023 : (1023 : ℕ) = 2 ^ 10 - 1 := by decide
    have h31 : (31 : ℕ) = 2 ^ 5 - 1 := by decide
    have hsh6 : (1 <<< 6 : ℕ) - 1 = 2 ^ 6 - 1 := by decide
    have h32 : ∀ j, (32 : ℕ).testBit j = decide (j = 5) := fun j => by
      rw [show (32 : ℕ) = 2 ^ 5 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
    have h16 : ∀ j, (16 : ℕ).testBit j = decide (j = 4) := fun j => by
      rw [show (16 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
    have h31tb : ∀ j, (31 : ℕ).testBit j = decide (j < 5) := fun j => by
      rw [show (31 : ℕ) = 2 ^ 5 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    have h1 : ∀ j, (1 : ℕ).testBit j = decide (j = 0) := fun j => by
      rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
    simp only [projMul6K1, projMul6K2, symActGen, beq_self_eq_true, ↓reduceIte,
      h1023, h31, hsh6,
      Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one]
    have hk := k.isLt
    cases c0 <;> cases c5 <;> interval_cases k.val <;> simp [h32, h16, h31tb, h1]
  rw [hbit]

/-! ## Section 5: General Bilinear Upper Bound Engine & Explicit `17`-AND `Mul_6` Circuit (`polyMulF2_6_mc_le_17`) -/

private theorem eval_affineOfMask_core {w : ℕ} (offset n mask : ℕ) (hbound : offset + n ≤ w)
    (wires : Fin w → Bool) :
    boolToZ2 ((affineOfMask (w := w) offset n mask).eval wires) =
      ∑ i : Fin n, if mask.testBit i.val then boolToZ2 (wires ⟨offset + i.val, by omega⟩) else 0 := by
  unfold MCAffine.eval MCAffine.evalZ2 affineOfMask
  rw [boolToZ2_z2ToBool, show boolToZ2 false = 0 from rfl, zero_add]
  let emb : Fin n ↪ Fin w := ⟨fun i => ⟨offset + i.val, by omega⟩, fun i j h =>
    Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : offset ≤ offset + i.val := by omega
    have h2 : offset + i.val < offset + n := by omega
    have h3 : offset + i.val - offset = i.val := by omega
    change boolToZ2 (decide (offset ≤ offset + i.val ∧ offset + i.val < offset + n ∧
      mask.testBit (offset + i.val - offset) = true)) * boolToZ2 (wires ⟨offset + i.val, by omega⟩) = _
    rw [h3]
    simp only [h1, h2, true_and]
    cases mask.testBit i.val <;> simp [boolToZ2]
  · intro k _ hnot
    have hcond : ¬ (offset ≤ k.val ∧ k.val < offset + n ∧ mask.testBit (k.val - offset) = true) := by
      rintro ⟨h1, h2, _⟩
      apply hnot
      rw [Finset.mem_map]
      refine ⟨⟨k.val - offset, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      change offset + (k.val - offset) = k.val; omega
    simp [hcond, boolToZ2]

private theorem eval_affineOfGates_core {w gNum : ℕ} (offset : ℕ) (hbound : offset + gNum ≤ w)
    (gates : List (Fin gNum)) (hnodup : gates.Nodup) (wires : Fin w → Bool) :
    boolToZ2 ((affineOfGates (w := w) offset gates).eval wires) =
      (gates.map (fun g => boolToZ2 (wires ⟨offset + g.val, by omega⟩))).sum := by
  unfold MCAffine.eval MCAffine.evalZ2 affineOfGates
  rw [boolToZ2_z2ToBool, show boolToZ2 false = 0 from rfl, zero_add]
  let emb : Fin gNum ↪ Fin w := ⟨fun g => ⟨offset + g.val, by omega⟩, fun g₁ g₂ h =>
    Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    have hfin : (∑ g : Fin gNum,
        boolToZ2 (decide (offset ≤ (emb g).val ∧ (gates.map Fin.val).contains ((emb g).val - offset) = true)) *
        boolToZ2 (wires (emb g))) =
        ∑ g ∈ gates.toFinset, boolToZ2 (wires (emb g)) := by
      rw [← Finset.sum_subset (Finset.subset_univ gates.toFinset)]
      · refine Finset.sum_congr rfl fun g hg => ?_
        have hmem : g ∈ gates := List.mem_toFinset.mp hg
        have h1 : offset ≤ (emb g).val := by change offset ≤ offset + g.val; omega
        have h2 : (emb g).val - offset = g.val := by change offset + g.val - offset = g.val; omega
        have hc : (gates.map Fin.val).contains g.val = true :=
          List.contains_iff_mem.mpr (List.mem_map.mpr ⟨g, hmem, rfl⟩)
        rw [h2, hc]; simp [h1, boolToZ2]
      · intro g _ hg
        have hnot : g ∉ gates := fun h => hg (List.mem_toFinset.mpr h)
        have h2 : (emb g).val - offset = g.val := by change offset + g.val - offset = g.val; omega
        have hc : (gates.map Fin.val).contains g.val = false := by
          cases hx : (gates.map Fin.val).contains g.val
          · rfl
          · exfalso
            rcases List.mem_map.mp (List.contains_iff_mem.mp hx) with ⟨g', hg', hval⟩
            exact hnot (Fin.ext hval ▸ hg')
        rw [h2, hc]; simp [boolToZ2]
    rw [hfin, List.sum_toFinset _ hnodup]
    rfl
  · intro k _ hnot
    have hcond : ¬ (offset ≤ k.val ∧ (gates.map Fin.val).contains (k.val - offset) = true) := by
      rintro ⟨h1, hc⟩
      rcases List.mem_map.mp (List.contains_iff_mem.mp hc) with ⟨g, _, hval⟩
      apply hnot
      rw [Finset.mem_map]
      refine ⟨g, Finset.mem_univ _, Fin.ext ?_⟩
      change offset + g.val = k.val; omega
    dsimp only
    rw [decide_eq_false hcond]; simp [boolToZ2]

private theorem mkBilinearProg_allWires_lt_core (na nb : ℕ) (u v : ℕ → ℕ) (x : Fin (na + nb) → Bool) :
    ∀ (g k : ℕ) (hk : k < na + nb),
      (mkBilinearProg na nb u v g).allWires x ⟨k, by omega⟩ = x ⟨k, hk⟩
  | 0, k, hk => rfl
  | g + 1, k, hk => by
      simp only [mkBilinearProg, MCProgram.allWires]
      have hcast : (⟨k, show k < na + nb + (g + 1) by omega⟩ : Fin (na + nb + (g + 1))) =
          Fin.castSucc (⟨k, show k < na + nb + g by omega⟩ : Fin (na + nb + g)) := Fin.ext rfl
      rw [hcast, Fin.snoc_castSucc]
      exact mkBilinearProg_allWires_lt_core na nb u v x g k hk

private theorem mkBilinearProg_allWires_gate_core (na nb : ℕ) (u v : ℕ → ℕ) (x : Fin (na + nb) → Bool) :
    ∀ (g k : ℕ) (hk : k < g),
      boolToZ2 ((mkBilinearProg na nb u v g).allWires x ⟨na + nb + k, by omega⟩) =
        (∑ i : Fin na, if (u k).testBit i.val then boolToZ2 (x (Fin.castAdd nb i)) else 0) *
        (∑ j : Fin nb, if (v k).testBit j.val then boolToZ2 (x (Fin.natAdd na j)) else 0)
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | g + 1, k, hk => by
      simp only [mkBilinearProg, MCProgram.allWires]
      by_cases hlt : k < g
      · have hcast : (⟨na + nb + k, show na + nb + k < na + nb + (g + 1) by omega⟩ : Fin (na + nb + (g + 1))) =
            Fin.castSucc (⟨na + nb + k, show na + nb + k < na + nb + g by omega⟩ : Fin (na + nb + g)) := Fin.ext rfl
        rw [hcast, Fin.snoc_castSucc]
        exact mkBilinearProg_allWires_gate_core na nb u v x g k hlt
      · have heq : k = g := by omega
        subst heq
        have hlast : (⟨na + nb + k, show na + nb + k < na + nb + (k + 1) by omega⟩ : Fin (na + nb + (k + 1))) =
            Fin.last (na + nb + k) := Fin.ext rfl
        rw [hlast]
        have hsnoc : Fin.snoc (α := fun _ => Bool) ((mkBilinearProg na nb u v k).allWires x)
            ((affineOfMask (w := na + nb + k) 0 na (u k)).eval ((mkBilinearProg na nb u v k).allWires x) &&
             (affineOfMask (w := na + nb + k) na nb (v k)).eval ((mkBilinearProg na nb u v k).allWires x))
            (Fin.last (na + nb + k)) =
            ((affineOfMask (w := na + nb + k) 0 na (u k)).eval ((mkBilinearProg na nb u v k).allWires x) &&
             (affineOfMask (w := na + nb + k) na nb (v k)).eval ((mkBilinearProg na nb u v k).allWires x)) :=
          Fin.snoc_last _ _
        rw [hsnoc, boolToZ2_and,
            eval_affineOfMask_core (w := na + nb + k) 0 na (u k) (by omega),
            eval_affineOfMask_core (w := na + nb + k) na nb (v k) (by omega)]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hw := mkBilinearProg_allWires_lt_core na nb u v x k (0 + i.val) (by omega)
          have hfi : (⟨0 + i.val, by omega⟩ : Fin (na + nb)) = Fin.castAdd nb i := Fin.ext (by simp)
          rw [hw, hfi]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hw := mkBilinearProg_allWires_lt_core na nb u v x k (na + j.val) (by omega)
          have hfj : (⟨na + j.val, by omega⟩ : Fin (na + nb)) = Fin.natAdd na j := Fin.ext (by simp)
          rw [hw, hfj]

/-- General bilinear `m`-AND upper bound verifier for `polyMulF2Asym na nb`. -/
theorem polyMulF2Asym_mc_upper_of_bilinear (na nb m : ℕ)
    (U V : Fin m → ℕ) (outGates : Fin (na + nb - 1) → List (Fin m))
    (hnodup : ∀ r, (outGates r).Nodup)
    (hbilin : ∀ (r : Fin (na + nb - 1)) (i : Fin na) (j : Fin nb),
      ((outGates r).map (fun g =>
        if (U g).testBit i.val && (V g).testBit j.val then (1 : ZMod 2) else 0)).sum =
      if i.val + j.val = r.val then (1 : ZMod 2) else 0) :
    ∃ C : MCCircuit (na + nb) (na + nb - 1), C.mcSize ≤ m ∧ ∀ x, C.eval x = polyMulF2Asym na nb x := by
  let uFn : ℕ → ℕ := fun k => if h : k < m then U ⟨k, h⟩ else 0
  let vFn : ℕ → ℕ := fun k => if h : k < m then V ⟨k, h⟩ else 0
  let P : MCProgram (na + nb) m := mkBilinearProg na nb uFn vFn m
  let C : MCCircuit (na + nb) (na + nb - 1) :=
    { mcSize := m
      program := P
      outputs := fun r => affineOfGates (na + nb) (outGates r) }
  refine ⟨C, le_rfl, fun x => funext fun r => ?_⟩
  apply boolToZ2_inj
  have hgate : ∀ g : Fin m,
      boolToZ2 (P.allWires x ⟨na + nb + g.val, by omega⟩) =
      (∑ i : Fin na, if (U g).testBit i.val then boolToZ2 (x (Fin.castAdd nb i)) else 0) *
      (∑ j : Fin nb, if (V g).testBit j.val then boolToZ2 (x (Fin.natAdd na j)) else 0) := by
    intro g
    have hg := mkBilinearProg_allWires_gate_core na nb uFn vFn x m g.val g.isLt
    simpa only [P, uFn, vFn, g.isLt, ↓reduceDIte] using hg
  have hout : boolToZ2 (C.eval x r) =
      ((outGates r).map (fun g => boolToZ2 (P.allWires x ⟨na + nb + g.val, by omega⟩))).sum :=
    eval_affineOfGates_core (w := na + nb + m) (na + nb) (by omega) (outGates r) (hnodup r) (P.allWires x)
  rw [hout]
  have hmap : ∀ (l : List (Fin m)),
      (l.map (fun g => boolToZ2 (P.allWires x ⟨na + nb + g.val, by omega⟩))).sum =
      ∑ i : Fin na, ∑ j : Fin nb,
        (l.map (fun g => if (U g).testBit i.val && (V g).testBit j.val then (1 : ZMod 2) else 0)).sum *
        (boolToZ2 (x (Fin.castAdd nb i)) * boolToZ2 (x (Fin.natAdd na j))) := by
    intro l
    induction l with
    | nil => simp
    | cons g gs ih =>
        rw [List.map_cons, List.sum_cons, ih, hgate g]
        have hterm :
            (∑ i : Fin na, if (U g).testBit i.val then boolToZ2 (x (Fin.castAdd nb i)) else 0) *
            (∑ j : Fin nb, if (V g).testBit j.val then boolToZ2 (x (Fin.natAdd na j)) else 0) =
            ∑ i : Fin na, ∑ j : Fin nb,
              (if (U g).testBit i.val && (V g).testBit j.val then (1 : ZMod 2) else 0) *
              (boolToZ2 (x (Fin.castAdd nb i)) * boolToZ2 (x (Fin.natAdd na j))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          cases (U g).testBit i.val <;> cases (V g).testBit j.val <;> simp
        rw [hterm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [List.map_cons, List.sum_cons, add_mul]
  rw [hmap]
  simp_rw [hbilin r]
  simp only [polyMulF2Asym, boolToZ2_z2ToBool]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

def mul6GateU : Fin 17 → ℕ
  | ⟨0, _⟩ => 45 | ⟨1, _⟩ => 24 | ⟨2, _⟩ => 6 | ⟨3, _⟩ => 32 | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 7 | ⟨6, _⟩ => 1 | ⟨7, _⟩ => 54 | ⟨8, _⟩ => 41 | ⟨9, _⟩ => 27
  | ⟨10, _⟩ => 63 | ⟨11, _⟩ => 16 | ⟨12, _⟩ => 18 | ⟨13, _⟩ => 3 | ⟨14, _⟩ => 37
  | ⟨15, _⟩ => 56 | ⟨16, _⟩ => 48 | ⟨_ + 17, h⟩ => absurd h (by omega)

def mul6GateV : Fin 17 → ℕ
  | ⟨0, _⟩ => 45 | ⟨1, _⟩ => 24 | ⟨2, _⟩ => 6 | ⟨3, _⟩ => 32 | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 7 | ⟨6, _⟩ => 1 | ⟨7, _⟩ => 54 | ⟨8, _⟩ => 37 | ⟨9, _⟩ => 27
  | ⟨10, _⟩ => 63 | ⟨11, _⟩ => 16 | ⟨12, _⟩ => 18 | ⟨13, _⟩ => 3 | ⟨14, _⟩ => 12
  | ⟨15, _⟩ => 56 | ⟨16, _⟩ => 48 | ⟨_ + 17, h⟩ => absurd h (by omega)

def mul6OutGates : Fin 11 → List (Fin 17)
  | ⟨0, _⟩ => [6]
  | ⟨1, _⟩ => [4, 6, 13]
  | ⟨2, _⟩ => [2, 5, 13]
  | ⟨3, _⟩ => [3, 5, 6, 7, 8, 9, 10, 12, 13, 14]
  | ⟨4, _⟩ => [1, 2, 3, 5, 6, 7, 8, 10, 11, 14]
  | ⟨5, _⟩ => [1, 2, 5, 7, 9, 10, 13, 15, 16]
  | ⟨6, _⟩ => [0, 5, 7, 8, 11, 12, 13, 14, 16]
  | ⟨7, _⟩ => [0, 1, 2, 4, 5, 8, 11, 13, 14]
  | ⟨8, _⟩ => [1, 15, 16]
  | ⟨9, _⟩ => [3, 11, 16]
  | ⟨10, _⟩ => [3]

private theorem mul6_nodup : ∀ r : Fin 11, (mul6OutGates r).Nodup := by decide +kernel

private theorem mul6_bilinear_check :
    ∀ (r : Fin 11) (i j : Fin 6),
      ((mul6OutGates r).map (fun g =>
        if (mul6GateU g).testBit i.val && (mul6GateV g).testBit j.val then (1 : ZMod 2) else 0)).sum =
      if i.val + j.val = r.val then (1 : ZMod 2) else 0 := by
  decide +kernel

/-- **Explicit 17-`AND` Upper Bound (`polyMulF2_6_mc_le_17`):**
Computes `polyMulF2 6 : 𝔽₂¹² → 𝔽₂¹¹` identically in `17` `AND` gates. -/
theorem polyMulF2_6_mc_le_17 :
    ∃ C : MCCircuit 12 11, C.mcSize ≤ 17 ∧ ∀ x, C.eval x = polyMulF2 6 x :=
  polyMulF2Asym_mc_upper_of_bilinear 6 6 17 mul6GateU mul6GateV mul6OutGates mul6_nodup mul6_bilinear_check


end MulMCFiniteLadder.Mul6.Core
