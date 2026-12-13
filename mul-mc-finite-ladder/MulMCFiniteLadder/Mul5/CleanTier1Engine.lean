module

public import MulMCFiniteLadder.Mul5.ZeroSATBase

/-!
# Zero-SAT Clean Tier-1 Engine (123 / 161 Mission-2 Orbits)

Universal kernel-verified one-slack sealing engine for Clean Tier-1 `QuadSpace (d, qms)`
orbits (`dim Q* = 3`, strictly rank-2 basis `e_0, e_1, e_2` with `e_r = a_r * b_r`,
`Q_trap = Q* ⊕ D` of dimension `3 + s ∈ {6, 7, 8}` with `d_r = a_r * bp_r + ap_r * b_r`
for `r < 3`, pure-`deg4` Type F, 4-branch `sig4` classification on `Gr₂(Q_trap)`,
`2^s`-coset `deg3` syzygy over `D`, and `pf6 ∨ kerVec` rational non-rank-4 witness).

Covers **123 / 161** Mission-2 orbits (76.4% of `Mul_5`), including `Mul_{4,5}` self and
`Mul_4` self. Every certificate is checked by the Lean kernel.
-/

@[expose] public section


namespace MulMCFiniteLadder.Mul5.CleanTier1Engine

open MulMCFiniteLadder.Mul5.Core
open MulMCFiniteLadder.Mul5.ZeroSATBase

/-! ## Section 1: Universal Shared Helpers (Reusable by Engine 2) -/

/-- Degree-monotone product closure avoiding `isDefEq` unfolding on `polySubspace`. -/
theorem mul_polySubspace_le {d a b c : ℕ} (hab : a + b ≤ c) {f g : F2Fun d}
    (hf : f ∈ polySubspace d a) (hg : g ∈ polySubspace d b) :
    f * g ∈ polySubspace d c :=
  polySubspace_mono hab (polySubspace_mul_mem hf hg)

/-- `GL₂(F₂)` re-basising identity for any 2-plane in `Q` over `F₂`:
rewrites `(embed q₁ + linForm ℓ₁) * (embed q₂ + linForm ℓ₂)` into
`(embed r₁ + linForm ℓ₁') * (embed r₂ + linForm ℓ₂') + shift` where `shift ∈ {0, u, v}`. -/
theorem gl2_rebasis {d : ℕ} {Q : Type*} [AddCommGroup Q] [Module (ZMod 2) Q]
    (embed : Q →ₗ[ZMod 2] F2Fun d)
    (q₁ q₂ r₁ r₂ : Q) (ℓ₁ ℓ₂ : Fin d → ZMod 2)
    (hr₁ : r₁ = q₁ ∨ r₁ = q₂ ∨ r₁ = q₁ + q₂)
    (hr₂ : r₂ = q₁ ∨ r₂ = q₂ ∨ r₂ = q₁ + q₂)
    (hne : r₁ ≠ r₂) :
    ∃ (ℓ₁' ℓ₂' : Fin d → ZMod 2) (shift : F2Fun d),
      (shift = 0 ∨ shift = embed q₁ + linForm ℓ₁ ∨ shift = embed q₂ + linForm ℓ₂) ∧
      (embed q₁ + linForm ℓ₁) * (embed q₂ + linForm ℓ₂) =
        (embed r₁ + linForm ℓ₁') * (embed r₂ + linForm ℓ₂') + shift := by
  set u := embed q₁ + linForm ℓ₁
  set v := embed q₂ + linForm ℓ₂
  have huv : embed (q₁ + q₂) + linForm (ℓ₁ + ℓ₂) = u + v := by
    rw [map_add, linForm_add]; funext x; simp only [Pi.add_apply, u, v]; ring
  have h1 : u * (u + v) = u * v + u := by
    calc u * (u + v) = u * u + u * v := by ring
      _ = u + u * v := by rw [f2fun_mul_self u]
      _ = u * v + u := by ring
  have h2 : (u + v) * v = u * v + v := by
    calc (u + v) * v = u * v + v * v := by ring
      _ = u * v + v := by rw [f2fun_mul_self v]
  rcases hr₁ with rfl | rfl | rfl <;> rcases hr₂ with h | h | h
  · exact absurd h.symm hne
  · subst h; exact ⟨ℓ₁, ℓ₂, 0, Or.inl rfl, by simp [u, v]⟩
  · subst h
    refine ⟨ℓ₁, ℓ₁ + ℓ₂, u, Or.inr (Or.inl rfl), ?_⟩
    rw [huv, h1, add_assoc, f2fun_add_self u, add_zero]
  · subst h; exact ⟨ℓ₂, ℓ₁, 0, Or.inl rfl, by simp [u, v, mul_comm]⟩
  · exact absurd h.symm hne
  · subst h
    refine ⟨ℓ₂, ℓ₁ + ℓ₂, v, Or.inr (Or.inr rfl), ?_⟩
    rw [huv, mul_comm v (u + v), h2, add_assoc, f2fun_add_self v, add_zero]
  · subst h
    refine ⟨ℓ₁ + ℓ₂, ℓ₁, u, Or.inr (Or.inl rfl), ?_⟩
    rw [huv, mul_comm (u + v) u, h1, add_assoc, f2fun_add_self u, add_zero]
  · subst h
    refine ⟨ℓ₁ + ℓ₂, ℓ₂, v, Or.inr (Or.inr rfl), ?_⟩
    rw [huv, h2, add_assoc, f2fun_add_self v, add_zero]
  · exact absurd h.symm hne

/-- **Universal Affine-Divisor Rank-2 Theorem (`mem_rk2_of_mul_affine_eq_zero`):**
For ANY `f ∈ polySubspace d 2` and non-constant affine `a = constFun c + linForm w` (`w ≠ 0`),
if `f * a = 0` then `f = (a + 1) * b` for some `b ∈ affineSubspace d`!
Thus `f ∈ rk2Closure A` automatically for EVERY `QuadSpace` without any certificate! -/
theorem mem_rk2_of_mul_affine_eq_zero {d : ℕ} {f : F2Fun d} {c : ZMod 2} {w : Fin d → ZMod 2}
    (hf : f ∈ polySubspace d 2) (hw : w ≠ 0)
    (h0 : f * (constFun c + linForm w) = 0) :
    ∃ b : F2Fun d, b ∈ affineSubspace d ∧ f = (constFun c + linForm w + 1) * b := by
  have hex : ∃ p : Fin d, w p = 1 := by
    by_contra hall; push Not at hall
    apply hw; funext i
    rcases z2_eq_0_or_1 (w i) with h | h; exact h; exact absurd h (hall i)
  obtain ⟨p, hp⟩ := hex
  let a : F2Fun d := constFun c + linForm w
  let φ : (Fin d → Bool) → (Fin d → Bool) := fun x i =>
    if i = p then z2ToBool (a x) else x i
  have hφ_aff : IsAffineMap φ := by
    intro i
    by_cases hi : i = p
    · subst hi
      have heq : (fun x => boolToZ2 (φ x i)) = a := by
        funext x; simp only [φ, ↓reduceIte, boolToZ2_z2ToBool]
      rw [heq]
      exact Submodule.add_mem _ (constFun_mem_affineSubspace c) (linForm_mem_affineSubspace w)
    · have heq : (fun x => boolToZ2 (φ x i)) = linForm (Pi.single i 1) := by
        funext x; simp only [φ, hi, ↓reduceIte, linForm]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [heq]; exact linForm_mem_affineSubspace _
  have ha_φ : ∀ x, a (φ x) = boolToZ2 (x p) := by
    intro x
    have hsum : linForm w (φ x) = linForm w x + boolToZ2 (x p) + a x := by
      unfold linForm
      have hdiff : ∀ j : Fin d, w j * boolToZ2 (φ x j) =
          w j * boolToZ2 (x j) + if j = p then a x + boolToZ2 (x p) else 0 := by
        intro j
        by_cases hj : j = p
        · subst hj
          simp only [φ, ↓reduceIte, hp, one_mul, boolToZ2_z2ToBool]
          rw [add_comm (a x), ← add_assoc, z2_add_self, zero_add]
        · simp [φ, hj]
      simp_rw [hdiff, Finset.sum_add_distrib]
      have h2sum : (∑ j : Fin d, if j = p then a x + boolToZ2 (x p) else 0) = a x + boolToZ2 (x p) := by
        simp
      rw [h2sum]; ring
    simp only [a, Pi.add_apply, constFun, hsum]
    have h2 : (2 : ZMod 2) = 0 := rfl
    ring_nf; simp [h2]
  have hφφ : ∀ x, φ (φ x) = x := by
    intro x; funext i
    by_cases hi : i = p
    · subst hi; simp only [φ, ↓reduceIte, ha_φ x, z2ToBool_boolToZ2]
    · simp [φ, hi]
  let f₁ : F2Fun d := pullbackFun φ f
  have hf₁ : f₁ ∈ polySubspace d 2 := pullbackFun_mem_polySubspace hφ_aff hf
  let g₁ : F2Fun d := fun x => f₁ (Function.update x p true) + f₁ (Function.update x p false)
  have hg₁_aff : g₁ ∈ affineSubspace d := by
    rw [← polySubspace_one_eq_affineSubspace]
    have hderiv : ∀ u ∈ polySubspace d 2,
        (fun x => u (Function.update x p true) + u (Function.update x p false)) ∈ polySubspace d 1 := by
      intro u hu
      refine Submodule.span_induction
        (p := fun v _ => (fun x => v (Function.update x p true) + v (Function.update x p false)) ∈ polySubspace d 1)
        ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨S, hS, rfl⟩
        by_cases hpS : p ∈ S
        · have heq : (fun x => monomialEvalZ2 S (Function.update x p true) +
              monomialEvalZ2 S (Function.update x p false)) = monomialEvalZ2 (S.erase p) := by
            funext x
            have h0f : monomialEvalZ2 S (Function.update x p false) = 0 := by
              unfold monomialEvalZ2
              exact Finset.prod_eq_zero hpS (by simp [boolToZ2])
            have h1t : monomialEvalZ2 S (Function.update x p true) = monomialEvalZ2 (S.erase p) x := by
              unfold monomialEvalZ2
              rw [← Finset.mul_prod_erase S _ hpS]
              simp only [Function.update_self, boolToZ2, ↓reduceIte, one_mul]
              exact Finset.prod_congr rfl fun j hj => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [h0f, add_zero, h1t]
          rw [heq]
          exact monomialEvalZ2_mem_polySubspace (by have := Finset.card_erase_of_mem hpS; omega)
        · have heq : (fun x => monomialEvalZ2 S (Function.update x p true) +
              monomialEvalZ2 S (Function.update x p false)) = 0 := by
            funext x; simp only [Pi.zero_apply]
            have hsame : monomialEvalZ2 S (Function.update x p true) =
                monomialEvalZ2 S (Function.update x p false) := by
              unfold monomialEvalZ2
              exact Finset.prod_congr rfl fun j hj => by
                have hjp : j ≠ p := fun h => hpS (h ▸ hj)
                rw [Function.update_of_ne hjp, Function.update_of_ne hjp]
            rw [hsame, z2_add_self]
          rw [heq]; exact Submodule.zero_mem _
      · change (fun _ : Fin d → Bool => (0 : ZMod 2) + 0) ∈ polySubspace d 1
        have hz2 : (fun _ : Fin d → Bool => (0 : ZMod 2) + 0) = (0 : F2Fun d) := by funext x; simp
        rw [hz2]; exact Submodule.zero_mem _
      · intro u₁ u₂ _ _ h1 h2
        have heq : (fun x => (u₁ + u₂) (Function.update x p true) + (u₁ + u₂) (Function.update x p false)) =
            (fun x => u₁ (Function.update x p true) + u₁ (Function.update x p false)) +
            (fun x => u₂ (Function.update x p true) + u₂ (Function.update x p false)) := by
          funext x; simp only [Pi.add_apply]; ring
        rw [heq]; exact Submodule.add_mem _ h1 h2
      · intro r u _ hu
        have heq : (fun x => (r • u) (Function.update x p true) + (r • u) (Function.update x p false)) =
            r • (fun x => u (Function.update x p true) + u (Function.update x p false)) := by
          funext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [heq]; exact Submodule.smul_mem _ r hu
    exact hderiv f₁ hf₁
  have hf₁_true : ∀ x, f₁ (Function.update x p true) = 0 := by
    intro x
    have hmul := congrFun h0 (φ (Function.update x p true))
    simp only [Pi.mul_apply, Pi.zero_apply] at hmul
    have ha1 : a (φ (Function.update x p true)) = 1 := by rw [ha_φ]; simp [boolToZ2]
    change f₁ (Function.update x p true) * a (φ (Function.update x p true)) = 0 at hmul
    rwa [ha1, mul_one] at hmul
  have hf₁_eq : ∀ x, f₁ x = (boolToZ2 (x p) + 1) * g₁ x := by
    intro x
    simp only [g₁, hf₁_true x, zero_add]
    cases hx : x p
    · have hupd : Function.update x p false = x := by
        funext i; by_cases hi : i = p <;> simp [hi, hx]
      simp [boolToZ2, hupd]
    · have hupd : Function.update x p true = x := by
        funext i; by_cases hi : i = p <;> simp [hi, hx]
      have hf1x : f₁ x = 0 := hupd ▸ hf₁_true x
      rw [hf1x]; simp [boolToZ2, z2_add_self]
  refine ⟨pullbackFun φ g₁, comp_mem_affineSubspace_of_affine φ hφ_aff hg₁_aff, ?_⟩
  funext y
  have hy := hf₁_eq (φ y)
  simp only [f₁, pullbackFun, hφφ y, Pi.mul_apply, Pi.add_apply, Pi.one_apply] at hy ⊢
  have hxp : boolToZ2 (φ y p) = a y := by simp [φ, boolToZ2_z2ToBool]
  rw [hxp] at hy
  exact hy

/-- Extract `anfCoeffAt {a, b} f = altMat f a b` for any `f ∈ polySubspace d 2` and `a ≠ b`. -/
theorem anfCoeffAt_pair_eq_altMat {d : ℕ} {f : F2Fun d} (hf : f ∈ polySubspace d 2)
    {a b : Fin d} (hab : a ≠ b) :
    anfCoeffAt ({a, b} : Finset (Fin d)) f = altMat f a b := by
  refine Submodule.span_induction
    (p := fun u _ => anfCoeffAt ({a, b} : Finset (Fin d)) u = altMat u a b) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    by_cases h2 : S.card = 2
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
      have h1 : anfCoeffAt ({a, b} : Finset (Fin d)) (monomialEvalZ2 {i, j}) =
          if ({i, j} : Finset (Fin d)) = {a, b} then 1 else 0 := anfCoeffAt_monomialEvalZ2 _ _
      have h2' : altMat (monomialEvalZ2 {i, j}) a b =
          if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then 1 else 0 := by
        change parallelogramFunctional a b (monomialEvalZ2 {i, j}) = _
        rw [parallelogramFunctional_monomialPair hij]
      rw [h1, h2']
      have hiff : ({i, j} : Finset (Fin d)) = {a, b} ↔ (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
        constructor
        · intro heq
          have ha : a ∈ ({i, j} : Finset (Fin d)) := heq ▸ Finset.mem_insert_self a _
          have hb : b ∈ ({i, j} : Finset (Fin d)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hab
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · rfl
          · exact Finset.pair_comm _ _
      by_cases hc : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]
    · have hlt : S.card ≤ 1 := by omega
      have haff : monomialEvalZ2 S ∈ affineSubspace d := by
        rw [← polySubspace_one_eq_affineSubspace]; exact monomialEvalZ2_mem_polySubspace hlt
      rw [altMat_eq_zero_of_affine haff, Matrix.zero_apply]
      exact anfCoeffAt_eq_zero_of_mem_polySubspace (by rw [Finset.card_pair hab]; omega)
        (monomialEvalZ2_mem_polySubspace hlt)
  · simp [altMat_eq_zero_of_affine (Submodule.zero_mem _)]
  · intro u v _ _ hu hv; rw [map_add, altMat_add, Matrix.add_apply, hu, hv]
  · intro r u _ hu
    rw [map_smul, smul_eq_mul]
    have hsm : altMat (r • u) a b = r * altMat u a b := by
      change parallelogramFunctional a b (r • u) = _
      rw [map_smul, smul_eq_mul]; rfl
    rw [hsm, hu]

/-- Linear map `m ↦ quadFunOfMask d (qCombMask qms (natOfMask m))`. -/
def qCombLinMap {d r₁ : ℕ} (qms : Fin r₁ → ℕ) : (Fin r₁ → ZMod 2) →ₗ[ZMod 2] F2Fun d where
  toFun := fun m => quadFunOfMask d (qCombMask qms (natOfMask m))
  map_add' := fun m₁ m₂ => by
    rw [quadFunOfMask_qCombMask, quadFunOfMask_qCombMask, quadFunOfMask_qCombMask, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [Pi.add_apply, add_smul]
  map_smul' := fun c m => by
    dsimp only [RingHom.id_apply]
    rw [quadFunOfMask_qCombMask, quadFunOfMask_qCombMask, Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [Pi.smul_apply, smul_assoc]

/-! ## Section 2: Clean Tier-1 Exact Bitmask Machinery & Fast `sig4` Checker -/

/-- The 7 canonical 2-planes `(a₁, a₂)` in `Fin 8 \ {0}` (`1 ≤ a₁ < a₂ < a₁ ^^^ a₂ < 8`). -/
def canonPlanes8 : List (ℕ × ℕ) :=
  ((List.range 8).filter (· > 0)).flatMap fun a1 =>
    ((List.range 8).filter fun a2 => a1 < a2 && a2 < (a1 ^^^ a2)).map fun a2 => (a1, a2)

theorem exists_canonPlane8_of_indep (a b : Fin 8) (ha : a.val ≠ 0) (hb : b.val ≠ 0) (hab : a ≠ b) :
    ∃ p ∈ canonPlanes8,
      (p.1 = a.val ∨ p.1 = b.val ∨ p.1 = a.val ^^^ b.val) ∧
      (p.2 = a.val ∨ p.2 = b.val ∨ p.2 = a.val ^^^ b.val) ∧
      p.1 ≠ p.2 := by
  have hall : ∀ x y : Fin 8, x.val ≠ 0 → y.val ≠ 0 → x ≠ y →
      canonPlanes8.any (fun p =>
        (p.1 == x.val || p.1 == y.val || p.1 == (x.val ^^^ y.val)) &&
        (p.2 == x.val || p.2 == y.val || p.2 == (x.val ^^^ y.val)) &&
        (p.1 != p.2)) = true := by decide +kernel
  have h := hall a b ha hb hab
  rw [List.any_eq_true] at h
  obtain ⟨p, hp, hcond⟩ := h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hcond
  refine ⟨p, hp, ?_, ?_, hcond.2⟩
  · rcases hcond.1.1 with (h1 | h1) | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  · rcases hcond.1.2 with (h1 | h1) | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)

/-- Combine `a : ℕ` (bits `0..2`) with `e_masks : Fin 3 → ℕ` via XOR. -/
def cleanQstarMask (e_masks : Fin 3 → ℕ) (a : ℕ) : ℕ :=
  (if a.testBit 0 then e_masks 0 else 0) ^^^
  (if a.testBit 1 then e_masks 1 else 0) ^^^
  (if a.testBit 2 then e_masks 2 else 0)

/-- Combine `b : ℕ` (bits `0..s-1`) with `d_masks : Fin s → ℕ` via XOR. -/
def cleanDMask {s : ℕ} (d_masks : Fin s → ℕ) (b : ℕ) : ℕ :=
  (List.finRange s).foldl (fun acc k => if b.testBit k.val then acc ^^^ d_masks k else acc) 0

/-- Combine `u : ℕ` (bits `0..2` in `Q*`, bits `3..2+s` in `D`) into a mask in `Fin (2^r₁)`. -/
def cleanQtMask {s : ℕ} (e_masks : Fin 3 → ℕ) (d_masks : Fin s → ℕ) (u : ℕ) : ℕ :=
  cleanQstarMask e_masks u ^^^ cleanDMask d_masks (u >>> 3)

theorem cleanQstarMask_xor (e_masks : Fin 3 → ℕ) (a₁ a₂ : ℕ) :
    cleanQstarMask e_masks (a₁ ^^^ a₂) = cleanQstarMask e_masks a₁ ^^^ cleanQstarMask e_masks a₂ := by
  have hbit : ∀ (c1 c2 : Bool) (m : ℕ),
      (if xor c1 c2 then m else 0) = (if c1 then m else 0) ^^^ (if c2 then m else 0) := by
    intro c1 c2 m; cases c1 <;> cases c2 <;> simp
  unfold cleanQstarMask
  simp only [Nat.testBit_xor, hbit]
  apply Nat.eq_of_testBit_eq; intro t
  simp only [Nat.testBit_xor]
  cases (if a₁.testBit 0 then e_masks 0 else 0).testBit t <;>
    cases (if a₂.testBit 0 then e_masks 0 else 0).testBit t <;>
    cases (if a₁.testBit 1 then e_masks 1 else 0).testBit t <;>
    cases (if a₂.testBit 1 then e_masks 1 else 0).testBit t <;>
    cases (if a₁.testBit 2 then e_masks 2 else 0).testBit t <;>
    cases (if a₂.testBit 2 then e_masks 2 else 0).testBit t <;> decide

private theorem xor_ite_step (b1 b2 : Bool) (i1 i2 m : ℕ) :
    (if xor b1 b2 then (i1 ^^^ i2) ^^^ m else i1 ^^^ i2) =
    (if b1 then i1 ^^^ m else i1) ^^^ (if b2 then i2 ^^^ m else i2) := by
  apply Nat.eq_of_testBit_eq; intro t
  cases b1 <;> cases b2 <;> simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, Nat.testBit_xor]
  all_goals (cases i1.testBit t <;> cases i2.testBit t <;> cases m.testBit t <;> rfl)

theorem cleanDMask_xor {s : ℕ} (d_masks : Fin s → ℕ) (b₁ b₂ : ℕ) :
    cleanDMask d_masks (b₁ ^^^ b₂) = cleanDMask d_masks b₁ ^^^ cleanDMask d_masks b₂ := by
  unfold cleanDMask
  have hfold : ∀ (l : List (Fin s)) (i1 i2 : ℕ),
      l.foldl (fun acc k => if (b₁ ^^^ b₂).testBit k.val then acc ^^^ d_masks k else acc) (i1 ^^^ i2) =
      l.foldl (fun acc k => if b₁.testBit k.val then acc ^^^ d_masks k else acc) i1 ^^^
      l.foldl (fun acc k => if b₂.testBit k.val then acc ^^^ d_masks k else acc) i2 := by
    intro l; induction l with
    | nil => intro i1 i2; rfl
    | cons k ks ih =>
        intro i1 i2
        rw [List.foldl_cons, List.foldl_cons, List.foldl_cons]
        have hstep :
            (if (b₁ ^^^ b₂).testBit k.val then (i1 ^^^ i2) ^^^ d_masks k else i1 ^^^ i2) =
            (if b₁.testBit k.val then i1 ^^^ d_masks k else i1) ^^^
            (if b₂.testBit k.val then i2 ^^^ d_masks k else i2) := by
          rw [Nat.testBit_xor]; exact xor_ite_step _ _ _ _ _
        rw [hstep]; exact ih _ _
  simpa using hfold (List.finRange s) 0 0

theorem cleanQtMask_xor {s : ℕ} (e_masks : Fin 3 → ℕ) (d_masks : Fin s → ℕ) (u₁ u₂ : ℕ) :
    cleanQtMask e_masks d_masks (u₁ ^^^ u₂) =
      cleanQtMask e_masks d_masks u₁ ^^^ cleanQtMask e_masks d_masks u₂ := by
  unfold cleanQtMask
  have hsh : (u₁ ^^^ u₂) >>> 3 = (u₁ >>> 3) ^^^ (u₂ >>> 3) := by
    apply Nat.eq_of_testBit_eq; intro t; simp [Nat.testBit_shiftRight, Nat.testBit_xor]
  rw [cleanQstarMask_xor, hsh, cleanDMask_xor]
  apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]
  cases (cleanQstarMask e_masks u₁).testBit t <;>
    cases (cleanQstarMask e_masks u₂).testBit t <;>
    cases (cleanDMask d_masks (u₁ >>> 3)).testBit t <;>
    cases (cleanDMask d_masks (u₂ >>> 3)).testBit t <;> decide

theorem cleanQtMask_zero {s : ℕ} (e_masks : Fin 3 → ℕ) (d_masks : Fin s → ℕ) :
    cleanQtMask e_masks d_masks 0 = 0 := by
  unfold cleanQtMask cleanQstarMask cleanDMask
  have hfold : ∀ l : List (Fin s),
      l.foldl (fun acc k => if (0 : ℕ).testBit k.val then acc ^^^ d_masks k else acc) 0 = 0 := by
    intro l; induction l with | nil => rfl | cons k ks ih => simp
  simp

/-- Bitmask of `deg4Bit` evaluations of two pure-quadratic masks `(qm₁, qm₂)` over `quadsL`. -/
def sig4Masks (d : ℕ) (quadsL : List (Fin d × Fin d × Fin d × Fin d)) (qm₁ qm₂ : ℕ) : ℕ :=
  (quadsL.zipIdx 0).foldl (fun acc ⟨⟨a, b, c, e⟩, idx⟩ =>
    if deg4Bit d qm₁ qm₂ a b c e then acc ^^^ (1 <<< idx) else acc) 0

private theorem bool_xor_and_right (x y z : Bool) : ((x ^^ y) && z) = ((x && z) ^^ (y && z)) := by
  cases x <;> cases y <;> cases z <;> rfl

private theorem bool_xor6_split_r (a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2 : Bool) :
    (((a1 ^^ a2) ^^ (b1 ^^ b2)) ^^ ((c1 ^^ c2) ^^ ((d1 ^^ d2) ^^ ((e1 ^^ e2) ^^ (f1 ^^ f2))))) =
    (((a1 ^^ b1) ^^ (c1 ^^ (d1 ^^ (e1 ^^ f1)))) ^^ ((a2 ^^ b2) ^^ (c2 ^^ (d2 ^^ (e2 ^^ f2))))) := by
  have h2 : ∀ x1 x2 y1 y2 : Bool, (((x1 ^^ x2) ^^ (y1 ^^ y2)) = ((x1 ^^ y1) ^^ (x2 ^^ y2))) := by
    intro x1 x2 y1 y2; cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
  rw [h2 e1 e2 f1 f2,
      h2 d1 d2 (e1 ^^ f1) (e2 ^^ f2),
      h2 c1 c2 (d1 ^^ (e1 ^^ f1)) (d2 ^^ (e2 ^^ f2)),
      h2 a1 a2 b1 b2,
      h2 (a1 ^^ b1) (a2 ^^ b2) (c1 ^^ (d1 ^^ (e1 ^^ f1))) (c2 ^^ (d2 ^^ (e2 ^^ f2)))]

theorem deg4Bit_xor_left (d q₁ q₂ q₃ : ℕ) (a b c e : Fin d) :
    deg4Bit d (q₁ ^^^ q₂) q₃ a b c e = xor (deg4Bit d q₁ q₃ a b c e) (deg4Bit d q₂ q₃ a b c e) := by
  unfold deg4Bit
  simp only [quadBit_xor, bool_xor_and_right]
  exact bool_xor6_split_r _ _ _ _ _ _ _ _ _ _ _ _

theorem deg4Bit_symm (d q₁ q₂ : ℕ) (a b c e : Fin d) :
    deg4Bit d q₁ q₂ a b c e = deg4Bit d q₂ q₁ a b c e := by
  unfold deg4Bit
  have h6 : ∀ x1 x2 x3 y1 y2 y3 : Bool,
      (x1 ^^ x2 ^^ (x3 ^^ (y1 ^^ (y2 ^^ y3)))) = (y1 ^^ y2 ^^ (y3 ^^ (x1 ^^ (x2 ^^ x3)))) := by
    intro x1 x2 x3 y1 y2 y3
    cases x1 <;> cases x2 <;> cases x3 <;> cases y1 <;> cases y2 <;> cases y3 <;> rfl
  rw [h6]
  simp only [Bool.and_comm]

theorem deg4Bit_self (d q : ℕ) (a b c e : Fin d) :
    deg4Bit d q q a b c e = false := by
  unfold deg4Bit
  cases quadBit d q a b <;> cases quadBit d q c e <;>
  cases quadBit d q a c <;> cases quadBit d q b e <;>
  cases quadBit d q a e <;> cases quadBit d q b c <;> rfl

theorem deg4Bit_zero_left (d q : ℕ) (a b c e : Fin d) :
    deg4Bit d 0 q a b c e = false := by
  unfold deg4Bit; simp [quadBit_zero]

theorem sig4Masks_xor_left (d : ℕ) (quadsL : List (Fin d × Fin d × Fin d × Fin d)) (q₁ q₂ q₃ : ℕ) :
    sig4Masks d quadsL (q₁ ^^^ q₂) q₃ = sig4Masks d quadsL q₁ q₃ ^^^ sig4Masks d quadsL q₂ q₃ := by
  unfold sig4Masks
  have hfold : ∀ (l : List ((Fin d × Fin d × Fin d × Fin d) × ℕ)) (i1 i2 : ℕ),
      l.foldl (fun acc ⟨⟨a, b, c, e⟩, idx⟩ =>
        if deg4Bit d (q₁ ^^^ q₂) q₃ a b c e then acc ^^^ (1 <<< idx) else acc) (i1 ^^^ i2) =
      l.foldl (fun acc ⟨⟨a, b, c, e⟩, idx⟩ =>
        if deg4Bit d q₁ q₃ a b c e then acc ^^^ (1 <<< idx) else acc) i1 ^^^
      l.foldl (fun acc ⟨⟨a, b, c, e⟩, idx⟩ =>
        if deg4Bit d q₂ q₃ a b c e then acc ^^^ (1 <<< idx) else acc) i2 := by
    intro l; induction l with
    | nil => intro i1 i2; rfl
    | cons p ps ih =>
        rcases p with ⟨⟨a, b, c, e⟩, idx⟩
        intro i1 i2
        rw [List.foldl_cons, List.foldl_cons, List.foldl_cons]
        dsimp only
        have hstep :
            (if deg4Bit d (q₁ ^^^ q₂) q₃ a b c e then
              (i1 ^^^ i2) ^^^ (1 <<< idx) else i1 ^^^ i2) =
            (if deg4Bit d q₁ q₃ a b c e then i1 ^^^ (1 <<< idx) else i1) ^^^
            (if deg4Bit d q₂ q₃ a b c e then i2 ^^^ (1 <<< idx) else i2) := by
          rw [deg4Bit_xor_left]; exact xor_ite_step _ _ _ _ _
        rw [hstep]; exact ih _ _
  simpa using hfold (quadsL.zipIdx 0) 0 0

theorem sig4Masks_symm (d : ℕ) (quadsL : List (Fin d × Fin d × Fin d × Fin d)) (q₁ q₂ : ℕ) :
    sig4Masks d quadsL q₁ q₂ = sig4Masks d quadsL q₂ q₁ := by
  unfold sig4Masks; congr 1; funext acc p; rcases p with ⟨⟨a, b, c, e⟩, idx⟩; dsimp only; rw [deg4Bit_symm]

theorem sig4Masks_xor_right (d : ℕ) (quadsL : List (Fin d × Fin d × Fin d × Fin d)) (q₁ q₂ q₃ : ℕ) :
    sig4Masks d quadsL q₁ (q₂ ^^^ q₃) = sig4Masks d quadsL q₁ q₂ ^^^ sig4Masks d quadsL q₁ q₃ := by
  rw [sig4Masks_symm, sig4Masks_xor_left, sig4Masks_symm _ _ q₂, sig4Masks_symm _ _ q₃]

theorem sig4Masks_self (d : ℕ) (quadsL : List (Fin d × Fin d × Fin d × Fin d)) (q : ℕ) :
    sig4Masks d quadsL q q = 0 := by
  unfold sig4Masks
  have hfold : ∀ l : List ((Fin d × Fin d × Fin d × Fin d) × ℕ),
      l.foldl (fun acc ⟨⟨a, b, c, e⟩, idx⟩ =>
        if deg4Bit d q q a b c e then acc ^^^ (1 <<< idx) else acc) 0 = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons p ps ih => rcases p with ⟨⟨a, b, c, e⟩, idx⟩; simp [List.foldl_cons, deg4Bit_self]
  exact hfold _

theorem sig4Masks_zero_left (d : ℕ) (quadsL : List (Fin d × Fin d × Fin d × Fin d)) (q : ℕ) :
    sig4Masks d quadsL 0 q = 0 := by
  unfold sig4Masks
  have hfold : ∀ l : List ((Fin d × Fin d × Fin d × Fin d) × ℕ),
      l.foldl (fun acc ⟨⟨a, b, c, e⟩, idx⟩ =>
        if deg4Bit d 0 q a b c e then acc ^^^ (1 <<< idx) else acc) 0 = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons p ps ih => rcases p with ⟨⟨a, b, c, e⟩, idx⟩; simp [List.foldl_cons, deg4Bit_zero_left]
  exact hfold _

theorem sig4Masks_zero_right (d : ℕ) (quadsL : List (Fin d × Fin d × Fin d × Fin d)) (q : ℕ) :
    sig4Masks d quadsL q 0 = 0 := by
  rw [sig4Masks_symm, sig4Masks_zero_left]

/-- Basis pure-quadratic masks of `Q_trap = span{e_0, e_1, e_2, d_0, ..., d_{s-1}}`. -/
def cleanBasisQ {r₁ s : ℕ} (qms : Fin r₁ → ℕ) (e_masks : Fin 3 → ℕ) (d_masks : Fin s → ℕ)
    (b : ℕ) : ℕ :=
  if h : b < 3 then qCombMask qms (e_masks ⟨b, h⟩)
  else if h2 : b - 3 < s then qCombMask qms (d_masks ⟨b - 3, h2⟩)
  else 0

theorem qCombMask_cleanQtMask_eq_fold {r₁ s : ℕ} (qms : Fin r₁ → ℕ)
    (e_masks : Fin 3 → ℕ) (d_masks : Fin s → ℕ) (u : ℕ) (hu : u < 2 ^ (3 + s)) :
    qCombMask qms (cleanQtMask e_masks d_masks u) =
      (List.range (3 + s)).foldl
        (fun acc b => if u.testBit b then acc ^^^ cleanBasisQ qms e_masks d_masks b else acc) 0 := by
  have hpow : ∀ k : ℕ, k ≤ 3 + s →
      (List.range k).foldl
        (fun acc b => if u.testBit b then acc ^^^ cleanBasisQ qms e_masks d_masks b else acc) 0 =
      qCombMask qms (cleanQtMask e_masks d_masks (u % 2 ^ k)) := by
    intro k; induction k with
    | zero => intro _; simp [Nat.mod_one, cleanQtMask_zero, qCombMask_zero]
    | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
        have hmod : u % 2 ^ (k + 1) = (u % 2 ^ k) ^^^ (if u.testBit k then 1 <<< k else 0) := by
          apply Nat.eq_of_testBit_eq; intro t
          simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor]
          by_cases hlt : t < k
          · have hlt1 : t < k + 1 := by omega
            have hne : k ≠ t := by omega
            cases u.testBit k <;> simp [hlt, hlt1, Nat.one_shiftLeft, hne]
          · by_cases heq : t = k
            · subst heq
              have hlt1 : t < t + 1 := by omega
              cases h : u.testBit t <;> simp [hlt1, Nat.one_shiftLeft]
            · have hge1 : ¬ t < k + 1 := by omega
              have hne : k ≠ t := by omega
              cases u.testBit k <;> simp [hlt, hge1, Nat.one_shiftLeft, hne]
        rw [hmod, cleanQtMask_xor, qCombMask_xor]
        cases hb : u.testBit k
        · simp [cleanQtMask_zero, qCombMask_zero]
        · simp only [↓reduceIte]; congr 1
          unfold cleanBasisQ cleanQtMask cleanQstarMask cleanDMask
          by_cases hk3 : k < 3
          · have hsh0 : (1 <<< k) >>> 3 = 0 := by
              rw [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow]
              exact Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) hk3)
            have hfold0 : ∀ l : List (Fin s),
                l.foldl (fun acc j => if (0 : ℕ).testBit j.val then acc ^^^ d_masks j else acc) 0 = 0 := by
              intro l; induction l with | nil => rfl | cons _ _ ih0 => simp
            rw [hsh0, hfold0, Nat.xor_zero]
            simp only [hk3, ↓reduceDIte, Nat.one_shiftLeft, Nat.testBit_two_pow]
            interval_cases k <;> simp
          · have hk2 : k - 3 < s := by omega
            simp only [hk3, ↓reduceDIte, hk2]
            have hb0 : (1 <<< k).testBit 0 = false := by
              rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
            have hb1 : (1 <<< k).testBit 1 = false := by
              rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
            have hb2 : (1 <<< k).testBit 2 = false := by
              rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
            rw [hb0, hb1, hb2]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero, Nat.zero_xor]
            have hsh : (1 <<< k) >>> 3 = 1 <<< (k - 3) := by
              apply Nat.eq_of_testBit_eq; intro t
              simp only [Nat.testBit_shiftRight, Nat.one_shiftLeft, Nat.testBit_two_pow]
              exact decide_eq_decide.mpr (by omega)
            rw [hsh]
            have hfold_single : ∀ (l : List (Fin s)) (init : ℕ), l.Nodup →
                l.foldl (fun acc j => if (1 <<< (k - 3)).testBit j.val then acc ^^^ d_masks j else acc) init =
                if (⟨k - 3, hk2⟩ : Fin s) ∈ l then init ^^^ d_masks ⟨k - 3, hk2⟩ else init := by
              intro l; induction l with
              | nil => intro init _; simp
              | cons j js ihs =>
                  intro init hnd
                  rw [List.nodup_cons] at hnd
                  rw [List.foldl_cons, ihs _ hnd.2]
                  by_cases hj : j = ⟨k - 3, hk2⟩
                  · subst hj
                    have hbt : (1 <<< (k - 3)).testBit (k - 3) = true := by
                      rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; simp
                    simp [hbt, hnd.1]
                  · have hbf : (1 <<< (k - 3)).testBit j.val = false := by
                      rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
                      exact decide_eq_false (fun he => hj (Fin.ext he.symm))
                    simp [hbf, Ne.symm hj]
            rw [hfold_single (List.finRange s) 0 (List.nodup_finRange s)]
            simp [List.mem_finRange]
  have h := hpow (3 + s) le_rfl
  rw [Nat.mod_eq_of_lt hu] at h
  exact h.symm

/-- Predicate checking if canonical 2-plane `(i1, i2)` in `Fin (2^(3+s))` spans `{e_p, d_p}` (`p < 3`). -/
def isCleanZeroPlane (i1 i2 : ℕ) : Bool :=
  (let m0 := (1 <<< 0) ||| (1 <<< 3); (i1 &&& m0 == i1) && (i2 &&& m0 == i2)) ||
  (let m1 := (1 <<< 1) ||| (1 <<< 4); (i1 &&& m1 == i1) && (i2 &&& m1 == i2)) ||
  (let m2 := (1 <<< 2) ||| (1 <<< 5); (i1 &&& m2 == i1) && (i2 &&& m2 == i2))

/-- Predicate checking if canonical 2-plane `(i1, i2)` in `Fin (2^(3+s))` matches 2-plane `(a1, a2)` in `Q*`. -/
def isCleanMatchedPlane (a1 a2 i1 i2 : ℕ) : Bool :=
  (i1 == a1 && i2 == a2) ||
  (let a3 := a1 ^^^ a2
   [0, 1, 2].any fun p =>
     let ep := 1 <<< p
     let dp := 1 <<< (3 + p)
     ((a1 == ep) &&
        (let r := a2 ^^^ dp
         ((i1 == ep || i1 == r || i1 == (ep ^^^ r)) && (i2 == ep || i2 == r || i2 == (ep ^^^ r))))) ||
     ((a2 == ep) &&
        (let r := a1 ^^^ dp
         ((i1 == ep || i1 == r || i1 == (ep ^^^ r)) && (i2 == ep || i2 == r || i2 == (ep ^^^ r))))) ||
     ((a3 == ep) &&
        (let r := a1 ^^^ dp
         ((i1 == ep || i1 == r || i1 == (ep ^^^ r)) && (i2 == ep || i2 == r || i2 == (ep ^^^ r))))))

/-- Fast incremental binary-tree DFS over `i2 ∈ [curI, curI + 2^k)` with lower cutoff `i1`.
Maintains `curSig` using ONE single XOR per tree node! -/
def dfsInner (i1 : ℕ) (rowSig : ℕ → ℕ) (P : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, curI, curSig =>
      if i1 < curI && curI < (i1 ^^^ curI) then P curI curSig else true
  | k + 1, curI, curSig =>
      if curI + (1 <<< (k + 1)) ≤ i1 + 1 then true
      else
        dfsInner i1 rowSig P k curI curSig &&
        dfsInner i1 rowSig P k (curI + (1 <<< k)) (curSig ^^^ rowSig k)

private theorem foldl_xor_init (f : ℕ → ℕ) (off : ℕ) :
    ∀ (l : List ℕ) (c₁ c₂ : ℕ),
      l.foldl (fun acc b => if off.testBit b then acc ^^^ f b else acc) (c₁ ^^^ c₂) =
      c₁ ^^^ l.foldl (fun acc b => if off.testBit b then acc ^^^ f b else acc) c₂ := by
  intro l; induction l with
  | nil => intro c₁ c₂; rfl
  | cons b bs ih =>
      intro c₁ c₂
      simp only [List.foldl_cons]
      cases off.testBit b
      · exact ih c₁ c₂
      · simp only [↓reduceIte, Nat.xor_assoc]; exact ih c₁ (c₂ ^^^ f b)

theorem dfsInner_sound (i1 : ℕ) (rowSig : ℕ → ℕ) (P : ℕ → ℕ → Bool) :
    ∀ (k curI curSig : ℕ),
      dfsInner i1 rowSig P k curI curSig = true →
      ∀ (off : ℕ), off < 2 ^ k →
        i1 < curI + off → curI + off < (i1 ^^^ (curI + off)) →
        P (curI + off)
          ((List.range k).foldl (fun acc b => if off.testBit b then acc ^^^ rowSig b else acc) curSig) = true := by
  intro k; induction k with
  | zero =>
      intro curI curSig h off hlt h1 h2
      have h0 : off = 0 := by omega
      subst h0
      simp only [Nat.add_zero] at h1 h2 ⊢
      simp only [dfsInner, decide_eq_true h1, decide_eq_true h2,
        Bool.and_self, ↓reduceIte] at h
      exact h
  | succ k ih =>
      intro curI curSig h off hlt h1 h2
      unfold dfsInner at h
      have hnot_cut : ¬ curI + (1 <<< (k + 1)) ≤ i1 + 1 := by
        rw [Nat.one_shiftLeft]; omega
      simp only [hnot_cut, ↓reduceIte, Bool.and_eq_true] at h
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hlo : off < 2 ^ k
      · have hbk : off.testBit k = false := Nat.testBit_lt_two_pow hlo
        simp only [hbk, Bool.false_eq_true, ↓reduceIte]
        exact ih curI curSig h.1 off hlo h1 h2
      · have hge : 2 ^ k ≤ off := by omega
        set r := off - 2 ^ k
        have hr_lt : r < 2 ^ k := by
          have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
          omega
        have hoff_eq : off = r + 2 ^ k := by omega
        have hbk : off.testBit k = true := by
          rw [hoff_eq, Nat.testBit, Nat.shiftRight_eq_div_pow,
              Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hr_lt]
          simp
        have hbits_r : ∀ b ∈ List.range k, off.testBit b = r.testBit b := by
          intro b hb
          rw [List.mem_range] at hb
          rw [hoff_eq, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
          have hdvd : 2 ^ b ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
          rcases hdvd with ⟨q, hq⟩
          have hq_even : q % 2 = 0 := by
            have h2k : 2 ^ k = 2 ^ b * (2 * 2 ^ (k - b - 1)) := by
              rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
            have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
            have hqe : q = 2 * 2 ^ (k - b - 1) := Nat.eq_of_mul_eq_mul_left hpos (hq.symm.trans h2k)
            omega
          rw [hq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos b)]
          simp [Nat.add_mod, hq_even]
        have hfold_eq :
            (List.range k).foldl (fun acc b => if off.testBit b then acc ^^^ rowSig b else acc) curSig =
            (List.range k).foldl (fun acc b => if r.testBit b then acc ^^^ rowSig b else acc) curSig := by
          have hgen : ∀ (l : List ℕ) (init : ℕ), (∀ b ∈ l, off.testBit b = r.testBit b) →
              l.foldl (fun acc b => if off.testBit b then acc ^^^ rowSig b else acc) init =
              l.foldl (fun acc b => if r.testBit b then acc ^^^ rowSig b else acc) init := by
            intro l; induction l with
            | nil => intro _ _; rfl
            | cons b bs ihg =>
                intro init hb
                simp only [List.foldl_cons, hb b (List.mem_cons_self ..)]
                exact ihg _ (fun x hx => hb x (List.mem_cons_of_mem _ hx))
          exact hgen _ _ hbits_r
        have hcur_eq : curI + (1 <<< k) + r = curI + off := by
          rw [Nat.one_shiftLeft]; omega
        have hres := ih (curI + (1 <<< k)) (curSig ^^^ rowSig k) h.2 r hr_lt
          (hcur_eq.symm ▸ h1) (hcur_eq.symm ▸ h2)
        rw [hcur_eq] at hres
        rw [hfold_eq, hbk]; simp only [↓reduceIte]
        have hcomm :
            (List.range k).foldl (fun acc b => if r.testBit b then acc ^^^ rowSig b else acc) curSig ^^^ rowSig k =
            (List.range k).foldl (fun acc b => if r.testBit b then acc ^^^ rowSig b else acc) (curSig ^^^ rowSig k) := by
          rw [Nat.xor_comm curSig (rowSig k), foldl_xor_init, Nat.xor_comm]
        rw [hcomm]
        exact hres

/-- Check the full Clean Tier-1 `sig4` classification on `Gr₂(Q_trap)` using incremental DFS! -/
def checkCleanSig4 {d r₁ s : ℕ} (qms : Fin r₁ → ℕ)
    (e_masks : Fin 3 → ℕ) (d_masks : Fin s → ℕ)
    (quadsL : List (Fin d × Fin d × Fin d × Fin d)) : Bool :=
  let n := 3 + s
  let bq : Fin n → ℕ := fun b => cleanBasisQ qms e_masks d_masks b.val
  let tab : Array (Array ℕ) :=
    Array.ofFn fun i : Fin n =>
      Array.ofFn fun j : Fin n => sig4Masks d quadsL (bq i) (bq j)
  let getTab (i j : ℕ) : ℕ := (tab.getD i #[]).getD j 0
  let pASigs : List (ℕ × ℕ × ℕ) :=
    canonPlanes8.map fun ⟨a1, a2⟩ =>
      (a1, a2, sig4Masks d quadsL
        (qCombMask qms (cleanQstarMask e_masks a1))
        (qCombMask qms (cleanQstarMask e_masks a2)))
  let allD4Nonzero : Bool := pASigs.all (fun ⟨_, _, s⟩ => s != 0)
  allD4Nonzero &&
  (List.range (2 ^ n)).all fun i1 =>
    if i1 == 0 then true
    else
      let rowArr : Array ℕ := Array.ofFn fun j : Fin n =>
        (List.range n).foldl (fun acc b => if i1.testBit b then acc ^^^ getTab b j.val else acc) 0
      let rowSig (j : ℕ) : ℕ := rowArr.getD j 0
      dfsInner i1 rowSig (fun i2 sig =>
        (if sig == 0 then isCleanZeroPlane i1 i2 else true) &&
        pASigs.all (fun ⟨a1, a2, sA⟩ => if sig == sA then isCleanMatchedPlane a1 a2 i1 i2 else true))
        n 0 0

private theorem sig4Masks_eq_foldl {d r₁ s : ℕ} (qms : Fin r₁ → ℕ)
    (e_masks : Fin 3 → ℕ) (d_masks : Fin s → ℕ)
    (quadsL : List (Fin d × Fin d × Fin d × Fin d))
    (u v : ℕ) (hu : u < 2 ^ (3 + s)) (hv : v < 2 ^ (3 + s)) :
    sig4Masks d quadsL
      (qCombMask qms (cleanQtMask e_masks d_masks u))
      (qCombMask qms (cleanQtMask e_masks d_masks v)) =
    (List.range (3 + s)).foldl (fun acc b2 =>
      if v.testBit b2 then
        acc ^^^ (List.range (3 + s)).foldl (fun acc1 b1 =>
          if u.testBit b1 then
            acc1 ^^^ sig4Masks d quadsL (cleanBasisQ qms e_masks d_masks b1)
              (cleanBasisQ qms e_masks d_masks b2)
          else acc1) 0
      else acc) 0 := by
  rw [qCombMask_cleanQtMask_eq_fold qms e_masks d_masks u hu,
      qCombMask_cleanQtMask_eq_fold qms e_masks d_masks v hv]
  have hright : ∀ (qL : ℕ) (l : List ℕ) (init : ℕ),
      sig4Masks d quadsL qL
        (l.foldl (fun acc b => if v.testBit b then acc ^^^ cleanBasisQ qms e_masks d_masks b else acc) init) =
      l.foldl (fun acc b => if v.testBit b then
        acc ^^^ sig4Masks d quadsL qL (cleanBasisQ qms e_masks d_masks b) else acc)
        (sig4Masks d quadsL qL init) := by
    intro qL l; induction l with
    | nil => intro init; rfl
    | cons b bs ih =>
        intro init; simp only [List.foldl_cons]
        cases v.testBit b
        · exact ih init
        · simp only [↓reduceIte, ih, sig4Masks_xor_right]
  have hleft : ∀ (qR : ℕ) (l : List ℕ) (init : ℕ),
      sig4Masks d quadsL
        (l.foldl (fun acc b => if u.testBit b then acc ^^^ cleanBasisQ qms e_masks d_masks b else acc) init) qR =
      l.foldl (fun acc b => if u.testBit b then
        acc ^^^ sig4Masks d quadsL (cleanBasisQ qms e_masks d_masks b) qR else acc)
        (sig4Masks d quadsL init qR) := by
    intro qR l; induction l with
    | nil => intro init; rfl
    | cons b bs ih =>
        intro init; simp only [List.foldl_cons]
        cases u.testBit b
        · exact ih init
        · simp only [↓reduceIte, ih, sig4Masks_xor_left]
  rw [hright, sig4Masks_zero_right]
  congr 1; funext acc b2
  cases v.testBit b2
  · rfl
  · simp only [↓reduceIte, hleft, sig4Masks_zero_left]

theorem checkCleanSig4_sound {d r₁ s : ℕ} {qms : Fin r₁ → ℕ}
    {e_masks : Fin 3 → ℕ} {d_masks : Fin s → ℕ}
    {quadsL : List (Fin d × Fin d × Fin d × Fin d)}
    (hchk : checkCleanSig4 qms e_masks d_masks quadsL = true) :
    (∀ p ∈ canonPlanes8,
      sig4Masks d quadsL (qCombMask qms (cleanQstarMask e_masks p.1))
        (qCombMask qms (cleanQstarMask e_masks p.2)) ≠ 0) ∧
    (∀ i1 i2 : ℕ, 0 < i1 → i1 < i2 → i2 < 2 ^ (3 + s) → i2 < (i1 ^^^ i2) →
      let sig := sig4Masks d quadsL
        (qCombMask qms (cleanQtMask e_masks d_masks i1))
        (qCombMask qms (cleanQtMask e_masks d_masks i2))
      (sig = 0 → isCleanZeroPlane i1 i2 = true) ∧
      (∀ p ∈ canonPlanes8,
        sig = sig4Masks d quadsL (qCombMask qms (cleanQstarMask e_masks p.1))
          (qCombMask qms (cleanQstarMask e_masks p.2)) →
        isCleanMatchedPlane p.1 p.2 i1 i2 = true)) := by
  unfold checkCleanSig4 at hchk
  rw [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hnz, hall⟩
  constructor
  · intro p hp
    have h1 := List.all_eq_true.mp hnz _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    exact bne_iff_ne.mp h1
  · intro i1 i2 hi1_pos h12 hi2_lt hcan
    have hi1_lt : i1 < 2 ^ (3 + s) := lt_trans h12 hi2_lt
    have h1 := List.all_eq_true.mp hall i1 (List.mem_range.mpr hi1_lt)
    have hne0 : (i1 == 0) = false := beq_false_of_ne (by omega)
    simp only [hne0, Bool.false_eq_true, ↓reduceIte] at h1
    have hres := dfsInner_sound i1 _ _ (3 + s) 0 0 h1 i2 hi2_lt (by omega) (by simpa using hcan)
    simp only [Nat.zero_add] at hres
    -- Identify the folded signature with `sig4Masks d quadsL (Q(i1)) (Q(i2))`!
    have hgetD : ∀ {α : Type} {n : ℕ} (f : Fin n → α) (dflt : α) {j : ℕ} (hj : j < n),
        (Array.ofFn f).getD j dflt = f ⟨j, hj⟩ := by
      intro α n f dflt j hj; simp [Array.getD, hj]
    let tab : Array (Array ℕ) :=
      Array.ofFn fun i : Fin (3 + s) =>
        Array.ofFn fun j : Fin (3 + s) =>
          sig4Masks d quadsL (cleanBasisQ qms e_masks d_masks i.val)
            (cleanBasisQ qms e_masks d_masks j.val)
    let rowArr : Array ℕ := Array.ofFn fun j : Fin (3 + s) =>
      (List.range (3 + s)).foldl (fun acc b =>
        if i1.testBit b then acc ^^^ (tab.getD b #[]).getD j.val 0 else acc) 0
    have hsig_eq :
        (List.range (3 + s)).foldl (fun acc b =>
          if i2.testBit b then acc ^^^ rowArr.getD b 0 else acc) 0 =
        sig4Masks d quadsL (qCombMask qms (cleanQtMask e_masks d_masks i1))
          (qCombMask qms (cleanQtMask e_masks d_masks i2)) := by
      rw [sig4Masks_eq_foldl qms e_masks d_masks quadsL i1 i2 hi1_lt hi2_lt]
      have hfold_congr : ∀ (l : List ℕ) (init : ℕ), (∀ b ∈ l, b < 3 + s) →
          l.foldl (fun acc b => if i2.testBit b then acc ^^^ rowArr.getD b 0 else acc) init =
          l.foldl (fun acc b2 =>
            if i2.testBit b2 then
              acc ^^^ (List.range (3 + s)).foldl (fun acc1 b1 =>
                if i1.testBit b1 then
                  acc1 ^^^ sig4Masks d quadsL (cleanBasisQ qms e_masks d_masks b1)
                    (cleanBasisQ qms e_masks d_masks b2)
                else acc1) 0
            else acc) init := by
        intro l; induction l with
        | nil => intro _ _; rfl
        | cons b bs ihl =>
            intro init hb
            rw [List.foldl_cons, List.foldl_cons]
            have hblt : b < 3 + s := hb b (List.mem_cons_self ..)
            have hinner : rowArr.getD b 0 =
                (List.range (3 + s)).foldl (fun acc1 b1 =>
                  if i1.testBit b1 then
                    acc1 ^^^ sig4Masks d quadsL (cleanBasisQ qms e_masks d_masks b1)
                      (cleanBasisQ qms e_masks d_masks b)
                  else acc1) 0 := by
              dsimp only [rowArr]; rw [hgetD _ _ hblt]
              have hfin : ∀ (l1 : List ℕ) (a0 : ℕ), (∀ b1 ∈ l1, b1 < 3 + s) →
                  l1.foldl (fun acc1 b1 =>
                    if i1.testBit b1 then acc1 ^^^ (tab.getD b1 #[]).getD b 0 else acc1) a0 =
                  l1.foldl (fun acc1 b1 =>
                    if i1.testBit b1 then
                      acc1 ^^^ sig4Masks d quadsL (cleanBasisQ qms e_masks d_masks b1)
                        (cleanBasisQ qms e_masks d_masks b)
                    else acc1) a0 := by
                intro l1; induction l1 with
                | nil => intro _ _; rfl
                | cons b1 bs1 ih1 =>
                    intro a0 hb1
                    have hb1lt : b1 < 3 + s := hb1 b1 (List.mem_cons_self ..)
                    rw [List.foldl_cons, List.foldl_cons]
                    have htab_eq : (tab.getD b1 #[]).getD b 0 =
                        sig4Masks d quadsL (cleanBasisQ qms e_masks d_masks b1)
                          (cleanBasisQ qms e_masks d_masks b) := by
                      dsimp only [tab]; rw [hgetD _ _ hb1lt, hgetD _ _ hblt]
                    rw [htab_eq]
                    exact ih1 _ (fun x hx => hb1 x (List.mem_cons_of_mem _ hx))
              exact hfin _ 0 (fun x hx => List.mem_range.mp hx)
            rw [hinner]
            exact ihl _ (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      exact hfold_congr _ 0 (fun x hx => List.mem_range.mp hx)
    rw [hsig_eq] at hres
    rw [Bool.and_eq_true] at hres
    constructor
    · intro h0; simpa [h0] using hres.1
    · intro p hp heq
      have h2 := List.all_eq_true.mp hres.2 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      simpa [heq] using h2

/-! ## Section 3: Clean Tier-1 Degree-3 Syzygy Checker (O(1) Row Builder) -/

/-- Fast O(1) `4 * d`-bit row mask of the deg-3 equation
`∑_{r<3} L_r * Q(e_r) + L_3 * Q(dm) = 0` at triple `(a, b, c)`. -/
def deg3CleanRow (d q0 q1 q2 qd : ℕ) (t : Fin d × Fin d × Fin d) : ℕ :=
  let a := t.1; let b := t.2.1; let c := t.2.2
  let addBlock (base q acc : ℕ) : ℕ :=
    let acc1 := if quadBit d q b c then acc ^^^ (1 <<< (base + a.val)) else acc
    let acc2 := if quadBit d q a c then acc1 ^^^ (1 <<< (base + b.val)) else acc1
    if quadBit d q a b then acc2 ^^^ (1 <<< (base + c.val)) else acc2
  addBlock (3 * d) qd (addBlock (2 * d) q2 (addBlock d q1 (addBlock 0 q0 0)))

private theorem deg3CleanRow_dot_eq {d q0 q1 q2 qd : ℕ}
    (t : Fin d × Fin d × Fin d) (_hab : t.1 ≠ t.2.1) (_hac : t.1 ≠ t.2.2) (_hbc : t.2.1 ≠ t.2.2)
    (L0 L1 L2 L3 : Fin d → ZMod 2) :
    let V : Fin (4 * d) → ZMod 2 := fun j =>
      if h0 : j.val < d then L0 ⟨j.val, h0⟩
      else if h1 : j.val < 2 * d then L1 ⟨j.val - d, by omega⟩
      else if h2 : j.val < 3 * d then L2 ⟨j.val - 2 * d, by omega⟩
      else L3 ⟨j.val - 3 * d, by omega⟩
    (∑ j : Fin (4 * d), boolToZ2 ((deg3CleanRow d q0 q1 q2 qd t).testBit j.val) * V j) =
      boolToZ2 (quadBit d q0 t.2.1 t.2.2) * L0 t.1 +
      boolToZ2 (quadBit d q0 t.1 t.2.2) * L0 t.2.1 +
      boolToZ2 (quadBit d q0 t.1 t.2.1) * L0 t.2.2 +
      boolToZ2 (quadBit d q1 t.2.1 t.2.2) * L1 t.1 +
      boolToZ2 (quadBit d q1 t.1 t.2.2) * L1 t.2.1 +
      boolToZ2 (quadBit d q1 t.1 t.2.1) * L1 t.2.2 +
      boolToZ2 (quadBit d q2 t.2.1 t.2.2) * L2 t.1 +
      boolToZ2 (quadBit d q2 t.1 t.2.2) * L2 t.2.1 +
      boolToZ2 (quadBit d q2 t.1 t.2.1) * L2 t.2.2 +
      boolToZ2 (quadBit d qd t.2.1 t.2.2) * L3 t.1 +
      boolToZ2 (quadBit d qd t.1 t.2.2) * L3 t.2.1 +
      boolToZ2 (quadBit d qd t.1 t.2.1) * L3 t.2.2 := by
  intro V
  have hsingle : ∀ (k : Fin (4 * d)) (bit : Bool) (acc : ℕ),
      (∑ j : Fin (4 * d), boolToZ2 ((if bit then acc ^^^ (1 <<< k.val) else acc).testBit j.val) * V j) =
      (∑ j : Fin (4 * d), boolToZ2 (acc.testBit j.val) * V j) + boolToZ2 bit * V k := by
    intro k bit acc
    cases bit
    · simp [boolToZ2]
    · simp only [↓reduceIte, Nat.testBit_xor, boolToZ2_xor, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single k]
      · simp [Nat.one_shiftLeft, boolToZ2]
      · intro j _ hj
        have hne : k.val ≠ j.val := fun h => hj (Fin.ext h.symm)
        simp [Nat.one_shiftLeft, hne, boolToZ2]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  unfold deg3CleanRow
  dsimp only
  have h3a : (⟨3 * d + t.1.val, by omega⟩ : Fin (4 * d)).val = 3 * d + t.1.val := rfl
  have h3b : (⟨3 * d + t.2.1.val, by omega⟩ : Fin (4 * d)).val = 3 * d + t.2.1.val := rfl
  have h3c : (⟨3 * d + t.2.2.val, by omega⟩ : Fin (4 * d)).val = 3 * d + t.2.2.val := rfl
  have h2a : (⟨2 * d + t.1.val, by omega⟩ : Fin (4 * d)).val = 2 * d + t.1.val := rfl
  have h2b : (⟨2 * d + t.2.1.val, by omega⟩ : Fin (4 * d)).val = 2 * d + t.2.1.val := rfl
  have h2c : (⟨2 * d + t.2.2.val, by omega⟩ : Fin (4 * d)).val = 2 * d + t.2.2.val := rfl
  have h1a : (⟨d + t.1.val, by omega⟩ : Fin (4 * d)).val = d + t.1.val := rfl
  have h1b : (⟨d + t.2.1.val, by omega⟩ : Fin (4 * d)).val = d + t.2.1.val := rfl
  have h1c : (⟨d + t.2.2.val, by omega⟩ : Fin (4 * d)).val = d + t.2.2.val := rfl
  have h0a : (⟨0 + t.1.val, by omega⟩ : Fin (4 * d)).val = 0 + t.1.val := rfl
  have h0b : (⟨0 + t.2.1.val, by omega⟩ : Fin (4 * d)).val = 0 + t.2.1.val := rfl
  have h0c : (⟨0 + t.2.2.val, by omega⟩ : Fin (4 * d)).val = 0 + t.2.2.val := rfl
  rw [← h3c, hsingle, ← h3b, hsingle, ← h3a, hsingle,
      ← h2c, hsingle, ← h2b, hsingle, ← h2a, hsingle,
      ← h1c, hsingle, ← h1b, hsingle, ← h1a, hsingle,
      ← h0c, hsingle, ← h0b, hsingle, ← h0a, hsingle]
  have hV0 : ∀ i : Fin d, V ⟨0 + i.val, by omega⟩ = L0 i := fun i => by
    simp only [V, Nat.zero_add, i.isLt, ↓reduceDIte, Fin.eta]
  have hV1 : ∀ i : Fin d, V ⟨d + i.val, by omega⟩ = L1 i := fun i => by
    have h1 : ¬ d + i.val < d := by omega
    have h2 : d + i.val < 2 * d := by omega
    simp only [V, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  have hV2 : ∀ i : Fin d, V ⟨2 * d + i.val, by omega⟩ = L2 i := fun i => by
    have h1 : ¬ 2 * d + i.val < d := by omega
    have h2 : ¬ 2 * d + i.val < 2 * d := by omega
    have h3 : 2 * d + i.val < 3 * d := by omega
    simp only [V, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  have hV3 : ∀ i : Fin d, V ⟨3 * d + i.val, by omega⟩ = L3 i := fun i => by
    have h1 : ¬ 3 * d + i.val < d := by omega
    have h2 : ¬ 3 * d + i.val < 2 * d := by omega
    have h3 : ¬ 3 * d + i.val < 3 * d := by omega
    simp only [V, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  rw [hV0, hV0, hV0, hV1, hV1, hV1, hV2, hV2, hV2, hV3, hV3, hV3]
  have hz : (∑ j : Fin (4 * d), boolToZ2 ((0 : ℕ).testBit j.val) * V j) = 0 := by simp [boolToZ2]
  rw [hz]; ring

/-- Check that `perpAB` characterizes `span{a, b}` in `Fin (2^d)`. -/
def checkPerpAB (d a b : ℕ) (perp : List ℕ) : Bool :=
  (List.range (2 ^ d)).all fun v =>
    !(inDualKernel d perp v) ||
    (v == 0 || v == a || v == b || v == (a ^^^ b))

/-- Check a list of dual-comb triple witnesses proving `targets` (`< 2^d`) shifted by `shift` bits. -/
def checkDeg3CombList (d q0 q1 q2 qd shift : ℕ) (targets : List ℕ)
    (wits : List (List (Fin d × Fin d × Fin d))) : Bool :=
  (wits.length == targets.length) &&
  targets.all (fun t => decide (t < 2 ^ d)) &&
  (targets.zip wits).all fun ⟨targ, comb⟩ =>
    comb.all (fun ⟨a, b, c⟩ => decide (a ≠ b ∧ a ≠ c ∧ b ≠ c)) &&
    (comb.foldl (fun acc t => acc ^^^ deg3CleanRow d q0 q1 q2 qd t) 0 == (targ <<< shift))

theorem deg3CleanComb_sound {d q0 q1 q2 qd : ℕ}
    {L0 L1 L2 L3 : Fin d → ZMod 2}
    (hp2 : linForm L0 * quadFunOfMask d q0 + linForm L1 * quadFunOfMask d q1 +
           linForm L2 * quadFunOfMask d q2 + linForm L3 * quadFunOfMask d qd ∈ polySubspace d 2)
    (shift : ℕ) (hshift : shift = 0 ∨ shift = d ∨ shift = 2 * d ∨ shift = 3 * d)
    (targets : List ℕ) (wits : List (List (Fin d × Fin d × Fin d)))
    (hchk : checkDeg3CombList d q0 q1 q2 qd shift targets wits = true) :
    let Lsel := if shift = 0 then L0 else if shift = d then L1 else if shift = 2 * d then L2 else L3
    inDualKernel d targets (natOfMask Lsel) = true := by
  intro Lsel
  let V : Fin (4 * d) → ZMod 2 := fun j =>
    if h0 : j.val < d then L0 ⟨j.val, h0⟩
    else if h1 : j.val < 2 * d then L1 ⟨j.val - d, by omega⟩
    else if h2 : j.val < 3 * d then L2 ⟨j.val - 2 * d, by omega⟩
    else L3 ⟨j.val - 3 * d, by omega⟩
  have hrow0 : ∀ t : { t : Fin d × Fin d × Fin d // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 },
      (∑ j : Fin (4 * d), boolToZ2 ((deg3CleanRow d q0 q1 q2 qd t.1).testBit j.val) * V j) = 0 := by
    rintro ⟨⟨a, b, c⟩, hab, hac, hbc⟩
    rw [deg3CleanRow_dot_eq (a, b, c) hab hac hbc L0 L1 L2 L3]
    have hcard : 2 < ({a, b, c} : Finset (Fin d)).card := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · omega
      · simp [hbc]
      · simp [hab, hac]
    have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hp2
    have hmul_c : ∀ (q : ℕ) (L : Fin d → ZMod 2),
        anfCoeffAt ({a, b, c} : Finset (Fin d)) (linForm L * quadFunOfMask d q) =
          boolToZ2 (quadBit d q b c) * L a + boolToZ2 (quadBit d q a c) * L b +
          boolToZ2 (quadBit d q a b) * L c := fun q L => by
      have h1 : anfCoeffAt ({a, b, c} : Finset (Fin d)) (quadFunOfMask d q * linForm (maskOfNat d (natOfMask L))) =
          boolToZ2 (deg3QLinBit d q (natOfMask L) a b c) :=
        anfCoeffAt_triple_quadFunOfMask_mul_linForm hab hac hbc
      rw [maskOfNat_natOfMask, mul_comm] at h1
      rw [h1]
      simp only [deg3QLinBit, boolToZ2_xor, boolToZ2_and, testBit_natOfMask,
        show ∀ x : ZMod 2, boolToZ2 (decide (x = 1)) = x from fun x => by
          rcases z2_eq_0_or_1 x with rfl | rfl <;> decide]
      ring
    simp only [map_add, hmul_c] at h0
    simpa only [add_assoc] using h0
  unfold checkDeg3CombList at hchk
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hlen, htlt_all⟩, hall⟩
  unfold inDualKernel; rw [List.all_eq_true]
  intro targ htarg
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem htarg
  have htlt : targets[idx] < 2 ^ d := of_decide_eq_true (List.all_eq_true.mp htlt_all _ (List.getElem_mem hidx))
  have hzip_mem : (targets[idx], wits[idx]'(hlen.symm ▸ hidx)) ∈ targets.zip wits := by
    rw [List.mem_iff_getElem]; exact ⟨idx, by simp [hidx, hlen], by simp⟩
  have hpair := List.all_eq_true.mp hall _ hzip_mem
  rw [Bool.and_eq_true, beq_iff_eq] at hpair
  rcases hpair with ⟨hdist_all, hfold_eq⟩
  have hdot4 : (∑ j : Fin (4 * d), boolToZ2 ((targets[idx] <<< shift).testBit j.val) * V j) = 0 := by
    rw [← hfold_eq]
    have hind : ∀ (l : List (Fin d × Fin d × Fin d)) (init : ℕ),
        (∀ t ∈ l, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) →
        (∑ j : Fin (4 * d), boolToZ2 ((l.foldl (fun acc t => acc ^^^ deg3CleanRow d q0 q1 q2 qd t) init).testBit j.val) * V j) =
        (∑ j : Fin (4 * d), boolToZ2 (init.testBit j.val) * V j) := by
      intro l; induction l with
      | nil => intro _ _; rfl
      | cons t ts ih =>
          intro init ht
          rw [List.foldl_cons, ih _ (fun x hx => ht x (List.mem_cons_of_mem _ hx))]
          simp_rw [Nat.testBit_xor, boolToZ2_xor, add_mul, Finset.sum_add_distrib]
          rw [hrow0 ⟨t, ht t (List.mem_cons_self ..)⟩, add_zero]
    rw [hind _ 0 (fun t ht => of_decide_eq_true (List.all_eq_true.mp hdist_all t ht))]
    simp [boolToZ2]
  -- Extract the `d`-bit block `[shift, shift + d)`:
  have hdot_d : (∑ k : Fin d, boolToZ2 (targets[idx].testBit k.val) * Lsel k) = 0 := by
    have hVsel : ∀ k : Fin d, V ⟨shift + k.val, by rcases hshift with rfl | rfl | rfl | rfl <;> omega⟩ = Lsel k := by
      intro k
      rcases hshift with hsh | hsh | hsh | hsh
      · subst hsh
        simp only [V, Lsel, ↓reduceIte, Nat.zero_add, k.isLt, ↓reduceDIte, Fin.eta]
      · by_cases hd0 : d = 0
        · exact Fin.elim0 (hd0 ▸ k)
        · have hne0 : d ≠ 0 := hd0
          have h1 : ¬ d + k.val < d := by omega
          have h2 : d + k.val < 2 * d := by omega
          simp only [V, Lsel, hsh, hne0, ↓reduceIte, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
      · by_cases hd0 : d = 0
        · exact Fin.elim0 (hd0 ▸ k)
        · have hne0 : 2 * d ≠ 0 := by omega
          have hne1 : 2 * d ≠ d := by omega
          have h1 : ¬ 2 * d + k.val < d := by omega
          have h2 : ¬ 2 * d + k.val < 2 * d := by omega
          have h3 : 2 * d + k.val < 3 * d := by omega
          simp only [V, Lsel, hsh, hne0, hne1, ↓reduceIte, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
      · by_cases hd0 : d = 0
        · exact Fin.elim0 (hd0 ▸ k)
        · have hne0 : 3 * d ≠ 0 := by omega
          have hne1 : 3 * d ≠ d := by omega
          have hne2 : 3 * d ≠ 2 * d := by omega
          have h1 : ¬ 3 * d + k.val < d := by omega
          have h2 : ¬ 3 * d + k.val < 2 * d := by omega
          have h3 : ¬ 3 * d + k.val < 3 * d := by omega
          simp only [V, Lsel, hsh, hne0, hne1, hne2, ↓reduceIte, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    let B : Finset (Fin (4 * d)) := Finset.univ.filter fun j => shift ≤ j.val ∧ j.val < shift + d
    have hsub : (∑ j : Fin (4 * d), boolToZ2 ((targets[idx] <<< shift).testBit j.val) * V j) =
        ∑ j ∈ B, boolToZ2 ((targets[idx] <<< shift).testBit j.val) * V j := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjB => ?_
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hjB
      have hbf : (targets[idx] <<< shift).testBit j.val = false := by
        rw [Nat.testBit_shiftLeft]
        by_cases hge : shift ≤ j.val
        · have hge_d : d ≤ j.val - shift := by have := hjB hge; omega
          have hlt2 : targets[idx] < 2 ^ (j.val - shift) :=
            lt_of_lt_of_le htlt (Nat.pow_le_pow_right (by omega) hge_d)
          simp [hge, Nat.testBit_lt_two_pow hlt2]
        · simp [hge]
      simp [hbf, boolToZ2]
    have hbij : (∑ k : Fin d, boolToZ2 (targets[idx].testBit k.val) * Lsel k) =
        ∑ j ∈ B, boolToZ2 ((targets[idx] <<< shift).testBit j.val) * V j := by
      refine Finset.sum_nbij (fun k : Fin d => (⟨shift + k.val, by rcases hshift with rfl | rfl | rfl | rfl <;> omega⟩ : Fin (4 * d)))
        (fun k _ => by simp [B, k.isLt])
        (fun k₁ _ k₂ _ he => Fin.ext (by have := congrArg Fin.val he; dsimp only at this; omega))
        (fun j hj => by
          simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨j.val - shift, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
        (fun k _ => by
          dsimp only
          rw [Nat.testBit_shiftLeft, hVsel k]
          have hle : shift ≤ shift + k.val := Nat.le_add_right _ _
          simp [hle])
    rw [hbij, ← hsub, hdot4]
  have hpar : parityBits d (targets[idx] &&& natOfMask Lsel) = false := by
    apply boolToZ2_inj; rw [← dotProduct_maskOfNat, maskOfNat_natOfMask]
    simpa [dotProduct, maskOfNat, boolToZ2] using hdot_d
  simp [hpar]


/-! ## Section 4: `CleanTier1Cert` & Main Soundness Theorem `isOneSlackSealed_of_cleanTier1Cert` -/

/-- Compute `(3 + s)`-bit coordinates of `m` using a dual basis `dualB : Fin k → ℕ`. -/
def coordFromDual {k : ℕ} (r₁ : ℕ) (dualB : Fin k → ℕ) (m : ℕ) : ℕ :=
  (List.finRange k).foldl (fun acc j =>
    if parityBits r₁ (dualB j &&& m) then acc ^^^ (1 <<< j.val) else acc) 0

theorem coordFromDual_lt {k : ℕ} (r₁ : ℕ) (dualB : Fin k → ℕ) (m : ℕ) :
    coordFromDual r₁ dualB m < 2 ^ k := by
  unfold coordFromDual
  have hfold : ∀ (l : List (Fin k)) (init : ℕ), init < 2 ^ k →
      l.foldl (fun acc j => if parityBits r₁ (dualB j &&& m) then acc ^^^ (1 <<< j.val) else acc) init < 2 ^ k := by
    intro l; induction l with
    | nil => intro _ hi; exact hi
    | cons j js ih =>
        intro init hi; rw [List.foldl_cons]; apply ih
        split_ifs
        · refine Nat.xor_lt_two_pow hi ?_
          rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) j.isLt
        · exact hi
  exact hfold _ 0 (Nat.two_pow_pos k)

/-- Universal Clean Tier-1 one-slack sealing certificate for any `QuadSpace (d, qms)`
(`dim Q* = 3`, `e_r = a_r * b_r`, `Q_trap = Q* ⊕ D` of dim `3 + s ∈ {6, 7, 8}`,
`d_r = a_r * bp_r + ap_r * b_r` for `r < 3`). Covers **123 / 161** Mission-2 orbits! -/
structure CleanTier1Cert (d r₁ : ℕ) (qms : Fin r₁ → ℕ) where
  case1 : Case1Cert d r₁ qms
  hBounds : ∀ r : Fin r₁, qms r < 2 ^ (d * (d - 1) / 2)
  e_masks : Fin 3 → ℕ
  a_vecs : Fin 3 → ℕ
  b_vecs : Fin 3 → ℕ
  ap_vecs : Fin 3 → ℕ
  bp_vecs : Fin 3 → ℕ
  s : ℕ
  hs : 3 ≤ s
  d_masks : Fin s → ℕ
  qtChecks : List ℕ
  qtDual : Fin (3 + s) → ℕ
  qstarDual : Fin 3 → ℕ
  m_out : Fin (2 ^ r₁)
  hm_out : inDualKernel r₁ qtChecks m_out.val = false
  hE_fac : ∀ r : Fin 3,
    e_masks r < 2 ^ r₁ ∧
    inDualKernel r₁ case1.qstarChecks (e_masks r) = true ∧
    wedgeQMask d (a_vecs r) (b_vecs r) = qCombMask qms (e_masks r)
  hD_fac : ∀ r : Fin 3,
    wedgeQMask d (a_vecs r) (bp_vecs r) ^^^ wedgeQMask d (ap_vecs r) (b_vecs r) =
      qCombMask qms (d_masks ⟨r.val, by omega⟩)
  hQstar_span : ∀ m : Fin (2 ^ r₁), inDualKernel r₁ case1.qstarChecks m.val = true →
    m.val = cleanQstarMask e_masks (coordFromDual r₁ qstarDual m.val)
  hQt_in : ∀ u : Fin (2 ^ (3 + s)),
    cleanQtMask e_masks d_masks u.val < 2 ^ r₁ ∧
    inDualKernel r₁ qtChecks (cleanQtMask e_masks d_masks u.val) = true
  hQt_span : ∀ m : Fin (2 ^ r₁), inDualKernel r₁ qtChecks m.val = true →
    m.val = cleanQtMask e_masks d_masks (coordFromDual r₁ qtDual m.val)
  typeFWits : Fin (2 ^ (3 + s)) → List (List (Fin d × Fin d × Fin d × Fin d))
  hTypeF : ∀ u : Fin (2 ^ (3 + s)), 0 < u.val →
    checkTypeFDeg4 qms qtChecks (cleanQtMask e_masks d_masks u.val) (typeFWits u) = true
  quadsL : List (Fin d × Fin d × Fin d × Fin d)
  hQuadsL_dist : quadsL.all (fun ⟨a, b, c, e⟩ =>
    decide (a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e)) = true
  hSig4 : checkCleanSig4 qms e_masks d_masks quadsL = true
  perpAB : Fin 3 → List ℕ
  hPerpAB : ∀ r : Fin 3, checkPerpAB d (a_vecs r) (b_vecs r) (perpAB r) = true
  deg3Wits0 : Fin 3 → List (List (Fin d × Fin d × Fin d))
  deg3WitsSingle : Fin 3 → List (List (Fin d × Fin d × Fin d))
  deg3WitsOther : Fin (2 ^ s) → List (List (Fin d × Fin d × Fin d))
  hDeg3 :
    (∀ r : Fin 3, checkDeg3CombList d
      (qCombMask qms (e_masks 0)) (qCombMask qms (e_masks 1)) (qCombMask qms (e_masks 2))
      0 (r.val * d) (perpAB r) (deg3Wits0 r) = true) ∧
    (∀ p : Fin 3, checkDeg3CombList d
      (qCombMask qms (e_masks 0)) (qCombMask qms (e_masks 1)) (qCombMask qms (e_masks 2))
      (qCombMask qms (d_masks ⟨p.val, by omega⟩)) (3 * d) (perpAB p) (deg3WitsSingle p) = true) ∧
    (∀ b : Fin (2 ^ s), 0 < b.val → b.val ≠ 1 → b.val ≠ 2 → b.val ≠ 4 →
      checkDeg3CombList d
        (qCombMask qms (e_masks 0)) (qCombMask qms (e_masks 1)) (qCombMask qms (e_masks 2))
        (qCombMask qms (cleanDMask d_masks b.val)) (3 * d)
        ((List.range d).map (fun k => 1 <<< k)) (deg3WitsOther b) = true)
  ratKerVecs : Fin (2 ^ r₁) → List ℕ
  hRatNoRk4 : ∀ m : Fin (2 ^ r₁),
    inDualKernel r₁ qtChecks m.val = false →
    case1.minors6.any (fun ⟨i0, i1, i2, i3, i4, i5⟩ =>
      pf6Bool d (qCombMask qms m.val) i0 i1 i2 i3 i4 i5) = false →
    (ratKerVecs m).all (fun k =>
      (List.finRange d).all (fun i =>
        !(parityBits d (k &&& altRowNat d (qCombMask qms m.val) i)))) = true ∧
    (List.finRange 3).all (fun p =>
      [a_vecs p, b_vecs p, a_vecs p ^^^ b_vecs p].all (fun v =>
        (ratKerVecs m).any (fun k => parityBits d (k &&& v)))) = true

section CleanTier1Proof

variable {d r₁ : ℕ} {qms : Fin r₁ → ℕ} (cert : CleanTier1Cert d r₁ qms)

/-- Trap subspace `V_trap = Aff_d ⊔ span{Q(m) | m ∈ ker(qtChecks)}`. -/
def cleanVtrap : Submodule (ZMod 2) (F2Fun d) :=
  affineSubspace d ⊔
    Submodule.span (ZMod 2)
      { f : F2Fun d | ∃ m : Fin (2 ^ r₁), inDualKernel r₁ cert.qtChecks m.val = true ∧
          f = quadFunOfMask d (qCombMask qms m.val) }

private def cleanE (p : Fin 3) : F2Fun d :=
  linForm (maskOfNat d (cert.a_vecs p)) * linForm (maskOfNat d (cert.b_vecs p))

private def cleanD (p : Fin 3) : F2Fun d :=
  linForm (maskOfNat d (cert.a_vecs p)) * linForm (maskOfNat d (cert.bp_vecs p)) +
  linForm (maskOfNat d (cert.ap_vecs p)) * linForm (maskOfNat d (cert.b_vecs p))

private def cleanB (k : Fin cert.s) : F2Fun d :=
  if h : k.val < 3 then cleanD cert ⟨k.val, h⟩
  else quadFunOfMask d (qCombMask qms (cert.d_masks k))

private def cleanEsum (α : Fin 3 → ZMod 2) : F2Fun d :=
  ∑ p : Fin 3, α p • cleanE cert p

private def cleanBsum (β : Fin cert.s → ZMod 2) : F2Fun d :=
  ∑ k : Fin cert.s, β k • cleanB cert k

private theorem cleanE_sub_quad_mem_aff (p : Fin 3) :
    cleanE cert p + quadFunOfMask d (qCombMask qms (cert.e_masks p)) ∈ affineSubspace d := by
  unfold cleanE
  rw [linForm_mul_linForm_eq_quadFunOfMask_add, (cert.hE_fac p).2.2]
  have hrew : (quadFunOfMask d (qCombMask qms (cert.e_masks p)) +
      linForm (maskOfNat d (cert.a_vecs p &&& cert.b_vecs p))) +
      quadFunOfMask d (qCombMask qms (cert.e_masks p)) =
      linForm (maskOfNat d (cert.a_vecs p &&& cert.b_vecs p)) := by
    funext x; simp only [Pi.add_apply]; have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
  rw [hrew]; exact linForm_mem_affineSubspace _

private theorem cleanD_sub_quad_mem_aff (p : Fin 3) :
    cleanD cert p + quadFunOfMask d (qCombMask qms (cert.d_masks ⟨p.val, by have := cert.hs; omega⟩)) ∈
      affineSubspace d := by
  unfold cleanD
  rw [linForm_mul_linForm_eq_quadFunOfMask_add, linForm_mul_linForm_eq_quadFunOfMask_add]
  have hq : quadFunOfMask d (qCombMask qms (cert.d_masks ⟨p.val, by have := cert.hs; omega⟩)) =
      quadFunOfMask d (wedgeQMask d (cert.a_vecs p) (cert.bp_vecs p)) +
      quadFunOfMask d (wedgeQMask d (cert.ap_vecs p) (cert.b_vecs p)) := by
    rw [← quadFunOfMask_xor, cert.hD_fac p]
  rw [hq]
  have hrew : (quadFunOfMask d (wedgeQMask d (cert.a_vecs p) (cert.bp_vecs p)) +
        linForm (maskOfNat d (cert.a_vecs p &&& cert.bp_vecs p))) +
      (quadFunOfMask d (wedgeQMask d (cert.ap_vecs p) (cert.b_vecs p)) +
        linForm (maskOfNat d (cert.ap_vecs p &&& cert.b_vecs p))) +
      (quadFunOfMask d (wedgeQMask d (cert.a_vecs p) (cert.bp_vecs p)) +
        quadFunOfMask d (wedgeQMask d (cert.ap_vecs p) (cert.b_vecs p))) =
      linForm (maskOfNat d (cert.a_vecs p &&& cert.bp_vecs p)) +
      linForm (maskOfNat d (cert.ap_vecs p &&& cert.b_vecs p)) := by
    funext x; simp only [Pi.add_apply]; have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
  rw [hrew]
  exact Submodule.add_mem _ (linForm_mem_affineSubspace _) (linForm_mem_affineSubspace _)

private theorem cleanB_sub_quad_mem_aff (k : Fin cert.s) :
    cleanB cert k + quadFunOfMask d (qCombMask qms (cert.d_masks k)) ∈ affineSubspace d := by
  unfold cleanB
  split_ifs with hk
  · exact cleanD_sub_quad_mem_aff cert ⟨k.val, hk⟩
  · rw [f2fun_add_self]; exact Submodule.zero_mem _

private theorem quadFunOfMask_cleanQstarMask (α : Fin 3 → ZMod 2) :
    quadFunOfMask d (qCombMask qms (cleanQstarMask cert.e_masks (natOfMask α))) =
      ∑ p : Fin 3, α p • quadFunOfMask d (qCombMask qms (cert.e_masks p)) := by
  unfold cleanQstarMask
  rw [qCombMask_xor, qCombMask_xor, quadFunOfMask_xor, quadFunOfMask_xor, Fin.sum_univ_three]
  have hterm : ∀ p : Fin 3,
      quadFunOfMask d (qCombMask qms (if (natOfMask α).testBit p.val then cert.e_masks p else 0)) =
      α p • quadFunOfMask d (qCombMask qms (cert.e_masks p)) := fun p => by
    rw [testBit_natOfMask]
    rcases z2_eq_0_or_1 (α p) with h | h <;> simp [h, qCombMask_zero, quadFunOfMask_zero]
  have h0 := hterm 0; have h1 := hterm 1; have h2 := hterm 2
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  rw [h0, h1, h2]

private theorem quadFunOfMask_cleanDMask (β : Fin cert.s → ZMod 2) :
    quadFunOfMask d (qCombMask qms (cleanDMask cert.d_masks (natOfMask β))) =
      ∑ k : Fin cert.s, β k • quadFunOfMask d (qCombMask qms (cert.d_masks k)) := by
  unfold cleanDMask
  have hfold : ∀ (l : List (Fin cert.s)) (init : ℕ), l.Nodup →
      quadFunOfMask d (qCombMask qms (l.foldl (fun acc k => if (natOfMask β).testBit k.val then acc ^^^ cert.d_masks k else acc) init)) =
      quadFunOfMask d (qCombMask qms init) +
      ∑ k ∈ l.toFinset, β k • quadFunOfMask d (qCombMask qms (cert.d_masks k)) := by
    intro l; induction l with
    | nil => intro init _; simp
    | cons k ks ih =>
        intro init hnd
        rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2, List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1)]
        rw [testBit_natOfMask]
        rcases z2_eq_0_or_1 (β k) with h | h
        · simp [h]
        · simp only [h, decide_true, ↓reduceIte, qCombMask_xor, quadFunOfMask_xor, one_smul]; abel
  have h := hfold (List.finRange cert.s) 0 (List.nodup_finRange cert.s)
  rw [qCombMask_zero, quadFunOfMask_zero, zero_add] at h
  have hfin : (List.finRange cert.s).toFinset = Finset.univ := by ext k; simp
  rwa [hfin] at h

private theorem packAB_lt (α : Fin 3 → ZMod 2) (β : Fin cert.s → ZMod 2) :
    natOfMask α + 8 * natOfMask β < 2 ^ (3 + cert.s) := by
  have ha := natOfMask_lt α
  have hb := natOfMask_lt β
  rw [Nat.pow_add]
  have h8 : 2 ^ 3 = 8 := by decide
  rw [h8] at ha ⊢
  nlinarith

private theorem cleanQtMask_packAB (α : Fin 3 → ZMod 2) (β : Fin cert.s → ZMod 2) :
    cleanQtMask cert.e_masks cert.d_masks (natOfMask α + 8 * natOfMask β) =
      cleanQstarMask cert.e_masks (natOfMask α) ^^^ cleanDMask cert.d_masks (natOfMask β) := by
  unfold cleanQtMask
  have ha := natOfMask_lt α
  have hsh : (natOfMask α + 8 * natOfMask β) >>> 3 = natOfMask β := by
    rw [Nat.shiftRight_eq_div_pow]
    have h8 : 2 ^ 3 = 8 := by decide
    rw [h8] at ha ⊢
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
  have hbits : ∀ i : ℕ, i < 3 → (natOfMask α + 8 * natOfMask β).testBit i = (natOfMask α).testBit i := by
    intro i hi
    have hpow : 8 * natOfMask β = natOfMask β * 2 ^ 3 := by ring
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hdiv : 2 ^ i ∣ 8 := by interval_cases i <;> decide
    rcases hdiv with ⟨q, hq⟩
    have hq_even : (q * natOfMask β) % 2 = 0 := by
      rw [Nat.mul_mod]
      have : q % 2 = 0 := by interval_cases i <;> omega
      rw [this]; simp
    have hrew : 8 * natOfMask β = 2 ^ i * (q * natOfMask β) := by rw [hq]; ring
    rw [hrew, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    simp [Nat.add_mod, hq_even]
  rw [hsh]; congr 1
  unfold cleanQstarMask
  rw [hbits 0 (by omega), hbits 1 (by omega), hbits 2 (by omega)]

private theorem cleanEsum_sub_quad_mem_aff (α : Fin 3 → ZMod 2) :
    cleanEsum cert α + quadFunOfMask d (qCombMask qms (cleanQstarMask cert.e_masks (natOfMask α))) ∈
      affineSubspace d := by
  rw [quadFunOfMask_cleanQstarMask, cleanEsum, ← Finset.sum_add_distrib]
  refine Submodule.sum_mem _ fun p _ => ?_
  rw [← smul_add]
  exact Submodule.smul_mem _ _ (cleanE_sub_quad_mem_aff cert p)

private theorem cleanBsum_sub_quad_mem_aff (β : Fin cert.s → ZMod 2) :
    cleanBsum cert β + quadFunOfMask d (qCombMask qms (cleanDMask cert.d_masks (natOfMask β))) ∈
      affineSubspace d := by
  rw [quadFunOfMask_cleanDMask, cleanBsum, ← Finset.sum_add_distrib]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [← smul_add]
  exact Submodule.smul_mem _ _ (cleanB_sub_quad_mem_aff cert k)

private theorem cleanVtrap_le_ambient :
    cleanVtrap cert ≤ ambientSubspace (quadMapOfMasks (d := d) qms) := by
  apply sup_le le_sup_left
  apply Submodule.span_le.mpr
  rintro _ ⟨m, _, rfl⟩
  exact quadFunOfMask_qCombMask_mem_ambient qms m.val

private theorem cleanVstar_le_Vtrap :
    certVstar cert.case1 ≤ cleanVtrap cert := by
  apply sup_le le_sup_left
  apply Submodule.span_le.mpr
  rintro _ ⟨m, hm, rfl⟩
  have hspan := cert.hQstar_span m hm
  set c := coordFromDual r₁ cert.qstarDual m.val
  have hc_lt : c < 2 ^ 3 := coordFromDual_lt r₁ cert.qstarDual m.val
  have hlt_qt : c < 2 ^ (3 + cert.s) :=
    lt_of_lt_of_le hc_lt (Nat.pow_le_pow_right (by omega) (by omega))
  have hqt_eq : cleanQtMask cert.e_masks cert.d_masks c = m.val := by
    have hsh0 : c >>> 3 = 0 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hc_lt
    unfold cleanQtMask; rw [hsh0]
    have h0 : cleanDMask cert.d_masks 0 = 0 := by
      unfold cleanDMask
      have hfold : ∀ l : List (Fin cert.s),
          l.foldl (fun acc k => if (0 : ℕ).testBit k.val then acc ^^^ cert.d_masks k else acc) 0 = 0 := by
        intro l; induction l with | nil => rfl | cons _ _ ih => simp
      exact hfold _
    rw [h0, Nat.xor_zero]; exact hspan.symm
  have hin := (cert.hQt_in ⟨c, hlt_qt⟩).2
  rw [hqt_eq] at hin
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨m, hin, rfl⟩)

private theorem cleanE_mem_Vstar (p : Fin 3) :
    cleanE cert p ∈ certVstar cert.case1 := by
  have hq : quadFunOfMask d (qCombMask qms (cert.e_masks p)) ∈ certVstar cert.case1 :=
    Submodule.mem_sup_right (Submodule.subset_span ⟨⟨cert.e_masks p, (cert.hE_fac p).1⟩, (cert.hE_fac p).2.1, rfl⟩)
  have haff : cleanE cert p + quadFunOfMask d (qCombMask qms (cert.e_masks p)) ∈ certVstar cert.case1 :=
    Submodule.mem_sup_left (cleanE_sub_quad_mem_aff cert p)
  have hrew : cleanE cert p = (cleanE cert p + quadFunOfMask d (qCombMask qms (cert.e_masks p))) +
      quadFunOfMask d (qCombMask qms (cert.e_masks p)) := by
    rw [add_assoc, f2fun_add_self, add_zero]
  rw [hrew]; exact Submodule.add_mem _ haff hq

private theorem cleanEsum_mem_Vstar (α : Fin 3 → ZMod 2) :
    cleanEsum cert α ∈ certVstar cert.case1 :=
  Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (cleanE_mem_Vstar cert p)

private theorem cleanBsum_mem_Vtrap (β : Fin cert.s → ZMod 2) :
    cleanBsum cert β ∈ cleanVtrap cert := by
  have hu := packAB_lt cert 0 β
  have hqt := cert.hQt_in ⟨natOfMask (0 : Fin 3 → ZMod 2) + 8 * natOfMask β, hu⟩
  rw [cleanQtMask_packAB] at hqt
  have h0 : cleanQstarMask cert.e_masks (natOfMask (0 : Fin 3 → ZMod 2)) = 0 := by
    have hn0 : natOfMask (0 : Fin 3 → ZMod 2) = 0 := by
      apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.zero_testBit]
      by_cases ht : t < 3
      · rw [show t = (⟨t, ht⟩ : Fin 3).val from rfl, testBit_natOfMask]; simp
      · exact Nat.testBit_lt_two_pow ((natOfMask_lt _).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hn0]; simp [cleanQstarMask]
  rw [h0, Nat.zero_xor] at hqt
  have hq_mem : quadFunOfMask d (qCombMask qms (cleanDMask cert.d_masks (natOfMask β))) ∈ cleanVtrap cert :=
    Submodule.mem_sup_right (Submodule.subset_span ⟨⟨cleanDMask cert.d_masks (natOfMask β), hqt.1⟩, hqt.2, rfl⟩)
  have hrew : cleanBsum cert β =
      (cleanBsum cert β + quadFunOfMask d (qCombMask qms (cleanDMask cert.d_masks (natOfMask β)))) +
      quadFunOfMask d (qCombMask qms (cleanDMask cert.d_masks (natOfMask β))) := by
    rw [add_assoc, f2fun_add_self, add_zero]
  rw [hrew]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (cleanBsum_sub_quad_mem_aff cert β)) hq_mem

private theorem cleanVstar_decomp {f : F2Fun d} (hf : f ∈ certVstar cert.case1) :
    ∃ (α : Fin 3 → ZMod 2) (c : ZMod 2) (w : Fin d → ZMod 2),
      f = cleanEsum cert α + constFun c + linForm w := by
  rcases Submodule.mem_sup.mp hf with ⟨a, ha, q, hq, rfl⟩
  have hq_dec : ∃ (α : Fin 3 → ZMod 2) (aq : F2Fun d), aq ∈ affineSubspace d ∧ q = cleanEsum cert α + aq := by
    refine Submodule.span_induction
      (p := fun v _ => ∃ (α : Fin 3 → ZMod 2) (aq : F2Fun d), aq ∈ affineSubspace d ∧ v = cleanEsum cert α + aq)
      ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨m, hm, rfl⟩
      have hsp := cert.hQstar_span m hm
      set α := maskOfNat 3 (coordFromDual r₁ cert.qstarDual m.val)
      have hnat : natOfMask α = coordFromDual r₁ cert.qstarDual m.val :=
        natOfMask_maskOfNat (coordFromDual_lt r₁ cert.qstarDual m.val)
      refine ⟨α, cleanEsum cert α + quadFunOfMask d (qCombMask qms m.val), ?_, ?_⟩
      · rw [hsp, ← hnat]; exact cleanEsum_sub_quad_mem_aff cert α
      · rw [← add_assoc, f2fun_add_self, zero_add]
    · exact ⟨0, 0, Submodule.zero_mem _, by simp [cleanEsum]⟩
    · rintro _ _ _ _ ⟨α₁, aq₁, ha1, rfl⟩ ⟨α₂, aq₂, ha2, rfl⟩
      refine ⟨α₁ + α₂, aq₁ + aq₂, Submodule.add_mem _ ha1 ha2, ?_⟩
      have hs : cleanEsum cert (α₁ + α₂) = cleanEsum cert α₁ + cleanEsum cert α₂ := by
        unfold cleanEsum; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by rw [Pi.add_apply, add_smul]
      rw [hs]; abel
    · rintro r _ _ ⟨α, aq, haq, rfl⟩
      refine ⟨r • α, r • aq, Submodule.smul_mem _ r haq, ?_⟩
      have hs : cleanEsum cert (r • α) = r • cleanEsum cert α := by
        unfold cleanEsum; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun p _ => by rw [Pi.smul_apply, smul_assoc]
      rw [hs, smul_add]
  obtain ⟨α, aq, haq, rfl⟩ := hq_dec
  obtain ⟨c, w, hcw⟩ := affineSubspace_eq_const_add_linForm (Submodule.add_mem _ ha haq)
  refine ⟨α, c, w, ?_⟩
  rw [← add_assoc, add_comm a (cleanEsum cert α), add_assoc, hcw, add_assoc]

private theorem cleanVtrap_decomp {f : F2Fun d} (hf : f ∈ cleanVtrap cert) :
    ∃ (α : Fin 3 → ZMod 2) (β : Fin cert.s → ZMod 2) (c : ZMod 2) (w : Fin d → ZMod 2),
      f = cleanEsum cert α + cleanBsum cert β + constFun c + linForm w := by
  rcases Submodule.mem_sup.mp hf with ⟨a, ha, q, hq, rfl⟩
  have hq_dec : ∃ (α : Fin 3 → ZMod 2) (β : Fin cert.s → ZMod 2) (aq : F2Fun d),
      aq ∈ affineSubspace d ∧ q = cleanEsum cert α + cleanBsum cert β + aq := by
    refine Submodule.span_induction
      (p := fun v _ => ∃ (α : Fin 3 → ZMod 2) (β : Fin cert.s → ZMod 2) (aq : F2Fun d),
        aq ∈ affineSubspace d ∧ v = cleanEsum cert α + cleanBsum cert β + aq)
      ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨m, hm, rfl⟩
      have hsp := cert.hQt_span m hm
      set u := coordFromDual r₁ cert.qtDual m.val
      have hu_lt : u < 2 ^ (3 + cert.s) := coordFromDual_lt r₁ cert.qtDual m.val
      set α := maskOfNat 3 (u % 8)
      set β := maskOfNat cert.s (u / 8)
      have hna : natOfMask α = u % 8 := natOfMask_maskOfNat (Nat.mod_lt u (by omega))
      have hnb : natOfMask β = u / 8 := natOfMask_maskOfNat (by
        rw [Nat.pow_add] at hu_lt; have h8 : 2 ^ 3 = 8 := rfl; rw [h8] at hu_lt
        exact Nat.div_lt_of_lt_mul (by linarith))
      have hu_eq : natOfMask α + 8 * natOfMask β = u := by rw [hna, hnb]; omega
      have hmq : quadFunOfMask d (qCombMask qms m.val) =
          quadFunOfMask d (qCombMask qms (cleanQstarMask cert.e_masks (natOfMask α))) +
          quadFunOfMask d (qCombMask qms (cleanDMask cert.d_masks (natOfMask β))) := by
        rw [hsp, ← hu_eq, cleanQtMask_packAB, qCombMask_xor, quadFunOfMask_xor]
      refine ⟨α, β, (cleanEsum cert α + quadFunOfMask d (qCombMask qms (cleanQstarMask cert.e_masks (natOfMask α)))) +
          (cleanBsum cert β + quadFunOfMask d (qCombMask qms (cleanDMask cert.d_masks (natOfMask β)))),
          Submodule.add_mem _ (cleanEsum_sub_quad_mem_aff cert α) (cleanBsum_sub_quad_mem_aff cert β), ?_⟩
      rw [hmq]; funext x; simp only [Pi.add_apply]; have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
    · exact ⟨0, 0, 0, Submodule.zero_mem _, by simp [cleanEsum, cleanBsum]⟩
    · rintro _ _ _ _ ⟨α₁, β₁, aq₁, ha1, rfl⟩ ⟨α₂, β₂, aq₂, ha2, rfl⟩
      refine ⟨α₁ + α₂, β₁ + β₂, aq₁ + aq₂, Submodule.add_mem _ ha1 ha2, ?_⟩
      have hs1 : cleanEsum cert (α₁ + α₂) = cleanEsum cert α₁ + cleanEsum cert α₂ := by
        unfold cleanEsum; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by rw [Pi.add_apply, add_smul]
      have hs2 : cleanBsum cert (β₁ + β₂) = cleanBsum cert β₁ + cleanBsum cert β₂ := by
        unfold cleanBsum; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [Pi.add_apply, add_smul]
      rw [hs1, hs2]; abel
    · rintro r _ _ ⟨α, β, aq, haq, rfl⟩
      refine ⟨r • α, r • β, r • aq, Submodule.smul_mem _ r haq, ?_⟩
      have hs1 : cleanEsum cert (r • α) = r • cleanEsum cert α := by
        unfold cleanEsum; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun p _ => by rw [Pi.smul_apply, smul_assoc]
      have hs2 : cleanBsum cert (r • β) = r • cleanBsum cert β := by
        unfold cleanBsum; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_assoc]
      rw [hs1, hs2, smul_add, smul_add]
  obtain ⟨α, β, aq, haq, rfl⟩ := hq_dec
  obtain ⟨c, w, hcw⟩ := affineSubspace_eq_const_add_linForm (Submodule.add_mem _ ha haq)
  refine ⟨α, β, c, w, ?_⟩
  funext x; have hx := congrFun hcw x; simp only [Pi.add_apply] at hx ⊢
  calc a x + (cleanEsum cert α x + cleanBsum cert β x + aq x)
      = cleanEsum cert α x + cleanBsum cert β x + (a x + aq x) := by ring
    _ = cleanEsum cert α x + cleanBsum cert β x + (constFun c x + linForm w x) := by rw [hx]
    _ = cleanEsum cert α x + cleanBsum cert β x + constFun c x + linForm w x := by ring

/-- Exact rational linear identities for `cleanE` and `cleanD` over `F₂`! -/
private theorem ratLin_mul_cleanE (p : Fin 3) (cA cB : ZMod 2) :
    linForm (cA • maskOfNat d (cert.a_vecs p) + cB • maskOfNat d (cert.b_vecs p)) * cleanE cert p =
      (cA + cB) • cleanE cert p := by
  unfold cleanE; rw [linForm_add, linForm_smul, linForm_smul]
  funext x; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  have ha := z2_mul_self (linForm (maskOfNat d (cert.a_vecs p)) x)
  have hb := z2_mul_self (linForm (maskOfNat d (cert.b_vecs p)) x)
  set A := linForm (maskOfNat d (cert.a_vecs p)) x
  set B := linForm (maskOfNat d (cert.b_vecs p)) x
  calc (cA * A + cB * B) * (A * B)
      = cA * (A * A) * B + cB * A * (B * B) := by ring
    _ = cA * A * B + cB * A * B := by rw [ha, hb]
    _ = (cA + cB) * (A * B) := by ring

private theorem cleanE_mul_cleanD (p : Fin 3) :
    cleanE cert p * cleanD cert p =
      linForm (maskOfNat d (cert.ap_vecs p) + maskOfNat d (cert.bp_vecs p)) * cleanE cert p := by
  unfold cleanE cleanD; rw [linForm_add]
  funext x; simp only [Pi.add_apply, Pi.mul_apply]
  have ha := z2_mul_self (linForm (maskOfNat d (cert.a_vecs p)) x)
  have hb := z2_mul_self (linForm (maskOfNat d (cert.b_vecs p)) x)
  set A := linForm (maskOfNat d (cert.a_vecs p)) x
  set B := linForm (maskOfNat d (cert.b_vecs p)) x
  set Ap := linForm (maskOfNat d (cert.ap_vecs p)) x
  set Bp := linForm (maskOfNat d (cert.bp_vecs p)) x
  calc A * B * (A * Bp + Ap * B)
      = (A * A) * B * Bp + A * (B * B) * Ap := by ring
    _ = A * B * Bp + A * B * Ap := by rw [ha, hb]
    _ = (Ap + Bp) * (A * B) := by ring

private theorem ratLin_mul_cleanD (p : Fin 3) (cA cB : ZMod 2) :
    ∃ (qp : F2Fun d) (w' : Fin d → ZMod 2),
      qp ∈ cleanVtrap cert ∧
      linForm (cA • maskOfNat d (cert.a_vecs p) + cB • maskOfNat d (cert.b_vecs p)) * cleanD cert p =
        qp + linForm (cA • maskOfNat d (cert.a_vecs p) + cB • maskOfNat d (cert.b_vecs p)) * linForm w' +
          linForm (cA • maskOfNat d (cert.ap_vecs p) + cB • maskOfNat d (cert.bp_vecs p)) * cleanE cert p := by
  have hD_mem : cleanD cert p ∈ cleanVtrap cert := by
    have hB := cleanBsum_mem_Vtrap cert (Pi.single ⟨p.val, by have := cert.hs; omega⟩ 1)
    have heq : cleanBsum cert (Pi.single ⟨p.val, by have := cert.hs; omega⟩ 1) = cleanD cert p := by
      unfold cleanBsum
      rw [Finset.sum_eq_single ⟨p.val, by have := cert.hs; omega⟩]
      · simp [cleanB, p.isLt]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rwa [heq] at hB
  rcases z2_eq_0_or_1 cA with rfl | rfl <;> rcases z2_eq_0_or_1 cB with rfl | rfl
  · refine ⟨0, 0, Submodule.zero_mem _, ?_⟩
    simp [linForm_zero]
  · refine ⟨0, maskOfNat d (cert.ap_vecs p), Submodule.zero_mem _, ?_⟩
    unfold cleanD cleanE; simp only [zero_smul, one_smul, zero_add]
    funext x; simp only [Pi.add_apply, Pi.mul_apply]
    have hb := z2_mul_self (linForm (maskOfNat d (cert.b_vecs p)) x)
    set A := linForm (maskOfNat d (cert.a_vecs p)) x
    set B := linForm (maskOfNat d (cert.b_vecs p)) x
    set Ap := linForm (maskOfNat d (cert.ap_vecs p)) x
    set Bp := linForm (maskOfNat d (cert.bp_vecs p)) x
    calc B * (A * Bp + Ap * B) = B * A * Bp + (B * B) * Ap := by ring
      _ = B * A * Bp + B * Ap := by rw [hb]
      _ = B * Ap + Bp * (A * B) := by ring
  · refine ⟨0, maskOfNat d (cert.bp_vecs p), Submodule.zero_mem _, ?_⟩
    unfold cleanD cleanE; simp only [zero_smul, one_smul, zero_add, add_zero]
    funext x; simp only [Pi.add_apply, Pi.mul_apply]
    have ha := z2_mul_self (linForm (maskOfNat d (cert.a_vecs p)) x)
    set A := linForm (maskOfNat d (cert.a_vecs p)) x
    set B := linForm (maskOfNat d (cert.b_vecs p)) x
    set Ap := linForm (maskOfNat d (cert.ap_vecs p)) x
    set Bp := linForm (maskOfNat d (cert.bp_vecs p)) x
    calc A * (A * Bp + Ap * B) = (A * A) * Bp + A * Ap * B := by ring
      _ = A * Bp + A * Ap * B := by rw [ha]
      _ = A * Bp + Ap * (A * B) := by ring
  · refine ⟨cleanD cert p, 0, hD_mem, ?_⟩
    unfold cleanD cleanE; simp only [one_smul, linForm_add, linForm_zero, mul_zero, add_zero]
    funext x; simp only [Pi.add_apply, Pi.mul_apply]
    have ha := z2_mul_self (linForm (maskOfNat d (cert.a_vecs p)) x)
    have hb := z2_mul_self (linForm (maskOfNat d (cert.b_vecs p)) x)
    set A := linForm (maskOfNat d (cert.a_vecs p)) x
    set B := linForm (maskOfNat d (cert.b_vecs p)) x
    set Ap := linForm (maskOfNat d (cert.ap_vecs p)) x
    set Bp := linForm (maskOfNat d (cert.bp_vecs p)) x
    calc (A + B) * (A * Bp + Ap * B)
        = (A * A) * Bp + A * Ap * B + B * A * Bp + (B * B) * Ap := by ring
      _ = A * Bp + A * Ap * B + B * A * Bp + B * Ap := by rw [ha, hb]
      _ = (A * Bp + Ap * B) + (Ap + Bp) * (A * B) := by ring

/-- `¬ A ≤ V_trap ⊔ span{g}` when `g ∉ A`. -/
private theorem clean_not_ambient_le_Vtrap_sup {g : F2Fun d}
    (hg : g ∉ ambientSubspace (quadMapOfMasks (d := d) qms)) :
    ¬ ambientSubspace (quadMapOfMasks (d := d) qms) ≤ cleanVtrap cert ⊔ Submodule.span (ZMod 2) {g} := by
  intro hle
  have hmem : quadFunOfMask d (qCombMask qms cert.m_out.val) ∈
      cleanVtrap cert ⊔ Submodule.span (ZMod 2) {g} :=
    hle (quadFunOfMask_qCombMask_mem_ambient qms cert.m_out.val)
  rcases Submodule.mem_sup.mp hmem with ⟨vt, hvt, sg, hsg, heq⟩
  rcases Submodule.mem_span_singleton.mp hsg with ⟨c, rfl⟩
  rcases z2_eq_0_or_1 c with rfl | rfl
  · rw [zero_smul, add_zero] at heq
    obtain ⟨α, β, cc, ww, hdec⟩ := cleanVtrap_decomp cert hvt
    rw [hdec] at heq
    set m1 := maskOfNat r₁ (cleanQtMask cert.e_masks cert.d_masks (natOfMask α + 8 * natOfMask β))
    have hu_lt := packAB_lt cert α β
    have hqt_in := cert.hQt_in ⟨natOfMask α + 8 * natOfMask β, hu_lt⟩
    have hm1_nat : natOfMask m1 = cleanQtMask cert.e_masks cert.d_masks (natOfMask α + 8 * natOfMask β) :=
      natOfMask_maskOfNat hqt_in.1
    have haff : (cleanEsum cert α + cleanBsum cert β + constFun cc + linForm ww) +
        quadFunOfMask d (qCombMask qms (natOfMask m1)) ∈ affineSubspace d := by
      rw [hm1_nat, cleanQtMask_packAB, qCombMask_xor, quadFunOfMask_xor]
      have hrew : (cleanEsum cert α + cleanBsum cert β + constFun cc + linForm ww) +
          (quadFunOfMask d (qCombMask qms (cleanQstarMask cert.e_masks (natOfMask α))) +
           quadFunOfMask d (qCombMask qms (cleanDMask cert.d_masks (natOfMask β)))) =
          (cleanEsum cert α + quadFunOfMask d (qCombMask qms (cleanQstarMask cert.e_masks (natOfMask α)))) +
          (cleanBsum cert β + quadFunOfMask d (qCombMask qms (cleanDMask cert.d_masks (natOfMask β)))) +
          (constFun cc + linForm ww) := by ring
      rw [hrew]
      exact Submodule.add_mem _ (Submodule.add_mem _ (cleanEsum_sub_quad_mem_aff cert α)
        (cleanBsum_sub_quad_mem_aff cert β))
        (Submodule.add_mem _ (constFun_mem_affineSubspace cc) (linForm_mem_affineSubspace ww))
    have hmeq : m1 = maskOfNat r₁ cert.m_out.val := by
      apply quadFunOfMask_inj_on_qms cert.case1.hIndep cert.hBounds haff (Submodule.zero_mem _)
      rw [add_zero, natOfMask_maskOfNat cert.m_out.isLt, ← heq]
      funext x; simp only [Pi.add_apply]; rw [add_comm _ (quadFunOfMask _ _ x), ← add_assoc, z2_add_self, zero_add]
    have hnat_eq : cleanQtMask cert.e_masks cert.d_masks (natOfMask α + 8 * natOfMask β) = cert.m_out.val := by
      rw [← hm1_nat, hmeq, natOfMask_maskOfNat cert.m_out.isLt]
    rw [hnat_eq] at hqt_in
    rw [cert.hm_out] at hqt_in
    exact Bool.false_ne_true hqt_in.2
  · rw [one_smul] at heq
    apply hg
    have hg_eq : g = quadFunOfMask d (qCombMask qms cert.m_out.val) + vt := by
      funext x; have hx := congrFun heq x; simp only [Pi.add_apply] at hx ⊢
      calc g x = vt x + g x + vt x := by rw [add_comm (vt x) (g x), add_assoc, z2_add_self, add_zero]
        _ = quadFunOfMask d (qCombMask qms cert.m_out.val) x + vt x := by rw [hx]
    rw [hg_eq]
    exact Submodule.add_mem _ (quadFunOfMask_qCombMask_mem_ambient qms _) (cleanVtrap_le_ambient cert hvt)

/-- **Type-F Closure for `CleanTier1Cert`:** `(x₀ + g) * y₀ = f ∈ A` (`x₀, y₀ ∈ V_trap`, `g ∉ A`) ⇒ `f ∈ V_trap`! -/
private theorem clean_typeF_mem_Vtrap {g x₀ y₀ f : F2Fun d}
    (hg_notA : g ∉ ambientSubspace (quadMapOfMasks (d := d) qms))
    (hx₀ : x₀ ∈ cleanVtrap cert) (hy₀ : y₀ ∈ cleanVtrap cert)
    (hfA : f ∈ ambientSubspace (quadMapOfMasks (d := d) qms))
    (hprod : (x₀ + g) * y₀ = f) :
    f ∈ cleanVtrap cert := by
  have hkill : f * (y₀ + 1) = 0 := by
    rw [← hprod]
    calc (x₀ + g) * y₀ * (y₀ + 1) = (x₀ + g) * (y₀ * y₀ + y₀) := by ring
      _ = (x₀ + g) * (y₀ + y₀) := by rw [f2fun_mul_self y₀]
      _ = 0 := by rw [f2fun_add_self y₀, mul_zero]
  obtain ⟨fm, faff, hfaff, hfeq⟩ := ambientSubspace_quadMapOfMasks_decomp hfA
  have hy1 : y₀ + 1 ∈ cleanVtrap cert :=
    Submodule.add_mem _ hy₀ (Submodule.mem_sup_left (one_mem_affineSubspace d))
  obtain ⟨α, β, c, w, hy1eq⟩ := cleanVtrap_decomp cert hy1
  set u := natOfMask α + 8 * natOfMask β
  have hu_lt : u < 2 ^ (3 + cert.s) := packAB_lt cert α β
  by_cases hu0 : 0 < u
  · -- Pure `deg4` separation via `typeF_deg4_forces_inDualKernel`!
    have hy1_aff : y₀ + 1 + quadFunOfMask d (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks u)) ∈
        affineSubspace d := by
      rw [hy1eq, cleanQtMask_packAB, qCombMask_xor, quadFunOfMask_xor]
      have hrew : (cleanEsum cert α + cleanBsum cert β + constFun c + linForm w) +
          (quadFunOfMask d (qCombMask qms (cleanQstarMask cert.e_masks (natOfMask α))) +
           quadFunOfMask d (qCombMask qms (cleanDMask cert.d_masks (natOfMask β)))) =
          (cleanEsum cert α + quadFunOfMask d (qCombMask qms (cleanQstarMask cert.e_masks (natOfMask α)))) +
          (cleanBsum cert β + quadFunOfMask d (qCombMask qms (cleanDMask cert.d_masks (natOfMask β)))) +
          (constFun c + linForm w) := by ring
      rw [hrew]
      exact Submodule.add_mem _ (Submodule.add_mem _ (cleanEsum_sub_quad_mem_aff cert α)
        (cleanBsum_sub_quad_mem_aff cert β))
        (Submodule.add_mem _ (constFun_mem_affineSubspace c) (linForm_mem_affineSubspace w))
    set aff_y := (y₀ + 1 + quadFunOfMask d (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks u))) + 1
    have hay : aff_y ∈ affineSubspace d := Submodule.add_mem _ hy1_aff (one_mem_affineSubspace d)
    have hzero' : (quadFunOfMask d (qCombMask qms (natOfMask fm)) + faff) *
        (quadFunOfMask d (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks u)) + aff_y + 1) = 0 := by
      have hy_rew : quadFunOfMask d (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks u)) + aff_y + 1 = y₀ + 1 := by
        funext x; simp only [aff_y, Pi.add_apply, Pi.one_apply]
        have h2 : (2 : ZMod 2) = 0 := rfl; have h3 : (3 : ZMod 2) = 1 := rfl; ring_nf; simp [h2, h3]
      rw [hy_rew, ← hfeq]; exact hkill
    have hin := typeF_deg4_forces_inDualKernel (cert.hTypeF ⟨u, hu_lt⟩ hu0) hfaff hay hzero'
    rw [hfeq]
    exact Submodule.add_mem _
      (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨natOfMask fm, natOfMask_lt fm⟩, hin, rfl⟩))
      (Submodule.mem_sup_left hfaff)
  · -- `u = 0` ⇒ `α = 0, β = 0` ⇒ `y₀ + 1 = constFun c + linForm w`!
    have hu_eq0 : u = 0 := by omega
    have hα0 : α = 0 := by
      have ha0 : natOfMask α = 0 := by omega
      rw [← maskOfNat_natOfMask α, ha0]; funext i; simp [maskOfNat, boolToZ2]
    have hβ0 : β = 0 := by
      have hb0 : natOfMask β = 0 := by omega
      rw [← maskOfNat_natOfMask β, hb0]; funext i; simp [maskOfNat, boolToZ2]
    rw [hα0, hβ0] at hy1eq
    simp only [cleanEsum, cleanBsum, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at hy1eq
    by_cases hw : w ≠ 0
    · -- Universal affine-divisor theorem (`mem_rk2_of_mul_affine_eq_zero`) ⇒ `f ∈ rk2Closure A = V* ≤ V_trap`!
      rw [hy1eq] at hkill
      obtain ⟨b, hb, hfb⟩ := mem_rk2_of_mul_affine_eq_zero
        (ambientSubspace_quadMapOfMasks_le_polySubspace qms hfA) hw hkill
      have hf_rk2 : f ∈ rk2Closure (ambientSubspace (quadMapOfMasks (d := d) qms)) :=
        Submodule.mem_sup_right (Submodule.subset_span ⟨hfA, constFun c + linForm w + 1, b,
          Submodule.add_mem _ (Submodule.add_mem _ (constFun_mem_affineSubspace c)
            (linForm_mem_affineSubspace w)) (one_mem_affineSubspace d), hb, hfb⟩)
      rw [rk2Closure_eq_certVstar cert.case1] at hf_rk2
      exact cleanVstar_le_Vtrap cert hf_rk2
    · push Not at hw
      rw [hw, linForm_zero, add_zero] at hy1eq
      rcases z2_eq_0_or_1 c with rfl | rfl
      · have hy1_1 : y₀ = 1 := by
          funext x; have hx := congrFun hy1eq x; simp only [Pi.add_apply, Pi.one_apply, constFun] at hx ⊢
          calc y₀ x = y₀ x + 1 + 1 := by rw [add_assoc, z2_add_self, add_zero]
            _ = 1 := by rw [hx, zero_add]
        rw [hy1_1, mul_one] at hprod
        have hgA : g ∈ ambientSubspace (quadMapOfMasks (d := d) qms) := by
          have hg_eq : g = f + x₀ := by
            funext x; have hx := congrFun hprod x; simp only [Pi.add_apply] at hx ⊢
            calc g x = x₀ x + g x + x₀ x := by rw [add_comm (x₀ x), add_assoc, z2_add_self, add_zero]
              _ = f x + x₀ x := by rw [hx]
          rw [hg_eq]; exact Submodule.add_mem _ hfA (cleanVtrap_le_ambient cert hx₀)
        exact absurd hgA hg_notA
      · have hy0 : y₀ = 0 := by
          funext x; have hx := congrFun hy1eq x; simp only [Pi.add_apply, Pi.one_apply, constFun, Pi.zero_apply] at hx ⊢
          calc y₀ x = y₀ x + 1 + 1 := by rw [add_assoc, z2_add_self, add_zero]
            _ = 1 + 1 := by rw [hx]
            _ = 0 := z2_add_self 1
        rw [hy0, mul_zero] at hprod; rw [← hprod]; exact Submodule.zero_mem _

/-- Helper: `inDualKernel d (perpAB p) (natOfMask L) = true` ⇒ `L ∈ span{a_p, b_p}`! -/
private theorem mem_ratSpan_of_perpAB (p : Fin 3) {L : Fin d → ZMod 2}
    (hin : inDualKernel d (cert.perpAB p) (natOfMask L) = true) :
    ∃ cA cB : ZMod 2, L = cA • maskOfNat d (cert.a_vecs p) + cB • maskOfNat d (cert.b_vecs p) := by
  have hchk := cert.hPerpAB p
  unfold checkPerpAB at hchk
  have h := List.all_eq_true.mp hchk (natOfMask L) (List.mem_range.mpr (natOfMask_lt L))
  simp only [hin, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at h
  have hmask_xor : ∀ x y : ℕ, maskOfNat d (x ^^^ y) = maskOfNat d x + maskOfNat d y := fun x y => by
    funext j; simp [maskOfNat, Nat.testBit_xor, boolToZ2_xor]
  rcases h with ((h0 | ha) | hb) | hab
  · refine ⟨0, 0, ?_⟩
    rw [← maskOfNat_natOfMask L, h0]; funext j; simp [maskOfNat, boolToZ2]
  · refine ⟨1, 0, ?_⟩
    rw [← maskOfNat_natOfMask L, ha]; simp
  · refine ⟨0, 1, ?_⟩
    rw [← maskOfNat_natOfMask L, hb]; simp
  · refine ⟨1, 1, ?_⟩
    rw [← maskOfNat_natOfMask L, hab, hmask_xor]; simp

/-- Helper: `L` annihilated by `1 <<< k` for all `k < d` ⇒ `L = 0`! -/
private theorem eq_zero_of_all_unit_dual {L : Fin d → ZMod 2}
    (hin : inDualKernel d ((List.range d).map (fun k => 1 <<< k)) (natOfMask L) = true) :
    L = 0 := by
  funext k
  unfold inDualKernel at hin
  have h := List.all_eq_true.mp hin (1 <<< k.val) (List.mem_map.mpr ⟨k.val, List.mem_range.mpr k.isLt, rfl⟩)
  simp only [Bool.not_eq_true'] at h
  have hdot := congrArg boolToZ2 h
  rw [← dotProduct_maskOfNat, maskOfNat_natOfMask] at hdot
  have h1 : dotProduct (maskOfNat d (1 <<< k.val)) L = L k := by
    unfold dotProduct; rw [Finset.sum_eq_single k]
    · simp [maskOfNat, Nat.one_shiftLeft, boolToZ2]
    · intro j _ hj
      have hne : k.val ≠ j.val := fun h => hj (Fin.ext h.symm)
      simp [maskOfNat, Nat.one_shiftLeft, hne, boolToZ2]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [h1] at hdot; exact hdot

/-- Helper: `rat_no_rk4` finish: if `f + vt = linForm (cA • a_p + cB • b_p) * linForm ℓa + linForm ℓb * linForm ℓc`
with `f ∈ A`, `vt ∈ V_trap`, then `f ∈ V_trap`! -/
private theorem clean_typeL_finish {f vt : F2Fun d}
    (hfA : f ∈ ambientSubspace (quadMapOfMasks (d := d) qms))
    (hvt : vt ∈ cleanVtrap cert)
    (p : Fin 3) (cA cB : ZMod 2) (ℓa ℓb ℓc : Fin d → ZMod 2)
    (heq : f + vt =
      linForm (cA • maskOfNat d (cert.a_vecs p) + cB • maskOfNat d (cert.b_vecs p)) * linForm ℓa +
      linForm ℓb * linForm ℓc) :
    f ∈ cleanVtrap cert := by
  have hfvA : f + vt ∈ ambientSubspace (quadMapOfMasks (d := d) qms) :=
    Submodule.add_mem _ hfA (cleanVtrap_le_ambient cert hvt)
  obtain ⟨fm, faff, hfaff, hdec⟩ := ambientSubspace_quadMapOfMasks_decomp hfvA
  have hfv_Vtrap : f + vt ∈ cleanVtrap cert := by
    by_cases hin : inDualKernel r₁ cert.qtChecks (natOfMask fm) = true
    · rw [hdec]
      exact Submodule.add_mem _
        (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨natOfMask fm, natOfMask_lt fm⟩, hin, rfl⟩))
        (Submodule.mem_sup_left hfaff)
    · exfalso
      have hinf : inDualKernel r₁ cert.qtChecks (natOfMask fm) = false := Bool.eq_false_iff.mpr hin
      -- `fm ∉ Q_trap` ⇒ `fm ∉ Q*` ⇒ `4 ≤ rk(altMat(Q(fm)))`!
      have hnot_qstar : inDualKernel r₁ cert.case1.qstarChecks (natOfMask fm) = false := by
        by_contra hne
        have ht : inDualKernel r₁ cert.case1.qstarChecks (natOfMask fm) = true := by
          cases hx : inDualKernel r₁ cert.case1.qstarChecks (natOfMask fm) <;> simp_all
        have hmem_vt : quadFunOfMask d (qCombMask qms (natOfMask fm)) ∈ cleanVtrap cert :=
          cleanVstar_le_Vtrap cert (Submodule.mem_sup_right
            (Submodule.subset_span ⟨⟨natOfMask fm, natOfMask_lt fm⟩, ht, rfl⟩))
        obtain ⟨α, β, cc, ww, hvt_eq⟩ := cleanVtrap_decomp cert hmem_vt
        have hu_lt := packAB_lt cert α β
        have hqt_in := cert.hQt_in ⟨natOfMask α + 8 * natOfMask β, hu_lt⟩
        set m1 := maskOfNat r₁ (cleanQtMask cert.e_masks cert.d_masks (natOfMask α + 8 * natOfMask β))
        have hm1_nat : natOfMask m1 = cleanQtMask cert.e_masks cert.d_masks (natOfMask α + 8 * natOfMask β) :=
          natOfMask_maskOfNat hqt_in.1
        have haff : (cleanEsum cert α + cleanBsum cert β + constFun cc + linForm ww) +
            quadFunOfMask d (qCombMask qms (natOfMask m1)) ∈ affineSubspace d := by
          rw [hm1_nat, cleanQtMask_packAB, qCombMask_xor, quadFunOfMask_xor]
          have hrew : (cleanEsum cert α + cleanBsum cert β + constFun cc + linForm ww) +
              (quadFunOfMask d (qCombMask qms (cleanQstarMask cert.e_masks (natOfMask α))) +
               quadFunOfMask d (qCombMask qms (cleanDMask cert.d_masks (natOfMask β)))) =
              (cleanEsum cert α + quadFunOfMask d (qCombMask qms (cleanQstarMask cert.e_masks (natOfMask α)))) +
              (cleanBsum cert β + quadFunOfMask d (qCombMask qms (cleanDMask cert.d_masks (natOfMask β)))) +
              (constFun cc + linForm ww) := by ring
          rw [hrew]
          exact Submodule.add_mem _ (Submodule.add_mem _ (cleanEsum_sub_quad_mem_aff cert α)
            (cleanBsum_sub_quad_mem_aff cert β))
            (Submodule.add_mem _ (constFun_mem_affineSubspace cc) (linForm_mem_affineSubspace ww))
        have hmeq : m1 = fm := by
          apply quadFunOfMask_inj_on_qms cert.case1.hIndep cert.hBounds haff (Submodule.zero_mem _)
          rw [add_zero, ← hvt_eq]
          funext x; simp only [Pi.add_apply]; rw [add_comm _ (quadFunOfMask _ _ x), ← add_assoc, z2_add_self, zero_add]
        rw [← hmeq, hm1_nat] at hinf; rw [hqt_in.2] at hinf; exact absurd hinf (by decide)
      have hge4 : 4 ≤ Module.finrank (ZMod 2) (colSpace (altMat (quadFunOfMask d (qCombMask qms (natOfMask fm))))) := by
        have hpf := cert.case1.hMinors4 ⟨natOfMask fm, natOfMask_lt fm⟩ hnot_qstar
        rw [List.any_eq_true] at hpf
        obtain ⟨⟨a0, b0, c0, e0⟩, _, hpf_true⟩ := hpf
        have hpfz : pf4Z2 (altMat (quadFunOfMask d (qCombMask qms (natOfMask fm)))) a0 b0 c0 e0 = 1 := by
          unfold pf4Z2; simp only [altMat_quadFunOfMask, ← boolToZ2_and, ← boolToZ2_xor]
          change boolToZ2 (pf4Bool d (qCombMask qms (natOfMask fm)) a0 b0 c0 e0) = 1
          dsimp only at hpf_true; rw [hpf_true]; rfl
        exact finrank_colSpace_ge_of_submatrix_det_ne_zero _ ![a0, b0, c0, e0] ![a0, b0, c0, e0]
          (pf4_det_ne_zero _ (altMat_symm _) (altMat_diag _) ![a0, b0, c0, e0] hpfz)
      have halt : altMat (quadFunOfMask d (qCombMask qms (natOfMask fm))) =
          altMat (linForm (cA • maskOfNat d (cert.a_vecs p) + cB • maskOfNat d (cert.b_vecs p)) * linForm ℓa +
                  linForm ℓb * linForm ℓc) := by
        rw [← heq, hdec, altMat_add, altMat_eq_zero_of_affine hfaff, add_zero]
      have hrk4 : HasAltRankLe 4 (altMat (quadFunOfMask d (qCombMask qms (natOfMask fm)))) := by
        rw [halt, altMat_add]
        exact hasAltRankLe_add
          (hasAltRankLe_aff_mul_aff (linForm_mem_affineSubspace _) (linForm_mem_affineSubspace _))
          (hasAltRankLe_aff_mul_aff (linForm_mem_affineSubspace _) (linForm_mem_affineSubspace _))
      have hm6_false : cert.case1.minors6.any (fun ⟨i0, i1, i2, i3, i4, i5⟩ =>
          pf6Bool d (qCombMask qms (natOfMask fm)) i0 i1 i2 i3 i4 i5) = false := by
        by_contra hne
        have ht : cert.case1.minors6.any (fun ⟨i0, i1, i2, i3, i4, i5⟩ =>
            pf6Bool d (qCombMask qms (natOfMask fm)) i0 i1 i2 i3 i4 i5) = true :=
          Bool.eq_true_of_not_eq_false hne
        rw [List.any_eq_true] at ht
        obtain ⟨⟨i0, i1, i2, i3, i4, i5⟩, _, hpf6⟩ := ht
        exact pf6Bool_to_not_hasAltRankLe4 i0 i1 i2 i3 i4 i5 hpf6 hrk4
      obtain ⟨hker_ann, hker_hit⟩ := cert.hRatNoRk4 ⟨natOfMask fm, natOfMask_lt fm⟩ hinf hm6_false
      obtain ⟨hm_ne, hm_mem⟩ := mem_colSpace_and_ne_zero_of_eq_sum_two_prods halt hge4
      have hmask_xor : ∀ x y : ℕ, maskOfNat d (x ^^^ y) = maskOfNat d x + maskOfNat d y := fun x y => by
        funext j; simp [maskOfNat, Nat.testBit_xor, boolToZ2_xor]
      have hv_in : ∃ v ∈ [cert.a_vecs p, cert.b_vecs p, cert.a_vecs p ^^^ cert.b_vecs p],
          maskOfNat d v = cA • maskOfNat d (cert.a_vecs p) + cB • maskOfNat d (cert.b_vecs p) := by
        rcases z2_eq_0_or_1 cA with rfl | rfl <;> rcases z2_eq_0_or_1 cB with rfl | rfl
        · exfalso; apply hm_ne; simp
        · exact ⟨cert.b_vecs p, by simp, by simp⟩
        · exact ⟨cert.a_vecs p, by simp, by simp⟩
        · exact ⟨cert.a_vecs p ^^^ cert.b_vecs p, by simp, by simp [hmask_xor]⟩
      obtain ⟨v, hv_mem, hv_eq⟩ := hv_in
      have hp_ok := List.all_eq_true.mp hker_hit p (List.mem_finRange p)
      have hv_ok := List.all_eq_true.mp hp_ok v hv_mem
      obtain ⟨k, hk_mem, hk_hit⟩ := List.any_eq_true.mp hv_ok
      have hk_ann := List.all_eq_true.mp hker_ann k hk_mem
      have hdot0 : dotProduct (maskOfNat d k) (maskOfNat d v) = 0 := by
        rw [hv_eq]
        refine dotProduct_zero_of_altRow_ann (fun i => ?_) hm_mem
        have hi := List.all_eq_true.mp hk_ann i (List.mem_finRange i)
        simpa using hi
      rw [dotProduct_maskOfNat, hk_hit] at hdot0
      exact absurd hdot0 (by decide)
  have hf_eq : f = (f + vt) + vt := by rw [add_assoc, f2fun_add_self vt, add_zero]
  rw [hf_eq]; exact Submodule.add_mem _ hfv_Vtrap hvt

/-- Helper: `∑_r linForm (L r) * cleanE r ∈ polySubspace d 2` (`dm = 0`) ⇒ every `L r` rational AND sum `∈ V_trap`! -/
private theorem clean_deg3_pm0_collapse (L : Fin 3 → Fin d → ZMod 2)
    (hp2 : (∑ r : Fin 3, linForm (L r) * cleanE cert r) ∈ polySubspace d 2) :
    (∀ r : Fin 3, ∃ cA cB : ZMod 2,
      L r = cA • maskOfNat d (cert.a_vecs r) + cB • maskOfNat d (cert.b_vecs r)) ∧
    (∑ r : Fin 3, linForm (L r) * cleanE cert r) ∈ cleanVtrap cert := by
  have hp2_q : linForm (L 0) * quadFunOfMask d (qCombMask qms (cert.e_masks 0)) +
      linForm (L 1) * quadFunOfMask d (qCombMask qms (cert.e_masks 1)) +
      linForm (L 2) * quadFunOfMask d (qCombMask qms (cert.e_masks 2)) +
      linForm 0 * quadFunOfMask d 0 ∈ polySubspace d 2 := by
    have hdiff : (linForm (L 0) * quadFunOfMask d (qCombMask qms (cert.e_masks 0)) +
        linForm (L 1) * quadFunOfMask d (qCombMask qms (cert.e_masks 1)) +
        linForm (L 2) * quadFunOfMask d (qCombMask qms (cert.e_masks 2)) +
        linForm 0 * quadFunOfMask d 0) =
        (∑ r : Fin 3, linForm (L r) * cleanE cert r) +
        (∑ r : Fin 3, linForm (L r) * (cleanE cert r + quadFunOfMask d (qCombMask qms (cert.e_masks r)))) := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three, linForm_zero, zero_mul, add_zero]
      funext x; simp only [Pi.add_apply, Pi.mul_apply]; have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
    rw [hdiff]
    refine Submodule.add_mem _ hp2 (Submodule.sum_mem _ fun r _ => ?_)
    exact mul_polySubspace_le (by omega)
      (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
      (affineSubspace_le_polySubspace le_rfl (cleanE_sub_quad_mem_aff cert r))
  have hrat : ∀ r : Fin 3, ∃ cA cB : ZMod 2,
      L r = cA • maskOfNat d (cert.a_vecs r) + cB • maskOfNat d (cert.b_vecs r) := by
    intro r
    apply mem_ratSpan_of_perpAB cert r
    fin_cases r
    · simpa using deg3CleanComb_sound hp2_q 0 (Or.inl rfl) (cert.perpAB 0) (cert.deg3Wits0 0)
        (by simpa using cert.hDeg3.1 0)
    · have h := deg3CleanComb_sound hp2_q d (Or.inr (Or.inl rfl)) (cert.perpAB 1) (cert.deg3Wits0 1)
        (by simpa [one_mul] using cert.hDeg3.1 1)
      by_cases hd0 : d = 0
      · subst hd0; exact h
      · simpa [hd0] using h
    · have h := deg3CleanComb_sound hp2_q (2 * d) (Or.inr (Or.inr (Or.inl rfl))) (cert.perpAB 2) (cert.deg3Wits0 2)
        (cert.hDeg3.1 2)
      by_cases hd0 : d = 0
      · subst hd0; exact h
      · have h1 : 2 * d ≠ 0 := by omega
        have h2 : 2 * d ≠ d := by omega
        simpa [h1, h2] using h
  refine ⟨hrat, ?_⟩
  refine Submodule.sum_mem _ fun r _ => ?_
  obtain ⟨cA, cB, hLr⟩ := hrat r
  rw [hLr, ratLin_mul_cleanE cert r cA cB]
  exact Submodule.smul_mem _ _ (cleanVstar_le_Vtrap cert (cleanE_mem_Vstar cert r))

/-- Helper: handle a single-place `cleanD p` cubic term! -/
private theorem clean_typeL_single_D {f vt : F2Fun d}
    (hfA : f ∈ ambientSubspace (quadMapOfMasks (d := d) qms))
    (hvt : vt ∈ cleanVtrap cert)
    (p : Fin 3) (L : Fin 3 → Fin d → ZMod 2) (L₃ ℓ₁ ℓ₂ ℓ₄ : Fin d → ZMod 2)
    (heq : f + vt = (∑ r : Fin 3, linForm (L r) * cleanE cert r) +
      linForm L₃ * cleanD cert p + linForm ℓ₁ * linForm ℓ₂ + linForm L₃ * linForm ℓ₄) :
    f ∈ cleanVtrap cert := by
  have hcubic_p2 : linForm (L 0) * quadFunOfMask d (qCombMask qms (cert.e_masks 0)) +
      linForm (L 1) * quadFunOfMask d (qCombMask qms (cert.e_masks 1)) +
      linForm (L 2) * quadFunOfMask d (qCombMask qms (cert.e_masks 2)) +
      linForm L₃ * quadFunOfMask d (qCombMask qms (cert.d_masks ⟨p.val, by have := cert.hs; omega⟩)) ∈
      polySubspace d 2 := by
    have hrew : linForm (L 0) * quadFunOfMask d (qCombMask qms (cert.e_masks 0)) +
        linForm (L 1) * quadFunOfMask d (qCombMask qms (cert.e_masks 1)) +
        linForm (L 2) * quadFunOfMask d (qCombMask qms (cert.e_masks 2)) +
        linForm L₃ * quadFunOfMask d (qCombMask qms (cert.d_masks ⟨p.val, by have := cert.hs; omega⟩)) =
        (f + vt) + linForm ℓ₁ * linForm ℓ₂ + linForm L₃ * linForm ℓ₄ +
        (∑ r : Fin 3, linForm (L r) * (cleanE cert r + quadFunOfMask d (qCombMask qms (cert.e_masks r)))) +
        linForm L₃ * (cleanD cert p + quadFunOfMask d (qCombMask qms (cert.d_masks ⟨p.val, by have := cert.hs; omega⟩))) := by
      rw [heq, Fin.sum_univ_three, Fin.sum_univ_three]
      funext x; simp only [Pi.add_apply, Pi.mul_apply]; have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
    rw [hrew]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_
    · exact ambientSubspace_quadMapOfMasks_le_polySubspace qms
        (Submodule.add_mem _ hfA (cleanVtrap_le_ambient cert hvt))
    · exact mul_polySubspace_le (by omega)
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
    · exact mul_polySubspace_le (by omega)
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
    · exact Submodule.sum_mem _ fun r _ => mul_polySubspace_le (by omega)
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        (affineSubspace_le_polySubspace le_rfl (cleanE_sub_quad_mem_aff cert r))
    · exact mul_polySubspace_le (by omega)
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        (affineSubspace_le_polySubspace le_rfl (cleanD_sub_quad_mem_aff cert p))
  have hL3_in : inDualKernel d (cert.perpAB p) (natOfMask L₃) = true := by
    have h := deg3CleanComb_sound hcubic_p2 (3 * d) (Or.inr (Or.inr (Or.inr rfl)))
      (cert.perpAB p) (cert.deg3WitsSingle p) (cert.hDeg3.2.1 p)
    by_cases hd0 : d = 0
    · subst hd0; exact h
    · have h1 : 3 * d ≠ 0 := by omega
      have h2 : 3 * d ≠ d := by omega
      have h3 : 3 * d ≠ 2 * d := by omega
      simpa [h1, h2, h3] using h
  obtain ⟨cA, cB, hL₃⟩ := mem_ratSpan_of_perpAB cert p hL3_in
  obtain ⟨qp, w', hqp, hred⟩ := ratLin_mul_cleanD cert p cA cB
  rw [hL₃, hred] at heq
  let L' : Fin 3 → Fin d → ZMod 2 := fun r =>
    L r + if r = p then cA • maskOfNat d (cert.ap_vecs p) + cB • maskOfNat d (cert.bp_vecs p) else 0
  have hsumL' : (∑ r : Fin 3, linForm (L' r) * cleanE cert r) =
      (∑ r : Fin 3, linForm (L r) * cleanE cert r) +
      linForm (cA • maskOfNat d (cert.ap_vecs p) + cB • maskOfNat d (cert.bp_vecs p)) * cleanE cert p := by
    have hsplit : ∀ r : Fin 3, linForm (L' r) * cleanE cert r =
        linForm (L r) * cleanE cert r +
        linForm (if r = p then cA • maskOfNat d (cert.ap_vecs p) + cB • maskOfNat d (cert.bp_vecs p) else 0) * cleanE cert r := fun r => by
      dsimp only [L']; rw [linForm_add, add_mul]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_eq_single p]
    · simp only [↓reduceIte]
    · intro r _ hr; simp [hr, linForm_zero]
    · intro hm; exact absurd (Finset.mem_univ p) hm
  have hL'_p2 : (∑ r : Fin 3, linForm (L' r) * cleanE cert r) ∈ polySubspace d 2 := by
    have hrew : (∑ r : Fin 3, linForm (L' r) * cleanE cert r) =
        (f + vt) + qp +
        linForm (cA • maskOfNat d (cert.a_vecs p) + cB • maskOfNat d (cert.b_vecs p)) * linForm (w' + ℓ₄) +
        linForm ℓ₁ * linForm ℓ₂ := by
      rw [heq, hsumL', linForm_add w' ℓ₄]
      funext x; simp only [Pi.add_apply, Pi.mul_apply]; have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
    rw [hrew]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact ambientSubspace_quadMapOfMasks_le_polySubspace qms
        (Submodule.add_mem _ hfA (cleanVtrap_le_ambient cert hvt))
    · exact ambientSubspace_quadMapOfMasks_le_polySubspace qms (cleanVtrap_le_ambient cert hqp)
    · exact mul_polySubspace_le (by omega)
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
    · exact mul_polySubspace_le (by omega)
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
  have hsumL'_Vt : (∑ r : Fin 3, linForm (L' r) * cleanE cert r) ∈ cleanVtrap cert :=
    (clean_deg3_pm0_collapse cert L' hL'_p2).2
  set vt' := vt + qp + ∑ r : Fin 3, linForm (L' r) * cleanE cert r
  have hvt' : vt' ∈ cleanVtrap cert := Submodule.add_mem _ (Submodule.add_mem _ hvt hqp) hsumL'_Vt
  apply clean_typeL_finish cert hfA hvt' p cA cB (w' + ℓ₄) ℓ₁ ℓ₂
  rw [linForm_add w' ℓ₄]
  funext x
  have hx := congrFun heq x
  have hL'x := congrFun hsumL' x
  simp only [Pi.add_apply, Pi.mul_apply, vt'] at hx hL'x ⊢
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [← add_assoc (f x), ← add_assoc (f x) (vt x), hx, hL'x]
  ring_nf; simp [h2]

private theorem mem_xor_span_of_basis {u v c1 c2 x : ℕ}
    (hc1 : c1 = u ∨ c1 = v ∨ c1 = u ^^^ v) (hc2 : c2 = u ∨ c2 = v ∨ c2 = u ^^^ v)
    (hne : c1 ≠ c2) (hx : x = c1 ∨ x = c2 ∨ x = c1 ^^^ c2) :
    x = u ∨ x = v ∨ x = u ^^^ v := by
  have h1 : (u ^^^ v) ^^^ u = v := by rw [Nat.xor_comm u v, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have h2 : (u ^^^ v) ^^^ v = u := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have h3 : u ^^^ (u ^^^ v) = v := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have h4 : v ^^^ (u ^^^ v) = u := by rw [Nat.xor_comm u v, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have h5 : v ^^^ u = u ^^^ v := Nat.xor_comm v u
  rcases hc1 with hc1 | hc1 | hc1 <;> rcases hc2 with hc2 | hc2 | hc2 <;>
    rw [hc1, hc2] at hne hx
  all_goals first
    | exact absurd rfl hne
    | (rcases hx with rfl | rfl | rfl <;> simp only [h1, h2, h3, h4, h5] <;> tauto)

private theorem natOfMask_zero (n : ℕ) : natOfMask (0 : Fin n → ZMod 2) = 0 := by
  apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.zero_testBit]
  by_cases ht : t < n
  · rw [show t = (⟨t, ht⟩ : Fin n).val from rfl, testBit_natOfMask]; simp
  · exact Nat.testBit_lt_two_pow ((natOfMask_lt _).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem natOfMask_single {n : ℕ} (p : Fin n) :
    natOfMask (Pi.single p (1 : ZMod 2)) = 1 <<< p.val := by
  apply Nat.eq_of_testBit_eq; intro t
  by_cases ht : t < n
  · rw [show t = (⟨t, ht⟩ : Fin n).val from rfl, testBit_natOfMask, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases htp : p = ⟨t, ht⟩
    · subst htp; simp
    · have hne : p.val ≠ t := fun h => htp (Fin.ext h)
      simp [Pi.single_eq_of_ne (Ne.symm htp), hne]
  · rw [Nat.testBit_lt_two_pow ((natOfMask_lt _).trans_le (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.one_shiftLeft, Nat.testBit_two_pow]
    exact (decide_eq_false (by have := p.isLt; omega)).symm

private theorem span_basis_symm {a b c1 c2 : ℕ}
    (hc1 : c1 = a ∨ c1 = b ∨ c1 = a ^^^ b) (hc2 : c2 = a ∨ c2 = b ∨ c2 = a ^^^ b)
    (hne : c1 ≠ c2) :
    (a = c1 ∨ a = c2 ∨ a = c1 ^^^ c2) ∧ (b = c1 ∨ b = c2 ∨ b = c1 ^^^ c2) := by
  have h1 : (a ^^^ b) ^^^ a = b := by rw [Nat.xor_comm a b, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have h2 : (a ^^^ b) ^^^ b = a := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have h3 : a ^^^ (a ^^^ b) = b := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have h4 : b ^^^ (a ^^^ b) = a := by rw [Nat.xor_comm a b, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  rcases hc1 with hc1 | hc1 | hc1 <;> rcases hc2 with hc2 | hc2 | hc2 <;>
    rw [hc1, hc2] at hne ⊢
  all_goals first
    | exact absurd rfl hne
    | (simp only [h1, h2, h3, h4]; tauto)

/-- **Type-L Closure for `CleanTier1Cert`:**
`u * v + x₀ * y₀ = f ∈ A` (`u, v ∈ V*`, `x₀, y₀ ∈ V_trap`, `u * v ∉ polySubspace d 2`) ⇒ `f ∈ V_trap`! -/
private theorem clean_typeL_mem_Vtrap {u v x₀ y₀ f : F2Fun d}
    (hu : u ∈ certVstar cert.case1) (hv : v ∈ certVstar cert.case1)
    (hx₀ : x₀ ∈ cleanVtrap cert) (hy₀ : y₀ ∈ cleanVtrap cert)
    (hfA : f ∈ ambientSubspace (quadMapOfMasks (d := d) qms))
    (hg_notp2 : u * v ∉ polySubspace d 2)
    (hsum : u * v + x₀ * y₀ = f) :
    f ∈ cleanVtrap cert := by
  -- Step 1: Strip constants from `u, v, x₀, y₀`.
  obtain ⟨α₁, c₁, w₁, hu_eq⟩ := cleanVstar_decomp cert hu
  obtain ⟨α₂, c₂, w₂, hv_eq⟩ := cleanVstar_decomp cert hv
  obtain ⟨γ₁, δ₁, c₃, w₃, hx_eq⟩ := cleanVtrap_decomp cert hx₀
  obtain ⟨γ₂, δ₂, c₄, w₄, hy_eq⟩ := cleanVtrap_decomp cert hy₀
  let u' := cleanEsum cert α₁ + linForm w₁
  let v' := cleanEsum cert α₂ + linForm w₂
  let x' := cleanEsum cert γ₁ + cleanBsum cert δ₁ + linForm w₃
  let y' := cleanEsum cert γ₂ + cleanBsum cert δ₂ + linForm w₄
  have hu'V : u' ∈ cleanVtrap cert :=
    Submodule.add_mem _ (cleanVstar_le_Vtrap cert (cleanEsum_mem_Vstar cert α₁))
      (Submodule.mem_sup_left (linForm_mem_affineSubspace w₁))
  have hv'V : v' ∈ cleanVtrap cert :=
    Submodule.add_mem _ (cleanVstar_le_Vtrap cert (cleanEsum_mem_Vstar cert α₂))
      (Submodule.mem_sup_left (linForm_mem_affineSubspace w₂))
  have hx'V : x' ∈ cleanVtrap cert :=
    Submodule.add_mem _ (Submodule.add_mem _ (cleanVstar_le_Vtrap cert (cleanEsum_mem_Vstar cert γ₁))
      (cleanBsum_mem_Vtrap cert δ₁)) (Submodule.mem_sup_left (linForm_mem_affineSubspace w₃))
  have hy'V : y' ∈ cleanVtrap cert :=
    Submodule.add_mem _ (Submodule.add_mem _ (cleanVstar_le_Vtrap cert (cleanEsum_mem_Vstar cert γ₂))
      (cleanBsum_mem_Vtrap cert δ₂)) (Submodule.mem_sup_left (linForm_mem_affineSubspace w₄))
  have hconst_prod : ∀ (A B : F2Fun d) (ca cb : ZMod 2),
      (A + constFun ca) * (B + constFun cb) = A * B + (ca • B + cb • A + constFun (ca * cb)) := by
    intro A B ca cb; funext z; simp [constFun]; ring
  have hsh1 : u * v = u' * v' + (c₁ • v' + c₂ • u' + constFun (c₁ * c₂)) := by
    have hu' : u = u' + constFun c₁ := by rw [hu_eq]; funext z; simp only [Pi.add_apply, u']; ring
    have hv' : v = v' + constFun c₂ := by rw [hv_eq]; funext z; simp only [Pi.add_apply, v']; ring
    rw [hu', hv', hconst_prod]
  have hsh2 : x₀ * y₀ = x' * y' + (c₃ • y' + c₄ • x' + constFun (c₃ * c₄)) := by
    have hx' : x₀ = x' + constFun c₃ := by rw [hx_eq]; funext z; simp only [Pi.add_apply, x']; ring
    have hy' : y₀ = y' + constFun c₄ := by rw [hy_eq]; funext z; simp only [Pi.add_apply, y']; ring
    rw [hx', hy', hconst_prod]
  let s_const : F2Fun d :=
    (c₁ • v' + c₂ • u' + constFun (c₁ * c₂)) + (c₃ • y' + c₄ • x' + constFun (c₃ * c₄))
  have hs_const_V : s_const ∈ cleanVtrap cert :=
    Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hv'V) (Submodule.smul_mem _ _ hu'V))
        (Submodule.mem_sup_left (constFun_mem_affineSubspace _)))
      (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hy'V) (Submodule.smul_mem _ _ hx'V))
        (Submodule.mem_sup_left (constFun_mem_affineSubspace _)))
  have huv'_notp2 : u' * v' ∉ polySubspace d 2 := by
    intro hp2; apply hg_notp2; rw [hsh1]
    exact Submodule.add_mem _ hp2
      (ambientSubspace_quadMapOfMasks_le_polySubspace qms (cleanVtrap_le_ambient cert
        (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hv'V) (Submodule.smul_mem _ _ hu'V))
          (Submodule.mem_sup_left (constFun_mem_affineSubspace _)))))
  -- Step 2: Normalize `(α₁, α₂)` and `((γ₁, δ₁), (γ₂, δ₂))` via swap / shear.
  have hnorm_A : ∃ (a₁ a₂ : Fin 3 → ZMod 2) (l₁ l₂ : Fin d → ZMod 2) (shA : F2Fun d),
      (a₁ = 0 ∨ (a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₁ ≠ a₂)) ∧ shA ∈ cleanVtrap cert ∧
      u' * v' = (cleanEsum cert a₁ + linForm l₁) * (cleanEsum cert a₂ + linForm l₂) + shA := by
    by_cases h1 : α₁ = 0
    · exact ⟨α₁, α₂, w₁, w₂, 0, Or.inl h1, Submodule.zero_mem _, by simp [u', v']⟩
    · by_cases h2 : α₂ = 0
      · exact ⟨α₂, α₁, w₂, w₁, 0, Or.inl h2, Submodule.zero_mem _, by simp [u', v', mul_comm]⟩
      · by_cases h12 : α₁ = α₂
        · refine ⟨0, α₂, w₁ + w₂, w₂, v', Or.inl rfl, hv'V, ?_⟩
          have hsum_uv : cleanEsum cert 0 + linForm (w₁ + w₂) = u' + v' := by
            dsimp only [u', v']; rw [h12, linForm_add]
            have h0 : cleanEsum cert 0 = 0 := by simp [cleanEsum]
            rw [h0, zero_add]; funext z; simp only [Pi.add_apply]
            have hz := z2_add_self (cleanEsum cert α₂ z); ring_nf; rw [show (2 : ZMod 2) = 0 from rfl]; simp
          rw [hsum_uv]
          calc u' * v' = u' * v' + (v' + v') := by rw [f2fun_add_self v', add_zero]
            _ = (u' * v' + v' * v') + v' := by rw [f2fun_mul_self v']; ring
            _ = (u' + v') * v' + v' := by ring
        · exact ⟨α₁, α₂, w₁, w₂, 0, Or.inr ⟨h1, h2, h12⟩, Submodule.zero_mem _, by simp [u', v']⟩
  have hnorm_B : ∃ (g₁ : Fin 3 → ZMod 2) (d₁ : Fin cert.s → ZMod 2)
      (g₂ : Fin 3 → ZMod 2) (d₂ : Fin cert.s → ZMod 2)
      (l₃ l₄ : Fin d → ZMod 2) (shB : F2Fun d),
      ((g₁ = 0 ∧ d₁ = 0) ∨ ((g₁, d₁) ≠ (0, 0) ∧ (g₂, d₂) ≠ (0, 0) ∧ (g₁, d₁) ≠ (g₂, d₂))) ∧
      shB ∈ cleanVtrap cert ∧
      x' * y' = (cleanEsum cert g₁ + cleanBsum cert d₁ + linForm l₃) *
                (cleanEsum cert g₂ + cleanBsum cert d₂ + linForm l₄) + shB := by
    by_cases h1 : (γ₁, δ₁) = (0, 0)
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      exact ⟨0, 0, γ₂, δ₂, w₃, w₄, 0, Or.inl ⟨rfl, rfl⟩, Submodule.zero_mem _, by simp [x', y']⟩
    · by_cases h2 : (γ₂, δ₂) = (0, 0)
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨0, 0, γ₁, δ₁, w₄, w₃, 0, Or.inl ⟨rfl, rfl⟩, Submodule.zero_mem _, by simp [x', y', mul_comm]⟩
      · by_cases h12 : (γ₁, δ₁) = (γ₂, δ₂)
        · rcases Prod.mk.inj h12 with ⟨rfl, rfl⟩
          refine ⟨0, 0, γ₁, δ₁, w₃ + w₄, w₄, y', Or.inl ⟨rfl, rfl⟩, hy'V, ?_⟩
          have hsum_xy : cleanEsum cert 0 + cleanBsum cert 0 + linForm (w₃ + w₄) = x' + y' := by
            dsimp only [x', y']; rw [linForm_add]
            have h01 : cleanEsum cert 0 = 0 := by simp [cleanEsum]
            have h02 : cleanBsum cert 0 = 0 := by simp [cleanBsum]
            rw [h01, h02, zero_add, zero_add]; funext z; simp only [Pi.add_apply]
            have h2 : (2 : ZMod 2) = 0 := rfl; have h3 : (3 : ZMod 2) = 1 := rfl; ring_nf; simp [h2]
          rw [hsum_xy]
          calc x' * y' = x' * y' + (y' + y') := by rw [f2fun_add_self y', add_zero]
            _ = (x' * y' + y' * y') + y' := by rw [f2fun_mul_self y']; ring
            _ = (x' + y') * y' + y' := by ring
        · exact ⟨γ₁, δ₁, γ₂, δ₂, w₃, w₄, 0, Or.inr ⟨h1, h2, h12⟩, Submodule.zero_mem _, by simp [x', y']⟩
  obtain ⟨a₁, a₂, l₁, l₂, shA, ha_norm, hshA_V, hshA_eq⟩ := hnorm_A
  obtain ⟨g₁, d₁, g₂, d₂, l₃, l₄, shB, hg_norm, hshB_V, hshB_eq⟩ := hnorm_B
  set U := cleanEsum cert a₁ + linForm l₁
  set V := cleanEsum cert a₂ + linForm l₂
  set X := cleanEsum cert g₁ + cleanBsum cert d₁ + linForm l₃
  set Y := cleanEsum cert g₂ + cleanBsum cert d₂ + linForm l₄
  set sh0 := s_const + shA + shB
  have hsh0_V : sh0 ∈ cleanVtrap cert := Submodule.add_mem _ (Submodule.add_mem _ hs_const_V hshA_V) hshB_V
  have hUV_notp2 : U * V ∉ polySubspace d 2 := by
    intro hp2; apply huv'_notp2; rw [hshA_eq]
    exact Submodule.add_mem _ hp2 (ambientSubspace_quadMapOfMasks_le_polySubspace qms (cleanVtrap_le_ambient cert hshA_V))
  have hUVXY : f + sh0 = U * V + X * Y := by
    rw [← hsum, hsh1, hsh2, hshA_eq, hshB_eq]
    funext z; simp only [Pi.add_apply, sh0, s_const]
    have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
  -- Step 3: Extract `sig4Masks` matching from `deg4(Q(uA1) * Q(uA2)) = deg4(Q(uB1) * Q(uB2))`!
  set uA1 := natOfMask a₁
  set uA2 := natOfMask a₂
  set uB1 := natOfMask g₁ + 8 * natOfMask d₁
  set uB2 := natOfMask g₂ + 8 * natOfMask d₂
  have hsig_eq : sig4Masks d cert.quadsL
      (qCombMask qms (cleanQstarMask cert.e_masks uA1))
      (qCombMask qms (cleanQstarMask cert.e_masks uA2)) =
      sig4Masks d cert.quadsL
        (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks uB1))
        (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks uB2)) := by
    have hdeg4 : ∀ q ∈ cert.quadsL,
        deg4Bit d (qCombMask qms (cleanQstarMask cert.e_masks uA1))
                  (qCombMask qms (cleanQstarMask cert.e_masks uA2)) q.1 q.2.1 q.2.2.1 q.2.2.2 =
        deg4Bit d (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks uB1))
                  (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks uB2)) q.1 q.2.1 q.2.2.1 q.2.2.2 := by
      intro ⟨qa, qb, qc, qe⟩ hq
      have hdist := of_decide_eq_true (List.all_eq_true.mp cert.hQuadsL_dist (qa, qb, qc, qe) hq)
      rcases hdist with ⟨hab, hac, hae, hbc, hbe, hce⟩
      have hcard : 3 < ({qa, qb, qc, qe} : Finset (Fin d)).card := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
        · omega
        · simp [hce]
        · simp [hbc, hbe]
        · simp [hab, hac, hae]
      have hU_aff : U + quadFunOfMask d (qCombMask qms (cleanQstarMask cert.e_masks uA1)) ∈ affineSubspace d := by
        have hrew : U + quadFunOfMask d (qCombMask qms (cleanQstarMask cert.e_masks uA1)) =
            (cleanEsum cert a₁ + quadFunOfMask d (qCombMask qms (cleanQstarMask cert.e_masks uA1))) + linForm l₁ := by
          dsimp only [U]; abel
        rw [hrew]; exact Submodule.add_mem _ (cleanEsum_sub_quad_mem_aff cert a₁) (linForm_mem_affineSubspace l₁)
      have hV_aff : V + quadFunOfMask d (qCombMask qms (cleanQstarMask cert.e_masks uA2)) ∈ affineSubspace d := by
        have hrew : V + quadFunOfMask d (qCombMask qms (cleanQstarMask cert.e_masks uA2)) =
            (cleanEsum cert a₂ + quadFunOfMask d (qCombMask qms (cleanQstarMask cert.e_masks uA2))) + linForm l₂ := by
          dsimp only [V]; abel
        rw [hrew]; exact Submodule.add_mem _ (cleanEsum_sub_quad_mem_aff cert a₂) (linForm_mem_affineSubspace l₂)
      have hX_aff : X + quadFunOfMask d (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks uB1)) ∈ affineSubspace d := by
        rw [cleanQtMask_packAB, qCombMask_xor, quadFunOfMask_xor]
        have hrew : X + (quadFunOfMask d (qCombMask qms (cleanQstarMask cert.e_masks (natOfMask g₁))) +
            quadFunOfMask d (qCombMask qms (cleanDMask cert.d_masks (natOfMask d₁)))) =
            (cleanEsum cert g₁ + quadFunOfMask d (qCombMask qms (cleanQstarMask cert.e_masks (natOfMask g₁)))) +
            (cleanBsum cert d₁ + quadFunOfMask d (qCombMask qms (cleanDMask cert.d_masks (natOfMask d₁)))) +
            linForm l₃ := by dsimp only [X]; ring
        rw [hrew]
        exact Submodule.add_mem _ (Submodule.add_mem _ (cleanEsum_sub_quad_mem_aff cert g₁)
          (cleanBsum_sub_quad_mem_aff cert d₁)) (linForm_mem_affineSubspace l₃)
      have hY_aff : Y + quadFunOfMask d (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks uB2)) ∈ affineSubspace d := by
        rw [cleanQtMask_packAB, qCombMask_xor, quadFunOfMask_xor]
        have hrew : Y + (quadFunOfMask d (qCombMask qms (cleanQstarMask cert.e_masks (natOfMask g₂))) +
            quadFunOfMask d (qCombMask qms (cleanDMask cert.d_masks (natOfMask d₂)))) =
            (cleanEsum cert g₂ + quadFunOfMask d (qCombMask qms (cleanQstarMask cert.e_masks (natOfMask g₂)))) +
            (cleanBsum cert d₂ + quadFunOfMask d (qCombMask qms (cleanDMask cert.d_masks (natOfMask d₂)))) +
            linForm l₄ := by dsimp only [Y]; ring
        rw [hrew]
        exact Submodule.add_mem _ (Submodule.add_mem _ (cleanEsum_sub_quad_mem_aff cert g₂)
          (cleanBsum_sub_quad_mem_aff cert d₂)) (linForm_mem_affineSubspace l₄)
      have hp3 : quadFunOfMask d (qCombMask qms (cleanQstarMask cert.e_masks uA1)) *
          quadFunOfMask d (qCombMask qms (cleanQstarMask cert.e_masks uA2)) +
          quadFunOfMask d (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks uB1)) *
          quadFunOfMask d (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks uB2)) ∈ polySubspace d 3 := by
        set qU := quadFunOfMask d (qCombMask qms (cleanQstarMask cert.e_masks uA1))
        set qV := quadFunOfMask d (qCombMask qms (cleanQstarMask cert.e_masks uA2))
        set qX := quadFunOfMask d (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks uB1))
        set qY := quadFunOfMask d (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks uB2))
        have hrew : qU * qV + qX * qY =
            (f + sh0) +
            (qU * (V + qV) + (U + qU) * qV + (U + qU) * (V + qV)) +
            (qX * (Y + qY) + (X + qX) * qY + (X + qX) * (Y + qY)) := by
          rw [hUVXY]; funext x; simp only [Pi.add_apply, Pi.mul_apply]
          have h2 : (2 : ZMod 2) = 0 := rfl; have h3 : (3 : ZMod 2) = 1 := rfl; ring_nf; simp [h2, h3]
        rw [hrew]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact polySubspace_mono (by omega)
            (ambientSubspace_quadMapOfMasks_le_polySubspace qms (Submodule.add_mem _ hfA (cleanVtrap_le_ambient cert hsh0_V)))
        · refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
          · exact mul_polySubspace_le (by omega) (quadFunOfMask_mem_polySubspace _ _) (affineSubspace_le_polySubspace le_rfl hV_aff)
          · exact mul_polySubspace_le (by omega) (affineSubspace_le_polySubspace le_rfl hU_aff) (quadFunOfMask_mem_polySubspace _ _)
          · exact mul_polySubspace_le (by omega) (affineSubspace_le_polySubspace le_rfl hU_aff) (affineSubspace_le_polySubspace le_rfl hV_aff)
        · refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
          · exact mul_polySubspace_le (by omega) (quadFunOfMask_mem_polySubspace _ _) (affineSubspace_le_polySubspace le_rfl hY_aff)
          · exact mul_polySubspace_le (by omega) (affineSubspace_le_polySubspace le_rfl hX_aff) (quadFunOfMask_mem_polySubspace _ _)
          · exact mul_polySubspace_le (by omega) (affineSubspace_le_polySubspace le_rfl hX_aff) (affineSubspace_le_polySubspace le_rfl hY_aff)
      have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hp3
      rw [map_add, anfCoeffAt_quad_quadFunOfMask_mul hab hac hae hbc hbe hce,
          anfCoeffAt_quad_quadFunOfMask_mul hab hac hae hbc hbe hce] at h0
      exact boolToZ2_inj (z2_eq_of_add_zero h0)
    unfold sig4Masks
    have hfold_eq : ∀ (l : List ((Fin d × Fin d × Fin d × Fin d) × ℕ)) (init : ℕ),
        (∀ p ∈ l, p.1 ∈ cert.quadsL) →
        l.foldl (fun acc ⟨⟨qa, qb, qc, qe⟩, idx⟩ =>
          if deg4Bit d (qCombMask qms (cleanQstarMask cert.e_masks uA1))
              (qCombMask qms (cleanQstarMask cert.e_masks uA2)) qa qb qc qe then acc ^^^ (1 <<< idx) else acc) init =
        l.foldl (fun acc ⟨⟨qa, qb, qc, qe⟩, idx⟩ =>
          if deg4Bit d (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks uB1))
              (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks uB2)) qa qb qc qe then acc ^^^ (1 <<< idx) else acc) init := by
      intro l; induction l with
      | nil => intro _ _; rfl
      | cons p ps ih =>
          rcases p with ⟨q, idx⟩
          intro init hmem
          simp only [List.foldl_cons, hdeg4 q (hmem (q, idx) (List.mem_cons_self ..))]
          exact ih _ (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
    have hmem_zip : ∀ (l : List (Fin d × Fin d × Fin d × Fin d)) (k : ℕ) p, p ∈ l.zipIdx k → p.1 ∈ l := by
      intro l; induction l with
      | nil => intro _ _ h; simp at h
      | cons a tl ih =>
          intro k p h; simp only [List.zipIdx_cons, List.mem_cons] at h
          rcases h with rfl | ht; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ (ih (k + 1) p ht)
    exact hfold_eq _ 0 (hmem_zip cert.quadsL 0)
  -- Linear embeddings for `gl2_rebasis`:
  let embA : (Fin 3 → ZMod 2) →ₗ[ZMod 2] F2Fun d :=
    { toFun := cleanEsum cert
      map_add' := fun x y => by unfold cleanEsum; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ => by rw [Pi.add_apply, add_smul]
      map_smul' := fun r x => by dsimp only [RingHom.id_apply]; unfold cleanEsum; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun p _ => by rw [Pi.smul_apply, smul_assoc] }
  let embB : ((Fin 3 → ZMod 2) × (Fin cert.s → ZMod 2)) →ₗ[ZMod 2] F2Fun d :=
    { toFun := fun p => cleanEsum cert p.1 + cleanBsum cert p.2
      map_add' := fun p q => by
        have h1 : cleanEsum cert (p.1 + q.1) = cleanEsum cert p.1 + cleanEsum cert q.1 := embA.map_add p.1 q.1
        have h2 : cleanBsum cert (p.2 + q.2) = cleanBsum cert p.2 + cleanBsum cert q.2 := by
          unfold cleanBsum; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by rw [Pi.add_apply, add_smul]
        change cleanEsum cert (p.1 + q.1) + cleanBsum cert (p.2 + q.2) = _; rw [h1, h2]; abel
      map_smul' := fun r p => by
        dsimp only [RingHom.id_apply]
        have h1 : cleanEsum cert (r • p.1) = r • cleanEsum cert p.1 := embA.map_smul r p.1
        have h2 : cleanBsum cert (r • p.2) = r • cleanBsum cert p.2 := by
          unfold cleanBsum; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_assoc]
        change cleanEsum cert (r • p.1) + cleanBsum cert (r • p.2) = _; rw [h1, h2, smul_add] }
  have hEsum_mul : ∀ (w : Fin d → ZMod 2) (α : Fin 3 → ZMod 2),
      linForm w * cleanEsum cert α = ∑ p : Fin 3, linForm (α p • w) * cleanE cert p := by
    intro w α; unfold cleanEsum; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [linForm_smul, smul_mul_assoc, mul_smul_comm]
  -- Canonicalize any independent pair `(u, v)` in `Fin (2^(3+s))` to `(c1, c2)` with `0 < c1 < c2`, `c1 < c1 ^^^ c2`!
  have hcanonB : ∀ u v : ℕ, 0 < u → 0 < v → u ≠ v → u < 2 ^ (3 + cert.s) → v < 2 ^ (3 + cert.s) →
      ∃ c1 c2 : ℕ, 0 < c1 ∧ c1 < c2 ∧ c2 < 2 ^ (3 + cert.s) ∧ c2 < (c1 ^^^ c2) ∧
        (c1 = u ∨ c1 = v ∨ c1 = u ^^^ v) ∧ (c2 = u ∨ c2 = v ∨ c2 = u ^^^ v) ∧ c1 ≠ c2 ∧
        sig4Masks d cert.quadsL (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks c1))
          (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks c2)) =
        sig4Masks d cert.quadsL (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks u))
          (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks v)) := by
    intro u v hu0 hv0 huv hult hvlt
    set w := u ^^^ v
    have hw0 : 0 < w := Nat.pos_of_ne_zero fun h0 => huv (by
      have h1 := congrArg (· ^^^ v) h0
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at h1; exact h1)
    have hwlt : w < 2 ^ (3 + cert.s) := Nat.xor_lt_two_pow hult hvlt
    have huw : u ≠ w := fun h => by
      have h1 := congrArg (· ^^^ u) h
      dsimp only [w] at h1
      rw [Nat.xor_self, Nat.xor_comm u v, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h1; omega
    have hvw : v ≠ w := fun h => by
      have h1 := congrArg (· ^^^ v) h
      dsimp only [w] at h1
      rw [Nat.xor_self, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h1; omega
    have hsig_same : ∀ x y : ℕ, (x = u ∨ x = v ∨ x = w) → (y = u ∨ y = v ∨ y = w) → x ≠ y →
        sig4Masks d cert.quadsL (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks x))
          (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks y)) =
        sig4Masks d cert.quadsL (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks u))
          (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks v)) := by
      intro x y hx hy hxy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · rfl
      · simp only [w, cleanQtMask_xor, qCombMask_xor, sig4Masks_xor_right, sig4Masks_self, Nat.zero_xor]
      · exact sig4Masks_symm ..
      · exact absurd rfl hxy
      · simp only [w, cleanQtMask_xor, qCombMask_xor, sig4Masks_xor_right, sig4Masks_self, Nat.xor_zero]
        exact sig4Masks_symm ..
      · simp only [w, cleanQtMask_xor, qCombMask_xor, sig4Masks_xor_left, sig4Masks_self, Nat.zero_xor]
        exact sig4Masks_symm ..
      · simp only [w, cleanQtMask_xor, qCombMask_xor, sig4Masks_xor_left, sig4Masks_self, Nat.xor_zero]
      · exact absurd rfl hxy
    -- Sort `{u, v, w}` and pick the two smallest!
    by_cases h1 : u < v
    · by_cases h2 : v < w
      · exact ⟨u, v, hu0, h1, hvlt, by omega, Or.inl rfl, Or.inr (Or.inl rfl), huv, rfl⟩
      · by_cases h3 : u < w
        · refine ⟨u, w, hu0, h3, hwlt, ?_, Or.inl rfl, Or.inr (Or.inr rfl), huw, hsig_same u w (Or.inl rfl) (Or.inr (Or.inr rfl)) huw⟩
          have : u ^^^ w = v := by simp [w, ← Nat.xor_assoc]
          omega
        · refine ⟨w, u, hw0, by omega, hult, ?_, Or.inr (Or.inr rfl), Or.inl rfl, Ne.symm huw, hsig_same w u (Or.inr (Or.inr rfl)) (Or.inl rfl) (Ne.symm huw)⟩
          have : w ^^^ u = v := by simp [w, Nat.xor_comm u v, Nat.xor_assoc]
          omega
    · by_cases h2 : u < w
      · refine ⟨v, u, hv0, by omega, hult, ?_, Or.inr (Or.inl rfl), Or.inl rfl, Ne.symm huv, sig4Masks_symm ..⟩
        have : v ^^^ u = w := Nat.xor_comm v u
        omega
      · by_cases h3 : v < w
        · refine ⟨v, w, hv0, h3, hwlt, ?_, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hvw, hsig_same v w (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hvw⟩
          have : v ^^^ w = u := by simp [w, Nat.xor_comm u v, ← Nat.xor_assoc]
          omega
        · refine ⟨w, v, hw0, by omega, hvlt, ?_, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Ne.symm hvw, hsig_same w v (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Ne.symm hvw)⟩
          have : w ^^^ v = u := by simp [w, Nat.xor_assoc]
          omega
  -- Helper converting `u = packAB g d` membership in `{uB1, uB2, uB1 ^^^ uB2}` back to `(g, d) ∈ {(g1,d1), (g2,d2), (g1+g2, d1+d2)}`!
  have hunpack_eq : ∀ (g : Fin 3 → ZMod 2) (dd : Fin cert.s → ZMod 2) (k : ℕ),
      natOfMask g + 8 * natOfMask dd = k →
      g = maskOfNat 3 (k % 8) ∧ dd = maskOfNat cert.s (k / 8) := by
    intro g dd k hk
    have hg := natOfMask_lt g
    have h8 : 2 ^ 3 = 8 := by decide
    rw [h8] at hg
    have hmod : natOfMask g = k % 8 := by omega
    have hdiv : natOfMask dd = k / 8 := by omega
    exact ⟨by rw [← maskOfNat_natOfMask g, hmod], by rw [← maskOfNat_natOfMask dd, hdiv]⟩
  have hpack_xor : ∀ (g1 g2 : Fin 3 → ZMod 2) (d1 d2 : Fin cert.s → ZMod 2),
      (natOfMask g1 + 8 * natOfMask d1) ^^^ (natOfMask g2 + 8 * natOfMask d2) =
      natOfMask (g1 + g2) + 8 * natOfMask (d1 + d2) := by
    intro g1 g2 d1 d2
    have hnx : ∀ {n : ℕ} (x y : Fin n → ZMod 2), natOfMask (x + y) = natOfMask x ^^^ natOfMask y := by
      intro n x y; apply Nat.eq_of_testBit_eq; intro t
      by_cases ht : t < n
      · rw [Nat.testBit_xor, show t = (⟨t, ht⟩ : Fin n).val from rfl,
            testBit_natOfMask, testBit_natOfMask, testBit_natOfMask, Pi.add_apply]
        rcases z2_eq_0_or_1 (x ⟨t, ht⟩) with h1 | h1 <;> rcases z2_eq_0_or_1 (y ⟨t, ht⟩) with h2 | h2 <;> simp [h1, h2]
      · rw [Nat.testBit_xor,
            Nat.testBit_lt_two_pow ((natOfMask_lt _).trans_le (Nat.pow_le_pow_right (by omega) (by omega))),
            Nat.testBit_lt_two_pow ((natOfMask_lt _).trans_le (Nat.pow_le_pow_right (by omega) (by omega))),
            Nat.testBit_lt_two_pow ((natOfMask_lt _).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
    rw [hnx, hnx]
    have hadd_xor : ∀ a b : ℕ, a < 8 → a + 8 * b = a ^^^ (b <<< 3) := by
      intro a b ha
      have h8b : 8 * b = b * 2 ^ 3 := by ring
      have hsh : b <<< 3 = 8 * b := by rw [Nat.shiftLeft_eq]; ring
      rw [hsh]; apply Nat.eq_of_testBit_eq; intro t
      by_cases ht : t < 3
      · have hbf : (8 * b).testBit t = false := by
          rw [← hsh, Nat.testBit_shiftLeft]; simp [show ¬ 3 ≤ t by omega]
        rw [Nat.testBit_xor, hbf, Bool.xor_false]
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hdvd : 2 ^ t ∣ 8 := by interval_cases t <;> decide
        rcases hdvd with ⟨q, hq⟩
        have hqe : (q * b) % 2 = 0 := by
          rw [Nat.mul_mod]
          have : q % 2 = 0 := by interval_cases t <;> omega
          rw [this]; simp
        have hr : 8 * b = 2 ^ t * (q * b) := by rw [hq]; ring
        rw [hr, Nat.add_mul_div_left _ _ (Nat.two_pow_pos t)]; simp [Nat.add_mod, hqe]
      · have haf : a.testBit t = false := by
          have h3 : 3 ≤ t := by omega
          have h8 : 8 ≤ 2 ^ t := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) h3)
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ha h8)
        rw [Nat.testBit_xor, haf, Bool.false_xor]
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hge : 8 ∣ 2 ^ t := by
          have : 2 ^ t = 8 * 2 ^ (t - 3) := by rw [show (8 : ℕ) = 2 ^ 3 by decide, ← Nat.pow_add]; congr 1; omega
          exact ⟨2 ^ (t - 3), this⟩
        have hdiv_eq : (a + 8 * b) / 2 ^ t = (8 * b) / 2 ^ t := by
          have h1 : (a + 8 * b) / 8 = b := by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
          have h2 : (8 * b) / 8 = b := Nat.mul_div_right b (by omega)
          have hpow : 2 ^ t = 8 * 2 ^ (t - 3) := by rw [show (8 : ℕ) = 2 ^ 3 by decide, ← Nat.pow_add]; congr 1; omega
          rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h1, h2]
        rw [hdiv_eq]
    have hg1 := natOfMask_lt g1; have hg2 := natOfMask_lt g2
    have hxor_lt : natOfMask g1 ^^^ natOfMask g2 < 2 ^ 3 := Nat.xor_lt_two_pow hg1 hg2
    have h8 : 2 ^ 3 = 8 := rfl; rw [h8] at hg1 hg2 hxor_lt
    rw [hadd_xor _ _ hg1, hadd_xor _ _ hg2, hadd_xor _ _ hxor_lt]
    apply Nat.eq_of_testBit_eq; intro t
    simp only [Nat.testBit_xor, Nat.testBit_shiftLeft]
    by_cases ht : 3 ≤ t
    · simp only [ht, decide_true, Bool.true_and]
      cases (natOfMask g1).testBit t <;> cases (natOfMask g2).testBit t <;>
        cases (natOfMask d1).testBit (t - 3) <;> cases (natOfMask d2).testBit (t - 3) <;> decide
    · simp [ht]
  have hsig4 := checkCleanSig4_sound cert.hSig4
  -- Step 4: Case split on `ha_norm` (`a₁ = 0` vs `a₁, a₂` independent)!
  rcases ha_norm with rfl | ⟨ha1, ha2, ha12⟩
  · -- **Case A (`a₁ = 0`):** `sig4(a₁, a₂) = 0`!
    have hsigB0 : sig4Masks d cert.quadsL
        (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks uB1))
        (qCombMask qms (cleanQtMask cert.e_masks cert.d_masks uB2)) = 0 := by
      rw [← hsig_eq]
      have hn0 : uA1 = 0 := by
        dsimp only [uA1]; apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.zero_testBit]
        by_cases ht : t < 3
        · rw [show t = (⟨t, ht⟩ : Fin 3).val from rfl, testBit_natOfMask]; simp
        · exact Nat.testBit_lt_two_pow ((natOfMask_lt _).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [hn0]; simp [cleanQstarMask, qCombMask_zero, sig4Masks_zero_left]
    rcases hg_norm with ⟨rfl, rfl⟩ | ⟨hb1, hb2, hb12⟩
    · -- **Branch A1 (`a₁ = 0, g₁ = 0, d₁ = 0`):**
      have ha2_ne : a₂ ≠ 0 := by
        intro h0; apply hUV_notp2
        simp only [U, V, h0, cleanEsum, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
        exact mul_polySubspace_le (by omega)
          (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
          (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
      let L : Fin 3 → Fin d → ZMod 2 := fun r => a₂ r • l₁ + g₂ r • l₃
      have hexpand : f + sh0 = (∑ r : Fin 3, linForm (L r) * cleanE cert r) +
          linForm l₃ * cleanBsum cert d₂ + linForm l₁ * linForm l₂ + linForm l₃ * linForm l₄ := by
        rw [hUVXY]
        have hU : U = linForm l₁ := by simp [U, cleanEsum]
        have hX : X = linForm l₃ := by simp [X, cleanEsum, cleanBsum]
        rw [hU, hX]
        simp only [V, Y, L, linForm_add, add_mul, Finset.sum_add_distrib, ← hEsum_mul]
        ring
      by_cases hd0 : d₂ = 0
      · -- `d₂ = 0`: `dm = 0` collapse!
        rw [hd0] at hexpand
        simp only [cleanBsum, Pi.zero_apply, zero_smul, Finset.sum_const_zero, mul_zero, add_zero] at hexpand
        have hL_p2 : (∑ r : Fin 3, linForm (L r) * cleanE cert r) ∈ polySubspace d 2 := by
          have hrew : (∑ r : Fin 3, linForm (L r) * cleanE cert r) =
              (f + sh0) + linForm l₁ * linForm l₂ + linForm l₃ * linForm l₄ := by
            rw [hexpand]; funext z; simp only [Pi.add_apply]; have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
          rw [hrew]
          refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
          · exact ambientSubspace_quadMapOfMasks_le_polySubspace qms
              (Submodule.add_mem _ hfA (cleanVtrap_le_ambient cert hsh0_V))
          · exact mul_polySubspace_le (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
              (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
          · exact mul_polySubspace_le (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
              (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        obtain ⟨hL_rat, hL_Vt⟩ := clean_deg3_pm0_collapse cert L hL_p2
        have hex_p : ∃ p : Fin 3, a₂ p = 1 := by
          by_contra hall; push Not at hall; apply ha2_ne; funext r
          rcases z2_eq_0_or_1 (a₂ r) with h0 | h1; exact h0; exact absurd h1 (hall r)
        obtain ⟨p, hp⟩ := hex_p
        obtain ⟨cA, cB, hLp⟩ := hL_rat p
        set sh1 := sh0 + ∑ r : Fin 3, linForm (L r) * cleanE cert r
        have hsh1_V : sh1 ∈ cleanVtrap cert := Submodule.add_mem _ hsh0_V hL_Vt
        have hquad : f + sh1 = linForm l₁ * linForm l₂ + linForm l₃ * linForm l₄ := by
          funext z; have hz := congrFun hexpand z; simp only [Pi.add_apply, Pi.mul_apply, sh1] at hz ⊢
          have h2 : (2 : ZMod 2) = 0 := rfl
          rw [← add_assoc, hz]; ring_nf; simp [h2]
        rcases z2_eq_0_or_1 (g₂ p) with hg2p | hg2p
        · have hl1 : l₁ = cA • maskOfNat d (cert.a_vecs p) + cB • maskOfNat d (cert.b_vecs p) := by
            simpa [L, hp, hg2p] using hLp
          rw [hl1] at hquad
          exact clean_typeL_finish cert hfA hsh1_V p cA cB l₂ l₃ l₄ hquad
        · have hl13 : l₁ + l₃ = cA • maskOfNat d (cert.a_vecs p) + cB • maskOfNat d (cert.b_vecs p) := by
            simpa [L, hp, hg2p] using hLp
          apply clean_typeL_finish cert hfA hsh1_V p cA cB l₄ l₁ (l₂ + l₄)
          rw [hquad, ← hl13, linForm_add, linForm_add]
          funext z; simp only [Pi.add_apply, Pi.mul_apply]; have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
      · by_cases hd1 : ∃ p : Fin 3, d₂ = Pi.single ⟨p.val, by have := cert.hs; omega⟩ 1
        · obtain ⟨p, hp_eq⟩ := hd1
          rw [hp_eq] at hexpand
          have hB_single : cleanBsum cert (Pi.single ⟨p.val, by have := cert.hs; omega⟩ 1) = cleanD cert p := by
            unfold cleanBsum; rw [Finset.sum_eq_single ⟨p.val, by have := cert.hs; omega⟩]
            · simp [cleanB, p.isLt]
            · intro k _ hk; simp [Pi.single_eq_of_ne hk]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [hB_single] at hexpand
          exact clean_typeL_single_D cert hfA hsh0_V p L l₃ l₁ l₂ l₄ hexpand
        · -- `d₂` not `0` and not a single `d_p` (`p < 3`): `deg3WitsOther` forces `l₃ = 0`, contradicting `hUV_notp2`!
          push Not at hd1
          have hb_pos : 0 < natOfMask d₂ := Nat.pos_of_ne_zero fun h0 => hd0 (by
            rw [← maskOfNat_natOfMask d₂, h0]; funext k; simp [maskOfNat, boolToZ2])
          have hne_single : ∀ p : Fin 3, natOfMask d₂ ≠ 1 <<< p.val := by
            intro p heq; apply hd1 p
            rw [← maskOfNat_natOfMask d₂, heq]; funext k
            by_cases hk : k = ⟨p.val, by have := cert.hs; omega⟩
            · subst hk; simp [maskOfNat, Nat.one_shiftLeft, boolToZ2]
            · have hne : p.val ≠ k.val := fun h => hk (Fin.ext h.symm)
              simp [maskOfNat, Nat.one_shiftLeft, hne, boolToZ2, Pi.single_eq_of_ne hk]
          have hne1 : natOfMask d₂ ≠ 1 := by simpa using hne_single 0
          have hne2 : natOfMask d₂ ≠ 2 := by simpa using hne_single 1
          have hne4 : natOfMask d₂ ≠ 4 := by simpa using hne_single 2
          have hcubic_p2 : linForm (L 0) * quadFunOfMask d (qCombMask qms (cert.e_masks 0)) +
              linForm (L 1) * quadFunOfMask d (qCombMask qms (cert.e_masks 1)) +
              linForm (L 2) * quadFunOfMask d (qCombMask qms (cert.e_masks 2)) +
              linForm l₃ * quadFunOfMask d (qCombMask qms (cleanDMask cert.d_masks (natOfMask d₂))) ∈
              polySubspace d 2 := by
            have hrew : linForm (L 0) * quadFunOfMask d (qCombMask qms (cert.e_masks 0)) +
                linForm (L 1) * quadFunOfMask d (qCombMask qms (cert.e_masks 1)) +
                linForm (L 2) * quadFunOfMask d (qCombMask qms (cert.e_masks 2)) +
                linForm l₃ * quadFunOfMask d (qCombMask qms (cleanDMask cert.d_masks (natOfMask d₂))) =
                (f + sh0) + linForm l₁ * linForm l₂ + linForm l₃ * linForm l₄ +
                (∑ r : Fin 3, linForm (L r) * (cleanE cert r + quadFunOfMask d (qCombMask qms (cert.e_masks r)))) +
                linForm l₃ * (cleanBsum cert d₂ + quadFunOfMask d (qCombMask qms (cleanDMask cert.d_masks (natOfMask d₂)))) := by
              rw [hexpand, Fin.sum_univ_three, Fin.sum_univ_three]
              funext x; simp only [Pi.add_apply, Pi.mul_apply]; have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
            rw [hrew]
            refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_
            · exact ambientSubspace_quadMapOfMasks_le_polySubspace qms
                (Submodule.add_mem _ hfA (cleanVtrap_le_ambient cert hsh0_V))
            · exact mul_polySubspace_le (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
                (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
            · exact mul_polySubspace_le (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
                (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
            · exact Submodule.sum_mem _ fun r _ => mul_polySubspace_le (by omega)
                (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
                (affineSubspace_le_polySubspace le_rfl (cleanE_sub_quad_mem_aff cert r))
            · exact mul_polySubspace_le (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
                (affineSubspace_le_polySubspace le_rfl (cleanBsum_sub_quad_mem_aff cert d₂))
          have hl3_in : inDualKernel d ((List.range d).map (fun k => 1 <<< k)) (natOfMask l₃) = true := by
            have h := deg3CleanComb_sound hcubic_p2 (3 * d) (Or.inr (Or.inr (Or.inr rfl)))
              ((List.range d).map (fun k => 1 <<< k)) (cert.deg3WitsOther ⟨natOfMask d₂, natOfMask_lt d₂⟩)
              (cert.hDeg3.2.2 ⟨natOfMask d₂, natOfMask_lt d₂⟩ hb_pos hne1 hne2 hne4)
            by_cases hd0' : d = 0
            · subst hd0'; exact h
            · have h1 : 3 * d ≠ 0 := by omega
              have h2 : 3 * d ≠ d := by omega
              have h3 : 3 * d ≠ 2 * d := by omega
              simpa [h1, h2, h3] using h
          have hl3_0 : l₃ = 0 := eq_zero_of_all_unit_dual hl3_in
          have hX0 : X = 0 := by simp [X, hl3_0, cleanEsum, cleanBsum, linForm_zero]
          rw [hX0, zero_mul, add_zero] at hUVXY
          exact absurd (hUVXY ▸ ambientSubspace_quadMapOfMasks_le_polySubspace qms
            (Submodule.add_mem _ hfA (cleanVtrap_le_ambient cert hsh0_V))) hUV_notp2
    · -- **Branch A2 (`a₁ = 0`, `(g₁, d₁), (g₂, d₂)` independent with `sig4 = 0`):**
      have huB1_pos : 0 < uB1 := Nat.pos_of_ne_zero fun h0 => hb1 (by
        obtain ⟨h1, h2⟩ := hunpack_eq g₁ d₁ 0 h0
        exact Prod.ext (by rw [h1]; funext i; simp [maskOfNat, boolToZ2])
          (by rw [h2]; funext i; simp [maskOfNat, boolToZ2]))
      have huB2_pos : 0 < uB2 := Nat.pos_of_ne_zero fun h0 => hb2 (by
        obtain ⟨h1, h2⟩ := hunpack_eq g₂ d₂ 0 h0
        exact Prod.ext (by rw [h1]; funext i; simp [maskOfNat, boolToZ2])
          (by rw [h2]; funext i; simp [maskOfNat, boolToZ2]))
      have huB12_ne : uB1 ≠ uB2 := fun h => hb12 (by
        have hg1 := natOfMask_lt g₁; have hg2 := natOfMask_lt g₂
        have h8 : 2 ^ 3 = 8 := rfl; rw [h8] at hg1 hg2
        have hgm : natOfMask g₁ = natOfMask g₂ := by omega
        have hdm : natOfMask d₁ = natOfMask d₂ := by omega
        exact Prod.ext (by rw [← maskOfNat_natOfMask g₁, ← maskOfNat_natOfMask g₂, hgm])
          (by rw [← maskOfNat_natOfMask d₁, ← maskOfNat_natOfMask d₂, hdm]))
      obtain ⟨c1, c2, hc1_pos, hc12, hc2_lt, hcan, hc1_sp, hc2_sp, hc12_ne, hcsig⟩ :=
        hcanonB uB1 uB2 huB1_pos huB2_pos huB12_ne (packAB_lt cert g₁ d₁) (packAB_lt cert g₂ d₂)
      have hz := (hsig4.2 c1 c2 hc1_pos hc12 hc2_lt hcan).1 (hcsig.trans hsigB0)
      -- From `isCleanZeroPlane c1 c2 = true`, `∃ p < 3` such that `span{c1, c2} = span{e_p, d_p}`!
      have hex_p : ∃ p : Fin 3,
          ((Pi.single p 1, (0 : Fin cert.s → ZMod 2)) = (g₁, d₁) ∨
           (Pi.single p 1, (0 : Fin cert.s → ZMod 2)) = (g₂, d₂) ∨
           (Pi.single p 1, (0 : Fin cert.s → ZMod 2)) = (g₁, d₁) + (g₂, d₂)) ∧
          (((0 : Fin 3 → ZMod 2), Pi.single ⟨p.val, by have := cert.hs; omega⟩ 1) = (g₁, d₁) ∨
           ((0 : Fin 3 → ZMod 2), Pi.single ⟨p.val, by have := cert.hs; omega⟩ 1) = (g₂, d₂) ∨
           ((0 : Fin 3 → ZMod 2), Pi.single ⟨p.val, by have := cert.hs; omega⟩ 1) = (g₁, d₁) + (g₂, d₂)) := by
        have hmem_span_to_pair : ∀ x : ℕ,
            (x = c1 ∨ x = c2 ∨ x = c1 ^^^ c2) → (x = uB1 ∨ x = uB2 ∨ x = uB1 ^^^ uB2) :=
          fun _ hx => mem_xor_span_of_basis hc1_sp hc2_sp hc12_ne hx
        have h3cases : ∃ p : Fin 3,
            (1 <<< p.val = c1 ∨ 1 <<< p.val = c2 ∨ 1 <<< p.val = c1 ^^^ c2) ∧
            (1 <<< (3 + p.val) = c1 ∨ 1 <<< (3 + p.val) = c2 ∨ 1 <<< (3 + p.val) = c1 ^^^ c2) := by
          unfold isCleanZeroPlane at hz
          have hfin_check : ∀ (ep dp a b : ℕ), ep > 0 → dp > 0 → ep ≠ dp →
              0 < a → a < b → (a &&& (ep ||| dp) == a) = true → (b &&& (ep ||| dp) == b) = true →
              (∀ t, t = 0 ∨ t = ep ∨ t = dp ∨ t = ep ^^^ dp ↔ (t &&& (ep ||| dp) == t) = true) →
              (ep = a ∨ ep = b ∨ ep = a ^^^ b) ∧ (dp = a ∨ dp = b ∨ dp = a ^^^ b) := by
            intro ep dp a b _ _ _ ha0 hab ha hb hchar
            have ha' : a = ep ∨ a = dp ∨ a = ep ^^^ dp := by
              rcases (hchar a).mpr ha with rfl | h; omega; exact h
            have hb' : b = ep ∨ b = dp ∨ b = ep ^^^ dp := by
              rcases (hchar b).mpr hb with rfl | h; omega; exact h
            exact span_basis_symm ha' hb' (by omega)
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hz
          have hsub64 : ∀ p : Fin 3, ∀ t : ℕ,
              (t = 0 ∨ t = 1 <<< p.val ∨ t = 1 <<< (3 + p.val) ∨ t = (1 <<< p.val) ^^^ (1 <<< (3 + p.val))) ↔
              (t &&& ((1 <<< p.val) ||| (1 <<< (3 + p.val))) == t) = true := by
            intro p t
            have hle64 : (t &&& ((1 <<< p.val) ||| (1 <<< (3 + p.val))) == t) = true → t < 64 := by
              intro ht; rw [beq_iff_eq] at ht
              have hle : t ≤ (1 <<< p.val) ||| (1 <<< (3 + p.val)) := by
                rw [← ht]; exact Nat.and_le_right
              have hlt64 : (1 <<< p.val) ||| (1 <<< (3 + p.val)) < 64 := by fin_cases p <;> decide
              omega
            constructor
            · intro h; fin_cases p <;> rcases h with rfl | rfl | rfl | rfl <;> decide
            · intro ht
              have h64 : t < 64 := hle64 ht
              have hdec : ∀ (p0 : Fin 3) (t0 : Fin 64),
                  (t0.val &&& ((1 <<< p0.val) ||| (1 <<< (3 + p0.val))) == t0.val) = true →
                  t0.val = 0 ∨ t0.val = 1 <<< p0.val ∨ t0.val = 1 <<< (3 + p0.val) ∨
                    t0.val = (1 <<< p0.val) ^^^ (1 <<< (3 + p0.val)) := by decide +kernel
              exact hdec p ⟨t, h64⟩ ht
          rcases hz with (⟨h0a, h0b⟩ | ⟨h1a, h1b⟩) | ⟨h2a, h2b⟩
          · exact ⟨0, hfin_check (1 <<< 0) (1 <<< 3) c1 c2 (by decide) (by decide) (by decide) hc1_pos hc12 h0a h0b (hsub64 0)⟩
          · exact ⟨1, hfin_check (1 <<< 1) (1 <<< 4) c1 c2 (by decide) (by decide) (by decide) hc1_pos hc12 h1a h1b (hsub64 1)⟩
          · exact ⟨2, hfin_check (1 <<< 2) (1 <<< 5) c1 c2 (by decide) (by decide) (by decide) hc1_pos hc12 h2a h2b (hsub64 2)⟩
        obtain ⟨p, hp1, hp2⟩ := h3cases
        have hlift : ∀ (g : Fin 3 → ZMod 2) (dd : Fin cert.s → ZMod 2),
            natOfMask g + 8 * natOfMask dd = uB1 ∨
            natOfMask g + 8 * natOfMask dd = uB2 ∨
            natOfMask g + 8 * natOfMask dd = uB1 ^^^ uB2 →
            (g, dd) = (g₁, d₁) ∨ (g, dd) = (g₂, d₂) ∨ (g, dd) = (g₁, d₁) + (g₂, d₂) := by
          intro g dd hor
          have hpair_eq : ∀ g' d', natOfMask g + 8 * natOfMask dd = natOfMask g' + 8 * natOfMask d' →
              (g, dd) = (g', d') := fun g' d' heq => by
            have hg := natOfMask_lt g; have hg' := natOfMask_lt g'
            have h8 : 2 ^ 3 = 8 := rfl; rw [h8] at hg hg'
            have hmg : natOfMask g = natOfMask g' := by omega
            have hmd : natOfMask dd = natOfMask d' := by omega
            exact Prod.ext (by rw [← maskOfNat_natOfMask g, ← maskOfNat_natOfMask g', hmg])
              (by rw [← maskOfNat_natOfMask dd, ← maskOfNat_natOfMask d', hmd])
          rcases hor with h | h | h
          · exact Or.inl (hpair_eq g₁ d₁ h)
          · exact Or.inr (Or.inl (hpair_eq g₂ d₂ h))
          · rw [hpack_xor] at h; exact Or.inr (Or.inr (hpair_eq (g₁ + g₂) (d₁ + d₂) h))
        have hnat_ep : natOfMask (Pi.single p (1 : ZMod 2)) + 8 * natOfMask (0 : Fin cert.s → ZMod 2) = 1 <<< p.val := by
          rw [natOfMask_zero, natOfMask_single]; omega
        have hnat_dp : natOfMask (0 : Fin 3 → ZMod 2) + 8 * natOfMask (Pi.single (⟨p.val, by have := p.isLt; have := cert.hs; omega⟩ : Fin cert.s) (1 : ZMod 2)) =
            1 <<< (3 + p.val) := by
          rw [natOfMask_zero, natOfMask_single]; dsimp only
          rw [zero_add, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.pow_add]
        refine ⟨p, hlift _ _ (hnat_ep.symm ▸ hmem_span_to_pair _ hp1),
          hlift _ _ (hnat_dp.symm ▸ hmem_span_to_pair _ hp2)⟩
      obtain ⟨p, hp1, hp2⟩ := hex_p
      have hne : (Pi.single p (1 : ZMod 2), (0 : Fin cert.s → ZMod 2)) ≠
          ((0 : Fin 3 → ZMod 2), Pi.single ⟨p.val, by have := cert.hs; omega⟩ 1) := by
        intro h; have h1 := congrFun (Prod.mk.inj h).1 p; simp at h1
      obtain ⟨l₃', l₄', shR, hshR_cases, hre⟩ :=
        gl2_rebasis embB (g₁, d₁) (g₂, d₂) (Pi.single p 1, 0) (0, Pi.single ⟨p.val, by have := cert.hs; omega⟩ 1)
          l₃ l₄ hp1 hp2 hne
      have hshR_V : shR ∈ cleanVtrap cert := by
        rcases hshR_cases with rfl | rfl | rfl
        · exact Submodule.zero_mem _
        · exact Submodule.add_mem _ (Submodule.add_mem _ (cleanVstar_le_Vtrap cert (cleanEsum_mem_Vstar cert g₁))
            (cleanBsum_mem_Vtrap cert d₁)) (Submodule.mem_sup_left (linForm_mem_affineSubspace l₃))
        · exact Submodule.add_mem _ (Submodule.add_mem _ (cleanVstar_le_Vtrap cert (cleanEsum_mem_Vstar cert g₂))
            (cleanBsum_mem_Vtrap cert d₂)) (Submodule.mem_sup_left (linForm_mem_affineSubspace l₄))
      have hEp : embB (Pi.single p 1, 0) = cleanE cert p := by
        change cleanEsum cert (Pi.single p 1) + cleanBsum cert 0 = _
        have h0 : cleanBsum cert 0 = 0 := by simp [cleanBsum]
        rw [h0, add_zero]; unfold cleanEsum; simp
      have hDp : embB (0, Pi.single ⟨p.val, by have := cert.hs; omega⟩ 1) = cleanD cert p := by
        change cleanEsum cert 0 + cleanBsum cert (Pi.single ⟨p.val, by have := cert.hs; omega⟩ 1) = _
        have h0 : cleanEsum cert 0 = 0 := by simp [cleanEsum]
        rw [h0, zero_add]; unfold cleanBsum
        rw [Finset.sum_eq_single ⟨p.val, by have := cert.hs; omega⟩]
        · simp [cleanB, p.isLt]
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hEp, hDp] at hre
      let L : Fin 3 → Fin d → ZMod 2 := fun r =>
        a₂ r • l₁ + if r = p then maskOfNat d (cert.ap_vecs p) + maskOfNat d (cert.bp_vecs p) + l₄' else 0
      have hL_sum : (∑ r : Fin 3, linForm (L r) * cleanE cert r) =
          linForm l₁ * cleanEsum cert a₂ +
          linForm (maskOfNat d (cert.ap_vecs p) + maskOfNat d (cert.bp_vecs p) + l₄') * cleanE cert p := by
        have hsplit : ∀ r : Fin 3, linForm (L r) * cleanE cert r =
            linForm (a₂ r • l₁) * cleanE cert r +
            linForm (if r = p then maskOfNat d (cert.ap_vecs p) + maskOfNat d (cert.bp_vecs p) + l₄' else 0) * cleanE cert r := fun r => by
          dsimp only [L]; rw [linForm_add, add_mul]
        simp_rw [hsplit, Finset.sum_add_distrib, ← hEsum_mul]
        congr 1; rw [Finset.sum_eq_single p]
        · simp only [↓reduceIte]
        · intro r _ hr; simp [hr, linForm_zero]
        · intro hm; exact absurd (Finset.mem_univ p) hm
      apply clean_typeL_single_D cert hfA (Submodule.add_mem _ hsh0_V hshR_V) p L l₃' l₁ l₂ l₄'
      rw [hL_sum, ← add_assoc, hUVXY]
      have hU : U = linForm l₁ := by simp [U, cleanEsum]
      have hXY : X * Y = (cleanE cert p + linForm l₃') * (cleanD cert p + linForm l₄') + shR := hre
      rw [hU, hXY]
      have hmul : (cleanE cert p + linForm l₃') * (cleanD cert p + linForm l₄') =
          linForm (maskOfNat d (cert.ap_vecs p) + maskOfNat d (cert.bp_vecs p) + l₄') * cleanE cert p +
          linForm l₃' * cleanD cert p + linForm l₃' * linForm l₄' := by
        rw [linForm_add]
        calc (cleanE cert p + linForm l₃') * (cleanD cert p + linForm l₄')
            = cleanE cert p * cleanD cert p + linForm l₄' * cleanE cert p +
              linForm l₃' * cleanD cert p + linForm l₃' * linForm l₄' := by ring
          _ = _ := by rw [cleanE_mul_cleanD cert p]; ring
      rw [hmul]; funext z; simp only [Pi.add_apply, Pi.mul_apply, V]
      have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
  · -- **Case B (`a₁, a₂` independent):**
    have ha1_pos : uA1 ≠ 0 := fun h0 => ha1 (by
      dsimp only [uA1] at h0; rw [← maskOfNat_natOfMask a₁, h0]; funext i; simp [maskOfNat, boolToZ2])
    have ha2_pos : uA2 ≠ 0 := fun h0 => ha2 (by
      dsimp only [uA2] at h0; rw [← maskOfNat_natOfMask a₂, h0]; funext i; simp [maskOfNat, boolToZ2])
    have ha12_ne : (⟨uA1, natOfMask_lt a₁⟩ : Fin 8) ≠ ⟨uA2, natOfMask_lt a₂⟩ := fun h =>
      ha12 (by
        have hv : natOfMask a₁ = natOfMask a₂ := congrArg Fin.val h
        rw [← maskOfNat_natOfMask a₁, ← maskOfNat_natOfMask a₂, hv])
    obtain ⟨⟨p1, p2⟩, hp_mem, hp1_sp, hp2_sp, hp12_ne⟩ :=
      exists_canonPlane8_of_indep ⟨uA1, natOfMask_lt a₁⟩ ⟨uA2, natOfMask_lt a₂⟩ ha1_pos ha2_pos ha12_ne
    have hsigA_eq : sig4Masks d cert.quadsL (qCombMask qms (cleanQstarMask cert.e_masks p1))
        (qCombMask qms (cleanQstarMask cert.e_masks p2)) =
        sig4Masks d cert.quadsL (qCombMask qms (cleanQstarMask cert.e_masks uA1))
          (qCombMask qms (cleanQstarMask cert.e_masks uA2)) := by
      rcases hp1_sp with rfl | rfl | rfl <;> rcases hp2_sp with rfl | rfl | rfl
      · exact absurd rfl hp12_ne
      · rfl
      · simp only [cleanQstarMask_xor, qCombMask_xor, sig4Masks_xor_right, sig4Masks_self, Nat.zero_xor]
      · exact sig4Masks_symm ..
      · exact absurd rfl hp12_ne
      · simp only [cleanQstarMask_xor, qCombMask_xor, sig4Masks_xor_right, sig4Masks_self, Nat.xor_zero]
        exact sig4Masks_symm ..
      · simp only [cleanQstarMask_xor, qCombMask_xor, sig4Masks_xor_left, sig4Masks_self, Nat.zero_xor]
        exact sig4Masks_symm ..
      · simp only [cleanQstarMask_xor, qCombMask_xor, sig4Masks_xor_left, sig4Masks_self, Nat.xor_zero]
      · exact absurd rfl hp12_ne
    have hsigA_nz := hsig4.1 (p1, p2) hp_mem
    rcases hg_norm with ⟨rfl, rfl⟩ | ⟨hb1, hb2, hb12⟩
    · exfalso; apply hsigA_nz
      rw [hsigA_eq, hsig_eq]
      have hn0 : uB1 = 0 := by dsimp only [uB1]; rw [natOfMask_zero, natOfMask_zero]
      rw [hn0, cleanQtMask_zero, qCombMask_zero, sig4Masks_zero_left]
    · have huB1_pos : 0 < uB1 := Nat.pos_of_ne_zero fun h0 => hb1 (by
        obtain ⟨h1, h2⟩ := hunpack_eq g₁ d₁ 0 h0
        exact Prod.ext (by rw [h1]; funext i; simp [maskOfNat, boolToZ2])
          (by rw [h2]; funext i; simp [maskOfNat, boolToZ2]))
      have huB2_pos : 0 < uB2 := Nat.pos_of_ne_zero fun h0 => hb2 (by
        obtain ⟨h1, h2⟩ := hunpack_eq g₂ d₂ 0 h0
        exact Prod.ext (by rw [h1]; funext i; simp [maskOfNat, boolToZ2])
          (by rw [h2]; funext i; simp [maskOfNat, boolToZ2]))
      have huB12_ne : uB1 ≠ uB2 := fun h => hb12 (by
        have hg1 := natOfMask_lt g₁; have hg2 := natOfMask_lt g₂
        have h8 : 2 ^ 3 = 8 := rfl; rw [h8] at hg1 hg2
        have hmg : natOfMask g₁ = natOfMask g₂ := by omega
        have hmd : natOfMask d₁ = natOfMask d₂ := by omega
        exact Prod.ext (by rw [← maskOfNat_natOfMask g₁, ← maskOfNat_natOfMask g₂, hmg])
          (by rw [← maskOfNat_natOfMask d₁, ← maskOfNat_natOfMask d₂, hmd]))
      obtain ⟨c1, c2, hc1_pos, hc12, hc2_lt, hcan, hc1_sp, hc2_sp, hc12_ne, hcsig⟩ :=
        hcanonB uB1 uB2 huB1_pos huB2_pos huB12_ne (packAB_lt cert g₁ d₁) (packAB_lt cert g₂ d₂)
      have hmatch := (hsig4.2 c1 c2 hc1_pos hc12 hc2_lt hcan).2 (p1, p2) hp_mem (hcsig.trans (hsig_eq.symm.trans hsigA_eq.symm))
      have hmem_span_B : ∀ x : ℕ, (x = c1 ∨ x = c2 ∨ x = c1 ^^^ c2) → (x = uB1 ∨ x = uB2 ∨ x = uB1 ^^^ uB2) :=
        fun _ hx => mem_xor_span_of_basis hc1_sp hc2_sp hc12_ne hx
      have hmem_span_A : ∀ x : ℕ, (x = p1 ∨ x = p2 ∨ x = p1 ^^^ p2) → (x = uA1 ∨ x = uA2 ∨ x = uA1 ^^^ uA2) :=
        fun _ hx => mem_xor_span_of_basis hp1_sp hp2_sp hp12_ne hx
      have hliftB : ∀ (g : Fin 3 → ZMod 2) (dd : Fin cert.s → ZMod 2),
          natOfMask g + 8 * natOfMask dd = uB1 ∨
          natOfMask g + 8 * natOfMask dd = uB2 ∨
          natOfMask g + 8 * natOfMask dd = uB1 ^^^ uB2 →
          (g, dd) = (g₁, d₁) ∨ (g, dd) = (g₂, d₂) ∨ (g, dd) = (g₁, d₁) + (g₂, d₂) := by
        intro g dd hor
        have hpair_eq : ∀ g' d', natOfMask g + 8 * natOfMask dd = natOfMask g' + 8 * natOfMask d' →
            (g, dd) = (g', d') := fun g' d' heq => by
          have hg := natOfMask_lt g; have hg' := natOfMask_lt g'
          have h8 : 2 ^ 3 = 8 := rfl; rw [h8] at hg hg'
          have hmg : natOfMask g = natOfMask g' := by omega
          have hmd : natOfMask dd = natOfMask d' := by omega
          exact Prod.ext (by rw [← maskOfNat_natOfMask g, ← maskOfNat_natOfMask g', hmg])
            (by rw [← maskOfNat_natOfMask dd, ← maskOfNat_natOfMask d', hmd])
        rcases hor with h | h | h
        · exact Or.inl (hpair_eq g₁ d₁ h)
        · exact Or.inr (Or.inl (hpair_eq g₂ d₂ h))
        · rw [hpack_xor] at h; exact Or.inr (Or.inr (hpair_eq (g₁ + g₂) (d₁ + d₂) h))
      have hliftA : ∀ (a : Fin 3 → ZMod 2),
          natOfMask a = uA1 ∨ natOfMask a = uA2 ∨ natOfMask a = uA1 ^^^ uA2 →
          a = a₁ ∨ a = a₂ ∨ a = a₁ + a₂ := by
        intro a hor
        have hnx : uA1 ^^^ uA2 = natOfMask (a₁ + a₂) := by
          apply Nat.eq_of_testBit_eq; intro t
          by_cases ht : t < 3
          · rw [Nat.testBit_xor, show t = (⟨t, ht⟩ : Fin 3).val from rfl,
                testBit_natOfMask, testBit_natOfMask, testBit_natOfMask, Pi.add_apply]
            rcases z2_eq_0_or_1 (a₁ ⟨t, ht⟩) with h1 | h1 <;> rcases z2_eq_0_or_1 (a₂ ⟨t, ht⟩) with h2 | h2 <;> simp [h1, h2]
          · rw [Nat.testBit_xor,
                Nat.testBit_lt_two_pow ((natOfMask_lt _).trans_le (Nat.pow_le_pow_right (by omega) (by omega))),
                Nat.testBit_lt_two_pow ((natOfMask_lt _).trans_le (Nat.pow_le_pow_right (by omega) (by omega))),
                Nat.testBit_lt_two_pow ((natOfMask_lt _).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
        rcases hor with h | h | h
        · exact Or.inl (by rw [← maskOfNat_natOfMask a, ← maskOfNat_natOfMask a₁, h])
        · exact Or.inr (Or.inl (by rw [← maskOfNat_natOfMask a, ← maskOfNat_natOfMask a₂, h]))
        · rw [hnx] at h; exact Or.inr (Or.inr (by rw [← maskOfNat_natOfMask a, ← maskOfNat_natOfMask (a₁ + a₂), h]))
      unfold isCleanMatchedPlane at hmatch
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
      rcases hmatch with ⟨hc1_p1, hc2_p2⟩ | hB2
      · -- **Branch B1 (`span{q₃, q₄} = span{a₁, a₂}`):**
        have hb1_in : (a₁, (0 : Fin cert.s → ZMod 2)) = (g₁, d₁) ∨ (a₁, 0) = (g₂, d₂) ∨ (a₁, 0) = (g₁, d₁) + (g₂, d₂) := by
          apply hliftB
          rw [natOfMask_zero, mul_zero, add_zero]
          have h1 := (span_basis_symm hp1_sp hp2_sp hp12_ne).1
          rw [← hc1_p1, ← hc2_p2] at h1
          exact hmem_span_B uA1 h1
        have hb2_in : (a₂, (0 : Fin cert.s → ZMod 2)) = (g₁, d₁) ∨ (a₂, 0) = (g₂, d₂) ∨ (a₂, 0) = (g₁, d₁) + (g₂, d₂) := by
          apply hliftB
          rw [natOfMask_zero, mul_zero, add_zero]
          have h2 := (span_basis_symm hp1_sp hp2_sp hp12_ne).2
          rw [← hc1_p1, ← hc2_p2] at h2
          exact hmem_span_B uA2 h2
        have hne : (a₁, (0 : Fin cert.s → ZMod 2)) ≠ (a₂, 0) := fun h => ha12 (Prod.mk.inj h).1
        obtain ⟨l₃', l₄', shR, hshR_cases, hre⟩ := gl2_rebasis embB (g₁, d₁) (g₂, d₂) (a₁, 0) (a₂, 0) l₃ l₄ hb1_in hb2_in hne
        have hshR_V : shR ∈ cleanVtrap cert := by
          rcases hshR_cases with rfl | rfl | rfl
          · exact Submodule.zero_mem _
          · exact Submodule.add_mem _ (Submodule.add_mem _ (cleanVstar_le_Vtrap cert (cleanEsum_mem_Vstar cert g₁))
              (cleanBsum_mem_Vtrap cert d₁)) (Submodule.mem_sup_left (linForm_mem_affineSubspace l₃))
          · exact Submodule.add_mem _ (Submodule.add_mem _ (cleanVstar_le_Vtrap cert (cleanEsum_mem_Vstar cert g₂))
              (cleanBsum_mem_Vtrap cert d₂)) (Submodule.mem_sup_left (linForm_mem_affineSubspace l₄))
        have hA1 : embB (a₁, 0) = cleanEsum cert a₁ := by change cleanEsum cert a₁ + cleanBsum cert 0 = _; simp [cleanBsum]
        have hA2 : embB (a₂, 0) = cleanEsum cert a₂ := by change cleanEsum cert a₂ + cleanBsum cert 0 = _; simp [cleanBsum]
        rw [hA1, hA2] at hre
        let L : Fin 3 → Fin d → ZMod 2 := fun r => a₁ r • (l₂ + l₄') + a₂ r • (l₁ + l₃')
        have hL_eq : f + (sh0 + shR) = (∑ r : Fin 3, linForm (L r) * cleanE cert r) +
            linForm l₁ * linForm l₂ + linForm l₃' * linForm l₄' := by
          rw [← add_assoc, hUVXY]
          have hXY : X * Y = (cleanEsum cert a₁ + linForm l₃') * (cleanEsum cert a₂ + linForm l₄') + shR := hre
          rw [hXY]; simp only [L, linForm_add, add_mul, Finset.sum_add_distrib, ← hEsum_mul]
          funext z; simp only [Pi.add_apply, Pi.mul_apply, U, V]; have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
        have hL_p2 : (∑ r : Fin 3, linForm (L r) * cleanE cert r) ∈ polySubspace d 2 := by
          have hrew : (∑ r : Fin 3, linForm (L r) * cleanE cert r) =
              (f + (sh0 + shR)) + linForm l₁ * linForm l₂ + linForm l₃' * linForm l₄' := by
            rw [hL_eq]; funext z; simp only [Pi.add_apply]; have h2 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2]
          rw [hrew]
          refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
          · exact ambientSubspace_quadMapOfMasks_le_polySubspace qms
              (Submodule.add_mem _ hfA (cleanVtrap_le_ambient cert (Submodule.add_mem _ hsh0_V hshR_V)))
          · exact mul_polySubspace_le (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
              (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
          · exact mul_polySubspace_le (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
              (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        obtain ⟨hL_rat, hL_Vt⟩ := clean_deg3_pm0_collapse cert L hL_p2
        set sh1 := (sh0 + shR) + ∑ r : Fin 3, linForm (L r) * cleanE cert r
        have hsh1_V : sh1 ∈ cleanVtrap cert := Submodule.add_mem _ (Submodule.add_mem _ hsh0_V hshR_V) hL_Vt
        have hquad : f + sh1 = linForm l₁ * linForm l₂ + linForm l₃' * linForm l₄' := by
          funext z; have hz := congrFun hL_eq z; simp only [Pi.add_apply, Pi.mul_apply, sh1] at hz ⊢
          have h2 : (2 : ZMod 2) = 0 := rfl; rw [← add_assoc, hz]; ring_nf; simp [h2]
        have hex_diff : ∃ p : Fin 3, a₁ p ≠ a₂ p := by
          by_contra hall; push Not at hall; exact ha12 (funext hall)
        obtain ⟨p, hdiff⟩ := hex_diff
        obtain ⟨cA, cB, hLp⟩ := hL_rat p
        rcases z2_eq_0_or_1 (a₁ p) with h1 | h1 <;> rcases z2_eq_0_or_1 (a₂ p) with h2 | h2
        · exact absurd (h1.trans h2.symm) hdiff
        · have hl13 : l₁ + l₃' = cA • maskOfNat d (cert.a_vecs p) + cB • maskOfNat d (cert.b_vecs p) := by
            simpa [L, h1, h2] using hLp
          apply clean_typeL_finish cert hfA hsh1_V p cA cB l₄' l₁ (l₂ + l₄')
          rw [hquad, ← hl13, linForm_add, linForm_add]
          funext z; simp only [Pi.add_apply, Pi.mul_apply]; have h2' : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2']
        · have hl24 : l₂ + l₄' = cA • maskOfNat d (cert.a_vecs p) + cB • maskOfNat d (cert.b_vecs p) := by
            simpa [L, h1, h2] using hLp
          apply clean_typeL_finish cert hfA hsh1_V p cA cB l₃' (l₁ + l₃') l₂
          rw [hquad, ← hl24, linForm_add, linForm_add]
          funext z; simp only [Pi.add_apply, Pi.mul_apply]; have h2' : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h2']
        · exact absurd (h1.trans h2.symm) hdiff
      · -- **Branch B2 (`q₁ = q₃ = E_p`, `q₂ = x`, `q₄ = x + D_p`):**
        rw [List.any_eq_true] at hB2
        obtain ⟨pn, hpn_mem, hpn_ok⟩ := hB2
        have hpn_lt : pn < 3 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hpn_mem; rcases hpn_mem with rfl | rfl | rfl <;> omega
        let p : Fin 3 := ⟨pn, hpn_lt⟩
        -- Extract `(x : Fin 3 → ZMod 2)` with `x ≠ Pi.single p 1` and `p, x ∈ span A`, `(p,0), (x, D_p) ∈ span B`!
        have hB2_ex : ∃ x : Fin 3 → ZMod 2, x ≠ Pi.single p 1 ∧
            (Pi.single p 1 = a₁ ∨ Pi.single p 1 = a₂ ∨ Pi.single p 1 = a₁ + a₂) ∧
            (x = a₁ ∨ x = a₂ ∨ x = a₁ + a₂) ∧
            ((Pi.single p 1, (0 : Fin cert.s → ZMod 2)) = (g₁, d₁) ∨
             (Pi.single p 1, 0) = (g₂, d₂) ∨ (Pi.single p 1, 0) = (g₁, d₁) + (g₂, d₂)) ∧
            ((x, Pi.single ⟨p.val, by have := cert.hs; omega⟩ 1) = (g₁, d₁) ∨
             (x, Pi.single ⟨p.val, by have := cert.hs; omega⟩ 1) = (g₂, d₂) ∨
             (x, Pi.single ⟨p.val, by have := cert.hs; omega⟩ 1) = (g₁, d₁) + (g₂, d₂)) := by
          have hpair_span : ∀ (ep r : ℕ), ep ≠ r →
              ((c1 = ep ∨ c1 = r ∨ c1 = ep ^^^ r) ∧ (c2 = ep ∨ c2 = r ∨ c2 = ep ^^^ r)) →
              (ep = c1 ∨ ep = c2 ∨ ep = c1 ^^^ c2) ∧ (r = c1 ∨ r = c2 ∨ r = c1 ^^^ c2) :=
            fun _ _ _ ⟨h1, h2⟩ => span_basis_symm h1 h2 hc12_ne
          have hnat_ep : natOfMask (Pi.single p (1 : ZMod 2)) = 1 <<< pn := natOfMask_single p
          have hn0_s : natOfMask (0 : Fin cert.s → ZMod 2) = 0 := natOfMask_zero cert.s
          have hnat_dp : natOfMask (Pi.single (⟨p.val, by have := cert.hs; omega⟩ : Fin cert.s) (1 : ZMod 2)) = 1 <<< pn :=
            natOfMask_single (⟨p.val, by have := cert.hs; omega⟩ : Fin cert.s)
          have hmk : ∀ (xn : ℕ), xn < 8 → xn ≠ 1 <<< pn →
              (1 <<< pn = p1 ∨ 1 <<< pn = p2 ∨ 1 <<< pn = p1 ^^^ p2) →
              (xn = p1 ∨ xn = p2 ∨ xn = p1 ^^^ p2) →
              ((c1 = 1 <<< pn ∨ c1 = xn ^^^ (1 <<< (3 + pn)) ∨ c1 = (1 <<< pn) ^^^ (xn ^^^ (1 <<< (3 + pn)))) ∧
               (c2 = 1 <<< pn ∨ c2 = xn ^^^ (1 <<< (3 + pn)) ∨ c2 = (1 <<< pn) ^^^ (xn ^^^ (1 <<< (3 + pn))))) →
              ∃ x : Fin 3 → ZMod 2, x ≠ Pi.single p 1 ∧
                (Pi.single p 1 = a₁ ∨ Pi.single p 1 = a₂ ∨ Pi.single p 1 = a₁ + a₂) ∧
                (x = a₁ ∨ x = a₂ ∨ x = a₁ + a₂) ∧
                ((Pi.single p 1, (0 : Fin cert.s → ZMod 2)) = (g₁, d₁) ∨
                 (Pi.single p 1, 0) = (g₂, d₂) ∨ (Pi.single p 1, 0) = (g₁, d₁) + (g₂, d₂)) ∧
                ((x, Pi.single ⟨p.val, by have := cert.hs; omega⟩ 1) = (g₁, d₁) ∨
                 (x, Pi.single ⟨p.val, by have := cert.hs; omega⟩ 1) = (g₂, d₂) ∨
                 (x, Pi.single ⟨p.val, by have := cert.hs; omega⟩ 1) = (g₁, d₁) + (g₂, d₂)) := by
            intro xn hxn8 hxn_ne hep_p hxn_p hcb
            have hne_er : 1 <<< pn ≠ xn ^^^ (1 <<< (3 + pn)) := by
              have hpn_cases : pn = 0 ∨ pn = 1 ∨ pn = 2 := by omega
              have h1 : 1 <<< pn < 8 := by rcases hpn_cases with rfl | rfl | rfl <;> decide
              have h2 : 8 ≤ xn ^^^ (1 <<< (3 + pn)) := by
                have hle8 : 8 ≤ 2 ^ (3 + pn) :=
                  le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
                have hbit : (xn ^^^ (1 <<< (3 + pn))).testBit (3 + pn) = true := by
                  rw [Nat.testBit_xor, Nat.testBit_lt_two_pow (lt_of_lt_of_le hxn8 hle8),
                      Nat.one_shiftLeft, Nat.testBit_two_pow]; simp
                by_contra hlt8; push Not at hlt8
                have hf := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt8 hle8)
                rw [hf] at hbit; exact absurd hbit (by decide)
              omega
            obtain ⟨hep_c, hr_c⟩ := hpair_span (1 <<< pn) (xn ^^^ (1 <<< (3 + pn))) hne_er hcb
            set x := maskOfNat 3 xn
            have hnx : natOfMask x = xn := natOfMask_maskOfNat hxn8
            have hx_ne : x ≠ Pi.single p 1 := fun h => hxn_ne (by rw [← hnx, h, hnat_ep])
            have hpack_r : natOfMask x + 8 * natOfMask (Pi.single (⟨p.val, by have := cert.hs; omega⟩ : Fin cert.s) (1 : ZMod 2)) =
                xn ^^^ (1 <<< (3 + pn)) := by
              rw [hnx, hnat_dp]
              have h8p : 8 * (1 <<< pn) = 1 <<< (3 + pn) := by
                rw [Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.pow_add]
              rw [h8p]
              apply Nat.eq_of_testBit_eq; intro t
              by_cases ht : t < 3
              · have hbf : (1 <<< (3 + pn)).testBit t = false := by
                  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
                rw [Nat.testBit_xor, hbf, Bool.xor_false]
                have hdiv : 2 ^ t ∣ 1 <<< (3 + pn) := by
                  rw [Nat.one_shiftLeft]; exact Nat.pow_dvd_pow 2 (by omega)
                rcases hdiv with ⟨q, hq⟩
                have hqe : q % 2 = 0 := by
                  have h2 : 1 <<< (3 + pn) = 2 ^ t * (2 * 2 ^ (3 + pn - t - 1)) := by
                    rw [Nat.one_shiftLeft, ← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
                  have hqe' := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos t) (hq.symm.trans h2)
                  omega
                rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
                    hq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos t)]
                simp [Nat.add_mod, hqe]
              · have hle8 : 8 ≤ 2 ^ t :=
                  le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
                have hxf : xn.testBit t = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hxn8 hle8)
                rw [Nat.testBit_xor, hxf, Bool.false_xor]
                rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
                have hpow : 2 ^ t = 8 * 2 ^ (t - 3) := by rw [show (8 : ℕ) = 2 ^ 3 by decide, ← Nat.pow_add]; congr 1; omega
                have h8p2 : 1 <<< (3 + pn) = 8 * (1 <<< pn) := by rw [Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.pow_add]
                rw [h8p2, hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
                    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hxn8, zero_add,
                    Nat.mul_div_right _ (by omega)]
            refine ⟨x, hx_ne, hliftA _ (hnat_ep.symm ▸ hmem_span_A _ hep_p),
              hliftA _ (hnx.symm ▸ hmem_span_A _ hxn_p),
              hliftB _ _ (by rw [hnat_ep, hn0_s, mul_zero, add_zero]; exact hmem_span_B _ hep_c),
              hliftB _ _ (hpack_r.symm ▸ hmem_span_B _ hr_c)⟩
          have hp_lt8 : p1 < 8 ∧ p2 < 8 := by
            have hall8 : ∀ q ∈ canonPlanes8, q.1 < 8 ∧ q.2 < 8 := by decide +kernel
            exact hall8 (p1, p2) hp_mem
          have hp1_ne_p3 : p1 ≠ p1 ^^^ p2 := by
            have hall : ∀ q ∈ canonPlanes8, q.1 ≠ q.1 ^^^ q.2 ∧ q.2 ≠ q.1 ^^^ q.2 := by decide +kernel
            exact (hall (p1, p2) hp_mem).1
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpn_ok
          rcases hpn_ok with (⟨hp1_eq, hc1_ok, hc2_ok⟩ | ⟨hp2_eq, hc1_ok, hc2_ok⟩) | ⟨hp3_eq, hc1_ok, hc2_ok⟩
          · exact hmk p2 hp_lt8.2 (by rw [← hp1_eq]; exact Ne.symm hp12_ne) (Or.inl hp1_eq.symm) (Or.inr (Or.inl rfl))
              ⟨by rcases hc1_ok with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h),
               by rcases hc2_ok with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)⟩
          · exact hmk p1 hp_lt8.1 (by rw [← hp2_eq]; exact hp12_ne) (Or.inr (Or.inl hp2_eq.symm)) (Or.inl rfl)
              ⟨by rcases hc1_ok with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h),
               by rcases hc2_ok with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)⟩
          · exact hmk p1 hp_lt8.1 (by rw [← hp3_eq]; exact hp1_ne_p3) (Or.inr (Or.inr hp3_eq.symm)) (Or.inl rfl)
              ⟨by rcases hc1_ok with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h),
               by rcases hc2_ok with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)⟩
        obtain ⟨x, hx_ne, hp_inA, hx_inA, hp_inB, hx_inB⟩ := hB2_ex
        obtain ⟨l₁', l₂', shRA, hshRA_cases, hreA⟩ := gl2_rebasis embA a₁ a₂ (Pi.single p 1) x l₁ l₂ hp_inA hx_inA hx_ne.symm
        have hneB : (Pi.single p (1 : ZMod 2), (0 : Fin cert.s → ZMod 2)) ≠
            (x, Pi.single ⟨p.val, by have := cert.hs; omega⟩ 1) := by
          intro h; have h1 := congrFun (Prod.mk.inj h).2 ⟨p.val, by have := cert.hs; omega⟩; simp at h1
        obtain ⟨l₃', l₄', shRB, hshRB_cases, hreB⟩ :=
          gl2_rebasis embB (g₁, d₁) (g₂, d₂) (Pi.single p 1, 0) (x, Pi.single ⟨p.val, by have := cert.hs; omega⟩ 1)
            l₃ l₄ hp_inB hx_inB hneB
        have hshRA_V : shRA ∈ cleanVtrap cert := by
          rcases hshRA_cases with rfl | rfl | rfl
          · exact Submodule.zero_mem _
          · exact Submodule.add_mem _ (cleanVstar_le_Vtrap cert (cleanEsum_mem_Vstar cert a₁))
              (Submodule.mem_sup_left (linForm_mem_affineSubspace l₁))
          · exact Submodule.add_mem _ (cleanVstar_le_Vtrap cert (cleanEsum_mem_Vstar cert a₂))
              (Submodule.mem_sup_left (linForm_mem_affineSubspace l₂))
        have hshRB_V : shRB ∈ cleanVtrap cert := by
          rcases hshRB_cases with rfl | rfl | rfl
          · exact Submodule.zero_mem _
          · exact Submodule.add_mem _ (Submodule.add_mem _ (cleanVstar_le_Vtrap cert (cleanEsum_mem_Vstar cert g₁))
              (cleanBsum_mem_Vtrap cert d₁)) (Submodule.mem_sup_left (linForm_mem_affineSubspace l₃))
          · exact Submodule.add_mem _ (Submodule.add_mem _ (cleanVstar_le_Vtrap cert (cleanEsum_mem_Vstar cert g₂))
              (cleanBsum_mem_Vtrap cert d₂)) (Submodule.mem_sup_left (linForm_mem_affineSubspace l₄))
        have hA_Ep : embA (Pi.single p 1) = cleanE cert p := by change cleanEsum cert (Pi.single p 1) = _; unfold cleanEsum; simp
        have hB_Ep : embB (Pi.single p 1, 0) = cleanE cert p := by
          change cleanEsum cert (Pi.single p 1) + cleanBsum cert 0 = _
          have h0 : cleanBsum cert 0 = 0 := by simp [cleanBsum]
          rw [h0, add_zero]; unfold cleanEsum; simp
        have hB_xDp : embB (x, Pi.single ⟨p.val, by have := cert.hs; omega⟩ 1) = cleanEsum cert x + cleanD cert p := by
          change cleanEsum cert x + cleanBsum cert (Pi.single ⟨p.val, by have := cert.hs; omega⟩ 1) = _
          congr 1; unfold cleanBsum
          rw [Finset.sum_eq_single ⟨p.val, by have := cert.hs; omega⟩]
          · simp [cleanB, p.isLt]
          · intro k _ hk; simp [Pi.single_eq_of_ne hk]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hA_Ep] at hreA; rw [hB_Ep, hB_xDp] at hreB
        let L : Fin 3 → Fin d → ZMod 2 := fun r =>
          x r • (l₁' + l₃') + if r = p then maskOfNat d (cert.ap_vecs p) + maskOfNat d (cert.bp_vecs p) + l₂' + l₄' else 0
        have hL_sum : (∑ r : Fin 3, linForm (L r) * cleanE cert r) =
            linForm (l₁' + l₃') * cleanEsum cert x +
            linForm (maskOfNat d (cert.ap_vecs p) + maskOfNat d (cert.bp_vecs p) + l₂' + l₄') * cleanE cert p := by
          have hsplit : ∀ r : Fin 3, linForm (L r) * cleanE cert r =
              linForm (x r • (l₁' + l₃')) * cleanE cert r +
              linForm (if r = p then maskOfNat d (cert.ap_vecs p) + maskOfNat d (cert.bp_vecs p) + l₂' + l₄' else 0) * cleanE cert r := fun r => by
            dsimp only [L]; rw [linForm_add, add_mul]
          simp_rw [hsplit, Finset.sum_add_distrib, ← hEsum_mul]
          congr 1; rw [Finset.sum_eq_single p]
          · simp only [↓reduceIte]
          · intro r _ hr; simp [hr, linForm_zero]
          · intro hm; exact absurd (Finset.mem_univ p) hm
        apply clean_typeL_single_D cert hfA (Submodule.add_mem _ (Submodule.add_mem _ hsh0_V hshRA_V) hshRB_V) p L l₃' l₁' l₂' l₄'
        rw [hL_sum]
        have hUV : U * V = (cleanE cert p + linForm l₁') * (cleanEsum cert x + linForm l₂') + shRA := hreA
        have hXY : X * Y = (cleanE cert p + linForm l₃') * (cleanEsum cert x + cleanD cert p + linForm l₄') + shRB := hreB
        have hcomb : f + (sh0 + shRA + shRB) = (U * V + shRA) + (X * Y + shRB) := by
          rw [← add_assoc, ← add_assoc, hUVXY]; funext z; simp only [Pi.add_apply]; ring
        rw [hcomb, hUV, hXY, add_assoc _ shRA shRA, f2fun_add_self shRA, add_zero,
            add_assoc _ shRB shRB, f2fun_add_self shRB, add_zero]
        have hprod_cancel :
            (cleanE cert p + linForm l₁') * (cleanEsum cert x + linForm l₂') +
            (cleanE cert p + linForm l₃') * (cleanEsum cert x + cleanD cert p + linForm l₄') =
            linForm (l₁' + l₃') * cleanEsum cert x +
            linForm (maskOfNat d (cert.ap_vecs p) + maskOfNat d (cert.bp_vecs p) + l₂' + l₄') * cleanE cert p +
            linForm l₃' * cleanD cert p + linForm l₁' * linForm l₂' + linForm l₃' * linForm l₄' := by
          have hED := cleanE_mul_cleanD cert p
          rw [linForm_add, linForm_add, linForm_add, linForm_add]
          funext z; have hEDz := congrFun hED z
          simp only [Pi.add_apply, Pi.mul_apply, linForm_add] at hEDz ⊢
          have h2 : (2 : ZMod 2) = 0 := rfl
          calc (cleanE cert p z + linForm l₁' z) * (cleanEsum cert x z + linForm l₂' z) +
                (cleanE cert p z + linForm l₃' z) * (cleanEsum cert x z + cleanD cert p z + linForm l₄' z)
              = cleanE cert p z * cleanD cert p z +
                (linForm l₁' z + linForm l₃' z) * cleanEsum cert x z +
                (linForm l₂' z + linForm l₄' z) * cleanE cert p z +
                linForm l₃' z * cleanD cert p z +
                linForm l₁' z * linForm l₂' z + linForm l₃' z * linForm l₄' z +
                2 * (cleanE cert p z * cleanEsum cert x z) := by ring
            _ = _ := by rw [hEDz, h2, zero_mul, add_zero]; ring
        exact hprod_cancel

/-- **Main Clean Tier-1 Sealing Theorem (`isOneSlackSealed_of_cleanTier1Cert`):**
Any `QuadSpace (d, qms)` possessing a `CleanTier1Cert` satisfies `IsOneSlackSealed`! -/
theorem isOneSlackSealed_of_cleanTier1Cert (cert : CleanTier1Cert d r₁ qms) :
    IsOneSlackSealed (ambientSubspace (quadMapOfMasks (d := d) qms)) := by
  set A := ambientSubspace (quadMapOfMasks (d := d) qms)
  obtain ⟨hProper, hCase1⟩ := case1_sealed_of_cert cert.case1 cert.hBounds
  refine ⟨le_sup_left, ambientSubspace_quadMapOfMasks_le_polySubspace qms, hProper, ?_⟩
  intro u hu v hv hg_notA
  by_cases hg_p2 : u * v ∈ polySubspace d 2
  · exact hCase1 u hu v hv hg_notA hg_p2
  · -- Case 2 (`u * v ∉ polySubspace d 2`): `W = cleanVtrap cert ⊔ span{u * v}`!
    set g := u * v
    refine ⟨cleanVtrap cert ⊔ Submodule.span (ZMod 2) {g}, ?_, ?_, ?_⟩
    · apply sup_le
      · rw [rk2Closure_eq_certVstar cert.case1]
        exact (cleanVstar_le_Vtrap cert).trans le_sup_left
      · exact le_sup_right
    · -- `IsMulClosedIn (A ⊔ span{g}) (cleanVtrap cert ⊔ span{g})`!
      intro x hx y hy hxy
      rcases Submodule.mem_sup.mp hx with ⟨x₀, hx₀, sx, hsx, rfl⟩
      rcases Submodule.mem_sup.mp hy with ⟨y₀, hy₀, sy, hsy, rfl⟩
      rcases Submodule.mem_span_singleton.mp hsx with ⟨cx, rfl⟩
      rcases Submodule.mem_span_singleton.mp hsy with ⟨cy, rfl⟩
      rcases Submodule.mem_sup.mp hxy with ⟨f, hfA, sf, hsf, hf_eq⟩
      rcases Submodule.mem_span_singleton.mp hsf with ⟨cf, rfl⟩
      have hVstar_eq : rk2Closure A = certVstar cert.case1 := rk2Closure_eq_certVstar cert.case1
      have hTarget : ∀ f' ∈ A, f' ∈ cleanVtrap cert → f' + cf • g ∈ cleanVtrap cert ⊔ Submodule.span (ZMod 2) {g} :=
        fun f' _ hf' => Submodule.add_mem _ (Submodule.mem_sup_left hf')
          (Submodule.mem_sup_right (Submodule.smul_mem _ cf (Submodule.subset_span rfl)))
      rw [← hf_eq]
      apply hTarget f hfA
      have hx₀_p2 : x₀ ∈ polySubspace d 2 :=
        ambientSubspace_quadMapOfMasks_le_polySubspace qms (cleanVtrap_le_ambient cert hx₀)
      have hy₀_p2 : y₀ ∈ polySubspace d 2 :=
        ambientSubspace_quadMapOfMasks_le_polySubspace qms (cleanVtrap_le_ambient cert hy₀)
      rcases z2_eq_0_or_1 cx with rfl | rfl <;> rcases z2_eq_0_or_1 cy with rfl | rfl <;>
        rcases z2_eq_0_or_1 cf with rfl | rfl
      · -- `(0,0,0)`: `x₀ * y₀ = f ∈ A` ⇒ by `quad_prod_rigidity`, `f ∈ V*` or `f ∈ span{x₀, y₀, 1} ≤ V_trap`!
        simp only [zero_smul, add_zero] at hf_eq
        rcases quad_prod_rigidity x₀ y₀ hx₀_p2 hy₀_p2 (hf_eq ▸ ambientSubspace_quadMapOfMasks_le_polySubspace qms hfA) with
          ⟨a, b, ha, hb, heq⟩ | ⟨α, β, c, heq⟩
        · have hf_rk2 : f ∈ rk2Closure A := Submodule.mem_sup_right (Submodule.subset_span ⟨hfA, a, b, ha, hb, hf_eq ▸ heq⟩)
          rw [hVstar_eq] at hf_rk2; exact cleanVstar_le_Vtrap cert hf_rk2
        · rw [hf_eq, heq]
          exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ α hx₀)
            (Submodule.smul_mem _ β hy₀)) (Submodule.mem_sup_left (Submodule.smul_mem _ c (one_mem_affineSubspace d)))
      · -- `(0,0,1)`: `x₀ * y₀ = f + g` ⇒ `g + x₀ * y₀ = f` (Type L!)
        simp only [zero_smul, add_zero, one_smul] at hf_eq
        have hL : u * v + x₀ * y₀ = f := by
          funext z; have hz := congrFun hf_eq z; simp only [Pi.add_apply, g] at hz ⊢
          calc (u * v) z + (x₀ * y₀) z = (u * v) z + (f z + (u * v) z) := by rw [hz]
            _ = f z := by rw [add_comm (f z), ← add_assoc, z2_add_self, zero_add]
        exact clean_typeL_mem_Vtrap cert (hVstar_eq ▸ hu) (hVstar_eq ▸ hv) hx₀ hy₀ hfA hg_p2 hL
      · -- `(0,1,0)`: `x₀ * (y₀ + g) = f` (Type F!)
        simp only [zero_smul, add_zero, one_smul] at hf_eq
        rw [mul_comm] at hf_eq
        exact clean_typeF_mem_Vtrap cert hg_notA hy₀ hx₀ hfA hf_eq.symm
      · -- `(0,1,1)`: `x₀ * (y₀ + g) = f + g` ⇒ `((y₀ + 1) + g) * x₀ + ...` wait: `(x₀ + 1) * g = x₀ * y₀ + f` ⇒ `(y₀ + g) * (x₀ + 1) = f + y₀` (Type F!)
        simp only [zero_smul, add_zero, one_smul] at hf_eq
        have hF : (y₀ + g) * (x₀ + 1) = f + y₀ := by
          funext z; have hz := congrFun hf_eq z; simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply] at hz ⊢
          have h2 : (2 : ZMod 2) = 0 := rfl
          calc (y₀ z + g z) * (x₀ z + 1) = x₀ z * (y₀ z + g z) + y₀ z + g z := by ring
            _ = (f z + g z) + y₀ z + g z := by rw [hz]
            _ = f z + y₀ z := by ring_nf; simp [h2]
        have hfy := clean_typeF_mem_Vtrap cert hg_notA hy₀
          (Submodule.add_mem _ hx₀ (Submodule.mem_sup_left (one_mem_affineSubspace d)))
          (Submodule.add_mem _ hfA (cleanVtrap_le_ambient cert hy₀)) hF
        have hf_eq' : f = (f + y₀) + y₀ := by rw [add_assoc, f2fun_add_self y₀, add_zero]
        rw [hf_eq']; exact Submodule.add_mem _ hfy hy₀
      · -- `(1,0,0)`: `(x₀ + g) * y₀ = f` (Type F!)
        simp only [zero_smul, add_zero, one_smul] at hf_eq
        exact clean_typeF_mem_Vtrap cert hg_notA hx₀ hy₀ hfA hf_eq.symm
      · -- `(1,0,1)`: `(x₀ + g) * y₀ = f + g` ⇒ `(x₀ + g) * (y₀ + 1) = f + x₀` (Type F!)
        simp only [zero_smul, add_zero, one_smul] at hf_eq
        have hF : (x₀ + g) * (y₀ + 1) = f + x₀ := by
          funext z; have hz := congrFun hf_eq z; simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply] at hz ⊢
          have h2 : (2 : ZMod 2) = 0 := rfl
          calc (x₀ z + g z) * (y₀ z + 1) = (x₀ z + g z) * y₀ z + x₀ z + g z := by ring
            _ = (f z + g z) + x₀ z + g z := by rw [hz]
            _ = f z + x₀ z := by ring_nf; simp [h2]
        have hfx := clean_typeF_mem_Vtrap cert hg_notA hx₀
          (Submodule.add_mem _ hy₀ (Submodule.mem_sup_left (one_mem_affineSubspace d)))
          (Submodule.add_mem _ hfA (cleanVtrap_le_ambient cert hx₀)) hF
        have hf_eq' : f = (f + x₀) + x₀ := by rw [add_assoc, f2fun_add_self x₀, add_zero]
        rw [hf_eq']; exact Submodule.add_mem _ hfx hx₀
      · -- `(1,1,0)`: `(x₀ + g) * (y₀ + g) = f` ⇒ `(x₀ + g) * (x₀ + y₀ + 1) = f + x₀` (wait: `g^2 = g`!)
        -- Expand: `x₀*y₀ + (x₀ + y₀ + 1)*g = f` ⇒ `((y₀ + 1) + g) * (x₀ + y₀ + 1) = f + y₀*(x₀+y₀+1) + ...`
        -- Even simpler: `(x₀ + g) * (x₀ + y₀ + 1) = x₀ + x₀*y₀ + x₀ + (x₀+y₀+1)*g = x₀*y₀ + (x₀+y₀+1)*g = f`!
        simp only [zero_smul, add_zero, one_smul] at hf_eq
        have hF : (x₀ + g) * (x₀ + y₀ + 1) = f := by
          funext z; have hz := congrFun hf_eq z; simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply] at hz ⊢
          have hgx := z2_mul_self (g z); have hxx := z2_mul_self (x₀ z); have h2 : (2 : ZMod 2) = 0 := rfl
          calc (x₀ z + g z) * (x₀ z + y₀ z + 1)
              = (x₀ z * x₀ z + x₀ z) + x₀ z * y₀ z + g z * x₀ z + g z * y₀ z + g z := by ring
            _ = (x₀ z + x₀ z) + x₀ z * y₀ z + g z * x₀ z + g z * y₀ z + g z * g z := by rw [hxx, hgx]
            _ = (x₀ z + g z) * (y₀ z + g z) + 2 * x₀ z := by ring
            _ = f z := by rw [hz, h2, zero_mul, add_zero]
        exact clean_typeF_mem_Vtrap cert hg_notA hx₀
          (Submodule.add_mem _ (Submodule.add_mem _ hx₀ hy₀) (Submodule.mem_sup_left (one_mem_affineSubspace d)))
          hfA hF
      · -- `(1,1,1)`: `(x₀ + g) * (y₀ + g) = f + g` ⇒ `x₀*y₀ + (x₀ + y₀)*g = f` ⇒ `(x₀ + g) * (x₀ + y₀) = f + x₀` (Type F!)
        simp only [one_smul] at hf_eq
        have hF : (x₀ + g) * (x₀ + y₀) = f + x₀ := by
          funext z; have hz := congrFun hf_eq z; simp only [Pi.mul_apply, Pi.add_apply] at hz ⊢
          have hgx := z2_mul_self (g z); have hxx := z2_mul_self (x₀ z); have h2 : (2 : ZMod 2) = 0 := rfl
          calc (x₀ z + g z) * (x₀ z + y₀ z)
              = x₀ z * x₀ z + x₀ z * y₀ z + g z * x₀ z + g z * y₀ z := by ring
            _ = x₀ z + ((x₀ z + g z) * (y₀ z + g z) + g z * g z) := by rw [hxx]; ring_nf; simp [h2]
            _ = x₀ z + (f z + g z + g z) := by rw [hz, hgx]
            _ = f z + x₀ z := by ring_nf; simp [h2]
        have hfx := clean_typeF_mem_Vtrap cert hg_notA hx₀ (Submodule.add_mem _ hx₀ hy₀)
          (Submodule.add_mem _ hfA (cleanVtrap_le_ambient cert hx₀)) hF
        have hf_eq' : f = (f + x₀) + x₀ := by rw [add_assoc, f2fun_add_self x₀, add_zero]
        rw [hf_eq']; exact Submodule.add_mem _ hfx hx₀
    · exact clean_not_ambient_le_Vtrap_sup cert hg_notA

end CleanTier1Proof

end MulMCFiniteLadder.Mul5.CleanTier1Engine
