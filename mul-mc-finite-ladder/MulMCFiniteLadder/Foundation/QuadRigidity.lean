module

public import MulMCFiniteLadder.Foundation.Defs

/-!
# Universal Quadratic-Product Rigidity & 4×4 Pfaffian Vanishing Over `𝔽₂`

Proves `quad_prod_rigidity`: for every dimension `d` and any quadratic Boolean functions
`F, H ∈ polySubspace d 2` whose pointwise product `F * H` remains quadratic, either
`F * H = a * b` for affine `a, b ∈ affineSubspace d` (symplectic rank `≤ 2`), or
`F * H = α • F + β • H + c • 1` for scalars `α, β, c : ZMod 2`.
Also defines the 2nd-order `parallelogramFunctional` and proves `pfaff4_eq_zero_of_rank_le_two`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace MulMCFiniteLadder.Foundation

open MulMCFiniteLadder

open scoped BigOperators Matrix

private theorem z2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem z2_add_self_qr (a : ZMod 2) : a + a = 0 := by
  rcases z2_cases a with rfl | rfl <;> decide

private theorem z2_mul_self_qr (a : ZMod 2) : a * a = a := by
  rcases z2_cases a with rfl | rfl <;> decide

private theorem z2_boolToZ2_decide (a : ZMod 2) : boolToZ2 (decide (a = 1)) = a := by
  rcases z2_cases a with rfl | rfl <;> decide

private theorem f2fun_mul_self {d : ℕ} (f : F2Fun d) : f * f = f := by
  funext x; exact z2_mul_self_qr (f x)

private theorem f2fun_add_self {d : ℕ} (f : F2Fun d) : f + f = 0 := by
  funext x; exact z2_add_self_qr (f x)

/-- Convert an arbitrary `f : F2Fun d` back into a `Bool`-valued function. -/
def f2ToBool {d : ℕ} (f : F2Fun d) : (Fin d → Bool) → Bool :=
  fun x => decide (f x = 1)

theorem boolFunToZ2_f2ToBool {d : ℕ} (f : F2Fun d) : boolFunToZ2 (f2ToBool f) = f := by
  funext x
  exact z2_boolToZ2_decide (f x)

private def coordFn {d : ℕ} (i : Fin d) : F2Fun d :=
  fun x => boolToZ2 (x i)

private theorem coordFn_mem_affine {d : ℕ} (i : Fin d) : coordFn i ∈ affineSubspace d :=
  coord_mem_affineSubspace d i

private theorem polySubspace_zero_iff {d : ℕ} (f : F2Fun d) :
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
      rw [h1]
      exact Submodule.subset_span (Set.mem_singleton _)
    rcases Submodule.mem_span_singleton.mp (hle hf) with ⟨c, rfl⟩
    exact ⟨c, by funext x; simp⟩
  · rintro ⟨c, rfl⟩
    have h1 : (fun _ : Fin d → Bool => c) = c • monomialEvalZ2 (∅ : Finset (Fin d)) := by
      funext x; simp [monomialEvalZ2]
    rw [h1]
    exact Submodule.smul_mem _ c (monomialEvalZ2_mem_polySubspace (by simp))

private theorem polySubspace_one_eq_affineSubspace (d : ℕ) :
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

private theorem polySubspace_mono {d a b : ℕ} (hab : a ≤ b) :
    polySubspace d a ≤ polySubspace d b := by
  apply Submodule.span_le.mpr
  rintro _ ⟨S, hS, rfl⟩
  exact monomialEvalZ2_mem_polySubspace (hS.trans hab)

private theorem monomialEvalZ2_mul {d : ℕ} (A B : Finset (Fin d)) :
    monomialEvalZ2 A * monomialEvalZ2 B = monomialEvalZ2 (A ∪ B) := by
  funext x
  change monomialEvalZ2 A x * monomialEvalZ2 B x = monomialEvalZ2 (A ∪ B) x
  rw [monomialEvalZ2_eq_ite, monomialEvalZ2_eq_ite, monomialEvalZ2_eq_ite]
  by_cases hA : A ⊆ boolSupp x <;> by_cases hB : B ⊆ boolSupp x
  · simp [hA, hB, Finset.union_subset hA hB]
  · have hnot : ¬ (A ∪ B ⊆ boolSupp x) := fun h => hB (Finset.subset_union_right.trans h)
    simp [hA, hB, hnot]
  · have hnot : ¬ (A ∪ B ⊆ boolSupp x) := fun h => hA (Finset.subset_union_left.trans h)
    simp [hA, hB, hnot]
  · have hnot : ¬ (A ∪ B ⊆ boolSupp x) := fun h => hA (Finset.subset_union_left.trans h)
    simp [hA, hB, hnot]

private theorem polySubspace_mul_mem {d a b : ℕ} {f g : F2Fun d}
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

private theorem polySubspace_mul_mem_eq {d a b c : ℕ} {f g : F2Fun d}
    (hf : f ∈ polySubspace d a) (hg : g ∈ polySubspace d b) (hc : a + b = c) :
    f * g ∈ polySubspace d c := by
  subst hc; exact polySubspace_mul_mem hf hg

private theorem mem_polySubspace_iff_f2Degree_le {d k : ℕ} (f : F2Fun d) :
    f ∈ polySubspace d k ↔ f2Degree (f2ToBool f) ≤ k := by
  constructor
  · intro hf
    rw [f2Degree_le_iff]
    intro S hne
    by_contra hgt
    have hlt : k < S.card := by omega
    have hker : polySubspace d k ≤ LinearMap.ker (anfCoeffAt S) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨A, hA, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change ∑ x ∈ f2Cube S, monomialEvalZ2 A x = 0
      rw [f2MonomialCoeff_monomial]
      have hne' : A ≠ S := fun h => by rw [h] at hA; omega
      simp [hne']
    have hz : anfCoeffAt S f = 0 := LinearMap.mem_ker.mp (hker hf)
    rw [← boolFunToZ2_f2ToBool f, anfCoeffAt_boolFunToZ2] at hz
    exact hne hz
  · intro hdeg
    rw [← boolFunToZ2_f2ToBool f]
    exact boolFunToZ2_mem_polySubspace_of_f2Degree_le hdeg

private theorem comp_mem_polySubspace_of_affine {n m k : ℕ}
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

private theorem comp_mem_affineSubspace_of_affine {n m : ℕ}
    (φ : (Fin m → Bool) → (Fin n → Bool))
    (hφ : ∀ i : Fin n, (fun x : Fin m → Bool => boolToZ2 (φ x i)) ∈ affineSubspace m)
    {f : F2Fun n} (hf : f ∈ affineSubspace n) :
    (fun x : Fin m → Bool => f (φ x)) ∈ affineSubspace m := by
  rw [← polySubspace_one_eq_affineSubspace] at hf ⊢
  exact comp_mem_polySubspace_of_affine φ hφ hf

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
    simpa [add_assoc, z2_add_self_qr] using hadd
  · intro h
    funext x
    simp [split1, h x, z2_add_self_qr]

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
    simp [boolToZ2, htx, add_assoc, z2_add_self_qr]

private theorem split_unique {d : ℕ} (i : Fin d) (g h : F2Fun d)
    (hg : Indep i g) (hh : Indep i h) :
    split1 i (coordFn i * g + h) = g ∧ split0 i (coordFn i * g + h) = h := by
  constructor
  · funext x
    simp only [split1, Pi.add_apply, Pi.mul_apply, coordFn, Function.update_self]
    rw [indep_eq_of_update hg x true, indep_eq_of_update hh x true, indep_eq_of_update hh x false]
    simp [boolToZ2, add_assoc, z2_add_self_qr]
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
    rw [heq, z2_add_self_qr]; rfl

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
  funext x; simp [split1, z2_add_self_qr]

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

/-- Straighten any nonconstant affine `L ∈ affineSubspace d` independent of coordinates `< m`
into `coordFn m` via an affine bijection pair `(φ, ψ)` fixing all coordinates `< m`. -/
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
      rcases z2_cases c with rfl | rfl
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
    rw [hR1, add_assoc, z2_add_self_qr, add_zero]
  let φ : (Fin d → Bool) → (Fin d → Bool) := fun x i => τ x (sw i)
  let ψ : (Fin d → Bool) → (Fin d → Bool) := fun x => τ (fun i => x (sw i))
  refine ⟨φ, ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    funext i
    change τ (τ (fun j => x (sw j))) (sw i) = x i
    rw [hτ_inv]
    simp [sw]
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
  have hM' : M' ∈ affineSubspace d := comp_mem_affineSubspace_of_affine φ hφ_aff hM
  have hGM' : coordFn i0 * M' ∈ affineSubspace d := by
    have heq : coordFn i0 * M' = fun x => (G * M) (φ x) := by
      funext x
      have hg := congrFun hGφ x
      change coordFn i0 x * M (φ x) = G (φ x) * M (φ x)
      rw [hg]
    rw [heq]
    exact comp_mem_affineSubspace_of_affine φ hφ_aff hGM
  have hM'_split : M' = coordFn i0 * split1 i0 M' + split0 i0 M' :=
    eq_coord_mul_split1_add_split0 i0 M'
  have hprod : coordFn i0 * M' = coordFn i0 * (split1 i0 M' + split0 i0 M') + 0 := by
    calc coordFn i0 * M'
        = coordFn i0 * (coordFn i0 * split1 i0 M' + split0 i0 M') := by rw [← hM'_split]
      _ = (coordFn i0 * coordFn i0) * split1 i0 M' + coordFn i0 * split0 i0 M' := by ring
      _ = coordFn i0 * (split1 i0 M' + split0 i0 M') + 0 := by rw [f2fun_mul_self]; ring
  have hind : Indep i0 (split1 i0 M' + split0 i0 M') :=
    indep_add (indep_split1 i0 M') (indep_split0 i0 M')
  have hs1 : split1 i0 (coordFn i0 * M') = split1 i0 M' + split0 i0 M' := by
    rw [hprod]
    exact (split_unique i0 (split1 i0 M' + split0 i0 M') 0 hind (indep_const i0 0)).1
  have hconst : split1 i0 M' + split0 i0 M' ∈ polySubspace d 0 := by
    rw [← hs1]
    exact split1_mem_polySubspace_succ i0 (by rwa [polySubspace_one_eq_affineSubspace])
  rcases (polySubspace_zero_iff _).mp hconst with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  funext x
  have h1 : coordFn i0 (ψ x) * M' (ψ x) = c * coordFn i0 (ψ x) := by
    have hpx := congrFun hprod (ψ x)
    simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply, add_zero] at hpx
    have hcx : split1 i0 M' (ψ x) + split0 i0 M' (ψ x) = c := congrFun hc (ψ x)
    rw [hpx, hcx, mul_comm]
  have hGψ : coordFn i0 (ψ x) = G x := by
    have := congrFun hGφ (ψ x)
    rw [hφψ x] at this
    exact this.symm
  have hMψ : M' (ψ x) = M x := by simp [M', hφψ x]
  change G x * M x = c * G x
  rw [← hGψ, ← hMψ, h1]

private theorem quad_mul_affine_mem_affine {d : ℕ} (G M : F2Fun d)
    (hG : G ∈ polySubspace d 2) (hGna : G ∉ affineSubspace d)
    (hM : M ∈ affineSubspace d) (hMne : M ≠ 0) (hGM : G * M ∈ affineSubspace d) :
    ∃ (γ : ZMod 2) (A : F2Fun d),
      A ∈ affineSubspace d ∧ G = (M + 1) * A + (fun _ => γ) ∧ G * M = γ • M := by
  have hMnc : M ∉ polySubspace d 0 := by
    intro hM0
    rcases (polySubspace_zero_iff M).mp hM0 with ⟨c, rfl⟩
    rcases z2_cases c with rfl | rfl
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
      funext x
      have hm := congrFun hMφ x
      change coordFn i0 x * G (φ x) = G (φ x) * M (φ x)
      rw [hm, mul_comm]
    rw [heq]
    exact comp_mem_affineSubspace_of_affine φ hφ_aff hGM
  have hG'_split : G' = coordFn i0 * split1 i0 G' + split0 i0 G' :=
    eq_coord_mul_split1_add_split0 i0 G'
  have hprod : coordFn i0 * G' = coordFn i0 * (split1 i0 G' + split0 i0 G') + 0 := by
    calc coordFn i0 * G'
        = coordFn i0 * (coordFn i0 * split1 i0 G' + split0 i0 G') := by rw [← hG'_split]
      _ = (coordFn i0 * coordFn i0) * split1 i0 G' + coordFn i0 * split0 i0 G' := by ring
      _ = coordFn i0 * (split1 i0 G' + split0 i0 G') + 0 := by rw [f2fun_mul_self]; ring
  have hind : Indep i0 (split1 i0 G' + split0 i0 G') :=
    indep_add (indep_split1 i0 G') (indep_split0 i0 G')
  have hs1 : split1 i0 (coordFn i0 * G') = split1 i0 G' + split0 i0 G' := by
    rw [hprod]
    exact (split_unique i0 (split1 i0 G' + split0 i0 G') 0 hind (indep_const i0 0)).1
  have hconst : split1 i0 G' + split0 i0 G' ∈ polySubspace d 0 := by
    rw [← hs1]
    exact split1_mem_polySubspace_succ i0 (by rwa [polySubspace_one_eq_affineSubspace])
  rcases (polySubspace_zero_iff _).mp hconst with ⟨γ, hγ⟩
  have hG1_aff : split1 i0 G' ∈ affineSubspace d := by
    rw [← polySubspace_one_eq_affineSubspace]
    exact split1_mem_polySubspace_succ i0 hG'
  have hG0_eq : split0 i0 G' = split1 i0 G' + (fun _ => γ) := by
    funext x
    have hx := congrFun hγ x
    have hadd := congrArg (split1 i0 G' x + ·) hx
    simpa [← add_assoc, z2_add_self_qr] using hadd
  have hG'_eq : G' = (coordFn i0 + 1) * split1 i0 G' + (fun _ => γ) := by
    funext x
    have h1 := congrFun hG'_split x
    have h2 := congrFun hG0_eq x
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
      have hmul := z2_mul_self_qr (coordFn i0 (ψ x))
      have hadd := z2_add_self_qr (coordFn i0 (ψ x))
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
    have hsq := z2_mul_self_qr (coordFn i0 x)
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
      have hk0 : k = i0 := Fin.ext (by
        have hlt : k.val < 1 := hk
        change k.val = 0; omega)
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
      simp only [Pi.mul_apply] at huv ⊢
      rw [huv]
    rw [heq]
    exact comp_mem_affineSubspace_of_affine φ hφ_aff hUVW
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
  have huv := congrFun hUVφ (ψ x)
  rw [hφψ x] at huv
  change (U * V) x * W x = 0
  rw [huv]
  simpa [W', hφψ x] using h1

/-- Put any non-affine quadratic `F ∈ polySubspace d 2 \ affineSubspace d` into canonical
Darboux split `F ∘ φ = coordFn 0 * coordFn 1 + G` where `G ∈ polySubspace d 2` is independent of
both `0` and `1` (proving `2 ≤ d` automatically). -/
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
    by_contra hall
    push Not at hall
    apply hnot1
    rw [f2Degree_le_iff]
    intro S hne
    have hle2 : S.card ≤ 2 := f2Degree_le_iff.mp hdeg2 S hne
    by_contra hgt1
    have h2 : S.card = 2 := by omega
    exact hne (hall S h2)
  rcases hexS with ⟨S, hScard, hSne⟩
  rcases Finset.card_eq_two.mp hScard with ⟨p, q, hpq, rfl⟩
  have hd : 2 ≤ d := by
    have h1 : ({p, q} : Finset (Fin d)).card ≤ (Finset.univ : Finset (Fin d)).card :=
      Finset.card_le_univ _
    simpa [hScard] using h1
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; change (0 : ℕ) = 1 at this; omega
  -- Compute `split1 q (split1 p F) = 1` using ANF expansion of `F`.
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
      rcases z2_cases (f2MonomialCoeff (f2ToBool F) {p, q}) with h0 | h1
      · exact False.elim (hSne h0)
      · exact h1
    rw [hcoeff1, one_smul]
  -- Build a permutation `π` sending `i0 ↦ p` and `i1 ↦ q`.
  let sw1 : Equiv.Perm (Fin d) := Equiv.swap i0 p
  let q' : Fin d := sw1.symm q
  have hq'0 : q' ≠ i0 := fun h => hpq (by
    have := congrArg sw1 h; simpa [q', sw1] using this.symm)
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
    funext x
    simp only [split1, F₁, hupd_π, hπ0, hπ1]
    exact congrFun hsplit_pq (fun k => x (π.symm k))
  -- Decompose `F₁ = x₀ x₁ + x₀ A + x₁ B + C` with `A, B ∈ affineSubspace d`, `C ∈ polySubspace d 2`,
  -- all independent of `i0` and `i1`.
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
  -- Self-inverse shear `σ`: `x₀ ↦ x₀ + B(x)`, `x₁ ↦ x₁ + A(x)`.
  let σ : (Fin d → Bool) → (Fin d → Bool) :=
    fun x => Function.update (Function.update x i0 (xor (x i0) (f2ToBool B x)))
                             i1 (xor (x i1) (f2ToBool A x))
  have hind_σ : ∀ f : F2Fun d, Indep i0 f → Indep i1 f → ∀ x, f (σ x) = f x :=
    fun f hf0 hf1 x => by
      dsimp only [σ]
      rw [indep_eq_of_update hf1, indep_eq_of_update hf0]
  have hσ_inv : ∀ x, σ (σ x) = x := fun x => by
    funext k
    have hAσ : f2ToBool A (σ x) = f2ToBool A x := by simp [f2ToBool, hind_σ A hA_i0 hA_i1 x]
    have hBσ : f2ToBool B (σ x) = f2ToBool B x := by simp [f2ToBool, hind_σ B hB_i0 hB_i1 x]
    by_cases hk1 : k = i1
    · subst hk1
      have h1 : σ (σ x) i1 = xor (σ x i1) (f2ToBool A (σ x)) := by simp [σ]
      rw [h1, hAσ]
      simp only [σ, Function.update_self]
      cases x i1 <;> cases f2ToBool A x <;> rfl
    · by_cases hk0 : k = i0
      · subst hk0
        have h1 : σ (σ x) i0 = xor (σ x i0) (f2ToBool B (σ x)) := by
          simp [σ, Function.update_of_ne hi01]
        rw [h1, hBσ]
        simp only [σ, Function.update_of_ne hi01, Function.update_self]
        cases x i0 <;> cases f2ToBool B x <;> rfl
      · simp [σ, hk1, hk0]
  have hσ_aff : ∀ k, (fun x => boolToZ2 (σ x k)) ∈ affineSubspace d := fun k => by
    by_cases hk1 : k = i1
    · subst hk1
      have heq : (fun x => boolToZ2 (σ x i1)) = coordFn i1 + A := by
        funext x
        simp only [σ, Function.update_self, boolToZ2_xor]
        change boolToZ2 (x i1) + boolFunToZ2 (f2ToBool A) x = _
        rw [boolFunToZ2_f2ToBool]; rfl
      rw [heq]; exact Submodule.add_mem _ (coord_mem_affineSubspace d i1) hA_aff
    · by_cases hk0 : k = i0
      · subst hk0
        have heq : (fun x => boolToZ2 (σ x i0)) = coordFn i0 + B := by
          funext x
          simp only [σ, Function.update_of_ne hi01, Function.update_self, boolToZ2_xor]
          change boolToZ2 (x i0) + boolFunToZ2 (f2ToBool B) x = _
          rw [boolFunToZ2_f2ToBool]; rfl
        rw [heq]; exact Submodule.add_mem _ (coord_mem_affineSubspace d i0) hB_aff
      · have heq : (fun x => boolToZ2 (σ x k)) = coordFn k := by
          funext x; simp [σ, hk1, hk0]; rfl
        rw [heq]; exact coord_mem_affineSubspace d k
  let G : F2Fun d := C + A * B
  have hG_mem : G ∈ polySubspace d 2 := by
    have hAB : A * B ∈ polySubspace d 2 := by
      have hA1 : A ∈ polySubspace d 1 := by rwa [polySubspace_one_eq_affineSubspace]
      have hB1 : B ∈ polySubspace d 1 := by rwa [polySubspace_one_eq_affineSubspace]
      exact polySubspace_mul_mem hA1 hB1
    exact Submodule.add_mem _ hC_mem hAB
  have hG_i0 : Indep i0 G := indep_add hC_i0 (indep_mul hA_i0 hB_i0)
  have hG_i1 : Indep i1 G := indep_add hC_i1 (indep_mul hA_i1 hB_i1)
  let φ : (Fin d → Bool) → (Fin d → Bool) := fun x k => σ x (π.symm k)
  let ψ : (Fin d → Bool) → (Fin d → Bool) := fun x => σ (fun k => x (π k))
  refine ⟨hd, φ, ψ, G, ?_, ?_, ?_, ?_, hG_mem, hG_i0, hG_i1, ?_⟩
  · intro x; funext k
    change σ (σ (fun j => x (π j))) (π.symm k) = x k
    rw [hσ_inv]; simp
  · intro x
    change σ (fun k => σ x (π.symm (π k))) = x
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
      have := congrFun (boolFunToZ2_f2ToBool B) x
      exact congrArg (boolToZ2 (x i0) + ·) this
    have hσ1 : coordFn i1 (σ x) = coordFn i1 x + A x := by
      simp only [coordFn, σ, Function.update_self, boolToZ2_xor]
      have := congrFun (boolFunToZ2_f2ToBool A) x
      exact congrArg (boolToZ2 (x i1) + ·) this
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
For EVERY dimension `d : ℕ` and ANY quadratic Boolean functions `F, H ∈ polySubspace d 2` whose
pointwise product `F * H` remains quadratic (`F * H ∈ polySubspace d 2`), EITHER:
1. `F * H = a * b` for affine `a, b ∈ affineSubspace d` (symplectic rank `≤ 2`), OR
2. `F * H = α • F + β • H + c • 1` for scalars `α, β, c : ZMod 2`! -/
theorem quad_prod_rigidity {d : ℕ} (F H : F2Fun d)
    (hF : F ∈ polySubspace d 2) (hH : H ∈ polySubspace d 2)
    (hFH : F * H ∈ polySubspace d 2) :
    (∃ a b : F2Fun d, a ∈ affineSubspace d ∧ b ∈ affineSubspace d ∧ F * H = a * b) ∨
    (∃ α β c : ZMod 2, F * H = α • F + β • H + c • (1 : F2Fun d)) := by
  by_cases hFaff : F ∈ affineSubspace d
  · by_cases hF0 : F ∈ polySubspace d 0
    · rcases (polySubspace_zero_iff F).mp hF0 with ⟨c, rfl⟩
      right
      refine ⟨0, c, 0, ?_⟩
      funext x; simp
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
      have hind : Indep i0 (split1 i0 H' + split0 i0 H') :=
        indep_add (indep_split1 i0 H') (indep_split0 i0 H')
      have hs1 : split1 i0 (coordFn i0 * H') = split1 i0 H' + split0 i0 H' := by
        rw [hprod]
        exact (split_unique i0 (split1 i0 H' + split0 i0 H') 0 hind (indep_const i0 0)).1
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
  · -- Non-affine `F`: straighten `F` to `F' = x₀ x₁ + G` with `G` independent of `x₀, x₁`.
    obtain ⟨hd, φ, ψ, G, hφψ, _, hφ_aff, hψ_aff, hG_mem, hG_i0, hG_i1, hFφ⟩ :=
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
    -- Split `H'` in `(i0, i1)`: `H' = κ x₀ x₁ + x₀ M₀ + x₁ M₁ + N`.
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
    -- Expand `F' * H'` into its `(x₀ x₁, x₀, x₁, 1)` components!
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
      have h0 : coordFn i0 x * coordFn i0 x = coordFn i0 x := z2_mul_self_qr _
      have h1 : coordFn i1 x * coordFn i1 x = coordFn i1 x := z2_mul_self_qr _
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
    -- Extract the three degree constraints from `F' * H' ∈ polySubspace d 2`!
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
    -- Master identities for `H'` and `F' * H'`!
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
      funext x
      rw [hH'_eq, hN_eq]
      change κ * (coordFn i0 x * coordFn i1 x) + coordFn i0 x * M₀ x + coordFn i1 x * M₁ x +
        (δ + M₀ x + M₁ x + κ * G x) =
        κ * (coordFn i0 x * coordFn i1 x + G x) + (coordFn i0 x + 1) * M₀ x +
        (coordFn i1 x + 1) * M₁ x + δ
      ring
    have hFH'_master : F' * H' =
        lam • F' + (coordFn i0 + 1) * (G * M₀) + (coordFn i1 + 1) * (G * M₁) := by
      funext x
      rw [hH'_master]
      have hsq : F' x * F' x = F' x := z2_mul_self_qr _
      have h0 : F' x * (coordFn i0 x + 1) = (coordFn i0 x + 1) * G x := by
        change (coordFn i0 x * coordFn i1 x + G x) * (coordFn i0 x + 1) = (coordFn i0 x + 1) * G x
        have hm := z2_mul_self_qr (coordFn i0 x)
        have ha := z2_add_self_qr (coordFn i0 x)
        calc (coordFn i0 x * coordFn i1 x + G x) * (coordFn i0 x + 1)
            = (coordFn i0 x * coordFn i0 x + coordFn i0 x) * coordFn i1 x + (coordFn i0 x + 1) * G x := by ring
          _ = (coordFn i0 x + 1) * G x := by rw [hm, ha, zero_mul, zero_add]
      have h1 : F' x * (coordFn i1 x + 1) = (coordFn i1 x + 1) * G x := by
        change (coordFn i0 x * coordFn i1 x + G x) * (coordFn i1 x + 1) = (coordFn i1 x + 1) * G x
        have hm := z2_mul_self_qr (coordFn i1 x)
        have ha := z2_add_self_qr (coordFn i1 x)
        calc (coordFn i0 x * coordFn i1 x + G x) * (coordFn i1 x + 1)
            = coordFn i0 x * (coordFn i1 x * coordFn i1 x + coordFn i1 x) + (coordFn i1 x + 1) * G x := by ring
          _ = (coordFn i1 x + 1) * G x := by rw [hm, ha, mul_zero, zero_add]
      have hlam_eq : κ + δ = lam := by
        dsimp only [δ]
        have h2 : (2 : ZMod 2) = 0 := by decide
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
    -- Helper to pull back either conclusion from `(F', H')` to `(F, H)`.
    have hpull_rk2 : ∀ (a' b' : F2Fun d), a' ∈ affineSubspace d → b' ∈ affineSubspace d →
        F' * H' = a' * b' →
        (∃ a b : F2Fun d, a ∈ affineSubspace d ∧ b ∈ affineSubspace d ∧ F * H = a * b) := by
      intro a' b' ha' hb' heq
      refine ⟨fun x => a' (ψ x), fun x => b' (ψ x),
        comp_mem_affineSubspace_of_affine ψ hψ_aff ha',
        comp_mem_affineSubspace_of_affine ψ hψ_aff hb', ?_⟩
      funext x
      have h1 := congrFun heq (ψ x)
      have hFψ : F' (ψ x) = F x := by
        have := congrFun hFφ (ψ x); rw [hφψ x] at this; exact this.symm
      have hHψ : H' (ψ x) = H x := by simp [H', hφψ x]
      change F x * H x = a' (ψ x) * b' (ψ x)
      rw [← hFψ, ← hHψ]; exact h1
    have hpull_lin : ∀ (α β c : ZMod 2), F' * H' = α • F' + β • H' + c • (1 : F2Fun d) →
        (∃ α β c : ZMod 2, F * H = α • F + β • H + c • (1 : F2Fun d)) := by
      intro α β c heq
      refine ⟨α, β, c, ?_⟩
      funext x
      have h1 := congrFun heq (ψ x)
      have hFψ : F' (ψ x) = F x := by
        have := congrFun hFφ (ψ x); rw [hφψ x] at this; exact this.symm
      have hHψ : H' (ψ x) = H x := by simp [H', hφψ x]
      change F x * H x = α * F x + β * H x + c * 1
      rw [← hFψ, ← hHψ]; exact h1
    have hdone_gamma : ∀ γ : ZMod 2, G * M₀ = γ • M₀ → G * M₁ = γ • M₁ →
        (∃ α β c : ZMod 2, F * H = α • F + β • H + c • (1 : F2Fun d)) := fun γ h0 h1 => by
      rcases z2_cases γ with rfl | rfl
      · apply hpull_lin lam 0 0
        rw [hFH'_master, h0, h1]; funext x; simp
      · apply hpull_lin δ 1 δ
        funext x
        have hfhx := congrFun hFH'_master x
        have hhx := congrFun hH'_master x
        have h0x := congrFun h0 x
        have h1x := congrFun h1 x
        simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply] at hfhx hhx h0x h1x ⊢
        rw [hfhx, hhx, h0x, h1x]
        dsimp only [δ]
        have h2 : (2 : ZMod 2) = 0 := by decide
        have h1' : (lam + κ) + κ = lam := by
          have : (lam + κ) + κ = lam + (2 : ZMod 2) * κ := by ring
          rw [this, h2, zero_mul, add_zero]
        have h2' : (lam + κ) + (lam + κ) = 0 := z2_add_self_qr _
        calc lam * F' x + (coordFn i0 x + 1) * (1 * M₀ x) + (coordFn i1 x + 1) * (1 * M₁ x)
            = ((lam + κ) + κ) * F' x + (coordFn i0 x + 1) * M₀ x + (coordFn i1 x + 1) * M₁ x +
              ((lam + κ) + (lam + κ)) := by rw [h1', h2']; ring
          _ = (lam + κ) * F' x +
              1 * (κ * F' x + (coordFn i0 x + 1) * M₀ x + (coordFn i1 x + 1) * M₁ x + (lam + κ)) +
              (lam + κ) * 1 := by ring
    -- Split into the three cases on `G`: constant (`deg 0`), nonconstant affine (`deg 1`), quadratic (`deg 2`)!
    by_cases hG0 : G ∈ polySubspace d 0
    · rcases (polySubspace_zero_iff G).mp hG0 with ⟨γ, hγ⟩
      right
      exact hdone_gamma γ (by rw [hγ]; rfl) (by rw [hγ]; rfl)
    · by_cases hGaff : G ∈ affineSubspace d
      · obtain ⟨c0, hc0⟩ := affine_mul_mem_affine G M₀ hGaff hG0 hM₀_aff hGM₀_aff
        obtain ⟨c1, hc1⟩ := affine_mul_mem_affine G M₁ hGaff hG0 hM₁_aff hGM₁_aff
        have h1_aff : (1 : F2Fun d) ∈ affineSubspace d := one_mem_affineSubspace d
        have hx0_aff : coordFn i0 ∈ affineSubspace d := coordFn_mem_affine i0
        have hx1_aff : coordFn i1 ∈ affineSubspace d := coordFn_mem_affine i1
        rcases z2_cases lam with rfl | rfl
        · left
          refine hpull_rk2 (c0 • (coordFn i0 + 1) + c1 • (coordFn i1 + 1)) G
            (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _ hx0_aff h1_aff))
                                 (Submodule.smul_mem _ _ (Submodule.add_mem _ hx1_aff h1_aff)))
            hGaff ?_
          rw [hFH'_master, hc0, hc1]; funext x; simp; ring
        · rcases z2_cases c0 with rfl | rfl <;> rcases z2_cases c1 with rfl | rfl
          · right
            apply hpull_lin 1 0 0
            rw [hFH'_master, hc0, hc1]; funext x; simp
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
            have hGsq : G x * G x = G x := z2_mul_self_qr _
            calc 1 * (coordFn i0 x * coordFn i1 x + G x) + (coordFn i0 x + 1) * (1 * G x) +
                (coordFn i1 x + 1) * (1 * G x)
              = coordFn i0 x * coordFn i1 x + coordFn i0 x * G x + coordFn i1 x * G x + G x +
                (2 : ZMod 2) * G x := by ring
              _ = coordFn i0 x * coordFn i1 x + coordFn i0 x * G x + coordFn i1 x * G x + G x * G x := by
                rw [h2, zero_mul, add_zero, hGsq]
              _ = (coordFn i0 x + G x) * (coordFn i1 x + G x) := by ring
      · -- Case `deg G = 2`: `G ∉ affineSubspace d`!
        right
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
            -- Prove `γ₀ = γ₁` via `triple_affine_mem_affine_eq_zero`!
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
                rcases z2_cases γ₀ with rfl | rfl <;> rcases z2_cases γ₁ with rfl | rfl
                · exact False.elim (hne rfl)
                · decide
                · decide
                · exact False.elim (hne rfl)
              rw [hsum1, one_smul] at hUVW_zero
              exact hM1z hUVW_zero
            rw [← hγeq] at hGM1
            exact hdone_gamma γ₀ hGM0 hGM1

/-! #### Parallelogram Functional & Universal 4×4 Pfaffian Vanishing (`pfaff4_eq_zero_of_rank_le_two`) -/

/-- Standard basis vector `e_i` in `Fin d → Bool`. -/
def basisVec {d : ℕ} (i : Fin d) : Fin d → Bool :=
  fun k => decide (k = i)

/-- Sum of two basis vectors `e_i + e_j` (`i ≠ j`) in `Fin d → Bool`. -/
def basisVec2 {d : ℕ} (i j : Fin d) : Fin d → Bool :=
  fun k => xor (decide (k = i)) (decide (k = j))

/-- Exact `ZMod 2`-linear 2nd-order parallelogram functional on `F2Fun d`:
`f ↦ f(0) + f(e_i) + f(e_j) + f(e_i + e_j)`. -/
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
  simpa [add_assoc, z2_add_self_qr] using hadd.symm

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

private theorem pfaff4_rank2_z2 (a0 a1 a2 a3 b0 b1 b2 b3 : ZMod 2) :
    (a0 * b1 + a1 * b0) * (a2 * b3 + a3 * b2) +
    (a0 * b2 + a2 * b0) * (a1 * b3 + a3 * b1) +
    (a0 * b3 + a3 * b0) * (a1 * b2 + a2 * b1) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have heq : (a0 * b1 + a1 * b0) * (a2 * b3 + a3 * b2) +
      (a0 * b2 + a2 * b0) * (a1 * b3 + a3 * b1) +
      (a0 * b3 + a3 * b0) * (a1 * b2 + a2 * b1) =
      (2 : ZMod 2) * (a0 * a1 * b2 * b3 + a0 * a2 * b1 * b3 + a0 * a3 * b1 * b2 +
        a1 * a2 * b0 * b3 + a1 * a3 * b0 * b2 + a2 * a3 * b0 * b1) := by ring
  rw [heq, h2, zero_mul]

/-- **Universal 4×4 Pfaffian Vanishing on Rank-`≤ 2` Products (`pfaff4_eq_zero_of_rank_le_two`):**
For ANY `d : ℕ`, ANY `a, b ∈ affineSubspace d`, and ANY four indices `i, j, k, l : Fin d`,
the `4×4` Pfaffian of the alternating bilinear form `parallelogramFunctional · · (a * b)` vanishes! -/
theorem pfaff4_eq_zero_of_rank_le_two {d : ℕ} {a b : F2Fun d}
    (ha : a ∈ affineSubspace d) (hb : b ∈ affineSubspace d) (i j k l : Fin d) :
    parallelogramFunctional i j (a * b) * parallelogramFunctional k l (a * b) +
    parallelogramFunctional i k (a * b) * parallelogramFunctional j l (a * b) +
    parallelogramFunctional i l (a * b) * parallelogramFunctional j k (a * b) = 0 := by
  rw [parallelogramFunctional_aff_mul_aff i j ha hb,
      parallelogramFunctional_aff_mul_aff k l ha hb,
      parallelogramFunctional_aff_mul_aff i k ha hb,
      parallelogramFunctional_aff_mul_aff j l ha hb,
      parallelogramFunctional_aff_mul_aff i l ha hb,
      parallelogramFunctional_aff_mul_aff j k ha hb]
  exact pfaff4_rank2_z2 _ _ _ _ _ _ _ _


end MulMCFiniteLadder.Foundation
